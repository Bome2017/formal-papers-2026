module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, "Spectral
   Numbers in Tate Rabinowitz Floer Homology", arXiv:2609.39951,
   https://arxiv.org/abs/2609.39951, DOI: https://doi.org/10.3842/SIGMA.2026.098. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Papers.arxiv_2609_39951.OscillatorSpectrum

import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Oscillator Tate Rabinowitz Floer Chain Complex and Homology Shifts

This module formalizes the Tate Rabinowitz Floer chain complex `(C_n, ∂)` for `m` uncoupled
harmonic oscillators of positive frequencies `ϖ : Fin m → ℝ`, the derivation of the boundary
formula (`∂ u⁻_{ν, k} = u⁺_{ν - 1, k} + μ(ν) u⁺_{ν, k - ε(ν)}`, `∂ u⁺_{ν, k} = 0`) from the
non-equivariant ellipsoid Morse–Bott differential and `T^m`-equivariant lens-space / `ℂP^∞_∞`
factor contributions, action monotonicity along `∂`, and the commuting shift operators `𝔘_i`
and `ℤ[ℤ^m]` / `ℤ[U]` module structures on `H_*` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_39951.MultiOscillatorChain`, `Papers.arxiv_2609_39951.multiGenMinus`,
  `Papers.arxiv_2609_39951.multiGenPlus`,
  `Papers.arxiv_2609_39951.ellipsoidBoundaryGenMinus`,
  `Papers.arxiv_2609_39951.torusLensBoundary`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiBoundary`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiBoundary_multiGenMinus`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiBoundary_multiGenMinus_action_le`:
  chain groups `C_n`, equivariant lens-space derivation of Lemma 6.1, boundary operator `∂` with
  `∂² = 0`, and action non-increase along `∂`.
* `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.MultiHomology`,
  `Papers.arxiv_2609_39951.multiShiftChain`,
  `Papers.arxiv_2609_39951.instModuleAddMonoidAlgebraMultiChain`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiShiftHomology`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.instModuleAddMonoidAlgebraMultiHomology`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.instModuleMonoidAlgebraMultiHomology`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.instModuleZeroSumHomology`:
  homology `H_n`, commuting shift operators `𝔘_i` and `𝔲_i`, and `ℤ[ℤ^m]` / `ℤ[U]` module
  structures.

## Source correspondence

* `rabquant16.tex`, Section 6 ("Several uncoupled harmonic
  oscillators", lines 788–940: equation `\eqref{diff-ellipsoid}`, Lemma 6.1, and `ℤ[ℤ^m]`
  shift module structure).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped DirectSum

namespace Papers.arxiv_2609_39951

/-! ### Multi-oscillator chain groups, equivariant lens-space differential, and Lemma 6.1 -/

/-- Degree-`n` Tate Rabinowitz Floer chain group `C_n` for `m` oscillators, represented by
doubly indexed formal integer sums `ξ : (Fin m → ℤ) → ℤ`:
* when `n = ν.twoMul`, `ξ k` is the coefficient of `u⁻_{ν - ζ_k, k}`;
* when `n = ν.twoMul + 1`, `ξ k` is the coefficient of `u⁺_{ν - ζ_k, k}`. -/
abbrev MultiOscillatorChain (m : ℕ) (_n : ℤ) : Type :=
  (Fin m → ℤ) → ℤ

/-- Extensionality for `MultiOscillatorChain m n`. -/
@[ext]
theorem MultiOscillatorChain.ext {m : ℕ} {n : ℤ} {ξ₁ ξ₂ : MultiOscillatorChain m n}
    (h : ∀ k : Fin m → ℤ, ξ₁ k = ξ₂ k) : ξ₁ = ξ₂ :=
  funext h

/-- Single basis generator `u⁻_{ν, k}` in even-type degree `(ν.shift (zetaVec k)).twoMul`. -/
def multiGenMinus {m : ℕ} (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    MultiOscillatorChain m (ν.shift (zetaVec k)).twoMul :=
  Pi.single k (1 : ℤ)

/-- Unfolding formula for `multiGenMinus`. -/
theorem multiGenMinus_def {m : ℕ} (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    multiGenMinus ν k = (Pi.single k (1 : ℤ) : (Fin m → ℤ) → ℤ) :=
  rfl

@[simp, grind =]
theorem multiGenMinus_apply {m : ℕ} (ν : ShiftedIndex m) (k l : Fin m → ℤ) :
    multiGenMinus ν k l = (Pi.single k (1 : ℤ) : (Fin m → ℤ) → ℤ) l :=
  rfl

/-- Single basis generator `u⁺_{ν, k}` in odd-type degree `(ν.shift (zetaVec k)).twoMul + 1`. -/
def multiGenPlus {m : ℕ} (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    MultiOscillatorChain m ((ν.shift (zetaVec k)).twoMul + 1) :=
  Pi.single k (1 : ℤ)

/-- Unfolding formula for `multiGenPlus`. -/
theorem multiGenPlus_def {m : ℕ} (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    multiGenPlus ν k = (Pi.single k (1 : ℤ) : (Fin m → ℤ) → ℤ) :=
  rfl

@[simp, grind =]
theorem multiGenPlus_apply {m : ℕ} (ν : ShiftedIndex m) (k l : Fin m → ℤ) :
    multiGenPlus ν k l = (Pi.single k (1 : ℤ) : (Fin m → ℤ) → ℤ) l :=
  rfl

/-- Transport equivalence between `MultiOscillatorChain m n₁` and `MultiOscillatorChain m n₂`
along a degree equality `n₁ = n₂`. -/
def multiChainCast {m : ℕ} {n₁ n₂ : ℤ} (hn : n₁ = n₂) :
    MultiOscillatorChain m n₁ ≃+ MultiOscillatorChain m n₂ :=
  hn ▸ AddEquiv.refl (MultiOscillatorChain m n₁)

@[simp]
theorem multiChainCast_apply {m : ℕ} {n₁ n₂ : ℤ} (hn : n₁ = n₂)
    (ξ : MultiOscillatorChain m n₁) (k : Fin m → ℤ) :
    multiChainCast hn ξ k = ξ k := by
  subst hn
  rfl

/-- Non-equivariant ellipsoid Morse–Bott differential `\partial^{\mathrm{ell}}(\gamma^-_\nu) =
\gamma^+_{\nu - 1}` lifted to generator `u⁻_{ν, k}` (`u⁺_{ν - 1, k}`). -/
def ellipsoidBoundaryGenMinus {m : ℕ} (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    MultiOscillatorChain m (((ν.shift (-1)).shift (zetaVec k)).twoMul + 1) :=
  multiGenPlus (ν.shift (-1)) k

/-- Unfolding formula for `ellipsoidBoundaryGenMinus`. -/
theorem ellipsoidBoundaryGenMinus_def {m : ℕ} (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    ellipsoidBoundaryGenMinus ν k = multiGenPlus (ν.shift (-1)) k :=
  rfl

/-- Coordinate `T^m`-equivariant lens-space / `ℂP^∞_∞` Tate differential on generator `u⁻_{ν, k}`
for an arbitrary winding-weight family `w : ShiftedIndex m → (Fin m → ℤ)`: each factor `j : Fin m`
contributes `w ν j • u⁺_{ν, k - e_j}` (zero when `w ν j = 0`, matching `ℂP^∞_∞`, and `μ` when
`w ν j = μ`, matching `S^∞_∞ / ℤ_μ`). -/
def torusLensBoundary {m : ℕ} (w : ShiftedIndex m → (Fin m → ℤ))
    (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    MultiOscillatorChain m ((ν.shift (zetaVec k)).twoMul - 1) :=
  let d_ell : MultiOscillatorChain m ((ν.shift (zetaVec k)).twoMul - 1) :=
    multiChainCast (by simp; omega) (ellipsoidBoundaryGenMinus ν k)
  let d_torus : MultiOscillatorChain m ((ν.shift (zetaVec k)).twoMul - 1) :=
    ∑ j : Fin m, w ν j •
      multiChainCast (by
        simp only [map_sub, zetaVec_stdBasisInt, ShiftedIndex.twoMul_shift]
        omega)
        (multiGenPlus ν (k - stdBasisInt m j))
  d_ell + d_torus

/-- Unfolding formula for `torusLensBoundary`. -/
theorem torusLensBoundary_def {m : ℕ} (w : ShiftedIndex m → (Fin m → ℤ))
    (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    torusLensBoundary w ν k =
      multiChainCast (by simp; omega) (ellipsoidBoundaryGenMinus ν k) +
        ∑ j : Fin m, w ν j •
          multiChainCast (by
            simp only [map_sub, zetaVec_stdBasisInt, ShiftedIndex.twoMul_shift]
            omega)
            (multiGenPlus ν (k - stdBasisInt m j)) :=
  rfl

/-- For the coordinate winding weight `w ν := S.mult ν • S.basisMap ν`, only the `j = S.coordIdx ν`
term of the `T^m` lens-space sum survives, yielding
`u⁺_{ν - 1, k} + μ(ν) • u⁺_{ν, k - ε(ν)}`. -/
theorem torusLensBoundary_spectrum_eq {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)
    (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    torusLensBoundary (fun α ↦ S.mult α • S.basisMap α) ν k =
      multiChainCast (by simp; omega) (multiGenPlus (ν.shift (-1)) k) +
        S.mult ν • multiChainCast (by
          simp only [map_sub, S.zetaVec_basisMap, ShiftedIndex.twoMul_shift]
          omega)
          (multiGenPlus ν (k - S.basisMap ν)) := by
  rw [torusLensBoundary_def, ellipsoidBoundaryGenMinus_def]
  congr 1
  rw [Finset.sum_eq_single (S.coordIdx ν)]
  · ext l
    simp [Pi.smul_apply, S.basisMap_def]
  · intro j _ hj
    ext l
    simp [Pi.smul_apply, S.basisMap_def, hj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (S.coordIdx ν)))

namespace MultiOscillatorSpectrum

section BoundaryAndHomology

variable {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)

/-- Canonical `ShiftedIndex m` associated with an even-type degree `n` (`n = ν.twoMul`). -/
def evenIndexOfDeg (m : ℕ) (n : ℤ) : ShiftedIndex m :=
  ⟨(n - ((m : ℤ) - 1)) / 2⟩

lemma twoMul_evenIndexOfDeg {n : ℤ} (hn : (n - ((m : ℤ) - 1)) % 2 = 0) :
    (evenIndexOfDeg m n).twoMul = n := by
  rw [ShiftedIndex.twoMul_def]
  dsimp only [evenIndexOfDeg]
  omega

@[simp]
lemma evenIndexOfDeg_twoMul (ν : ShiftedIndex m) :
    evenIndexOfDeg m ν.twoMul = ν := by
  ext
  dsimp only [evenIndexOfDeg]
  rw [ShiftedIndex.twoMul_def]
  omega

lemma evenIndexOfDeg_add_two_mul (n r : ℤ) :
    evenIndexOfDeg m (n + 2 * r) = (evenIndexOfDeg m n).shift r := by
  ext
  dsimp only [evenIndexOfDeg]
  rw [ShiftedIndex.offset_shift]
  have h : (n + 2 * r - ((m : ℤ) - 1)) = (n - ((m : ℤ) - 1)) + r * 2 := by ring
  rw [h, Int.add_mul_ediv_right _ _ (by omega)]

/-- The multi-oscillator Tate Rabinowitz Floer boundary operator
`∂ : MultiOscillatorChain m n →+ MultiOscillatorChain m (n - 1)`:
* when `n = ν.twoMul` (`(n - (m - 1)) % 2 = 0`), `(∂ ξ) k` adds `ξ k` and
  `S.mult (ν.shift (-zetaVec k - 1)) * ξ (k + S.basisMap (ν.shift (-zetaVec k - 1)))`;
* when `n = ν.twoMul + 1`, `∂ = 0`. -/
def multiBoundary (n : ℤ) : MultiOscillatorChain m n →+ MultiOscillatorChain m (n - 1) where
  toFun ξ :=
    if (n - ((m : ℤ) - 1)) % 2 = 0 then
      let ν : ShiftedIndex m := evenIndexOfDeg m n
      fun k ↦ ξ k + S.mult (ν.shift (-zetaVec k - 1)) *
        ξ (k + S.basisMap (ν.shift (-zetaVec k - 1)))
    else
      0
  map_zero' := by
    split_ifs
    · ext k; simp
    · rfl
  map_add' ξ₁ ξ₂ := by
    split_ifs
    · ext k
      simp only [Pi.add_apply]
      ring
    · simp

/-- Unfolding formula for `multiBoundary`. -/
theorem multiBoundary_def (n : ℤ) (ξ : MultiOscillatorChain m n) :
    S.multiBoundary n ξ =
      if (n - ((m : ℤ) - 1)) % 2 = 0 then
        let ν : ShiftedIndex m := evenIndexOfDeg m n
        fun k ↦ ξ k + S.mult (ν.shift (-zetaVec k - 1)) *
          ξ (k + S.basisMap (ν.shift (-zetaVec k - 1)))
      else
        0 :=
  rfl

/-- Coordinate formula for `S.multiBoundary` in even-type degree `ν.twoMul`. -/
@[simp, grind =]
theorem multiBoundary_twoMul_apply (ν : ShiftedIndex m) (ξ : MultiOscillatorChain m ν.twoMul)
    (k : Fin m → ℤ) :
    S.multiBoundary ν.twoMul ξ k =
      ξ k + S.mult (ν.shift (-zetaVec k - 1)) *
        ξ (k + S.basisMap (ν.shift (-zetaVec k - 1))) := by
  have hm : (ν.twoMul - ((m : ℤ) - 1)) % 2 = 0 := by
    rw [ShiftedIndex.twoMul_def]; omega
  rw [multiBoundary_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h, evenIndexOfDeg_twoMul]

/-- Vanishing of `S.multiBoundary n` when `(n - (m - 1)) % 2 ≠ 0`. -/
theorem multiBoundary_of_mod_ne_zero {n : ℤ} (hn : (n - ((m : ℤ) - 1)) % 2 ≠ 0) :
    S.multiBoundary n = 0 := by
  ext ξ k
  rw [multiBoundary_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  rfl

/-- Vanishing of `S.multiBoundary` in odd-type degree `ν.twoMul + 1`. -/
@[simp]
theorem multiBoundary_twoMul_add_one (ν : ShiftedIndex m) :
    S.multiBoundary (ν.twoMul + 1) = 0 :=
  S.multiBoundary_of_mod_ne_zero (by rw [ShiftedIndex.twoMul_def]; omega)

/-- Vanishing of `S.multiBoundary` in odd-type degree `ν.twoMul - 1`. -/
@[simp]
theorem multiBoundary_twoMul_sub_one (ν : ShiftedIndex m) :
    S.multiBoundary (ν.twoMul - 1) = 0 :=
  S.multiBoundary_of_mod_ne_zero (by rw [ShiftedIndex.twoMul_def]; omega)

/-- Basis evaluation of the boundary operator on `u⁻_{ν, k}`:
`∂ u⁻_{ν, k} = u⁺_{ν - 1, k} + μ(ν) u⁺_{ν, k - ε(ν)}`, matching `torusLensBoundary`. -/
theorem multiBoundary_multiGenMinus (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    S.multiBoundary (ν.shift (zetaVec k)).twoMul (multiGenMinus ν k) =
      multiChainCast (by simp; omega) (multiGenPlus (ν.shift (-1)) k) +
        S.mult ν • multiChainCast (by
          simp only [map_sub, S.zetaVec_basisMap, ShiftedIndex.twoMul_shift]
          omega)
          (multiGenPlus ν (k - S.basisMap ν)) := by
  ext l
  rw [multiBoundary_twoMul_apply, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul,
    multiChainCast_apply, multiChainCast_apply]
  have hsh1 : (ν.shift (zetaVec k)).shift (-zetaVec l - 1) =
      ν.shift (zetaVec k - zetaVec l - 1) := by
    rw [ShiftedIndex.shift_shift]; congr 1; omega
  rw [hsh1]
  simp only [multiGenMinus_apply, multiGenPlus_apply]
  by_cases hl1 : l = k
  · subst hl1
    have hne : l + S.basisMap (ν.shift (-1)) ≠ l := by
      intro heq
      have hz := congrArg zetaVec heq
      rw [map_add, S.zetaVec_basisMap] at hz
      omega
    have hne2 : l ≠ l - S.basisMap ν := by
      intro heq
      have hz := congrArg zetaVec heq
      rw [map_sub, S.zetaVec_basisMap] at hz
      omega
    rw [show zetaVec l - zetaVec l - 1 = (-1 : ℤ) by omega]
    simp [hne, hne2]
  · by_cases hl2 : l = k - S.basisMap ν
    · subst hl2
      have hζ : zetaVec k - zetaVec (k - S.basisMap ν) - 1 = 0 := by
        rw [map_sub, S.zetaVec_basisMap]; omega
      rw [hζ, ShiftedIndex.shift_zero]
      have hsum_eq : (k - S.basisMap ν) + S.basisMap ν = k := sub_add_cancel k _
      rw [hsum_eq]
      simp [hl1]
    · have hne_sum : l + S.basisMap (ν.shift (zetaVec k - zetaVec l - 1)) ≠ k := by
        intro heq
        have hz : zetaVec l + 1 = zetaVec k := by
          have := congrArg zetaVec heq
          rwa [map_add, S.zetaVec_basisMap] at this
        have hζ : zetaVec k - zetaVec l - 1 = 0 := by omega
        rw [hζ, ShiftedIndex.shift_zero] at heq
        exact hl2 (eq_sub_of_add_eq heq)
      simp [hl1, hl2, hne_sum]

/-- Comparison with the `T^m`-equivariant lens-space derivation: `S.multiBoundary` on `u⁻_{ν, k}`
coincides identically with `torusLensBoundary (fun α ↦ S.mult α • S.basisMap α) ν k`. -/
theorem multiBoundary_multiGenMinus_eq_torusLensBoundary (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    S.multiBoundary (ν.shift (zetaVec k)).twoMul (multiGenMinus ν k) =
      torusLensBoundary (fun α ↦ S.mult α • S.basisMap α) ν k := by
  rw [multiBoundary_multiGenMinus, torusLensBoundary_spectrum_eq]

/-- Vanishing of the boundary operator on odd-degree generators: `∂ u⁺_{ν, k} = 0`. -/
theorem multiBoundary_multiGenPlus (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    S.multiBoundary ((ν.shift (zetaVec k)).twoMul + 1) (multiGenPlus ν k) = 0 := by
  rw [S.multiBoundary_twoMul_add_one]
  rfl

/-- Action monotonicity along `∂`: for `0 ≤ E` and `∀ i, 0 ≤ κ i`, both output generators
`u⁺_{ν - 1, k}` and `u⁺_{ν, k - ε(ν)}` in `∂ u⁻_{ν, k}` have action `≤ 𝔄^E_κ(u⁻_{ν, k})`. -/
theorem multiBoundary_multiGenMinus_action_le {E : ℝ} (hE : 0 ≤ E) {κ : Fin m → ℝ}
    (hκ : ∀ i, 0 ≤ κ i) (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    S.genAction E κ (ν.shift (-1)) k ≤ S.genAction E κ ν k ∧
      S.genAction E κ ν (k - S.basisMap ν) ≤ S.genAction E κ ν k := by
  refine ⟨?_, ?_⟩
  · rw [S.genAction_apply, S.genAction_apply]
    have hle : ν.shift (-1) ≤ ν := by simp [ShiftedIndex.le_iff_offset_le]
    have hω := mul_le_mul_of_nonneg_left (S.monotone_omegaSeq hle) hE
    linarith
  · rw [S.genAction_apply, S.genAction_apply, dotIntReal_sub_right, S.dotIntReal_basisMap]
    linarith [hκ (S.coordIdx ν)]

/-- **Boundary square-zero identity `∂² = 0`**. -/
@[simp]
theorem multiBoundary_comp_multiBoundary (n : ℤ) :
    (S.multiBoundary (n - 1)).comp (S.multiBoundary n) = 0 := by
  by_cases hn : (n - ((m : ℤ) - 1)) % 2 = 0
  · rw [S.multiBoundary_of_mod_ne_zero (n := n - 1) (by omega), AddMonoidHom.zero_comp]
  · rw [S.multiBoundary_of_mod_ne_zero hn, AddMonoidHom.comp_zero]

@[simp]
theorem multiBoundary_multiBoundary (n : ℤ) (ξ : MultiOscillatorChain m n) :
    S.multiBoundary (n - 1) (S.multiBoundary n ξ) = 0 :=
  DFunLike.congr_fun (S.multiBoundary_comp_multiBoundary n) ξ

/-- Cycle subgroup `ker ∂_n ≤ MultiOscillatorChain m n`. -/
def MultiCycles (n : ℤ) : AddSubgroup (MultiOscillatorChain m n) :=
  (S.multiBoundary n).ker

/-- Boundary subgroup `(im ∂_{n+1}) ≤ MultiCycles n`. -/
def MultiBoundaries (n : ℤ) : AddSubgroup (S.MultiCycles n) :=
  ((S.multiBoundary (n + 1)).range).comap (S.MultiCycles n).subtype

/-- **Multi-oscillator Tate Rabinowitz Floer homology** `H_n = ker ∂_n / im ∂_{n+1}` in degree
`n : ℤ`. -/
abbrev MultiHomology (n : ℤ) : Type :=
  S.MultiCycles n ⧸ S.MultiBoundaries n

/-- Quotient projection `[ξ] ∈ H_n` of a cycle `ξ : S.MultiCycles n`. -/
def multiHomologyMk (n : ℤ) : S.MultiCycles n →+ S.MultiHomology n :=
  QuotientAddGroup.mk' (S.MultiBoundaries n)

theorem multiHomologyMk_surjective (n : ℤ) : Function.Surjective (S.multiHomologyMk n) :=
  QuotientAddGroup.mk'_surjective (S.MultiBoundaries n)

@[simp]
theorem multiHomologyMk_eq_zero_iff (n : ℤ) (ξ : S.MultiCycles n) :
    S.multiHomologyMk n ξ = 0 ↔ ξ.1 ∈ (S.multiBoundary (n + 1)).range :=
  QuotientAddGroup.eq_zero_iff ξ

theorem multiHomologyMk_eq_iff (n : ℤ) (ξ₁ ξ₂ : S.MultiCycles n) :
    S.multiHomologyMk n ξ₁ = S.multiHomologyMk n ξ₂ ↔
      ξ₁.1 - ξ₂.1 ∈ (S.multiBoundary (n + 1)).range := by
  rw [← sub_eq_zero, ← map_sub, S.multiHomologyMk_eq_zero_iff, AddSubgroup.coe_sub]

/-- Every chain in odd-type degree `ν.twoMul + 1` is a cycle. -/
def multiOddCycleOfChain (ν : ShiftedIndex m) :
    MultiOscillatorChain m (ν.twoMul + 1) ≃+ S.MultiCycles (ν.twoMul + 1) where
  toFun ξ := ⟨ξ, by
    change S.multiBoundary (ν.twoMul + 1) ξ = 0
    rw [S.multiBoundary_twoMul_add_one]
    rfl⟩
  invFun ξ := ξ.1
  left_inv _ := rfl
  right_inv ξ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

@[simp]
theorem coe_multiOddCycleOfChain (ν : ShiftedIndex m) (ξ : MultiOscillatorChain m (ν.twoMul + 1)) :
    (S.multiOddCycleOfChain ν ξ).1 = ξ :=
  rfl

/-- Transport isomorphism on `MultiHomology` along a degree equality `n₁ = n₂`. -/
def multiHomologyCast {n₁ n₂ : ℤ} (hn : n₁ = n₂) :
    S.MultiHomology n₁ ≃+ S.MultiHomology n₂ :=
  hn ▸ AddEquiv.refl (S.MultiHomology n₁)

@[simp]
theorem multiHomologyCast_refl (n : ℤ) :
    S.multiHomologyCast (rfl : n = n) = AddEquiv.refl (S.MultiHomology n) :=
  rfl

@[simp]
theorem multiHomologyCast_trans {n₁ n₂ n₃ : ℤ} (h₁₂ : n₁ = n₂) (h₂₃ : n₂ = n₃)
    (α : S.MultiHomology n₁) :
    S.multiHomologyCast h₂₃ (S.multiHomologyCast h₁₂ α) =
      S.multiHomologyCast (h₁₂.trans h₂₃) α := by
  subst h₁₂
  subst h₂₃
  rfl

end BoundaryAndHomology

end MultiOscillatorSpectrum

/-! ### Commuting Shift Operators `𝔘_i` and `ℤ[ℤ^m]` / `ℤ[U]` Module Structures -/

section ShiftOperators

/-- Vector shift isomorphism `𝔘^r : C_n ≃+ C_{n + 2 ζ_r}` sending `ξ ↦ (k ↦ ξ (k - r))`. -/
def multiShiftChain {m : ℕ} (r : Fin m → ℤ) (n : ℤ) :
    MultiOscillatorChain m n ≃+ MultiOscillatorChain m (n + 2 * zetaVec r) where
  toFun ξ k := ξ (k - r)
  invFun ξ k := ξ (k + r)
  left_inv ξ := funext fun k ↦ by simp
  right_inv ξ := funext fun k ↦ by simp
  map_add' _ _ := rfl

@[simp, grind =]
theorem multiShiftChain_apply {m : ℕ} (r : Fin m → ℤ) (n : ℤ)
    (ξ : MultiOscillatorChain m n) (k : Fin m → ℤ) :
    multiShiftChain r n ξ k = ξ (k - r) :=
  rfl

@[simp]
theorem multiShiftChain_symm_apply {m : ℕ} (r : Fin m → ℤ) (n : ℤ)
    (ξ : MultiOscillatorChain m (n + 2 * zetaVec r)) (k : Fin m → ℤ) :
    (multiShiftChain r n).symm ξ k = ξ (k + r) :=
  rfl

@[simp]
theorem multiShiftChain_zero {m : ℕ} (n : ℤ) (ξ : MultiOscillatorChain m n) :
    multiShiftChain (0 : Fin m → ℤ) n ξ =
      multiChainCast (by simp : n = n + 2 * zetaVec (0 : Fin m → ℤ)) ξ := by
  ext k
  rw [multiShiftChain_apply, sub_zero, multiChainCast_apply]

theorem multiShiftChain_add {m : ℕ} (r₁ r₂ : Fin m → ℤ) (n : ℤ)
    (ξ : MultiOscillatorChain m n) :
    multiShiftChain (r₁ + r₂) n ξ =
      multiChainCast (by rw [map_add]; omega)
        (multiShiftChain r₁ (n + 2 * zetaVec r₂) (multiShiftChain r₂ n ξ)) := by
  ext k
  rw [multiShiftChain_apply, multiChainCast_apply, multiShiftChain_apply, multiShiftChain_apply,
    sub_sub, add_comm r₁ r₂]

/-- Coordinate shift operator `𝔘_i : C_n ≃+ C_{n + 2}` corresponding to `stdBasisInt m i`. -/
def multiShiftChainSingle {m : ℕ} (i : Fin m) (n : ℤ) :
    MultiOscillatorChain m n ≃+ MultiOscillatorChain m (n + 2) :=
  (multiShiftChain (stdBasisInt m i) n).trans (multiChainCast (by simp))

@[simp, grind =]
theorem multiShiftChainSingle_apply {m : ℕ} (i : Fin m) (n : ℤ)
    (ξ : MultiOscillatorChain m n) (k : Fin m → ℤ) :
    multiShiftChainSingle i n ξ k = ξ (k - stdBasisInt m i) := by
  rw [multiShiftChainSingle, AddEquiv.trans_apply, multiChainCast_apply, multiShiftChain_apply]

@[simp]
theorem multiShiftChainSingle_multiGenMinus {m : ℕ} (i : Fin m) (ν : ShiftedIndex m)
    (k : Fin m → ℤ) :
    multiShiftChainSingle i (ν.shift (zetaVec k)).twoMul (multiGenMinus ν k) =
      multiChainCast (by simp [ShiftedIndex.twoMul_shift]; omega)
        (multiGenMinus ν (k + stdBasisInt m i)) := by
  ext l
  rw [multiShiftChainSingle_apply, multiChainCast_apply, multiGenMinus_apply, multiGenMinus_apply]
  by_cases hl : l = k + stdBasisInt m i
  · subst hl
    have h1 : k + stdBasisInt m i - stdBasisInt m i = k := add_sub_cancel_right k _
    rw [h1, Pi.single_eq_same, Pi.single_eq_same]
  · have hne : l - stdBasisInt m i ≠ k := fun h ↦ hl (eq_add_of_sub_eq h)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hl]

@[simp]
theorem multiShiftChainSingle_multiGenPlus {m : ℕ} (i : Fin m) (ν : ShiftedIndex m)
    (k : Fin m → ℤ) :
    multiShiftChainSingle i ((ν.shift (zetaVec k)).twoMul + 1) (multiGenPlus ν k) =
      multiChainCast (by simp [ShiftedIndex.twoMul_shift]; omega)
        (multiGenPlus ν (k + stdBasisInt m i)) := by
  ext l
  rw [multiShiftChainSingle_apply, multiChainCast_apply, multiGenPlus_apply, multiGenPlus_apply]
  by_cases hl : l = k + stdBasisInt m i
  · subst hl
    have h1 : k + stdBasisInt m i - stdBasisInt m i = k := add_sub_cancel_right k _
    rw [h1, Pi.single_eq_same, Pi.single_eq_same]
  · have hne : l - stdBasisInt m i ≠ k := fun h ↦ hl (eq_add_of_sub_eq h)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hl]

/-- Commutation of `𝔘_i` and `𝔘_j` on `MultiOscillatorChain m n`. -/
theorem multiShiftChainSingle_comm {m : ℕ} (i j : Fin m) (n : ℤ)
    (ξ : MultiOscillatorChain m n) :
    multiShiftChainSingle i (n + 2) (multiShiftChainSingle j n ξ) =
      multiShiftChainSingle j (n + 2) (multiShiftChainSingle i n ξ) := by
  ext k
  simp only [multiShiftChainSingle_apply]
  rw [sub_sub, sub_sub, add_comm (stdBasisInt m j) (stdBasisInt m i)]

namespace MultiOscillatorSpectrum

section HomologyShiftsAndModules

variable {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)

/-- Commutation `∂ ∘ 𝔘^r = 𝔘^r ∘ ∂` on `MultiOscillatorChain m n`. -/
theorem multiBoundary_multiShiftChain (r : Fin m → ℤ) (n : ℤ) (ξ : MultiOscillatorChain m n) :
    S.multiBoundary (n + 2 * zetaVec r) (multiShiftChain r n ξ) =
      multiChainCast (by omega) (multiShiftChain r (n - 1) (S.multiBoundary n ξ)) := by
  ext k
  rw [multiChainCast_apply, multiShiftChain_apply]
  by_cases hn : (n - ((m : ℤ) - 1)) % 2 = 0
  · have hnr : ((n + 2 * zetaVec r) - ((m : ℤ) - 1)) % 2 = 0 := by omega
    rw [multiBoundary_def, ite_eq_left_iff.mpr fun h ↦ absurd hnr h,
      multiBoundary_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    rw [evenIndexOfDeg_add_two_mul, ShiftedIndex.shift_shift, map_sub,
      show zetaVec r + (-zetaVec k - 1) = -(zetaVec k - zetaVec r) - 1 by omega]
    simp only [multiShiftChain_apply]
    have hidx : k + S.basisMap ((evenIndexOfDeg m n).shift (-(zetaVec k - zetaVec r) - 1)) - r =
        (k - r) +
          S.basisMap ((evenIndexOfDeg m n).shift (-(zetaVec k - zetaVec r) - 1)) := by
      abel
    rw [hidx]
  · have hnr : ((n + 2 * zetaVec r) - ((m : ℤ) - 1)) % 2 ≠ 0 := by omega
    rw [S.multiBoundary_of_mod_ne_zero hnr, S.multiBoundary_of_mod_ne_zero hn]
    rfl

/-- Commutation `∂ ∘ 𝔘_i = 𝔘_i ∘ ∂` on `MultiOscillatorChain m n`. -/
theorem multiBoundary_multiShiftChainSingle (i : Fin m) (n : ℤ)
    (ξ : MultiOscillatorChain m n) :
    S.multiBoundary (n + 2) (multiShiftChainSingle i n ξ) =
      multiChainCast (by omega) (multiShiftChainSingle i (n - 1) (S.multiBoundary n ξ)) := by
  have h1 := S.multiBoundary_multiShiftChain (stdBasisInt m i) n ξ
  have hz : zetaVec (stdBasisInt m i) = 1 := zetaVec_stdBasisInt i
  have hdeg : n + 2 * zetaVec (stdBasisInt m i) = n + 2 := by rw [hz]; omega
  ext k
  have h1k := congrFun h1 k
  rw [multiChainCast_apply, multiShiftChain_apply] at h1k
  rw [multiChainCast_apply, multiShiftChainSingle_apply]
  clear h1
  have hlhs : S.multiBoundary (n + 2) (multiShiftChainSingle i n ξ) k =
      S.multiBoundary (n + 2 * zetaVec (stdBasisInt m i))
        (multiShiftChain (stdBasisInt m i) n ξ) k := by
    have hs : multiShiftChainSingle i n ξ =
        multiChainCast hdeg (multiShiftChain (stdBasisInt m i) n ξ) := rfl
    rw [hs]
    have hbd : ∀ (a b : ℤ) (hab : a = b) (η : MultiOscillatorChain m a),
        S.multiBoundary b (multiChainCast hab η) k = S.multiBoundary a η k := by
      rintro a _ rfl _; rfl
    exact hbd _ _ hdeg _
  rw [hlhs]
  exact h1k

/-- Cycle map induced by `multiShiftChain r n`. -/
def multiCyclesShiftHom (r : Fin m → ℤ) (n : ℤ) :
    S.MultiCycles n →+ S.MultiCycles (n + 2 * zetaVec r) where
  toFun ξ := ⟨multiShiftChain r n ξ.1, by
    change S.multiBoundary (n + 2 * zetaVec r) (multiShiftChain r n ξ.1) = 0
    have hξ : S.multiBoundary n ξ.1 = 0 := ξ.2
    rw [S.multiBoundary_multiShiftChain, hξ, map_zero]
    ext k
    rw [multiChainCast_apply, Pi.zero_apply]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Membership preservation for `multiCyclesShiftHom` on `MultiBoundaries`. -/
theorem multiCyclesShiftHom_mem_boundaries (r : Fin m → ℤ) (n : ℤ)
    {ξ : S.MultiCycles n} (hξ : ξ ∈ S.MultiBoundaries n) :
    S.multiCyclesShiftHom r n ξ ∈ S.MultiBoundaries (n + 2 * zetaVec r) := by
  obtain ⟨ζ, hζ⟩ := hξ
  refine ⟨multiChainCast (by omega : (n + 1) + 2 * zetaVec r = n + 2 * zetaVec r + 1)
    (multiShiftChain r (n + 1) ζ), ?_⟩
  have hdeg : (n + 1) + 2 * zetaVec r = n + 2 * zetaVec r + 1 := by omega
  change S.multiBoundary (n + 2 * zetaVec r + 1)
    (multiChainCast hdeg (multiShiftChain r (n + 1) ζ)) = multiShiftChain r n ξ.1
  have hbd : ∀ (a b : ℤ) (hab : a = b) (η : MultiOscillatorChain m a),
      S.multiBoundary b (multiChainCast hab η) =
        multiChainCast (by omega : a - 1 = b - 1) (S.multiBoundary a η) := by
    rintro a _ rfl η; rfl
  rw [hbd, S.multiBoundary_multiShiftChain, hζ]
  ext k
  simp [multiChainCast_apply]

/-- Homology shift homomorphism underlying `S.multiShiftHomology`. -/
def multiShiftHomologyHom (r : Fin m → ℤ) (n : ℤ) :
    S.MultiHomology n →+ S.MultiHomology (n + 2 * zetaVec r) :=
  QuotientAddGroup.map (S.MultiBoundaries n) (S.MultiBoundaries (n + 2 * zetaVec r))
    (S.multiCyclesShiftHom r n) (fun _ h ↦ S.multiCyclesShiftHom_mem_boundaries r n h)

private theorem multiHomologyCast_mk {n₁ n₂ : ℤ} (hn : n₁ = n₂) (ξ : S.MultiCycles n₁) :
    S.multiHomologyCast hn (S.multiHomologyMk n₁ ξ) =
      S.multiHomologyMk n₂ (hn ▸ ξ) := by
  subst hn
  rfl

private theorem multiShiftHomologyHom_zero (n : ℤ) (α : S.MultiHomology n) :
    S.multiShiftHomologyHom (0 : Fin m → ℤ) n α =
      S.multiHomologyCast (by simp : n = n + 2 * zetaVec (0 : Fin m → ℤ)) α := by
  have hn0 : n + 2 * zetaVec (0 : Fin m → ℤ) = n := by simp
  obtain ⟨ξ, rfl⟩ := S.multiHomologyMk_surjective n α
  rw [S.multiHomologyCast_mk hn0.symm]
  have heq : S.multiShiftHomologyHom (0 : Fin m → ℤ) n (S.multiHomologyMk n ξ) =
      S.multiHomologyMk (n + 2 * zetaVec (0 : Fin m → ℤ)) (S.multiCyclesShiftHom 0 n ξ) := rfl
  rw [heq]
  refine congrArg (S.multiHomologyMk _) (Subtype.ext ?_)
  have hval : ∀ (a b : ℤ) (hab : a = b) (η : S.MultiCycles a) (k : Fin m → ℤ),
      (hab ▸ η : S.MultiCycles b).1 k = η.1 k := by
    rintro a _ rfl _ _; rfl
  ext k
  rw [hval _ _ hn0.symm]
  simp [multiCyclesShiftHom]

private theorem multiShiftHomologyHom_comp (r₁ r₂ : Fin m → ℤ) (n : ℤ)
    (α : S.MultiHomology n) :
    S.multiShiftHomologyHom r₁ (n + 2 * zetaVec r₂) (S.multiShiftHomologyHom r₂ n α) =
      S.multiHomologyCast (by rw [map_add]; omega)
        (S.multiShiftHomologyHom (r₁ + r₂) n α) := by
  have hdeg : n + 2 * zetaVec (r₁ + r₂) = (n + 2 * zetaVec r₂) + 2 * zetaVec r₁ := by
    rw [map_add]; omega
  obtain ⟨ξ, rfl⟩ := S.multiHomologyMk_surjective n α
  have heq1 : S.multiShiftHomologyHom r₁ (n + 2 * zetaVec r₂)
      (S.multiShiftHomologyHom r₂ n (S.multiHomologyMk n ξ)) =
      S.multiHomologyMk ((n + 2 * zetaVec r₂) + 2 * zetaVec r₁)
        (S.multiCyclesShiftHom r₁ (n + 2 * zetaVec r₂) (S.multiCyclesShiftHom r₂ n ξ)) := rfl
  have heq2 : S.multiShiftHomologyHom (r₁ + r₂) n (S.multiHomologyMk n ξ) =
      S.multiHomologyMk (n + 2 * zetaVec (r₁ + r₂)) (S.multiCyclesShiftHom (r₁ + r₂) n ξ) := rfl
  rw [heq1, heq2, S.multiHomologyCast_mk hdeg]
  refine congrArg (S.multiHomologyMk _) (Subtype.ext ?_)
  have hval : ∀ (a b : ℤ) (hab : a = b) (η : S.MultiCycles a),
      ((hab ▸ η : S.MultiCycles b).1 : (Fin m → ℤ) → ℤ) = (η.1 : (Fin m → ℤ) → ℤ) := by
    rintro a _ rfl _; rfl
  change ((S.multiCyclesShiftHom r₁ (n + 2 * zetaVec r₂)
      (S.multiCyclesShiftHom r₂ n ξ)).1 : (Fin m → ℤ) → ℤ) =
    ((hdeg ▸ S.multiCyclesShiftHom (r₁ + r₂) n ξ :
      S.MultiCycles ((n + 2 * zetaVec r₂) + 2 * zetaVec r₁)).1 : (Fin m → ℤ) → ℤ)
  rw [hval]
  ext k
  simp only [multiCyclesShiftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    multiShiftChain_apply]
  rw [sub_sub, add_comm r₁ r₂]

lemma multiShiftHomologyHom_left_inv (r : Fin m → ℤ) (n : ℤ)
    (α : S.MultiHomology n) :
    S.multiHomologyCast (by rw [map_neg]; omega : (n + 2 * zetaVec r) + 2 * zetaVec (-r) = n)
      (S.multiShiftHomologyHom (-r) (n + 2 * zetaVec r) (S.multiShiftHomologyHom r n α)) =
      α := by
  obtain ⟨ξ, rfl⟩ := S.multiHomologyMk_surjective n α
  change S.multiHomologyCast (by rw [map_neg]; omega : (n + 2 * zetaVec r) + 2 * zetaVec (-r) = n)
      (S.multiHomologyMk ((n + 2 * zetaVec r) + 2 * zetaVec (-r))
        (S.multiCyclesShiftHom (-r) (n + 2 * zetaVec r) (S.multiCyclesShiftHom r n ξ))) =
    S.multiHomologyMk n ξ
  rw [S.multiHomologyCast_mk]
  refine congrArg (S.multiHomologyMk n) (Subtype.ext ?_)
  have hval : ∀ (a b : ℤ) (hab : a = b) (η : S.MultiCycles a) (k : Fin m → ℤ),
      (hab ▸ η : S.MultiCycles b).1 k = η.1 k := by rintro a _ rfl _ _; rfl
  ext k
  rw [hval]
  change ξ.1 (k - -r - r) = ξ.1 k
  simp

lemma multiShiftHomologyHom_right_inv (r : Fin m → ℤ) (n : ℤ)
    (α : S.MultiHomology (n + 2 * zetaVec r)) :
    S.multiShiftHomologyHom r n
      (S.multiHomologyCast (by rw [map_neg]; omega : (n + 2 * zetaVec r) + 2 * zetaVec (-r) = n)
        (S.multiShiftHomologyHom (-r) (n + 2 * zetaVec r) α)) = α := by
  obtain ⟨ξ, rfl⟩ := S.multiHomologyMk_surjective (n + 2 * zetaVec r) α
  have hdeg1 : (n + 2 * zetaVec r) + 2 * zetaVec (-r) = n := by rw [map_neg]; omega
  have hcast : S.multiShiftHomologyHom r n
      (S.multiHomologyCast hdeg1
        (S.multiShiftHomologyHom (-r) (n + 2 * zetaVec r)
          (S.multiHomologyMk (n + 2 * zetaVec r) ξ))) =
      S.multiHomologyMk (n + 2 * zetaVec r)
        (S.multiCyclesShiftHom r n
          (hdeg1 ▸ (S.multiCyclesShiftHom (-r) (n + 2 * zetaVec r) ξ))) := by
    change S.multiShiftHomologyHom r n
      (S.multiHomologyCast hdeg1
        (S.multiHomologyMk ((n + 2 * zetaVec r) + 2 * zetaVec (-r)) _)) = _
    rw [S.multiHomologyCast_mk hdeg1]
    rfl
  rw [hcast]
  refine congrArg (S.multiHomologyMk (n + 2 * zetaVec r)) (Subtype.ext ?_)
  have hval : ∀ (a b : ℤ) (hab : a = b) (η : S.MultiCycles a) (k : Fin m → ℤ),
      (hab ▸ η : S.MultiCycles b).1 k = η.1 k := by rintro a _ rfl _ _; rfl
  ext k
  change (hdeg1 ▸ (S.multiCyclesShiftHom (-r) (n + 2 * zetaVec r) ξ) : S.MultiCycles n).1
      (k - r) = ξ.1 k
  rw [hval]
  change ξ.1 (k - r - -r) = ξ.1 k
  simp

/-- **Vector homology shift isomorphism**
`𝔲^r : S.MultiHomology n ≃+ S.MultiHomology (n + 2 ζ_r)`. -/
def multiShiftHomology (r : Fin m → ℤ) (n : ℤ) :
    S.MultiHomology n ≃+ S.MultiHomology (n + 2 * zetaVec r) where
  toFun := S.multiShiftHomologyHom r n
  invFun α := S.multiHomologyCast (by rw [map_neg]; omega)
    (S.multiShiftHomologyHom (-r) (n + 2 * zetaVec r) α)
  left_inv := S.multiShiftHomologyHom_left_inv r n
  right_inv := S.multiShiftHomologyHom_right_inv r n
  map_add' := map_add _

@[simp]
theorem multiShiftHomology_mk (r : Fin m → ℤ) (n : ℤ) (ξ : S.MultiCycles n) :
    S.multiShiftHomology r n (S.multiHomologyMk n ξ) =
      S.multiHomologyMk (n + 2 * zetaVec r) (S.multiCyclesShiftHom r n ξ) :=
  rfl

@[simp]
theorem multiShiftHomology_zero (n : ℤ) (α : S.MultiHomology n) :
    S.multiShiftHomology (0 : Fin m → ℤ) n α =
      S.multiHomologyCast (by simp) α :=
  S.multiShiftHomologyHom_zero n α

theorem multiShiftHomology_add (r₁ r₂ : Fin m → ℤ) (n : ℤ) (α : S.MultiHomology n) :
    S.multiShiftHomology (r₁ + r₂) n α =
      S.multiHomologyCast (by rw [map_add]; omega)
        (S.multiShiftHomology r₁ (n + 2 * zetaVec r₂) (S.multiShiftHomology r₂ n α)) := by
  have hdeg : n + 2 * zetaVec (r₁ + r₂) = (n + 2 * zetaVec r₂) + 2 * zetaVec r₁ := by
    rw [map_add]; omega
  obtain ⟨ξ, rfl⟩ := S.multiHomologyMk_surjective n α
  change S.multiHomologyMk (n + 2 * zetaVec (r₁ + r₂)) (S.multiCyclesShiftHom (r₁ + r₂) n ξ) =
    S.multiHomologyCast hdeg.symm
      (S.multiHomologyMk ((n + 2 * zetaVec r₂) + 2 * zetaVec r₁)
        (S.multiCyclesShiftHom r₁ (n + 2 * zetaVec r₂) (S.multiCyclesShiftHom r₂ n ξ)))
  rw [S.multiHomologyCast_mk hdeg.symm]
  refine congrArg (S.multiHomologyMk (n + 2 * zetaVec (r₁ + r₂))) (Subtype.ext ?_)
  have hval : ∀ (a b : ℤ) (hab : a = b) (η : S.MultiCycles a) (k : Fin m → ℤ),
      (hab ▸ η : S.MultiCycles b).1 k = η.1 k := by rintro a _ rfl _ _; rfl
  ext k
  rw [hval]
  change ξ.1 (k - (r₁ + r₂)) = ξ.1 (k - r₁ - r₂)
  rw [sub_add_eq_sub_sub]

/-- Single-coordinate homology shift `𝔲_i : H_n ≃+ H_{n+2}`. -/
def multiShiftHomologySingle (i : Fin m) (n : ℤ) :
    S.MultiHomology n ≃+ S.MultiHomology (n + 2) :=
  (S.multiShiftHomology (stdBasisInt m i) n).trans (S.multiHomologyCast (by simp))

@[simp]
theorem multiShiftHomologySingle_mk (i : Fin m) (n : ℤ) (ξ : S.MultiCycles n) :
    S.multiShiftHomologySingle i n (S.multiHomologyMk n ξ) =
      S.multiHomologyMk (n + 2) ⟨multiShiftChainSingle i n ξ.1, by
        change S.multiBoundary (n + 2) (multiShiftChainSingle i n ξ.1) = 0
        have hξ : S.multiBoundary n ξ.1 = 0 := ξ.2
        rw [S.multiBoundary_multiShiftChainSingle, hξ, map_zero]
        ext k
        rw [multiChainCast_apply, Pi.zero_apply]⟩ := by
  dsimp only [multiShiftHomologySingle, AddEquiv.trans_apply]
  rw [multiShiftHomology_mk, S.multiHomologyCast_mk]
  refine congrArg (S.multiHomologyMk (n + 2)) (Subtype.ext ?_)
  have hn : n + 2 * zetaVec (stdBasisInt m i) = n + 2 := by simp
  have hcast : ∀ (a b : ℤ) (h : a = b) (η : S.MultiCycles a) (k : Fin m → ℤ),
      (h ▸ η : S.MultiCycles b).1 k = η.1 k := by
    rintro a _ rfl _ _; rfl
  ext k
  rw [hcast _ _ hn]
  change (multiShiftChain (stdBasisInt m i) n ξ.1) k = (multiShiftChainSingle i n ξ.1) k
  rw [multiShiftChain_apply, multiShiftChainSingle_apply]

/-- Total chain shift endomorphism `𝔘^r` on `⨁ n : ℤ, MultiOscillatorChain m n`. -/
def multiChainTotalShift (m : ℕ) (r : Fin m → ℤ) :
    (⨁ n : ℤ, MultiOscillatorChain m n) →ₗ[ℤ] (⨁ n : ℤ, MultiOscillatorChain m n) :=
  (DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (MultiOscillatorChain m) (n + 2 * zetaVec r)).comp
      (multiShiftChain r n).toAddMonoidHom).toIntLinearMap

@[simp]
theorem multiChainTotalShift_of (m : ℕ) (r : Fin m → ℤ) (n : ℤ)
    (ξ : MultiOscillatorChain m n) :
    multiChainTotalShift m r (DirectSum.of (MultiOscillatorChain m) n ξ) =
      DirectSum.of (MultiOscillatorChain m) (n + 2 * zetaVec r) (multiShiftChain r n ξ) := by
  dsimp only [multiChainTotalShift, AddMonoidHom.coe_toIntLinearMap]
  rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]

private theorem directSum_of_multiChainCast {m : ℕ} {n₁ n₂ : ℤ} (h : n₁ = n₂)
    (ξ : MultiOscillatorChain m n₁) :
    DirectSum.of (MultiOscillatorChain m) n₂ (multiChainCast h ξ) =
      DirectSum.of (MultiOscillatorChain m) n₁ ξ := by
  subst h
  rfl

@[simp]
theorem multiChainTotalShift_zero (m : ℕ) : multiChainTotalShift m 0 = LinearMap.id := by
  apply LinearMap.toAddMonoidHom_injective
  refine DirectSum.addHom_ext fun n ξ ↦ ?_
  change multiChainTotalShift m 0 (DirectSum.of (MultiOscillatorChain m) n ξ) =
    DirectSum.of (MultiOscillatorChain m) n ξ
  rw [multiChainTotalShift_of, multiShiftChain_zero, directSum_of_multiChainCast]

theorem multiChainTotalShift_add (m : ℕ) (r₁ r₂ : Fin m → ℤ) :
    multiChainTotalShift m (r₁ + r₂) =
      (multiChainTotalShift m r₁).comp (multiChainTotalShift m r₂) := by
  apply LinearMap.toAddMonoidHom_injective
  refine DirectSum.addHom_ext fun n ξ ↦ ?_
  change multiChainTotalShift m (r₁ + r₂) (DirectSum.of (MultiOscillatorChain m) n ξ) =
    multiChainTotalShift m r₁
      (multiChainTotalShift m r₂ (DirectSum.of (MultiOscillatorChain m) n ξ))
  rw [multiChainTotalShift_of, multiChainTotalShift_of, multiChainTotalShift_of,
    multiShiftChain_add, directSum_of_multiChainCast]

/-- Group homomorphism `Multiplicative (Fin m → ℤ) →* End_ℤ(⨁ n, C_n)`. -/
def multiChainShiftMonoidHom (m : ℕ) :
    Multiplicative (Fin m → ℤ) →* Module.End ℤ (⨁ n : ℤ, MultiOscillatorChain m n) where
  toFun g := multiChainTotalShift m (Multiplicative.toAdd g)
  map_one' := multiChainTotalShift_zero m
  map_mul' g₁ g₂ := multiChainTotalShift_add m (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂)

lemma commute_intCastRingHom_end {M : Type*} [AddCommGroup M] (c : ℤ)
    (f : Module.End ℤ M) :
    Commute (Int.castRingHom (Module.End ℤ M) c) f := by
  ext x
  simp

/-- Group-ring homomorphism `AddMonoidAlgebra ℤ (Fin m → ℤ) →+* End_ℤ(⨁ n, C_n)`. -/
def multiChainAddGroupRingHom (m : ℕ) :
    AddMonoidAlgebra ℤ (Fin m → ℤ) →+*
      Module.End ℤ (⨁ n : ℤ, MultiOscillatorChain m n) :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _) (multiChainShiftMonoidHom m)
    (fun c _ ↦ commute_intCastRingHom_end c _)

/-- **`ℤ[ℤ^m]`-module structure** on the total chain complex `⨁ n : ℤ, MultiOscillatorChain m n`. -/
instance instModuleAddMonoidAlgebraMultiChain (m : ℕ) :
    Module (AddMonoidAlgebra ℤ (Fin m → ℤ)) (⨁ n : ℤ, MultiOscillatorChain m n) :=
  Module.compHom (⨁ n : ℤ, MultiOscillatorChain m n) (multiChainAddGroupRingHom m)

@[simp]
theorem addMonoidAlgebra_multiChain_single_smul_of {m : ℕ} (r : Fin m → ℤ) (c n : ℤ)
    (ξ : MultiOscillatorChain m n) :
    (AddMonoidAlgebra.single r c : AddMonoidAlgebra ℤ (Fin m → ℤ)) •
        DirectSum.of (MultiOscillatorChain m) n ξ =
      c • DirectSum.of (MultiOscillatorChain m) (n + 2 * zetaVec r) (multiShiftChain r n ξ) := by
  change multiChainAddGroupRingHom m (AddMonoidAlgebra.single r c)
      (DirectSum.of (MultiOscillatorChain m) n ξ) = _
  rw [multiChainAddGroupRingHom, AddMonoidAlgebra.liftNCRingHom_single, mul_apply_eq_comp]
  change (Int.castRingHom (Module.End ℤ (⨁ j : ℤ, MultiOscillatorChain m j)) c)
      (multiChainTotalShift m r (DirectSum.of (MultiOscillatorChain m) n ξ)) = _
  rw [multiChainTotalShift_of]
  simp

/-- Total homology shift endomorphism `𝔘^r` on `⨁ n : ℤ, S.MultiHomology n`. -/
def multiTotalShift (r : Fin m → ℤ) :
    (⨁ n : ℤ, S.MultiHomology n) →ₗ[ℤ] (⨁ n : ℤ, S.MultiHomology n) :=
  (DirectSum.toAddMonoid fun n ↦
    (DirectSum.of S.MultiHomology (n + 2 * zetaVec r)).comp
      (S.multiShiftHomology r n).toAddMonoidHom).toIntLinearMap

@[simp]
theorem multiTotalShift_of (r : Fin m → ℤ) (n : ℤ) (α : S.MultiHomology n) :
    S.multiTotalShift r (DirectSum.of S.MultiHomology n α) =
      DirectSum.of S.MultiHomology (n + 2 * zetaVec r) (S.multiShiftHomology r n α) := by
  dsimp only [multiTotalShift, AddMonoidHom.coe_toIntLinearMap]
  rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]

private theorem directSum_of_multiHomologyCast {n₁ n₂ : ℤ} (h : n₁ = n₂)
    (α : S.MultiHomology n₁) :
    DirectSum.of S.MultiHomology n₂ (S.multiHomologyCast h α) =
      DirectSum.of S.MultiHomology n₁ α := by
  subst h
  rfl

@[simp]
theorem multiTotalShift_zero : S.multiTotalShift 0 = LinearMap.id := by
  apply LinearMap.toAddMonoidHom_injective
  refine DirectSum.addHom_ext fun n α ↦ ?_
  change S.multiTotalShift 0 (DirectSum.of S.MultiHomology n α) =
    DirectSum.of S.MultiHomology n α
  rw [multiTotalShift_of, multiShiftHomology_zero, directSum_of_multiHomologyCast]

theorem multiTotalShift_add (r₁ r₂ : Fin m → ℤ) :
    S.multiTotalShift (r₁ + r₂) = (S.multiTotalShift r₁).comp (S.multiTotalShift r₂) := by
  apply LinearMap.toAddMonoidHom_injective
  refine DirectSum.addHom_ext fun n α ↦ ?_
  change S.multiTotalShift (r₁ + r₂) (DirectSum.of S.MultiHomology n α) =
    S.multiTotalShift r₁ (S.multiTotalShift r₂ (DirectSum.of S.MultiHomology n α))
  rw [multiTotalShift_of, multiTotalShift_of, multiTotalShift_of, multiShiftHomology_add,
    directSum_of_multiHomologyCast]

/-- Group homomorphism `Multiplicative (Fin m → ℤ) →* End_ℤ(⨁ n, H_n)`. -/
def multiShiftMonoidHom :
    Multiplicative (Fin m → ℤ) →* Module.End ℤ (⨁ n : ℤ, S.MultiHomology n) where
  toFun g := S.multiTotalShift (Multiplicative.toAdd g)
  map_one' := S.multiTotalShift_zero
  map_mul' g₁ g₂ := S.multiTotalShift_add (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂)

/-- Group-ring homomorphism `AddMonoidAlgebra ℤ (Fin m → ℤ) →+* End_ℤ(⨁ n, H_n)`. -/
def multiHomologyAddGroupRingHom :
    AddMonoidAlgebra ℤ (Fin m → ℤ) →+* Module.End ℤ (⨁ n : ℤ, S.MultiHomology n) :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _) S.multiShiftMonoidHom
    (fun c _ ↦ commute_intCastRingHom_end c _)

/-- Group-ring homomorphism `MonoidAlgebra ℤ (Multiplicative (Fin m → ℤ)) →+* End_ℤ(⨁ n, H_n)`. -/
def multiHomologyGroupRingHom :
    MonoidAlgebra ℤ (Multiplicative (Fin m → ℤ)) →+*
      Module.End ℤ (⨁ n : ℤ, S.MultiHomology n) :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom _) S.multiShiftMonoidHom
    (fun c _ ↦ commute_intCastRingHom_end c _)

/-- **`ℤ[ℤ^m]`-module structure (`AddMonoidAlgebra ℤ (Fin m → ℤ)`)** on the total homology
`⨁ n : ℤ, S.MultiHomology n`. -/
instance instModuleAddMonoidAlgebraMultiHomology :
    Module (AddMonoidAlgebra ℤ (Fin m → ℤ)) (⨁ n : ℤ, S.MultiHomology n) :=
  Module.compHom (⨁ n : ℤ, S.MultiHomology n) S.multiHomologyAddGroupRingHom

/-- **`ℤ[ℤ^m]`-module structure (`MonoidAlgebra ℤ (Multiplicative (Fin m → ℤ))`)** on the total
homology `⨁ n : ℤ, S.MultiHomology n`. -/
instance instModuleMonoidAlgebraMultiHomology :
    Module (MonoidAlgebra ℤ (Multiplicative (Fin m → ℤ)))
      (⨁ n : ℤ, S.MultiHomology n) :=
  Module.compHom (⨁ n : ℤ, S.MultiHomology n) S.multiHomologyGroupRingHom

@[simp]
theorem addMonoidAlgebra_multiHomology_single_smul_of (r : Fin m → ℤ) (c n : ℤ)
    (α : S.MultiHomology n) :
    (AddMonoidAlgebra.single r c : AddMonoidAlgebra ℤ (Fin m → ℤ)) •
        DirectSum.of S.MultiHomology n α =
      c • DirectSum.of S.MultiHomology (n + 2 * zetaVec r) (S.multiShiftHomology r n α) := by
  change S.multiHomologyAddGroupRingHom (AddMonoidAlgebra.single r c)
      (DirectSum.of S.MultiHomology n α) = _
  rw [multiHomologyAddGroupRingHom, AddMonoidAlgebra.liftNCRingHom_single, mul_apply_eq_comp]
  change (Int.castRingHom (Module.End ℤ (⨁ j : ℤ, S.MultiHomology j)) c)
      (S.multiTotalShift r (DirectSum.of S.MultiHomology n α)) = _
  rw [multiTotalShift_of]
  simp

@[simp]
theorem monoidAlgebra_multiHomology_single_smul_of (r : Fin m → ℤ) (c n : ℤ)
    (α : S.MultiHomology n) :
    (MonoidAlgebra.single (Multiplicative.ofAdd r) c :
        MonoidAlgebra ℤ (Multiplicative (Fin m → ℤ))) •
        DirectSum.of S.MultiHomology n α =
      c • DirectSum.of S.MultiHomology (n + 2 * zetaVec r) (S.multiShiftHomology r n α) := by
  change S.multiHomologyGroupRingHom (MonoidAlgebra.single (Multiplicative.ofAdd r) c)
      (DirectSum.of S.MultiHomology n α) = _
  rw [multiHomologyGroupRingHom, MonoidAlgebra.liftNCRingHom_single, mul_apply_eq_comp]
  change (Int.castRingHom (Module.End ℤ (⨁ j : ℤ, S.MultiHomology j)) c)
      (S.multiTotalShift r (DirectSum.of S.MultiHomology n α)) = _
  rw [multiTotalShift_of]
  simp

/-- Degree-preserving chain shift `𝔘^u : C_n ≃+ C_n` for `u ∈ U = {k | ζ_k = 0}`. -/
def zeroSumShiftChain {m : ℕ} (u : ZeroSumSubgroup m) (n : ℤ) :
    MultiOscillatorChain m n ≃+ MultiOscillatorChain m n :=
  (multiShiftChain u.1 n).trans
    (multiChainCast (by rw [mem_zeroSumSubgroup_iff.mp u.2]; omega))

@[simp, grind =]
theorem zeroSumShiftChain_apply {m : ℕ} (u : ZeroSumSubgroup m) (n : ℤ)
    (ξ : MultiOscillatorChain m n) (k : Fin m → ℤ) :
    zeroSumShiftChain u n ξ k = ξ (k - u.1) := by
  rw [zeroSumShiftChain, AddEquiv.trans_apply, multiChainCast_apply, multiShiftChain_apply]

/-- Monoid homomorphism underlying the `ℤ[U]`-action on `MultiOscillatorChain m n`. -/
def zeroSumChainMonoidHom (m : ℕ) (n : ℤ) :
    Multiplicative (ZeroSumSubgroup m) →* Module.End ℤ (MultiOscillatorChain m n) where
  toFun g := (zeroSumShiftChain (Multiplicative.toAdd g) n).toAddMonoidHom.toIntLinearMap
  map_one' := by
    apply LinearMap.toAddMonoidHom_injective
    ext ξ k
    simp [zeroSumShiftChain_apply]
  map_mul' g₁ g₂ := by
    apply LinearMap.toAddMonoidHom_injective
    ext ξ k
    change (zeroSumShiftChain (Multiplicative.toAdd (g₁ * g₂)) n) ξ k =
      (zeroSumShiftChain (Multiplicative.toAdd g₁) n)
        ((zeroSumShiftChain (Multiplicative.toAdd g₂) n) ξ) k
    simp only [zeroSumShiftChain_apply]
    change ξ (k - ((Multiplicative.toAdd g₁).1 + (Multiplicative.toAdd g₂).1)) =
      ξ (k - (Multiplicative.toAdd g₁).1 - (Multiplicative.toAdd g₂).1)
    rw [sub_sub]

/-- Group-ring homomorphism `ℤ[U] →+* End_ℤ(C_n)`. -/
def multiChainZeroSumGroupRingHom (m : ℕ) (n : ℤ) :
    MonoidAlgebra ℤ (Multiplicative (ZeroSumSubgroup m)) →+*
      Module.End ℤ (MultiOscillatorChain m n) :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom _) (zeroSumChainMonoidHom m n)
    (fun c f ↦ by
      ext x k
      change (c : ℤ) * ((zeroSumChainMonoidHom m n f) x k) =
        (zeroSumChainMonoidHom m n f) (fun j ↦ (c : ℤ) * x j) k
      simp [zeroSumChainMonoidHom, zeroSumShiftChain_apply])

/-- **`ℤ[U]`-module structure** on each degree `MultiOscillatorChain m n`. -/
instance instModuleZeroSumChain (m : ℕ) (n : ℤ) :
    Module (MonoidAlgebra ℤ (Multiplicative (ZeroSumSubgroup m)))
      (MultiOscillatorChain m n) :=
  Module.compHom (MultiOscillatorChain m n) (multiChainZeroSumGroupRingHom m n)

/-- Degree-preserving homology shift `𝔲^u : H_n ≃+ H_n` for `u ∈ U`. -/
def zeroSumShiftHomology (u : ZeroSumSubgroup m) (n : ℤ) :
    S.MultiHomology n ≃+ S.MultiHomology n :=
  (S.multiShiftHomology u.1 n).trans
    (S.multiHomologyCast (by rw [mem_zeroSumSubgroup_iff.mp u.2]; omega))

@[simp]
theorem zeroSumShiftHomology_mk (u : ZeroSumSubgroup m) (n : ℤ) (ξ : S.MultiCycles n) :
    S.zeroSumShiftHomology u n (S.multiHomologyMk n ξ) =
      S.multiHomologyMk n ⟨zeroSumShiftChain u n ξ.1, by
        change S.multiBoundary n (zeroSumShiftChain u n ξ.1) = 0
        have hu : n + 2 * zetaVec u.1 = n := by
          rw [mem_zeroSumSubgroup_iff.mp u.2]; omega
        have hbd := S.multiBoundary_multiShiftChain u.1 n ξ.1
        have hξ : S.multiBoundary n ξ.1 = 0 := ξ.2
        rw [hξ, map_zero] at hbd
        ext k
        have hk := congrFun hbd k
        rw [multiChainCast_apply, Pi.zero_apply] at hk
        clear hbd
        change S.multiBoundary n (multiChainCast hu (multiShiftChain u.1 n ξ.1)) k = 0
        have hcast : ∀ (a b : ℤ) (h : a = b) (η : MultiOscillatorChain m a),
            S.multiBoundary b (multiChainCast h η) k =
              S.multiBoundary a η k := by
          rintro a _ rfl _; rfl
        rw [hcast _ _ hu, hk]⟩ := by
  dsimp only [zeroSumShiftHomology, AddEquiv.trans_apply]
  rw [multiShiftHomology_mk, S.multiHomologyCast_mk]
  refine congrArg (S.multiHomologyMk n) (Subtype.ext ?_)
  have hu : n + 2 * zetaVec u.1 = n := by rw [mem_zeroSumSubgroup_iff.mp u.2]; omega
  have hcast : ∀ (a b : ℤ) (h : a = b) (η : S.MultiCycles a) (k : Fin m → ℤ),
      (h ▸ η : S.MultiCycles b).1 k = η.1 k := by
    rintro a _ rfl _ _; rfl
  ext k
  rw [hcast _ _ hu]
  change (multiShiftChain u.1 n ξ.1) k = (zeroSumShiftChain u n ξ.1) k
  rw [multiShiftChain_apply, zeroSumShiftChain_apply]

/-- Monoid homomorphism underlying the `ℤ[U]`-action on `S.MultiHomology n`. -/
def zeroSumHomologyMonoidHom (n : ℤ) :
    Multiplicative (ZeroSumSubgroup m) →* Module.End ℤ (S.MultiHomology n) where
  toFun g := (S.zeroSumShiftHomology (Multiplicative.toAdd g) n).toAddMonoidHom.toIntLinearMap
  map_one' := by
    apply LinearMap.toAddMonoidHom_injective
    refine AddMonoidHom.ext fun α ↦ ?_
    obtain ⟨ξ, rfl⟩ := S.multiHomologyMk_surjective n α
    change S.zeroSumShiftHomology 0 n (S.multiHomologyMk n ξ) = S.multiHomologyMk n ξ
    rw [zeroSumShiftHomology_mk]
    refine congrArg (S.multiHomologyMk n) (Subtype.ext ?_)
    ext k
    simp [zeroSumShiftChain_apply]
  map_mul' g₁ g₂ := by
    apply LinearMap.toAddMonoidHom_injective
    refine AddMonoidHom.ext fun α ↦ ?_
    obtain ⟨ξ, rfl⟩ := S.multiHomologyMk_surjective n α
    change S.zeroSumShiftHomology
        (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) n (S.multiHomologyMk n ξ) =
      S.zeroSumShiftHomology (Multiplicative.toAdd g₁) n
        (S.zeroSumShiftHomology (Multiplicative.toAdd g₂) n (S.multiHomologyMk n ξ))
    rw [zeroSumShiftHomology_mk, zeroSumShiftHomology_mk, zeroSumShiftHomology_mk]
    refine congrArg (S.multiHomologyMk n) (Subtype.ext ?_)
    ext k
    simp only [zeroSumShiftChain_apply]
    change ξ.1 (k - ((Multiplicative.toAdd g₁).1 + (Multiplicative.toAdd g₂).1)) =
      ξ.1 (k - (Multiplicative.toAdd g₁).1 - (Multiplicative.toAdd g₂).1)
    rw [sub_sub]

/-- Group-ring homomorphism `ℤ[U] →+* End_ℤ(H_n)`. -/
def multiHomologyZeroSumGroupRingHom (n : ℤ) :
    MonoidAlgebra ℤ (Multiplicative (ZeroSumSubgroup m)) →+*
      Module.End ℤ (S.MultiHomology n) :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom _) (S.zeroSumHomologyMonoidHom n)
    (fun c _ ↦ commute_intCastRingHom_end c _)

/-- **`ℤ[U]`-module structure** on each homology group `S.MultiHomology n`. -/
instance instModuleZeroSumHomology (n : ℤ) :
    Module (MonoidAlgebra ℤ (Multiplicative (ZeroSumSubgroup m))) (S.MultiHomology n) :=
  Module.compHom (S.MultiHomology n) (S.multiHomologyZeroSumGroupRingHom n)

end HomologyShiftsAndModules

end MultiOscillatorSpectrum

end ShiftOperators

end Papers.arxiv_2609_39951
