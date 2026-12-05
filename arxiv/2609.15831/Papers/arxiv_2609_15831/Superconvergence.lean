module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario J. Bencomo, Joseph Igot, Emma
   Maltes, "Superconvergence of Centered Finite Difference Approximations", arXiv:2609.15831
   (staged source dated 2026-02-07; published 2026-09-14), https://arxiv.org/abs/2609.15831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15831.StandardConvergence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Superconvergence and Parity Classification for Centered Finite Differences

This module formalizes Sections 2.2 and 2.3 and Table 3 of Mario J. Bencomo, Joseph Igot, and
Emma Maltes (`arXiv:2609.15831`, `main.tex`, lines 431–790 and
1027–1038):

1. **Superconvergence for odd derivatives on even-centered stencils**:
   inserting `0` at the midpoint (`insertMidZero`) produces an odd-centered `(2 * M + 1)`-point
   stencil whose midpoint weight vanishes and whose remaining weights agree with `fdWeights hk a`.
   Skew-symmetry yields the reduced `M × M` odd-power generalized Vandermonde system
   `reducedOddSystem_fdWeights`, vanishing even moments, nonvanishing `(2 * M + 1)`-th moment
   via row replacement, and exact convergence order `Θ(h^(2 * M - (2 * ℓ + 1) + 1))`.
2. **Superconvergence for even derivatives on odd-centered stencils**:
   for `1 ≤ ℓ`, symmetry yields the reduced `M × M` positive-even-power generalized Vandermonde
   system `reducedEvenSystem_fdWeights`, vanishing odd moments, nonvanishing `(2 * M + 2)`-th
   moment, and exact convergence order `Θ(h^((2 * M + 1) - 2 * ℓ + 1))` (together with exactness
   at `ℓ = 0`, `fdApprox_fdWeights_zero_oddCentered_eq`).
3. **Non-superconvergence for matching parity and Table 3 classification**:
   odd derivatives on odd-centered stencils reduce to midpoint deletion with `cTilde ⟨M, _⟩ = 0`
   and order `Θ(h^((2 * M + 1) - (2 * ℓ + 1)))`; even derivatives on even-centered stencils satisfy
   the reduced system `reducedEvenEvenSystem_fdWeights` (including `ℓ = 0`) and have order
   `Θ(h^(2 * M - 2 * ℓ))`. These combine into `matching_parity_convergence` and the unified
   4-case classification `centered_fd_accuracy_classification`.

## Main declarations

* **Fake odd-centered stencil and odd-derivative superconvergence**:
  `Papers.arxiv_2609_15831.insertMidZero`, `Papers.arxiv_2609_15831.insertMidZero_def`,
  `Papers.arxiv_2609_15831.insertMidZero_apply`, `Papers.arxiv_2609_15831.insertMidZero_mid`,
  `Papers.arxiv_2609_15831.insertMidZero_comp_removeMidIdx` ,
  `Papers.arxiv_2609_15831.IsCenteredStencil.insertMidZero` ,
  `Papers.arxiv_2609_15831.strictMono_insertMidZero` ,
  `Papers.arxiv_2609_15831.fdWeights_oddStencil_mid_eq_zero` ,
  `Papers.arxiv_2609_15831.fdWeights_oddStencil_comp_removeMidIdx`,
  `Papers.arxiv_2609_15831.fdApprox_oddStencil_eq_removeMidIdx` ,
  `Papers.arxiv_2609_15831.reducedOddSystem_fdWeights` ,
  `Papers.arxiv_2609_15831.sum_fdWeights_odd_evenStencil_mul_pow_even_eq_zero`,
  `Papers.arxiv_2609_15831.sum_fdWeights_odd_evenStencil_mul_pow_succ_ne_zero`,
  `Papers.arxiv_2609_15831.superconvergence_odd_deriv_even_stencil_fdWeights`,
  `Papers.arxiv_2609_15831.superconvergence_odd_deriv_even_stencil_unique`,
  `Papers.arxiv_2609_15831.superconvergence_odd_deriv_even_stencil`.
* **Even-derivative superconvergence on odd-centered stencils**:
  `Papers.arxiv_2609_15831.reducedEvenSystem_fdWeights`,
  `Papers.arxiv_2609_15831.sum_fdWeights_even_oddStencil_mul_pow_odd_eq_zero`,
  `Papers.arxiv_2609_15831.sum_fdWeights_even_oddStencil_mul_pow_succ_ne_zero`,
  `Papers.arxiv_2609_15831.superconvergence_even_deriv_odd_stencil_fdWeights`,
  `Papers.arxiv_2609_15831.superconvergence_even_deriv_odd_stencil_unique`,
  `Papers.arxiv_2609_15831.superconvergence_even_deriv_odd_stencil`,
  `Papers.arxiv_2609_15831.fdApprox_fdWeights_zero_oddCentered_eq`.
* **Matching-parity non-superconvergence and Table 3 classification**:
  `Papers.arxiv_2609_15831.sum_fdWeights_odd_oddStencil_mul_pow_ne_zero`,
  `Papers.arxiv_2609_15831.nonSuperconvergence_odd_deriv_odd_stencil_fdWeights`,
  `Papers.arxiv_2609_15831.nonSuperconvergence_odd_deriv_odd_stencil_unique`,
  `Papers.arxiv_2609_15831.nonSuperconvergence_odd_deriv_odd_stencil`,
  `Papers.arxiv_2609_15831.reducedEvenEvenSystem_fdWeights`,
  `Papers.arxiv_2609_15831.sum_fdWeights_even_evenStencil_mul_pow_ne_zero`,
  `Papers.arxiv_2609_15831.nonSuperconvergence_even_deriv_even_stencil_fdWeights`,
  `Papers.arxiv_2609_15831.nonSuperconvergence_even_deriv_even_stencil_unique`,
  `Papers.arxiv_2609_15831.nonSuperconvergence_even_deriv_even_stencil`,
  `Papers.arxiv_2609_15831.matching_parity_convergence`,
  `Papers.arxiv_2609_15831.centered_fd_accuracy_classification`.

## Source correspondence

Anchored to `main.tex` (Sections 2.2–2.3 and Section 4):

*  : `Papers.arxiv_2609_15831.insertMidZero` ,
  `Papers.arxiv_2609_15831.fdWeights_oddStencil_mid_eq_zero` ,
  `Papers.arxiv_2609_15831.fdWeights_oddStencil_comp_removeMidIdx`,
  `Papers.arxiv_2609_15831.fdApprox_oddStencil_eq_removeMidIdx`.
* : `Papers.arxiv_2609_15831.reducedOddSystem_fdWeights`.
*  :
  `Papers.arxiv_2609_15831.superconvergence_odd_deriv_even_stencil_fdWeights` ,
  `Papers.arxiv_2609_15831.superconvergence_odd_deriv_even_stencil_unique`,
  `Papers.arxiv_2609_15831.superconvergence_odd_deriv_even_stencil`.
* : `Papers.arxiv_2609_15831.reducedEvenSystem_fdWeights`,
  `Papers.arxiv_2609_15831.superconvergence_even_deriv_odd_stencil_fdWeights`,
  `Papers.arxiv_2609_15831.superconvergence_even_deriv_odd_stencil_unique`,
  `Papers.arxiv_2609_15831.superconvergence_even_deriv_odd_stencil`.
* Unlabelled Matching-Parity Theorem (Section 2.3, lines 694–712):
  `Papers.arxiv_2609_15831.nonSuperconvergence_odd_deriv_odd_stencil`,
  `Papers.arxiv_2609_15831.reducedEvenEvenSystem_fdWeights`,
  `Papers.arxiv_2609_15831.nonSuperconvergence_even_deriv_even_stencil`,
  `Papers.arxiv_2609_15831.matching_parity_convergence`.
* Table 3 (, lines 1027–1038):
  `Papers.arxiv_2609_15831.centered_fd_accuracy_classification`.

## Formalization Notes

In the proof of  (`main.tex`, lines 650–673),
the displayed equations  and  omit the distinct
coefficient `1` on `\tilde c_0` in the `m = 0` equation and display `M` columns rather than
`M + 1` . For `1 ≤ ℓ` , `Papers.arxiv_2609_15831.reducedEvenSystem_fdWeights` instead uses the
invertible
`M × M` positive-even-exponent system `2 * (i + 1)` on the `M` positive nodes, with
`\tilde c_0` fixed by the zeroth-moment identity `sum_odd_symm_mul_pow_zero`.
-/

@[expose] public section

open Asymptotics Filter
open scoped Matrix Nat Topology

namespace Papers.arxiv_2609_15831

section Helpers

private lemma pow_isBigO_pow_of_le {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    (fun h : ℝ ↦ h ^ r₂) =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r₁) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin, (nhdsGT_basis (0 : ℝ)).mem_of_mem one_pos]
    with h (hh : 0 < h) (hh1 : h ∈ Set.Ioo (0 : ℝ) 1)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (pow_pos hh r₂), abs_of_pos (pow_pos hh r₁)]
  exact pow_le_pow_of_le_one hh.le hh1.2.le hr

private lemma fdApprox_fdWeights_error_isBigO_succ_of_moment_zero {N k : ℕ} (hk : k < N)
    {f : ℝ → ℝ} {a₀ b₀ x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a₀ b₀)
    (hf : ContDiffOn ℝ (N + 1 : ℕ) f (Set.Ioo a₀ b₀)) {a : Fin N → ℝ}
    (ha : Function.Injective a) (hmomN : ∑ n : Fin N, fdWeights hk a n * a n ^ N = 0) :
    (fun h : ℝ ↦
      fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀)
      =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k + 1)) := by
  have hrem := fdApprox_scaledWeights_error_leading_isLittleO hk (Nat.le_succ N) hx₀ hf ha
  have hexp_eq : N.succ - k = N - k + 1 := by omega
  set cSucc : ℝ :=
    iteratedDeriv (N + 1) f x₀ * ((k.factorial : ℝ) / ((N + 1).factorial : ℝ)) *
      (∑ n : Fin N, fdWeights hk a n * a n ^ (N + 1))
  have hrem_o :
      (fun h : ℝ ↦
        (fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀) -
          cSucc * h ^ (N - k + 1))
        =o[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k + 1)) := by
    refine hrem.congr' (Eventually.of_forall fun h ↦ ?_)
      (Eventually.of_forall fun _ ↦ by rw [hexp_eq])
    dsimp only
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : N < N.succ + 1), Nat.Ico_succ_singleton,
      Finset.sum_singleton, hmomN, mul_zero, zero_mul, zero_add]
    simp only [hexp_eq, cSucc]
  have hlead :
      (fun h : ℝ ↦ cSucc * h ^ (N - k + 1)) =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k + 1)) :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (N - k + 1)) (𝓝[>] (0 : ℝ))).const_mul_left cSucc
  have hsum := hrem_o.isBigO.add hlead
  refine hsum.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Pi.add_apply]
  ring

private lemma genVanderMatrix_mulVec_half_single {M N k : ℕ} (hk : k < N)
    {a : Fin N → ℝ} (ha : Function.Injective a)
    (x w : Fin M → ℝ) (z : Fin M → ℕ) (ℓ₀ : Fin M)
    (hz_lt : ∀ i : Fin M, z i < N)
    (hz_eq : ∀ i : Fin M, z i = k ↔ i = ℓ₀)
    (hdouble : ∀ i : Fin M,
      ∑ n : Fin N, fdWeights hk a n * a n ^ z i = 2 * ∑ n : Fin M, w n * x n ^ z i) :
    genVanderMatrix x z *ᵥ w = (1 / 2 : ℝ) • Pi.single ℓ₀ 1 := by
  ext i
  have hmom := sum_fdWeights_mul_pow (hk := hk) ha ⟨z i, hz_lt i⟩
  rw [hdouble i] at hmom
  have hleft : (genVanderMatrix x z *ᵥ w) i = ∑ n : Fin M, w n * x n ^ z i := by
    simp only [Matrix.mulVec, dotProduct, genVanderMatrix_apply, mul_comm]
  have hhalf : ∑ n : Fin M, w n * x n ^ z i = (1 / 2 : ℝ) * (if z i = k then 1 else 0) := by
    linarith
  rw [hleft, hhalf, Pi.smul_apply, smul_eq_mul]
  congr 1
  by_cases hi : i = ℓ₀
  · have hzi : z ℓ₀ = k := (hz_eq ℓ₀).mpr rfl
    rw [hi, Pi.single_eq_same]
    simp only [hzi, ↓reduceIte]
  · have hzi : z i ≠ k := fun h ↦ hi ((hz_eq i).mp h)
    rw [Pi.single_eq_of_ne hi, ite_eq_right hzi]

private lemma eq_fdWeights_of_isBigO_deriv_ne_zero {N M k : ℕ} (hk : k < N) (hNM : N ≤ M)
    {a : Fin N → ℝ} (ha : Function.Injective a) {cTilde : Fin N → ℝ}
    (hO : ∀ (f : ℝ → ℝ) (x₀ : ℝ), ContDiff ℝ M f → iteratedDeriv M f x₀ ≠ 0 →
      (fun h : ℝ ↦ fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (M - k))) :
    cTilde = fdWeights hk a := by
  refine standard_convergence_weights_unique_of_deriv_ne_zero hk hNM ha fun f x₀ hf hfM ↦ ?_
  exact (hO f x₀ hf hfM).trans (pow_isBigO_pow_of_le (Nat.sub_le_sub_right hNM k))

private lemma existsUnique_isTheta_and_forall_of_fdWeights {N k M r : ℕ} (hk : k < N)
    (hNM : N ≤ M) (hMkr : M - k = r) {a : Fin N → ℝ} (ha_inj : Function.Injective a)
    {P : (Fin N → ℝ) → Prop} (hP : P (fdWeights hk a))
    (hconv : ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
      x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ M f (Set.Ioo a₀ b₀) →
      (fun h : ℝ ↦
        fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r) ∧
      (iteratedDeriv M f x₀ ≠ 0 →
        (fun h : ℝ ↦
          fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀)
          =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r))) :
    (∃! cTilde : Fin N → ℝ,
      ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
        x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ M f (Set.Ioo a₀ b₀) →
        iteratedDeriv M f x₀ ≠ 0 →
        (fun h : ℝ ↦
          fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
          =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r)) ∧
      ∀ cTilde : Fin N → ℝ,
        (∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
          x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ M f (Set.Ioo a₀ b₀) →
          iteratedDeriv M f x₀ ≠ 0 →
          (fun h : ℝ ↦
            fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
            =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r)) →
        P cTilde ∧
          ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
            x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ M f (Set.Ioo a₀ b₀) →
            (fun h : ℝ ↦
              fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
              =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r) := by
  have huniq :
      ∀ cTilde : Fin N → ℝ,
        (∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
          x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ M f (Set.Ioo a₀ b₀) →
          iteratedDeriv M f x₀ ≠ 0 →
          (fun h : ℝ ↦
            fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
            =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r)) →
        cTilde = fdWeights hk a := fun cTilde hc ↦
    eq_fdWeights_of_isBigO_deriv_ne_zero hk hNM ha_inj fun f x₀ hf hderiv ↦ by
      simpa only [hMkr] using
        (hc (x₀ - 1) (x₀ + 1) x₀ f ⟨by linarith, by linarith⟩ hf.contDiffOn hderiv).isBigO
  refine ⟨⟨fdWeights hk a, fun a₀ b₀ x₀ f hx₀ hf hderiv ↦ (hconv a₀ b₀ x₀ f hx₀ hf).2 hderiv,
    huniq⟩, fun cTilde hc ↦ ?_⟩
  rcases huniq cTilde hc with rfl
  exact ⟨hP, fun a₀ b₀ x₀ f hx₀ hf ↦ (hconv a₀ b₀ x₀ f hx₀ hf).1⟩

end Helpers

section OddDerivEvenStencil

/-- Inserts `0` at the midpoint index `⟨M, _⟩` of an even-length fundamental stencil
`a : Fin (2 * M) → ℝ`, yielding a `(2 * M + 1)`-point stencil. -/
def insertMidZero {M : ℕ} (a : Fin (2 * M) → ℝ) : Fin (2 * M + 1) → ℝ :=
  Fin.insertNth ⟨M, by omega⟩ 0 a

/-- Definitional equality for `Papers.arxiv_2609_15831.insertMidZero`. -/
theorem insertMidZero_def {M : ℕ} (a : Fin (2 * M) → ℝ) :
    insertMidZero a = Fin.insertNth ⟨M, by omega⟩ 0 a := rfl

/-- Entrywise evaluation of `Papers.arxiv_2609_15831.insertMidZero`. -/
@[simp, grind =]
theorem insertMidZero_apply {M : ℕ} (a : Fin (2 * M) → ℝ) (i : Fin (2 * M + 1)) :
    insertMidZero a i = Fin.insertNth (α := fun _ ↦ ℝ) ⟨M, by omega⟩ 0 a i := rfl

/-- The midpoint entry of `insertMidZero a` is `0`. -/
theorem insertMidZero_mid {M : ℕ} (a : Fin (2 * M) → ℝ) :
    insertMidZero a ⟨M, by omega⟩ = 0 := by
  simp only [insertMidZero_apply, Fin.insertNth_apply_same]

/-- Deleting the midpoint index of `insertMidZero a` recovers the original stencil `a`. -/
theorem insertMidZero_comp_removeMidIdx {M : ℕ} (a : Fin (2 * M) → ℝ) :
    insertMidZero a ∘ removeMidIdx = a := by
  funext j
  rw [Function.comp_apply, insertMidZero_apply, removeMidIdx_apply, Fin.insertNth_apply_succAbove]

/-- Inserting `0` at the midpoint of an even-centered stencil yields an odd-centered stencil. -/
theorem IsCenteredStencil.insertMidZero {M : ℕ} {a : Fin (2 * M) → ℝ}
    (ha : IsCenteredStencil a) : IsCenteredStencil (arxiv_2609_15831.insertMidZero a) := by
  rw [isCenteredStencil_odd_iff]
  refine ⟨insertMidZero_mid a, fun n ↦ ?_⟩
  have hpos :
      (Fin.natAdd (M + 1) n).cast (by omega : M + 1 + M = 2 * M + 1) =
        removeMidIdx ((Fin.natAdd M n).cast (two_mul M).symm) := by
    rw [removeMidIdx_apply]
    have hle : (⟨M, by omega⟩ : Fin (2 * M + 1)) ≤
        ((Fin.natAdd M n).cast (two_mul M).symm).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    ext
    simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
    omega
  rw [hpos, removeMidIdx_rev]
  calc
    arxiv_2609_15831.insertMidZero a
        (removeMidIdx ((Fin.natAdd M n).cast (two_mul M).symm).rev)
        = a ((Fin.natAdd M n).cast (two_mul M).symm).rev :=
            congrFun (insertMidZero_comp_removeMidIdx a) _
    _ = -a ((Fin.natAdd M n).cast (two_mul M).symm) := isCenteredStencil_rev ha _
    _ = -arxiv_2609_15831.insertMidZero a
          (removeMidIdx ((Fin.natAdd M n).cast (two_mul M).symm)) := by
          rw [← Function.comp_apply (f := arxiv_2609_15831.insertMidZero a) (g := removeMidIdx),
            insertMidZero_comp_removeMidIdx]

/-- Inserting `0` at the midpoint of a strictly increasing even-centered stencil preserves strict
monotonicity. -/
theorem strictMono_insertMidZero {M : ℕ} {a : Fin (2 * M) → ℝ}
    (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    StrictMono (insertMidZero a) := by
  have hneg : ∀ i' : Fin (2 * M), i'.1 < M → a i' < 0 := by
    intro i' hi'
    have hirev :
        i'.rev = (Fin.natAdd M ⟨M - 1 - i'.1, by omega⟩).cast (two_mul M).symm := by
      ext
      simp only [Fin.val_rev, Fin.val_cast, Fin.val_natAdd]
      omega
    have hpos := centeredEvenPosNodes_pos ha_mono ha_cent ⟨M - 1 - i'.1, by omega⟩
    rw [centeredEvenPosNodes_apply, ← hirev, isCenteredStencil_rev ha_cent] at hpos
    linarith
  have hpos : ∀ i' : Fin (2 * M), M ≤ i'.1 → 0 < a i' := by
    intro i' hi'
    have hieq :
        i' = (Fin.natAdd M ⟨i'.1 - M, by omega⟩).cast (two_mul M).symm := by
      ext
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
    have hp := centeredEvenPosNodes_pos ha_mono ha_cent ⟨i'.1 - M, by omega⟩
    rw [centeredEvenPosNodes_apply, ← hieq] at hp
    exact hp
  intro i j hij
  by_cases hi : i = ⟨M, by omega⟩
  · have hj_ne : j ≠ ⟨M, by omega⟩ := hi ▸ hij.ne'
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj_ne
    rw [hi, ← hj', insertMidZero_mid, ← removeMidIdx_apply,
      ← Function.comp_apply (f := insertMidZero a) (g := removeMidIdx),
      insertMidZero_comp_removeMidIdx]
    have hj_ge : M ≤ j'.1 := by
      rw [hi, ← hj', Fin.lt_def] at hij
      by_contra hj_lt
      push Not at hj_lt
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hj_lt])] at hij
      simp only [Fin.val_castSucc] at hij
      omega
    exact hpos j' hj_ge
  · obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hi
    by_cases hj : j = ⟨M, by omega⟩
    · rw [← hi', hj, insertMidZero_mid, ← removeMidIdx_apply,
        ← Function.comp_apply (f := insertMidZero a) (g := removeMidIdx),
        insertMidZero_comp_removeMidIdx]
      have hi_lt : i'.1 < M := by
        rw [← hi', hj, Fin.lt_def] at hij
        by_contra hi_ge
        push Not at hi_ge
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hi_ge])] at hij
        simp only [Fin.val_succ] at hij
        omega
      exact hneg i' hi_lt
    · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
      rw [← hi', ← hj']
      simp_rw [← removeMidIdx_apply,
        ← Function.comp_apply (f := insertMidZero a) (g := removeMidIdx),
        insertMidZero_comp_removeMidIdx]
      rw [← hi', ← hj'] at hij
      exact ha_mono ((Fin.strictMono_succAbove _).lt_iff_lt.mp hij)

/-- On an injective odd-centered stencil `aFake : Fin (2 * M + 1) → ℝ`, the canonical weight at
the midpoint `⟨M, _⟩` vanishes for every odd derivative order `2 * ℓ + 1`. -/
theorem fdWeights_oddStencil_mid_eq_zero {M ℓ : ℕ} (hk' : 2 * ℓ + 1 < 2 * M + 1)
    {aFake : Fin (2 * M + 1) → ℝ} (haFake_inj : Function.Injective aFake)
    (haFake_cent : IsCenteredStencil aFake) :
    fdWeights hk' aFake ⟨M, by omega⟩ = 0 :=
  (haFake_cent.fdWeights_skewSymmetric_of_odd hk' haFake_inj ⟨ℓ, rfl⟩).mid_eq_zero

/-- Deleting the midpoint index from an odd-centered stencil `aFake` restricts its odd-derivative
canonical weights `fdWeights hk' aFake` to `fdWeights hk a` on `a = aFake ∘ removeMidIdx`. -/
theorem fdWeights_oddStencil_comp_removeMidIdx {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M)
    (hk' : 2 * ℓ + 1 < 2 * M + 1) {a : Fin (2 * M) → ℝ} {aFake : Fin (2 * M + 1) → ℝ}
    (haFake_inj : Function.Injective aFake) (haFake_cent : IsCenteredStencil aFake)
    (hcomp : aFake ∘ removeMidIdx = a) :
    fdWeights hk' aFake ∘ removeMidIdx = fdWeights hk a := by
  have ha_inj : Function.Injective a := by
    rw [← hcomp]
    exact haFake_inj.comp (Fin.strictMono_succAbove _).injective
  refine fdWeights_unique ha_inj ?_
  ext m
  have hrow :
      (vanderMatrix a *ᵥ (fdWeights hk' aFake ∘ removeMidIdx)) m =
        ∑ j : Fin (2 * M), fdWeights hk' aFake (removeMidIdx j) * aFake (removeMidIdx j) ^ m.1 := by
    simp only [Matrix.mulVec, dotProduct, vanderMatrix_apply, Function.comp_apply, ← hcomp,
      mul_comm]
  have hsum :
      ∑ i : Fin (2 * M + 1), fdWeights hk' aFake i * aFake i ^ m.1 =
        ∑ j : Fin (2 * M), fdWeights hk' aFake (removeMidIdx j) * aFake (removeMidIdx j) ^ m.1 := by
    rw [sum_fin_two_mul_add_one_eq_mid_add_removeMidIdx,
      fdWeights_oddStencil_mid_eq_zero hk' haFake_inj haFake_cent, zero_mul, zero_add]
  have hmom := sum_fdWeights_mul_pow (hk := hk') haFake_inj ⟨m.1, by omega⟩
  rw [hrow, ← hsum, hmom]
  by_cases hmk : m.1 = 2 * ℓ + 1
  · have hm_eq : m = ⟨2 * ℓ + 1, hk⟩ := Fin.ext hmk
    rw [ite_eq_left hmk, hm_eq, Pi.single_eq_same]
  · have hm_ne : m ≠ ⟨2 * ℓ + 1, hk⟩ := fun h ↦ hmk (congrArg Fin.val h)
    rw [ite_eq_right hmk, Pi.single_eq_of_ne hm_ne]

/-- For an odd derivative `2 * ℓ + 1`, the `(2 * M + 1)`-point odd-centered finite difference
approximation on `aFake` agrees identically with the `(2 * M)`-point approximation on
`a = aFake ∘ removeMidIdx`. -/
theorem fdApprox_oddStencil_eq_removeMidIdx {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M)
    (hk' : 2 * ℓ + 1 < 2 * M + 1) {a : Fin (2 * M) → ℝ} {aFake : Fin (2 * M + 1) → ℝ}
    (haFake_inj : Function.Injective aFake) (haFake_cent : IsCenteredStencil aFake)
    (hcomp : aFake ∘ removeMidIdx = a) (f : ℝ → ℝ) (x₀ h : ℝ) :
    fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hk' aFake) h) aFake f x₀ h =
      fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hk a) h) a f x₀ h := by
  rw [fdApprox_apply, fdApprox_apply, sum_fin_two_mul_add_one_eq_mid_add_removeMidIdx,
    scaledWeights_apply, fdWeights_oddStencil_mid_eq_zero hk' haFake_inj haFake_cent,
    zero_mul, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hwt :=
    congrFun (fdWeights_oddStencil_comp_removeMidIdx hk hk' haFake_inj haFake_cent hcomp) j
  have hnode := congrFun hcomp j
  dsimp only [Function.comp_apply] at hwt hnode
  rw [scaledWeights_apply, scaledWeights_apply, hwt, hnode]

/-- Reduced `M × M` odd-power generalized Vandermonde system solved by the positive-half
weights of `fdWeights hk a` for an odd derivative `2 * ℓ + 1` on an even-centered stencil
`a : Fin (2 * M) → ℝ`. -/
theorem reducedOddSystem_fdWeights {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M)
    {a : Fin (2 * M) → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    genVanderMatrix (centeredEvenPosNodes a) (fun i : Fin M ↦ 2 * i.1 + 1) *ᵥ
        (fun n : Fin M ↦ fdWeights hk a ((Fin.natAdd M n).cast (two_mul M).symm)) =
      (1 / 2 : ℝ) • Pi.single ⟨ℓ, by omega⟩ 1 := by
  have hc_skew := ha_cent.fdWeights_skewSymmetric_of_odd hk ha_mono.injective ⟨ℓ, rfl⟩
  refine genVanderMatrix_mulVec_half_single hk ha_mono.injective _ _ _ ⟨ℓ, by omega⟩
    (fun i ↦ by omega) (fun i ↦ by simp [Fin.ext_iff]) fun i ↦ ?_
  simpa only [centeredEvenPosNodes_apply] using
    sum_even_skew_mul_pow_odd ha_cent hc_skew ⟨i.1, rfl⟩

/-- Every even-power moment of `fdWeights hk a` vanishes for an odd derivative `2 * ℓ + 1` on an
injective even-centered stencil `a : Fin (2 * M) → ℝ`. -/
theorem sum_fdWeights_odd_evenStencil_mul_pow_even_eq_zero {M ℓ m : ℕ} (hk : 2 * ℓ + 1 < 2 * M)
    {a : Fin (2 * M) → ℝ} (ha_inj : Function.Injective a) (ha_cent : IsCenteredStencil a)
    (hm : Even m) :
    ∑ n : Fin (2 * M), fdWeights hk a n * a n ^ m = 0 :=
  sum_even_skew_mul_pow_even ha_cent
    (ha_cent.fdWeights_skewSymmetric_of_odd hk ha_inj ⟨ℓ, rfl⟩) hm

/-- Nonvanishing of the `(2 * M + 1)`-th moment of `fdWeights hk a` for an odd derivative
`2 * ℓ + 1` on a strictly increasing, even-centered stencil `a : Fin (2 * M) → ℝ`. -/
theorem sum_fdWeights_odd_evenStencil_mul_pow_succ_ne_zero {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M)
    {a : Fin (2 * M) → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    (∑ n : Fin (2 * M), fdWeights hk a n * a n ^ (2 * M + 1)) ≠ 0 := by
  have hc_skew := ha_cent.fdWeights_skewSymmetric_of_odd hk ha_mono.injective ⟨ℓ, rfl⟩
  rw [sum_even_skew_mul_pow_odd ha_cent hc_skew ⟨M, rfl⟩]
  have hpos_ne :
      (∑ n : Fin M,
        fdWeights hk a ((Fin.natAdd M n).cast (two_mul M).symm) *
          centeredEvenPosNodes a n ^ (2 * M + 1)) ≠ 0 := by
    refine dotProduct_pow_ne_zero_of_genVanderMatrix
      (strictMono_centeredEvenPosNodes ha_mono) (centeredEvenPosNodes_pos ha_mono ha_cent)
      ?_ (fun i ↦ by omega) (by norm_num) (reducedOddSystem_fdWeights hk ha_mono ha_cent)
    intro i j hij
    dsimp only
    simp only [Fin.lt_def] at hij
    omega
  simpa only [centeredEvenPosNodes_apply] using mul_ne_zero two_ne_zero hpos_ne

/-- Explicit superconvergence properties of `fdWeights hk a` for an odd derivative `2 * ℓ + 1` on
a strictly increasing, even-centered stencil `a : Fin (2 * M) → ℝ`: skew-symmetry of both
`fdWeights hk a` and `scaledWeights`, `O(h^(2 * M - (2 * ℓ + 1) + 1))` error on `C^(2 * M + 1)`,
and sharp `Θ(h^(2 * M - (2 * ℓ + 1) + 1))` error when `iteratedDeriv (2 * M + 1) f x₀ ≠ 0`. -/
theorem superconvergence_odd_deriv_even_stencil_fdWeights {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M)
    {a : Fin (2 * M) → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    IsSkewSymmetricCoeffs (fdWeights hk a) ∧
      (∀ h : ℝ, IsSkewSymmetricCoeffs (scaledWeights (2 * ℓ + 1) (fdWeights hk a) h)) ∧
      ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
        x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 1 : ℕ) f (Set.Ioo a₀ b₀) →
        (fun h : ℝ ↦
          fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hk a) h) a f x₀ h -
            iteratedDeriv (2 * ℓ + 1) f x₀)
          =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - (2 * ℓ + 1) + 1)) ∧
        (iteratedDeriv (2 * M + 1) f x₀ ≠ 0 →
          (fun h : ℝ ↦
            fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hk a) h) a f x₀ h -
              iteratedDeriv (2 * ℓ + 1) f x₀)
            =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - (2 * ℓ + 1) + 1))) := by
  have hskew : IsSkewSymmetricCoeffs (fdWeights hk a) :=
    ha_cent.fdWeights_skewSymmetric_of_odd hk ha_mono.injective ⟨ℓ, rfl⟩
  have hmomN : ∑ n : Fin (2 * M), fdWeights hk a n * a n ^ (2 * M) = 0 :=
    sum_fdWeights_odd_evenStencil_mul_pow_even_eq_zero hk ha_mono.injective ha_cent
      (even_two_mul M)
  have hmomSucc := sum_fdWeights_odd_evenStencil_mul_pow_succ_ne_zero hk ha_mono ha_cent
  refine ⟨hskew, fun h ↦ hskew.scaledWeights (2 * ℓ + 1) h, fun a₀ b₀ x₀ f hx₀ hf ↦ ⟨?_, ?_⟩⟩
  · exact fdApprox_fdWeights_error_isBigO_succ_of_moment_zero hk hx₀ hf ha_mono.injective hmomN
  · exact fun hderiv ↦
      fdApprox_fdWeights_error_isTheta_succ_of_moments hk hx₀ hf ha_mono.injective
        hmomN hmomSucc hderiv

/-- Uniqueness for odd-derivative superconvergence on an injective even-centered stencil: any
`cTilde` achieving `O(h^(2 * M - (2 * ℓ + 1) + 1))` on `C^(2 * M + 1)` functions with
`iteratedDeriv (2 * M + 1) f x₀ ≠ 0` equals `fdWeights hk a` and is skew-symmetric. -/
theorem superconvergence_odd_deriv_even_stencil_unique {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M)
    {a : Fin (2 * M) → ℝ} (ha_inj : Function.Injective a) (ha_cent : IsCenteredStencil a)
    {cTilde : Fin (2 * M) → ℝ}
    (hO : ∀ (f : ℝ → ℝ) (x₀ : ℝ), ContDiff ℝ (2 * M + 1) f →
      iteratedDeriv (2 * M + 1) f x₀ ≠ 0 →
      (fun h : ℝ ↦
        fdApprox (scaledWeights (2 * ℓ + 1) cTilde h) a f x₀ h -
          iteratedDeriv (2 * ℓ + 1) f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - (2 * ℓ + 1) + 1))) :
    cTilde = fdWeights hk a ∧ IsSkewSymmetricCoeffs cTilde := by
  have hexp : 2 * M - (2 * ℓ + 1) + 1 = (2 * M + 1) - (2 * ℓ + 1) := by omega
  have hc : cTilde = fdWeights hk a :=
    eq_fdWeights_of_isBigO_deriv_ne_zero hk (Nat.le_succ (2 * M)) ha_inj fun f x₀ hf hfM ↦ by
      simpa only [← hexp] using hO f x₀ hf hfM
  exact ⟨hc, hc ▸ ha_cent.fdWeights_skewSymmetric_of_odd hk ha_inj ⟨ℓ, rfl⟩⟩

/-- **Superconvergence (odd derivative, even-centered stencil)**: for `k = 2 * ℓ + 1 < 2 * M`
on a strictly increasing, even-centered stencil `a : Fin (2 * M) → ℝ`, there exists a unique
`cTilde` achieving sharp `Θ(h^(2 * M - (2 * ℓ + 1) + 1))` accuracy on `C^(2 * M + 1)`
functions satisfying `iteratedDeriv (2 * M + 1) f x₀ ≠ 0`. Moreover, any such `cTilde` is
skew-symmetric and achieves `O(h^(2 * M - (2 * ℓ + 1) + 1))` unconditionally on `C^(2 * M + 1)`
functions. -/
theorem superconvergence_odd_deriv_even_stencil {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M)
    {a : Fin (2 * M) → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    (∃! cTilde : Fin (2 * M) → ℝ,
      ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
        x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 1 : ℕ) f (Set.Ioo a₀ b₀) →
        iteratedDeriv (2 * M + 1) f x₀ ≠ 0 →
        (fun h : ℝ ↦
          fdApprox (scaledWeights (2 * ℓ + 1) cTilde h) a f x₀ h -
            iteratedDeriv (2 * ℓ + 1) f x₀)
          =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - (2 * ℓ + 1) + 1))) ∧
      ∀ cTilde : Fin (2 * M) → ℝ,
        (∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
          x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 1 : ℕ) f (Set.Ioo a₀ b₀) →
          iteratedDeriv (2 * M + 1) f x₀ ≠ 0 →
          (fun h : ℝ ↦
            fdApprox (scaledWeights (2 * ℓ + 1) cTilde h) a f x₀ h -
              iteratedDeriv (2 * ℓ + 1) f x₀)
            =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - (2 * ℓ + 1) + 1))) →
        IsSkewSymmetricCoeffs cTilde ∧
          ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
            x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 1 : ℕ) f (Set.Ioo a₀ b₀) →
            (fun h : ℝ ↦
              fdApprox (scaledWeights (2 * ℓ + 1) cTilde h) a f x₀ h -
                iteratedDeriv (2 * ℓ + 1) f x₀)
              =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - (2 * ℓ + 1) + 1)) := by
  obtain ⟨hskew, _, hconv⟩ := superconvergence_odd_deriv_even_stencil_fdWeights hk ha_mono ha_cent
  exact existsUnique_isTheta_and_forall_of_fdWeights hk (Nat.le_succ (2 * M)) (by omega)
    ha_mono.injective hskew hconv

end OddDerivEvenStencil

section EvenDerivOddStencil

/-- Reduced `M × M` positive-even-power generalized Vandermonde system solved by the
positive-half weights of `fdWeights hk a` for an even derivative `2 * ℓ` (`1 ≤ ℓ`) on an
odd-centered stencil `a : Fin (2 * M + 1) → ℝ`. -/
theorem reducedEvenSystem_fdWeights {M ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hk : 2 * ℓ < 2 * M + 1)
    {a : Fin (2 * M + 1) → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    genVanderMatrix (centeredOddPosNodes a) (fun i : Fin M ↦ 2 * (i.1 + 1)) *ᵥ
        (fun n : Fin M ↦ fdWeights hk a ((Fin.natAdd (M + 1) n).cast (by omega))) =
      (1 / 2 : ℝ) • Pi.single ⟨ℓ - 1, by omega⟩ 1 := by
  have hc_symm := ha_cent.fdWeights_symmetric_of_even hk ha_mono.injective (even_two_mul ℓ)
  refine genVanderMatrix_mulVec_half_single hk ha_mono.injective _ _ _ ⟨ℓ - 1, by omega⟩
    (fun i ↦ by omega) (fun i ↦ by simp [Fin.ext_iff]; omega) fun i ↦ ?_
  simpa only [centeredOddPosNodes_apply] using
    sum_odd_symm_mul_pow_even_pos ha_cent hc_symm (even_two_mul (i.1 + 1)) (by omega)

/-- Every odd-power moment of `fdWeights hk a` vanishes for an even derivative `2 * ℓ` on an
injective odd-centered stencil `a : Fin (2 * M + 1) → ℝ`. -/
theorem sum_fdWeights_even_oddStencil_mul_pow_odd_eq_zero {M ℓ m : ℕ} (hk : 2 * ℓ < 2 * M + 1)
    {a : Fin (2 * M + 1) → ℝ} (ha_inj : Function.Injective a) (ha_cent : IsCenteredStencil a)
    (hm : Odd m) :
    ∑ n : Fin (2 * M + 1), fdWeights hk a n * a n ^ m = 0 :=
  sum_odd_symm_mul_pow_odd ha_cent (ha_cent.fdWeights_symmetric_of_even hk ha_inj (even_two_mul ℓ))
    hm

/-- Nonvanishing of the `(2 * M + 2)`-th moment of `fdWeights hk a` for an even derivative
`2 * ℓ` (`1 ≤ ℓ`) on a strictly increasing, odd-centered stencil `a : Fin (2 * M + 1) → ℝ`. -/
theorem sum_fdWeights_even_oddStencil_mul_pow_succ_ne_zero {M ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hk : 2 * ℓ < 2 * M + 1) {a : Fin (2 * M + 1) → ℝ} (ha_mono : StrictMono a)
    (ha_cent : IsCenteredStencil a) :
    (∑ n : Fin (2 * M + 1), fdWeights hk a n * a n ^ (2 * M + 2)) ≠ 0 := by
  have hc_symm := ha_cent.fdWeights_symmetric_of_even hk ha_mono.injective (even_two_mul ℓ)
  rw [sum_odd_symm_mul_pow_even_pos ha_cent hc_symm ⟨M + 1, by ring⟩ (by omega)]
  have hpos_ne :
      (∑ n : Fin M,
        fdWeights hk a ((Fin.natAdd (M + 1) n).cast (by omega)) *
          centeredOddPosNodes a n ^ (2 * M + 2)) ≠ 0 := by
    refine dotProduct_pow_ne_zero_of_genVanderMatrix
      (strictMono_centeredOddPosNodes ha_mono) (centeredOddPosNodes_pos ha_mono ha_cent)
      ?_ (fun i ↦ by omega) (by norm_num) (reducedEvenSystem_fdWeights hℓ1 hk ha_mono ha_cent)
    intro i j hij
    dsimp only
    simp only [Fin.lt_def] at hij
    omega
  simpa only [centeredOddPosNodes_apply] using mul_ne_zero two_ne_zero hpos_ne

/-- Explicit superconvergence properties of `fdWeights hk a` for an even derivative `2 * ℓ`
(`1 ≤ ℓ`) on a strictly increasing, odd-centered stencil `a : Fin (2 * M + 1) → ℝ`: symmetry of
`fdWeights hk a` and `scaledWeights`, `O(h^((2 * M + 1) - 2 * ℓ + 1))` error on `C^(2 * M + 2)`,
and sharp `Θ(h^((2 * M + 1) - 2 * ℓ + 1))` error when `iteratedDeriv (2 * M + 2) f x₀ ≠ 0`. -/
theorem superconvergence_even_deriv_odd_stencil_fdWeights {M ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hk : 2 * ℓ < 2 * M + 1) {a : Fin (2 * M + 1) → ℝ} (ha_mono : StrictMono a)
    (ha_cent : IsCenteredStencil a) :
    IsSymmetricCoeffs (fdWeights hk a) ∧
      (∀ h : ℝ, IsSymmetricCoeffs (scaledWeights (2 * ℓ) (fdWeights hk a) h)) ∧
      ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
        x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 2 : ℕ) f (Set.Ioo a₀ b₀) →
        (fun h : ℝ ↦
          fdApprox (scaledWeights (2 * ℓ) (fdWeights hk a) h) a f x₀ h -
            iteratedDeriv (2 * ℓ) f x₀)
          =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - 2 * ℓ + 1)) ∧
        (iteratedDeriv (2 * M + 2) f x₀ ≠ 0 →
          (fun h : ℝ ↦
            fdApprox (scaledWeights (2 * ℓ) (fdWeights hk a) h) a f x₀ h -
              iteratedDeriv (2 * ℓ) f x₀)
            =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - 2 * ℓ + 1))) := by
  have hsymm : IsSymmetricCoeffs (fdWeights hk a) :=
    ha_cent.fdWeights_symmetric_of_even hk ha_mono.injective (even_two_mul ℓ)
  have hmomN : ∑ n : Fin (2 * M + 1), fdWeights hk a n * a n ^ (2 * M + 1) = 0 :=
    sum_fdWeights_even_oddStencil_mul_pow_odd_eq_zero hk ha_mono.injective ha_cent ⟨M, rfl⟩
  have hmomSucc := sum_fdWeights_even_oddStencil_mul_pow_succ_ne_zero hℓ1 hk ha_mono ha_cent
  refine ⟨hsymm, fun h ↦ hsymm.scaledWeights (2 * ℓ) h, fun a₀ b₀ x₀ f hx₀ hf ↦ ⟨?_, ?_⟩⟩
  · exact fdApprox_fdWeights_error_isBigO_succ_of_moment_zero hk hx₀ hf ha_mono.injective hmomN
  · exact fun hderiv ↦
      fdApprox_fdWeights_error_isTheta_succ_of_moments hk hx₀ hf ha_mono.injective
        hmomN hmomSucc hderiv

/-- Uniqueness for even-derivative superconvergence on an injective odd-centered stencil: any
`cTilde` achieving `O(h^((2 * M + 1) - 2 * ℓ + 1))` on `C^(2 * M + 2)` functions with
`iteratedDeriv (2 * M + 2) f x₀ ≠ 0` equals `fdWeights hk a` and is symmetric. -/
theorem superconvergence_even_deriv_odd_stencil_unique {M ℓ : ℕ} (hk : 2 * ℓ < 2 * M + 1)
    {a : Fin (2 * M + 1) → ℝ} (ha_inj : Function.Injective a) (ha_cent : IsCenteredStencil a)
    {cTilde : Fin (2 * M + 1) → ℝ}
    (hO : ∀ (f : ℝ → ℝ) (x₀ : ℝ), ContDiff ℝ (2 * M + 2) f →
      iteratedDeriv (2 * M + 2) f x₀ ≠ 0 →
      (fun h : ℝ ↦
        fdApprox (scaledWeights (2 * ℓ) cTilde h) a f x₀ h -
          iteratedDeriv (2 * ℓ) f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - 2 * ℓ + 1))) :
    cTilde = fdWeights hk a ∧ IsSymmetricCoeffs cTilde := by
  have hexp : (2 * M + 1) - 2 * ℓ + 1 = (2 * M + 2) - 2 * ℓ := by omega
  have hc : cTilde = fdWeights hk a :=
    eq_fdWeights_of_isBigO_deriv_ne_zero hk (Nat.le_succ (2 * M + 1)) ha_inj fun f x₀ hf hfM ↦ by
      simpa only [← hexp] using hO f x₀ hf hfM
  exact ⟨hc, hc ▸ ha_cent.fdWeights_symmetric_of_even hk ha_inj (even_two_mul ℓ)⟩

/-- **Superconvergence (even derivative, odd-centered stencil)**: for `k = 2 * ℓ < 2 * M + 1` with
`1 ≤ ℓ` on a strictly increasing, odd-centered stencil `a : Fin (2 * M + 1) → ℝ`, there exists a
unique `cTilde` achieving sharp `Θ(h^((2 * M + 1) - 2 * ℓ + 1))` accuracy on `C^(2 * M + 2)`
functions satisfying `iteratedDeriv (2 * M + 2) f x₀ ≠ 0`. Moreover, any such `cTilde` is
symmetric and achieves `O(h^((2 * M + 1) - 2 * ℓ + 1))` unconditionally on `C^(2 * M + 2)`
functions. -/
theorem superconvergence_even_deriv_odd_stencil {M ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hk : 2 * ℓ < 2 * M + 1) {a : Fin (2 * M + 1) → ℝ} (ha_mono : StrictMono a)
    (ha_cent : IsCenteredStencil a) :
    (∃! cTilde : Fin (2 * M + 1) → ℝ,
      ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
        x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 2 : ℕ) f (Set.Ioo a₀ b₀) →
        iteratedDeriv (2 * M + 2) f x₀ ≠ 0 →
        (fun h : ℝ ↦
          fdApprox (scaledWeights (2 * ℓ) cTilde h) a f x₀ h -
            iteratedDeriv (2 * ℓ) f x₀)
          =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - 2 * ℓ + 1))) ∧
      ∀ cTilde : Fin (2 * M + 1) → ℝ,
        (∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
          x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 2 : ℕ) f (Set.Ioo a₀ b₀) →
          iteratedDeriv (2 * M + 2) f x₀ ≠ 0 →
          (fun h : ℝ ↦
            fdApprox (scaledWeights (2 * ℓ) cTilde h) a f x₀ h -
              iteratedDeriv (2 * ℓ) f x₀)
            =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - 2 * ℓ + 1))) →
        IsSymmetricCoeffs cTilde ∧
          ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
            x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 2 : ℕ) f (Set.Ioo a₀ b₀) →
            (fun h : ℝ ↦
              fdApprox (scaledWeights (2 * ℓ) cTilde h) a f x₀ h -
                iteratedDeriv (2 * ℓ) f x₀)
              =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - 2 * ℓ + 1)) := by
  obtain ⟨hsymm, _, hconv⟩ :=
    superconvergence_even_deriv_odd_stencil_fdWeights hℓ1 hk ha_mono ha_cent
  exact existsUnique_isTheta_and_forall_of_fdWeights hk (Nat.le_succ (2 * M + 1)) (by omega)
    ha_mono.injective hsymm hconv

/-- Exactness at `ℓ = 0` on an injective odd-centered stencil `a : Fin (2 * M + 1) → ℝ`: the
zeroth-derivative finite difference approximation with `fdWeights hk a` evaluates identically to
`f x₀` for every function `f` and step size `h`. -/
theorem fdApprox_fdWeights_zero_oddCentered_eq {M : ℕ} (hk : 0 < 2 * M + 1)
    {a : Fin (2 * M + 1) → ℝ} (ha_inj : Function.Injective a) (ha_cent : IsCenteredStencil a)
    (f : ℝ → ℝ) (x₀ h : ℝ) :
    fdApprox (scaledWeights 0 (fdWeights hk a) h) a f x₀ h = f x₀ := by
  have hw : vanderMatrix a *ᵥ Pi.single (⟨M, by omega⟩ : Fin (2 * M + 1)) (1 : ℝ) =
      Pi.single ⟨0, hk⟩ 1 := by
    ext m
    simp only [Matrix.mulVec, dotProduct, vanderMatrix_apply]
    rw [Finset.sum_eq_single ⟨M, by omega⟩]
    · rw [Pi.single_eq_same, mul_one, ha_cent.mid_eq_zero]
      by_cases hm0 : m.1 = 0
      · have hm_eq : m = ⟨0, hk⟩ := Fin.ext hm0
        rw [hm_eq, Pi.single_eq_same]
        simp only [pow_zero]
      · have hm_ne : m ≠ ⟨0, hk⟩ := fun heq ↦ hm0 (congrArg Fin.val heq)
        rw [Pi.single_eq_of_ne hm_ne, zero_pow hm0]
    · intro n _ hn
      rw [Pi.single_eq_of_ne hn, mul_zero]
    · intro hnmem
      exact absurd (Finset.mem_univ _) hnmem
  have hweights : fdWeights hk a = Pi.single (⟨M, by omega⟩ : Fin (2 * M + 1)) (1 : ℝ) :=
    (fdWeights_unique ha_inj hw).symm
  rw [fdApprox_apply]
  simp only [scaledWeights_apply, hweights, Nat.factorial_zero, pow_zero]
  rw [Finset.sum_eq_single ⟨M, by omega⟩]
  · simp only [Pi.single_eq_same, Nat.cast_one, div_one, mul_one, one_mul,
      ha_cent.mid_eq_zero, zero_mul, add_zero]
  · intro n _ hn
    simp only [Pi.single_eq_of_ne hn, zero_mul]
  · intro hnmem
    exact absurd (Finset.mem_univ _) hnmem

end EvenDerivOddStencil

section MatchingParityAndTable3

/-- Nonvanishing of the `(2 * M + 1)`-th moment of `fdWeights hk a` for an odd derivative
`2 * ℓ + 1` on a strictly increasing, odd-centered stencil `a : Fin (2 * M + 1) → ℝ`, proved by
midpoint deletion reduction to the even-centered `(2 * M)`-point stencil. -/
theorem sum_fdWeights_odd_oddStencil_mul_pow_ne_zero {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M + 1)
    {a : Fin (2 * M + 1) → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    (∑ n : Fin (2 * M + 1), fdWeights hk a n * a n ^ (2 * M + 1)) ≠ 0 := by
  have hkSub : 2 * ℓ + 1 < 2 * M := by omega
  rw [sum_fin_two_mul_add_one_eq_mid_add_removeMidIdx,
    fdWeights_oddStencil_mid_eq_zero hk ha_mono.injective ha_cent, zero_mul, zero_add]
  have hcomp_wt :=
    fdWeights_oddStencil_comp_removeMidIdx hkSub hk ha_mono.injective ha_cent rfl
  have hsub :
      (∑ j : Fin (2 * M),
        fdWeights hk a (removeMidIdx j) * a (removeMidIdx j) ^ (2 * M + 1)) =
        ∑ j : Fin (2 * M),
          fdWeights hkSub (a ∘ removeMidIdx) j * (a ∘ removeMidIdx) j ^ (2 * M + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Function.comp_apply (f := fdWeights hk a) (g := removeMidIdx), hcomp_wt,
      Function.comp_apply]
  rw [hsub]
  exact sum_fdWeights_odd_evenStencil_mul_pow_succ_ne_zero hkSub
    (strictMono_comp_removeMidIdx ha_mono) ha_cent.comp_removeMidIdx

/-- Explicit matching-parity convergence properties of `fdWeights hk a` for an odd derivative
`2 * ℓ + 1` on a strictly increasing, odd-centered stencil `a : Fin (2 * M + 1) → ℝ`, obtained
directly by midpoint-deletion reduction to the `(2 * M)`-point superconvergent stencil. -/
theorem nonSuperconvergence_odd_deriv_odd_stencil_fdWeights {M ℓ : ℕ}
    (hk : 2 * ℓ + 1 < 2 * M + 1) {a : Fin (2 * M + 1) → ℝ} (ha_mono : StrictMono a)
    (ha_cent : IsCenteredStencil a) :
    IsSkewSymmetricCoeffs (fdWeights hk a) ∧
      fdWeights hk a ⟨M, by omega⟩ = 0 ∧
      (∀ h : ℝ, IsSkewSymmetricCoeffs (scaledWeights (2 * ℓ + 1) (fdWeights hk a) h)) ∧
      ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
        x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 1 : ℕ) f (Set.Ioo a₀ b₀) →
        (fun h : ℝ ↦
          fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hk a) h) a f x₀ h -
            iteratedDeriv (2 * ℓ + 1) f x₀)
          =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - (2 * ℓ + 1))) ∧
        (iteratedDeriv (2 * M + 1) f x₀ ≠ 0 →
          (fun h : ℝ ↦
            fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hk a) h) a f x₀ h -
              iteratedDeriv (2 * ℓ + 1) f x₀)
            =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - (2 * ℓ + 1)))) := by
  have hkSub : 2 * ℓ + 1 < 2 * M := by omega
  have hskew := ha_cent.fdWeights_skewSymmetric_of_odd hk ha_mono.injective ⟨ℓ, rfl⟩
  have hmid := fdWeights_oddStencil_mid_eq_zero hk ha_mono.injective ha_cent
  have hexp : 2 * M - (2 * ℓ + 1) + 1 = (2 * M + 1) - (2 * ℓ + 1) := by omega
  have hsub := superconvergence_odd_deriv_even_stencil_fdWeights hkSub
    (strictMono_comp_removeMidIdx ha_mono) ha_cent.comp_removeMidIdx
  refine ⟨hskew, hmid, fun h ↦ hskew.scaledWeights (2 * ℓ + 1) h, fun a₀ b₀ x₀ f hx₀ hf ↦ ?_⟩
  have hred : ∀ h : ℝ,
      fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hk a) h) a f x₀ h =
        fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hkSub (a ∘ removeMidIdx)) h)
          (a ∘ removeMidIdx) f x₀ h :=
    fdApprox_oddStencil_eq_removeMidIdx hkSub hk ha_mono.injective ha_cent rfl f x₀
  simpa only [← hred, ← hexp] using hsub.2.2 a₀ b₀ x₀ f hx₀ hf

/-- Uniqueness for odd derivatives on an injective odd-centered stencil: any `cTilde` achieving
`O(h^((2 * M + 1) - (2 * ℓ + 1)))` on `C^(2 * M + 1)` functions with
`iteratedDeriv (2 * M + 1) f x₀ ≠ 0` equals `fdWeights hk a`, is skew-symmetric, and satisfies
`cTilde ⟨M, _⟩ = 0`. -/
theorem nonSuperconvergence_odd_deriv_odd_stencil_unique {M ℓ : ℕ}
    (hk : 2 * ℓ + 1 < 2 * M + 1) {a : Fin (2 * M + 1) → ℝ} (ha_inj : Function.Injective a)
    (ha_cent : IsCenteredStencil a) {cTilde : Fin (2 * M + 1) → ℝ}
    (hO : ∀ (f : ℝ → ℝ) (x₀ : ℝ), ContDiff ℝ (2 * M + 1) f →
      iteratedDeriv (2 * M + 1) f x₀ ≠ 0 →
      (fun h : ℝ ↦
        fdApprox (scaledWeights (2 * ℓ + 1) cTilde h) a f x₀ h -
          iteratedDeriv (2 * ℓ + 1) f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - (2 * ℓ + 1)))) :
    cTilde = fdWeights hk a ∧ IsSkewSymmetricCoeffs cTilde ∧ cTilde ⟨M, by omega⟩ = 0 := by
  have hc := eq_fdWeights_of_isBigO_deriv_ne_zero hk le_rfl ha_inj hO
  exact ⟨hc, hc ▸ ha_cent.fdWeights_skewSymmetric_of_odd hk ha_inj ⟨ℓ, rfl⟩,
    hc ▸ fdWeights_oddStencil_mid_eq_zero hk ha_inj ha_cent⟩

/-- **Non-superconvergence (odd derivative, odd-centered stencil)**: for `k = 2 * ℓ + 1 < 2 * M + 1`
on a strictly increasing, odd-centered stencil `a : Fin (2 * M + 1) → ℝ`, there exists a unique
`cTilde` achieving sharp `Θ(h^((2 * M + 1) - (2 * ℓ + 1)))` accuracy on `C^(2 * M + 1)`
functions satisfying `iteratedDeriv (2 * M + 1) f x₀ ≠ 0`. Moreover, any such `cTilde` is
skew-symmetric with `cTilde ⟨M, _⟩ = 0` (reducing to the `(2 * M)`-point midpoint-deleted stencil)
and achieves `O(h^((2 * M + 1) - (2 * ℓ + 1)))` unconditionally on `C^(2 * M + 1)` functions. -/
theorem nonSuperconvergence_odd_deriv_odd_stencil {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M + 1)
    {a : Fin (2 * M + 1) → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    (∃! cTilde : Fin (2 * M + 1) → ℝ,
      ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
        x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 1 : ℕ) f (Set.Ioo a₀ b₀) →
        iteratedDeriv (2 * M + 1) f x₀ ≠ 0 →
        (fun h : ℝ ↦
          fdApprox (scaledWeights (2 * ℓ + 1) cTilde h) a f x₀ h -
            iteratedDeriv (2 * ℓ + 1) f x₀)
          =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - (2 * ℓ + 1)))) ∧
      ∀ cTilde : Fin (2 * M + 1) → ℝ,
        (∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
          x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 1 : ℕ) f (Set.Ioo a₀ b₀) →
          iteratedDeriv (2 * M + 1) f x₀ ≠ 0 →
          (fun h : ℝ ↦
            fdApprox (scaledWeights (2 * ℓ + 1) cTilde h) a f x₀ h -
              iteratedDeriv (2 * ℓ + 1) f x₀)
            =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - (2 * ℓ + 1)))) →
        IsSkewSymmetricCoeffs cTilde ∧
          cTilde ⟨M, by omega⟩ = 0 ∧
          ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
            x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M + 1 : ℕ) f (Set.Ioo a₀ b₀) →
            (fun h : ℝ ↦
              fdApprox (scaledWeights (2 * ℓ + 1) cTilde h) a f x₀ h -
                iteratedDeriv (2 * ℓ + 1) f x₀)
              =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - (2 * ℓ + 1))) := by
  obtain ⟨hskew, hmid, _, hconv⟩ :=
    nonSuperconvergence_odd_deriv_odd_stencil_fdWeights hk ha_mono ha_cent
  have haux := existsUnique_isTheta_and_forall_of_fdWeights
    (P := fun c ↦ IsSkewSymmetricCoeffs c ∧ c ⟨M, by omega⟩ = 0) hk le_rfl rfl
    ha_mono.injective ⟨hskew, hmid⟩ hconv
  simpa only [and_assoc] using haux

/-- Reduced `M × M` even-power generalized Vandermonde system solved by the positive-half
weights of `fdWeights hk a` for an even derivative `2 * ℓ` (`2 * ℓ < 2 * M`) on an even-centered
stencil `a : Fin (2 * M) → ℝ`. Holds for all `ℓ`, including `ℓ = 0`. -/
theorem reducedEvenEvenSystem_fdWeights {M ℓ : ℕ} (hk : 2 * ℓ < 2 * M)
    {a : Fin (2 * M) → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    genVanderMatrix (centeredEvenPosNodes a) (fun i : Fin M ↦ 2 * i.1) *ᵥ
        (fun n : Fin M ↦ fdWeights hk a ((Fin.natAdd M n).cast (two_mul M).symm)) =
      (1 / 2 : ℝ) • Pi.single ⟨ℓ, by omega⟩ 1 := by
  have hc_symm := ha_cent.fdWeights_symmetric_of_even hk ha_mono.injective (even_two_mul ℓ)
  refine genVanderMatrix_mulVec_half_single hk ha_mono.injective _ _ _ ⟨ℓ, by omega⟩
    (fun i ↦ by omega) (fun i ↦ by simp [Fin.ext_iff]) fun i ↦ ?_
  simpa only [centeredEvenPosNodes_apply] using
    sum_even_symm_mul_pow_even ha_cent hc_symm (even_two_mul i.1)

/-- Nonvanishing of the `(2 * M)`-th moment of `fdWeights hk a` for an even derivative `2 * ℓ`
(`2 * ℓ < 2 * M`) on a strictly increasing, even-centered stencil `a : Fin (2 * M) → ℝ`. -/
theorem sum_fdWeights_even_evenStencil_mul_pow_ne_zero {M ℓ : ℕ} (hk : 2 * ℓ < 2 * M)
    {a : Fin (2 * M) → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    (∑ n : Fin (2 * M), fdWeights hk a n * a n ^ (2 * M)) ≠ 0 := by
  have hc_symm := ha_cent.fdWeights_symmetric_of_even hk ha_mono.injective (even_two_mul ℓ)
  rw [sum_even_symm_mul_pow_even ha_cent hc_symm (even_two_mul M)]
  have hpos_ne :
      (∑ n : Fin M,
        fdWeights hk a ((Fin.natAdd M n).cast (two_mul M).symm) *
          centeredEvenPosNodes a n ^ (2 * M)) ≠ 0 := by
    refine dotProduct_pow_ne_zero_of_genVanderMatrix
      (strictMono_centeredEvenPosNodes ha_mono) (centeredEvenPosNodes_pos ha_mono ha_cent)
      ?_ (fun i ↦ by omega) (by norm_num) (reducedEvenEvenSystem_fdWeights hk ha_mono ha_cent)
    intro i j hij
    dsimp only
    simp only [Fin.lt_def] at hij
    omega
  simpa only [centeredEvenPosNodes_apply] using mul_ne_zero two_ne_zero hpos_ne

/-- Explicit matching-parity convergence properties of `fdWeights hk a` for an even derivative
`2 * ℓ` (`2 * ℓ < 2 * M`) on a strictly increasing, even-centered stencil `a : Fin (2 * M) → ℝ`:
symmetry of `fdWeights hk a` and `scaledWeights`, `O(h^(2 * M - 2 * ℓ))` error on `C^(2 * M)`, and
sharp `Θ(h^(2 * M - 2 * ℓ))` error when `iteratedDeriv (2 * M) f x₀ ≠ 0`. -/
theorem nonSuperconvergence_even_deriv_even_stencil_fdWeights {M ℓ : ℕ} (hk : 2 * ℓ < 2 * M)
    {a : Fin (2 * M) → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    IsSymmetricCoeffs (fdWeights hk a) ∧
      (∀ h : ℝ, IsSymmetricCoeffs (scaledWeights (2 * ℓ) (fdWeights hk a) h)) ∧
      ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
        x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M : ℕ) f (Set.Ioo a₀ b₀) →
        (fun h : ℝ ↦
          fdApprox (scaledWeights (2 * ℓ) (fdWeights hk a) h) a f x₀ h -
            iteratedDeriv (2 * ℓ) f x₀)
          =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - 2 * ℓ)) ∧
        (iteratedDeriv (2 * M) f x₀ ≠ 0 →
          (fun h : ℝ ↦
            fdApprox (scaledWeights (2 * ℓ) (fdWeights hk a) h) a f x₀ h -
              iteratedDeriv (2 * ℓ) f x₀)
            =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - 2 * ℓ))) := by
  have hsymm := ha_cent.fdWeights_symmetric_of_even hk ha_mono.injective (even_two_mul ℓ)
  have hmom := sum_fdWeights_even_evenStencil_mul_pow_ne_zero hk ha_mono ha_cent
  refine ⟨hsymm, fun h ↦ hsymm.scaledWeights (2 * ℓ) h, fun a₀ b₀ x₀ f hx₀ hf ↦ ⟨?_, ?_⟩⟩
  · exact fdApprox_scaledWeights_error_isBigO hk hx₀ hf ha_mono.injective
  · exact fun hderiv ↦
      fdApprox_fdWeights_error_isTheta_of_moment_ne_zero hk hx₀ hf ha_mono.injective hmom hderiv

/-- Uniqueness for even derivatives on an injective even-centered stencil: any `cTilde` achieving
`O(h^(2 * M - 2 * ℓ))` on `C^(2 * M)` functions with `iteratedDeriv (2 * M) f x₀ ≠ 0` equals
`fdWeights hk a` and is symmetric. -/
theorem nonSuperconvergence_even_deriv_even_stencil_unique {M ℓ : ℕ} (hk : 2 * ℓ < 2 * M)
    {a : Fin (2 * M) → ℝ} (ha_inj : Function.Injective a) (ha_cent : IsCenteredStencil a)
    {cTilde : Fin (2 * M) → ℝ}
    (hO : ∀ (f : ℝ → ℝ) (x₀ : ℝ), ContDiff ℝ (2 * M) f →
      iteratedDeriv (2 * M) f x₀ ≠ 0 →
      (fun h : ℝ ↦
        fdApprox (scaledWeights (2 * ℓ) cTilde h) a f x₀ h -
          iteratedDeriv (2 * ℓ) f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - 2 * ℓ))) :
    cTilde = fdWeights hk a ∧ IsSymmetricCoeffs cTilde := by
  have hc := eq_fdWeights_of_isBigO_deriv_ne_zero hk le_rfl ha_inj hO
  exact ⟨hc, hc ▸ ha_cent.fdWeights_symmetric_of_even hk ha_inj (even_two_mul ℓ)⟩

/-- **Non-superconvergence (even derivative, even-centered stencil)**: for `k = 2 * ℓ < 2 * M` on
a strictly increasing, even-centered stencil `a : Fin (2 * M) → ℝ`, there exists a unique `cTilde`
achieving sharp `Θ(h^(2 * M - 2 * ℓ))` accuracy on `C^(2 * M)` functions satisfying
`iteratedDeriv (2 * M) f x₀ ≠ 0`. Moreover, any such `cTilde` is symmetric and achieves
`O(h^(2 * M - 2 * ℓ))` unconditionally on `C^(2 * M)` functions. -/
theorem nonSuperconvergence_even_deriv_even_stencil {M ℓ : ℕ} (hk : 2 * ℓ < 2 * M)
    {a : Fin (2 * M) → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    (∃! cTilde : Fin (2 * M) → ℝ,
      ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
        x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M : ℕ) f (Set.Ioo a₀ b₀) →
        iteratedDeriv (2 * M) f x₀ ≠ 0 →
        (fun h : ℝ ↦
          fdApprox (scaledWeights (2 * ℓ) cTilde h) a f x₀ h -
            iteratedDeriv (2 * ℓ) f x₀)
          =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - 2 * ℓ))) ∧
      ∀ cTilde : Fin (2 * M) → ℝ,
        (∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
          x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M : ℕ) f (Set.Ioo a₀ b₀) →
          iteratedDeriv (2 * M) f x₀ ≠ 0 →
          (fun h : ℝ ↦
            fdApprox (scaledWeights (2 * ℓ) cTilde h) a f x₀ h -
              iteratedDeriv (2 * ℓ) f x₀)
            =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - 2 * ℓ))) →
        IsSymmetricCoeffs cTilde ∧
          ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
            x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (2 * M : ℕ) f (Set.Ioo a₀ b₀) →
            (fun h : ℝ ↦
              fdApprox (scaledWeights (2 * ℓ) cTilde h) a f x₀ h -
                iteratedDeriv (2 * ℓ) f x₀)
              =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - 2 * ℓ)) := by
  obtain ⟨hsymm, _, hconv⟩ :=
    nonSuperconvergence_even_deriv_even_stencil_fdWeights hk ha_mono ha_cent
  exact existsUnique_isTheta_and_forall_of_fdWeights hk le_rfl rfl
    ha_mono.injective hsymm hconv

/-- **Matching-Parity Non-Superconvergence Theorem**: whenever `k < N` and `k % 2 = N % 2` on a
strictly increasing, centered stencil `a : Fin N → ℝ`, there exists a unique weight vector `cTilde`
achieving sharp `Θ(h^(N - k))` accuracy on `C^N` functions satisfying `iteratedDeriv N f x₀ ≠ 0`.
Moreover, any such `cTilde` is symmetric if `Even k`, skew-symmetric if `Odd k`, vanishes at the
midpoint `⟨N / 2, _⟩` if `Odd N`, and achieves `O(h^(N - k))` unconditionally on `C^N` functions.
(This holds for `k = 0` as well as `1 ≤ k`.) -/
theorem matching_parity_convergence {N k : ℕ} (hk : k < N) (hpar : k % 2 = N % 2)
    {a : Fin N → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    (∃! cTilde : Fin N → ℝ,
      ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
        x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ N f (Set.Ioo a₀ b₀) →
        iteratedDeriv N f x₀ ≠ 0 →
        (fun h : ℝ ↦
          fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
          =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k))) ∧
      ∀ cTilde : Fin N → ℝ,
        (∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
          x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ N f (Set.Ioo a₀ b₀) →
          iteratedDeriv N f x₀ ≠ 0 →
          (fun h : ℝ ↦
            fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
            =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k))) →
        (Even k → IsSymmetricCoeffs cTilde) ∧
          (Odd k → IsSkewSymmetricCoeffs cTilde) ∧
          (Odd N → cTilde ⟨N / 2, by omega⟩ = 0) ∧
          ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
            x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ N f (Set.Ioo a₀ b₀) →
            (fun h : ℝ ↦
              fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
              =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k)) := by
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩ <;> rcases Nat.even_or_odd' k with ⟨ℓ, rfl | rfl⟩
  · obtain ⟨hex, hprop⟩ := nonSuperconvergence_even_deriv_even_stencil hk ha_mono ha_cent
    refine ⟨hex, fun cTilde hc ↦ ?_⟩
    obtain ⟨hsymm, hO⟩ := hprop cTilde hc
    exact ⟨fun _ ↦ hsymm, fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr (even_two_mul ℓ)),
      fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr (even_two_mul M)), hO⟩
  · omega
  · omega
  · obtain ⟨hex, hprop⟩ := nonSuperconvergence_odd_deriv_odd_stencil hk ha_mono ha_cent
    refine ⟨hex, fun cTilde hc ↦ ?_⟩
    obtain ⟨hskew, hmid, hO⟩ := hprop cTilde hc
    have hidx : (⟨(2 * M + 1) / 2, by omega⟩ : Fin (2 * M + 1)) = ⟨M, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    exact ⟨fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one ℓ)),
      fun _ ↦ hskew, fun _ ↦ hidx ▸ hmid, hO⟩

/-- Unified 4-case parity classification of theoretical accuracy orders for centered finite
difference approximations (`1 ≤ k < N`): `fdWeights hk a` is symmetric if `Even k` and
skew-symmetric if `Odd k`, and achieves exact convergence order
`r := if k % 2 = N % 2 then N - k else N - k + 1` (specifically `O(h^r)` on `C^(k + r)` functions
and `Θ(h^r)` whenever `iteratedDeriv (k + r) f x₀ ≠ 0`). -/
theorem centered_fd_accuracy_classification {N k : ℕ} (hk_pos : 1 ≤ k) (hk : k < N)
    {a : Fin N → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    let r : ℕ := if k % 2 = N % 2 then N - k else N - k + 1
    (Even k → IsSymmetricCoeffs (fdWeights hk a)) ∧
    (Odd k → IsSkewSymmetricCoeffs (fdWeights hk a)) ∧
    (∀ h : ℝ,
      (Even k → IsSymmetricCoeffs (scaledWeights k (fdWeights hk a) h)) ∧
      (Odd k → IsSkewSymmetricCoeffs (scaledWeights k (fdWeights hk a) h))) ∧
    ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
      x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (k + r : ℕ) f (Set.Ioo a₀ b₀) →
      (fun h : ℝ ↦
        fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r) ∧
      (iteratedDeriv (k + r) f x₀ ≠ 0 →
        (fun h : ℝ ↦
          fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀)
          =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r)) := by
  intro r
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩ <;> rcases Nat.even_or_odd' k with ⟨ℓ, rfl | rfl⟩
  · have hr : r = 2 * M - 2 * ℓ := by simp [r]
    have hkr : 2 * ℓ + r = 2 * M := by omega
    obtain ⟨hsymm, hscaled, hconv⟩ :=
      nonSuperconvergence_even_deriv_even_stencil_fdWeights hk ha_mono ha_cent
    refine ⟨fun _ ↦ hsymm, fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr (even_two_mul ℓ)),
      fun h ↦ ⟨fun _ ↦ hscaled h,
        fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr (even_two_mul ℓ))⟩,
      fun a₀ b₀ x₀ f hx₀ hf ↦ ?_⟩
    rw [hkr] at hf ⊢
    simpa only [hr] using hconv a₀ b₀ x₀ f hx₀ hf
  · have hr : r = 2 * M - (2 * ℓ + 1) + 1 := by simp [r]
    have hkr : (2 * ℓ + 1) + r = 2 * M + 1 := by omega
    obtain ⟨hskew, hscaled, hconv⟩ :=
      superconvergence_odd_deriv_even_stencil_fdWeights hk ha_mono ha_cent
    refine ⟨fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one ℓ)),
      fun _ ↦ hskew,
      fun h ↦ ⟨fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one ℓ)),
        fun _ ↦ hscaled h⟩,
      fun a₀ b₀ x₀ f hx₀ hf ↦ ?_⟩
    rw [hkr] at hf ⊢
    simpa only [hr] using hconv a₀ b₀ x₀ f hx₀ hf
  · have hℓ1 : 1 ≤ ℓ := by omega
    have hr : r = (2 * M + 1) - 2 * ℓ + 1 := by simp [r]
    have hkr : 2 * ℓ + r = 2 * M + 2 := by omega
    obtain ⟨hsymm, hscaled, hconv⟩ :=
      superconvergence_even_deriv_odd_stencil_fdWeights hℓ1 hk ha_mono ha_cent
    refine ⟨fun _ ↦ hsymm, fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr (even_two_mul ℓ)),
      fun h ↦ ⟨fun _ ↦ hscaled h,
        fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr (even_two_mul ℓ))⟩,
      fun a₀ b₀ x₀ f hx₀ hf ↦ ?_⟩
    rw [hkr] at hf ⊢
    simpa only [hr] using hconv a₀ b₀ x₀ f hx₀ hf
  · have hr : r = (2 * M + 1) - (2 * ℓ + 1) := by
      have heq : (2 * ℓ + 1) % 2 = (2 * M + 1) % 2 := by omega
      simp [r, heq]
    have hkr : (2 * ℓ + 1) + r = 2 * M + 1 := by omega
    obtain ⟨hskew, _, hscaled, hconv⟩ :=
      nonSuperconvergence_odd_deriv_odd_stencil_fdWeights hk ha_mono ha_cent
    refine ⟨fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one ℓ)),
      fun _ ↦ hskew,
      fun h ↦ ⟨fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one ℓ)),
        fun _ ↦ hscaled h⟩,
      fun a₀ b₀ x₀ f hx₀ hf ↦ ?_⟩
    rw [hkr] at hf ⊢
    simpa only [hr] using hconv a₀ b₀ x₀ f hx₀ hf

end MatchingParityAndTable3

end Papers.arxiv_2609_15831
