module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Qin Li, Matthew J. Colbrook,
   Hanbaek Lyu, "Finding Koopman Invariant Subspaces via Personalized PageRank",
   arXiv:2605.24666, https://arxiv.org/abs/2605.24666. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24666.ErrorBoundsAndBlockStructure
public import Papers.arxiv_2605_24666.PageRankDetection

import Mathlib.Analysis.Real.Sqrt

/-!
# Worked Examples: Exact Koopman Invariant Blocks and Three-State Detection Windows

Formalization of the worked analytical examples under standard Lean axioms:

1. **Two-dimensional quadratic-invariant discrete-time system**:
   - Exact Koopman restriction on the quadratic invariant dictionary `toy2dDict3` (`toy2dMap`,
     `toy2dMat3`, `toy2dDict3_comp_eq`, `edmdMatrix_toy2dDict3_eq`, parameter specialization
     `toy2dMat3_spec`, and explicit full-column-rank 3-point sample `toy2dSample3`).
   - Extended 9-observable cubic monomial dictionary `toy2dDict9` and permuted dictionary
     `toy2dDict9Perm`, proving exact zero bottom-left blocks and top-left restriction matrices for
     the 3-observable invariant subspaces (`edmdMatrix_toy2dDict9_blocks`,
     `edmdMatrix_toy2dDict9Perm_blocks3`) and zero bottom-left block for the 5-observable
     invariant subspace (`edmdMatrix_toy2dDict9Perm_blocks5`), witnessed by an explicit 9-point
     full-column-rank sample `toy2dSample9`.
2. **Three-state Markov chain with a well-mixed internal block**:
   - Exact row-stochasticity, top-right zeroing and renormalization, coupling parameter `2 * β`,
     internal resolvent `(1 - α ^ 2)⁻¹ • !![1, α; α, 1]`, uniform internal PageRank
     `[1 / 2, 1 / 2]`, mixing condition equivalence `0 < α * β`, closed-form auxiliary PR vector
     and gap `α * β / (1 - α + 2 * α * β)`, single-seed PPR reachability and gap `α / (1 + α)`,
     and detection windows `(0, 1 - 8 * ε)` for PR and `(0, (1 - 4 * ε) / (1 + 4 * ε))` for PPR.
3. **Three-state Markov chain with a starved non-mixing internal block**:
   - Exact row-stochasticity, renormalization, starved second column, internal resolvent, internal
     PR vector `[(1 + α) / 2, (1 - α) / 2]`, uniform failure of the PR mixing condition for
     `β ∈ (0, 1 / 2]`, closed-form auxiliary PR vector and gap, single-seed PPR dichotomy between
     unreachable seed `{0}` (zero gap) and reachable seed `{1}` (gap `min α (1 - α) > 0`), and
     detection windows `(0, 1 - √(24 * ε))` for PR vs. the piecewise curve `exampleBPprWindow ε`
     for PPR.

## Source correspondence

- `neurips_2026_ver-for-arXiv-3.tex` (`arXiv:2605.24666`),
  Appendices `\label{app:toy-model}` and `\label{app:3state}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function
open scoped Matrix Matrix.Norms.Operator NNReal

namespace Papers.arxiv_2605_24666

/-! ### Common Finite-Index Helpers -/

section Helpers

private lemma edmdMatrix_eq_of_linear_comp {M : Type*} {M_samp N : ℕ}
    (ψ : Fin N → M → ℂ) (F : M → M) (xs : Fin M_samp → M)
    (A : Matrix (Fin N) (Fin N) ℂ) (hX : Function.Injective (evalMatrix ψ xs).mulVec)
    (hcomp : ∀ (j : Fin N) (z : M), ψ j (F z) = ∑ i : Fin N, A i j * ψ i z) :
    edmdMatrix ψ F xs = A := by
  have hY : evalMatrix ψ (F ∘ xs) = evalMatrix ψ xs * A := by
    ext m j
    simp only [evalMatrix_apply, Function.comp_apply, Matrix.mul_apply, hcomp j (xs m)]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [edmdMatrix_def, hY, ← Matrix.mul_assoc, pinv_mul_self_of_mulVec_injective hX,
    Matrix.one_mul]

private lemma inf'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ f = min (f 0) (f 1) := by
  refine le_antisymm (le_min (Finset.inf'_le f (Finset.mem_univ 0))
    (Finset.inf'_le f (Finset.mem_univ 1))) (Finset.le_inf' _ _ fun i _ ↦ ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

private lemma vecGap_fin_three_vec (a b c : ℝ) :
    vecGap (by omega : 0 < 2) (by omega : 2 < 3) ![a, b, c] = min a b - c := by
  refine le_antisymm ?_ ((le_vecGap_iff (by omega : 0 < 2) (by omega : 2 < 3) ![a, b, c]
    (min a b - c)).mpr fun i j ↦ ?_)
  · have hle := (le_vecGap_iff (by omega : 0 < 2) (by omega : 2 < 3) ![a, b, c]
      (vecGap (by omega : 0 < 2) (by omega : 2 < 3) ![a, b, c])).mp le_rfl
    have h0 := hle 0 0
    have h1 := hle 1 0
    change vecGap (by omega : 0 < 2) (by omega : 2 < 3) ![a, b, c] ≤ a - c at h0
    change vecGap (by omega : 0 < 2) (by omega : 2 < 3) ![a, b, c] ≤ b - c at h1
    exact le_sub_iff_add_le.mpr (le_min (le_sub_iff_add_le.mp h0) (le_sub_iff_add_le.mp h1))
  · fin_cases i <;> fin_cases j
    · exact sub_le_sub_right (min_le_left a b) c
    · exact sub_le_sub_right (min_le_right a b) c

private lemma mul_fin_three_eq {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 0 2 * B 2 0 = C 0 0)
    (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 + A 0 2 * B 2 1 = C 0 1)
    (h02 : A 0 0 * B 0 2 + A 0 1 * B 1 2 + A 0 2 * B 2 2 = C 0 2)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 + A 1 2 * B 2 0 = C 1 0)
    (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 + A 1 2 * B 2 1 = C 1 1)
    (h12 : A 1 0 * B 0 2 + A 1 1 * B 1 2 + A 1 2 * B 2 2 = C 1 2)
    (h20 : A 2 0 * B 0 0 + A 2 1 * B 1 0 + A 2 2 * B 2 0 = C 2 0)
    (h21 : A 2 0 * B 0 1 + A 2 1 * B 1 1 + A 2 2 * B 2 1 = C 2 1)
    (h22 : A 2 0 * B 0 2 + A 2 1 * B 1 2 + A 2 2 * B 2 2 = C 2 2) :
    A * B = C := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> assumption

private lemma vec3_cons_eq_of_entries {a0 a1 a2 b0 b1 b2 : ℝ}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    (![a0, a1, a2] : Fin 3 → ℝ) = ![b0, b1, b2] := by
  rw [h0, h1, h2]

private lemma pprVec_fin_three {P : Matrix (Fin 3) (Fin 3) ℝ}
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 α : ℝ}
    (h : dampedResolvent P α = !![a00, a01, a02; a10, a11, a12; a20, a21, a22]) :
    pprVec P (prPrefVec 3) α =
      ![(1 - α) * ((1 / 3) * a00 + (1 / 3) * a10 + (1 / 3) * a20),
        (1 - α) * ((1 / 3) * a01 + (1 / 3) * a11 + (1 / 3) * a21),
        (1 - α) * ((1 / 3) * a02 + (1 / 3) * a12 + (1 / 3) * a22)] := by
  ext j
  rw [pprVec_apply, h, Fin.sum_univ_three]
  fin_cases j <;> simp [prPrefVec_apply]

private lemma linfty_opNorm_fin_one (B : Matrix (Fin 1) (Fin 1) ℝ) : ‖B‖ = |B 0 0| := by
  refine le_antisymm (linfty_opNorm_le_of_rowSumAbs_le (abs_nonneg _) fun i ↦ ?_) ?_
  · fin_cases i
    simp [rowSumAbs_def, Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm B 0 0

private lemma linfty_opNorm_fin_two_one (A : Matrix (Fin 2) (Fin 1) ℝ) :
    ‖A‖ = max |A 0 0| |A 1 0| := by
  refine le_antisymm
    (linfty_opNorm_le_of_rowSumAbs_le (le_max_of_le_left (abs_nonneg _)) fun i ↦ ?_)
    (max_le ?_ ?_)
  · fin_cases i <;> simp [rowSumAbs_def, Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm A 0 0
  · simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm A 1 0

private lemma sum_fin_nine {R : Type*} [AddCommMonoid R] (f : Fin 9 → R) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  abel

@[simp]
private lemma liftSeed_fin2_singleton (hN : 2 ≤ 3) (v : Fin 2) :
    liftSeed hN {v} = {v.castLE hN} :=
  Finset.map_singleton ⟨Fin.castLE hN, Fin.castLE_injective hN⟩ v

end Helpers

/-! ### 1. Two-Dimensional Quadratic-Invariant Discrete-Time System -/

section Toy2D

/-- Discrete-time planar quadratic map
`F(x₁, x₂) = ((1 - Δt a) x₁, (1 - Δt b) x₂ + Δt b x₁²)`. -/
def toy2dMap (Δt a b : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 - Δt * a) * x 0, (1 - Δt * b) * x 1 + Δt * b * x 0 ^ 2]

/-- Definitional unfolding of `toy2dMap`. -/
lemma toy2dMap_def (Δt a b : ℝ) (x : Fin 2 → ℝ) :
    toy2dMap Δt a b x = ![(1 - Δt * a) * x 0, (1 - Δt * b) * x 1 + Δt * b * x 0 ^ 2] := rfl

/-- Three-observable Koopman invariant dictionary `{x₁, x₂, x₁²}` on `ℝ²`. -/
def toy2dDict3 : Fin 3 → (Fin 2 → ℝ) → ℂ
  | 0, x => (x 0 : ℂ)
  | 1, x => (x 1 : ℂ)
  | 2, x => (x 0 : ℂ) ^ 2

/-- Entrywise evaluation of `toy2dDict3`. -/
@[simp, grind =]
lemma toy2dDict3_apply (i : Fin 3) (x : Fin 2 → ℝ) :
    toy2dDict3 i x = ![(x 0 : ℂ), (x 1 : ℂ), ((x 0 : ℂ) ^ 2)] i := by
  fin_cases i <;> rfl

/-- Exact `3 × 3` Koopman restriction matrix on `toy2dDict3`. -/
def toy2dMat3 (Δt a b : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 - Δt * a : ℂ), 0, 0;
     0, (1 - Δt * b : ℂ), 0;
     0, (Δt * b : ℂ), ((1 - Δt * a : ℂ) ^ 2)]

/-- Definitional unfolding of `toy2dMat3`. -/
lemma toy2dMat3_def (Δt a b : ℝ) :
    toy2dMat3 Δt a b =
      !![(1 - Δt * a : ℂ), 0, 0;
         0, (1 - Δt * b : ℂ), 0;
         0, (Δt * b : ℂ), ((1 - Δt * a : ℂ) ^ 2)] := rfl

/-- Exact Koopman closure of `toy2dDict3` under `toy2dMap`. -/
theorem toy2dDict3_comp_eq (Δt a b : ℝ) (j : Fin 3) (x : Fin 2 → ℝ) :
    toy2dDict3 j (toy2dMap Δt a b x) = ∑ i : Fin 3, toy2dMat3 Δt a b i j * toy2dDict3 i x := by
  fin_cases j
  · simp [toy2dDict3, toy2dMap, toy2dMat3, Fin.sum_univ_three]
  · simp [toy2dDict3, toy2dMap, toy2dMat3, Fin.sum_univ_three]
  · simp [toy2dDict3, toy2dMap, toy2dMat3, Fin.sum_univ_three]; ring

/-- Exact recovery of `toy2dMat3 Δt a b` by EDMD on `toy2dDict3` for any full-column-rank
snapshot matrix. -/
theorem edmdMatrix_toy2dDict3_eq {M_samp : ℕ} (Δt a b : ℝ) (xs : Fin M_samp → Fin 2 → ℝ)
    (hX : Function.Injective (evalMatrix toy2dDict3 xs).mulVec) :
    edmdMatrix toy2dDict3 (toy2dMap Δt a b) xs = toy2dMat3 Δt a b :=
  edmdMatrix_eq_of_linear_comp toy2dDict3 (toy2dMap Δt a b) xs (toy2dMat3 Δt a b) hX
    (toy2dDict3_comp_eq Δt a b)

/-- Parameter specialization of `toy2dMat3` at `Δt = 1 / 5`, `a = 2 / 5`, `b = 1`. -/
theorem toy2dMat3_spec :
    toy2dMat3 (1 / 5) (2 / 5) 1 =
      !![(23 / 25 : ℂ), 0, 0; 0, (4 / 5 : ℂ), 0; 0, (1 / 5 : ℂ), ((23 / 25 : ℂ) ^ 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toy2dMat3] <;> norm_num

/-- Explicit 3-point snapshot configuration in `ℝ²` giving full column rank for `toy2dDict3`. -/
def toy2dSample3 : Fin 3 → Fin 2 → ℝ :=
  ![![0, 1], ![1, 0], ![-1, 0]]

/-- Definitional unfolding of `toy2dSample3`. -/
lemma toy2dSample3_def : toy2dSample3 = ![![0, 1], ![1, 0], ![-1, 0]] := rfl

/-- Full column rank of `evalMatrix toy2dDict3 toy2dSample3`. -/
theorem injective_mulVec_evalMatrix_toy2dSample3 :
    Function.Injective (evalMatrix toy2dDict3 toy2dSample3).mulVec := by
  intro v₁ v₂ h
  have h0 : evalMatrix toy2dDict3 toy2dSample3 *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have r0 : v₁ 1 - v₂ 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toy2dDict3, toy2dSample3] using
      congrFun h0 0
  have r1 : (v₁ 0 - v₂ 0) + (v₁ 2 - v₂ 2) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toy2dDict3, toy2dSample3] using
      congrFun h0 1
  have r2 : -(v₁ 0 - v₂ 0) + (v₁ 2 - v₂ 2) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toy2dDict3, toy2dSample3] using
      congrFun h0 2
  have h2 : (2 : ℂ) * (v₁ 2 - v₂ 2) = 0 := by linear_combination r1 + r2
  have hv2 : v₁ 2 - v₂ 2 = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hv0 : v₁ 0 - v₂ 0 = 0 := by linear_combination r1 - hv2
  ext i
  fin_cases i
  · exact sub_eq_zero.mp hv0
  · exact sub_eq_zero.mp r0
  · exact sub_eq_zero.mp hv2

/-- Nine-observable cubic-degree monomial dictionary
`{x₁, x₂, x₁², x₁x₂, x₂², x₁³, x₁²x₂, x₁x₂², x₂³}`. -/
def toy2dDict9 : Fin 9 → (Fin 2 → ℝ) → ℂ
  | 0, x => (x 0 : ℂ)
  | 1, x => (x 1 : ℂ)
  | 2, x => (x 0 : ℂ) ^ 2
  | 3, x => (x 0 : ℂ) * (x 1 : ℂ)
  | 4, x => (x 1 : ℂ) ^ 2
  | 5, x => (x 0 : ℂ) ^ 3
  | 6, x => (x 0 : ℂ) ^ 2 * (x 1 : ℂ)
  | 7, x => (x 0 : ℂ) * (x 1 : ℂ) ^ 2
  | 8, x => (x 1 : ℂ) ^ 3

/-- Entrywise evaluation of `toy2dDict9`. -/
@[simp, grind =]
lemma toy2dDict9_apply (i : Fin 9) (x : Fin 2 → ℝ) :
    toy2dDict9 i x =
      ![(x 0 : ℂ), (x 1 : ℂ), (x 0 : ℂ) ^ 2, (x 0 : ℂ) * (x 1 : ℂ), (x 1 : ℂ) ^ 2,
        (x 0 : ℂ) ^ 3, (x 0 : ℂ) ^ 2 * (x 1 : ℂ), (x 0 : ℂ) * (x 1 : ℂ) ^ 2, (x 1 : ℂ) ^ 3] i := by
  fin_cases i <;> rfl

/-- Permuted nine-observable monomial dictionary
`{x₁, x₁x₂, x₁³, x₂, x₁², x₂², x₁²x₂, x₁x₂², x₂³}`. -/
def toy2dDict9Perm : Fin 9 → (Fin 2 → ℝ) → ℂ
  | 0, x => (x 0 : ℂ)
  | 1, x => (x 0 : ℂ) * (x 1 : ℂ)
  | 2, x => (x 0 : ℂ) ^ 3
  | 3, x => (x 1 : ℂ)
  | 4, x => (x 0 : ℂ) ^ 2
  | 5, x => (x 1 : ℂ) ^ 2
  | 6, x => (x 0 : ℂ) ^ 2 * (x 1 : ℂ)
  | 7, x => (x 0 : ℂ) * (x 1 : ℂ) ^ 2
  | 8, x => (x 1 : ℂ) ^ 3

/-- Entrywise evaluation of `toy2dDict9Perm`. -/
@[simp, grind =]
lemma toy2dDict9Perm_apply (i : Fin 9) (x : Fin 2 → ℝ) :
    toy2dDict9Perm i x =
      ![(x 0 : ℂ), (x 0 : ℂ) * (x 1 : ℂ), (x 0 : ℂ) ^ 3, (x 1 : ℂ), (x 0 : ℂ) ^ 2,
        (x 1 : ℂ) ^ 2, (x 0 : ℂ) ^ 2 * (x 1 : ℂ), (x 0 : ℂ) * (x 1 : ℂ) ^ 2, (x 1 : ℂ) ^ 3] i := by
  fin_cases i <;> rfl

private lemma toy2dDict9_sub3_eq :
    (fun i : Fin 3 ↦ toy2dDict9 (i.castLE (by decide : 3 ≤ 9))) = toy2dDict3 := by
  ext i x
  fin_cases i <;> rfl

/-- Block structure of `edmdMatrix toy2dDict9 (toy2dMap Δt a b) xs`: the top-left `3 × 3` block
equals `toy2dMat3 Δt a b` and the bottom-left `6 × 3` block vanishes identically. -/
theorem edmdMatrix_toy2dDict9_blocks {M_samp : ℕ} (Δt a b : ℝ) (xs : Fin M_samp → Fin 2 → ℝ)
    (hX : Function.Injective (evalMatrix toy2dDict9 xs).mulVec) :
    topLeftBlock (by decide : 3 ≤ 9) (edmdMatrix toy2dDict9 (toy2dMap Δt a b) xs) =
        toy2dMat3 Δt a b ∧
      bottomLeftBlock (by decide : 3 ≤ 9) (edmdMatrix toy2dDict9 (toy2dMap Δt a b) xs) = 0 := by
  have hinv : ∀ j : Fin 3, ∃ c : Fin 3 → ℂ,
      ∀ z : Fin 2 → ℝ, toy2dDict9 (j.castLE (by decide : 3 ≤ 9)) (toy2dMap Δt a b z) =
        ∑ i : Fin 3, c i * toy2dDict9 (i.castLE (by decide : 3 ≤ 9)) z := fun j ↦
    ⟨fun i ↦ toy2dMat3 Δt a b i j, fun z ↦ by
      have hj := congrFun toy2dDict9_sub3_eq j
      have hi : ∀ i : Fin 3, toy2dDict9 (i.castLE (by decide : 3 ≤ 9)) = toy2dDict3 i :=
        fun i ↦ congrFun toy2dDict9_sub3_eq i
      simp_rw [hj, hi]
      exact toy2dDict3_comp_eq Δt a b j z⟩
  refine ⟨?_, bottomLeftBlock_edmdMatrix_eq_zero_of_invariant (by decide : 3 ≤ 9) toy2dDict9
    (toy2dMap Δt a b) xs hX hinv⟩
  rw [topLeftBlock_edmdMatrix_eq_of_invariant (by decide : 3 ≤ 9) toy2dDict9 (toy2dMap Δt a b)
    xs hX hinv, toy2dDict9_sub3_eq]
  exact edmdMatrix_toy2dDict3_eq Δt a b xs
    (by simpa [toy2dDict9_sub3_eq] using
      injective_mulVec_evalMatrix_sub (by decide : 3 ≤ 9) toy2dDict9 xs hX)

private def toy2dPerm3Mat (Δt a b : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 - Δt * a : ℂ), 0, 0;
     0, ((1 - Δt * a) * (1 - Δt * b) : ℂ), 0;
     0, ((1 - Δt * a) * (Δt * b) : ℂ), ((1 - Δt * a : ℂ) ^ 3)]

private lemma toy2dDict9Perm_comp3 (Δt a b : ℝ) (j : Fin 3) (z : Fin 2 → ℝ) :
    toy2dDict9Perm (j.castLE (by decide : 3 ≤ 9)) (toy2dMap Δt a b z) =
      ∑ i : Fin 3, toy2dPerm3Mat Δt a b i j *
        toy2dDict9Perm (i.castLE (by decide : 3 ≤ 9)) z := by
  fin_cases j
  · simp [toy2dDict9Perm, toy2dMap, toy2dPerm3Mat, Fin.sum_univ_three]
  · simp [toy2dDict9Perm, toy2dMap, toy2dPerm3Mat, Fin.sum_univ_three]; ring
  · simp [toy2dDict9Perm, toy2dMap, toy2dPerm3Mat, Fin.sum_univ_three]; ring

/-- Block structure of `edmdMatrix toy2dDict9Perm (toy2dMap Δt a b) xs` on the 3-observable
sub-dictionary `{x₁, x₁x₂, x₁³}`. -/
theorem edmdMatrix_toy2dDict9Perm_blocks3 {M_samp : ℕ} (Δt a b : ℝ)
    (xs : Fin M_samp → Fin 2 → ℝ)
    (hX : Function.Injective (evalMatrix toy2dDict9Perm xs).mulVec) :
    bottomLeftBlock (by decide : 3 ≤ 9) (edmdMatrix toy2dDict9Perm (toy2dMap Δt a b) xs) = 0 ∧
      topLeftBlock (by decide : 3 ≤ 9) (edmdMatrix toy2dDict9Perm (toy2dMap Δt a b) xs) =
        !![(1 - Δt * a : ℂ), 0, 0;
           0, ((1 - Δt * a) * (1 - Δt * b) : ℂ), 0;
           0, ((1 - Δt * a) * (Δt * b) : ℂ), ((1 - Δt * a : ℂ) ^ 3)] := by
  have hinv : ∀ j : Fin 3, ∃ c : Fin 3 → ℂ,
      ∀ z : Fin 2 → ℝ, toy2dDict9Perm (j.castLE (by decide : 3 ≤ 9)) (toy2dMap Δt a b z) =
        ∑ i : Fin 3, c i * toy2dDict9Perm (i.castLE (by decide : 3 ≤ 9)) z := fun j ↦
    ⟨fun i ↦ toy2dPerm3Mat Δt a b i j, toy2dDict9Perm_comp3 Δt a b j⟩
  refine ⟨bottomLeftBlock_edmdMatrix_eq_zero_of_invariant (by decide : 3 ≤ 9) toy2dDict9Perm
    (toy2dMap Δt a b) xs hX hinv, ?_⟩
  rw [topLeftBlock_edmdMatrix_eq_of_invariant (by decide : 3 ≤ 9) toy2dDict9Perm
    (toy2dMap Δt a b) xs hX hinv]
  exact edmdMatrix_eq_of_linear_comp
    (fun i : Fin 3 ↦ toy2dDict9Perm (i.castLE (by decide : 3 ≤ 9))) (toy2dMap Δt a b) xs
    (toy2dPerm3Mat Δt a b)
    (injective_mulVec_evalMatrix_sub (by decide : 3 ≤ 9) toy2dDict9Perm xs hX)
    (toy2dDict9Perm_comp3 Δt a b)

/-- Vanishing of the `4 × 5` bottom-left block of `edmdMatrix toy2dDict9Perm (toy2dMap Δt a b) xs`
on the 5-observable invariant sub-dictionary `{x₁, x₁x₂, x₁³, x₂, x₁²}`. -/
theorem edmdMatrix_toy2dDict9Perm_blocks5 {M_samp : ℕ} (Δt a b : ℝ)
    (xs : Fin M_samp → Fin 2 → ℝ)
    (hX : Function.Injective (evalMatrix toy2dDict9Perm xs).mulVec) :
    bottomLeftBlock (by decide : 5 ≤ 9)
      (edmdMatrix toy2dDict9Perm (toy2dMap Δt a b) xs) = 0 := by
  refine bottomLeftBlock_edmdMatrix_eq_zero_of_invariant (by decide : 5 ≤ 9) toy2dDict9Perm
    (toy2dMap Δt a b) xs hX fun j ↦ ?_
  fin_cases j
  · refine ⟨![(1 - Δt * a : ℂ), 0, 0, 0, 0], fun z ↦ ?_⟩
    simp [toy2dDict9Perm, toy2dMap, Fin.sum_univ_five]
  · refine ⟨![0, ((1 - Δt * a) * (1 - Δt * b) : ℂ), ((1 - Δt * a) * (Δt * b) : ℂ), 0, 0],
      fun z ↦ ?_⟩
    simp [toy2dDict9Perm, toy2dMap, Fin.sum_univ_five]; ring
  · refine ⟨![0, 0, ((1 - Δt * a : ℂ) ^ 3), 0, 0], fun z ↦ ?_⟩
    simp [toy2dDict9Perm, toy2dMap, Fin.sum_univ_five]; ring
  · refine ⟨![0, 0, 0, (1 - Δt * b : ℂ), (Δt * b : ℂ)], fun z ↦ ?_⟩
    simp [toy2dDict9Perm, toy2dMap, Fin.sum_univ_five]
  · refine ⟨![0, 0, 0, 0, ((1 - Δt * a : ℂ) ^ 2)], fun z ↦ ?_⟩
    simp [toy2dDict9Perm, toy2dMap, Fin.sum_univ_five]; ring

/-- Explicit 9-point snapshot configuration in `ℝ²` giving full column rank for both `toy2dDict9`
and `toy2dDict9Perm`. -/
def toy2dSample9 : Fin 9 → Fin 2 → ℝ :=
  ![![1, 0], ![-1, 0], ![2, 0], ![0, 1], ![0, -1], ![0, 2], ![1, 1], ![-1, 1], ![1, -1]]

/-- Definitional unfolding of `toy2dSample9`. -/
lemma toy2dSample9_def :
    toy2dSample9 =
      ![![1, 0], ![-1, 0], ![2, 0], ![0, 1], ![0, -1], ![0, 2], ![1, 1], ![-1, 1], ![1, -1]] :=
  rfl

private lemma solve_three_axis {a b c : ℂ}
    (h1 : a + b + c = 0) (h2 : -a + b - c = 0) (h3 : 2 * a + 4 * b + 8 * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hb2 : (2 : ℂ) * b = 0 := by linear_combination h1 + h2
  have hb : b = 0 := (mul_eq_zero.mp hb2).resolve_left (by norm_num)
  rw [hb] at h1 h3
  have hc6 : (6 : ℂ) * c = 0 := by linear_combination h3 - 2 * h1
  have hc : c = 0 := (mul_eq_zero.mp hc6).resolve_left (by norm_num)
  have ha : a = 0 := by linear_combination h1 - hc
  exact ⟨ha, hb, hc⟩

/-- Full column rank of `evalMatrix toy2dDict9 toy2dSample9`. -/
theorem injective_mulVec_evalMatrix_toy2dSample9 :
    Function.Injective (evalMatrix toy2dDict9 toy2dSample9).mulVec := by
  intro v₁ v₂ h
  have h0 : evalMatrix toy2dDict9 toy2dSample9 *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  let d : Fin 9 → ℂ := v₁ - v₂
  have row_eq : ∀ m : Fin 9, ∑ i : Fin 9, toy2dDict9 i (toy2dSample9 m) * d i = 0 := fun m ↦ by
    simpa [d, Matrix.mulVec, dotProduct] using congrFun h0 m
  have r0 : d 0 + d 2 + d 5 = 0 := by
    have hr := row_eq 0; rw [sum_fin_nine] at hr
    dsimp only [toy2dDict9, toy2dSample9] at hr; norm_num at hr; linear_combination hr
  have r1 : -d 0 + d 2 - d 5 = 0 := by
    have hr := row_eq 1; rw [sum_fin_nine] at hr
    dsimp only [toy2dDict9, toy2dSample9] at hr; norm_num at hr; linear_combination hr
  have r2 : 2 * d 0 + 4 * d 2 + 8 * d 5 = 0 := by
    have hr := row_eq 2; rw [sum_fin_nine] at hr
    dsimp only [toy2dDict9, toy2dSample9] at hr; norm_num at hr; linear_combination hr
  have r3 : d 1 + d 4 + d 8 = 0 := by
    have hr := row_eq 3; rw [sum_fin_nine] at hr
    dsimp only [toy2dDict9, toy2dSample9] at hr; norm_num at hr; linear_combination hr
  have r4 : -d 1 + d 4 - d 8 = 0 := by
    have hr := row_eq 4; rw [sum_fin_nine] at hr
    dsimp only [toy2dDict9, toy2dSample9] at hr; norm_num at hr; linear_combination hr
  have r5 : 2 * d 1 + 4 * d 4 + 8 * d 8 = 0 := by
    have hr := row_eq 5; rw [sum_fin_nine] at hr
    dsimp only [toy2dDict9, toy2dSample9] at hr; norm_num at hr; linear_combination hr
  have r6 : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7 + d 8 = 0 := by
    have hr := row_eq 6; rw [sum_fin_nine] at hr
    dsimp only [toy2dDict9, toy2dSample9] at hr; norm_num at hr; linear_combination hr
  have r7 : -d 0 + d 1 + d 2 - d 3 + d 4 - d 5 + d 6 - d 7 + d 8 = 0 := by
    have hr := row_eq 7; rw [sum_fin_nine] at hr
    dsimp only [toy2dDict9, toy2dSample9] at hr; norm_num at hr; linear_combination hr
  have r8 : d 0 - d 1 + d 2 - d 3 + d 4 + d 5 - d 6 + d 7 - d 8 = 0 := by
    have hr := row_eq 8; rw [sum_fin_nine] at hr
    dsimp only [toy2dDict9, toy2dSample9] at hr; norm_num at hr; linear_combination hr
  obtain ⟨hd0, hd2, hd5⟩ := solve_three_axis r0 r1 r2
  obtain ⟨hd1, hd4, hd8⟩ := solve_three_axis r3 r4 r5
  have hd6_2 : (2 : ℂ) * d 6 = 0 := by
    rw [hd1, hd2, hd4, hd8] at r6 r7
    linear_combination r6 + r7
  have hd6 : d 6 = 0 := (mul_eq_zero.mp hd6_2).resolve_left (by norm_num)
  have hd7_2 : (2 : ℂ) * d 7 = 0 := by
    rw [hd0, hd2, hd4, hd5] at r6 r8
    linear_combination r6 + r8
  have hd7 : d 7 = 0 := (mul_eq_zero.mp hd7_2).resolve_left (by norm_num)
  have hd3 : d 3 = 0 := by
    rw [hd0, hd1, hd2, hd4, hd5, hd6, hd7, hd8] at r6
    linear_combination r6
  ext i
  fin_cases i <;> exact sub_eq_zero.mp ‹_›

private def toy2dPermEquiv : Fin 9 ≃ Fin 9 where
  toFun := ![0, 3, 5, 1, 2, 4, 6, 7, 8]
  invFun := ![0, 3, 4, 1, 5, 2, 6, 7, 8]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma toy2dDict9Perm_eq_comp (i : Fin 9) (x : Fin 2 → ℝ) :
    toy2dDict9Perm i x = toy2dDict9 (toy2dPermEquiv i) x := by
  fin_cases i <;> rfl

/-- Full column rank of `evalMatrix toy2dDict9Perm toy2dSample9`. -/
theorem injective_mulVec_evalMatrix_toy2dSample9Perm :
    Function.Injective (evalMatrix toy2dDict9Perm toy2dSample9).mulVec := by
  intro v₁ v₂ h
  have hmul : (evalMatrix toy2dDict9 toy2dSample9).mulVec (v₁ ∘ toy2dPermEquiv.symm) =
      (evalMatrix toy2dDict9 toy2dSample9).mulVec (v₂ ∘ toy2dPermEquiv.symm) := by
    ext m
    have hm : ((evalMatrix toy2dDict9Perm toy2dSample9) *ᵥ v₁) m =
        ((evalMatrix toy2dDict9Perm toy2dSample9) *ᵥ v₂) m := congrFun h m
    simp only [Matrix.mulVec, dotProduct, evalMatrix_apply, toy2dDict9Perm_eq_comp] at hm ⊢
    rwa [← Equiv.sum_comp toy2dPermEquiv (fun j ↦ toy2dDict9 j (toy2dSample9 m) *
      (v₁ ∘ toy2dPermEquiv.symm) j),
      ← Equiv.sum_comp toy2dPermEquiv (fun j ↦ toy2dDict9 j (toy2dSample9 m) *
        (v₂ ∘ toy2dPermEquiv.symm) j)]
  have heq := injective_mulVec_evalMatrix_toy2dSample9 hmul
  ext i
  simpa using congrFun heq (toy2dPermEquiv i)

end Toy2D

/-! ### 2. Three-State Example A: Well-Mixed Internal Block -/

section ExampleA

/-- Three-state transition matrix `P_A(ε, β)` with well-mixed `2 × 2` internal block. -/
def exampleAMatrix (ε β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1 - ε, ε; 1 - ε, 0, ε; β, β, 1 - 2 * β]

/-- Definitional unfolding of `exampleAMatrix`. -/
lemma exampleAMatrix_def (ε β : ℝ) :
    exampleAMatrix ε β = !![0, 1 - ε, ε; 1 - ε, 0, ε; β, β, 1 - 2 * β] := rfl

/-- Top-right zeroed and row-renormalized matrix `P_A^{(0)}(β)`. -/
def exampleAP0Matrix (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, 0, 0; β, β, 1 - 2 * β]

/-- Definitional unfolding of `exampleAP0Matrix`. -/
lemma exampleAP0Matrix_def (β : ℝ) :
    exampleAP0Matrix β = !![0, 1, 0; 1, 0, 0; β, β, 1 - 2 * β] := rfl

/-- Internal `2 × 2` swap block `P_A^{11,(0)}`. -/
def exampleABlock11 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

/-- Definitional unfolding of `exampleABlock11`. -/
lemma exampleABlock11_def : exampleABlock11 = !![0, 1; 1, 0] := rfl

@[simp]
private lemma topLeftBlock_exampleAP0Matrix (β : ℝ) :
    topLeftBlock (by omega : 2 ≤ 3) (exampleAP0Matrix β) = exampleABlock11 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `exampleAMatrix ε β` is row-stochastic for `ε ∈ (0, 1)` and `β ∈ (0, 1 / 2]`. -/
theorem exampleAMatrix_mem_rowStochastic {ε β : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : β ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    exampleAMatrix ε β ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [exampleAMatrix] <;> linarith [hε.1, hε.2, hβ.1, hβ.2]
  · fin_cases i <;> simp [exampleAMatrix, Fin.sum_univ_three]; ring

private lemma exampleAMatrix_top_row_pos {ε β : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ i : Fin 2, 0 < ∑ j : Fin 2, exampleAMatrix ε β (i.castLE (by omega)) (j.castLE (by omega)) :=
  fun i ↦ by
    fin_cases i <;> simp [exampleAMatrix, Fin.sum_univ_two] <;> linarith [hε.2]

/-- Zeroing the top-right block of `exampleAMatrix ε β` and renormalizing the top two rows
produces `exampleAP0Matrix β`. -/
theorem zeroTopRightAndRenorm_exampleAMatrix {ε β : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    zeroTopRightAndRenorm (by omega : 2 ≤ 3) (exampleAMatrix ε β) = exampleAP0Matrix β := by
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.2.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zeroTopRightAndRenorm_apply, exampleAMatrix, exampleAP0Matrix, Fin.sum_univ_two, h1ε]

/-- The `L^∞` operator norm of the top-right leakage block of `exampleAMatrix ε β` is `ε`. -/
theorem linfty_opNorm_topRightBlock_exampleAMatrix {ε β : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ‖topRightBlock (by omega : 2 ≤ 3) (exampleAMatrix ε β)‖ = ε := by
  rw [linfty_opNorm_fin_two_one]
  simp [exampleAMatrix, abs_of_pos hε.1]

/-- The bottom-right coupling parameter `η = 1 - ‖P_A^{22}‖_∞` equals `2 * β` for
`β ∈ (0, 1 / 2]`. -/
theorem couplingEta_exampleAMatrix {ε β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    couplingEta (by omega : 2 ≤ 3) (exampleAMatrix ε β) = 2 * β := by
  have h22 : bottomRightBlock (by omega : 2 ≤ 3) (exampleAMatrix ε β) 0 0 = 1 - 2 * β := rfl
  rw [couplingEta_def, linfty_opNorm_fin_one, h22, abs_of_nonneg (by linarith [hβ.2])]
  ring

/-- Closed-form damped resolvent `(I - α P_A^{11,(0)})⁻¹` for `α ∈ (0, 1)`. -/
theorem dampedResolvent_exampleABlock11 {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    dampedResolvent exampleABlock11 α = (1 - α ^ 2)⁻¹ • !![1, α; α, 1] := by
  have hden : 1 - α ^ 2 ≠ 0 := by nlinarith [hα.1, hα.2]
  rw [dampedResolvent_def]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, exampleABlock11] <;>
    field_simp [hden] <;> ring

/-- The internal standard PageRank vector of `exampleABlock11` is uniform `[1 / 2, 1 / 2]`. -/
theorem prVec_exampleABlock11 {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    prVec exampleABlock11 α = ![1 / 2, 1 / 2] := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  have h2 : 1 + α ≠ 0 := by linarith [hα.1]
  have hd1 : 1 - α ^ 2 ≠ 0 := by nlinarith [hα.1, hα.2]
  ext j
  rw [prVec_def, pprVec_apply, dampedResolvent_exampleABlock11 hα]
  fin_cases j <;>
    simp [prPrefVec_apply, Fin.sum_univ_two] <;>
    field_simp [h1, h2, hd1] <;> ring

/-- In Example A, the PageRank mixing condition holds if and only if `0 < α * β`. -/
theorem exampleA_pr_mixing_iff {ε β α : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : β ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (((3 - 2 : ℕ) : ℝ) * (1 - α) /
        (2 * (1 - α + α * couplingEta (by omega : 2 ≤ 3) (exampleAMatrix ε β))) <
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
        (prVec (topLeftBlock (by omega : 2 ≤ 3)
          (zeroTopRightAndRenorm (by omega : 2 ≤ 3) (exampleAMatrix ε β))) α)) ↔
      0 < α * β := by
  rw [couplingEta_exampleAMatrix hβ, zeroTopRightAndRenorm_exampleAMatrix hε,
    topLeftBlock_exampleAP0Matrix, prVec_exampleABlock11 hα, inf'_fin_two]
  have hden : 0 < 2 * (1 - α + α * (2 * β)) := by nlinarith [hα.1, hα.2, hβ.1]
  have hmin : min ((![1 / 2, 1 / 2] : Fin 2 → ℝ) 0) ((![1 / 2, 1 / 2] : Fin 2 → ℝ) 1) = 1 / 2 :=
    min_self (1 / 2)
  have hnum : ((3 - 2 : ℕ) : ℝ) * (1 - α) = 1 - α := by norm_num
  rw [hmin, hnum, div_lt_div_iff₀ hden zero_lt_two]
  constructor <;> intro h <;> linarith

/-- In Example A, the PageRank mixing condition holds unconditionally for all `α ∈ (0, 1)` and
`β ∈ (0, 1 / 2]`. -/
theorem exampleA_pr_mixing {ε β α : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : β ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ((3 - 2 : ℕ) : ℝ) * (1 - α) /
        (2 * (1 - α + α * couplingEta (by omega : 2 ≤ 3) (exampleAMatrix ε β))) <
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
        (prVec (topLeftBlock (by omega : 2 ≤ 3)
          (zeroTopRightAndRenorm (by omega : 2 ≤ 3) (exampleAMatrix ε β))) α) :=
  (exampleA_pr_mixing_iff hε hβ hα).mpr (mul_pos hα.1 hβ.1)

private lemma dampedResolvent_exampleAP0Matrix {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : 0 < β) :
    dampedResolvent (exampleAP0Matrix β) α =
      !![(1 - α ^ 2)⁻¹, α * (1 - α ^ 2)⁻¹, 0;
         α * (1 - α ^ 2)⁻¹, (1 - α ^ 2)⁻¹, 0;
         α * β * ((1 - α) * (1 - α + 2 * α * β))⁻¹,
           α * β * ((1 - α) * (1 - α + 2 * α * β))⁻¹,
           (1 - α + 2 * α * β)⁻¹] := by
  obtain ⟨d1, hd1_eq⟩ : ∃ d1 : ℝ, d1 = 1 - α ^ 2 := ⟨_, rfl⟩
  obtain ⟨d2, hd2_eq⟩ : ∃ d2 : ℝ, d2 = 1 - α + 2 * α * β := ⟨_, rfl⟩
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  have h2 : 1 + α ≠ 0 := by linarith [hα.1]
  have hd1 : d1 ≠ 0 := by rw [hd1_eq]; nlinarith [hα.1, hα.2]
  have hd2 : d2 ≠ 0 := by rw [hd2_eq]; nlinarith [hα.1, hα.2, hβ]
  rw [← hd1_eq, ← hd2_eq, dampedResolvent_def]
  refine Matrix.inv_eq_right_inv (mul_fin_three_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.isValue] <;>
    dsimp [exampleAP0Matrix] <;>
    norm_num <;>
    field_simp [h1, h2, hd1, hd2] <;>
    (try rw [hd1_eq]) <;>
    (try rw [hd2_eq]) <;>
    ring

/-- Exact auxiliary standard PageRank vector of `exampleAP0Matrix β`. -/
theorem prVec_exampleAP0Matrix {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) :
    prVec (exampleAP0Matrix β) α =
      ![(1 - α + 3 * α * β) / (3 * (1 - α + 2 * α * β)),
        (1 - α + 3 * α * β) / (3 * (1 - α + 2 * α * β)),
        (1 - α) / (3 * (1 - α + 2 * α * β))] := by
  obtain ⟨d1, hd1_eq⟩ : ∃ d1 : ℝ, d1 = 1 - α ^ 2 := ⟨_, rfl⟩
  obtain ⟨d2, hd2_eq⟩ : ∃ d2 : ℝ, d2 = 1 - α + 2 * α * β := ⟨_, rfl⟩
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  have h2 : 1 + α ≠ 0 := by linarith [hα.1]
  have hd1 : d1 ≠ 0 := by rw [hd1_eq]; nlinarith [hα.1, hα.2]
  have hd2 : d2 ≠ 0 := by rw [hd2_eq]; nlinarith [hα.1, hα.2, hβ]
  have hres := dampedResolvent_exampleAP0Matrix hα hβ
  rw [← hd1_eq] at hres
  rw [← hd2_eq] at hres ⊢
  rw [prVec_def, pprVec_fin_three hres]
  refine vec3_cons_eq_of_entries ?_ ?_ ?_ <;>
    field_simp [h1, h2, hd1, hd2] <;>
    (try rw [hd1_eq]) <;>
    rw [hd2_eq] <;>
    ring

/-- Closed-form auxiliary standard PageRank gap on `exampleAP0Matrix β`. -/
theorem prGap_exampleAP0Matrix {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) :
    prGap 2 3 (by omega) (by omega) (exampleAP0Matrix β) α = α * β / (1 - α + 2 * α * β) := by
  rw [prGap_def, prVec_exampleAP0Matrix hα hβ, vecGap_fin_three_vec, min_self, ← sub_div]
  have hnum : 1 - α + 3 * α * β - (1 - α) = 3 * (α * β) := by ring
  rw [hnum, mul_div_mul_left _ _ (by norm_num)]

/-- In Example A, seed `{0}` reaches every state in the `2 × 2` internal block. -/
theorem exampleA_reachable :
    ∀ i : Fin 2, ∃ v ∈ ({0} : Finset (Fin 2)), IsReachableInBlock exampleABlock11 v i := by
  intro i
  refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [exampleABlock11]⟩

/-- Closed-form single-seed PPR vector on `exampleAP0Matrix β` with seed `{0}`. -/
theorem multiSeedPprVec_exampleAP0Matrix_seed0 {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : 0 < β) :
    multiSeedPprVec (exampleAP0Matrix β) (liftSeed (by omega : 2 ≤ 3) {0}) α =
      ![1 / (1 + α), α / (1 + α), 0] := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  have h2 : 1 + α ≠ 0 := by linarith [hα.1]
  have hd1 : 1 - α ^ 2 ≠ 0 := by nlinarith [hα.1, hα.2]
  ext j
  rw [multiSeedPprVec_def, pprVec_apply, liftSeed_fin2_singleton,
    dampedResolvent_exampleAP0Matrix hα hβ]
  fin_cases j
  · simp [seedPrefVec_apply]; field_simp [h1, h2, hd1]; ring
  · simp [seedPrefVec_apply]; field_simp [h1, h2, hd1]; ring
  · simp [seedPrefVec_apply]

/-- Closed-form auxiliary single-seed PPR gap on `exampleAP0Matrix β` with seed `{0}`. -/
theorem pprGap_exampleAP0Matrix_seed0 {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) :
    pprGap 2 3 (by omega) (by omega) (exampleAP0Matrix β) {0} α = α / (1 + α) := by
  have h2 : 0 < 1 + α := by linarith [hα.1]
  have hmin : min (1 / (1 + α)) (α / (1 + α)) = α / (1 + α) :=
    min_eq_right (div_le_div_of_nonneg_right hα.2.le h2.le)
  have hseed : ({0} : Finset (Fin 3)) = liftSeed (by omega : 2 ≤ 3) {0} := by
    rw [liftSeed_fin2_singleton]; rfl
  rw [pprGap_def, hseed, multiSeedPprVec_exampleAP0Matrix_seed0 hα hβ, vecGap_fin_three_vec, hmin,
    sub_zero]

/-- Equivalent form of the Example A standard PageRank detection condition at `β = 1 / 2`. -/
theorem exampleA_pr_window_iff (ε α : ℝ) :
    ε < (1 - α) / 8 ↔ α < 1 - 8 * ε := by
  constructor <;> intro h <;> linarith

/-- In Example A at `β = 1 / 2`, standard PageRank achieves a strictly positive separation gap
on `exampleAMatrix ε (1 / 2)` for every `α ∈ (0, 1)` with `α < 1 - 8 * ε`. -/
theorem exampleA_pr_gap_pos {ε α : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hwin : α < 1 - 8 * ε) :
    0 < prGap 2 3 (by omega) (by omega) (exampleAMatrix ε (1 / 2)) α := by
  let P := exampleAMatrix ε (1 / 2)
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    exampleAMatrix_mem_rowStochastic hε ⟨by norm_num, le_rfl⟩
  have hpos := exampleAMatrix_top_row_pos (β := 1 / 2) hε
  have hs_nn : ∀ i : Fin 3, 0 ≤ prPrefVec 3 i := fun _ ↦ by norm_num [prPrefVec_apply]
  have hs_sum : ∑ i : Fin 3, prPrefVec 3 i = 1 := by simp [prPrefVec_apply]
  have hp0 : zeroTopRightAndRenorm (by omega : 2 ≤ 3) P = exampleAP0Matrix (1 / 2) :=
    zeroTopRightAndRenorm_exampleAMatrix hε
  have hgap_eq : vecGap (by omega : 0 < 2) (by omega : 2 < 3)
      (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (prPrefVec 3) α) = α / 2 := by
    rw [hp0, ← prVec_def, ← prGap_def, prGap_exampleAP0Matrix hα (by norm_num)]
    have hden : 1 - α + 2 * α * (1 / 2 : ℝ) = 1 := by ring
    rw [hden, div_one]
    ring
  have hgap : 0 < vecGap (by omega : 0 < 2) (by omega : 2 < 3)
      (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (prPrefVec 3) α) := by
    rw [hgap_eq]; linarith [hα.1]
  have hlt : ‖topRightBlock (by omega : 2 ≤ 3) P‖ <
      ((1 - α) / (4 * α)) *
        vecGap (by omega : 0 < 2) (by omega : 2 < 3)
          (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (prPrefVec 3) α) := by
    rw [linfty_opNorm_topRightBlock_exampleAMatrix hε, hgap_eq]
    have h1 : ((1 - α) / (4 * α)) * (α / 2) = (1 - α) / 8 := by
      field_simp [hα.1.ne']
      ring
    rw [h1]
    exact (exampleA_pr_window_iff ε α).mpr hwin
  exact vecGap_pos_of_linfty_opNorm_topRight_lt (by omega) (by omega) hP hpos hs_nn hs_sum
    hα.1 hα.2 hgap hlt

/-- Equivalent form of the Example A single-seed PPR detection condition at `β = 1 / 2`. -/
theorem exampleA_ppr_window_iff {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ε < (1 - α) / (4 * (1 + α)) ↔ α < (1 - 4 * ε) / (1 + 4 * ε) := by
  have hd1 : 0 < 4 * (1 + α) := by linarith
  have hd2 : 0 < 1 + 4 * ε := by linarith
  rw [lt_div_iff₀ hd1, lt_div_iff₀ hd2]
  constructor <;> intro h <;> linarith

/-- In Example A at `β = 1 / 2`, single-seed PPR with seed `{0}` achieves a strictly positive
separation gap on `exampleAMatrix ε (1 / 2)` for every `α ∈ (0, 1)` with
`α < (1 - 4 * ε) / (1 + 4 * ε)`. -/
theorem exampleA_ppr_gap_pos {ε α : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hwin : α < (1 - 4 * ε) / (1 + 4 * ε)) :
    0 < pprGap 2 3 (by omega) (by omega) (exampleAMatrix ε (1 / 2))
      (liftSeed (by omega : 2 ≤ 3) {0}) α := by
  let P := exampleAMatrix ε (1 / 2)
  let S : Finset (Fin 3) := liftSeed (by omega : 2 ≤ 3) {0}
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    exampleAMatrix_mem_rowStochastic hε ⟨by norm_num, le_rfl⟩
  have hpos := exampleAMatrix_top_row_pos (β := 1 / 2) hε
  have hs_nn : ∀ i : Fin 3, 0 ≤ seedPrefVec S i := fun i ↦ by
    rw [seedPrefVec_apply]; split_ifs <;> positivity
  have hs_sum : ∑ i : Fin 3, seedPrefVec S i = 1 := by
    simp [S, seedPrefVec_apply]
  have hp0 : zeroTopRightAndRenorm (by omega : 2 ≤ 3) P = exampleAP0Matrix (1 / 2) :=
    zeroTopRightAndRenorm_exampleAMatrix hε
  have hgap_eq : vecGap (by omega : 0 < 2) (by omega : 2 < 3)
      (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (seedPrefVec S) α) =
      α / (1 + α) := by
    dsimp only [S]
    rw [hp0, ← multiSeedPprVec_def, liftSeed_fin2_singleton]
    change pprGap 2 3 (by omega) (by omega) (exampleAP0Matrix (1 / 2)) {0} α = _
    exact pprGap_exampleAP0Matrix_seed0 hα (by norm_num)
  have hgap : 0 < vecGap (by omega : 0 < 2) (by omega : 2 < 3)
      (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (seedPrefVec S) α) := by
    rw [hgap_eq]
    exact div_pos hα.1 (by linarith [hα.1])
  have hlt : ‖topRightBlock (by omega : 2 ≤ 3) P‖ <
      ((1 - α) / (4 * α)) *
        vecGap (by omega : 0 < 2) (by omega : 2 < 3)
          (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (seedPrefVec S) α) := by
    rw [linfty_opNorm_topRightBlock_exampleAMatrix hε, hgap_eq]
    have h1 : ((1 - α) / (4 * α)) * (α / (1 + α)) = (1 - α) / (4 * (1 + α)) := by
      field_simp [hα.1.ne', (by linarith [hα.1] : 1 + α ≠ 0)]
    rw [h1]
    exact (exampleA_ppr_window_iff hε.1 hα.1).mpr hwin
  exact vecGap_pos_of_linfty_opNorm_topRight_lt (by omega) (by omega) hP hpos hs_nn hs_sum
    hα.1 hα.2 hgap hlt

end ExampleA

/-! ### 3. Three-State Example B: Starved Non-Mixing Internal Block -/

section ExampleB

/-- Three-state transition matrix `P_B(ε, β)` with a starved second column in its `2 × 2`
internal block. -/
def exampleBMatrix (ε β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - ε, 0, ε; 1, 0, 0; β, β, 1 - 2 * β]

/-- Definitional unfolding of `exampleBMatrix`. -/
lemma exampleBMatrix_def (ε β : ℝ) :
    exampleBMatrix ε β = !![1 - ε, 0, ε; 1, 0, 0; β, β, 1 - 2 * β] := rfl

/-- Top-right zeroed and row-renormalized matrix `P_B^{(0)}(β)`. -/
def exampleBP0Matrix (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1, 0, 0; β, β, 1 - 2 * β]

/-- Definitional unfolding of `exampleBP0Matrix`. -/
lemma exampleBP0Matrix_def (β : ℝ) :
    exampleBP0Matrix β = !![1, 0, 0; 1, 0, 0; β, β, 1 - 2 * β] := rfl

/-- Internal `2 × 2` starved block `P_B^{11,(0)}`. -/
def exampleBBlock11 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 1, 0]

/-- Definitional unfolding of `exampleBBlock11`. -/
lemma exampleBBlock11_def : exampleBBlock11 = !![1, 0; 1, 0] := rfl

@[simp]
private lemma topLeftBlock_exampleBP0Matrix (β : ℝ) :
    topLeftBlock (by omega : 2 ≤ 3) (exampleBP0Matrix β) = exampleBBlock11 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `exampleBMatrix ε β` is row-stochastic for `ε ∈ (0, 1)` and `β ∈ (0, 1 / 2]`. -/
theorem exampleBMatrix_mem_rowStochastic {ε β : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : β ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    exampleBMatrix ε β ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    all_goals simp [exampleBMatrix]
    all_goals linarith [hε.1, hε.2, hβ.1, hβ.2]
  · fin_cases i <;> simp [exampleBMatrix, Fin.sum_univ_three]; ring

private lemma exampleBMatrix_top_row_pos {ε β : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ i : Fin 2, 0 < ∑ j : Fin 2, exampleBMatrix ε β (i.castLE (by omega)) (j.castLE (by omega)) :=
  fun i ↦ by
    fin_cases i
    · simp [exampleBMatrix, Fin.sum_univ_two]; linarith [hε.2]
    · simp [exampleBMatrix, Fin.sum_univ_two]

/-- Zeroing the top-right block of `exampleBMatrix ε β` and renormalizing the top two rows
produces `exampleBP0Matrix β`. -/
theorem zeroTopRightAndRenorm_exampleBMatrix {ε β : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    zeroTopRightAndRenorm (by omega : 2 ≤ 3) (exampleBMatrix ε β) = exampleBP0Matrix β := by
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.2.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zeroTopRightAndRenorm_apply, exampleBMatrix, exampleBP0Matrix, Fin.sum_univ_two, h1ε]

/-- The `L^∞` operator norm of the top-right leakage block of `exampleBMatrix ε β` is `ε`. -/
theorem linfty_opNorm_topRightBlock_exampleBMatrix {ε β : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ‖topRightBlock (by omega : 2 ≤ 3) (exampleBMatrix ε β)‖ = ε := by
  rw [linfty_opNorm_fin_two_one]
  simp [exampleBMatrix, abs_of_pos hε.1, hε.1.le]

/-- Column `1` of `exampleBBlock11` vanishes identically (starved node). -/
theorem exampleBBlock11_starved (i : Fin 2) : exampleBBlock11 i 1 = 0 := by
  fin_cases i <;> rfl

/-- Closed-form damped resolvent `(I - α P_B^{11,(0)})⁻¹` for `α ∈ (0, 1)`. -/
theorem dampedResolvent_exampleBBlock11 {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    dampedResolvent exampleBBlock11 α = !![(1 - α)⁻¹, 0; α * (1 - α)⁻¹, 1] := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  rw [dampedResolvent_def]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, exampleBBlock11, h1]

/-- Exact internal standard PageRank vector `[(1 + α) / 2, (1 - α) / 2]` of `exampleBBlock11`. -/
theorem prVec_exampleBBlock11 {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    prVec exampleBBlock11 α = ![(1 + α) / 2, (1 - α) / 2] := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  ext j
  rw [prVec_def, pprVec_apply, dampedResolvent_exampleBBlock11 hα]
  fin_cases j
  · rw [Fin.sum_univ_two]; dsimp [prPrefVec_apply]; field_simp [h1]
  · rw [Fin.sum_univ_two]; dsimp [prPrefVec_apply]; ring

/-- With coupling `η = 2 * β`, the Example B PageRank mixing condition holds if and only if
`1 / 2 < β`. -/
theorem exampleB_pr_mixing_iff {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) :
    (((3 - 2 : ℕ) : ℝ) * (1 - α) / (2 * (1 - α + α * (2 * β))) <
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (prVec exampleBBlock11 α)) ↔ 1 / 2 < β := by
  rw [prVec_exampleBBlock11 hα, inf'_fin_two]
  have h0 : ((![(1 + α) / 2, (1 - α) / 2] : Fin 2 → ℝ) 0) = (1 + α) / 2 := rfl
  have h1 : ((![(1 + α) / 2, (1 - α) / 2] : Fin 2 → ℝ) 1) = (1 - α) / 2 := rfl
  have hmin : min ((1 + α) / 2) ((1 - α) / 2) = (1 - α) / 2 :=
    min_eq_right (by linarith [hα.1])
  have hden : 0 < 2 * (1 - α + α * (2 * β)) := by nlinarith [hα.1, hα.2, hβ]
  have hnum : ((3 - 2 : ℕ) : ℝ) * (1 - α) = 1 - α := by norm_num
  have hpos : 0 < (1 - α) * 2 := by linarith [hα.2]
  rw [h0, h1, hmin, hnum, div_lt_div_iff₀ hden zero_lt_two]
  have hmul : ((1 - α) * 2 < (1 - α) * (2 * (1 - α + α * (2 * β)))) ↔
      (1 - α) * 2 * 1 < (1 - α) * 2 * (1 - α + α * (2 * β)) := by
    have heq : (1 - α) * (2 * (1 - α + α * (2 * β))) =
        (1 - α) * 2 * (1 - α + α * (2 * β)) := by ring
    rw [heq, mul_one]
  rw [hmul, mul_lt_mul_iff_right₀ hpos]
  have hmul2 : (1 < 1 - α + α * (2 * β)) ↔ α * 1 < α * (2 * β) := by
    constructor <;> intro h <;> linarith
  rw [hmul2, mul_lt_mul_iff_right₀ hα.1]
  constructor <;> intro h <;> linarith

/-- In Example B, for every `ε ∈ (0, 1)`, `β ∈ (0, 1 / 2]`, and `α ∈ (0, 1)`, the PageRank
mixing condition fails unconditionally. -/
theorem exampleB_not_pr_mixing {ε β α : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : β ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ (((3 - 2 : ℕ) : ℝ) * (1 - α) /
        (2 * (1 - α + α * couplingEta (by omega : 2 ≤ 3) (exampleBMatrix ε β))) <
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
        (prVec (topLeftBlock (by omega : 2 ≤ 3)
          (zeroTopRightAndRenorm (by omega : 2 ≤ 3) (exampleBMatrix ε β))) α)) := by
  have heta : couplingEta (by omega : 2 ≤ 3) (exampleBMatrix ε β) = 2 * β := by
    have h22 : bottomRightBlock (by omega : 2 ≤ 3) (exampleBMatrix ε β) 0 0 = 1 - 2 * β := rfl
    rw [couplingEta_def, linfty_opNorm_fin_one, h22, abs_of_nonneg (by linarith [hβ.2])]
    ring
  rw [heta, zeroTopRightAndRenorm_exampleBMatrix hε, topLeftBlock_exampleBP0Matrix,
    exampleB_pr_mixing_iff hα hβ.1]
  linarith [hβ.2]

private lemma dampedResolvent_exampleBP0Matrix {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : 0 < β) :
    dampedResolvent (exampleBP0Matrix β) α =
      !![(1 - α)⁻¹, 0, 0;
         α * (1 - α)⁻¹, 1, 0;
         α * β * (1 + α) * ((1 - α) * (1 - α + 2 * α * β))⁻¹,
           α * β * (1 - α + 2 * α * β)⁻¹,
           (1 - α + 2 * α * β)⁻¹] := by
  obtain ⟨d1, hd1_eq⟩ : ∃ d1 : ℝ, d1 = 1 - α := ⟨_, rfl⟩
  obtain ⟨d2, hd2_eq⟩ : ∃ d2 : ℝ, d2 = 1 - α + 2 * α * β := ⟨_, rfl⟩
  have hd1 : d1 ≠ 0 := by rw [hd1_eq]; exact sub_ne_zero.mpr hα.2.ne'
  have hd2 : d2 ≠ 0 := by rw [hd2_eq]; nlinarith [hα.1, hα.2, hβ]
  rw [← hd2_eq, ← hd1_eq, dampedResolvent_def]
  refine Matrix.inv_eq_right_inv (mul_fin_three_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.isValue] <;>
    dsimp [exampleBP0Matrix] <;>
    norm_num <;>
    field_simp [hd1, hd2] <;>
    (try rw [hd1_eq]) <;>
    rw [hd2_eq] <;>
    ring

/-- Exact auxiliary standard PageRank vector of `exampleBP0Matrix β`. -/
theorem prVec_exampleBP0Matrix {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) :
    prVec (exampleBP0Matrix β) α =
      ![(1 + α) * (1 - α + 3 * α * β) / (3 * (1 - α + 2 * α * β)),
        (1 - α) * (1 - α + 3 * α * β) / (3 * (1 - α + 2 * α * β)),
        (1 - α) / (3 * (1 - α + 2 * α * β))] := by
  obtain ⟨d1, hd1_eq⟩ : ∃ d1 : ℝ, d1 = 1 - α := ⟨_, rfl⟩
  obtain ⟨d2, hd2_eq⟩ : ∃ d2 : ℝ, d2 = 1 - α + 2 * α * β := ⟨_, rfl⟩
  have hd1 : d1 ≠ 0 := by rw [hd1_eq]; exact sub_ne_zero.mpr hα.2.ne'
  have hd2 : d2 ≠ 0 := by rw [hd2_eq]; nlinarith [hα.1, hα.2, hβ]
  have hres := dampedResolvent_exampleBP0Matrix hα hβ
  rw [← hd2_eq] at hres ⊢
  rw [← hd1_eq] at hres ⊢
  rw [prVec_def, pprVec_fin_three hres]
  refine vec3_cons_eq_of_entries ?_ ?_ ?_ <;>
    field_simp [hd1, hd2] <;>
    rw [hd1_eq] <;>
    rw [hd2_eq] <;>
    ring

/-- Closed-form auxiliary standard PageRank gap on `exampleBP0Matrix β`. -/
theorem prGap_exampleBP0Matrix {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) :
    prGap 2 3 (by omega) (by omega) (exampleBP0Matrix β) α =
      α * (1 - α) * (3 * β - 1) / (3 * (1 - α + 2 * α * β)) := by
  have hd2 : 0 < 1 - α + 2 * α * β := by nlinarith [hα.1, hα.2, hβ]
  have hnum : 0 < 1 - α + 3 * α * β := by nlinarith [hα.1, hα.2, hβ]
  have hle : (1 - α) * (1 - α + 3 * α * β) / (3 * (1 - α + 2 * α * β)) ≤
      (1 + α) * (1 - α + 3 * α * β) / (3 * (1 - α + 2 * α * β)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith [hα.1]) hnum.le
  rw [prGap_def, prVec_exampleBP0Matrix hα hβ, vecGap_fin_three_vec, min_eq_right hle, ← sub_div]
  congr 1
  ring

/-- In Example B, seed `{0}` fails reachability to node `1` in `exampleBBlock11`. -/
theorem exampleB_seed0_not_reachable : ¬ IsReachableInBlock exampleBBlock11 0 1 := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => simp at hk
  | succ k =>
    rw [pow_succ, Matrix.mul_apply] at hk
    have hzero : ∑ x : Fin 2, (exampleBBlock11 ^ k) 0 x * exampleBBlock11 x 1 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [exampleBBlock11_starved x, mul_zero]
    linarith

/-- In Example B, seed `{0}` yields zero auxiliary PPR gap on `exampleBP0Matrix β`. -/
theorem pprGap_exampleBP0Matrix_seed0 {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) :
    pprGap 2 3 (by omega) (by omega) (exampleBP0Matrix β) {0} α = 0 := by
  have hd1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  have hvec : multiSeedPprVec (exampleBP0Matrix β) {0} α = ![1, 0, 0] := by
    ext j
    rw [multiSeedPprVec_def, pprVec_apply, dampedResolvent_exampleBP0Matrix hα hβ]
    fin_cases j
    · simp [seedPrefVec_apply]; field_simp [hd1]
    · simp [seedPrefVec_apply]
    · simp [seedPrefVec_apply]
  rw [pprGap_def, hvec, vecGap_fin_three_vec]
  simp

/-- In Example B, seed `{1}` reaches every node in `exampleBBlock11`. -/
theorem exampleB_seed1_reachable :
    ∀ i : Fin 2, ∃ v ∈ ({1} : Finset (Fin 2)), IsReachableInBlock exampleBBlock11 v i := by
  intro i
  refine ⟨1, Finset.mem_singleton_self 1, ?_⟩
  fin_cases i
  · exact ⟨1, by simp [exampleBBlock11]⟩
  · exact ⟨0, by simp⟩

/-- Closed-form single-seed PPR vector `![α, 1 - α, 0]` on `exampleBP0Matrix β` with seed `{1}`.
-/
theorem multiSeedPprVec_exampleBP0Matrix_seed1 {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : 0 < β) :
    multiSeedPprVec (exampleBP0Matrix β) (liftSeed (by omega : 2 ≤ 3) {1}) α =
      ![α, 1 - α, 0] := by
  have hd1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  ext j
  rw [multiSeedPprVec_def, pprVec_apply, liftSeed_fin2_singleton,
    dampedResolvent_exampleBP0Matrix hα hβ]
  fin_cases j
  · simp [seedPrefVec_apply]; field_simp [hd1]
  · simp [seedPrefVec_apply]
  · simp [seedPrefVec_apply]

/-- Closed-form auxiliary single-seed PPR gap `min α (1 - α)` on `exampleBP0Matrix β` with seed
`{1}`. -/
theorem pprGap_exampleBP0Matrix_seed1 {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) :
    pprGap 2 3 (by omega) (by omega) (exampleBP0Matrix β) {1} α = min α (1 - α) := by
  have hseed : ({1} : Finset (Fin 3)) = liftSeed (by omega : 2 ≤ 3) {1} := by
    rw [liftSeed_fin2_singleton]; rfl
  rw [pprGap_def, hseed, multiSeedPprVec_exampleBP0Matrix_seed1 hα hβ, vecGap_fin_three_vec,
    sub_zero]

/-- Positivity of the auxiliary single-seed PPR gap with seed `{1}` for all `α ∈ (0, 1)`. -/
theorem pprGap_exampleBP0Matrix_seed1_pos {β α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) :
    0 < pprGap 2 3 (by omega) (by omega) (exampleBP0Matrix β) {1} α := by
  rw [pprGap_exampleBP0Matrix_seed1 hα hβ]
  exact lt_min hα.1 (sub_pos.mpr hα.2)

/-- Equivalent form of the Example B standard PageRank detection condition at `β = 1 / 2`. -/
theorem exampleB_pr_window_iff {ε α : ℝ} (hε : 0 ≤ ε) (hα : α ≤ 1) :
    ε < (1 - α) ^ 2 / 24 ↔ α < 1 - Real.sqrt (24 * ε) := by
  have h24 : 0 ≤ 24 * ε := by linarith
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  calc
    ε < (1 - α) ^ 2 / 24 ↔ 24 * ε < (1 - α) ^ 2 := by
      constructor <;> intro h <;> linarith
    _ ↔ Real.sqrt (24 * ε) < Real.sqrt ((1 - α) ^ 2) :=
      (Real.sqrt_lt_sqrt_iff h24).symm
    _ ↔ Real.sqrt (24 * ε) < 1 - α := by rw [Real.sqrt_sq h1α]
    _ ↔ α < 1 - Real.sqrt (24 * ε) := by
      constructor <;> intro h <;> linarith

/-- In Example B at `β = 1 / 2`, standard PageRank achieves a strictly positive separation gap
on `exampleBMatrix ε (1 / 2)` for every `α ∈ (0, 1)` with `α < 1 - Real.sqrt (24 * ε)`. -/
theorem exampleB_pr_gap_pos {ε α : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hwin : α < 1 - Real.sqrt (24 * ε)) :
    0 < prGap 2 3 (by omega) (by omega) (exampleBMatrix ε (1 / 2)) α := by
  let P := exampleBMatrix ε (1 / 2)
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    exampleBMatrix_mem_rowStochastic hε ⟨by norm_num, le_rfl⟩
  have hpos := exampleBMatrix_top_row_pos (β := 1 / 2) hε
  have hs_nn : ∀ i : Fin 3, 0 ≤ prPrefVec 3 i := fun _ ↦ by norm_num [prPrefVec_apply]
  have hs_sum : ∑ i : Fin 3, prPrefVec 3 i = 1 := by simp [prPrefVec_apply]
  have hp0 : zeroTopRightAndRenorm (by omega : 2 ≤ 3) P = exampleBP0Matrix (1 / 2) :=
    zeroTopRightAndRenorm_exampleBMatrix hε
  have hgap_eq : vecGap (by omega : 0 < 2) (by omega : 2 < 3)
      (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (prPrefVec 3) α) =
      α * (1 - α) / 6 := by
    rw [hp0, ← prVec_def, ← prGap_def, prGap_exampleBP0Matrix hα (by norm_num)]
    have hden : 1 - α + 2 * α * (1 / 2 : ℝ) = 1 := by ring
    rw [hden, mul_one]
    ring
  have hgap : 0 < vecGap (by omega : 0 < 2) (by omega : 2 < 3)
      (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (prPrefVec 3) α) := by
    rw [hgap_eq]
    exact div_pos (mul_pos hα.1 (sub_pos.mpr hα.2)) (by norm_num)
  have hlt : ‖topRightBlock (by omega : 2 ≤ 3) P‖ <
      ((1 - α) / (4 * α)) *
        vecGap (by omega : 0 < 2) (by omega : 2 < 3)
          (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (prPrefVec 3) α) := by
    rw [linfty_opNorm_topRightBlock_exampleBMatrix hε, hgap_eq]
    have h1 : ((1 - α) / (4 * α)) * (α * (1 - α) / 6) = (1 - α) ^ 2 / 24 := by
      field_simp [hα.1.ne']
      ring
    rw [h1]
    exact (exampleB_pr_window_iff hε.1.le hα.2.le).mpr hwin
  exact vecGap_pos_of_linfty_opNorm_topRight_lt (by omega) (by omega) hP hpos hs_nn hs_sum
    hα.1 hα.2 hgap hlt

/-- Piecewise upper endpoint `α⋆_{PPR}(ε)` of the Example B single-seed PPR detection window at
`β = 1 / 2`. -/
noncomputable def exampleBPprWindow (ε : ℝ) : ℝ :=
  if ε ≤ 1 / 8 then 1 + 2 * ε - 2 * Real.sqrt (ε * (1 + ε)) else 1 - 4 * ε

/-- Definitional unfolding of `exampleBPprWindow`. -/
lemma exampleBPprWindow_def (ε : ℝ) :
    exampleBPprWindow ε =
      if ε ≤ 1 / 8 then 1 + 2 * ε - 2 * Real.sqrt (ε * (1 + ε)) else 1 - 4 * ε := rfl

private lemma exampleB_ppr_branch_diff {ε : ℝ} (hε : 0 ≤ ε) :
    (1 / 2 + 2 * ε) ^ 2 - (2 * Real.sqrt (ε * (1 + ε))) ^ 2 = 2 * (1 / 8 - ε) := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

private lemma exampleBPprWindow_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    0 < exampleBPprWindow ε := by
  have hε0 : 0 < ε := hε.1
  rw [exampleBPprWindow_def]
  split_ifs with h
  · have hdiff := exampleB_ppr_branch_diff hε0.le
    have hsq : (2 * Real.sqrt (ε * (1 + ε))) ^ 2 ≤ (1 / 2 + 2 * ε) ^ 2 := by linarith
    have hle : 2 * Real.sqrt (ε * (1 + ε)) ≤ 1 / 2 + 2 * ε :=
      le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hsq
    linarith
  · linarith [hε.2]

/-- Lower-branch equivalence (`α ≤ 1 / 2`) for the Example B PPR detection condition at `β = 1 / 2`.
-/
theorem exampleB_ppr_lower_window_iff {ε α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    ε < ((1 - α) / (4 * α)) * min α (1 - α) ↔ α < 1 - 4 * ε := by
  have hmin : min α (1 - α) = α := min_eq_left (by linarith)
  have h1 : ((1 - α) / (4 * α)) * α = (1 - α) / 4 := by field_simp [hα0.ne']
  rw [hmin, h1]
  constructor <;> intro h <;> linarith

/-- Upper-branch equivalence (`1 / 2 ≤ α`) for the Example B PPR detection condition at `β = 1 / 2`.
-/
theorem exampleB_ppr_upper_window_iff {ε α : ℝ} (hε : 0 ≤ ε) (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1) :
    ε < ((1 - α) / (4 * α)) * min α (1 - α) ↔
      α < 1 + 2 * ε - 2 * Real.sqrt (ε * (1 + ε)) := by
  have hmin : min α (1 - α) = 1 - α := min_eq_right (by linarith)
  have hpos : 0 < 4 * α := by linarith
  have h1 : ((1 - α) / (4 * α)) * (1 - α) = (1 - α) ^ 2 / (4 * α) := by ring
  rw [hmin, h1, lt_div_iff₀ hpos]
  have hr : 0 ≤ 2 * Real.sqrt (ε * (1 + ε)) := by positivity
  have hl : 0 ≤ 1 + 2 * ε - α := by linarith
  have hid : (1 - α) ^ 2 - 4 * α * ε =
      (1 + 2 * ε - α) ^ 2 - (2 * Real.sqrt (ε * (1 + ε))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  constructor
  · intro h
    have hpow : (2 * Real.sqrt (ε * (1 + ε))) ^ 2 < (1 + 2 * ε - α) ^ 2 := by linarith
    have hlt := lt_of_pow_lt_pow_left₀ 2 hl hpow
    linarith
  · intro h
    have hlt : 2 * Real.sqrt (ε * (1 + ε)) < 1 + 2 * ε - α := by linarith
    have hpow : (2 * Real.sqrt (ε * (1 + ε))) ^ 2 < (1 + 2 * ε - α) ^ 2 :=
      pow_lt_pow_left₀ hlt hr two_ne_zero
    linarith

/-- Full piecewise equivalence for the Example B single-seed PPR detection window at `β = 1 / 2`. -/
theorem exampleB_ppr_window_iff {ε α : ℝ} (hε : 0 ≤ ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ε < ((1 - α) / (4 * α)) * min α (1 - α) ↔ α < exampleBPprWindow ε := by
  have hdiff := exampleB_ppr_branch_diff hε
  rw [exampleBPprWindow_def]
  by_cases hle : ε ≤ 1 / 8
  · rw [ite_eq_left hle]
    have hhalf : 1 / 2 ≤ 1 + 2 * ε - 2 * Real.sqrt (ε * (1 + ε)) := by
      have hsq : (2 * Real.sqrt (ε * (1 + ε))) ^ 2 ≤ (1 / 2 + 2 * ε) ^ 2 := by linarith
      have hle' := le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hsq
      linarith
    by_cases hαhalf : α ≤ 1 / 2
    · rw [exampleB_ppr_lower_window_iff hα.1 hαhalf]
      by_cases hαeq : α = 1 / 2
      · subst hαeq
        have hsq : (2 * Real.sqrt (ε * (1 + ε))) ^ 2 < (1 / 2 + 2 * ε) ^ 2 ↔ ε < 1 / 8 := by
          constructor <;> intro h <;> linarith
        constructor
        · intro h
          have hlt := lt_of_pow_lt_pow_left₀ 2 (by linarith) (hsq.mpr (by linarith))
          linarith
        · intro h
          have hlt : 2 * Real.sqrt (ε * (1 + ε)) < 1 / 2 + 2 * ε := by linarith
          have hεlt := hsq.mp (pow_lt_pow_left₀ hlt (by positivity) two_ne_zero)
          linarith
      · have hαlt : α < 1 / 2 := lt_of_le_of_ne hαhalf hαeq
        exact ⟨fun _ ↦ lt_of_lt_of_le hαlt hhalf, fun _ ↦ by linarith⟩
    · exact exampleB_ppr_upper_window_iff hε (le_of_not_ge hαhalf) hα.2.le
  · rw [ite_eq_right hle]
    have hlt_eps : 1 / 8 < ε := lt_of_not_ge hle
    have hupper : 1 + 2 * ε - 2 * Real.sqrt (ε * (1 + ε)) ≤ 1 / 2 := by
      have hsq : (1 / 2 + 2 * ε) ^ 2 ≤ (2 * Real.sqrt (ε * (1 + ε))) ^ 2 := by linarith
      have hle' := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
      linarith
    by_cases hαhalf : α ≤ 1 / 2
    · exact exampleB_ppr_lower_window_iff hα.1 hαhalf
    · have hαgt : 1 / 2 < α := lt_of_not_ge hαhalf
      rw [exampleB_ppr_upper_window_iff hε hαgt.le hα.2.le]
      exact ⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (by linarith)⟩

/-- In Example B at `β = 1 / 2`, single-seed PPR with seed `{1}` achieves a strictly positive
separation gap on `exampleBMatrix ε (1 / 2)` for every `ε ∈ (0, 1 / 4)` and every `α ∈ (0, 1)`
below `exampleBPprWindow ε`. -/
theorem exampleB_ppr_gap_pos {ε α : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hwin : α < exampleBPprWindow ε) :
    0 < pprGap 2 3 (by omega) (by omega) (exampleBMatrix ε (1 / 2))
      (liftSeed (by omega : 2 ≤ 3) {1}) α := by
  have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  let P := exampleBMatrix ε (1 / 2)
  let S : Finset (Fin 3) := liftSeed (by omega : 2 ≤ 3) {1}
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    exampleBMatrix_mem_rowStochastic hε01 ⟨by norm_num, le_rfl⟩
  have hpos := exampleBMatrix_top_row_pos (β := 1 / 2) hε01
  have hs_nn : ∀ i : Fin 3, 0 ≤ seedPrefVec S i := fun i ↦ by
    rw [seedPrefVec_apply]; split_ifs <;> positivity
  have hs_sum : ∑ i : Fin 3, seedPrefVec S i = 1 := by
    simp [S, seedPrefVec_apply]
  have hp0 : zeroTopRightAndRenorm (by omega : 2 ≤ 3) P = exampleBP0Matrix (1 / 2) :=
    zeroTopRightAndRenorm_exampleBMatrix hε01
  have hgap_eq : vecGap (by omega : 0 < 2) (by omega : 2 < 3)
      (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (seedPrefVec S) α) =
      min α (1 - α) := by
    dsimp only [S]
    rw [hp0, ← multiSeedPprVec_def, liftSeed_fin2_singleton]
    change pprGap 2 3 (by omega) (by omega) (exampleBP0Matrix (1 / 2)) {1} α = _
    exact pprGap_exampleBP0Matrix_seed1 hα (by norm_num)
  have hgap : 0 < vecGap (by omega : 0 < 2) (by omega : 2 < 3)
      (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (seedPrefVec S) α) := by
    rw [hgap_eq]
    exact lt_min hα.1 (sub_pos.mpr hα.2)
  have hlt : ‖topRightBlock (by omega : 2 ≤ 3) P‖ <
      ((1 - α) / (4 * α)) *
        vecGap (by omega : 0 < 2) (by omega : 2 < 3)
          (pprVec (zeroTopRightAndRenorm (by omega : 2 ≤ 3) P) (seedPrefVec S) α) := by
    rw [linfty_opNorm_topRightBlock_exampleBMatrix hε01, hgap_eq]
    exact (exampleB_ppr_window_iff hε.1.le hα).mpr hwin
  exact vecGap_pos_of_linfty_opNorm_topRight_lt (by omega) (by omega) hP hpos hs_nn hs_sum
    hα.1 hα.2 hgap hlt

end ExampleB

end Papers.arxiv_2605_24666
