module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22636.Defs
public import Papers.arxiv_2606_22636.JohnsonHarmonics
public import Papers.arxiv_2606_22636.CountSector
public import Papers.arxiv_2606_22636.QuotientIntertwining
public import Papers.arxiv_2606_22636.ThreeRowModel
public import Papers.arxiv_2606_22636.ThreeRowSectors
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.GibbsAveraging

public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Analysis of the Three-Row Heat-Bath Model

This module formalizes Sections 5.3.3–5.4 of Weibo Fu, Qian Qin, and Guanyang Wang,
*Spectral Gap for the Binary Fixed-Margin Swap Chain* (`arXiv:2606.22636`):

- **Lemma 5.8** (`lem:row-substochastic`): `sectorCoeffMatrix_rowSum_le_one` and
  `sectorCoeffMatrix_spectralRadius_le_one`, showing that for `(ℓ, m) ≠ (0, 0)` every row sum
  of the sector coefficient matrix `C` is at most `1`, hence `ρ(C) ≤ 1`.
- **Proposition 5.10** (`prop:nonscalar`):
  `threeRowKernel_eigenvalue_le_two_thirds_on_harmonicSector` and
  `threeRowKernel_l2Inner_le_of_mem_harmonicSector`, showing that every eigenvalue of
  `K_3 = (P_0 + P_1 + P_2) / 3` on a non-scalar harmonic sector `R_{ℓ, m}` (`(ℓ, m) ≠ (0, 0)`)
  is at most `2 / 3`.
- **Theorem 5.1** (`thm:three-row`): `spectralGap_threeRowKernel_ge`,
  `sum_l2Var_threeRowProj_le_two_mul_l2Var`, `spectralGap_threeRowKernel_ge_iff_sum_l2Var_le`,
  and `spectralGap_heatBathMatrix_three_rows`, establishing `gap(K_3) ≥ 1 / 3` (equivalently
  `∑_i Var(P_i f) ≤ 2 Var(f)` for every mean-zero `f`) and transferring it to the `3 × n`
  two-row heat-bath chain.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22636

open Finset Matrix ProbabilityTheory
open scoped RealInnerProductSpace TensorProduct

/-! ## Part 1: Lemma 5.8 (`lem:row-substochastic`) — Row-Substochastic Bound -/

section RowSubstochasticBound

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

private lemma fin3_ne_iff_eq_add_one_or_add_two (i r : Fin 3) :
    r ≠ i ↔ r = i + 1 ∨ r = i + 2 := by
  fin_cases i <;> fin_cases r <;> decide

private lemma fin3_sum_cyclic (f : Fin 3 → ℕ) (i : Fin 3) :
    f i + f (i + 1) + f (i + 2) = ∑ r : Fin 3, f r := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> dsimp <;> omega

private lemma sum_active_row_le_range {d : Fin 3 → ℤ} {ℓ m : ℕ} (r : Fin 3)
    (g : ℕ → ℝ) (hg : ∀ t, 0 ≤ g t) :
    ∑ idx ∈ Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = r),
        g idx.1.2.1 ≤
      ∑ t ∈ Finset.range (Fintype.card Q + 1), g t := by
  let S : Finset (Fin (Fintype.card Q + 1)) :=
    (Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = r)).image
      (fun idx ↦ idx.1.2)
  have h1 :
      ∑ idx ∈ Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = r),
          g idx.1.2.1 =
        ∑ t ∈ S, g t.1 := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    exact Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab)
  rw [h1]
  have h2 : ∑ t ∈ S, g t.1 ≤ ∑ t : Fin (Fintype.card Q + 1), g t.1 :=
    Finset.sum_le_univ_sum_of_nonneg (fun t ↦ hg t.1)
  exact h2.trans_eq (Fin.sum_univ_eq_sum_range g (Fintype.card Q + 1))

/-- **Lemma 5.8 (Row-substochastic bound)**: for every `(ℓ, m) ≠ (0, 0)`, every row sum of
`sectorCoeffMatrix P Q d ℓ m` is at most `1`. -/
theorem sectorCoeffMatrix_rowSum_le_one (d : Fin 3 → ℤ) {ℓ m : ℕ} (hlm : ℓ ≠ 0 ∨ m ≠ 0)
    (idx₁ : ActiveIndex P Q d ℓ m) :
    ∑ idx₂ : ActiveIndex P Q d ℓ m, sectorCoeffMatrix P Q d ℓ m idx₁ idx₂ ≤ 1 := by
  set i := idx₁.1.1 with hi_def
  set s := idx₁.1.2.1 with hs_def
  have hact : IsActiveIndex P Q d ℓ m i s := idx₁.2
  obtain ⟨hfeas, hℓ_le, hm_le⟩ := (isActiveIndex_iff P Q d ℓ m i s).mp hact
  obtain ⟨ω₀, hω₀⟩ := (isFeasibleCount_iff P Q d i s).mp hfeas
  set j : Fin 3 := i + 1
  set k : Fin 3 := i + 2
  have hij : i ≠ j := by
    change idx₁.1.1 ≠ idx₁.1.1 + 1; generalize idx₁.1.1 = r; fin_cases r <;> decide
  have hik : i ≠ k := by
    change idx₁.1.1 ≠ idx₁.1.1 + 2; generalize idx₁.1.1 = r; fin_cases r <;> decide
  have hjk : j ≠ k := by
    change idx₁.1.1 + 1 ≠ idx₁.1.1 + 2; generalize idx₁.1.1 = r; fin_cases r <;> decide
  have hdenA_pos : (0 : ℝ) < ((Fintype.card P - rowACount d i s).descFactorial ℓ : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hℓ_le.trans (min_le_right _ _)))
  have hdenB_pos : (0 : ℝ) < ((Fintype.card Q - s).descFactorial m : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hm_le.trans (min_le_right _ _)))
  let φ : Fin 3 → ℕ → ℝ := fun r t ↦
    (((rowACount d r t).descFactorial ℓ : ℝ) /
        ((Fintype.card P - rowACount d i s).descFactorial ℓ : ℝ)) *
      ((t.descFactorial m : ℝ) / ((Fintype.card Q - s).descFactorial m : ℝ))
  have hsplit :
      ∑ idx₂ : ActiveIndex P Q d ℓ m, sectorCoeffMatrix P Q d ℓ m idx₁ idx₂ =
        (∑ idx₂ ∈ Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = j),
            condCountProb P Q d i s j idx₂.1.2.1 * φ j idx₂.1.2.1) +
        (∑ idx₂ ∈ Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = k),
            condCountProb P Q d i s k idx₂.1.2.1 * φ k idx₂.1.2.1) := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = j))
        (Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = k)) := by
      rw [Finset.disjoint_filter]
      intro idx _ hj hk
      exact hjk (hj.symm.trans hk)
    rw [show (∑ idx₂ : ActiveIndex P Q d ℓ m, sectorCoeffMatrix P Q d ℓ m idx₁ idx₂) =
        ∑ idx₂ ∈ Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = j) ∪
            Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = k),
          sectorCoeffMatrix P Q d ℓ m idx₁ idx₂ by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun idx₂ _ hnot ↦ ?_
      have hi_eq : idx₂.1.1 = i := by
        by_contra hne
        have hjk' := (fin3_ne_iff_eq_add_one_or_add_two i idx₂.1.1).mp hne
        exact hnot (Finset.mem_union.mpr (hjk'.imp
          (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      exact sectorCoeffMatrix_eq_zero_of_row_eq P Q d ℓ m hi_eq.symm]
    rw [Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun idx₂ hidx₂ ↦ ?_
      have hj : idx₂.1.1 = j := (Finset.mem_filter.mp hidx₂).2
      rw [sectorCoeffMatrix_apply, ← hi_def, ← hs_def, hj,
        ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      ring
    · refine Finset.sum_congr rfl fun idx₂ hidx₂ ↦ ?_
      have hk : idx₂.1.1 = k := (Finset.mem_filter.mp hidx₂).2
      rw [sectorCoeffMatrix_apply, ← hi_def, ← hs_def, hk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hik]
      ring
  have hle_sum :
      ∑ idx₂ : ActiveIndex P Q d ℓ m, sectorCoeffMatrix P Q d ℓ m idx₁ idx₂ ≤
        (∑ t ∈ Finset.range (Fintype.card Q + 1), condCountProb P Q d i s j t * φ j t) +
        (∑ t ∈ Finset.range (Fintype.card Q + 1), condCountProb P Q d i s k t * φ k t) := by
    rw [hsplit]
    exact add_le_add
      (sum_active_row_le_range j (fun t ↦ condCountProb P Q d i s j t * φ j t)
        (fun t ↦ mul_nonneg (condCountProb_nonneg P Q d i s j t) (by dsimp [φ]; positivity)))
      (sum_active_row_le_range k (fun t ↦ condCountProb P Q d i s k t * φ k t)
        (fun t ↦ mul_nonneg (condCountProb_nonneg P Q d i s k t) (by dsimp [φ]; positivity)))
  refine hle_sum.trans ?_
  rw [sum_condCountProb_mul ω₀ hω₀ j (φ j), sum_condCountProb_mul ω₀ hω₀ k (φ k),
    ← mul_add, ← Finset.sum_add_distrib]
  set F := Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
    partA ω' i = partA ω₀ i ∧ partB ω' i = partB ω₀ i)
  have hF_pos : (0 : ℝ) < (F.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩)
  rw [inv_mul_le_iff₀ hF_pos, mul_one]
  calc
    ∑ ω' ∈ F, (φ j (countB ω' j) + φ k (countB ω' k))
        ≤ ∑ _ω' ∈ F, (1 : ℝ) := by
          refine Finset.sum_le_sum fun ω' hω' ↦ ?_
          obtain ⟨_, hA, hB⟩ := Finset.mem_filter.mp hω'
          have hBi : countB ω' i = s := by
            rw [← card_partB ω' i, hB, card_partB ω₀ i, hω₀]
          have hAi : countA ω' i = rowACount d i s := rowACount_eq_countA ω' hBi
          have hAj : rowACount d j (countB ω' j) = countA ω' j :=
            (rowACount_eq_countA ω' rfl).symm
          have hAk : rowACount d k (countB ω' k) = countA ω' k :=
            (rowACount_eq_countA ω' rfl).symm
          have hsumA : countA ω' j + countA ω' k = Fintype.card P - rowACount d i s := by
            have htot := fin3_sum_cyclic (countA ω') i
            rw [sum_countA ω', hAi] at htot
            have htot' : rowACount d i s + countA ω' j + countA ω' k = Fintype.card P := htot
            omega
          have hsumB : countB ω' j + countB ω' k = Fintype.card Q - s := by
            have htot := fin3_sum_cyclic (countB ω') i
            rw [sum_countB ω', hBi] at htot
            have htot' : s + countB ω' j + countB ω' k = Fintype.card Q := htot
            omega
          have hcomb :
              ((countA ω' j).descFactorial ℓ * (countB ω' j).descFactorial m +
                (countA ω' k).descFactorial ℓ * (countB ω' k).descFactorial m : ℝ) ≤
              (((Fintype.card P - rowACount d i s).descFactorial ℓ : ℝ) *
                ((Fintype.card Q - s).descFactorial m : ℝ)) := by
            rw [← hsumA, ← hsumB]
            exact_mod_cast descFactorial_mul_add_le
              (countA ω' j) (countA ω' k) (countB ω' j) (countB ω' k) ℓ m hlm
          dsimp only [φ]
          rw [hAj, hAk]
          have hrew :
              (((countA ω' j).descFactorial ℓ : ℝ) /
                  ((Fintype.card P - rowACount d i s).descFactorial ℓ : ℝ)) *
                (((countB ω' j).descFactorial m : ℝ) / ((Fintype.card Q - s).descFactorial m : ℝ)) +
              (((countA ω' k).descFactorial ℓ : ℝ) /
                  ((Fintype.card P - rowACount d i s).descFactorial ℓ : ℝ)) *
                (((countB ω' k).descFactorial m : ℝ) / ((Fintype.card Q - s).descFactorial m : ℝ)) =
              (((countA ω' j).descFactorial ℓ : ℝ) * ((countB ω' j).descFactorial m : ℝ) +
                ((countA ω' k).descFactorial ℓ : ℝ) * ((countB ω' k).descFactorial m : ℝ)) /
              (((Fintype.card P - rowACount d i s).descFactorial ℓ : ℝ) *
                ((Fintype.card Q - s).descFactorial m : ℝ)) := by
            field_simp [hdenA_pos.ne', hdenB_pos.ne']
          rw [hrew, div_le_one (mul_pos hdenA_pos hdenB_pos)]
          exact hcomb
    _ = (F.card : ℝ) := by simp

/-- **Lemma 5.8 (Spectral radius bound)**: for every `(ℓ, m) ≠ (0, 0)`, the complex spectral
radius of `sectorCoeffMatrix P Q d ℓ m` is at most `1`. -/
theorem sectorCoeffMatrix_spectralRadius_le_one (d : Fin 3 → ℤ) {ℓ m : ℕ} (hlm : ℓ ≠ 0 ∨ m ≠ 0) :
    spectralRadius ℂ
      ((sectorCoeffMatrix P Q d ℓ m).map (Complex.ofReal) :
        Matrix (ActiveIndex P Q d ℓ m) (ActiveIndex P Q d ℓ m) ℂ) ≤ 1 :=
  spectralRadius_le_one_of_rowSum_le_one
    (sectorCoeffMatrix_nonneg P Q d ℓ m)
    (sectorCoeffMatrix_rowSum_le_one d hlm)

/-- Every real eigenvalue of `sectorCoeffMatrix P Q d ℓ m` for `(ℓ, m) ≠ (0, 0)` has absolute
value at most `1`. -/
theorem sectorCoeffMatrix_abs_eigenvalue_le_one (d : Fin 3 → ℤ) {ℓ m : ℕ} (hlm : ℓ ≠ 0 ∨ m ≠ 0)
    (μ : ℝ) (v : ActiveIndex P Q d ℓ m → ℝ) (hv : v ≠ 0)
    (hCv : sectorCoeffMatrix P Q d ℓ m *ᵥ v = μ • v) :
    |μ| ≤ 1 :=
  abs_real_eigenvalue_le_one_of_rowSum_le_one
    (sectorCoeffMatrix_nonneg P Q d ℓ m)
    (sectorCoeffMatrix_rowSum_le_one d hlm) μ v hv hCv

end RowSubstochasticBound

/-! ## Part 2: Proposition 5.10 (`prop:nonscalar`) — Non-Scalar Harmonic Sectors -/

/-- The tensor product `V_{ℓ, m} = H_P^ℓ ⊗ H_Q^m` of Johnson harmonic spaces. -/
abbrev HarmonicTensor (P Q : Type*) [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (ℓ m : ℕ) : Type _ :=
  TensorProduct ℝ (johnsonHarmonic P ℓ) (johnsonHarmonic Q m)

section NonScalarSectors

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Linear evaluation map `V_{ℓ, m} → (ThreeRowState P Q d → ℝ)` for a single active index `idx`,
sending `h ⊗ g` to `sectorGen d ℓ m idx.1.1 idx.1.2.1 h g`. -/
noncomputable def sectorGenTensorMap (d : Fin 3 → ℤ) (ℓ m : ℕ)
    (idx : ActiveIndex P Q d ℓ m) :
    HarmonicTensor P Q ℓ m →ₗ[ℝ] (ThreeRowState P Q d → ℝ) :=
  TensorProduct.lift
    { toFun := fun h ↦
        { toFun := fun g ↦ sectorGen d ℓ m idx.1.1 idx.1.2.1 h.1 g.1
          map_add' := fun g₁ g₂ ↦ sectorGen_add_right d ℓ m idx.1.1 idx.1.2.1 h.1 g₁.1 g₂.1
          map_smul' := fun r g ↦ sectorGen_smul_right d ℓ m idx.1.1 idx.1.2.1 r h.1 g.1 }
      map_add' := fun h₁ h₂ ↦ by
        ext g ω
        exact congrFun (sectorGen_add_left d ℓ m idx.1.1 idx.1.2.1 h₁.1 h₂.1 g.1) ω
      map_smul' := fun r h ↦ by
        ext g ω
        exact congrFun (sectorGen_smul_left d ℓ m idx.1.1 idx.1.2.1 r h.1 g.1) ω }

/-- Action of `sectorGenTensorMap` on a pure tensor `h ⊗ₜ g`. -/
@[simp] theorem sectorGenTensorMap_tmul (d : Fin 3 → ℤ) (ℓ m : ℕ)
    (idx : ActiveIndex P Q d ℓ m) (h : johnsonHarmonic P ℓ) (g : johnsonHarmonic Q m) :
    sectorGenTensorMap d ℓ m idx (h ⊗ₜ[ℝ] g) = sectorGen d ℓ m idx.1.1 idx.1.2.1 h.1 g.1 := by
  simp [sectorGenTensorMap]

/-- The intertwining linear map `T_{ℓ, m} : (I_{ℓ, m} → V_{ℓ, m}) → (ThreeRowState P Q d → ℝ)`
sending `u` to `∑ idx, sectorGenTensorMap d ℓ m idx (u idx)`. -/
noncomputable def sectorIntertwiningMap (d : Fin 3 → ℤ) (ℓ m : ℕ) :
    (ActiveIndex P Q d ℓ m → HarmonicTensor P Q ℓ m) →ₗ[ℝ] (ThreeRowState P Q d → ℝ) where
  toFun u := ∑ idx : ActiveIndex P Q d ℓ m, sectorGenTensorMap d ℓ m idx (u idx)
  map_add' u v := by simp [map_add, Finset.sum_add_distrib]
  map_smul' r u := by simp [map_smul, Finset.smul_sum]

/-- Evaluation of `sectorIntertwiningMap`. -/
@[simp] theorem sectorIntertwiningMap_apply (d : Fin 3 → ℤ) (ℓ m : ℕ)
    (u : ActiveIndex P Q d ℓ m → HarmonicTensor P Q ℓ m) :
    sectorIntertwiningMap d ℓ m u =
      ∑ idx : ActiveIndex P Q d ℓ m, sectorGenTensorMap d ℓ m idx (u idx) := by
  rfl

/-- The range of `sectorIntertwiningMap d ℓ m` is exactly `harmonicSector P Q d ℓ m`. -/
theorem range_sectorIntertwiningMap (d : Fin 3 → ℤ) (ℓ m : ℕ) :
    LinearMap.range (sectorIntertwiningMap (P := P) (Q := Q) d ℓ m) =
      harmonicSector P Q d ℓ m := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rw [sectorIntertwiningMap_apply]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    induction u idx using TensorProduct.inductionOn with
    | tmul h g =>
      rw [sectorGenTensorMap_tmul]
      exact sectorGen_mem_harmonicSector idx h.2 g.2
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · rw [harmonicSector_def, Submodule.span_le]
    rintro _ ⟨idx, h, hh, g, hg, rfl⟩
    refine ⟨Pi.single idx ((⟨h, hh⟩ : johnsonHarmonic P ℓ) ⊗ₜ[ℝ]
      (⟨g, hg⟩ : johnsonHarmonic Q m)), ?_⟩
    rw [sectorIntertwiningMap_apply,
      Finset.sum_eq_single idx
        (fun idx' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun hmem ↦ absurd (Finset.mem_univ idx) hmem)]
    simp

/-- Exact intertwining relation `S ∘ T_{ℓ, m} = T_{ℓ, m} ∘ ((I + (-1)^{ℓ + m} C) ⊗ Id)`. -/
theorem threeRowSumOp_comp_sectorIntertwiningMap (d : Fin 3 → ℤ) (ℓ m : ℕ) :
    (Matrix.toLin' (threeRowSumOp P Q d)).comp (sectorIntertwiningMap d ℓ m) =
      (sectorIntertwiningMap d ℓ m).comp
        (LinearMap.id + ((-1 : ℝ) ^ (ℓ + m)) •
          matrixTensorOp (V := HarmonicTensor P Q ℓ m) (sectorCoeffMatrix P Q d ℓ m)) := by
  refine LinearMap.ext fun u ↦ ?_
  have hu : u = ∑ idx_j : ActiveIndex P Q d ℓ m, Pi.single idx_j (u idx_j) := by
    ext idx_i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hu]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun idx_j _ ↦ ?_
  induction u idx_j using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [Pi.single_add, map_add]
    rw [hx, hy]
  | tmul h g =>
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, Matrix.toLin'_apply]
    have hL : sectorIntertwiningMap d ℓ m (Pi.single idx_j (h ⊗ₜ[ℝ] g)) =
        sectorGen d ℓ m idx_j.1.1 idx_j.1.2.1 h.1 g.1 := by
      rw [sectorIntertwiningMap_apply,
        Finset.sum_eq_single idx_j
          (fun idx' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
          (fun hmem ↦ absurd (Finset.mem_univ idx_j) hmem)]
      simp
    rw [hL, threeRowSumOp_sectorGen idx_j h.2 g.2, map_add, map_smul, hL]
    congr 1
    rw [sectorIntertwiningMap_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun idx_i _ ↦ ?_
    rw [matrixTensorOp_apply,
      Finset.sum_eq_single idx_j
        (fun k _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun hmem ↦ absurd (Finset.mem_univ idx_j) hmem)]
    simp only [Pi.single_eq_same, map_smul, sectorGenTensorMap_tmul, smul_smul]

/-- **Proposition 5.10 (Sum operator eigenvalues on non-scalar sectors)**: for `(ℓ, m) ≠ (0, 0)`,
every real eigenvalue of `threeRowSumOp P Q d` on `harmonicSector P Q d ℓ m` is at most `2`. -/
theorem threeRowSumOp_eigenvalue_le_two_on_harmonicSector (d : Fin 3 → ℤ) {ℓ m : ℕ}
    (hlm : ℓ ≠ 0 ∨ m ≠ 0) {lam : ℝ} {f : ThreeRowState P Q d → ℝ}
    (hf_ne : f ≠ 0) (hf_mem : f ∈ harmonicSector P Q d ℓ m)
    (heig : threeRowSumOp P Q d *ᵥ f = lam • f) :
    lam ≤ 2 := by
  have hmem' : f ∈ LinearMap.range (sectorIntertwiningMap (P := P) (Q := Q) d ℓ m) := by
    rw [range_sectorIntertwiningMap]; exact hf_mem
  have hε : ((-1 : ℝ) ^ (ℓ + m)) = 1 ∨ ((-1 : ℝ) ^ (ℓ + m)) = -1 := by
    rcases neg_one_pow_eq_or ℝ (ℓ + m) with h | h <;> simp [h]
  exact quotient_intertwining_eigenvalue_le_of_matrix_rowSum
    (sectorCoeffMatrix_nonneg P Q d ℓ m)
    (sectorCoeffMatrix_rowSum_le_one d hlm)
    (sectorIntertwiningMap d ℓ m)
    (Matrix.toLin' (threeRowSumOp P Q d))
    ((-1 : ℝ) ^ (ℓ + m)) hε
    (threeRowSumOp_comp_sectorIntertwiningMap d ℓ m)
    hf_ne hmem' heig

/-- **Proposition 5.10 (`prop:nonscalar`)**: on every harmonic sector `R_{ℓ, m}` with
`(ℓ, m) ≠ (0, 0)`, every eigenvalue of `K_3 = (P_0 + P_1 + P_2) / 3` is at most `2 / 3`. -/
theorem threeRowKernel_eigenvalue_le_two_thirds_on_harmonicSector (d : Fin 3 → ℤ) {ℓ m : ℕ}
    (hlm : ℓ ≠ 0 ∨ m ≠ 0) {lam : ℝ} {f : ThreeRowState P Q d → ℝ}
    (hf_ne : f ≠ 0) (hf_mem : f ∈ harmonicSector P Q d ℓ m)
    (heig : threeRowKernel P Q d *ᵥ f = lam • f) :
    lam ≤ 2 / 3 := by
  have hS : threeRowSumOp P Q d *ᵥ f = (3 * lam) • f := by
    have hK : ((1 / 3 : ℝ) • threeRowSumOp P Q d) *ᵥ f = lam • f := by
      simpa [threeRowKernel_def] using heig
    rw [Matrix.smul_mulVec] at hK
    calc
      threeRowSumOp P Q d *ᵥ f = (3 : ℝ) • ((1 / 3 : ℝ) • (threeRowSumOp P Q d *ᵥ f)) := by
        rw [smul_smul]; norm_num
      _ = (3 : ℝ) • (lam • f) := by rw [hK]
      _ = (3 * lam) • f := by rw [smul_smul]
  have hle := threeRowSumOp_eigenvalue_le_two_on_harmonicSector d hlm hf_ne hf_mem hS
  linarith

private lemma toEuclideanLin_eq_toLp_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (x : EuclideanSpace ℝ S) :
    M.toEuclideanLin x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by
  ext ω
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply]

private lemma inner_toLp_eq_card_mul_l2Inner {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (f g : ThreeRowState P Q d → ℝ) :
    ⟪WithLp.toLp 2 f, WithLp.toLp 2 g⟫ =
      (Fintype.card (ThreeRowState P Q d) : ℝ) *
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f g := by
  rw [ProbabilityTheory.l2Inner_def, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Finset.mul_sum]
  have hcard : (Fintype.card (ThreeRowState P Q d) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [star_trivial, uniformDist_apply]
  field_simp [hcard]

private lemma isSymmetric_toEuclideanLin_threeRowKernel {d : Fin 3 → ℤ}
    [Nonempty (ThreeRowState P Q d)] :
    (threeRowKernel P Q d).toEuclideanLin.IsSymmetric := by
  intro x y
  have h1 : ⟪(threeRowKernel P Q d).toEuclideanLin x, y⟫ =
      (Fintype.card (ThreeRowState P Q d) : ℝ) *
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
          (threeRowKernel P Q d *ᵥ x.ofLp) y.ofLp := by
    simpa [toEuclideanLin_eq_toLp_mulVec] using
      inner_toLp_eq_card_mul_l2Inner (threeRowKernel P Q d *ᵥ x.ofLp) y.ofLp
  have h2 : ⟪x, (threeRowKernel P Q d).toEuclideanLin y⟫ =
      (Fintype.card (ThreeRowState P Q d) : ℝ) *
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
          x.ofLp (threeRowKernel P Q d *ᵥ y.ofLp) := by
    simpa [toEuclideanLin_eq_toLp_mulVec] using
      inner_toLp_eq_card_mul_l2Inner x.ofLp (threeRowKernel P Q d *ᵥ y.ofLp)
  rw [h1, h2, l2Inner_threeRowKernel_mulVec]

/-- **Proposition 5.10 (Quadratic-form bound)**: on every non-scalar harmonic sector `R_{ℓ, m}`
with `(ℓ, m) ≠ (0, 0)`, `⟪f, K_3 f⟫ ≤ (2 / 3) ⟪f, f⟫`. -/
theorem threeRowKernel_l2Inner_le_of_mem_harmonicSector (d : Fin 3 → ℤ)
    [Nonempty (ThreeRowState P Q d)] {ℓ m : ℕ} (hlm : ℓ ≠ 0 ∨ m ≠ 0)
    {f : ThreeRowState P Q d → ℝ} (hf : f ∈ harmonicSector P Q d ℓ m) :
    ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f
        (threeRowKernel P Q d *ᵥ f) ≤
      (2 / 3 : ℝ) *
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f f := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (ThreeRowState P Q d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let S : Submodule ℝ (EuclideanSpace ℝ (ThreeRowState P Q d)) :=
    (harmonicSector P Q d ℓ m).map
      (WithLp.linearEquiv 2 ℝ (ThreeRowState P Q d → ℝ)).symm.toLinearMap
  have hmemS : ∀ x : EuclideanSpace ℝ (ThreeRowState P Q d),
      x ∈ S ↔ x.ofLp ∈ harmonicSector P Q d ℓ m := fun x ↦ by
    simp only [S, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hx; exact ⟨x.ofLp, hx, rfl⟩
  have hinv : ∀ x ∈ S, (threeRowKernel P Q d).toEuclideanLin x ∈ S := fun x hx ↦ by
    rw [hmemS] at hx ⊢
    rw [toEuclideanLin_eq_toLp_mulVec]
    exact threeRowKernel_mulVec_mem_harmonicSector ℓ m hx
  let A : Module.End ℝ S := (threeRowKernel P Q d).toEuclideanLin.restrict hinv
  have hA_symm : A.IsSymmetric := fun x y ↦ isSymmetric_toEuclideanLin_threeRowKernel x.1 y.1
  let k : ℕ := Module.finrank ℝ S
  let e : OrthonormalBasis (Fin k) ℝ S := hA_symm.eigenvectorBasis rfl
  let ev : Fin k → ℝ := hA_symm.eigenvalues rfl
  have hev_le : ∀ r : Fin k, ev r ≤ 2 / 3 := fun r ↦ by
    have hne : ((e r : S) : EuclideanSpace ℝ (ThreeRowState P Q d)).ofLp ≠ 0 := by
      intro h0
      have hnorm : ‖(e r : S)‖ = 1 := e.orthonormal.1 r
      have he0 : (e r : S) = 0 := Subtype.ext (by ext ω; exact congrFun h0 ω)
      rw [he0, norm_zero] at hnorm
      norm_num at hnorm
    have hmem_e : ((e r : S) : EuclideanSpace ℝ (ThreeRowState P Q d)).ofLp ∈
        harmonicSector P Q d ℓ m := (hmemS _).mp (e r).2
    have heig_e : threeRowKernel P Q d *ᵥ
        ((e r : S) : EuclideanSpace ℝ (ThreeRowState P Q d)).ofLp =
        ev r • ((e r : S) : EuclideanSpace ℝ (ThreeRowState P Q d)).ofLp := by
      have hAe := hA_symm.apply_eigenvectorBasis rfl r
      have hval := congrArg (fun z : S ↦ (z : EuclideanSpace ℝ (ThreeRowState P Q d)).ofLp) hAe
      have hL' : ((A (e r) : S) : EuclideanSpace ℝ (ThreeRowState P Q d)).ofLp =
          threeRowKernel P Q d *ᵥ ((e r : S) : EuclideanSpace ℝ (ThreeRowState P Q d)).ofLp := by
        simp [A, toEuclideanLin_eq_toLp_mulVec]
      rw [hL'] at hval
      simpa [ev, RCLike.ofReal_real_eq_id] using hval
    exact threeRowKernel_eigenvalue_le_two_thirds_on_harmonicSector d hlm hne hmem_e heig_e
  let x : S := ⟨WithLp.toLp 2 f, (hmemS _).mpr hf⟩
  have hAx : ⟪x, A x⟫ = ∑ r : Fin k, ev r * ⟪e r, x⟫ ^ 2 := by
    conv_lhs => rw [← e.sum_repr' x]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, hA_symm.apply_eigenvectorBasis rfl r, smul_smul,
      inner_smul_right, sum_inner]
    rw [Finset.sum_eq_single r
      (fun r' _ hne ↦ by rw [inner_smul_left, e.orthonormal.2 hne, mul_zero])
      (fun hmem ↦ absurd (Finset.mem_univ r) hmem)]
    rw [inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 r, one_pow, mul_one]
    simp only [conj_trivial, RCLike.ofReal_real_eq_id, id_eq]
    dsimp only [ev]
    ring
  have hxx : ⟪x, x⟫ = ∑ r : Fin k, ⟪e r, x⟫ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← e.sum_sq_norm_inner_right x]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hineq : ⟪x, A x⟫ ≤ (2 / 3 : ℝ) * ⟪x, x⟫ := by
    rw [hAx, hxx, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hev_le r) (sq_nonneg _)
  have hL : ⟪x, A x⟫ = (Fintype.card (ThreeRowState P Q d) : ℝ) *
      ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f
        (threeRowKernel P Q d *ᵥ f) := by
    simpa [x, A, toEuclideanLin_eq_toLp_mulVec] using
      inner_toLp_eq_card_mul_l2Inner f (threeRowKernel P Q d *ᵥ f)
  have hR : ⟪x, x⟫ = (Fintype.card (ThreeRowState P Q d) : ℝ) *
      ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f f := by
    simpa [x] using inner_toLp_eq_card_mul_l2Inner f f
  rw [hL, hR] at hineq
  nlinarith

end NonScalarSectors

/-! ## Part 3: Theorem 5.1 (`thm:three-row`) — Three-Row Projection Inequality -/

section ThreeRowTheorem

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

private lemma const_one_mem_harmonicSector_zero_zero (d : Fin 3 → ℤ) :
    (fun _ : ThreeRowState P Q d ↦ (1 : ℝ)) ∈ harmonicSector P Q d 0 0 := by
  have hsum :
      (fun _ : ThreeRowState P Q d ↦ (1 : ℝ)) =
        ∑ idx ∈ Finset.univ.filter (fun idx : ActiveIndex P Q d 0 0 ↦ idx.1.1 = 0),
          sectorGen d 0 0 0 idx.1.2.1 (fun _ ↦ 1) (fun _ ↦ 1) := by
    funext ω
    rw [Finset.sum_apply]
    have hs_lt : countB ω 0 < Fintype.card Q + 1 := Nat.lt_succ_of_le (countB_le_card ω 0)
    have hact : IsActiveIndex P Q d 0 0 0 (countB ω 0) := by
      rw [isActiveIndex_iff]
      exact ⟨isFeasibleCount_countB ω 0, Nat.zero_le _, Nat.zero_le _⟩
    let idx₀ : ActiveIndex P Q d 0 0 := ⟨(0, ⟨countB ω 0, hs_lt⟩), hact⟩
    rw [Finset.sum_eq_single idx₀]
    · rw [sectorGen_apply_of_eq _ _ rfl, harmonicLift_zero, harmonicLift_zero, mul_one]
    · intro idx hidx hne
      have hs_ne : countB ω 0 ≠ idx.1.2.1 := fun h ↦ by
        apply hne
        apply Subtype.ext
        exact Prod.ext (Finset.mem_filter.mp hidx).2 (Fin.ext h.symm)
      exact sectorGen_apply_of_ne _ _ hs_ne
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  rw [hsum]
  refine Submodule.sum_mem _ fun idx hidx ↦ ?_
  have h0 : idx.1.1 = 0 := (Finset.mem_filter.mp hidx).2
  rw [← h0]
  exact sectorGen_mem_harmonicSector idx
    (by rw [johnsonHarmonic_zero]; trivial)
    (by rw [johnsonHarmonic_zero]; trivial)

/-- Mean-zero quadratic-form bound for the three-row heat-bath kernel `K_3`:
for every mean-zero observable `f`, `⟪f, K_3 f⟫ ≤ (2 / 3) ⟪f, f⟫`. -/
theorem threeRowKernel_l2Inner_le_two_thirds_of_meanZero (d : Fin 3 → ℤ)
    [Nonempty (ThreeRowState P Q d)] {f : ThreeRowState P Q d → ℝ}
    (h0 : ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1) = 0) :
    ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f
        (threeRowKernel P Q d *ᵥ f) ≤
      (2 / 3 : ℝ) *
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f f := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (ThreeRowState P Q d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let eW := (WithLp.linearEquiv 2 ℝ (ThreeRowState P Q d → ℝ)).symm.toLinearMap
  let RW : Submodule ℝ (EuclideanSpace ℝ (ThreeRowState P Q d)) :=
    (totalRowSubspace P Q d).map eW
  let SW : Fin (Fintype.card P + 1) × Fin (Fintype.card Q + 1) →
      Submodule ℝ (EuclideanSpace ℝ (ThreeRowState P Q d)) :=
    fun p ↦ (harmonicSector P Q d p.1.1 p.2.1).map eW
  have hmemRW : ∀ x : EuclideanSpace ℝ (ThreeRowState P Q d),
      x ∈ RW ↔ x.ofLp ∈ totalRowSubspace P Q d := fun x ↦ by
    simp only [RW, eW, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨g, hg, h⟩ ↦ h ▸ hg, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
  have hmemSW : ∀ p (x : EuclideanSpace ℝ (ThreeRowState P Q d)),
      x ∈ SW p ↔ x.ofLp ∈ harmonicSector P Q d p.1.1 p.2.1 := fun p x ↦ by
    simp only [SW, eW, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨g, hg, h⟩ ↦ h ▸ hg, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
  have hSW_orth : ∀ p q, p ≠ q → ∀ x ∈ SW p, ∀ y ∈ SW q, ⟪x, y⟫ = 0 := fun p q hpq x hx y hy ↦ by
    have hne : (p.1.1, p.2.1) ≠ (q.1.1, q.2.1) := fun h ↦
      hpq (Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2))
    rw [show ⟪x, y⟫ = (Fintype.card (ThreeRowState P Q d) : ℝ) *
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) x.ofLp y.ofLp from
      inner_toLp_eq_card_mul_l2Inner x.ofLp y.ofLp,
      harmonicSector_orthogonal hne ((hmemSW p x).mp hx) ((hmemSW q y).mp hy), mul_zero]
  have hRW_eq_iSup : RW = ⨆ p, SW p := by
    simp only [RW, SW, totalRowSubspace_eq_iSup_harmonicSector d, Submodule.map_iSup]
  let x : EuclideanSpace ℝ (ThreeRowState P Q d) := WithLp.toLp 2 f
  let xR : EuclideanSpace ℝ (ThreeRowState P Q d) := RW.starProjection x
  let xPerp : EuclideanSpace ℝ (ThreeRowState P Q d) := x - xR
  let xp : Fin (Fintype.card P + 1) × Fin (Fintype.card Q + 1) →
      EuclideanSpace ℝ (ThreeRowState P Q d) :=
    fun p ↦ (SW p).starProjection xR
  have hxR_mem : xR ∈ RW := RW.starProjection_apply_mem x
  have hxPerp_mem : xPerp ∈ RWᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hxp_mem : ∀ p, xp p ∈ SW p := fun p ↦ (SW p).starProjection_apply_mem xR
  have hxR_decomp : xR = ∑ p, xp p := by
    have hdiff_mem : xR - ∑ p, xp p ∈ RW := by
      refine Submodule.sub_mem RW hxR_mem ?_
      rw [hRW_eq_iSup]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.mem_iSup_of_mem p (hxp_mem p)
    have hdiff_orth : xR - ∑ p, xp p ∈ RWᗮ := by
      rw [hRW_eq_iSup, Submodule.mem_orthogonal]
      intro y hy
      have hsub : ∀ p, ∀ z ∈ SW p, ⟪z, xR - ∑ q, xp q⟫ = 0 := fun p z hz ↦ by
        rw [inner_sub_right, inner_sum,
          Finset.sum_eq_single p
            (fun q _ hne ↦ hSW_orth p q hne.symm z hz (xp q) (hxp_mem q))
            (fun hmem ↦ absurd (Finset.mem_univ p) hmem)]
        have := (Submodule.mem_orthogonal (SW p) _).mp
          (Submodule.sub_starProjection_mem_orthogonal (K := SW p) xR) z hz
        rw [inner_sub_right] at this
        linarith
      have hle : ⨆ p, SW p ≤ (ℝ ∙ (xR - ∑ q, xp q))ᗮ :=
        iSup_le fun p z hz ↦ (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          (by rw [real_inner_comm]; exact hsub p z hz))
      have := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hy)
      rwa [real_inner_comm]
    have hself : ⟪xR - ∑ p, xp p, xR - ∑ p, xp p⟫ = 0 :=
      (Submodule.mem_orthogonal RW _).mp hdiff_orth _ hdiff_mem
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  have hx_eq : x = xPerp + ∑ p, xp p := by
    rw [← hxR_decomp]; dsimp only [xPerp]; abel
  let K := (threeRowKernel P Q d).toEuclideanLin
  have hKxPerp : K xPerp = 0 := by
    have horth_f : ∀ g ∈ totalRowSubspace P Q d,
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) xPerp.ofLp g = 0 := by
      intro g hg
      have hgW : WithLp.toLp 2 g ∈ RW := (hmemRW _).mpr hg
      have hin : ⟪WithLp.toLp 2 g, xPerp⟫ = 0 :=
        (Submodule.mem_orthogonal RW _).mp hxPerp_mem _ hgW
      rw [show ⟪WithLp.toLp 2 g, xPerp⟫ =
          (Fintype.card (ThreeRowState P Q d) : ℝ) *
            ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) g xPerp.ofLp from
        inner_toLp_eq_card_mul_l2Inner g xPerp.ofLp] at hin
      rw [ProbabilityTheory.l2Inner_comm]
      exact (mul_eq_zero.mp hin).resolve_left hcard_pos.ne'
    have h0' := threeRowKernel_mulVec_eq_zero_of_orth_totalRowSubspace horth_f
    rw [show K xPerp = WithLp.toLp 2 (threeRowKernel P Q d *ᵥ xPerp.ofLp) from
      toEuclideanLin_eq_toLp_mulVec _ _]
    ext ω
    exact congrFun h0' ω
  have hKxp_mem : ∀ p, K (xp p) ∈ SW p := fun p ↦ by
    rw [hmemSW p, show K (xp p) = WithLp.toLp 2 (threeRowKernel P Q d *ᵥ (xp p).ofLp) from
      toEuclideanLin_eq_toLp_mulVec _ _]
    exact threeRowKernel_mulVec_mem_harmonicSector p.1.1 p.2.1 ((hmemSW p _).mp (hxp_mem p))
  have hKx_inner : ⟪x, K x⟫ = ∑ p, ⟪xp p, K (xp p)⟫ := by
    have hKx_eq : K x = ∑ p, K (xp p) := by
      rw [hx_eq, map_add, hKxPerp, zero_add, map_sum]
    rw [hKx_eq, hx_eq, inner_add_left]
    have hperp_sum : ⟪xPerp, ∑ p, K (xp p)⟫ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal RW _).mp hxPerp_mem _
          (by rw [hRW_eq_iSup]; exact Submodule.mem_iSup_of_mem p (hKxp_mem p))
    rw [hperp_sum, zero_add, sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single p
      (fun q _ hne ↦ hSW_orth p q hne.symm (xp p) (hxp_mem p) (K (xp q)) (hKxp_mem q))
      (fun hmem ↦ absurd (Finset.mem_univ p) hmem)]
  have hx_norm_ge : ∑ p, ⟪xp p, xp p⟫ ≤ ⟪x, x⟫ := by
    have hperp_R : ⟪xPerp, ∑ p, xp p⟫ = 0 := by
      rw [real_inner_comm, ← hxR_decomp]
      exact (Submodule.mem_orthogonal RW _).mp hxPerp_mem _ hxR_mem
    have hR_perp : ⟪∑ p, xp p, xPerp⟫ = 0 := by
      rw [real_inner_comm]; exact hperp_R
    have hsum_orth : ⟪∑ p, xp p, ∑ p, xp p⟫ = ∑ p, ⟪xp p, xp p⟫ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single p
        (fun q _ hne ↦ hSW_orth p q hne.symm (xp p) (hxp_mem p) (xp q) (hxp_mem q))
        (fun hmem ↦ absurd (Finset.mem_univ p) hmem)]
    rw [hx_eq, inner_add_left, inner_add_right, inner_add_right, hperp_R, hR_perp, hsum_orth]
    have hnn : 0 ≤ ⟪xPerp, xPerp⟫ := real_inner_self_nonneg
    linarith
  have hpiece : ∀ p : Fin (Fintype.card P + 1) × Fin (Fintype.card Q + 1),
      ⟪xp p, K (xp p)⟫ ≤ (2 / 3 : ℝ) * ⟪xp p, xp p⟫ := by
    intro p
    have hL : ⟪xp p, K (xp p)⟫ = (Fintype.card (ThreeRowState P Q d) : ℝ) *
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
          (xp p).ofLp (threeRowKernel P Q d *ᵥ (xp p).ofLp) := by
      simpa [K, toEuclideanLin_eq_toLp_mulVec] using
        inner_toLp_eq_card_mul_l2Inner (xp p).ofLp (threeRowKernel P Q d *ᵥ (xp p).ofLp)
    have hR : ⟪xp p, xp p⟫ = (Fintype.card (ThreeRowState P Q d) : ℝ) *
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
          (xp p).ofLp (xp p).ofLp :=
      inner_toLp_eq_card_mul_l2Inner (xp p).ofLp (xp p).ofLp
    rw [hL, hR]
    by_cases hp0 : p.1.1 = 0 ∧ p.2.1 = 0
    · obtain ⟨hℓ0, hm0⟩ := hp0
      have hmem0 : (xp p).ofLp ∈ harmonicSector P Q d 0 0 := by
        have h := (hmemSW p _).mp (hxp_mem p)
        rwa [hℓ0, hm0] at h
      obtain ⟨g, hg⟩ := harmonicSector_zero_zero_le_countDependent hmem0
      have hmean0 : ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
          (xp p).ofLp (fun _ ↦ 1) = 0 := by
        let oneW : EuclideanSpace ℝ (ThreeRowState P Q d) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
        have honeW_mem : oneW ∈ SW p := by
          rw [hmemSW p, hℓ0, hm0]
          exact const_one_mem_harmonicSector_zero_zero d
        have hin_x : ⟪x, oneW⟫ = 0 := by
          rw [show ⟪x, oneW⟫ = (Fintype.card (ThreeRowState P Q d) : ℝ) *
              ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1) from
            inner_toLp_eq_card_mul_l2Inner f (fun _ ↦ 1), h0, mul_zero]
        have hin_eq : ⟪x, oneW⟫ = ⟪xp p, oneW⟫ := by
          rw [hx_eq, inner_add_left,
            show ⟪xPerp, oneW⟫ = 0 by
              rw [real_inner_comm]
              exact (Submodule.mem_orthogonal RW _).mp hxPerp_mem _
                (by rw [hRW_eq_iSup]; exact Submodule.mem_iSup_of_mem p honeW_mem),
            zero_add, sum_inner, Finset.sum_eq_single p
              (fun q _ hne ↦ hSW_orth q p hne (xp q) (hxp_mem q) oneW honeW_mem)
              (fun hmem ↦ absurd (Finset.mem_univ p) hmem)]
        have hxp_one : ⟪xp p, oneW⟫ = 0 := hin_eq.symm.trans hin_x
        rw [show ⟪xp p, oneW⟫ = (Fintype.card (ThreeRowState P Q d) : ℝ) *
            ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
              (xp p).ofLp (fun _ ↦ 1) from
          inner_toLp_eq_card_mul_l2Inner (xp p).ofLp (fun _ ↦ 1)] at hxp_one
        exact (mul_eq_zero.mp hxp_one).resolve_left hcard_pos.ne'
      rw [hg] at hmean0 ⊢
      have hbd := threeRowKernel_l2Inner_le_of_countDependent g hmean0
      nlinarith
    · have hne : p.1.1 ≠ 0 ∨ p.2.1 ≠ 0 := not_and_or.mp hp0
      have hbd :=
        threeRowKernel_l2Inner_le_of_mem_harmonicSector d hne ((hmemSW p _).mp (hxp_mem p))
      nlinarith
  have htotal : ⟪x, K x⟫ ≤ (2 / 3 : ℝ) * ⟪x, x⟫ := by
    calc
      ⟪x, K x⟫ = ∑ p, ⟪xp p, K (xp p)⟫ := hKx_inner
      _ ≤ ∑ p, (2 / 3 : ℝ) * ⟪xp p, xp p⟫ := Finset.sum_le_sum fun p _ ↦ hpiece p
      _ = (2 / 3 : ℝ) * ∑ p, ⟪xp p, xp p⟫ := (Finset.mul_sum ..).symm
      _ ≤ (2 / 3 : ℝ) * ⟪x, x⟫ := mul_le_mul_of_nonneg_left hx_norm_ge (by positivity)
  have hL : ⟪x, K x⟫ = (Fintype.card (ThreeRowState P Q d) : ℝ) *
      ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f
        (threeRowKernel P Q d *ᵥ f) := by
    simpa [x, K, toEuclideanLin_eq_toLp_mulVec] using
      inner_toLp_eq_card_mul_l2Inner f (threeRowKernel P Q d *ᵥ f)
  have hR : ⟪x, x⟫ = (Fintype.card (ThreeRowState P Q d) : ℝ) *
      ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f f :=
    inner_toLp_eq_card_mul_l2Inner f f
  rw [hL, hR] at htotal
  nlinarith

private lemma dirichletEnergy_threeRowKernel_eq_sub {d : Fin 3 → ℤ}
    (f : ThreeRowState P Q d → ℝ) :
    (threeRowKernel P Q d).dirichletEnergy (uniformDist (ThreeRowState P Q d)) f =
      ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f f -
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f
          (threeRowKernel P Q d *ᵥ f) := by
  rw [Matrix.dirichletEnergy_def, Matrix.dirichletForm_def]
  simp only [ProbabilityTheory.l2Inner_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dirichletEnergy_threeRowKernel_shift {d : Fin 3 → ℤ}
    [Nonempty (ThreeRowState P Q d)] (f : ThreeRowState P Q d → ℝ) (c : ℝ) :
    (threeRowKernel P Q d).dirichletEnergy (uniformDist (ThreeRowState P Q d))
        (fun ω ↦ f ω - c) =
      (threeRowKernel P Q d).dirichletEnergy (uniformDist (ThreeRowState P Q d)) f := by
  have hK := isStochasticMatrix_threeRowKernel (P := P) (Q := Q) d
  have hstat := (isReversibleMeasure_threeRowKernel (P := P) (Q := Q) d).isStationaryMeasure hK
  rw [Matrix.dirichletEnergy_eq_half_sum_sq_sub hK hstat,
    Matrix.dirichletEnergy_eq_half_sum_sq_sub hK hstat]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun ω' _ ↦ ?_
  ring

private lemma l2Var_eq_l2Inner_centered {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (f : ThreeRowState P Q d → ℝ) :
    ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d)) f =
      ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
        (fun ω ↦ f ω -
          ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1))
        (fun ω ↦ f ω -
          ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1)) := by
  set μ := ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1)
  have hprob := isProbDist_uniformDist (ThreeRowState P Q d)
  have hμ : ∑ ω : ThreeRowState P Q d, uniformDist (ThreeRowState P Q d) ω * f ω = μ := by
    simp [μ, ProbabilityTheory.l2Inner_def]
  rw [ProbabilityTheory.l2Var_def, ProbabilityTheory.l2Inner_def, ProbabilityTheory.l2Inner_def,
    ProbabilityTheory.l2Inner_def]
  have hsum :
      ∑ ω : ThreeRowState P Q d, uniformDist (ThreeRowState P Q d) ω * ((f ω - μ) * (f ω - μ)) =
        (∑ ω : ThreeRowState P Q d, uniformDist (ThreeRowState P Q d) ω * (f ω * f ω)) -
          2 * μ * (∑ ω : ThreeRowState P Q d, uniformDist (ThreeRowState P Q d) ω * f ω) +
          μ ^ 2 * (∑ ω : ThreeRowState P Q d, uniformDist (ThreeRowState P Q d) ω) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [hsum, hμ, hprob.2]
  simp only [mul_one, hμ]
  ring

private lemma l2Inner_centered_one {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (f : ThreeRowState P Q d → ℝ) :
    ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
      (fun ω ↦ f ω - ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1))
      (fun _ ↦ 1) = 0 := by
  set μ := ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1)
  have hprob := isProbDist_uniformDist (ThreeRowState P Q d)
  rw [ProbabilityTheory.l2Inner_def]
  simp only [mul_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob.2, one_mul]
  have hμ : ∑ ω : ThreeRowState P Q d, uniformDist (ThreeRowState P Q d) ω * f ω = μ := by
    simp [μ, ProbabilityTheory.l2Inner_def]
  linarith

/-- **Theorem 5.1 (`thm:three-row`, spectral gap form)**: for every feasible conditional three-row
state space, `gap(K_3) ≥ 1 / 3`. -/
theorem spectralGap_threeRowKernel_ge (d : Fin 3 → ℤ) [Nonempty (ThreeRowState P Q d)] :
    (1 / 3 : ℝ) ≤ (threeRowKernel P Q d).spectralGap := by
  rcases subsingleton_or_nontrivial (ThreeRowState P Q d) with _ | _
  · rw [Matrix.spectralGap_of_subsingleton (isStochasticMatrix_threeRowKernel (P := P) (Q := Q) d)]
    norm_num
  · rw [Matrix.le_spectralGap_iff_forall_mul_l2Var_le
      (isStochasticMatrix_threeRowKernel (P := P) (Q := Q) d)
      (isReversibleMeasure_threeRowKernel (P := P) (Q := Q) d)
      (isProbDist_uniformDist (ThreeRowState P Q d))
      (uniformDist_pos (ThreeRowState P Q d))]
    intro f
    set μ := ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1)
    set f₀ : ThreeRowState P Q d → ℝ := fun ω ↦ f ω - μ
    rw [l2Var_eq_l2Inner_centered f, ← dirichletEnergy_threeRowKernel_shift f μ,
      dirichletEnergy_threeRowKernel_eq_sub f₀]
    have hbd := threeRowKernel_l2Inner_le_two_thirds_of_meanZero d (l2Inner_centered_one f)
    linarith

private lemma l2Inner_threeRowProj_one {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (i : Fin 3) (f : ThreeRowState P Q d → ℝ) :
    ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
        (threeRowProj P Q d i *ᵥ f) (fun _ ↦ 1) =
      ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1) := by
  rw [l2Inner_threeRowProj_mulVec]
  congr 1
  ext ω
  simpa [Matrix.mulVec, dotProduct] using
    (isStochasticMatrix_threeRowProj (P := P) (Q := Q) d i).2 ω

private lemma l2Var_threeRowProj_of_meanZero {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (i : Fin 3) {f : ThreeRowState P Q d → ℝ}
    (h0 : ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1) = 0) :
    ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d)) (threeRowProj P Q d i *ᵥ f) =
      ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
        (threeRowProj P Q d i *ᵥ f) (threeRowProj P Q d i *ᵥ f) := by
  have hp0 : ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
      (threeRowProj P Q d i *ᵥ f) (fun _ ↦ 1) = 0 := by
    rw [l2Inner_threeRowProj_one i f, h0]
  rw [l2Var_eq_l2Inner_centered, hp0]
  simp only [sub_zero]

/-- **Theorem 5.1 (`thm:three-row`, equivalence with the variance projection inequality)**:
`gap(K_3) ≥ 1 / 3` holds if and only if `∑ i, Var(E[f | ℱ_i]) ≤ 2 Var(f)` for every mean-zero
function `f`. -/
theorem spectralGap_threeRowKernel_ge_iff_sum_l2Var_le (d : Fin 3 → ℤ)
    [Nonempty (ThreeRowState P Q d)] :
    (1 / 3 : ℝ) ≤ (threeRowKernel P Q d).spectralGap ↔
      ∀ f : ThreeRowState P Q d → ℝ,
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1) = 0 →
        ∑ i : Fin 3, ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d))
            (threeRowProj P Q d i *ᵥ f) ≤
          2 * ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d)) f := by
  rcases subsingleton_or_nontrivial (ThreeRowState P Q d) with hsub | _
  · constructor
    · intro _ f _
      have hvar0 : ∀ g : ThreeRowState P Q d → ℝ,
          ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d)) g = 0 := fun g ↦ by
        obtain ⟨ω₀⟩ := ‹Nonempty (ThreeRowState P Q d)›
        rw [ProbabilityTheory.l2Var_def, ProbabilityTheory.l2Inner_def,
          ProbabilityTheory.l2Inner_def]
        have hu : uniformDist (ThreeRowState P Q d) ω₀ = 1 := by
          have := (isProbDist_uniformDist (ThreeRowState P Q d)).2
          rwa [Fintype.sum_subsingleton _ ω₀] at this
        rw [Fintype.sum_subsingleton _ ω₀, Fintype.sum_subsingleton _ ω₀, hu]
        ring
      simp [hvar0]
    · intro _
      rw [Matrix.spectralGap_of_subsingleton
        (isStochasticMatrix_threeRowKernel (P := P) (Q := Q) d)]
      norm_num
  · rw [Matrix.le_spectralGap_iff_forall_mul_l2Var_le
      (isStochasticMatrix_threeRowKernel (P := P) (Q := Q) d)
      (isReversibleMeasure_threeRowKernel (P := P) (Q := Q) d)
      (isProbDist_uniformDist (ThreeRowState P Q d))
      (uniformDist_pos (ThreeRowState P Q d))]
    constructor
    · intro hgap f h0
      have hf := hgap f
      rw [dirichletEnergy_threeRowKernel_eq_sub f, l2Inner_threeRowKernel_eq_third_sum d f] at hf
      have hv : ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d)) f =
          ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f f := by
        rw [l2Var_eq_l2Inner_centered f, h0]; simp
      rw [hv] at hf ⊢
      have hsum : ∑ i : Fin 3, ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d))
          (threeRowProj P Q d i *ᵥ f) =
          ∑ i : Fin 3, ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
            (threeRowProj P Q d i *ᵥ f) (threeRowProj P Q d i *ᵥ f) :=
        Finset.sum_congr rfl fun i _ ↦ l2Var_threeRowProj_of_meanZero i h0
      rw [hsum]
      linarith
    · intro hvar f
      set μ := ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1)
      set f₀ : ThreeRowState P Q d → ℝ := fun ω ↦ f ω - μ
      have h0 : ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f₀ (fun _ ↦ 1) = 0 :=
        l2Inner_centered_one f
      have hv0 := hvar f₀ h0
      have hsum : ∑ i : Fin 3, ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d))
          (threeRowProj P Q d i *ᵥ f₀) =
          ∑ i : Fin 3, ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
            (threeRowProj P Q d i *ᵥ f₀) (threeRowProj P Q d i *ᵥ f₀) :=
        Finset.sum_congr rfl fun i _ ↦ l2Var_threeRowProj_of_meanZero i h0
      have hvf0 : ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d)) f₀ =
          ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f₀ f₀ := by
        rw [l2Var_eq_l2Inner_centered f₀, h0]; simp
      rw [hsum, hvf0] at hv0
      rw [l2Var_eq_l2Inner_centered f, ← dirichletEnergy_threeRowKernel_shift f μ,
        dirichletEnergy_threeRowKernel_eq_sub f₀, l2Inner_threeRowKernel_eq_third_sum d f₀]
      change (1 / 3 : ℝ) *
          ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f₀ f₀ ≤ _
      linarith

/-- **Theorem 5.1 (`thm:three-row`, variance inequality form)**: for every observable `f` on a
feasible three-row state space, `∑ i, Var(E[f | ℱ_i]) ≤ 2 Var(f)`. -/
theorem sum_l2Var_threeRowProj_le_two_mul_l2Var (d : Fin 3 → ℤ)
    [Nonempty (ThreeRowState P Q d)] (f : ThreeRowState P Q d → ℝ) :
    ∑ i : Fin 3, ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d))
        (threeRowProj P Q d i *ᵥ f) ≤
      2 * ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d)) f := by
  set μ := ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f (fun _ ↦ 1)
  set f₀ : ThreeRowState P Q d → ℝ := fun ω ↦ f ω - μ
  have hshift_var : ∀ g : ThreeRowState P Q d → ℝ,
      ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d)) (fun ω ↦ g ω - μ) =
        ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d)) g := fun g ↦ by
    have hprob := isProbDist_uniformDist (ThreeRowState P Q d)
    rw [l2Var_eq_l2Inner_centered (fun ω ↦ g ω - μ), l2Var_eq_l2Inner_centered g]
    have hm : ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
        (fun ω ↦ g ω - μ) (fun _ ↦ 1) =
        ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) g (fun _ ↦ 1) - μ := by
      simp only [ProbabilityTheory.l2Inner_def, mul_one, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hprob.2, one_mul]
    rw [hm]
    congr 1 <;> ext ω <;> ring
  have hproj_shift : ∀ i : Fin 3,
      threeRowProj P Q d i *ᵥ f₀ = fun ω ↦ (threeRowProj P Q d i *ᵥ f) ω - μ := fun i ↦ by
    ext ω
    have hst := (isStochasticMatrix_threeRowProj (P := P) (Q := Q) d i).2 ω
    simp only [f₀, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hst, one_mul]
  have h0 : ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f₀ (fun _ ↦ 1) = 0 :=
    l2Inner_centered_one f
  have hmain :=
    (spectralGap_threeRowKernel_ge_iff_sum_l2Var_le d).mp (spectralGap_threeRowKernel_ge d) f₀ h0
  rw [hshift_var f] at hmain
  have hsum_eq : ∑ i : Fin 3, ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d))
      (threeRowProj P Q d i *ᵥ f₀) =
      ∑ i : Fin 3, ProbabilityTheory.l2Var (uniformDist (ThreeRowState P Q d))
        (threeRowProj P Q d i *ᵥ f) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hproj_shift i, hshift_var]
  rwa [hsum_eq] at hmain

/-- **Theorem 5.1 transferred to `3 × n` binary fixed-margin spaces**: for every feasible pair of
margins `(r, c)` with `3` rows, the two-row heat-bath chain has spectral gap at least `1 / 3`. -/
theorem spectralGap_heatBathMatrix_three_rows {n : ℕ} (r : Fin 3 → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] :
    (1 / 3 : ℝ) ≤ (heatBathMatrix r c).spectralGap := by
  have : Nonempty (ThreeRowState (ColSumOne c) (ColSumTwo c) (threeRowDiff r c)) :=
    ⟨fixedMarginThreeRowEquiv r c (Classical.arbitrary _)⟩
  rw [spectralGap_heatBathMatrix_threeRow_eq r c]
  exact spectralGap_threeRowKernel_ge (P := ColSumOne c) (Q := ColSumTwo c) (threeRowDiff r c)

end ThreeRowTheorem

end Papers.arxiv_2606_22636

end
