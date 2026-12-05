/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald R. Coifman, Jacques Peyrière,
   "Blaschke products and unwinding in higher dimensions", arXiv:2603.07258,
   https://arxiv.org/abs/2603.07258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07258.TorusOperators

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Malmquist–Takenaka Orthogonal Systems on the Polydisk

This module formalizes Section 4 ("Malmquist-Takenaka orthogonal systems") of Ronald R. Coifman
and Jacques Peyrière, *Blaschke products and unwinding in higher dimensions* (`arXiv:2603.07258`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_07258.polyMulOp_monomial_one`,
  `Papers.arxiv_2603_07258.inner_blaschkeMulOp_invPolyMulOp`,
  `Papers.arxiv_2603_07258.invPolyMulOp_mem_orthogonal_blaschkeSubspace_iff` (Lemma 1):
  inner-product identity and Fourier characterization of `((P*/P) H²_d)ᗮ`.
* `Papers.arxiv_2603_07258.malmquistTakenakaSystem`,
  `Papers.arxiv_2603_07258.orthonormal_malmquistTakenakaSystem` (Corollary 1): the orthonormal
  Malmquist–Takenaka system `((ν(P_n) / P_n) ∏_{j < n} (P_j* / P_j))_{n ≥ 0}` in `H²_d`.
* `Papers.arxiv_2603_07258.not_finiteDimensional_orthogonal_blaschkeSubspace`,
  `Papers.arxiv_2603_07258.not_finiteDimensional_partialBlaschkeStep`,
  `Papers.arxiv_2603_07258.not_dense_span_malmquistTakenakaSystem`,
  `Papers.arxiv_2603_07258.exists_admissiblePoly_seq_noncomplete`: for `d ≥ 2`, every model
  step `B_n H²_d ⊖ B_{n+1} H²_d` is infinite-dimensional and the system is never complete.
* `Papers.arxiv_2603_07258.embedCoord`,
  `Papers.arxiv_2603_07258.mem_orthogonal_blaschkeSubspace_of_multiDeg_one_iff`,
  `Papers.arxiv_2603_07258.mem_orthogonal_blaschkeSubspace_deg_one_d2_iff`,
  `Papers.arxiv_2603_07258.deg_one_single_var_sum_counterexample_d3`: multidegree `(1,...,1)`
  characterizations for general `d` and `d = 2`, plus a `d = 3` counterexample.

## Source correspondence

Corresponds to Section 4 of `Blaschke-nD.tex` (`arXiv:2603.07258`, lines 236–274), including
Lemma 1, Corollary 1, and the remarks on non-completeness and
multidegree `(1, ..., 1)`.

## Formalization Notes

For multidegree `(1, ..., 1)`, the single-variable sum form `(∑ f_j(z_j)) / P` holds for `d = 2`
but fails for `d ≥ 3`, where `(d - 1)`-variable summands omitting `z_j` are required.
See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2603_07258

/-! ### Section 1: Monomial shift identification and Lemma 1 -/

private theorem lp_finset_sum_apply {ι α : Type*} (s : Finset ι)
    (f : ι → lp (fun _ : α ↦ ℂ) 2) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert hx]

/-- Multiplication by the monomial `z^α` on `H²_d` equals `HardyMultidisk.monomialShift`. -/
theorem polyMulOp_monomial_one {d : ℕ} (α : Fin d →₀ ℕ) :
    polyMulOp (MvPolynomial.monomial α (1 : ℂ)) =
      HardyMultidisk.monomialShift (Fin d) ℂ α := by
  refine ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp ?_
  apply eq_zero_of_forall_evalPolydisk_eq_zero
  intro z hz
  rw [evalPolydisk_sub, evalPolydisk_polyMulOp _ f hz,
    evalPolydisk_of_mem (HardyMultidisk.monomialShift (Fin d) ℂ α f) hz,
    HardyMultidisk.evalAt_monomialShift, ← evalPolydisk_of_mem f hz,
    MvPolynomial.eval_monomial, one_mul, HardyMultidisk.monomialEval_def, smul_eq_mul]
  have hprod : (α.prod fun i k ↦ z i ^ k) =
      ∏ i ∈ α.support, (toMultidiskAmbient z i) ^ α i := by
    rw [Finsupp.prod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [toMultidiskAmbient_apply]
  rw [hprod, sub_self]

/-- Core inner-product identity in Lemma 1:
`⟪(P* / P) φ, f / P⟫_ℂ = ⟪z^{d° P} (φ / P), f⟫_ℂ`. -/
theorem inner_blaschkeMulOp_invPolyMulOp {d : ℕ} (P : AdmissiblePoly d)
    (φ f : HardyPolydisk d) :
    ⟪blaschkeMulOp P φ, invPolyMulOp P f⟫_ℂ =
      ⟪HardyMultidisk.monomialShift (Fin d) ℂ (polyMultiDeg P.poly) (invPolyMulOp P φ), f⟫_ℂ := by
  let mPoly := MvPolynomial.monomial (polyMultiDeg P.poly) (1 : ℂ)
  rw [← polyMulOp_monomial_one (polyMultiDeg P.poly), ← inner_toTorusL2, ← inner_toTorusL2,
    toTorusL2_blaschkeMulOp, toTorusL2_invPolyMulOp, toTorusL2_polyMulOp, toTorusL2_invPolyMulOp,
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards
    [Lp.multiplicationOperator_ae (contToLinfty (blaschkeBoundary P)) (toTorusL2 d φ),
    Lp.multiplicationOperator_ae (contToLinfty (invPolyBoundary P)) (toTorusL2 d f),
    Lp.multiplicationOperator_ae (contToLinfty (polyBoundary mPoly))
      (Lp.multiplicationOperator (contToLinfty (invPolyBoundary P)) (toTorusL2 d φ)),
    Lp.multiplicationOperator_ae (contToLinfty (invPolyBoundary P)) (toTorusL2 d φ),
    contToLinfty_ae (blaschkeBoundary P), contToLinfty_ae (invPolyBoundary P),
    contToLinfty_ae (polyBoundary mPoly)] with θ h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, h4, h5, h6, h7]
  simp only [smul_eq_mul, blaschkeBoundary_apply, invPolyBoundary_apply, polyBoundary_apply,
    blaschkeFun_def, RCLike.inner_apply]
  have hz := toTorusPoint_mem_distinguishedBoundary θ
  have hp : MvPolynomial.eval (toTorusPoint θ) P.poly ≠ 0 := P.no_zero_boundary _ hz
  have hpc : conj (MvPolynomial.eval (toTorusPoint θ) P.poly) ≠ 0 := by simpa using hp
  have hmon : MvPolynomial.eval (toTorusPoint θ) mPoly =
      ∏ i : Fin d, toTorusPoint θ i ^ polyMultiDeg P.poly i := by
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [recipPoly_eval_on_distinguishedBoundary P.poly hz, hmon]
  simp only [map_mul, map_div₀, map_inv₀, RingHomCompTriple.comp_apply]
  field_simp [hp, hpc]

/-- Lemma 1: for `P ∈ 𝒫_d` and `f ∈ H²_d`, `f / P` is orthogonal to `(P* / P) H²_d` if and only if
every Fourier coefficient `f j` with `j ≥ d° P` vanishes. -/
theorem invPolyMulOp_mem_orthogonal_blaschkeSubspace_iff {d : ℕ} (P : AdmissiblePoly d)
    (f : HardyPolydisk d) :
    invPolyMulOp P f ∈ (blaschkeSubspace P)ᗮ ↔
      ∀ j : Fin d →₀ ℕ, polyMultiDeg P.poly ≤ j → f j = 0 := by
  rw [Submodule.mem_orthogonal]
  have hiff1 : (∀ u ∈ blaschkeSubspace P, ⟪u, invPolyMulOp P f⟫_ℂ = 0) ↔
      ∀ ψ : HardyPolydisk d,
        ⟪HardyMultidisk.monomialShift (Fin d) ℂ (polyMultiDeg P.poly) ψ, f⟫_ℂ = 0 := by
    constructor
    · intro h ψ
      have hφ := h (blaschkeMulOp P (polyMulOp P.poly ψ))
        (blaschkeMulOp_mem_blaschkeSubspace P _)
      rw [inner_blaschkeMulOp_invPolyMulOp] at hφ
      have hcancel : invPolyMulOp P (polyMulOp P.poly ψ) = ψ :=
        congrArg (fun T : HardyPolydisk d →L[ℂ] HardyPolydisk d ↦ T ψ)
          (invPolyMulOp_comp_polyMulOp P)
      simpa [hcancel] using hφ
    · rintro h u hu
      rcases (mem_blaschkeSubspace_iff P u).mp hu with ⟨φ, rfl⟩
      rw [inner_blaschkeMulOp_invPolyMulOp]; exact h (invPolyMulOp P φ)
  rw [hiff1]
  constructor
  · intro h j hj
    let β : Fin d →₀ ℕ := j - polyMultiDeg P.poly
    have hβ : β + polyMultiDeg P.poly = j := by
      ext i; simp only [β, Finsupp.add_apply, Finsupp.tsub_apply]; exact Nat.sub_add_cancel (hj i)
    have h0 := h (HardyMultidisk.monomialVec (Fin d) β 1)
    rw [HardyMultidisk.monomialShift_monomialVec, hβ, HardyMultidisk.inner_monomialVec_left] at h0
    simpa [RCLike.inner_apply] using h0
  · intro h ψ
    let S := HardyMultidisk.monomialShift (Fin d) ℂ (polyMultiDeg P.poly)
    have hadj : ContinuousLinearMap.adjoint S f = 0 := by
      ext β
      rw [HardyMultidisk.monomialShift_adjoint_apply_coe, lp.coeFn_zero, Pi.zero_apply]
      exact h (β + polyMultiDeg P.poly) fun i ↦ by simp only [Finsupp.add_apply]; omega
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_zero_right]

/-- Equivalent form of Lemma 1 for an arbitrary element `g ∈ H²_d`: `g ∈ ((P*/P) H²_d)ᗮ` iff the
Fourier coefficients of `P · g` vanish on `{j | d° P ≤ j}`. -/
theorem mem_orthogonal_blaschkeSubspace_iff {d : ℕ} (P : AdmissiblePoly d)
    (g : HardyPolydisk d) :
    g ∈ (blaschkeSubspace P)ᗮ ↔
      ∀ j : Fin d →₀ ℕ, polyMultiDeg P.poly ≤ j → (polyMulOp P.poly g) j = 0 := by
  have hcancel : invPolyMulOp P (polyMulOp P.poly g) = g :=
    congrArg (fun T : HardyPolydisk d →L[ℂ] HardyPolydisk d ↦ T g) (invPolyMulOp_comp_polyMulOp P)
  conv_lhs => rw [← hcancel]
  exact invPolyMulOp_mem_orthogonal_blaschkeSubspace_iff P (polyMulOp P.poly g)

/-- For every `P ∈ 𝒫_d`, the vector `1 / P` is orthogonal to `(P* / P) H²_d`. -/
theorem invPolyElem_mem_orthogonal_blaschkeSubspace {d : ℕ} (P : AdmissiblePoly d) :
    invPolyElem P ∈ (blaschkeSubspace P)ᗮ := by
  rw [invPolyElem_def, invPolyMulOp_mem_orthogonal_blaschkeSubspace_iff]
  intro j hj
  have hne : j ≠ 0 := fun h0 ↦ P.nonconst (le_antisymm (h0 ▸ hj) fun _ ↦ Nat.zero_le _)
  rw [HardyMultidisk.constVec_apply]
  split_ifs with h
  · exact absurd h hne
  · rfl

/-! ### Section 2: Corollary 1 — Malmquist–Takenaka orthonormal system -/

/-- The Malmquist–Takenaka system associated to a sequence `P : ℕ → AdmissiblePoly d`:
`φ_n = (ν(P_n) / P_n) · ∏_{j < n} (P_j* / P_j) ∈ H²_d`. -/
noncomputable def malmquistTakenakaSystem {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    HardyPolydisk d :=
  partialBlaschkeOp P n ((nu (P n) : ℂ) • invPolyElem (P n))

theorem malmquistTakenakaSystem_def {d : ℕ} (P : ℕ → AdmissiblePoly d) :
    malmquistTakenakaSystem P =
      fun n ↦ partialBlaschkeOp P n ((nu (P n) : ℂ) • invPolyElem (P n)) := by rfl

@[simp]
theorem malmquistTakenakaSystem_apply {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    malmquistTakenakaSystem P n =
      partialBlaschkeOp P n ((nu (P n) : ℂ) • invPolyElem (P n)) := by rfl

/-- Pointwise evaluation of the `n`-th Malmquist–Takenaka function on the polydisk `𝔻^d`. -/
theorem evalPolydisk_malmquistTakenakaSystem {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (malmquistTakenakaSystem P n) z =
      partialBlaschkeFun P n z * ((nu (P n) : ℂ) / MvPolynomial.eval z (P n).poly) := by
  rw [malmquistTakenakaSystem_apply, evalPolydisk_partialBlaschkeOp P n _ hz,
    evalPolydisk_smul, evalPolydisk_invPolyElem (P n) hz, div_eq_mul_inv]

/-- Each vector of `malmquistTakenakaSystem P` belongs to `B_n H²_d`. -/
theorem malmquistTakenakaSystem_mem_partialBlaschkeSubspace {d : ℕ}
    (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    malmquistTakenakaSystem P n ∈ partialBlaschkeSubspace P n :=
  (mem_partialBlaschkeSubspace_iff P n _).mpr ⟨(nu (P n) : ℂ) • invPolyElem (P n), rfl⟩

/-- Each vector of `malmquistTakenakaSystem P` is orthogonal to `B_{n+1} H²_d`. -/
theorem malmquistTakenakaSystem_mem_orthogonal_succ {d : ℕ}
    (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    malmquistTakenakaSystem P n ∈ (partialBlaschkeSubspace P (n + 1))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu
  rcases (mem_partialBlaschkeSubspace_iff P (n + 1) u).mp hu with ⟨g, rfl⟩
  rw [partialBlaschkeOp_succ, ContinuousLinearMap.comp_apply, malmquistTakenakaSystem_apply,
    inner_partialBlaschkeOp, inner_smul_right,
    (Submodule.mem_orthogonal _ _).mp (invPolyElem_mem_orthogonal_blaschkeSubspace (P n))
      _ (blaschkeMulOp_mem_blaschkeSubspace (P n) g), mul_zero]

/-- Corollary 1: for every sequence `P : ℕ → AdmissiblePoly d`, the Malmquist–Takenaka system
`((ν(P_n) / P_n) ∏_{j < n} (P_j* / P_j))_{n ≥ 0}` is an orthonormal system in `H²_d`. -/
theorem orthonormal_malmquistTakenakaSystem {d : ℕ} (P : ℕ → AdmissiblePoly d) :
    Orthonormal ℂ (malmquistTakenakaSystem P) := by
  refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
  · rw [malmquistTakenakaSystem_apply,
      (partialBlaschkeOp_isometry P n).norm_map_of_map_zero (map_zero _),
      norm_coe_nu_smul_invPolyElem]
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp
        (malmquistTakenakaSystem_mem_orthogonal_succ P m) _
        (partialBlaschkeSubspace_antitone P (Nat.succ_le_of_lt hlt)
          (malmquistTakenakaSystem_mem_partialBlaschkeSubspace P n)))
    · exact (Submodule.mem_orthogonal _ _).mp
        (malmquistTakenakaSystem_mem_orthogonal_succ P n) _
        (partialBlaschkeSubspace_antitone P (Nat.succ_le_of_lt hgt)
          (malmquistTakenakaSystem_mem_partialBlaschkeSubspace P m))

/-! ### Section 3: Infinite dimension and non-completeness for `d ≥ 2` -/

private theorem invPolyMulOp_injective {d : ℕ} (P : AdmissiblePoly d) :
    Function.Injective (invPolyMulOp P) := fun f g h ↦ by
  have h1 := congrArg (polyMulOp P.poly) h
  have hf : polyMulOp P.poly (invPolyMulOp P f) = f :=
    congrArg (fun T : HardyPolydisk d →L[ℂ] HardyPolydisk d ↦ T f) (polyMulOp_comp_invPolyMulOp P)
  have hg : polyMulOp P.poly (invPolyMulOp P g) = g :=
    congrArg (fun T : HardyPolydisk d →L[ℂ] HardyPolydisk d ↦ T g) (polyMulOp_comp_invPolyMulOp P)
  rwa [hf, hg] at h1

private theorem exists_pos_and_ne_coord {d : ℕ} (hd : 2 ≤ d) (P : AdmissiblePoly d) :
    ∃ i₀ i₁ : Fin d, polyMultiDeg P.poly i₀ ≠ 0 ∧ i₁ ≠ i₀ := by
  have hi₀ : ∃ i₀ : Fin d, polyMultiDeg P.poly i₀ ≠ 0 := by
    by_contra h; push Not at h; exact P.nonconst (Finsupp.ext h)
  obtain ⟨i₀, hdeg₀⟩ := hi₀
  by_cases h0 : i₀.val = 0
  · exact ⟨i₀, ⟨1, by omega⟩, hdeg₀, fun heq ↦ by
      have : (1 : ℕ) = i₀.val := congrArg Fin.val heq; omega⟩
  · exact ⟨i₀, ⟨0, by omega⟩, hdeg₀, fun heq ↦ by
      have : (0 : ℕ) = i₀.val := congrArg Fin.val heq; omega⟩

/-- For `d ≥ 2` and any `P ∈ 𝒫_d`, the orthogonal complement `((P*/P) H²_d)ᗮ` is
infinite-dimensional. -/
theorem not_finiteDimensional_orthogonal_blaschkeSubspace {d : ℕ} (hd : 2 ≤ d)
    (P : AdmissiblePoly d) :
    ¬ FiniteDimensional ℂ ((blaschkeSubspace P)ᗮ : Submodule ℂ (HardyPolydisk d)) := by
  intro hfin
  obtain ⟨i₀, i₁, hdeg₀, hne⟩ := exists_pos_and_ne_coord hd P
  let α : ℕ → (Fin d →₀ ℕ) := fun k ↦ Finsupp.single i₁ k
  have hα_inj : Function.Injective α := fun k l hkl ↦ by
    simpa [α] using congrFun (congrArg DFunLike.coe hkl) i₁
  have hnotle : ∀ k : ℕ, ¬ polyMultiDeg P.poly ≤ α k := fun k hle ↦ by
    have h0 : polyMultiDeg P.poly i₀ ≤ (Finsupp.single i₁ k) i₀ := hle i₀
    rw [Finsupp.single_eq_of_ne hne.symm] at h0; exact hdeg₀ (Nat.eq_zero_of_le_zero h0)
  let u : ℕ → HardyPolydisk d := fun k ↦ HardyMultidisk.monomialVec (Fin d) (α k) 1
  have hu_orth : Orthonormal ℂ u := ⟨fun k ↦ by simp [u, HardyMultidisk.norm_monomialVec],
    fun {k l} hkl ↦ by
      simp only [u, HardyMultidisk.inner_monomialVec_left]
      rw [HardyMultidisk.monomialVec_apply_ne (fun h ↦ hkl (hα_inj h)), inner_zero_right]⟩
  have hv_mem : ∀ k : ℕ, invPolyMulOp P (u k) ∈ (blaschkeSubspace P)ᗮ := fun k ↦ by
    rw [invPolyMulOp_mem_orthogonal_blaschkeSubspace_iff]
    intro j hj
    exact HardyMultidisk.monomialVec_apply_ne (fun heq ↦ by rw [heq] at hj; exact hnotle k hj) 1
  let w : ℕ → ((blaschkeSubspace P)ᗮ : Submodule ℂ (HardyPolydisk d)) :=
    fun k ↦ ⟨invPolyMulOp P (u k), hv_mem k⟩
  have hw_li : LinearIndependent ℂ w := LinearIndependent.of_comp ((blaschkeSubspace P)ᗮ).subtype
    (hu_orth.linearIndependent.map' (invPolyMulOp P).toLinearMap
      (LinearMap.ker_eq_bot.mpr (invPolyMulOp_injective P)))
  let N := Module.finrank ℂ ((blaschkeSubspace P)ᗮ : Submodule ℂ (HardyPolydisk d))
  have hcard := (hw_li.comp Fin.val Fin.val_injective (ι' := Fin (N + 1))).fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

/-- For `d ≥ 2`, every model step `B_n H²_d ⊖ B_{n+1} H²_d` is infinite-dimensional. -/
theorem not_finiteDimensional_partialBlaschkeStep {d : ℕ} (hd : 2 ≤ d)
    (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    ¬ FiniteDimensional ℂ
      ((partialBlaschkeSubspace P n ⊓ (partialBlaschkeSubspace P (n + 1))ᗮ :
        Submodule ℂ (HardyPolydisk d))) := by
  intro hfin
  let T : ((blaschkeSubspace (P n))ᗮ : Submodule ℂ (HardyPolydisk d)) →ₗ[ℂ]
      ((partialBlaschkeSubspace P n ⊓ (partialBlaschkeSubspace P (n + 1))ᗮ :
        Submodule ℂ (HardyPolydisk d))) :=
    { toFun := fun x ↦ ⟨partialBlaschkeOp P n x.1, by
        refine ⟨(mem_partialBlaschkeSubspace_iff P n _).mpr ⟨x.1, rfl⟩, ?_⟩
        change partialBlaschkeOp P n x.1 ∈ (partialBlaschkeSubspace P (n + 1))ᗮ
        rw [Submodule.mem_orthogonal]
        intro u hu
        rcases (mem_partialBlaschkeSubspace_iff P (n + 1) u).mp hu with ⟨g, rfl⟩
        rw [partialBlaschkeOp_succ, ContinuousLinearMap.comp_apply, inner_partialBlaschkeOp]
        exact (Submodule.mem_orthogonal _ _).mp x.2 _
          (blaschkeMulOp_mem_blaschkeSubspace (P n) g)⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
  have hT_inj : Function.Injective T := fun x y hxy ↦
    Subtype.ext ((partialBlaschkeOp_isometry P n).injective (congrArg Subtype.val hxy))
  exact not_finiteDimensional_orthogonal_blaschkeSubspace hd (P n)
    (Module.Finite.of_injective T hT_inj)

/-- For `d ≥ 2` and any sequence `P : ℕ → AdmissiblePoly d`, there is a nonzero vector in `H²_d`
orthogonal to every member of `malmquistTakenakaSystem P`. -/
theorem exists_nonzero_orthogonal_malmquistTakenakaSystem {d : ℕ} (hd : 2 ≤ d)
    (P : ℕ → AdmissiblePoly d) :
    ∃ v : HardyPolydisk d, v ≠ 0 ∧ ∀ n : ℕ, ⟪v, malmquistTakenakaSystem P n⟫_ℂ = 0 := by
  obtain ⟨i₀, i₁, hdeg₀, hne⟩ := exists_pos_and_ne_coord hd (P 0)
  let u₀ : HardyPolydisk d := invPolyElem (P 0)
  let α₁ : Fin d →₀ ℕ := Finsupp.single i₁ 1
  let u₁ : HardyPolydisk d := invPolyMulOp (P 0) (HardyMultidisk.monomialVec (Fin d) α₁ 1)
  have hu₁_mem : u₁ ∈ (blaschkeSubspace (P 0))ᗮ := by
    rw [invPolyMulOp_mem_orthogonal_blaschkeSubspace_iff]
    intro j hj
    refine HardyMultidisk.monomialVec_apply_ne (fun heq ↦ ?_) 1
    have h0 : polyMultiDeg (P 0).poly i₀ ≤ (Finsupp.single i₁ 1) i₀ := by
      have h := hj i₀; rwa [heq] at h
    rw [Finsupp.single_eq_of_ne hne.symm] at h0
    exact hdeg₀ (Nat.eq_zero_of_le_zero h0)
  let c : ℂ := ⟪u₀, u₁⟫_ℂ / ⟪u₀, u₀⟫_ℂ
  let v : HardyPolydisk d := u₁ - c • u₀
  have hv_mem : v ∈ (blaschkeSubspace (P 0))ᗮ := Submodule.sub_mem _ hu₁_mem
    (Submodule.smul_mem _ c (invPolyElem_mem_orthogonal_blaschkeSubspace (P 0)))
  have hinner_u₀_v : ⟪u₀, v⟫_ℂ = 0 := by
    have hself : ⟪u₀, u₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr (invPolyElem_ne_zero (P 0))
    simp only [v, c, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hself, sub_self]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hmul := congrArg (polyMulOp (P 0).poly) (sub_eq_zero.mp hv0)
    have hcancel1 : polyMulOp (P 0).poly u₁ = HardyMultidisk.monomialVec (Fin d) α₁ 1 :=
      congrArg (fun T : HardyPolydisk d →L[ℂ] HardyPolydisk d ↦ T _)
        (polyMulOp_comp_invPolyMulOp (P 0))
    have hcancel0 : polyMulOp (P 0).poly u₀ = HardyMultidisk.constVec (Fin d) 1 := by
      rw [show u₀ = invPolyMulOp (P 0) (HardyMultidisk.constVec (Fin d) 1) from
        invPolyElem_def (P 0)]
      exact congrArg (fun T : HardyPolydisk d →L[ℂ] HardyPolydisk d ↦ T _)
        (polyMulOp_comp_invPolyMulOp (P 0))
    rw [hcancel1, map_smul, hcancel0] at hmul
    have hcoeff := congrArg (fun x : HardyPolydisk d ↦ x α₁) hmul
    have hα₁_ne : α₁ ≠ 0 := fun h0 ↦ by
      have := congrFun (congrArg DFunLike.coe h0) i₁; simp [α₁] at this
    rw [HardyMultidisk.monomialVec_apply_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      HardyMultidisk.constVec_apply] at hcoeff
    split_ifs at hcoeff with h
    · exact absurd h hα₁_ne
    · rw [mul_zero] at hcoeff; exact one_ne_zero hcoeff
  refine ⟨v, hv_ne, fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [malmquistTakenakaSystem_apply, partialBlaschkeOp_zero, ContinuousLinearMap.id_apply,
      inner_smul_right, inner_eq_zero_symm.mp hinner_u₀_v, mul_zero]
  | succ k =>
    have hmem1 : malmquistTakenakaSystem P (k + 1) ∈ partialBlaschkeSubspace P 1 :=
      partialBlaschkeSubspace_antitone P (Nat.succ_le_succ (Nat.zero_le k))
        (malmquistTakenakaSystem_mem_partialBlaschkeSubspace P (k + 1))
    rcases (mem_partialBlaschkeSubspace_iff P 1 _).mp hmem1 with ⟨g, hg⟩
    rw [partialBlaschkeOp_succ, partialBlaschkeOp_zero, ContinuousLinearMap.id_comp] at hg
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hv_mem _
      ((mem_blaschkeSubspace_iff (P 0) _).mpr ⟨g, hg⟩))

/-- For `d ≥ 2`, the Malmquist–Takenaka system is never complete in `H²_d`, regardless of whether
the infinite Blaschke product diverges. -/
theorem not_dense_span_malmquistTakenakaSystem {d : ℕ} (hd : 2 ≤ d)
    (P : ℕ → AdmissiblePoly d) :
    (Submodule.span ℂ (Set.range (malmquistTakenakaSystem P))).topologicalClosure ≠ ⊤ := by
  intro htop
  obtain ⟨v, hv_ne, hv_orth⟩ := exists_nonzero_orthogonal_malmquistTakenakaSystem hd P
  let S : Submodule ℂ (HardyPolydisk d) :=
    Submodule.span ℂ (Set.range (malmquistTakenakaSystem P))
  have hv_S : v ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨n, rfl⟩; exact inner_eq_zero_symm.mp (hv_orth n)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hle : S.topologicalClosure ≤ Sᗮᗮ :=
    Submodule.topologicalClosure_minimal S (Submodule.le_orthogonal_orthogonal S)
      (Submodule.isClosed_orthogonal Sᗮ)
  have hv_cl : v ∈ S.topologicalClosure := by rw [htop]; trivial
  exact hv_ne (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp (hle hv_cl) v hv_S))

/-! ### Section 4: Explicit admissible product polynomial `∏_i (2 - z_i)` -/

private theorem degreeOf_prodTwoSubX_poly {d : ℕ} (i : Fin d) :
    (∏ j : Fin d, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j)).degreeOf i = 1 := by
  let P : MvPolynomial (Fin d) ℂ := ∏ j : Fin d, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j)
  have hle : P.degreeOf i ≤ 1 := by
    have hsub : ∀ s : Finset (Fin d),
        (∏ j ∈ s, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j)).degreeOf i ≤
          ∑ j ∈ s, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j).degreeOf i := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add_left ih _)
    have hterm : ∀ j : Fin d,
        (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j).degreeOf i ≤ if j = i then 1 else 0 := by
      intro j
      have hneg := MvPolynomial.degreeOf_mul_le i (MvPolynomial.C (-1 : ℂ)) (MvPolynomial.X j)
      rw [MvPolynomial.degreeOf_C, zero_add] at hneg
      have h1 : (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j).degreeOf i ≤
          (MvPolynomial.X j : MvPolynomial (Fin d) ℂ).degreeOf i := by
        rw [sub_eq_add_neg]
        refine (MvPolynomial.degreeOf_add_le i _ _).trans ?_
        rw [MvPolynomial.degreeOf_C, max_eq_right (Nat.zero_le _)]; simpa using hneg
      rw [MvPolynomial.degreeOf_X] at h1; simpa [eq_comm] using h1
    exact (hsub Finset.univ).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans (by simp))
  have hge : 1 ≤ P.degreeOf i := by
    by_contra hlt
    have h0 : P.degreeOf i = 0 := by omega
    have heval : ∀ c : ℂ, MvPolynomial.eval (Function.update (0 : Fin d → ℂ) i c) P =
        (2 - c) * ∏ j ∈ Finset.univ.erase i, (2 : ℂ) := fun c ↦ by
      simp only [P, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Pi.zero_apply, sub_zero])
    have heval_eq : MvPolynomial.eval (Function.update (0 : Fin d → ℂ) i 0) P =
        MvPolynomial.eval (Function.update (0 : Fin d → ℂ) i 1) P := by
      rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun m hm ↦ congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
      by_cases hji : j = i
      · subst hji
        have hmi : m j = 0 := Nat.eq_zero_of_le_zero
          ((MvPolynomial.le_degreeOf_of_mem_support j hm).trans_eq h0)
        simp [hmi]
      · simp [hji]
    rw [heval 0, heval 1] at heval_eq
    have h21 : (2 : ℂ) - 0 = 2 - 1 := mul_right_cancel₀
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ two_ne_zero) heval_eq
    norm_num at h21
  exact le_antisymm hle hge

private theorem recipPoly_prodTwoSubX_poly (d : ℕ) :
    recipPoly (∏ j : Fin d, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j)) =
      ∏ j : Fin d, (MvPolynomial.C (2 : ℂ) * MvPolynomial.X j - 1) := by
  apply MvPolynomial.funext_set (s := fun _ : Fin d ↦ {c : ℂ | c ≠ 0})
    (fun _ ↦ (Set.finite_singleton (0 : ℂ)).infinite_compl)
  intro z hz
  have hz_ne : ∀ i, z i ≠ 0 := fun i ↦ hz i (Set.mem_univ i)
  rw [recipPoly_eval_of_ne_zero _ hz_ne]
  have hconj : conjPoly (∏ j : Fin d, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j)) =
      ∏ j : Fin d, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j) := by
    have hmap : MvPolynomial.map (starRingEnd ℂ)
          (∏ j : Fin d, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j)) =
        ∏ j : Fin d, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp [map_ofNat]
    exact MvPolynomial.ext _ _ fun m ↦ by
      rw [conjPoly_coeff, ← MvPolynomial.coeff_map (starRingEnd ℂ), hmap]
  rw [hconj]
  simp only [polyMultiDeg_apply, degreeOf_prodTwoSubX_poly, pow_one, map_prod, map_sub, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, map_one, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_sub, mul_inv_cancel₀ (hz_ne i), mul_comm]

private theorem isRelPrime_prodTwoSubX_poly (d : ℕ) :
    IsRelPrime (∏ j : Fin d, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j))
      (∏ j : Fin d, (MvPolynomial.C (2 : ℂ) * MvPolynomial.X j - 1)) := by
  let P : MvPolynomial (Fin d) ℂ := ∏ j : Fin d, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X j)
  let Q : MvPolynomial (Fin d) ℂ := ∏ j : Fin d, (MvPolynomial.C (2 : ℂ) * MvPolynomial.X j - 1)
  intro r hrP hrQ
  let U : Set ℂ := {c : ℂ | c ≠ 2 ∧ 2 * c ≠ 1}
  have hU_inf : U.Infinite :=
    ((Set.toFinite ({(2 : ℂ), (2 : ℂ)⁻¹} : Set ℂ)).infinite_compl).mono fun c hc ↦ by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
      refine ⟨hc.1, fun h2c ↦ hc.2 ?_⟩
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      field_simp [h2] at h2c ⊢; linear_combination h2c
  have h0U : (0 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hstep : ∀ (w : Fin d → ℂ) (i : Fin d), (∀ j, w j ∈ U) →
      MvPolynomial.eval w r = MvPolynomial.eval (Function.update w i 0) r := by
    intro w i hw
    let φ : MvPolynomial (Fin d) ℂ →+* Polynomial ℂ :=
      (MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (w j)) i Polynomial.X)).toRingHom
    have hφ_eval : ∀ (p : MvPolynomial (Fin d) ℂ) (t : ℂ),
        (φ p).eval t = MvPolynomial.eval (Function.update w i t) p := fun p t ↦ by
      have hhom : (Polynomial.evalRingHom t).comp φ =
          MvPolynomial.eval (Function.update w i t) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro j; by_cases hji : j = i <;> simp [φ, hji]
      exact congrArg (fun f ↦ f p) hhom
    have hφP : φ P = Polynomial.C (∏ j ∈ Finset.univ.erase i, (2 - w j)) *
        (Polynomial.C 2 - Polynomial.X) := by
      simp only [φ, P, map_prod, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        Polynomial.smul_eq_C_mul, mul_one]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm,
        Function.update_self]
      exact congrArg (· * _) (Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    have hφQ : φ Q = Polynomial.C (∏ j ∈ Finset.univ.erase i, (2 * w j - 1)) *
        (Polynomial.C 2 * Polynomial.X - 1) := by
      simp only [φ, Q, map_prod, map_sub, map_mul, map_one, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm,
        Function.update_self]
      exact congrArg (· * _) (Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    have hdvd1 : φ r ∣ Polynomial.C 2 - Polynomial.X :=
      (((IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        sub_ne_zero.mpr (hw j).1.symm)).map Polynomial.C).dvd_mul_left).mp (hφP ▸ map_dvd φ hrP)
    have hdvd2 : φ r ∣ Polynomial.C 2 * Polynomial.X - 1 :=
      (((IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        sub_ne_zero.mpr (hw j).2)).map Polynomial.C).dvd_mul_left).mp (hφQ ▸ map_dvd φ hrQ)
    have hbez : (Polynomial.C (2 : ℂ)) * (Polynomial.C 2 - Polynomial.X) +
        (Polynomial.C 2 * Polynomial.X - 1) = Polynomial.C (3 : ℂ) := by
      change 2 * (2 - Polynomial.X) + (2 * Polynomial.X - 1) = 3; ring
    have hunit_r : IsUnit (φ r) := isUnit_of_dvd_unit
      (hbez ▸ dvd_add (dvd_mul_of_dvd_right hdvd1 _) hdvd2)
      ((IsUnit.mk0 (3 : ℂ) (by norm_num)).map Polynomial.C)
    have hC_r : φ r = Polynomial.C ((φ r).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hunit_r)
    conv_lhs => rw [← Function.update_eq_self i w, ← hφ_eval r (w i)]
    rw [← hφ_eval r 0, hC_r, Polynomial.eval_C, Polynomial.eval_C]
  have hall : ∀ w ∈ Set.pi Set.univ (fun _ : Fin d ↦ U),
      MvPolynomial.eval w r = MvPolynomial.eval w (MvPolynomial.C (MvPolynomial.eval 0 r)) := by
    intro w hw; rw [MvPolynomial.eval_C]
    suffices hrec : ∀ k : ℕ, k ≤ d →
        MvPolynomial.eval w r =
          MvPolynomial.eval (fun j : Fin d ↦ if j.val < k then 0 else w j) r by
      have hzero : (fun j : Fin d ↦ if j.val < d then (0 : ℂ) else w j) = 0 := by
        ext j; simp [j.isLt]
      simpa [hzero] using hrec d le_rfl
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      let w_k : Fin d → ℂ := fun j : Fin d ↦ if j.val < k then 0 else w j
      have hwk_U : ∀ j, w_k j ∈ U := fun j ↦ by
        dsimp only [w_k]; split_ifs; exacts [h0U, hw j (Set.mem_univ j)]
      have hupd : Function.update w_k ⟨k, hk⟩ 0 =
          fun j : Fin d ↦ if j.val < k + 1 then 0 else w j := by
        ext j; by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp
        · rw [Function.update_of_ne hjk]
          have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
          dsimp only [w_k]
          by_cases hlt : j.val < k <;> simp [hlt, show j.val < k + 1 ↔ j.val < k by omega]
      rw [ih (Nat.le_of_succ_le hk), hstep w_k ⟨k, hk⟩ hwk_U, hupd]
  have hr_eq : r = MvPolynomial.C (MvPolynomial.eval 0 r) :=
    MvPolynomial.funext_set (s := fun _ : Fin d ↦ U) (fun _ ↦ hU_inf) hall
  have hr0_ne : MvPolynomial.eval 0 r ≠ 0 := fun h0 ↦ by
    rcases hrP with ⟨u, hu⟩
    have hP0 : MvPolynomial.eval 0 P = 0 := by dsimp only [P]; rw [hu, map_mul, h0, zero_mul]
    simp only [P, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply,
      sub_zero] at hP0
    exact (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ two_ne_zero) hP0
  rw [hr_eq]; exact (IsUnit.mk0 _ hr0_ne).map MvPolynomial.C

/-- Concrete admissible product polynomial `P(z) = ∏_{i < d} (2 - z_i) ∈ 𝒫_d` of multidegree
`(1, ..., 1)` for every `d > 0`. -/
noncomputable def prodTwoSubX (d : ℕ) (hd : 0 < d) : AdmissiblePoly d where
  poly := ∏ i : Fin d, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X i)
  nonconst := fun h0 ↦ by
    have h := congrFun (congrArg DFunLike.coe h0) ⟨0, hd⟩
    simp only [polyMultiDeg_apply, degreeOf_prodTwoSubX_poly, Finsupp.coe_zero,
      Pi.zero_apply] at h
    exact one_ne_zero h
  no_zero_polydisk := fun z hz ↦ by
    simp only [map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
    have hlt := (mem_polydiskSet_iff.mp hz) i
    rw [(sub_eq_zero.mp h0).symm] at hlt; norm_num at hlt
  no_zero_boundary := fun z hz ↦ by
    simp only [map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
    have heq := (mem_distinguishedBoundary_iff.mp hz) i
    rw [(sub_eq_zero.mp h0).symm] at heq; norm_num at heq
  relPrime_recip := by
    rw [recipPoly_prodTwoSubX_poly d]; exact isRelPrime_prodTwoSubX_poly d

theorem prodTwoSubX_poly (d : ℕ) (hd : 0 < d) :
    (prodTwoSubX d hd).poly = ∏ i : Fin d, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X i) := by
  rw [prodTwoSubX]

theorem polyMultiDeg_prodTwoSubX (d : ℕ) (hd : 0 < d) (i : Fin d) :
    polyMultiDeg (prodTwoSubX d hd).poly i = 1 := by
  rw [polyMultiDeg_apply, prodTwoSubX_poly]; exact degreeOf_prodTwoSubX_poly i

/-- Non-vacuity witness for `d ≥ 2`: there exists a sequence `P : ℕ → AdmissiblePoly d` whose
Blaschke product diverges (`¬ Summable (fun n ↦ 1 - ‖α(P_n)‖)`) yet whose Malmquist–Takenaka
system is not complete in `H²_d`. -/
theorem exists_admissiblePoly_seq_noncomplete (d : ℕ) (hd : 2 ≤ d) :
    ∃ P : ℕ → AdmissiblePoly d,
      (¬ Summable fun n ↦ 1 - ‖alpha (P n)‖) ∧
      (Submodule.span ℂ (Set.range (malmquistTakenakaSystem P))).topologicalClosure ≠ ⊤ := by
  let P₀ : AdmissiblePoly d := prodTwoSubX d (by omega)
  refine ⟨fun _ ↦ P₀, fun hsum ↦ ?_, not_dense_span_malmquistTakenakaSystem hd (fun _ ↦ P₀)⟩
  have heq : 1 - ‖alpha P₀‖ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero
  linarith [norm_alpha_lt_one P₀]

/-! ### Section 5: Multidegree `(1, ..., 1)` characterization and `d = 3` counterexample -/

/-- General `d` Fourier-coefficient characterization of `((P*/P) H²_d)ᗮ` when
`d° P = (1, ..., 1)`: every all-positive coefficient of `P · g` vanishes. -/
theorem mem_orthogonal_blaschkeSubspace_of_multiDeg_one_iff_coeff {d : ℕ}
    (P : AdmissiblePoly d) (hdeg : ∀ i : Fin d, polyMultiDeg P.poly i = 1)
    (g : HardyPolydisk d) :
    g ∈ (blaschkeSubspace P)ᗮ ↔
      ∀ α : Fin d →₀ ℕ, (∀ i, 1 ≤ α i) → (polyMulOp P.poly g) α = 0 := by
  rw [mem_orthogonal_blaschkeSubspace_iff]
  refine forall_congr' fun α ↦ ?_
  have hiff : polyMultiDeg P.poly ≤ α ↔ ∀ i, 1 ≤ α i :=
    ⟨fun h i ↦ by simpa [hdeg i] using h i, fun h i ↦ by simpa [hdeg i] using h i⟩
  rw [hiff]

/-- General `d` characterization of `((P*/P) H²_d)ᗮ` when `d° P = (1, ..., 1)`:
`g ∈ ((P*/P) H²_d)ᗮ` iff `g = (∑_{j < d} f_j) / P` where each `f_j ∈ H²_d` is independent of
the `j`-th variable (`α j ≠ 0 → f_j α = 0`). -/
theorem mem_orthogonal_blaschkeSubspace_of_multiDeg_one_iff {d : ℕ}
    (P : AdmissiblePoly d) (hdeg : ∀ i : Fin d, polyMultiDeg P.poly i = 1)
    (g : HardyPolydisk d) :
    g ∈ (blaschkeSubspace P)ᗮ ↔
      ∃ f : Fin d → HardyPolydisk d,
        (∀ j α, α j ≠ 0 → f j α = 0) ∧ g = invPolyMulOp P (∑ j : Fin d, f j) := by
  classical
  constructor
  · intro hg
    have hcoeff := (mem_orthogonal_blaschkeSubspace_of_multiDeg_one_iff_coeff P hdeg g).mp hg
    let h : HardyPolydisk d := polyMulOp P.poly g
    have hmem : ∀ j : Fin d,
        Memℓp (fun α : Fin d →₀ ℕ ↦
          if α j = 0 ∧ ∀ k : Fin d, k < j → α k ≠ 0 then h α else 0) 2 := fun j ↦ by
      refine memℓp_gen ?_
      have hsh : Summable fun α : Fin d →₀ ℕ ↦ ‖h α‖ ^ (2 : ℝ) := by
        simpa using (lp.memℓp h).summable (by norm_num)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun α ↦ ?_) hsh
      split_ifs; · exact le_rfl
      · rw [norm_zero, Real.zero_rpow (by norm_num)]; positivity
    let f : Fin d → HardyPolydisk d := fun j ↦
      ⟨fun α ↦ if α j = 0 ∧ ∀ k : Fin d, k < j → α k ≠ 0 then h α else 0, hmem j⟩
    refine ⟨f, fun j α hne ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hne, ?_⟩
    have hsum_eq : ∑ j : Fin d, f j = h := by
      ext α; rw [lp_finset_sum_apply]
      by_cases hall : ∀ i : Fin d, 1 ≤ α i
      · rw [hcoeff α hall]
        refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hc ↦ by
          have := hall j; omega
      · push Not at hall
        have hne_set : (Finset.univ.filter fun j : Fin d ↦ α j = 0).Nonempty := by
          obtain ⟨i, hi⟩ := hall
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
        let j₀ : Fin d := (Finset.univ.filter fun j : Fin d ↦ α j = 0).min' hne_set
        have hj₀_zero : α j₀ = 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne_set)).2
        have hj₀_min : ∀ k : Fin d, k < j₀ → α k ≠ 0 := fun k hk hkz ↦
          not_lt_of_ge (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkz⟩)) hk
        rw [Finset.sum_eq_single j₀]
        · exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hj₀_zero, hj₀_min⟩ hnot
        · intro j _ hjne
          refine ite_eq_right_iff.mpr fun hc ↦ ?_
          rcases lt_or_gt_of_ne hjne with hlt | hgt
          · exact absurd hc.1 (hj₀_min j hlt)
          · exact absurd hj₀_zero (hc.2 j₀ hgt)
        · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    rw [hsum_eq]
    exact (congrArg (fun T : HardyPolydisk d →L[ℂ] HardyPolydisk d ↦ T g)
      (invPolyMulOp_comp_polyMulOp P)).symm
  · rintro ⟨f, hf, rfl⟩
    rw [invPolyMulOp_mem_orthogonal_blaschkeSubspace_iff]
    intro α hα; rw [lp_finset_sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ hf j α ?_
    have hj := hα j; rw [hdeg j] at hj; omega

private noncomputable def coordMultiIndex {d : ℕ} (j : Fin d) (β : Fin 1 →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.single j (β 0)

private theorem coordMultiIndex_injective {d : ℕ} (j : Fin d) :
    Function.Injective (coordMultiIndex j) := fun β₁ β₂ h ↦ by
  ext; simpa [coordMultiIndex] using congrFun (congrArg DFunLike.coe h) j

private theorem mem_range_coordMultiIndex_iff {d : ℕ} (j : Fin d) (α : Fin d →₀ ℕ) :
    α ∈ Set.range (coordMultiIndex j) ↔ ∀ i : Fin d, i ≠ j → α i = 0 := by
  refine ⟨fun ⟨β, hβ⟩ i hij ↦ hβ ▸ Finsupp.single_eq_of_ne hij, fun h ↦ ?_⟩
  refine ⟨Finsupp.single (0 : Fin 1) (α j), ?_⟩
  ext i; by_cases hij : i = j
  · subst hij; simp [coordMultiIndex]
  · simp only [coordMultiIndex, Finsupp.single_eq_same]; rw [Finsupp.single_eq_of_ne hij, h i hij]

private theorem memℓp_extend_coord {d : ℕ} (j : Fin d) (f : HardyPolydisk 1) :
    Memℓp (Function.extend (coordMultiIndex j) (fun β ↦ f β) (fun _ ↦ 0)) 2 := by
  have hsf : Summable fun β : Fin 1 →₀ ℕ ↦ ‖f β‖ ^ (2 : ℝ) := by
    simpa using (lp.memℓp f).summable (by norm_num)
  have hext : Summable fun α : Fin d →₀ ℕ ↦
      ‖Function.extend (coordMultiIndex j) (fun β ↦ f β) (fun _ ↦ 0) α‖ ^ (2 : ℝ) := by
    refine (Function.Injective.summable_iff (coordMultiIndex_injective j) (fun α hα ↦ by
      rw [Function.extend_apply' _ _ _ hα]; simp)).mp (hsf.congr fun β ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Function.Injective.extend_apply (coordMultiIndex_injective j)]
  exact memℓp_gen (by simpa using hext)

/-- Canonical isometric embedding of `H²_1` into `H²_d` as functions depending only on the
`j`-th variable `z_j`: `(embedCoord j f)(z_0, ..., z_{d-1}) = f(z_j)`. -/
noncomputable def embedCoord {d : ℕ} (j : Fin d) :
    HardyPolydisk 1 →ₗᵢ[ℂ] HardyPolydisk d where
  toFun f := ⟨Function.extend (coordMultiIndex j) (fun β ↦ f β) (fun _ ↦ 0),
    memℓp_extend_coord j f⟩
  map_add' f g := by
    ext α
    change Function.extend (coordMultiIndex j) (fun β ↦ (f + g) β) (fun _ ↦ 0) α =
      Function.extend (coordMultiIndex j) (fun β ↦ f β) (fun _ ↦ 0) α +
        Function.extend (coordMultiIndex j) (fun β ↦ g β) (fun _ ↦ 0) α
    by_cases h : ∃ β, coordMultiIndex j β = α
    · rcases h with ⟨β, rfl⟩; simp [Function.Injective.extend_apply (coordMultiIndex_injective j)]
    · simp [Function.extend_apply' _ _ _ h]
  map_smul' c f := by
    ext α
    change Function.extend (coordMultiIndex j) (fun β ↦ (c • f) β) (fun _ ↦ 0) α =
      c * Function.extend (coordMultiIndex j) (fun β ↦ f β) (fun _ ↦ 0) α
    by_cases h : ∃ β, coordMultiIndex j β = α
    · rcases h with ⟨β, rfl⟩; simp [Function.Injective.extend_apply (coordMultiIndex_injective j)]
    · simp [Function.extend_apply' _ _ _ h]
  norm_map' f := by
    let u : HardyPolydisk d := ⟨_, memℓp_extend_coord j f⟩
    change ‖u‖ = ‖f‖
    have hf2 : ∑' β : Fin 1 →₀ ℕ, ‖f β‖ ^ 2 = ‖f‖ ^ 2 := by
      simpa using (lp.hasSum_norm (p := 2) (by norm_num) f).tsum_eq
    have hu2 : ∑' α : Fin d →₀ ℕ, ‖u α‖ ^ 2 = ‖u‖ ^ 2 := by
      simpa using (lp.hasSum_norm (p := 2) (by norm_num) u).tsum_eq
    refine (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg f)).mp ?_
    rw [← hu2, ← hf2]
    have hfn : (fun α : Fin d →₀ ℕ ↦ ‖u α‖ ^ 2) =
        Function.extend (coordMultiIndex j) (fun β ↦ ‖f β‖ ^ 2) (fun _ ↦ (0 : ℝ)) := by
      ext α; by_cases h : ∃ β, coordMultiIndex j β = α
      · rcases h with ⟨β, rfl⟩
        change ‖Function.extend (coordMultiIndex j) (fun γ ↦ f γ) (fun _ ↦ 0)
          (coordMultiIndex j β)‖ ^ 2 = _
        rw [Function.Injective.extend_apply (coordMultiIndex_injective j),
          Function.Injective.extend_apply (coordMultiIndex_injective j)]
      · have hu0 : u α = 0 := by
          change Function.extend (coordMultiIndex j) (fun β ↦ f β) (fun _ ↦ 0) α = 0
          exact Function.extend_apply' _ _ _ h
        rw [Function.extend_apply' _ _ _ h]; simp [hu0]
    rw [hfn]; exact tsum_extend_zero (coordMultiIndex_injective j) (fun β ↦ ‖f β‖ ^ 2)

@[simp]
theorem embedCoord_apply_single {d : ℕ} (j : Fin d) (f : HardyPolydisk 1) (k : ℕ) :
    embedCoord j f (Finsupp.single j k) = f (Finsupp.single (0 : Fin 1) k) := by
  rw [show Finsupp.single j k = coordMultiIndex j (Finsupp.single (0 : Fin 1) k) by
    simp [coordMultiIndex]]
  change Function.extend (coordMultiIndex j) (fun β ↦ f β) (fun _ ↦ 0)
    (coordMultiIndex j (Finsupp.single (0 : Fin 1) k)) = f (Finsupp.single (0 : Fin 1) k)
  exact Function.Injective.extend_apply (coordMultiIndex_injective j) _ _ _

theorem embedCoord_apply_of_ne_zero {d : ℕ} (j : Fin d) (f : HardyPolydisk 1)
    {α : Fin d →₀ ℕ} {i : Fin d} (hij : i ≠ j) (hi : α i ≠ 0) :
    embedCoord j f α = 0 := by
  change Function.extend (coordMultiIndex j) (fun β ↦ f β) (fun _ ↦ 0) α = 0
  exact Function.extend_apply' _ _ _ fun h ↦ hi ((mem_range_coordMultiIndex_iff j α).mp h i hij)

/-- Pointwise evaluation of `embedCoord j f` on `𝔻^d` equals `f(z_j)`. -/
theorem evalPolydisk_embedCoord {d : ℕ} (j : Fin d) (f : HardyPolydisk 1)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (embedCoord j f) z = evalPolydisk f (fun _ : Fin 1 ↦ z j) := by
  have hz1 : (fun _ : Fin 1 ↦ z j) ∈ polydiskSet 1 :=
    mem_polydiskSet_iff.mpr fun _ ↦ (mem_polydiskSet_iff.mp hz) j
  rw [evalPolydisk_eq_tsum _ hz, evalPolydisk_eq_tsum _ hz1]
  have hfn : (fun α : Fin d →₀ ℕ ↦ (∏ i : Fin d, z i ^ α i) * embedCoord j f α) =
      Function.extend (coordMultiIndex j)
        (fun β : Fin 1 →₀ ℕ ↦ (∏ i : Fin 1, z j ^ β i) * f β) (fun _ ↦ 0) := by
    ext α; by_cases h : ∃ β, coordMultiIndex j β = α
    · rcases h with ⟨β, rfl⟩
      rw [Function.Injective.extend_apply (coordMultiIndex_injective j)]
      have hcoef : embedCoord j f (coordMultiIndex j β) = f β := by
        change Function.extend (coordMultiIndex j) (fun γ ↦ f γ) (fun _ ↦ 0) _ = f β
        exact Function.Injective.extend_apply (coordMultiIndex_injective j) _ _ β
      rw [hcoef]; congr 1
      rw [Finset.prod_eq_single j]
      · simp [coordMultiIndex]
      · intro i _ hij; simp only [coordMultiIndex]; rw [Finsupp.single_eq_of_ne hij, pow_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · rw [Function.extend_apply' _ _ _ h]
      have h0 : embedCoord j f α = 0 := by
        change Function.extend (coordMultiIndex j) (fun β ↦ f β) (fun _ ↦ 0) α = 0
        exact Function.extend_apply' _ _ _ h
      rw [h0, mul_zero]
  rw [hfn]; exact tsum_extend_zero (coordMultiIndex_injective j) _

private noncomputable def extractCoord {d : ℕ} (j : Fin d) (h : HardyPolydisk d) :
    HardyPolydisk 1 :=
  ⟨fun β ↦ h (coordMultiIndex j β), by
    refine memℓp_gen ?_
    have hsh : Summable fun α : Fin d →₀ ℕ ↦ ‖h α‖ ^ (2 : ℝ) := by
      simpa using (lp.memℓp h).summable (by norm_num)
    simpa [Function.comp_def] using hsh.comp_injective (coordMultiIndex_injective j)⟩

/-- Special case `d = 2` of the degree-`(1, 1)` characterization: `((P*/P) H²_2)ᗮ` consists
precisely of functions of the form `(f₀(z₀) + f₁(z₁)) / P(z₀, z₁)` with `f₀, f₁ ∈ H²_1`. -/
theorem mem_orthogonal_blaschkeSubspace_deg_one_d2_iff
    (P : AdmissiblePoly 2) (hdeg : ∀ i : Fin 2, polyMultiDeg P.poly i = 1)
    (g : HardyPolydisk 2) :
    g ∈ (blaschkeSubspace P)ᗮ ↔
      ∃ f₀ f₁ : HardyPolydisk 1,
        g = invPolyMulOp P (embedCoord (0 : Fin 2) f₀ + embedCoord (1 : Fin 2) f₁) := by
  constructor
  · intro hg
    obtain ⟨h, hh, rfl⟩ :=
      (mem_orthogonal_blaschkeSubspace_of_multiDeg_one_iff P hdeg g).mp hg
    refine ⟨extractCoord (0 : Fin 2) (h 1), extractCoord (1 : Fin 2) (h 0), ?_⟩
    congr 1; rw [Fin.sum_univ_two, add_comm]; congr 1
    · ext α; by_cases hα1 : α 1 = 0
      · have hαeq : α = Finsupp.single (0 : Fin 2) (α 0) := by
          ext i; fin_cases i <;> simp [hα1]
        rw [hαeq, embedCoord_apply_single]; simp [extractCoord, coordMultiIndex]
      · rw [hh 1 α hα1, embedCoord_apply_of_ne_zero (0 : Fin 2) _ (by decide) hα1]
    · ext α; by_cases hα0 : α 0 = 0
      · have hαeq : α = Finsupp.single (1 : Fin 2) (α 1) := by
          ext i; fin_cases i <;> simp [hα0]
        rw [hαeq, embedCoord_apply_single]; simp [extractCoord, coordMultiIndex]
      · rw [hh 0 α hα0, embedCoord_apply_of_ne_zero (1 : Fin 2) _ (by decide) hα0]
  · rintro ⟨f₀, f₁, rfl⟩
    rw [invPolyMulOp_mem_orthogonal_blaschkeSubspace_iff]
    intro α hα
    have hα0 : α 0 ≠ 0 := by have := hα 0; rw [hdeg 0] at this; omega
    have hα1 : α 1 ≠ 0 := by have := hα 1; rw [hdeg 1] at this; omega
    rw [lp.coeFn_add, Pi.add_apply,
      embedCoord_apply_of_ne_zero (0 : Fin 2) f₀ (by decide) hα1,
      embedCoord_apply_of_ne_zero (1 : Fin 2) f₁ (by decide) hα0, add_zero]

/-- Counterexample in `d = 3`: for `P(z) = (2 - z₀)(2 - z₁)(2 - z₂)` of multidegree `(1, 1, 1)`,
the function `g(z) = z₀ z₁ / P(z)` belongs to `((P*/P) H²_3)ᗮ`, yet cannot be expressed as a sum
`(f₀(z₀) + f₁(z₁) + f₂(z₂)) / P(z)` of single-variable Hardy functions. -/
theorem deg_one_single_var_sum_counterexample_d3 :
    ∃ (P : AdmissiblePoly 3) (g : HardyPolydisk 3),
      P.poly = ∏ i : Fin 3, (MvPolynomial.C (2 : ℂ) - MvPolynomial.X i) ∧
      (∀ i : Fin 3, polyMultiDeg P.poly i = 1) ∧
      g ∈ (blaschkeSubspace P)ᗮ ∧
      polyMulOp P.poly g =
        HardyMultidisk.monomialVec (Fin 3)
          (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 1) 1 ∧
      ¬ ∃ f : Fin 3 → HardyPolydisk 1,
          g = invPolyMulOp P (∑ j : Fin 3, embedCoord j (f j)) := by
  let P : AdmissiblePoly 3 := prodTwoSubX 3 (by decide)
  let α₀ : Fin 3 →₀ ℕ := Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 1
  let g : HardyPolydisk 3 := invPolyMulOp P (HardyMultidisk.monomialVec (Fin 3) α₀ 1)
  have hdeg := polyMultiDeg_prodTwoSubX 3 (by decide)
  have hg_mem : g ∈ (blaschkeSubspace P)ᗮ := by
    rw [invPolyMulOp_mem_orthogonal_blaschkeSubspace_iff]
    intro j hj
    refine HardyMultidisk.monomialVec_apply_ne (fun heq ↦ ?_) 1
    have h2 := hj 2; rw [hdeg 2, heq] at h2; simp [α₀] at h2
  have hmul : polyMulOp P.poly g = HardyMultidisk.monomialVec (Fin 3) α₀ 1 :=
    congrArg (fun T : HardyPolydisk 3 →L[ℂ] HardyPolydisk 3 ↦ T _) (polyMulOp_comp_invPolyMulOp P)
  refine ⟨P, g, prodTwoSubX_poly 3 (by decide), hdeg, hg_mem, hmul, ?_⟩
  rintro ⟨f, hf⟩
  have heq : HardyMultidisk.monomialVec (Fin 3) α₀ 1 = ∑ j : Fin 3, embedCoord j (f j) := by
    have h1 := congrArg (polyMulOp P.poly) hf; rw [hmul] at h1
    have hcancel : polyMulOp P.poly (invPolyMulOp P (∑ j : Fin 3, embedCoord j (f j))) =
        ∑ j : Fin 3, embedCoord j (f j) :=
      congrArg (fun T : HardyPolydisk 3 →L[ℂ] HardyPolydisk 3 ↦ T _)
        (polyMulOp_comp_invPolyMulOp P)
    rwa [hcancel] at h1
  have hcoeff := congrArg (fun x : HardyPolydisk 3 ↦ x α₀) heq
  rw [HardyMultidisk.monomialVec_apply_self, lp_finset_sum_apply] at hcoeff
  have hzero : ∑ j : Fin 3, embedCoord j (f j) α₀ = 0 := Finset.sum_eq_zero fun j _ ↦ by
    fin_cases j
    · exact embedCoord_apply_of_ne_zero (0 : Fin 3) (f 0) (i := 1) (by decide) (by simp [α₀])
    · exact embedCoord_apply_of_ne_zero (1 : Fin 3) (f 1) (i := 0) (by decide) (by simp [α₀])
    · exact embedCoord_apply_of_ne_zero (2 : Fin 3) (f 2) (i := 0) (by decide) (by simp [α₀])
  rw [hzero] at hcoeff; exact one_ne_zero hcoeff

end Papers.arxiv_2603_07258
