module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Guide, Alaa El Ichi, Khalide
   Jbilou, Lothar Reichel, Hessah Alqahtani, "A Unified Trace-Optimization Framework for
   Multidimensionality Reduction", arXiv:2601.00729, https://arxiv.org/abs/2601.00729. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2601.00729/README.md.
-/

public import Papers.arxiv_2601_00729.TraceOptimization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Tensor Trace Optimization & Eigentube Equations (`arXiv:2601.00729`, Section 3.4)

Formalization of generalized tensor Ky Fan trace maximization, the generalized eigentube
first-order optimality condition, and generalized tensor Ky Fan trace minimization from Section 3.4
(`\label{sec:tensor-trace}`, `\label{theotracegen}`, `\eqref{maxtracegen1}`, Remark lines
458–471, and closing remark lines 498–499) of Mohamed El Guide, Alaa El Ichi, Khalide Jbilou,
Lothar Reichel, and Hessah Alqahtani, *A Unified Trace-Optimization Framework for
Multidimensionality Reduction* (`arXiv:2601.00729v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Generalized eigentubes** (`\label{theotracegen}`, Remark line 463): `genEigentube`,
   `genEigentube_neg`, `spatialGenEigentube`, `tFftReal_spatialGenEigentube`.
2. **Generalized Ky Fan trace maximization** (`\label{theotracegen}`, `\eqref{maxtracegen1}`):
   `max_tFTrace_gen_stiefel_le_of_isTSymmetric`, `max_tFTrace_gen_stiefel_le`,
   `exists_max_tFTrace_gen_stiefel_of_isTSymmetric`, and `exists_max_tFTrace_gen_stiefel`.
3. **Generalized eigentube optimality conditions** (Section 3.4 Remark, `\label{theotrace}`,
   `\label{theotracegen}`): `gen_eigentube_equation_of_slices`,
   `exists_max_tFTrace_gen_stiefel_with_eigentube`, and
   `exists_max_tFTrace_stiefel_with_eigentube`.
4. **Generalized Ky Fan trace minimization** (Section 3.4 closing remark, lines 498–499):
   `min_tFTrace_gen_stiefel_le_of_isTSymmetric`, `min_tFTrace_gen_stiefel_le`,
   `exists_min_tFTrace_gen_stiefel_of_isTSymmetric`, and `exists_min_tFTrace_gen_stiefel`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2601_00729

open Matrix

/-! ### 1. Generalized Eigentubes and Spectral Transport Helpers -/

/-- The `j`-th Fourier-domain ordered generalized eigentube `lam_j : Fin p → Matrix (Fin 1)
(Fin 1) ℝ` of a t-symmetric / T-PD tensor pair `(A, B)`, recording the `j`-th largest generalized
eigenvalue of each Fourier slice pair `(Â_ξ, B̂_ξ)` (`\label{theotracegen}`, Remark line 463). -/
noncomputable def genEigentube {m p : ℕ} [NeZero p] {A B : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTSymmetric A) (hB : IsTPD B) (j : Fin m) : Fin p → Matrix (Fin 1) (Fin 1) ℝ :=
  fun ξ ↦ Matrix.of fun _ _ ↦
    (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).genEigenvalues₀ (hB.posDef ξ)
      (Fin.cast (Fintype.card_fin m).symm j)

theorem genEigentube_def {m p : ℕ} [NeZero p] {A B : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTSymmetric A) (hB : IsTPD B) (j : Fin m) :
    genEigentube hA hB j = fun ξ ↦ Matrix.of fun _ _ ↦
      (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).genEigenvalues₀ (hB.posDef ξ)
        (Fin.cast (Fintype.card_fin m).symm j) := by
  rfl

@[simp, grind =]
theorem genEigentube_apply {m p : ℕ} [NeZero p] {A B : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTSymmetric A) (hB : IsTPD B) (j : Fin m) (ξ : Fin p) (r c : Fin 1) :
    genEigentube hA hB j ξ r c =
      (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).genEigenvalues₀ (hB.posDef ξ)
        (Fin.cast (Fintype.card_fin m).symm j) := by
  rfl

/-- The spatial `j`-th generalized eigentube of `(A, B)`, obtained by mode-3 inverse DFT of
`genEigentube hA hB j` so that `tMul A v = tMul (tMul B v) (spatialGenEigentube hA hB j)` holds
for the corresponding optimal lateral slice `v`. -/
noncomputable def spatialGenEigentube {m p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (hB : IsTPD B) (j : Fin m) :
    Fin p → Matrix (Fin 1) (Fin 1) ℝ :=
  tIfftReal fun ξ ↦ Matrix.of fun _ _ ↦ (genEigentube hA hB j ξ 0 0 : ℂ)

theorem spatialGenEigentube_def {m p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (hB : IsTPD B) (j : Fin m) :
    spatialGenEigentube hA hB j =
      tIfftReal fun ξ ↦ Matrix.of fun _ _ ↦ (genEigentube hA hB j ξ 0 0 : ℂ) := by
  rfl

private lemma genEigenvalues₀_congr {m : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    (hA : A₁ = A₂) (hB : B₁ = B₂) :
    hA₁.genEigenvalues₀ hB₁ = hA₂.genEigenvalues₀ hB₂ := by
  subst hA
  subst hB
  rfl

private lemma spectralInvSqrt_map_ofReal_props {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    (hAc : (A.map Complex.ofReal).IsHermitian) :
    let S : Matrix (Fin m) (Fin m) ℂ := hB.spectralInvSqrt.map Complex.ofReal
    S.IsHermitian ∧ S * (B.map Complex.ofReal) * S = 1 ∧
      (S * (A.map Complex.ofReal) * S).IsHermitian ∧
      S * (A.map Complex.ofReal) * S = (hA.whitenedMatrix hB).map Complex.ofReal := by
  dsimp only
  let S : Matrix (Fin m) (Fin m) ℂ := hB.spectralInvSqrt.map Complex.ofReal
  have hS_eq : Sᴴ = S := by
    ext i j
    have hH := congrFun (congrFun hB.isHermitian_spectralInvSqrt.eq i) j
    simp only [S, conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal] at hH ⊢
    exact congrArg Complex.ofReal hH
  have hSBS : S * (B.map Complex.ofReal) * S = 1 := by
    ext i j
    have hmul := congrFun (congrFun hB.spectralInvSqrt_mul_self_mul_spectralInvSqrt i) j
    simp only [S, Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, Matrix.one_apply] at hmul ⊢
    rw [hmul]
    split_ifs <;> simp
  have hSAS : (S * (A.map Complex.ofReal) * S).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hS_eq, hAc.eq, Matrix.mul_assoc]
  have hSAS_eq :
      S * (A.map Complex.ofReal) * S = (hA.whitenedMatrix hB).map Complex.ofReal := by
    rw [IsHermitian.whitenedMatrix_def]
    ext i j
    simp only [S, Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact ⟨hS_eq, hSBS, hSAS, hSAS_eq⟩

private lemma genEigenvalues₀_eq_of_isometry_whitened {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (hB : B.PosDef)
    {S : Matrix (Fin m) (Fin m) ℂ} (hS : S.IsHermitian)
    (hSBS : S * B * S = 1) (hSAS : (S * A * S).IsHermitian) :
    hSAS.eigenvalues₀ = (hA.isHermitian_whitenedMatrix hB).eigenvalues₀ := by
  let T := hB.spectralSqrt * S
  have hT_left : Tᴴ * T = 1 := by
    rw [conjTranspose_mul, hB.isHermitian_spectralSqrt.eq, hS.eq]
    calc
      S * hB.spectralSqrt * (hB.spectralSqrt * S)
        = S * (hB.spectralSqrt * hB.spectralSqrt) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hB.spectralSqrt_mul_spectralSqrt, hSBS]
  have hT_sim : Tᴴ * (hA.whitenedMatrix hB) * T = S * A * S := by
    rw [conjTranspose_mul, hB.isHermitian_spectralSqrt.eq, hS.eq]
    simp only [T, IsHermitian.whitenedMatrix_def, Matrix.mul_assoc]
    calc
      S * (hB.spectralSqrt * (hB.spectralInvSqrt *
          (A * (hB.spectralInvSqrt * (hB.spectralSqrt * S)))))
        = S * ((hB.spectralSqrt * hB.spectralInvSqrt) *
            (A * ((hB.spectralInvSqrt * hB.spectralSqrt) * S))) := by
            simp only [Matrix.mul_assoc]
      _ = S * (A * S) := by
            rw [hB.spectralSqrt_mul_spectralInvSqrt, hB.spectralInvSqrt_mul_spectralSqrt,
              Matrix.one_mul, Matrix.one_mul]
  have hchar : (S * A * S).charpoly = (hA.whitenedMatrix hB).charpoly := by
    rw [← hT_sim, Matrix.charpoly_mul_comm (Tᴴ * hA.whitenedMatrix hB) T, ← Matrix.mul_assoc,
      mul_eq_one_comm.mp hT_left, Matrix.one_mul]
  have hs1 := hSAS.sort_roots_charpoly_eq_eigenvalues₀
  have hs2 := (hA.isHermitian_whitenedMatrix hB).sort_roots_charpoly_eq_eigenvalues₀
  rw [hchar] at hs1
  have hlist :
      List.ofFn hSAS.eigenvalues₀ =
        List.ofFn (hA.isHermitian_whitenedMatrix hB).eigenvalues₀ :=
    hs1.symm.trans hs2
  ext r
  exact congrFun (List.ofFn_injective hlist) r

/-- Entrywise conjugation preserves generalized eigenvalues `genEigenvalues₀` of a Hermitian /
positive-definite slice pair. -/
theorem genEigenvalues₀_conj_of_map_star {m : ℕ}
    {A B A_neg B_neg : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (hB : B.PosDef)
    (hA_conj : A.map star = A_neg) (hB_conj : B.map star = B_neg)
    (hA_neg : A_neg.IsHermitian) (hB_neg : B_neg.PosDef) :
    hA_neg.genEigenvalues₀ hB_neg = hA.genEigenvalues₀ hB := by
  have hA_ms : (A.map star).IsHermitian := isHermitian_of_eq hA_neg hA_conj
  have hB_ms : (B.map star).PosDef := hB_conj.symm ▸ hB_neg
  have hW_eq : hA_ms.whitenedMatrix hB_ms = (hA.whitenedMatrix hB).map star := by
    rw [IsHermitian.whitenedMatrix_def, IsHermitian.whitenedMatrix_def,
      ← hB.spectralInvSqrt_map_star hB_ms]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']
  have hW_herm : ((hA.whitenedMatrix hB).map star).IsHermitian :=
    isHermitian_of_eq (hA_ms.isHermitian_whitenedMatrix hB_ms) hW_eq.symm
  have heq := genEigenvalues₀_congr hA_neg hA_ms hB_neg hB_ms hA_conj.symm hB_conj.symm
  have hcon := eigenvalues₀_congr (hA_ms.isHermitian_whitenedMatrix hB_ms) hW_herm hW_eq
  refine heq.trans ?_
  rw [IsHermitian.genEigenvalues₀_def, IsHermitian.genEigenvalues₀_def]
  exact hcon.trans (eigenvalues₀_map_star (hA.isHermitian_whitenedMatrix hB) hW_herm)

/-- Symmetry of generalized Fourier-slice eigenvalues of `(A, B)` under `ξ ↦ -ξ`. -/
theorem genEigentube_neg {m p : ℕ} [NeZero p] {A B : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTSymmetric A) (hB : IsTPD B) (j : Fin m) (ξ : Fin p) :
    genEigentube hA hB j (-ξ) 0 0 = genEigentube hA hB j ξ 0 0 := by
  have hA_conj : (tFftReal A ξ).map star = tFftReal A (-ξ) :=
    (isConjSymmFreq_tFftReal A ξ).symm
  have hB_conj : (tFftReal B ξ).map star = tFftReal B (-ξ) :=
    (isConjSymmFreq_tFftReal B ξ).symm
  have hHerm := isTSymmetric_iff_tFftReal_isHermitian.mp hA
  have hgen := genEigenvalues₀_conj_of_map_star (hHerm ξ) (hB.posDef ξ) hA_conj hB_conj
    (hHerm (-ξ)) (hB.posDef (-ξ))
  simpa only [genEigentube_apply] using
    congrFun hgen (Fin.cast (Fintype.card_fin m).symm j)

/-- The `ξ`-th Fourier frontal slice of `spatialGenEigentube hA hB j` has entry
`genEigentube hA hB j ξ 0 0`. -/
theorem tFftReal_spatialGenEigentube {m p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (hB : IsTPD B)
    (ξ : Fin p) (j : Fin m) :
    tFftReal (spatialGenEigentube hA hB j) ξ =
      Matrix.of fun _ _ ↦ (genEigentube hA hB j ξ 0 0 : ℂ) := by
  have hcs :
      IsConjSymmFreq fun r ↦ Matrix.of fun (_ _ : Fin 1) ↦ (genEigentube hA hB j r 0 0 : ℂ) :=
    fun r ↦ by
      ext _ _
      simp only [Matrix.map_apply, Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal,
        genEigentube_neg]
  rw [spatialGenEigentube_def]
  exact congrFun (tFftReal_tIfftReal_of_isConjSymmFreq hcs) ξ

/-- Complex embedding preserves generalized eigenvalues `genEigenvalues₀` of a real symmetric /
positive-definite matrix pair. -/
theorem genEigenvalues₀_ofReal_eq {m : ℕ}
    {A_real B_real : Matrix (Fin m) (Fin m) ℝ} {Ahat Bhat : Matrix (Fin m) (Fin m) ℂ}
    (hA_symm : A_real.IsSymm) (hB_pos : B_real.PosDef)
    (hA_herm : Ahat.IsHermitian) (hB_posc : Bhat.PosDef)
    (hA_eq : A_real.map Complex.ofReal = Ahat) (hB_eq : B_real.map Complex.ofReal = Bhat) :
    hA_symm.isHermitian_of_real.genEigenvalues₀ hB_pos = hA_herm.genEigenvalues₀ hB_posc := by
  have hAc : (A_real.map Complex.ofReal).IsHermitian := isHermitian_of_eq hA_herm hA_eq
  obtain ⟨hS_eq, hSBS, hSAS, hSAS_eq⟩ :=
    spectralInvSqrt_map_ofReal_props hA_symm.isHermitian_of_real hB_pos hAc
  have hSBS' :
      hB_pos.spectralInvSqrt.map Complex.ofReal * Bhat *
        hB_pos.spectralInvSqrt.map Complex.ofReal = 1 := by
    rwa [hB_eq] at hSBS
  have hSAS' :
      (hB_pos.spectralInvSqrt.map Complex.ofReal * Ahat *
        hB_pos.spectralInvSqrt.map Complex.ofReal).IsHermitian := by
    rwa [hA_eq] at hSAS
  have hSAS_whit :
      ((hA_symm.isHermitian_of_real.whitenedMatrix hB_pos).map Complex.ofReal).IsHermitian :=
    isHermitian_of_eq hSAS hSAS_eq.symm
  have hsort := genEigenvalues₀_eq_of_isometry_whitened hA_herm hB_posc hS_eq hSBS' hSAS'
  have hev1 :=
    eigenvalues₀_map_ofReal (hA_symm.isHermitian_of_real.isHermitian_whitenedMatrix hB_pos)
      hSAS_whit
  have hev2 := eigenvalues₀_congr hSAS' hSAS_whit (by rw [← hA_eq, hSAS_eq])
  rw [IsHermitian.genEigenvalues₀_def, IsHermitian.genEigenvalues₀_def]
  exact (hev2.trans hev1).symm.trans hsort

/-- Extract real symmetric / positive-definite preimages of self-conjugate Hermitian /
positive-definite complex matrices. -/
theorem exists_real_symm_posDef_slice_pair {m : ℕ}
    {Ahat Bhat : Matrix (Fin m) (Fin m) ℂ}
    (hA : Ahat.IsHermitian) (hB : Bhat.PosDef)
    (hA_self : Ahat.map star = Ahat) (hB_self : Bhat.map star = Bhat) :
    ∃ (A_real B_real : Matrix (Fin m) (Fin m) ℝ),
      A_real.map Complex.ofReal = Ahat ∧ B_real.map Complex.ofReal = Bhat ∧
      A_real.IsSymm ∧ B_real.PosDef := by
  obtain ⟨A_real, hA_eq⟩ := exists_real_slice_of_map_star_eq hA_self
  obtain ⟨B_real, hB_eq⟩ := exists_real_slice_of_map_star_eq hB_self
  exact ⟨A_real, B_real, hA_eq, hB_eq,
    isSymm_of_map_ofReal_isHermitian (isHermitian_of_eq hA hA_eq),
    Matrix.posDef_map_ofReal_iff.mp (hB_eq.symm ▸ hB)⟩

private lemma exists_slice_genKyFan_min {m d p : ℕ} [NeZero p]
    (Ahat Bhat : Fin p → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ ξ : Fin p, (Ahat ξ).IsHermitian)
    (hB : ∀ ξ : Fin p, (Bhat ξ).PosDef)
    (hA_conj : ∀ ξ : Fin p, (Ahat ξ).map star = Ahat (-ξ))
    (hB_conj : ∀ ξ : Fin p, (Bhat ξ).map star = Bhat (-ξ))
    (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      (∀ ξ : Fin p, (tFftReal V ξ)ᴴ * Bhat ξ * tFftReal V ξ = 1) ∧
      ∀ ξ : Fin p,
        RCLike.re (((tFftReal V ξ)ᴴ * Ahat ξ * tFftReal V ξ).trace) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
            (hA ξ).genEigenvalues₀ (hB ξ) (Fin.cast (Fintype.card_fin m).symm j) := by
  let P : Fin p → Matrix (Fin m) (Fin d) ℂ → Prop := fun ξ M ↦
    Mᴴ * Bhat ξ * M = 1 ∧
      RCLike.re ((Mᴴ * Ahat ξ * M).trace) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
          (hA ξ).genEigenvalues₀ (hB ξ) (Fin.cast (Fintype.card_fin m).symm j)
  obtain ⟨V, hV⟩ := exists_tTensor_of_tFftReal_prop P
    (fun ξ M ⟨hMB, hMA⟩ ↦ by
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [← hB_conj ξ]
        rw [conjTranspose_mul_mul_map_star, hMB]
        ext i j; simp [Matrix.one_apply]
      · conv_lhs => rw [← hA_conj ξ]
        rw [conjTranspose_mul_mul_map_star, re_trace_map_star, hMA]
        have hgen := genEigenvalues₀_conj_of_map_star (hA ξ) (hB ξ) (hA_conj ξ) (hB_conj ξ)
          (hA (-ξ)) (hB (-ξ))
        exact Finset.sum_congr rfl fun j _ ↦ congrFun hgen.symm _)
    (fun ξ hξ ↦ by
      obtain ⟨A_real, B_real, hA_eq, hB_eq, hA_symm, hB_pos⟩ :=
        exists_real_symm_posDef_slice_pair (hA ξ) (hB ξ)
          (by rw [hA_conj ξ, hξ]) (by rw [hB_conj ξ, hξ])
      obtain ⟨M, hMB, hMA⟩ := hA_symm.exists_trace_eq_sum_smallest_genEigenvalues₀ hB_pos hd
      refine ⟨M.map Complex.ofReal, by ext i j; simp, ?_, ?_⟩
      · conv_lhs => rw [← hB_eq]
        rw [conjTranspose_mul_mul_map_ofReal, hMB]
        ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      · conv_lhs => rw [← hA_eq]
        rw [conjTranspose_mul_mul_map_ofReal, re_trace_map_ofReal, hMA]
        have hgen := genEigenvalues₀_ofReal_eq hA_symm hB_pos (hA ξ) (hB ξ) hA_eq hB_eq
        exact Finset.sum_congr rfl fun j _ ↦ congrFun hgen _)
    (fun ξ _ ↦ (hA ξ).exists_re_trace_eq_sum_smallest_genEigenvalues₀ (hB ξ) hd)
  exact ⟨V, fun ξ ↦ (hV ξ).1, fun ξ ↦ (hV ξ).2⟩

/-! ### 2. Generalized Tensor Ky Fan Maximization & Eigentube Equations (`theotracegen`) -/

/-- **Upper bound in generalized tensor Ky Fan trace maximization** (t-symmetric `A`, T-PD `B`):
for any `V` satisfying `tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ`,
`tFTrace (tMul (tMul (tTranspose V) A) V)` is bounded above by the average over slices of the sum
of the `d` largest generalized eigenvalues of `(Â_ξ, B̂_ξ)`. -/
theorem max_tFTrace_gen_stiefel_le_of_isTSymmetric {m d p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (hB : IsTPD B)
    {V : Fin p → Matrix (Fin m) (Fin d) ℝ}
    (hVB : tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ) :
    tFTrace (tMul (tMul (tTranspose V) A) V) ≤
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
          (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).genEigenvalues₀ (hB.posDef ξ)
            (Fin.cast (Fintype.card_fin m).symm j) := by
  rw [tFTrace_tTranspose_tMul_tMul_eq_inv_mul_sum_re_trace]
  have hVB_slice := (tMul_tTranspose_tMul_eq_tIdentity_iff B V).mp hVB
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_) hp_nonneg
  exact (isTSymmetric_iff_tFftReal_isHermitian.mp
    hA ξ).re_trace_conjTranspose_mul_mul_le_sum_genEigenvalues₀ (hB.posDef ξ) (hVB_slice ξ)

/-- **Upper bound in generalized tensor Ky Fan trace maximization** (`\label{theotracegen}`,
`\eqref{maxtracegen1}`). -/
theorem max_tFTrace_gen_stiefel_le {m d p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPD A) (hB : IsTPD B)
    {V : Fin p → Matrix (Fin m) (Fin d) ℝ}
    (hVB : tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ) :
    tFTrace (tMul (tMul (tTranspose V) A) V) ≤
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
          (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).genEigenvalues₀
            (hB.posDef ξ) (Fin.cast (Fintype.card_fin m).symm j) :=
  max_tFTrace_gen_stiefel_le_of_isTSymmetric hA.isTSymmetric hB hVB

/-- **Generalized eigentube optimality condition** (Section 3.4 Remark): if for each Fourier
frontal slice `ξ : Fin p` and column `j : Fin d`, column `j` of `Vhat ξ` satisfies the slicewise
generalized eigenvector equation `Â_ξ *ᵥ (Vhat ξ).col j = (μ ξ j : ℂ) • (B̂_ξ *ᵥ (Vhat ξ).col j)`
with conjugate-symmetric data `(Vhat ξ).map star = Vhat (-ξ)` and `μ (-ξ) j = μ ξ j`, then the
assembled real tensors `V`, f-diagonal `D`, and eigentubes `lam j` satisfy `IsFDiagonal D`,
`tMul A V = tMul (tMul B V) D`, and
`∀ j : Fin d, tMul A (tLateralSlice V j) = tMul (tMul B (tLateralSlice V j)) (lam j)`. -/
theorem gen_eigentube_equation_of_slices {m d p : ℕ} [NeZero p]
    (A B : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (Vhat : Fin p → Matrix (Fin m) (Fin d) ℂ)
    (μ : Fin p → Fin d → ℝ)
    (hVhat_conj : ∀ ξ : Fin p, (Vhat ξ).map star = Vhat (-ξ))
    (hμ_conj : ∀ (ξ : Fin p) (j : Fin d), μ (-ξ) j = μ ξ j)
    (heig : ∀ (ξ : Fin p) (j : Fin d),
      tFftReal A ξ *ᵥ (Vhat ξ).col j = (μ ξ j : ℂ) • (tFftReal B ξ *ᵥ (Vhat ξ).col j)) :
    let V : Fin p → Matrix (Fin m) (Fin d) ℝ := tIfftReal Vhat
    let D : Fin p → Matrix (Fin d) (Fin d) ℝ :=
      tIfftReal fun ξ ↦ Matrix.diagonal fun j : Fin d ↦ (μ ξ j : ℂ)
    let lam : Fin d → Fin p → Matrix (Fin 1) (Fin 1) ℝ := fun j ↦
      tIfftReal fun ξ ↦ Matrix.of fun (_ _ : Fin 1) ↦ (μ ξ j : ℂ)
    IsFDiagonal D ∧
      tMul A V = tMul (tMul B V) D ∧
      ∀ j : Fin d, tMul A (tLateralSlice V j) = tMul (tMul B (tLateralSlice V j)) (lam j) := by
  dsimp only
  let Dhat : Fin p → Matrix (Fin d) (Fin d) ℂ :=
    fun ξ ↦ Matrix.diagonal fun j : Fin d ↦ (μ ξ j : ℂ)
  let lamHat : Fin d → Fin p → Matrix (Fin 1) (Fin 1) ℂ :=
    fun j ξ ↦ Matrix.of fun (_ _ : Fin 1) ↦ (μ ξ j : ℂ)
  have hDhat_cs : IsConjSymmFreq Dhat := fun ξ ↦ by
    ext r c
    simp only [Dhat, Matrix.map_apply, diagonal_apply]
    split_ifs with hrc
    · subst hrc
      simp [hμ_conj ξ r]
    · simp
  have hlamHat_cs : ∀ j : Fin d, IsConjSymmFreq (lamHat j) := fun j ξ ↦ by
    ext r c
    simp [lamHat, hμ_conj ξ j]
  have hV_slice : ∀ ξ : Fin p, tFftReal (tIfftReal Vhat) ξ = Vhat ξ :=
    congrFun (tFftReal_tIfftReal_of_isConjSymmFreq (fun ξ ↦ (hVhat_conj ξ).symm))
  have hD_slice : ∀ ξ : Fin p, tFftReal (tIfftReal Dhat) ξ = Dhat ξ :=
    congrFun (tFftReal_tIfftReal_of_isConjSymmFreq hDhat_cs)
  have hlam_slice : ∀ (j : Fin d) (ξ : Fin p), tFftReal (tIfftReal (lamHat j)) ξ = lamHat j ξ :=
    fun j ξ ↦ congrFun (tFftReal_tIfftReal_of_isConjSymmFreq (hlamHat_cs j)) ξ
  refine ⟨?_, ?_, ?_⟩
  · rw [isFDiagonal_iff_tFftReal]
    intro ξ r c hrc
    have hne : r ≠ c := fun h ↦ hrc (congrArg Fin.val h)
    rw [hD_slice ξ]
    simp [Dhat, hne]
  · rw [eq_iff_forall_tFftReal]
    intro ξ
    rw [tFftReal_tMul, tFftReal_tMul, tFftReal_tMul, hV_slice ξ, hD_slice ξ]
    ext i j
    have hij := congrFun (heig ξ j) i
    simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply, Pi.smul_apply, smul_eq_mul,
      Dhat, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hij ⊢
    rw [hij, mul_comm]
  · intro j
    rw [eq_iff_forall_tFftReal]
    intro ξ
    rw [tFftReal_tMul, tFftReal_tMul, tFftReal_tMul, hlam_slice j ξ, tFftReal_tLateralSlice]
    have hlat :
        (Matrix.of fun i (_ : Fin 1) ↦ tFftReal (tIfftReal Vhat) ξ i j) =
          Matrix.of fun i (_ : Fin 1) ↦ Vhat ξ i j := by
      ext i c
      rw [Matrix.of_apply, Matrix.of_apply, hV_slice ξ]
    rw [hlat]
    ext i c
    obtain rfl : c = 0 := Subsingleton.elim _ _
    have hij := congrFun (heig ξ j) i
    simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Fin.sum_univ_one, lamHat] at hij ⊢
    rw [hij, mul_comm]

private lemma exists_slice_genEig_max {𝕜 : Type*} [RCLike 𝕜] {m d : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) (hd : d ≤ m) :
    ∃ V : Matrix (Fin m) (Fin d) 𝕜,
      Vᴴ * B * V = 1 ∧
      RCLike.re ((Vᴴ * A * V).trace) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
          hA.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin m).symm j) ∧
      ∀ j : Fin d,
        A *ᵥ (V.col j) =
          (RCLike.ofReal (K := 𝕜)
              (hA.genEigenvalues₀ hB
                (Fin.cast (Fintype.card_fin m).symm ⟨j.1, lt_of_lt_of_le j.2 hd⟩))) •
            (B *ᵥ (V.col j)) := by
  let W0 : Matrix (Fin m) (Fin m) 𝕜 := hA.whitenedMatrix hB
  have hW0 : W0.IsHermitian := hA.isHermitian_whitenedMatrix hB
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
  let idx (j : Fin d) : Fin m :=
    e (Fin.cast (Fintype.card_fin m).symm ⟨j.1, lt_of_lt_of_le j.2 hd⟩)
  let U : Matrix (Fin m) (Fin d) 𝕜 :=
    Matrix.of fun i j ↦ (hW0.eigenvectorBasis (idx j) : Fin m → 𝕜) i
  let S : Matrix (Fin m) (Fin m) 𝕜 := hB.spectralInvSqrt
  let V : Matrix (Fin m) (Fin d) 𝕜 := S * U
  have hU_orth : U.IsUnitaryCols := by
    rw [isUnitaryCols_iff_orthonormal_cols]
    have hcomp : (fun j : Fin d ↦ WithLp.toLp 2 (U.col j)) =
        fun j : Fin d ↦ hW0.eigenvectorBasis (idx j) := by
      ext j i
      simp [U, col_apply]
    rw [hcomp]
    refine hW0.eigenvectorBasis.orthonormal.comp idx fun j₁ j₂ hj ↦ ?_
    have hj' := Fin.cast_injective _ (e.injective hj)
    exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hj')
  have hVB : Vᴴ * B * V = 1 := by
    rw [conjTranspose_mul, hB.isHermitian_spectralInvSqrt.eq]
    calc
      Uᴴ * S * B * (S * U) = Uᴴ * (S * B * S) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hB.spectralInvSqrt_mul_self_mul_spectralInvSqrt, Matrix.mul_one]
      _ = 1 := isUnitaryCols_iff.mp hU_orth
  have hmu (j : Fin d) :
      hW0.eigenvalues (idx j) =
        hA.genEigenvalues₀ hB
          (Fin.cast (Fintype.card_fin m).symm ⟨j.1, lt_of_lt_of_le j.2 hd⟩) := by
    change hW0.eigenvalues₀ (e.symm (idx j)) = _
    rw [Equiv.symm_apply_apply, IsHermitian.genEigenvalues₀_def]
  have htr :
      RCLike.re ((Vᴴ * A * V).trace) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
          hA.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin m).symm j) := by
    have hquad : Uᴴ * W0 * U = Vᴴ * A * V := by
      rw [conjTranspose_mul, hB.isHermitian_spectralInvSqrt.eq]
      simp only [V, S, W0, IsHermitian.whitenedMatrix_def, Matrix.mul_assoc]
    have htr_U :
        (Uᴴ * W0 * U).trace =
          ∑ j : Fin d, RCLike.ofReal (K := 𝕜)
            (hA.genEigenvalues₀ hB
              (Fin.cast (Fintype.card_fin m).symm ⟨j.1, lt_of_lt_of_le j.2 hd⟩)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_assoc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hU1 : (Uᴴ * U) j j = 1 := by
        rw [isUnitaryCols_iff.mp hU_orth, Matrix.one_apply_eq]
      have hcol' : U.col j = (hW0.eigenvectorBasis (idx j) : Fin m → 𝕜) := by
        ext i; simp [U, col_apply]
      have hW0col : W0 *ᵥ U.col j =
          (RCLike.ofReal (K := 𝕜) (hW0.eigenvalues (idx j))) • U.col j := by
        rw [hcol', hW0.mulVec_eigenvectorBasis (idx j)]
        ext i; simp [Algebra.smul_def]
      calc
        (Uᴴ * (W0 * U)) j j
          = ∑ i : Fin m, star (U i j) * (W0 *ᵥ U.col j) i := by
              simp only [Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, col_apply]
        _ = ∑ i : Fin m, star (U i j) *
              ((RCLike.ofReal (K := 𝕜) (hW0.eigenvalues (idx j))) * U i j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hW0col, Pi.smul_apply, smul_eq_mul, col_apply]
        _ = RCLike.ofReal (K := 𝕜) (hW0.eigenvalues (idx j)) *
              ∑ i : Fin m, star (U i j) * U i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = RCLike.ofReal (K := 𝕜) (hW0.eigenvalues (idx j)) * (Uᴴ * U) j j := by
              simp [Matrix.mul_apply, conjTranspose_apply]
        _ = RCLike.ofReal (K := 𝕜)
              (hA.genEigenvalues₀ hB
                (Fin.cast (Fintype.card_fin m).symm ⟨j.1, lt_of_lt_of_le j.2 hd⟩)) := by
              rw [hU1, mul_one, hmu j]
    rw [← hquad, htr_U, map_sum]
    simp only [RCLike.ofReal_re]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1, lt_of_lt_of_le j.2 hd⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  refine ⟨V, hVB, htr, fun j ↦ ?_⟩
  have hBS_inv : B * S * S = 1 := by
    have hBS_eq : B * S = hB.spectralSqrt := by
      calc
        B * S = (hB.spectralSqrt * hB.spectralSqrt) * S := by
            rw [hB.spectralSqrt_mul_spectralSqrt]
        _ = hB.spectralSqrt * (hB.spectralSqrt * S) := Matrix.mul_assoc _ _ _
        _ = hB.spectralSqrt := by rw [hB.spectralSqrt_mul_spectralInvSqrt, Matrix.mul_one]
    rw [hBS_eq, hB.spectralSqrt_mul_spectralInvSqrt]
  have hAS : A * S = B * S * W0 := by
    calc
      A * S = (B * S * S) * A * S := by rw [hBS_inv, Matrix.one_mul]
      _ = B * S * W0 := by simp only [S, W0, IsHermitian.whitenedMatrix_def, Matrix.mul_assoc]
  have hVcol : V.col j = S *ᵥ (hW0.eigenvectorBasis (idx j) : Fin m → 𝕜) := by
    ext i
    simp [V, U, Matrix.mul_apply, mulVec, dotProduct, col_apply]
  have hev : W0 *ᵥ (hW0.eigenvectorBasis (idx j) : Fin m → 𝕜) =
      (RCLike.ofReal (K := 𝕜) (hW0.eigenvalues (idx j))) •
        (hW0.eigenvectorBasis (idx j) : Fin m → 𝕜) := by
    rw [hW0.mulVec_eigenvectorBasis (idx j)]
    ext i; simp [Algebra.smul_def]
  rw [hVcol, mulVec_mulVec, hAS, ← mulVec_mulVec, ← mulVec_mulVec, hev,
    mulVec_smul, mulVec_smul, hmu j]

/-- **Attainment in generalized tensor Ky Fan trace maximization with generalized eigentube
optimality** (`\label{theotracegen}`, `\eqref{maxtracegen1}`, Section 3.4 Remark): when `d ≤ m`
and `p ≠ 0`, there exist `V : Fin p → Matrix (Fin m) (Fin d) ℝ` and an f-diagonal tensor
`D : Fin p → Matrix (Fin d) (Fin d) ℝ` attaining the generalized Ky Fan upper bound and
satisfying `tMul A V = tMul (tMul B V) D` as well as the lateral-slice generalized eigentube
equations `tMul A (tLateralSlice V j) = tMul (tMul B (tLateralSlice V j))
(spatialGenEigentube hA hB ⟨j.1, _⟩)`. -/
theorem exists_max_tFTrace_gen_stiefel_with_eigentube {m d p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (hB : IsTPD B) (hd : d ≤ m) :
    ∃ (V : Fin p → Matrix (Fin m) (Fin d) ℝ) (D : Fin p → Matrix (Fin d) (Fin d) ℝ),
      tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ ∧
      tFTrace (tMul (tMul (tTranspose V) A) V) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).genEigenvalues₀ (hB.posDef ξ)
              (Fin.cast (Fintype.card_fin m).symm j) ∧
      IsFDiagonal D ∧
      tMul A V = tMul (tMul B V) D ∧
      ∀ j : Fin d,
        tMul A (tLateralSlice V j) =
          tMul (tMul B (tLateralSlice V j))
            (spatialGenEigentube hA hB ⟨j.1, lt_of_lt_of_le j.2 hd⟩) := by
  let Ahat : Fin p → Matrix (Fin m) (Fin m) ℂ := tFftReal A
  let Bhat : Fin p → Matrix (Fin m) (Fin m) ℂ := tFftReal B
  have hAherm : ∀ ξ : Fin p, (Ahat ξ).IsHermitian :=
    isTSymmetric_iff_tFftReal_isHermitian.mp hA
  have hBpos : ∀ ξ : Fin p, (Bhat ξ).PosDef := hB.posDef
  have hA_conj : ∀ ξ : Fin p, (Ahat ξ).map star = Ahat (-ξ) :=
    fun ξ ↦ (isConjSymmFreq_tFftReal A ξ).symm
  have hB_conj : ∀ ξ : Fin p, (Bhat ξ).map star = Bhat (-ξ) :=
    fun ξ ↦ (isConjSymmFreq_tFftReal B ξ).symm
  let μ : Fin p → Fin d → ℝ := fun ξ j ↦
    (hAherm ξ).genEigenvalues₀ (hBpos ξ)
      (Fin.cast (Fintype.card_fin m).symm ⟨j.1, lt_of_lt_of_le j.2 hd⟩)
  have hμ_conj : ∀ (ξ : Fin p) (j : Fin d), μ (-ξ) j = μ ξ j := fun ξ j ↦
    congrFun (genEigenvalues₀_conj_of_map_star (hAherm ξ) (hBpos ξ) (hA_conj ξ) (hB_conj ξ)
      (hAherm (-ξ)) (hBpos (-ξ))) _
  let P : Fin p → Matrix (Fin m) (Fin d) ℂ → Prop := fun ξ M ↦
    Mᴴ * Bhat ξ * M = 1 ∧
      RCLike.re ((Mᴴ * Ahat ξ * M).trace) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
          (hAherm ξ).genEigenvalues₀ (hBpos ξ) (Fin.cast (Fintype.card_fin m).symm j)) ∧
      ∀ j : Fin d, (Ahat ξ) *ᵥ (M.col j) = (μ ξ j : ℂ) • ((Bhat ξ) *ᵥ (M.col j))
  obtain ⟨V, hV⟩ := exists_tTensor_of_tFftReal_prop P
    (fun ξ M ⟨hMB, hMA, hMeig⟩ ↦ by
      refine ⟨?_, ?_, fun j ↦ ?_⟩
      · conv_lhs => rw [← hB_conj ξ]
        rw [conjTranspose_mul_mul_map_star, hMB]
        ext i j; simp [Matrix.one_apply]
      · conv_lhs => rw [← hA_conj ξ]
        rw [conjTranspose_mul_mul_map_star, re_trace_map_star, hMA]
        have hgen := genEigenvalues₀_conj_of_map_star (hAherm ξ) (hBpos ξ) (hA_conj ξ)
          (hB_conj ξ) (hAherm (-ξ)) (hBpos (-ξ))
        exact Finset.sum_congr rfl fun j _ ↦ congrFun hgen.symm _
      · rw [← hA_conj ξ, ← hB_conj ξ, hμ_conj ξ j]
        ext i
        have hi := congrArg star (congrFun (hMeig j) i)
        simp only [mulVec, dotProduct, col_apply, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
          star_sum, star_mul', RCLike.star_def, Complex.conj_ofReal] at hi ⊢
        exact hi)
    (fun ξ hξ ↦ by
      obtain ⟨A_real, B_real, hA_eq, hB_eq, hA_symm, hB_pos⟩ :=
        exists_real_symm_posDef_slice_pair (hAherm ξ) (hBpos ξ)
          (by rw [hA_conj ξ, hξ]) (by rw [hB_conj ξ, hξ])
      obtain ⟨M, hMB, hMA, hMeig⟩ :=
        exists_slice_genEig_max hA_symm.isHermitian_of_real hB_pos hd
      have hMB' : Mᵀ * B_real * M = 1 := by simpa using hMB
      have hMA' : (Mᵀ * A_real * M).trace =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
            hA_symm.isHermitian_of_real.genEigenvalues₀ hB_pos
              (Fin.cast (Fintype.card_fin m).symm j) := by simpa using hMA
      have hgen := genEigenvalues₀_ofReal_eq hA_symm hB_pos (hAherm ξ) (hBpos ξ) hA_eq hB_eq
      refine ⟨M.map Complex.ofReal, by ext i j; simp, ?_, ?_, fun j ↦ ?_⟩
      · conv_lhs => rw [← hB_eq]
        rw [conjTranspose_mul_mul_map_ofReal, hMB']
        ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      · conv_lhs => rw [← hA_eq]
        rw [conjTranspose_mul_mul_map_ofReal, re_trace_map_ofReal, hMA']
        exact Finset.sum_congr rfl fun j _ ↦ congrFun hgen _
      · have hev_j :
            hA_symm.isHermitian_of_real.genEigenvalues₀ hB_pos
              (Fin.cast (Fintype.card_fin m).symm ⟨j.1, lt_of_lt_of_le j.2 hd⟩) = μ ξ j :=
          congrFun hgen _
        rw [← hA_eq, ← hB_eq, ← hev_j]
        ext i
        have hi := congrArg Complex.ofReal (congrFun (hMeig j) i)
        simp only [col_apply, Matrix.map_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_sum, Complex.ofReal_mul] at hi ⊢
        exact hi)
    (fun ξ _ ↦ by
      obtain ⟨M, hMB, hMA, hMeig⟩ := exists_slice_genEig_max (hAherm ξ) (hBpos ξ) hd
      exact ⟨M, hMB, hMA, fun j ↦ by simpa [RCLike.ofReal_eq_complex_ofReal, μ] using hMeig j⟩)
  let Vhat : Fin p → Matrix (Fin m) (Fin d) ℂ := tFftReal V
  have hVhat_conj : ∀ ξ : Fin p, (Vhat ξ).map star = Vhat (-ξ) :=
    fun ξ ↦ (isConjSymmFreq_tFftReal V ξ).symm
  let D : Fin p → Matrix (Fin d) (Fin d) ℝ :=
    tIfftReal fun ξ ↦ Matrix.diagonal fun j : Fin d ↦ (μ ξ j : ℂ)
  obtain ⟨hD_diag, hAV, hVlat⟩ :=
    gen_eigentube_equation_of_slices A B Vhat μ hVhat_conj hμ_conj (fun ξ j ↦ (hV ξ).2.2 j)
  have hV_eq : tIfftReal Vhat = V := tIfftReal_tFftReal V
  rw [hV_eq] at hAV hVlat
  refine ⟨V, D, (tMul_tTranspose_tMul_eq_tIdentity_iff B V).mpr (fun ξ ↦ (hV ξ).1), ?_,
    hD_diag, hAV, fun j ↦ ?_⟩
  · rw [tFTrace_tTranspose_tMul_tMul_eq_inv_mul_sum_re_trace]
    congr 1
    exact Finset.sum_congr rfl fun ξ _ ↦ (hV ξ).2.1
  · exact hVlat j

/-- **Attainment in generalized tensor Ky Fan trace maximization** (t-symmetric `A`, T-PD `B`). -/
theorem exists_max_tFTrace_gen_stiefel_of_isTSymmetric {m d p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (hB : IsTPD B) (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ ∧
      tFTrace (tMul (tMul (tTranspose V) A) V) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).genEigenvalues₀ (hB.posDef ξ)
              (Fin.cast (Fintype.card_fin m).symm j) := by
  obtain ⟨V, _, hVB, htr, _⟩ := exists_max_tFTrace_gen_stiefel_with_eigentube hA hB hd
  exact ⟨V, hVB, htr⟩

/-- **Attainment in generalized tensor Ky Fan trace maximization** (`\label{theotracegen}`,
`\eqref{maxtracegen1}`). -/
theorem exists_max_tFTrace_gen_stiefel {m d p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPD A) (hB : IsTPD B) (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ ∧
      tFTrace (tMul (tMul (tTranspose V) A) V) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).genEigenvalues₀
              (hB.posDef ξ) (Fin.cast (Fintype.card_fin m).symm j) :=
  exists_max_tFTrace_gen_stiefel_of_isTSymmetric hA.isTSymmetric hB hd

/-- **Attainment in standard tensor Ky Fan trace maximization with eigentube optimality**
(`\label{theotrace}`, `\eqref{maxtrace1}`, `\eqref{teig1}`): when `d ≤ m` and `p ≠ 0`, there exist
`V : Fin p → Matrix (Fin m) (Fin d) ℝ` and f-diagonal `D : Fin p → Matrix (Fin d) (Fin d) ℝ`
attaining the Ky Fan upper bound and satisfying `tMul A V = tMul V D` as well as
`IsEigentubePair A (tComplexOfReal (tLateralSlice V j)) (tComplexOfReal (spatialEigentube hA _))`
for all `j : Fin d`. -/
theorem exists_max_tFTrace_stiefel_with_eigentube {m d p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (hd : d ≤ m) :
    ∃ (V : Fin p → Matrix (Fin m) (Fin d) ℝ) (D : Fin p → Matrix (Fin d) (Fin d) ℝ),
      tMul (tTranspose V) V = tIdentity (Fin d) p ℝ ∧
      tFTrace (tMul (tMul (tTranspose V) A) V) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).eigenvalues₀
              (Fin.cast (Fintype.card_fin m).symm j) ∧
      IsFDiagonal D ∧
      tMul A V = tMul V D ∧
      ∀ j : Fin d,
        IsEigentubePair A
          (tComplexOfReal (tLateralSlice V j))
          (tComplexOfReal (spatialEigentube hA ⟨j.1, lt_of_lt_of_le j.2 hd⟩)) := by
  obtain ⟨V, D, hV, htr, hD, hAV, hVlat⟩ :=
    exists_max_tFTrace_gen_stiefel_with_eigentube hA isTPD_tIdentity hd
  have hV' : tMul (tTranspose V) V = tIdentity (Fin d) p ℝ := by
    simpa only [tMul_tIdentity] using hV
  have hAV' : tMul A V = tMul V D := by
    simpa only [tIdentity_tMul] using hAV
  have hgen1 (ξ : Fin p) :
      (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).genEigenvalues₀
          ((isTPD_tIdentity (m := Fin m) (p := p)).posDef ξ) =
        (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).eigenvalues₀ := by
    have hcongr :
        (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).genEigenvalues₀
            ((isTPD_tIdentity (m := Fin m) (p := p)).posDef ξ) =
          (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).genEigenvalues₀
            (Matrix.PosDef.one : (1 : Matrix (Fin m) (Fin m) ℂ).PosDef) := by
      congr 1; exact tFftReal_tIdentity ξ
    exact hcongr.trans (IsHermitian.genEigenvalues₀_one _)
  refine ⟨V, D, hV', ?_, hD, hAV', fun j ↦ ?_⟩
  · rw [htr]; congr 1
    exact Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [hgen1 ξ]
  · rw [isEigentubePair_iff]
    have hlat := hVlat j
    rw [tIdentity_tMul] at hlat
    have hgen_eq :
        spatialGenEigentube hA isTPD_tIdentity ⟨j.1, lt_of_lt_of_le j.2 hd⟩ =
          spatialEigentube hA ⟨j.1, lt_of_lt_of_le j.2 hd⟩ := by
      rw [spatialGenEigentube_def, spatialEigentube_def]
      congr 2; funext ξ; ext r c
      simp only [Matrix.of_apply, genEigentube_apply, eigentube_apply, hgen1 ξ]
    rw [hgen_eq] at hlat
    have hlatc := congrArg tComplexOfReal hlat
    rwa [tComplexOfReal_tMul, tComplexOfReal_tMul] at hlatc

/-! ### 3. Generalized Tensor Ky Fan Trace Minimization (Section 3.4 Closing Remark) -/

/-- **Lower bound in generalized tensor Ky Fan trace minimization** (t-symmetric `A`,
T-PD `B`). -/
theorem min_tFTrace_gen_stiefel_le_of_isTSymmetric {m d p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (hB : IsTPD B)
    {V : Fin p → Matrix (Fin m) (Fin d) ℝ}
    (hVB : tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).genEigenvalues₀ (hB.posDef ξ)
            (Fin.cast (Fintype.card_fin m).symm j) ≤
      tFTrace (tMul (tMul (tTranspose V) A) V) := by
  rw [tFTrace_tTranspose_tMul_tMul_eq_inv_mul_sum_re_trace]
  have hVB_slice := (tMul_tTranspose_tMul_eq_tIdentity_iff B V).mp hVB
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_) hp_nonneg
  let hAξ := isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ
  exact hAξ.sum_smallest_genEigenvalues₀_le_re_trace_conjTranspose_mul_mul
    (hB.posDef ξ) (hVB_slice ξ)

/-- **Lower bound in generalized tensor Ky Fan trace minimization** (Section 3.4 closing remark). -/
theorem min_tFTrace_gen_stiefel_le {m d p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPD A) (hB : IsTPD B)
    {V : Fin p → Matrix (Fin m) (Fin d) ℝ}
    (hVB : tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).genEigenvalues₀
            (hB.posDef ξ) (Fin.cast (Fintype.card_fin m).symm j) ≤
      tFTrace (tMul (tMul (tTranspose V) A) V) :=
  min_tFTrace_gen_stiefel_le_of_isTSymmetric hA.isTSymmetric hB hVB

/-- **Attainment in generalized tensor Ky Fan trace minimization** (t-symmetric `A`,
T-PD `B`). -/
theorem exists_min_tFTrace_gen_stiefel_of_isTSymmetric {m d p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (hB : IsTPD B) (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ ∧
      tFTrace (tMul (tMul (tTranspose V) A) V) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).genEigenvalues₀ (hB.posDef ξ)
              (Fin.cast (Fintype.card_fin m).symm j) := by
  obtain ⟨V, hVB, hVA⟩ := exists_slice_genKyFan_min
    (tFftReal A) (tFftReal B)
    (isTSymmetric_iff_tFftReal_isHermitian.mp hA) hB.posDef
    (fun ξ ↦ (isConjSymmFreq_tFftReal A ξ).symm)
    (fun ξ ↦ (isConjSymmFreq_tFftReal B ξ).symm) hd
  refine ⟨V, (tMul_tTranspose_tMul_eq_tIdentity_iff B V).mpr hVB, ?_⟩
  rw [tFTrace_tTranspose_tMul_tMul_eq_inv_mul_sum_re_trace]
  congr 1
  exact Finset.sum_congr rfl fun ξ _ ↦ hVA ξ

/-- **Attainment in generalized tensor Ky Fan trace minimization** (Section 3.4 closing remark). -/
theorem exists_min_tFTrace_gen_stiefel {m d p : ℕ} [NeZero p]
    {A B : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPD A) (hB : IsTPD B) (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ ∧
      tFTrace (tMul (tMul (tTranspose V) A) V) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).genEigenvalues₀
              (hB.posDef ξ) (Fin.cast (Fintype.card_fin m).symm j) :=
  exists_min_tFTrace_gen_stiefel_of_isTSymmetric hA.isTSymmetric hB hd

end Papers.arxiv_2601_00729
