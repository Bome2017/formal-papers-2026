module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307
   (v1, 2026-04-16), https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15307.Defs

/-!
# Latent Distance Parameterizations and Full-Fiber Block Compression

Formalization of the `(3, 12)` active-residue specialization from Section 3, the general
active--latent mixed-product formulas and latent distance parameterizations from Section 4, and
the restricted-lift and full-fiber block-compression upper bounds from Sections 5.1--5.2 of Kasai,
"Heuristic Search for Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes"
(`arXiv:2604.15307v1`).

## Main declarations

* `(3, 12)` orthogonality & active--latent mixed products:
  `APMFamily.toCSSDecomposition_orthog_of_psi_ne_three`,
  `APMFamily.HZBlock_mul_HXLatBlock_transpose`, `APMFamily.HXBlock_mul_HZLatBlock_transpose`,
  `APMFamily.HZ_mul_HXLat_transpose_block`, `APMFamily.HX_mul_HZLat_transpose_block`,
  `APMFamily.HZBlock_mul_HXLatBlock_transpose_three_six`.
* Latent distance parameterizations & bounds: `latentKernelSetX`, `latentKernelSetZ`,
  `distXLat_eq_min_latentKernel`, `distZLat_eq_min_latentKernel`, `latent_upper_X`,
  `latent_upper_Z`.
* General restricted-lift upper bounds: `restricted_lift_upper_X`,
  `restricted_lift_upper_X_nlat`, `restricted_lift_upper_Z`, `restricted_lift_upper_Z_nlat`.
* Block-constant subspaces & APM descent: `blockIndexEquiv`, `IsBlockConstant`,
  `blockConstantSubmodule`, `blockCompress`, `blockLift`, `multiBlockSubmodule`,
  `multiBlockCompress`, `multiBlockLift`, `hammingWeight_multiBlockLift`,
  `affineAPM_mulVec_mem_blockConstant`, `affineAPM_mulVec_blockLift`,
  `blockCompress_affineAPM_mulVec_blockLift`, `affineAPM_transpose_mulVec_blockLift`,
  `APMFamily.HX_mulVec_multiBlockLift`, `APMFamily.HZ_mulVec_multiBlockLift`,
  `APMFamily.multiBlockCompress_HX_mulVec_multiBlockLift`,
  `APMFamily.multiBlockCompress_HZ_mulVec_multiBlockLift`.
* Full-fiber block compression: `quotient_mulVec_HZ_eq_zero_iff`, `quotient_mulVec_HX_eq_zero_iff`,
  `full_fiber_upper_X`, `full_fiber_upper_X_nlat`, `full_fiber_upper_Z`,
  `full_fiber_upper_Z_nlat`.

## Source correspondence

* Section 3 (lines 368--381): `APMFamily.toCSSDecomposition_orthog_of_psi_ne_three`.
* Section 4: Lemma 4.1 and
  Proposition 4.2.
* Section 5:
  * Proposition 5.1: general restricted-lift bounds.
  * Subsection 5.1 (`\label{sec:classical-mblock-en}`, Lemma 5.2 `\label{lem:apm-descent-en}`).
  * Subsection 5.2 (`\label{sec:full-fiber-block-en}`, Lemma 5.3
    `\label{lem:nonlatent-compression-en}`, Proposition 5.4 `\label{prop:nonlatent-upper-en}`).

## Formalization Notes

* Lemma 4.1 (`\label{lem:latent-mixed-product-en}`, `arXiv:2604.15307v1`, `ub_en.tex` line 403)
  states `[H_Z \tilde{H}_X^{\mathsf T}]_{i,\ell} = \Psi_{(J+\ell-i)\bmod (L/2)}^{\mathsf T}`.
  Since `(\hat{H}_Z)_{i,j} = G_{i-j}^{\mathsf T}` and `(\hat{H}_X)_{k,j} = F_{j-k}`, the `(i, \ell)`
  block of `H_Z \tilde{H}_X^{\mathsf T}` has residue `i - (J + \ell) \pmod{L/2}` rather than
  `(J + \ell) - i \pmod{L/2}`. In the concrete `(3, 12)` (`M = 6, J = 3`) family where
  `\Psi_r = 0` for all `r \ne 3`, both residues agree because `-3 \equiv 3 \pmod 6`
  (`APMFamily.HZBlock_mul_HXLatBlock_transpose_three_six`).
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

private lemma neZero_of_eq_mul_right {P m Q : ℕ} [NeZero P] (hP : P = m * Q) : NeZero Q :=
  ⟨fun hQ ↦ NeZero.ne P (by simp [hP, hQ])⟩

private lemma isUnit_cast {P m Q : ℕ} (hP : P = m * Q) {a : ZMod P} (ha : IsUnit a) :
    IsUnit (ZMod.cast a : ZMod Q) := by
  simpa using ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))

private lemma colEquiv_eq_finProdFinEquiv (M P : ℕ) (b : Fin 2) (j : Fin M) (p : Fin P) :
    colEquiv M P (b, j, p) = finProdFinEquiv (finProdFinEquiv (b, j), p) := by
  fin_cases b
  · ext; simp [colEquiv_zero]; ring
  · ext; simp [colEquiv_one]; ring

private lemma permMatrix_mulVec_apply {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (σ : Equiv.Perm α) (v : α → R) (i : α) :
    (σ.permMatrix R *ᵥ v) i = v (σ i) := by
  simp [Matrix.mulVec, dotProduct, PEquiv.toMatrix_apply]

private lemma hammingWeight_prod {α β : Type*} [Fintype α] [Fintype β]
    (x : α × β → ZMod 2) :
    hammingWeight x = ∑ a : α, hammingWeight (fun b ↦ x (a, b)) := by
  simp only [hammingWeight_def, Finset.card_filter, Fintype.sum_prod_type]

private lemma hammingWeight_multi_scale {N P Q : ℕ} (w : ℕ)
    (Φ : (Fin Q → ZMod 2) → (Fin P → ZMod 2))
    (hΦ : ∀ uBar : Fin Q → ZMod 2, hammingWeight (Φ uBar) = w * hammingWeight uBar)
    (Ψ : (Fin (N * Q) → ZMod 2) → (Fin (N * P) → ZMod 2))
    (hΨ : ∀ y k p, Ψ y (finProdFinEquiv (k, p)) = Φ (fun t ↦ y (finProdFinEquiv (k, t))) p)
    (y : Fin (N * Q) → ZMod 2) :
    hammingWeight (Ψ y) = w * hammingWeight y := by
  rw [← hammingWeight_comp_equiv finProdFinEquiv, hammingWeight_prod]
  have hblock : ∀ k : Fin N,
      hammingWeight (fun p : Fin P ↦ (Ψ y ∘ finProdFinEquiv) (k, p)) =
        w * hammingWeight (fun t : Fin Q ↦ y (finProdFinEquiv (k, t))) := by
    intro k
    have hslice : (fun p : Fin P ↦ (Ψ y ∘ finProdFinEquiv) (k, p)) =
        Φ (fun t ↦ y (finProdFinEquiv (k, t))) := by
      ext p; exact hΨ y k p
    rw [hslice, hΦ]
  have hy : (∑ k : Fin N, hammingWeight (fun t : Fin Q ↦ y (finProdFinEquiv (k, t)))) =
      hammingWeight y := by
    rw [← hammingWeight_comp_equiv finProdFinEquiv, hammingWeight_prod]
    rfl
  simp_rw [hblock]
  rw [← Finset.mul_sum, hy]

private lemma fin_natCast_zmod' {m : ℕ} [NeZero m] (i : Fin m) :
    (i.val : ZMod m) = ZMod.finEquiv m i := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    rfl

/-! ### Section 3 `(3, 12)` specialization and Section 4 active--latent mixed products -/

namespace APMFamily

variable {M P : ℕ} [NeZero M] [NeZero P]

/-- In the `(J, L) = (3, 12)` (`M = 6`) concrete APM template, vanishing of `\Psi_r` for all
residues `r \ne 3` in `\mathbb{Z}_6` implies CSS orthogonality `H_X H_Z^{\mathsf T} = 0`. -/
theorem toCSSDecomposition_orthog_of_psi_ne_three (C : APMFamily 6 P)
    (hpsi : ∀ r : ZMod 6, r ≠ 3 → C.psi r = 0) :
    (C.toCSSDecomposition 3 (by decide)).HX *
      (C.toCSSDecomposition 3 (by decide)).HZ.transpose = 0 := by
  rw [C.toCSSDecomposition_orthog_iff 3 (by decide)]
  intro r hr
  apply hpsi
  rintro rfl
  exact three_not_mem_activeResidues_six_three hr

/-- Each `(i, l)` block of `H_Z \tilde{H}_X^{\mathsf T}` equals
`(\Psi_{i - (J + l)})^{\mathsf T}` (repaired sign in the residue index). -/
theorem HZBlock_mul_HXLatBlock_transpose (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (i : Fin J) (l : Fin (M - J)) (r s : Fin P) :
    (C.HZBlock J hJ * (C.HXLatBlock J hJ).transpose) (i, r) (l, s) =
      (C.psi ((i.val : ZMod M) - ((J : ZMod M) + (l.val : ZMod M))))ᵀ r s := by
  have hmul : (C.HZBlock J hJ * (C.HXLatBlock J hJ).transpose) (i, r) (l, s) =
      (C.HXHatBlock * C.HZHatBlock.transpose)
        (Fin.cast (Nat.add_sub_of_le hJ) (Fin.natAdd J l), s) (Fin.castLE hJ i, r) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, HZBlock_apply, HXLatBlock_apply]
    exact Finset.sum_congr rfl fun col _ ↦ mul_comm _ _
  rw [hmul, C.HXHatBlock_mul_HZHatBlock_transpose _ _ s r, Matrix.transpose_apply]
  have hi' : ((Fin.castLE hJ i).val : ZMod M) = (i.val : ZMod M) := by simp
  have hk' : ((Fin.cast (Nat.add_sub_of_le hJ) (Fin.natAdd J l)).val : ZMod M) =
      (J : ZMod M) + (l.val : ZMod M) := by simp [Nat.cast_add]
  rw [hi', hk']

/-- Each `(i, l)` block of `H_X \tilde{H}_Z^{\mathsf T}` equals `\Psi_{J + l - i}`. -/
theorem HXBlock_mul_HZLatBlock_transpose (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (i : Fin J) (l : Fin (M - J)) (r s : Fin P) :
    (C.HXBlock J hJ * (C.HZLatBlock J hJ).transpose) (i, r) (l, s) =
      C.psi (((J : ZMod M) + (l.val : ZMod M)) - (i.val : ZMod M)) r s := by
  have hmul : (C.HXBlock J hJ * (C.HZLatBlock J hJ).transpose) (i, r) (l, s) =
      (C.HXHatBlock * C.HZHatBlock.transpose)
        (Fin.castLE hJ i, r) (Fin.cast (Nat.add_sub_of_le hJ) (Fin.natAdd J l), s) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, HXBlock_apply, HZLatBlock_apply]
  rw [hmul, C.HXHatBlock_mul_HZHatBlock_transpose _ _ r s]
  have hi' : ((Fin.castLE hJ i).val : ZMod M) = (i.val : ZMod M) := by simp
  have hk' : ((Fin.cast (Nat.add_sub_of_le hJ) (Fin.natAdd J l)).val : ZMod M) =
      (J : ZMod M) + (l.val : ZMod M) := by simp [Nat.cast_add]
  rw [hi', hk']

/-- Flat matrix entry formula for each `(i, l)` block of `H_Z \tilde{H}_X^{\mathsf T}`. -/
theorem HZ_mul_HXLat_transpose_block (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (i : Fin J) (l : Fin (M - J)) (r s : Fin P) :
    ((C.toCSSDecomposition J hJ).HZ * (C.toCSSDecomposition J hJ).HXLat.transpose)
        (activeRowEquiv J P (i, r)) (latentRowEquiv M J P (l, s)) =
      (C.psi ((i.val : ZMod M) - ((J : ZMod M) + (l.val : ZMod M))))ᵀ r s := by
  calc ((C.toCSSDecomposition J hJ).HZ * (C.toCSSDecomposition J hJ).HXLat.transpose)
        (activeRowEquiv J P (i, r)) (latentRowEquiv M J P (l, s))
      = ∑ col : Fin (2 * M * P), C.HZBlock J hJ (i, r) ((colEquiv M P).symm col) *
          C.HXLatBlock J hJ (l, s) ((colEquiv M P).symm col) := by
        simp only [toCSSDecomposition_HZ, toCSSDecomposition_HXLat, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    _ = ∑ col : Fin 2 × Fin M × Fin P,
          C.HZBlock J hJ (i, r) col * C.HXLatBlock J hJ (l, s) col :=
        Fintype.sum_equiv (colEquiv M P).symm _ _ fun _ ↦ rfl
    _ = (C.psi ((i.val : ZMod M) - ((J : ZMod M) + (l.val : ZMod M))))ᵀ r s :=
        C.HZBlock_mul_HXLatBlock_transpose J hJ i l r s

/-- Flat matrix entry formula for each `(i, l)` block of `H_X \tilde{H}_Z^{\mathsf T}`. -/
theorem HX_mul_HZLat_transpose_block (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (i : Fin J) (l : Fin (M - J)) (r s : Fin P) :
    ((C.toCSSDecomposition J hJ).HX * (C.toCSSDecomposition J hJ).HZLat.transpose)
        (activeRowEquiv J P (i, r)) (latentRowEquiv M J P (l, s)) =
      C.psi (((J : ZMod M) + (l.val : ZMod M)) - (i.val : ZMod M)) r s := by
  calc ((C.toCSSDecomposition J hJ).HX * (C.toCSSDecomposition J hJ).HZLat.transpose)
        (activeRowEquiv J P (i, r)) (latentRowEquiv M J P (l, s))
      = ∑ col : Fin (2 * M * P), C.HXBlock J hJ (i, r) ((colEquiv M P).symm col) *
          C.HZLatBlock J hJ (l, s) ((colEquiv M P).symm col) := by
        simp only [toCSSDecomposition_HX, toCSSDecomposition_HZLat, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    _ = ∑ col : Fin 2 × Fin M × Fin P,
          C.HXBlock J hJ (i, r) col * C.HZLatBlock J hJ (l, s) col :=
        Fintype.sum_equiv (colEquiv M P).symm _ _ fun _ ↦ rfl
    _ = C.psi (((J : ZMod M) + (l.val : ZMod M)) - (i.val : ZMod M)) r s :=
        C.HXBlock_mul_HZLatBlock_transpose J hJ i l r s

/-- In the `(3, 12)` (`M = 6, J = 3`) specialization where `\Psi_r = 0` for all `r \ne 3`,
`[H_Z \tilde{H}_X^{\mathsf T}]_{i, l}` also equals `(\Psi_{3 + l - i})^{\mathsf T}` because `-3 = 3`
in `\mathbb{Z}_6`. -/
theorem HZBlock_mul_HXLatBlock_transpose_three_six (C : APMFamily 6 P)
    (hpsi : ∀ r : ZMod 6, r ≠ 3 → C.psi r = 0)
    (i : Fin 3) (l : Fin (6 - 3)) (r s : Fin P) :
    (C.HZBlock 3 (by decide) * (C.HXLatBlock 3 (by decide)).transpose) (i, r) (l, s) =
      (C.psi (((3 : ZMod 6) + (l.val : ZMod 6)) - (i.val : ZMod 6)))ᵀ r s := by
  rw [C.HZBlock_mul_HXLatBlock_transpose 3 (by decide) i l r s]
  set d : ZMod 6 := ((3 : ZMod 6) + (l.val : ZMod 6)) - (i.val : ZMod 6)
  have hneg : (i.val : ZMod 6) - ((3 : ZMod 6) + (l.val : ZMod 6)) = -d := by
    simp only [d]; ring
  simp only [Nat.cast_ofNat] at hneg ⊢
  rw [hneg]
  have hpsi_eq : C.psi (-d) = C.psi d := by
    by_cases hd : d = 3
    · rw [hd, show -(3 : ZMod 6) = 3 from by decide]
    · have hnd : -d ≠ 3 := fun h ↦ hd (by
        calc d = -(-d) := (neg_neg d).symm
          _ = -(3 : ZMod 6) := by rw [h]
          _ = 3 := by decide)
      rw [hpsi (-d) hnd, hpsi d hd]
  rw [hpsi_eq]

end APMFamily

/-! ### Latent upper bounds from mixed-product kernels -/

section LatentUpper

variable {rX rXLat rZ rZLat n : ℕ}

/-- Feasible latent coefficient set
`\mathcal{L}_X = \{v : H_Z \tilde{H}_X^{\mathsf T} v = 0,\ v^{\mathsf T} \tilde{H}_X \notin
C_X^\perp\}`. -/
def latentKernelSetX (C : CSSDecomposition rX rXLat rZ rZLat n) :
    Set (Fin rXLat → ZMod 2) :=
  {v | (C.HZ * C.HXLat.transpose) *ᵥ v = 0 ∧ v ᵥ* C.HXLat ∉ C.HX.generatedBy}

/-- Feasible latent coefficient set
`\mathcal{L}_Z = \{v : H_X \tilde{H}_Z^{\mathsf T} v = 0,\ v^{\mathsf T} \tilde{H}_Z \notin
C_Z^\perp\}`. -/
def latentKernelSetZ (C : CSSDecomposition rX rXLat rZ rZLat n) :
    Set (Fin rZLat → ZMod 2) :=
  {v | (C.HX * C.HZLat.transpose) *ᵥ v = 0 ∧ v ᵥ* C.HZLat ∉ C.HZ.generatedBy}

/-- Membership characterization for `latentKernelSetX`. -/
@[simp]
theorem mem_latentKernelSetX_iff (C : CSSDecomposition rX rXLat rZ rZLat n)
    (v : Fin rXLat → ZMod 2) :
    v ∈ latentKernelSetX C ↔
      (C.HZ * C.HXLat.transpose) *ᵥ v = 0 ∧ v ᵥ* C.HXLat ∉ C.HX.generatedBy :=
  Iff.rfl

/-- Membership characterization for `latentKernelSetZ`. -/
@[simp]
theorem mem_latentKernelSetZ_iff (C : CSSDecomposition rX rXLat rZ rZLat n)
    (v : Fin rZLat → ZMod 2) :
    v ∈ latentKernelSetZ C ↔
      (C.HX * C.HZLat.transpose) *ᵥ v = 0 ∧ v ᵥ* C.HZLat ∉ C.HZ.generatedBy :=
  Iff.rfl

private lemma image_latentKernelSet_aux {rA rL rB n : ℕ}
    (HA : Matrix (Fin rA) (Fin n) (ZMod 2))
    (HL : Matrix (Fin rL) (Fin n) (ZMod 2))
    (HB : Matrix (Fin rB) (Fin n) (ZMod 2)) :
    (fun v : Fin rL → ZMod 2 ↦ v ᵥ* HL) ''
        {v | (HB * HL.transpose) *ᵥ v = 0 ∧ v ᵥ* HL ∉ HA.generatedBy} =
      {x | HB *ᵥ x = 0 ∧ x ∉ HA.generatedBy} ∩ (HL.generatedBy : Set (Fin n → ZMod 2)) := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
    Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨v, ⟨hker, hrow⟩, rfl⟩
    refine ⟨⟨?_, hrow⟩, v, rfl⟩
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    exact hker
  · rintro ⟨⟨hker, hrow⟩, v, rfl⟩
    refine ⟨v, ⟨?_, hrow⟩, rfl⟩
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    exact hker

/-- Exact parameterization of the latent `X` distance `d_X^{(\mathrm{lat})}` over the mixed-product
kernel `H_Z \tilde{H}_X^{\mathsf T} v = 0` outside `C_X^\perp`. -/
theorem distXLat_eq_min_latentKernel (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distXLat =
      sInf ((fun v : Fin rXLat → ZMod 2 ↦ (hammingWeight (v ᵥ* C.HXLat) : ℕ∞)) ''
        latentKernelSetX C) := by
  have himg : (fun v : Fin rXLat → ZMod 2 ↦ v ᵥ* C.HXLat) '' latentKernelSetX C =
      C.logicalRepsX ∩ (C.HXLat.generatedBy : Set (Fin n → ZMod 2)) := by
    have h := image_latentKernelSet_aux C.HX C.HXLat C.HZ
    have hreps : C.logicalRepsX = {x | C.HZ *ᵥ x = 0 ∧ x ∉ C.HX.generatedBy} := by
      ext x; exact C.mem_logicalRepsX_iff x
    rwa [← hreps] at h
  rw [C.distXLat_def, ← himg, minWeight_def, ← Set.image_comp]
  rfl

/-- Exact parameterization of the latent `Z` distance `d_Z^{(\mathrm{lat})}` over the mixed-product
kernel `H_X \tilde{H}_Z^{\mathsf T} v = 0` outside `C_Z^\perp`. -/
theorem distZLat_eq_min_latentKernel (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distZLat =
      sInf ((fun v : Fin rZLat → ZMod 2 ↦ (hammingWeight (v ᵥ* C.HZLat) : ℕ∞)) ''
        latentKernelSetZ C) := by
  have himg : (fun v : Fin rZLat → ZMod 2 ↦ v ᵥ* C.HZLat) '' latentKernelSetZ C =
      C.logicalRepsZ ∩ (C.HZLat.generatedBy : Set (Fin n → ZMod 2)) := by
    have h := image_latentKernelSet_aux C.HZ C.HZLat C.HX
    have hreps : C.logicalRepsZ = {z | C.HX *ᵥ z = 0 ∧ z ∉ C.HZ.generatedBy} := by
      ext z; exact C.mem_logicalRepsZ_iff z
    rwa [← hreps] at h
  rw [C.distZLat_def, ← himg, minWeight_def, ← Set.image_comp]
  rfl

/-- Every feasible latent `X` coefficient vector `v` with `H_Z \tilde{H}_X^{\mathsf T} v = 0` and
`v^{\mathsf T} \tilde{H}_X \notin C_X^\perp` upper-bounds both `d_X^{(\mathrm{lat})}` and `d_X`
by `\mathrm{wt}(v^{\mathsf T} \tilde{H}_X)`. -/
theorem latent_upper_X (C : CSSDecomposition rX rXLat rZ rZLat n)
    {v : Fin rXLat → ZMod 2}
    (hker : (C.HZ * C.HXLat.transpose) *ᵥ v = 0)
    (hrow : v ᵥ* C.HXLat ∉ C.HX.generatedBy) :
    C.distXLat ≤ hammingWeight (v ᵥ* C.HXLat) ∧
      C.distX ≤ hammingWeight (v ᵥ* C.HXLat) := by
  have hlat : C.distXLat ≤ hammingWeight (v ᵥ* C.HXLat) := by
    rw [distXLat_eq_min_latentKernel]
    exact sInf_le ⟨v, ⟨hker, hrow⟩, rfl⟩
  exact ⟨hlat, le_trans C.distX_le_distXLat hlat⟩

/-- Every feasible latent `Z` coefficient vector `v` with `H_X \tilde{H}_Z^{\mathsf T} v = 0` and
`v^{\mathsf T} \tilde{H}_Z \notin C_Z^\perp` upper-bounds both `d_Z^{(\mathrm{lat})}` and `d_Z`
by `\mathrm{wt}(v^{\mathsf T} \tilde{H}_Z)`. -/
theorem latent_upper_Z (C : CSSDecomposition rX rXLat rZ rZLat n)
    {v : Fin rZLat → ZMod 2}
    (hker : (C.HX * C.HZLat.transpose) *ᵥ v = 0)
    (hrow : v ᵥ* C.HZLat ∉ C.HZ.generatedBy) :
    C.distZLat ≤ hammingWeight (v ᵥ* C.HZLat) ∧
      C.distZ ≤ hammingWeight (v ᵥ* C.HZLat) := by
  have hlat : C.distZLat ≤ hammingWeight (v ᵥ* C.HZLat) := by
    rw [distZLat_eq_min_latentKernel]
    exact sInf_le ⟨v, ⟨hker, hrow⟩, rfl⟩
  exact ⟨hlat, le_trans C.distZ_le_distZLat hlat⟩

end LatentUpper

/-! ### General restricted-lift upper bounds -/

section RestrictedLift

variable {rX rXLat rZ rZLat n : ℕ}

/-- Restricted-lift overall `X` distance upper bound: if `H_Z \Phi_X(\bar{x})^{\mathsf T} = 0`
and `\Phi_X(\bar{x}) \notin \mathrm{Row}(H_X)`, then `d_X \le \mathrm{wt}(\Phi_X(\bar{x}))`. -/
theorem restricted_lift_upper_X (C : CSSDecomposition rX rXLat rZ rZLat n)
    {rX' : ℕ} (PhiX : (Fin rX' → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    {xBar : Fin rX' → ZMod 2}
    (hker : C.HZ *ᵥ PhiX xBar = 0)
    (hrow : PhiX xBar ∉ C.HX.generatedBy) :
    C.distX ≤ hammingWeight (PhiX xBar) :=
  C.distX_le_of_mem ((C.mem_logicalRepsX_iff (PhiX xBar)).mpr ⟨hker, hrow⟩)

/-- Restricted-lift non-latent `X` distance upper bound: if in addition
`\Phi_X(\bar{x}) \notin \mathrm{Row}(\tilde{H}_X)`, then
`d_X^{(\mathrm{nlat})} \le \mathrm{wt}(\Phi_X(\bar{x}))`. -/
theorem restricted_lift_upper_X_nlat (C : CSSDecomposition rX rXLat rZ rZLat n)
    {rX' : ℕ} (PhiX : (Fin rX' → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    {xBar : Fin rX' → ZMod 2}
    (hker : C.HZ *ᵥ PhiX xBar = 0)
    (hrow : PhiX xBar ∉ C.HX.generatedBy)
    (hnlat : PhiX xBar ∉ C.HXLat.generatedBy) :
    C.distXNLat ≤ hammingWeight (PhiX xBar) :=
  C.distXNLat_le_of_mem ((C.mem_logicalRepsX_iff (PhiX xBar)).mpr ⟨hker, hrow⟩) hnlat

/-- Restricted-lift overall `Z` distance upper bound: if `H_X \Phi_Z(\bar{z})^{\mathsf T} = 0`
and `\Phi_Z(\bar{z}) \notin \mathrm{Row}(H_Z)`, then `d_Z \le \mathrm{wt}(\Phi_Z(\bar{z}))`. -/
theorem restricted_lift_upper_Z (C : CSSDecomposition rX rXLat rZ rZLat n)
    {rZ' : ℕ} (PhiZ : (Fin rZ' → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    {zBar : Fin rZ' → ZMod 2}
    (hker : C.HX *ᵥ PhiZ zBar = 0)
    (hrow : PhiZ zBar ∉ C.HZ.generatedBy) :
    C.distZ ≤ hammingWeight (PhiZ zBar) :=
  C.distZ_le_of_mem ((C.mem_logicalRepsZ_iff (PhiZ zBar)).mpr ⟨hker, hrow⟩)

/-- Restricted-lift non-latent `Z` distance upper bound: if in addition
`\Phi_Z(\bar{z}) \notin \mathrm{Row}(\tilde{H}_Z)`, then
`d_Z^{(\mathrm{nlat})} \le \mathrm{wt}(\Phi_Z(\bar{z}))`. -/
theorem restricted_lift_upper_Z_nlat (C : CSSDecomposition rX rXLat rZ rZLat n)
    {rZ' : ℕ} (PhiZ : (Fin rZ' → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    {zBar : Fin rZ' → ZMod 2}
    (hker : C.HX *ᵥ PhiZ zBar = 0)
    (hrow : PhiZ zBar ∉ C.HZ.generatedBy)
    (hnlat : PhiZ zBar ∉ C.HZLat.generatedBy) :
    C.distZNLat ≤ hammingWeight (PhiZ zBar) :=
  C.distZNLat_le_of_mem ((C.mem_logicalRepsZ_iff (PhiZ zBar)).mpr ⟨hker, hrow⟩) hnlat

end RestrictedLift

/-! ### Block-constant quotient and APM descent -/

/-- Equivalence decomposing `Fin P` into quotient residue `t : Fin Q` and fiber index
`j : Fin m` via `(t, j) \mapsto t + j Q` when `P = m * Q`. -/
def blockIndexEquiv {P m Q : ℕ} (hP : P = m * Q) : Fin Q × Fin m ≃ Fin P :=
  (Equiv.prodComm (Fin Q) (Fin m)).trans (finProdFinEquiv.trans (finCongr hP.symm))

/-- Forward evaluation of `blockIndexEquiv`. -/
theorem blockIndexEquiv_apply {P m Q : ℕ} (hP : P = m * Q) (t : Fin Q) (j : Fin m) :
    blockIndexEquiv hP (t, j) = ⟨t.val + Q * j.val, by
      rw [hP]; exact (finProdFinEquiv (j, t)).isLt⟩ := by
  unfold blockIndexEquiv; rfl

/-- Inverse evaluation of `blockIndexEquiv`. -/
@[simp]
theorem blockIndexEquiv_symm_apply {P m Q : ℕ} (hP : P = m * Q) (p : Fin P) :
    (blockIndexEquiv hP).symm p = ((finCongr hP p).modNat, (finCongr hP p).divNat) := by
  unfold blockIndexEquiv; rfl

/-- A vector `x : Fin P \to \mathbb{F}_2` is `m`-block constant (for `P = m * Q`) if it is
constant on every coset `[t]_m = \{t + j Q : 0 \le j < m\}`. -/
def IsBlockConstant {P m Q : ℕ} (hP : P = m * Q) (x : Fin P → ZMod 2) : Prop :=
  ∀ (t : Fin Q) (j₁ j₂ : Fin m),
    x (blockIndexEquiv hP (t, j₁)) = x (blockIndexEquiv hP (t, j₂))

/-- The `m`-block-constant subspace `U_m(P) \subseteq \mathbb{F}_2^P`. -/
def blockConstantSubmodule {P m Q : ℕ} (hP : P = m * Q) :
    Submodule (ZMod 2) (Fin P → ZMod 2) where
  carrier := {x | IsBlockConstant hP x}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy t j₁ j₂ := by simp [hx t j₁ j₂, hy t j₁ j₂]
  smul_mem' c _ hx t j₁ j₂ := by simp [hx t j₁ j₂]

/-- Membership characterization for `blockConstantSubmodule`. -/
@[simp]
theorem mem_blockConstantSubmodule_iff {P m Q : ℕ} (hP : P = m * Q) (x : Fin P → ZMod 2) :
    x ∈ blockConstantSubmodule hP ↔ IsBlockConstant hP x :=
  Iff.rfl

private lemma pos_left_of_neZero_mul {P m Q : ℕ} [NeZero P] (hP : P = m * Q) : 0 < m :=
  Nat.pos_of_ne_zero fun hm ↦ NeZero.ne P (by simp [hP, hm])

/-- Single-block compression map `\pi_m : \mathbb{F}_2^P \to \mathbb{F}_2^Q`, sending `x` to
`t \mapsto x_t`. -/
def blockCompress {P m Q : ℕ} [NeZero P] (hP : P = m * Q) :
    (Fin P → ZMod 2) →ₗ[ZMod 2] (Fin Q → ZMod 2) where
  toFun x t := x (blockIndexEquiv hP (t, ⟨0, pos_left_of_neZero_mul hP⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Single-block lift map `\iota_m : \mathbb{F}_2^Q \to \mathbb{F}_2^P`, replicating `\bar{x}_t`
across the coset `[t]_m`. -/
def blockLift {P m Q : ℕ} (hP : P = m * Q) :
    (Fin Q → ZMod 2) →ₗ[ZMod 2] (Fin P → ZMod 2) where
  toFun xBar p := xBar ((blockIndexEquiv hP).symm p).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `blockLift` at a linear index. -/
@[simp]
theorem blockLift_apply {P m Q : ℕ} (hP : P = m * Q) (xBar : Fin Q → ZMod 2) (p : Fin P) :
    blockLift hP xBar p = xBar ((blockIndexEquiv hP).symm p).1 := by
  unfold blockLift; rfl

/-- Evaluation of `blockLift` at a coset coordinate `(t, j)`. -/
theorem blockLift_blockIndexEquiv {P m Q : ℕ} (hP : P = m * Q) (xBar : Fin Q → ZMod 2)
    (t : Fin Q) (j : Fin m) :
    blockLift hP xBar (blockIndexEquiv hP (t, j)) = xBar t := by
  simp

/-- Every lifted vector `blockLift hP xBar` is `m`-block constant. -/
theorem blockLift_mem_blockConstantSubmodule {P m Q : ℕ} (hP : P = m * Q)
    (xBar : Fin Q → ZMod 2) :
    blockLift hP xBar ∈ blockConstantSubmodule hP := by
  intro t j₁ j₂
  rw [blockLift_blockIndexEquiv, blockLift_blockIndexEquiv]

/-- Compressing a lifted vector recovers the original quotient vector. -/
@[simp]
theorem blockCompress_blockLift {P m Q : ℕ} [NeZero P] (hP : P = m * Q)
    (xBar : Fin Q → ZMod 2) :
    blockCompress hP (blockLift hP xBar) = xBar := by
  ext t; unfold blockCompress; simp

/-- Lifting a compressed `m`-block-constant vector recovers the original vector. -/
theorem blockLift_blockCompress_of_mem {P m Q : ℕ} [NeZero P] (hP : P = m * Q)
    {x : Fin P → ZMod 2} (hx : x ∈ blockConstantSubmodule hP) :
    blockLift hP (blockCompress hP x) = x := by
  ext p
  obtain ⟨⟨t, j⟩, rfl⟩ := (blockIndexEquiv hP).surjective p
  unfold blockCompress
  simp only [LinearMap.coe_mk, AddHom.coe_mk, blockLift_blockIndexEquiv]
  exact hx t ⟨0, _⟩ j

/-- Multi-block `m`-block-constant subspace `U_m(N P) \subseteq \mathbb{F}_2^{N P}` over `N`
blocks of length `P`. -/
def multiBlockSubmodule (N : ℕ) {P m Q : ℕ} (hP : P = m * Q) :
    Submodule (ZMod 2) (Fin (N * P) → ZMod 2) where
  carrier := {x | ∀ k : Fin N, (fun p : Fin P ↦ x (finProdFinEquiv (k, p))) ∈
    blockConstantSubmodule hP}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hx hy k := Submodule.add_mem _ (hx k) (hy k)
  smul_mem' c _ hx k := Submodule.smul_mem _ c (hx k)

/-- Membership characterization for `multiBlockSubmodule`. -/
@[simp]
theorem mem_multiBlockSubmodule_iff (N : ℕ) {P m Q : ℕ} (hP : P = m * Q)
    (x : Fin (N * P) → ZMod 2) :
    x ∈ multiBlockSubmodule N hP ↔
      ∀ k : Fin N, (fun p : Fin P ↦ x (finProdFinEquiv (k, p))) ∈ blockConstantSubmodule hP :=
  Iff.rfl

private def blockwiseMap (N A B : ℕ) (f : (Fin A → ZMod 2) →ₗ[ZMod 2] (Fin B → ZMod 2)) :
    (Fin (N * A) → ZMod 2) →ₗ[ZMod 2] (Fin (N * B) → ZMod 2) where
  toFun x idx :=
    let kb := finProdFinEquiv.symm idx
    f (fun a ↦ x (finProdFinEquiv (kb.1, a))) kb.2
  map_add' x y := by
    ext idx
    exact congrFun (map_add f (fun a ↦ x (finProdFinEquiv ((finProdFinEquiv.symm idx).1, a)))
      (fun a ↦ y (finProdFinEquiv ((finProdFinEquiv.symm idx).1, a)))) _
  map_smul' c x := by
    ext idx
    exact congrFun (map_smul f c (fun a ↦ x (finProdFinEquiv ((finProdFinEquiv.symm idx).1, a)))) _

/-- Multi-block compression map `\pi_{m, N} : \mathbb{F}_2^{N P} \to \mathbb{F}_2^{N Q}`. -/
def multiBlockCompress (N : ℕ) {P m Q : ℕ} [NeZero P] (hP : P = m * Q) :
    (Fin (N * P) → ZMod 2) →ₗ[ZMod 2] (Fin (N * Q) → ZMod 2) :=
  blockwiseMap N P Q (blockCompress hP)

/-- Multi-block lift map `\iota_{m, N} : \mathbb{F}_2^{N Q} \to \mathbb{F}_2^{N P}`. -/
def multiBlockLift (N : ℕ) {P m Q : ℕ} (hP : P = m * Q) :
    (Fin (N * Q) → ZMod 2) →ₗ[ZMod 2] (Fin (N * P) → ZMod 2) :=
  blockwiseMap N Q P (blockLift hP)

/-- Block-coordinate evaluation of `multiBlockCompress`. -/
theorem multiBlockCompress_finProdFinEquiv (N : ℕ) {P m Q : ℕ} [NeZero P] (hP : P = m * Q)
    (x : Fin (N * P) → ZMod 2) (k : Fin N) (t : Fin Q) :
    multiBlockCompress N hP x (finProdFinEquiv (k, t)) =
      blockCompress hP (fun p ↦ x (finProdFinEquiv (k, p))) t := by
  unfold multiBlockCompress blockwiseMap; dsimp; rw [Equiv.symm_apply_apply]

/-- Block-coordinate evaluation of `multiBlockLift`. -/
theorem multiBlockLift_finProdFinEquiv (N : ℕ) {P m Q : ℕ} (hP : P = m * Q)
    (xBar : Fin (N * Q) → ZMod 2) (k : Fin N) (p : Fin P) :
    multiBlockLift N hP xBar (finProdFinEquiv (k, p)) =
      blockLift hP (fun t ↦ xBar (finProdFinEquiv (k, t))) p := by
  unfold multiBlockLift blockwiseMap; dsimp; rw [Equiv.symm_apply_apply]

/-- Every multi-block lifted vector lies in `multiBlockSubmodule N hP`. -/
theorem multiBlockLift_mem_multiBlockSubmodule (N : ℕ) {P m Q : ℕ} (hP : P = m * Q)
    (xBar : Fin (N * Q) → ZMod 2) :
    multiBlockLift N hP xBar ∈ multiBlockSubmodule N hP := by
  intro k
  have hslice : (fun p : Fin P ↦ multiBlockLift N hP xBar (finProdFinEquiv (k, p))) =
      blockLift hP (fun t ↦ xBar (finProdFinEquiv (k, t))) := by
    ext p; exact multiBlockLift_finProdFinEquiv N hP xBar k p
  rw [hslice]
  exact blockLift_mem_blockConstantSubmodule hP _

/-- Compressing a multi-block lifted vector recovers the original quotient vector. -/
@[simp]
theorem multiBlockCompress_multiBlockLift (N : ℕ) {P m Q : ℕ} [NeZero P] (hP : P = m * Q)
    (xBar : Fin (N * Q) → ZMod 2) :
    multiBlockCompress N hP (multiBlockLift N hP xBar) = xBar := by
  ext idx
  obtain ⟨⟨k, t⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [multiBlockCompress_finProdFinEquiv]
  have hslice : (fun p : Fin P ↦ multiBlockLift N hP xBar (finProdFinEquiv (k, p))) =
      blockLift hP (fun t' ↦ xBar (finProdFinEquiv (k, t'))) := by
    ext p; exact multiBlockLift_finProdFinEquiv N hP xBar k p
  rw [hslice, blockCompress_blockLift]

/-- Lifting a compressed vector in `multiBlockSubmodule N hP` recovers the original vector. -/
theorem multiBlockLift_multiBlockCompress_of_mem (N : ℕ) {P m Q : ℕ} [NeZero P] (hP : P = m * Q)
    {x : Fin (N * P) → ZMod 2} (hx : x ∈ multiBlockSubmodule N hP) :
    multiBlockLift N hP (multiBlockCompress N hP x) = x := by
  ext idx
  obtain ⟨⟨k, p⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [multiBlockLift_finProdFinEquiv]
  have hslice : (fun t : Fin Q ↦ multiBlockCompress N hP x (finProdFinEquiv (k, t))) =
      blockCompress hP (fun p' ↦ x (finProdFinEquiv (k, p'))) := by
    ext t; exact multiBlockCompress_finProdFinEquiv N hP x k t
  rw [hslice, blockLift_blockCompress_of_mem hP (hx k)]

private lemma hammingWeight_coset_mask {P m Q : ℕ} (hP : P = m * Q)
    (p : Fin m → Prop) [DecidablePred p]
    (Φ : (Fin Q → ZMod 2) → (Fin P → ZMod 2))
    (hΦ : ∀ uBar t j, Φ uBar (blockIndexEquiv hP (t, j)) = if p j then uBar t else 0)
    (uBar : Fin Q → ZMod 2) :
    hammingWeight (Φ uBar) = (Finset.univ.filter p).card * hammingWeight uBar := by
  rw [← hammingWeight_comp_equiv (blockIndexEquiv hP), hammingWeight_prod]
  have hterm : ∀ t : Fin Q,
      hammingWeight (fun j : Fin m ↦ (Φ uBar ∘ blockIndexEquiv hP) (t, j)) =
        if uBar t ≠ 0 then (Finset.univ.filter p).card else 0 := by
    intro t
    by_cases ht : uBar t = 0
    · simp [ht, hΦ, Pi.zero_def]
    · rw [hammingWeight_def]
      simp only [Function.comp_apply, hΦ]
      have hfilt : (Finset.univ.filter fun j : Fin m ↦
          (if p j then uBar t else 0) ≠ 0) = Finset.univ.filter p := by
        ext j; by_cases hj : p j <;> simp [hj, ht]
      simp only [ht, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [hfilt]
  simp_rw [hterm, hammingWeight_def, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> ring

/-- Multi-block lift scales Hamming weight by `m`:
`\mathrm{wt}(\iota_{m, N}(\bar{x})) = m \, \mathrm{wt}(\bar{x})`. -/
theorem hammingWeight_multiBlockLift (N : ℕ) {P m Q : ℕ} (hP : P = m * Q)
    (xBar : Fin (N * Q) → ZMod 2) :
    hammingWeight (multiBlockLift N hP xBar) = m * hammingWeight xBar := by
  refine hammingWeight_multi_scale m (blockLift hP) (fun uBar ↦ ?_) (multiBlockLift N hP)
    (multiBlockLift_finProdFinEquiv N hP) xBar
  rw [hammingWeight_coset_mask hP (fun _ ↦ True) (blockLift hP)
    (fun uBar t j ↦ by simp) uBar]
  simp

/-! #### Descent of APMs on block-constant subspaces -/

private lemma affinePerm_blockIndexEquiv_fst {P m Q : ℕ} [NeZero P] [NeZero Q]
    (hP : P = m * Q) (a b : ZMod P) (ha : IsUnit a) (t : Fin Q) (j : Fin m) :
    ((blockIndexEquiv hP).symm (affinePerm P a b ha (blockIndexEquiv hP (t, j)))).1 =
      affinePerm Q (ZMod.cast a) (ZMod.cast b) (isUnit_cast hP ha) t := by
  let f : ZMod P →+* ZMod Q := ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q)
  set q : Fin P := affinePerm P a b ha (blockIndexEquiv hP (t, j))
  obtain ⟨⟨t', j'⟩, hq⟩ := (blockIndexEquiv hP).surjective q
  have hsymm : ((blockIndexEquiv hP).symm q).1 = t' := by
    rw [← hq, Equiv.symm_apply_apply]
  rw [hsymm]
  apply (ZMod.finEquiv Q).injective
  rw [← fin_natCast_zmod', ← fin_natCast_zmod']
  have hnat := natCast_affinePerm Q (ZMod.cast a) (ZMod.cast b) (isUnit_cast hP ha) t
  have hqval : (q.val : ZMod Q) = (t'.val : ZMod Q) := by
    have hval : q.val = t'.val + Q * j'.val := by rw [← hq, blockIndexEquiv_apply]
    rw [hval]; push_cast; simp
  have hpval : ((blockIndexEquiv hP (t, j)).val : ZMod Q) = (t.val : ZMod Q) := by
    rw [blockIndexEquiv_apply]; push_cast; simp
  have hcast : f (q.val : ZMod P) = (q.val : ZMod Q) := map_natCast f q.val
  have hcast_p : f ((blockIndexEquiv hP (t, j)).val : ZMod P) =
      ((blockIndexEquiv hP (t, j)).val : ZMod Q) := map_natCast f _
  calc (t'.val : ZMod Q)
      = (q.val : ZMod Q) := hqval.symm
    _ = f (q.val : ZMod P) := hcast.symm
    _ = f (a * ((blockIndexEquiv hP (t, j)).val : ZMod P) + b) := by rw [natCast_affinePerm]
    _ = f a * f ((blockIndexEquiv hP (t, j)).val : ZMod P) + f b := by rw [map_add, map_mul]
    _ = (ZMod.cast a : ZMod Q) * (t.val : ZMod Q) + (ZMod.cast b : ZMod Q) := by
        rw [hcast_p, hpval]; rfl
    _ = ((affinePerm Q (ZMod.cast a) (ZMod.cast b) (isUnit_cast hP ha) t).val : ZMod Q) :=
        hnat.symm

private lemma permMatrix_mulVec_blockLift_of_compat {P m Q : ℕ} (hP : P = m * Q)
    (σ : Equiv.Perm (Fin P)) (σBar : Equiv.Perm (Fin Q))
    (hσ : ∀ t : Fin Q, ∀ j : Fin m,
      ((blockIndexEquiv hP).symm (σ (blockIndexEquiv hP (t, j)))).1 = σBar t)
    (uBar : Fin Q → ZMod 2) :
    σ.permMatrix (ZMod 2) *ᵥ blockLift hP uBar =
      blockLift hP (σBar.permMatrix (ZMod 2) *ᵥ uBar) := by
  ext p
  obtain ⟨⟨t, j⟩, rfl⟩ := (blockIndexEquiv hP).surjective p
  rw [permMatrix_mulVec_apply, blockLift_apply, hσ t j,
    blockLift_blockIndexEquiv, permMatrix_mulVec_apply]

private lemma permMatrix_transpose_mulVec_blockLift_of_compat {P m Q : ℕ} (hP : P = m * Q)
    (σ : Equiv.Perm (Fin P)) (σBar : Equiv.Perm (Fin Q))
    (hσ : ∀ t : Fin Q, ∀ j : Fin m,
      ((blockIndexEquiv hP).symm (σ (blockIndexEquiv hP (t, j)))).1 = σBar t)
    (uBar : Fin Q → ZMod 2) :
    (σ.permMatrix (ZMod 2))ᵀ *ᵥ blockLift hP uBar =
      blockLift hP ((σBar.permMatrix (ZMod 2))ᵀ *ᵥ uBar) := by
  rw [Matrix.transpose_permMatrix, Matrix.transpose_permMatrix]
  refine permMatrix_mulVec_blockLift_of_compat hP σ⁻¹ σBar⁻¹ (fun t j ↦ ?_) uBar
  obtain ⟨⟨t', j'⟩, htj⟩ := (blockIndexEquiv hP).surjective (σ⁻¹ (blockIndexEquiv hP (t, j)))
  have h1 : σ (blockIndexEquiv hP (t', j')) = blockIndexEquiv hP (t, j) := by
    calc σ (blockIndexEquiv hP (t', j'))
        = σ (σ⁻¹ (blockIndexEquiv hP (t, j))) := by rw [htj]
      _ = blockIndexEquiv hP (t, j) := Equiv.apply_symm_apply σ _
  have h2 : t = σBar t' := by
    have h := (congrArg (fun x ↦ ((blockIndexEquiv hP).symm x).1) h1).symm
    rwa [Equiv.symm_apply_apply, hσ t' j'] at h
  calc ((blockIndexEquiv hP).symm (σ⁻¹ (blockIndexEquiv hP (t, j)))).1
      = ((blockIndexEquiv hP).symm (blockIndexEquiv hP (t', j'))).1 := by rw [← htj]
    _ = t' := by simp
    _ = σBar⁻¹ (σBar t') := (Equiv.symm_apply_apply σBar t').symm
    _ = σBar⁻¹ t := by rw [← h2]

/-- An affine permutation matrix `M` maps `m`-block-constant vectors into `U_m(P)`. -/
theorem affineAPM_mulVec_mem_blockConstant {P m Q : ℕ} [NeZero P] (hP : P = m * Q)
    (a b : ZMod P) (ha : IsUnit a) {u : Fin P → ZMod 2}
    (hu : u ∈ blockConstantSubmodule hP) :
    affineAPM P a b ha *ᵥ u ∈ blockConstantSubmodule hP := by
  have hQ : NeZero Q := neZero_of_eq_mul_right hP
  rw [← blockLift_blockCompress_of_mem hP hu, affineAPM_def]
  rw [permMatrix_mulVec_blockLift_of_compat hP _ _
    (affinePerm_blockIndexEquiv_fst hP a b ha)]
  exact blockLift_mem_blockConstantSubmodule hP _

/-- Descent of an affine permutation matrix on lifted vectors:
`M \iota_m(\bar{u}) = \iota_m(\bar{M} \bar{u})`. -/
theorem affineAPM_mulVec_blockLift {P m Q : ℕ} [NeZero P] [NeZero Q]
    (hP : P = m * Q) (a b : ZMod P) (ha : IsUnit a) (uBar : Fin Q → ZMod 2) :
    affineAPM P a b ha *ᵥ blockLift hP uBar =
      blockLift hP (affineAPM Q (ZMod.cast a) (ZMod.cast b)
        (by simpa using ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))) *ᵥ uBar) := by
  rw [affineAPM_def, affineAPM_def]
  exact permMatrix_mulVec_blockLift_of_compat hP _ _
    (affinePerm_blockIndexEquiv_fst hP a b ha) uBar

/-- Compressed action of an affine permutation matrix on lifted vectors:
`\pi_m(M \iota_m(\bar{u})) = \bar{M} \bar{u}`. -/
theorem blockCompress_affineAPM_mulVec_blockLift {P m Q : ℕ} [NeZero P] [NeZero Q]
    (hP : P = m * Q) (a b : ZMod P) (ha : IsUnit a) (uBar : Fin Q → ZMod 2) :
    blockCompress hP (affineAPM P a b ha *ᵥ blockLift hP uBar) =
      affineAPM Q (ZMod.cast a) (ZMod.cast b)
        (by simpa using ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))) *ᵥ uBar := by
  rw [affineAPM_mulVec_blockLift, blockCompress_blockLift]

/-- Descent of the transpose of an affine permutation matrix on lifted vectors:
`M^{\mathsf T} \iota_m(\bar{u}) = \iota_m(\bar{M}^{\mathsf T} \bar{u})`. -/
theorem affineAPM_transpose_mulVec_blockLift {P m Q : ℕ} [NeZero P] [NeZero Q]
    (hP : P = m * Q) (a b : ZMod P) (ha : IsUnit a) (uBar : Fin Q → ZMod 2) :
    (affineAPM P a b ha)ᵀ *ᵥ blockLift hP uBar =
      blockLift hP ((affineAPM Q (ZMod.cast a) (ZMod.cast b)
        (by simpa using ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))))ᵀ *ᵥ
        uBar) := by
  rw [affineAPM_def, affineAPM_def]
  exact permMatrix_transpose_mulVec_blockLift_of_compat hP _ _
    (affinePerm_blockIndexEquiv_fst hP a b ha) uBar

private lemma blockMatrix_mulVec_multiBlockLift {M J P m Q : ℕ} (hP : P = m * Q)
    (H : Matrix (Fin J × Fin P) (Fin 2 × Fin M × Fin P) (ZMod 2))
    (HBar : Matrix (Fin J × Fin Q) (Fin 2 × Fin M × Fin Q) (ZMod 2))
    (hblock : ∀ (i : Fin J) (b : Fin 2) (j : Fin M) (uBar : Fin Q → ZMod 2) (r : Fin P),
      (∑ c : Fin P, H (i, r) (b, j, c) * blockLift hP uBar c) =
        blockLift hP (fun t ↦ ∑ c' : Fin Q, HBar (i, t) (b, j, c') * uBar c') r)
    (xBar : Fin (2 * M * Q) → ZMod 2) :
    (H.submatrix (activeRowEquiv J P).symm (colEquiv M P).symm) *ᵥ
        multiBlockLift (2 * M) hP xBar =
      multiBlockLift J hP
        ((HBar.submatrix (activeRowEquiv J Q).symm (colEquiv M Q).symm) *ᵥ xBar) := by
  ext row
  obtain ⟨⟨i, r⟩, rfl⟩ := (activeRowEquiv J P).surjective row
  have hsumP : (∑ col : Fin (2 * M * P),
      H (i, r) ((colEquiv M P).symm col) * multiBlockLift (2 * M) hP xBar col) =
      ∑ col : Fin 2 × Fin M × Fin P,
        H (i, r) col * multiBlockLift (2 * M) hP xBar (colEquiv M P col) :=
    Fintype.sum_equiv (colEquiv M P).symm _ _ fun col ↦ by rw [Equiv.apply_symm_apply]
  have hterm : ∀ (b : Fin 2) (j : Fin M),
      (∑ c : Fin P, H (i, r) (b, j, c) * multiBlockLift (2 * M) hP xBar (colEquiv M P (b, j, c))) =
        blockLift hP (fun t ↦ ∑ c' : Fin Q,
          HBar (i, t) (b, j, c') * xBar (colEquiv M Q (b, j, c'))) r := by
    intro b j
    have hslice : ∀ c : Fin P,
        multiBlockLift (2 * M) hP xBar (colEquiv M P (b, j, c)) =
          blockLift hP (fun t ↦ xBar (colEquiv M Q (b, j, t))) c := by
      intro c
      rw [colEquiv_eq_finProdFinEquiv, multiBlockLift_finProdFinEquiv]
      refine congrArg (fun f ↦ blockLift hP f c) (funext fun t ↦ ?_)
      rw [colEquiv_eq_finProdFinEquiv]
    simp_rw [hslice]
    exact hblock i b j (fun t ↦ xBar (colEquiv M Q (b, j, t))) r
  have hsumQ : ∀ t : Fin Q,
      (∑ col : Fin 2 × Fin M × Fin Q, HBar (i, t) col * xBar (colEquiv M Q col)) =
      ∑ col : Fin (2 * M * Q), HBar (i, t) ((colEquiv M Q).symm col) * xBar col :=
    fun t ↦ (Fintype.sum_equiv (colEquiv M Q).symm _ _ fun col ↦ by
      rw [Equiv.apply_symm_apply]).symm
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [hsumP]
  simp only [Fintype.sum_prod_type]
  simp_rw [hterm]
  rw [activeRowEquiv_apply, multiBlockLift_finProdFinEquiv]
  simp only [blockLift_apply]
  rw [← activeRowEquiv_apply J Q (i, ((blockIndexEquiv hP).symm r).1)]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← hsumQ ((blockIndexEquiv hP).symm r).1]
  simp only [Fintype.sum_prod_type]

namespace APMFamily

variable {M P Q : ℕ} [NeZero M] [NeZero P] [NeZero Q]

/-- Blockwise descent of the active `X` parity-check matrix `H_X` on multi-block lifted
vectors when each APM block of `C` descends to the corresponding modulo-`Q` APM block of
`CBar`. -/
theorem HX_mulVec_multiBlockLift (C : APMFamily M P) (CBar : APMFamily M Q)
    (J : ℕ) (hJ : J ≤ M) {m : ℕ} (hP : P = m * Q)
    (hF : ∀ u : ZMod M, ∃ a b : ZMod P, ∃ ha : IsUnit a, C.F u = affinePerm P a b ha ∧
      CBar.F u = affinePerm Q (ZMod.cast a) (ZMod.cast b)
        (ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))))
    (hG : ∀ u : ZMod M, ∃ a b : ZMod P, ∃ ha : IsUnit a, C.G u = affinePerm P a b ha ∧
      CBar.G u = affinePerm Q (ZMod.cast a) (ZMod.cast b)
        (ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))))
    (xBar : Fin (2 * M * Q) → ZMod 2) :
    (C.toCSSDecomposition J hJ).HX *ᵥ multiBlockLift (2 * M) hP xBar =
      multiBlockLift J hP ((CBar.toCSSDecomposition J hJ).HX *ᵥ xBar) := by
  simp only [toCSSDecomposition_HX]
  refine blockMatrix_mulVec_multiBlockLift hP (C.HXBlock J hJ) (CBar.HXBlock J hJ)
    (fun i b j uBar r ↦ ?_) xBar
  fin_cases b
  · simp only [Fin.zero_eta, HXBlock_apply, HXHatBlock_zero]
    obtain ⟨a, b', ha, hFu, hBarFu⟩ := hF ((j.val : ZMod M) - ((Fin.castLE hJ i).val : ZMod M))
    have hBarFu' : CBar.F ((j.val : ZMod M) - ((Fin.castLE hJ i).val : ZMod M)) =
        affinePerm Q (ZMod.cast a) (ZMod.cast b')
          (by simpa using ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))) := hBarFu
    rw [hFu, hBarFu']
    have hmul := affineAPM_mulVec_blockLift hP a b' ha uBar
    rw [affineAPM_def, affineAPM_def] at hmul
    exact congrFun hmul r
  · simp only [Fin.mk_one, HXBlock_apply, HXHatBlock_one]
    obtain ⟨a, b', ha, hGu, hBarGu⟩ := hG ((j.val : ZMod M) - ((Fin.castLE hJ i).val : ZMod M))
    have hBarGu' : CBar.G ((j.val : ZMod M) - ((Fin.castLE hJ i).val : ZMod M)) =
        affinePerm Q (ZMod.cast a) (ZMod.cast b')
          (by simpa using ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))) := hBarGu
    rw [hGu, hBarGu']
    have hmul := affineAPM_mulVec_blockLift hP a b' ha uBar
    rw [affineAPM_def, affineAPM_def] at hmul
    exact congrFun hmul r

/-- Blockwise descent of the active `Z` parity-check matrix `H_Z` on multi-block lifted
vectors when each APM block of `C` descends to the corresponding modulo-`Q` APM block of
`CBar`. -/
theorem HZ_mulVec_multiBlockLift (C : APMFamily M P) (CBar : APMFamily M Q)
    (J : ℕ) (hJ : J ≤ M) {m : ℕ} (hP : P = m * Q)
    (hF : ∀ u : ZMod M, ∃ a b : ZMod P, ∃ ha : IsUnit a, C.F u = affinePerm P a b ha ∧
      CBar.F u = affinePerm Q (ZMod.cast a) (ZMod.cast b)
        (ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))))
    (hG : ∀ u : ZMod M, ∃ a b : ZMod P, ∃ ha : IsUnit a, C.G u = affinePerm P a b ha ∧
      CBar.G u = affinePerm Q (ZMod.cast a) (ZMod.cast b)
        (ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))))
    (xBar : Fin (2 * M * Q) → ZMod 2) :
    (C.toCSSDecomposition J hJ).HZ *ᵥ multiBlockLift (2 * M) hP xBar =
      multiBlockLift J hP ((CBar.toCSSDecomposition J hJ).HZ *ᵥ xBar) := by
  simp only [toCSSDecomposition_HZ]
  refine blockMatrix_mulVec_multiBlockLift hP (C.HZBlock J hJ) (CBar.HZBlock J hJ)
    (fun i b j uBar r ↦ ?_) xBar
  fin_cases b
  · simp only [Fin.zero_eta, HZBlock_apply, HZHatBlock_zero]
    obtain ⟨a, b', ha, hGu, hBarGu⟩ := hG (((Fin.castLE hJ i).val : ZMod M) - (j.val : ZMod M))
    have hBarGu' : CBar.G (((Fin.castLE hJ i).val : ZMod M) - (j.val : ZMod M)) =
        affinePerm Q (ZMod.cast a) (ZMod.cast b')
          (by simpa using ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))) := hBarGu
    rw [hGu, hBarGu']
    have hmul := affineAPM_transpose_mulVec_blockLift hP a b' ha uBar
    rw [affineAPM_def, affineAPM_def] at hmul
    exact congrFun hmul r
  · simp only [Fin.mk_one, HZBlock_apply, HZHatBlock_one]
    obtain ⟨a, b', ha, hFu, hBarFu⟩ := hF (((Fin.castLE hJ i).val : ZMod M) - (j.val : ZMod M))
    have hBarFu' : CBar.F (((Fin.castLE hJ i).val : ZMod M) - (j.val : ZMod M)) =
        affinePerm Q (ZMod.cast a) (ZMod.cast b')
          (by simpa using ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))) := hBarFu
    rw [hFu, hBarFu']
    have hmul := affineAPM_transpose_mulVec_blockLift hP a b' ha uBar
    rw [affineAPM_def, affineAPM_def] at hmul
    exact congrFun hmul r

/-- Compressed active `X` check vector on multi-block lifted vectors:
`\pi_{m, J}(H_X \iota_{m, L}(\bar{x})) = \bar{H}_X^{(m)} \bar{x}`. -/
theorem multiBlockCompress_HX_mulVec_multiBlockLift (C : APMFamily M P) (CBar : APMFamily M Q)
    (J : ℕ) (hJ : J ≤ M) {m : ℕ} (hP : P = m * Q)
    (hF : ∀ u : ZMod M, ∃ a b : ZMod P, ∃ ha : IsUnit a, C.F u = affinePerm P a b ha ∧
      CBar.F u = affinePerm Q (ZMod.cast a) (ZMod.cast b)
        (ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))))
    (hG : ∀ u : ZMod M, ∃ a b : ZMod P, ∃ ha : IsUnit a, C.G u = affinePerm P a b ha ∧
      CBar.G u = affinePerm Q (ZMod.cast a) (ZMod.cast b)
        (ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))))
    (xBar : Fin (2 * M * Q) → ZMod 2) :
    multiBlockCompress J hP ((C.toCSSDecomposition J hJ).HX *ᵥ multiBlockLift (2 * M) hP xBar) =
      (CBar.toCSSDecomposition J hJ).HX *ᵥ xBar := by
  rw [C.HX_mulVec_multiBlockLift CBar J hJ hP hF hG xBar, multiBlockCompress_multiBlockLift]

/-- Compressed active `Z` check vector on multi-block lifted vectors:
`\pi_{m, J}(H_Z \iota_{m, L}(\bar{x})) = \bar{H}_Z^{(m)} \bar{x}`. -/
theorem multiBlockCompress_HZ_mulVec_multiBlockLift (C : APMFamily M P) (CBar : APMFamily M Q)
    (J : ℕ) (hJ : J ≤ M) {m : ℕ} (hP : P = m * Q)
    (hF : ∀ u : ZMod M, ∃ a b : ZMod P, ∃ ha : IsUnit a, C.F u = affinePerm P a b ha ∧
      CBar.F u = affinePerm Q (ZMod.cast a) (ZMod.cast b)
        (ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))))
    (hG : ∀ u : ZMod M, ∃ a b : ZMod P, ∃ ha : IsUnit a, C.G u = affinePerm P a b ha ∧
      CBar.G u = affinePerm Q (ZMod.cast a) (ZMod.cast b)
        (ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))))
    (xBar : Fin (2 * M * Q) → ZMod 2) :
    multiBlockCompress J hP ((C.toCSSDecomposition J hJ).HZ *ᵥ multiBlockLift (2 * M) hP xBar) =
      (CBar.toCSSDecomposition J hJ).HZ *ᵥ xBar := by
  rw [C.HZ_mulVec_multiBlockLift CBar J hJ hP hF hG xBar, multiBlockCompress_multiBlockLift]

end APMFamily

/-! ### Full-fiber block-compression special case -/

private lemma affineAPMFamily_quotient_compat {M P m Q : ℕ} [NeZero M] [NeZero P] [NeZero Q]
    (A : AffineAPMFamily M P) (hP : P = m * Q) :
    (∀ u : ZMod M, ∃ a b : ZMod P, ∃ ha : IsUnit a, A.toAPMFamily.F u = affinePerm P a b ha ∧
      (A.quotient m Q hP).toAPMFamily.F u = affinePerm Q (ZMod.cast a) (ZMod.cast b)
        (ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q)))) ∧
    (∀ u : ZMod M, ∃ a b : ZMod P, ∃ ha : IsUnit a, A.toAPMFamily.G u = affinePerm P a b ha ∧
      (A.quotient m Q hP).toAPMFamily.G u = affinePerm Q (ZMod.cast a) (ZMod.cast b)
        (ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q)))) := by
  refine ⟨fun u ↦ ⟨A.aF u, A.bF u, (A.aF u).isUnit, ?_, ?_⟩,
    fun u ↦ ⟨A.aG u, A.bG u, (A.aG u).isUnit, ?_, ?_⟩⟩ <;>
    simp [AffineAPMFamily.toAPMFamily_F, AffineAPMFamily.toAPMFamily_G]

private lemma multiBlockLift_eq_zero_iff {J P m Q : ℕ} [NeZero P] (hP : P = m * Q)
    (u : Fin (J * Q) → ZMod 2) : multiBlockLift J hP u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by simpa [multiBlockCompress_multiBlockLift] using congrArg (multiBlockCompress J hP) h,
   fun h ↦ by rw [h, map_zero]⟩

/-- Active `Z`-check equivalence under full-fiber block compression: for every
`x \in U_m(L P)` and `\bar{x} = \pi_{m, L}(x)`, `H_Z x^{\mathsf T} = 0` if and only if
`\bar{H}_Z^{(m)} \bar{x}^{\mathsf T} = 0`. -/
theorem quotient_mulVec_HZ_eq_zero_iff {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    {x : Fin (2 * M * P) → ZMod 2} (hx : x ∈ multiBlockSubmodule (2 * M) hP) :
    (A.toAPMFamily.toCSSDecomposition J hJ).HZ *ᵥ x = 0 ↔
      ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition J hJ).HZ *ᵥ
        multiBlockCompress (2 * M) hP x = 0 := by
  obtain ⟨hF, hG⟩ := affineAPMFamily_quotient_compat A hP
  nth_rw 1 [← multiBlockLift_multiBlockCompress_of_mem (2 * M) hP hx]
  rw [A.toAPMFamily.HZ_mulVec_multiBlockLift (A.quotient m Q hP).toAPMFamily J hJ hP hF hG]
  exact multiBlockLift_eq_zero_iff hP _

/-- Active `X`-check equivalence under full-fiber block compression: for every
`z \in U_m(L P)` and `\bar{z} = \pi_{m, L}(z)`, `H_X z^{\mathsf T} = 0` if and only if
`\bar{H}_X^{(m)} \bar{z}^{\mathsf T} = 0`. -/
theorem quotient_mulVec_HX_eq_zero_iff {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    {z : Fin (2 * M * P) → ZMod 2} (hz : z ∈ multiBlockSubmodule (2 * M) hP) :
    (A.toAPMFamily.toCSSDecomposition J hJ).HX *ᵥ z = 0 ↔
      ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition J hJ).HX *ᵥ
        multiBlockCompress (2 * M) hP z = 0 := by
  obtain ⟨hF, hG⟩ := affineAPMFamily_quotient_compat A hP
  nth_rw 1 [← multiBlockLift_multiBlockCompress_of_mem (2 * M) hP hz]
  rw [A.toAPMFamily.HX_mulVec_multiBlockLift (A.quotient m Q hP).toAPMFamily J hJ hP hF hG]
  exact multiBlockLift_eq_zero_iff hP _

private lemma full_fiber_HZ_ker {M P m Q : ℕ} [NeZero M] [NeZero P] [NeZero Q]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (hP : P = m * Q)
    {xBar : Fin (2 * M * Q) → ZMod 2}
    (hker : ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition J hJ).HZ *ᵥ xBar = 0) :
    (A.toAPMFamily.toCSSDecomposition J hJ).HZ *ᵥ multiBlockLift (2 * M) hP xBar = 0 := by
  rw [quotient_mulVec_HZ_eq_zero_iff A J hJ m Q hP
    (multiBlockLift_mem_multiBlockSubmodule (2 * M) hP xBar), multiBlockCompress_multiBlockLift]
  exact hker

private lemma full_fiber_HX_ker {M P m Q : ℕ} [NeZero M] [NeZero P] [NeZero Q]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (hP : P = m * Q)
    {zBar : Fin (2 * M * Q) → ZMod 2}
    (hker : ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition J hJ).HX *ᵥ zBar = 0) :
    (A.toAPMFamily.toCSSDecomposition J hJ).HX *ᵥ multiBlockLift (2 * M) hP zBar = 0 := by
  rw [quotient_mulVec_HX_eq_zero_iff A J hJ m Q hP
    (multiBlockLift_mem_multiBlockSubmodule (2 * M) hP zBar), multiBlockCompress_multiBlockLift]
  exact hker

/-- Full-fiber block-compression overall `X` distance upper bound: if
`\bar{H}_Z^{(m)} \bar{x}^{\mathsf T} = 0` and
`x = \iota_{m, L}(\bar{x}) \notin \mathrm{Row}(H_X)`, then `d_X \le m \, \mathrm{wt}(\bar{x})`. -/
theorem full_fiber_upper_X {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    {xBar : Fin (2 * M * Q) → ZMod 2}
    (hker : ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition J hJ).HZ *ᵥ xBar = 0)
    (hrow : multiBlockLift (2 * M) hP xBar ∉
      (A.toAPMFamily.toCSSDecomposition J hJ).HX.generatedBy) :
    (A.toAPMFamily.toCSSDecomposition J hJ).distX ≤ m * hammingWeight xBar := by
  rw [← Nat.cast_mul, ← hammingWeight_multiBlockLift (2 * M) hP xBar]
  exact restricted_lift_upper_X _ (multiBlockLift (2 * M) hP)
    (full_fiber_HZ_ker A J hJ hP hker) hrow

/-- Full-fiber block-compression non-latent `X` distance upper bound: if in addition
`x = \iota_{m, L}(\bar{x}) \notin \mathrm{Row}(\tilde{H}_X)`, then
`d_X^{(\mathrm{nlat})} \le m \, \mathrm{wt}(\bar{x})`. -/
theorem full_fiber_upper_X_nlat {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    {xBar : Fin (2 * M * Q) → ZMod 2}
    (hker : ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition J hJ).HZ *ᵥ xBar = 0)
    (hrow : multiBlockLift (2 * M) hP xBar ∉
      (A.toAPMFamily.toCSSDecomposition J hJ).HX.generatedBy)
    (hnlat : multiBlockLift (2 * M) hP xBar ∉
      (A.toAPMFamily.toCSSDecomposition J hJ).HXLat.generatedBy) :
    (A.toAPMFamily.toCSSDecomposition J hJ).distXNLat ≤ m * hammingWeight xBar := by
  rw [← Nat.cast_mul, ← hammingWeight_multiBlockLift (2 * M) hP xBar]
  exact restricted_lift_upper_X_nlat _ (multiBlockLift (2 * M) hP)
    (full_fiber_HZ_ker A J hJ hP hker) hrow hnlat

/-- Full-fiber block-compression overall `Z` distance upper bound: if
`\bar{H}_X^{(m)} \bar{z}^{\mathsf T} = 0` and
`z = \iota_{m, L}(\bar{z}) \notin \mathrm{Row}(H_Z)`, then `d_Z \le m \, \mathrm{wt}(\bar{z})`. -/
theorem full_fiber_upper_Z {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    {zBar : Fin (2 * M * Q) → ZMod 2}
    (hker : ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition J hJ).HX *ᵥ zBar = 0)
    (hrow : multiBlockLift (2 * M) hP zBar ∉
      (A.toAPMFamily.toCSSDecomposition J hJ).HZ.generatedBy) :
    (A.toAPMFamily.toCSSDecomposition J hJ).distZ ≤ m * hammingWeight zBar := by
  rw [← Nat.cast_mul, ← hammingWeight_multiBlockLift (2 * M) hP zBar]
  exact restricted_lift_upper_Z _ (multiBlockLift (2 * M) hP)
    (full_fiber_HX_ker A J hJ hP hker) hrow

/-- Full-fiber block-compression non-latent `Z` distance upper bound: if in addition
`z = \iota_{m, L}(\bar{z}) \notin \mathrm{Row}(\tilde{H}_Z)`, then
`d_Z^{(\mathrm{nlat})} \le m \, \mathrm{wt}(\bar{z})`. -/
theorem full_fiber_upper_Z_nlat {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    {zBar : Fin (2 * M * Q) → ZMod 2}
    (hker : ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition J hJ).HX *ᵥ zBar = 0)
    (hrow : multiBlockLift (2 * M) hP zBar ∉
      (A.toAPMFamily.toCSSDecomposition J hJ).HZ.generatedBy)
    (hnlat : multiBlockLift (2 * M) hP zBar ∉
      (A.toAPMFamily.toCSSDecomposition J hJ).HZLat.generatedBy) :
    (A.toAPMFamily.toCSSDecomposition J hJ).distZNLat ≤ m * hammingWeight zBar := by
  rw [← Nat.cast_mul, ← hammingWeight_multiBlockLift (2 * M) hP zBar]
  exact restricted_lift_upper_Z_nlat _ (multiBlockLift (2 * M) hP)
    (full_fiber_HX_ker A J hJ hP hker) hrow hnlat

end Papers.arxiv_2604_15307

end
