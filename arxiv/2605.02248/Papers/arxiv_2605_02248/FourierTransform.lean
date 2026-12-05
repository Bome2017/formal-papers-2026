module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02248.CharFourier
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Multidimensional Matrix DFT and the $a$-Diminished Transform

Formalizes the multidimensional matrix discrete Fourier transform, Pontryagin self-duality on
$G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$, and the $a$-diminished transform of Section 2.5
(including Sections 2.5.1 and 2.5.2) of Matthew A. Herman and Stephen Doro, *Statistics of a
multi-factor function from its Fourier transform* (`arXiv:2605.02248`), under standard Lean axioms:

1. **Single-factor and multidimensional DFT matrices** (`zmodDFTMatrix`, `dftMatrix`,
   `multiFactorAddChar`, `multiFactorAddCharHom`, `multiFactorDualEquiv`), orthogonality relations
   $\boldsymbol{U}_G^* \boldsymbol{U}_G = \boldsymbol{U}_G \boldsymbol{U}_G^* = |G| \boldsymbol{I}$,
   and iterated Kronecker factorization
   $\boldsymbol{U}_G = \bigotimes_{\ell=1}^n \boldsymbol{U}_{\mathbb{Z}_{N_\ell}}$.
2. **Self-dual multidimensional DFT and basic Fourier theorems** (`forwardDFT`, `inverseDFT`,
   `IsFourierPair`), zeroth-entry mean identity $\hat{f}_0 = \mu(\boldsymbol{f})$, forward/dual
   convolution and autoconvolution theorems, Parseval–Plancherel identities for `groupInner`,
   `groupNorm`, and `dotProduct`, conjugate symmetry, and self-dual group-algebra `AlgEquiv`
   isomorphisms (`convToPointwiseAlgEquiv`, `pointwiseToConvAlgEquiv`).
3. **The $a$-diminished transform** (`diminishedTransform`), bias-shift Fourier pair
   $\mathcal{F}(\boldsymbol{f} - a \boldsymbol{1}) = \hat{\boldsymbol{f}}^{(a)}$, and
   specializations at $a = 0$ and $a = \mu(\boldsymbol{f})$.

## Main declarations

* `Papers.arxiv_2605_02248.zmodDFTMatrix`, `Papers.arxiv_2605_02248.dftMatrix`,
  `Papers.arxiv_2605_02248.multiFactorDualEquiv`: cyclic and multi-factor DFT matrices and
  Pontryagin self-duality.
* `Papers.arxiv_2605_02248.forwardDFT`, `Papers.arxiv_2605_02248.inverseDFT`,
  `Papers.arxiv_2605_02248.IsFourierPair`: matrix-form normalized multidimensional Fourier pair.
* `Papers.arxiv_2605_02248.convToPointwiseAlgEquiv`,
  `Papers.arxiv_2605_02248.pointwiseToConvAlgEquiv`: self-dual group-algebra `AlgEquiv`s.
* `Papers.arxiv_2605_02248.diminishedTransform`: the $a$-diminished Fourier vector
  $\hat{\boldsymbol{f}}^{(a)} = \hat{\boldsymbol{f}} - a \boldsymbol{e}_0$.

## Source correspondence

* `Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`:
  - `\label{Eq:Multidim_U_G}`, `\label{Eq:hat{f}=mu}` (lines 165–204):
    `zmodDFTMatrix`, `dftMatrix`, `dftMatrix_succ_eq_kronecker`, `dftMatrix_conjTranspose_mul_self`,
    `dftMatrix_mul_conjTranspose_self`, `forwardDFT`, `inverseDFT`, `IsFourierPair`,
    `forwardDFT_zero_eq_mean`.
  - `\label{Def:ConvThm_fdotg_fconvg}`, Remark 2 (lines 206–239): `forwardDFT_circularConv`,
    `forwardDFT_mul`, `forwardDFT_pow`, `groupInner_eq_card_mul_forwardDFT`,
    `dotProduct_eq_card_mul_forwardDFT`, `convToPointwiseAlgEquiv`, `pointwiseToConvAlgEquiv`.
  - `\label{Def:a-diminished_F-pair}`, `\label{Eq:mu-diminished_Xform}` (lines 242–276):
    `diminishedTransform`, `forwardDFT_sub_const`, `diminishedTransform_zero_param`,
    `diminishedTransform_mean_forwardDFT_zero`.

## Formalization Notes

None in this section.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2605_02248

section CharStarHelper

variable {G : Type*} [AddCommGroup G] [Finite G]

private lemma star_addChar_apply_neg (χ : AddChar G ℂ) (x : G) :
    star (χ x) = χ (-x) := by
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]

end CharStarHelper

/-! ### Multidimensional Matrix DFT on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$ -/

section SingleFactorDFT

/-- Single-factor DFT matrix $\boldsymbol{U}_{\mathbb{Z}_M}(i, j) = \omega_M^{-(i j)}$ on
$\mathbb{Z}_M$. -/
noncomputable def zmodDFTMatrix (M : ℕ) [NeZero M] : Matrix (ZMod M) (ZMod M) ℂ :=
  Matrix.of fun i j ↦ ZMod.stdAddChar (-(i * j))

@[simp, grind =]
theorem zmodDFTMatrix_apply (M : ℕ) [NeZero M] (i j : ZMod M) :
    zmodDFTMatrix M i j = ZMod.stdAddChar (-(i * j)) := by rfl

/-- Orthogonality of columns of $\boldsymbol{U}_{\mathbb{Z}_M}$:
$\boldsymbol{U}_{\mathbb{Z}_M}^* \boldsymbol{U}_{\mathbb{Z}_M} = M \boldsymbol{I}$. -/
theorem zmodDFTMatrix_conjTranspose_mul_self (M : ℕ) [NeZero M] :
    (zmodDFTMatrix M)ᴴ * zmodDFTMatrix M = (M : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, zmodDFTMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ k : ZMod M,
      star (ZMod.stdAddChar (-(k * i))) * ZMod.stdAddChar (-(k * j)) =
        (ZMod.stdAddChar.mulShift (i - j)) k := by
    intro k
    rw [star_addChar_apply_neg, neg_neg, ← AddChar.map_add_eq_mul, AddChar.mulShift_apply]
    congr 1
    ring
  simp_rw [hterm]
  rw [AddChar.sum_eq_ite]
  by_cases hij : i = j
  · subst hij
    have hz : (ZMod.stdAddChar (N := M)).mulShift 0 = 0 := by ext k; simp
    simp [hz]
  · have hne : ZMod.stdAddChar.mulShift (i - j) ≠ 0 := by
      intro h0
      have h1 := congr_arg (fun χ : AddChar (ZMod M) ℂ ↦ χ 1) h0
      simp only [AddChar.mulShift_apply, mul_one, AddChar.zero_apply] at h1
      rw [← (ZMod.stdAddChar (N := M)).map_zero_eq_one] at h1
      exact sub_ne_zero.mpr hij (ZMod.injective_stdAddChar h1)
    simp [hne, hij]

/-- Orthogonality of rows of $\boldsymbol{U}_{\mathbb{Z}_M}$:
$\boldsymbol{U}_{\mathbb{Z}_M} \boldsymbol{U}_{\mathbb{Z}_M}^* = M \boldsymbol{I}$. -/
theorem zmodDFTMatrix_mul_conjTranspose_self (M : ℕ) [NeZero M] :
    zmodDFTMatrix M * (zmodDFTMatrix M)ᴴ = (M : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) := by
  have hsymm : (zmodDFTMatrix M)ᵀ = zmodDFTMatrix M := by
    ext i j; simp [mul_comm]
  have hconj : ((zmodDFTMatrix M)ᴴ)ᵀ = (zmodDFTMatrix M)ᴴ := by
    ext i j; simp [mul_comm]
  calc zmodDFTMatrix M * (zmodDFTMatrix M)ᴴ
      = ((zmodDFTMatrix M)ᴴ * zmodDFTMatrix M)ᵀ := by
          rw [Matrix.transpose_mul, hsymm, hconj]
    _ = ((M : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ))ᵀ := by
          rw [zmodDFTMatrix_conjTranspose_mul_self]
    _ = (M : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) := by simp

end SingleFactorDFT

section KroneckerFactorization

/-- Multidimensional DFT matrix $\boldsymbol{U}_G$ on
$G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$ with entry
$\boldsymbol{U}_G(i, j) = \prod_{\ell=1}^n \omega_{N_\ell}^{-i_\ell j_\ell}$. -/
noncomputable def dftMatrix {n : ℕ} (N : Fin n → ℕ) [∀ ℓ, NeZero (N ℓ)] :
    Matrix (MultiFactorGroup N) (MultiFactorGroup N) ℂ :=
  Matrix.of fun i j ↦ ∏ ℓ : Fin n, ZMod.stdAddChar (-(i ℓ * j ℓ))

@[simp, grind =]
theorem dftMatrix_apply {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]
    (i j : MultiFactorGroup N) :
    dftMatrix N i j = ∏ ℓ : Fin n, ZMod.stdAddChar (-(i ℓ * j ℓ)) := by rfl

/-- Iterated Kronecker decomposition $\boldsymbol{U}_G =
\boldsymbol{U}_{\mathbb{Z}_{N_1}} \otimes \cdots \otimes \boldsymbol{U}_{\mathbb{Z}_{N_n}}$ along
the leading factor. -/
theorem dftMatrix_succ_eq_kronecker {m : ℕ} (M : Fin (m + 1) → ℕ) [hM : ∀ ℓ, NeZero (M ℓ)] :
    have h0 : NeZero (M 0) := hM 0
    have htail : ∀ ℓ : Fin m, NeZero (M ℓ.succ) := fun ℓ ↦ hM ℓ.succ
    dftMatrix M =
      Matrix.reindex (Fin.consEquiv fun ℓ ↦ ZMod (M ℓ)) (Fin.consEquiv fun ℓ ↦ ZMod (M ℓ))
        (@zmodDFTMatrix (M 0) h0 ⊗ₖ @dftMatrix m (fun ℓ ↦ M ℓ.succ) htail) := by
  ext i j
  simp only [dftMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Fin.consEquiv_symm_apply]
  rw [Fin.prod_univ_succ]
  rfl

end KroneckerFactorization

section MultiFactorDFT

variable {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]

/-- Zeroth row of $\boldsymbol{U}_G$ consists entirely of $+1$'s. -/
theorem dftMatrix_zero_left (j : MultiFactorGroup N) :
    dftMatrix N 0 j = 1 := by simp

/-- Zeroth column of $\boldsymbol{U}_G$ consists entirely of $+1$'s. -/
theorem dftMatrix_zero_right (i : MultiFactorGroup N) :
    dftMatrix N i 0 = 1 := by simp

theorem dftMatrix_transpose : (dftMatrix N)ᵀ = dftMatrix N := by
  ext i j; simp [mul_comm]

/-- Canonical additive character $\chi_j(i) = \prod_{\ell=1}^n \omega_{N_\ell}^{i_\ell j_\ell}$
indexed by $j \in \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$. -/
noncomputable def multiFactorAddChar (j : MultiFactorGroup N) :
    AddChar (MultiFactorGroup N) ℂ where
  toFun i := ∏ ℓ : Fin n, ZMod.stdAddChar (i ℓ * j ℓ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [Pi.add_apply, add_mul, AddChar.map_add_eq_mul]

@[simp, grind =]
theorem multiFactorAddChar_apply (j i : MultiFactorGroup N) :
    multiFactorAddChar j i = ∏ ℓ : Fin n, ZMod.stdAddChar (i ℓ * j ℓ) := by rfl

@[simp]
theorem multiFactorAddChar_zero :
    multiFactorAddChar (0 : MultiFactorGroup N) = 0 := by
  ext i; simp

theorem multiFactorAddChar_add (x y : MultiFactorGroup N) :
    multiFactorAddChar (x + y) = multiFactorAddChar x + multiFactorAddChar y := by
  ext i
  simp only [multiFactorAddChar_apply, AddChar.add_apply, ← Finset.prod_mul_distrib,
    Pi.add_apply, mul_add, AddChar.map_add_eq_mul]

theorem dftMatrix_eq_multiFactorAddChar (i j : MultiFactorGroup N) :
    dftMatrix N i j = multiFactorAddChar i (-j) := by
  simp [mul_comm]

/-- Canonical additive monoid homomorphism $j \mapsto \chi_j$ into $\widehat{G}$. -/
noncomputable def multiFactorAddCharHom :
    MultiFactorGroup N →+ AddChar (MultiFactorGroup N) ℂ where
  toFun := multiFactorAddChar
  map_zero' := multiFactorAddChar_zero
  map_add' := multiFactorAddChar_add

@[simp]
theorem multiFactorAddCharHom_apply (j : MultiFactorGroup N) :
    multiFactorAddCharHom j = multiFactorAddChar j := by rfl

/-- Pontryagin self-duality isomorphism $G \simeq_+ \widehat{G}$ for
$G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$. -/
noncomputable def multiFactorDualEquiv :
    MultiFactorGroup N ≃+ AddChar (MultiFactorGroup N) ℂ :=
  AddEquiv.ofBijective multiFactorAddCharHom
    (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨?_, (AddChar.card_eq (α := MultiFactorGroup N)).symm⟩
      intro j₁ j₂ h
      ext ℓ
      classical
      let i : MultiFactorGroup N := Pi.single ℓ 1
      have hi : multiFactorAddChar j₁ i = multiFactorAddChar j₂ i :=
        congr_arg (fun χ : AddChar (MultiFactorGroup N) ℂ ↦ χ i) h
      have hprod : ∀ k : MultiFactorGroup N,
          multiFactorAddChar k i = ZMod.stdAddChar (k ℓ) := by
        intro k
        rw [multiFactorAddChar_apply, Finset.prod_eq_single ℓ]
        · simp [i]
        · intro m _ hm; simp [i, Pi.single_eq_of_ne hm]
        · intro hmem; exact absurd (Finset.mem_univ ℓ) hmem
      rw [hprod j₁, hprod j₂] at hi
      exact ZMod.injective_stdAddChar hi)

@[simp]
theorem multiFactorDualEquiv_apply (j : MultiFactorGroup N) :
    multiFactorDualEquiv j = multiFactorAddChar j := by rfl

/-- Orthogonality of columns of the multidimensional DFT matrix:
$\boldsymbol{U}_G^* \boldsymbol{U}_G = |G| \boldsymbol{I}_G$. -/
theorem dftMatrix_conjTranspose_mul_self :
    (dftMatrix N)ᴴ * dftMatrix N =
      (Fintype.card (MultiFactorGroup N) : ℂ) •
        (1 : Matrix (MultiFactorGroup N) (MultiFactorGroup N) ℂ) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have hterm : ∀ k : MultiFactorGroup N,
      star (dftMatrix N k i) * dftMatrix N k j =
        (multiFactorAddChar i - multiFactorAddChar j) k := by
    intro k
    have h1 : dftMatrix N k i = multiFactorAddChar i (-k) := by
      rw [← dftMatrix_transpose, Matrix.transpose_apply, dftMatrix_eq_multiFactorAddChar]
    have h2 : dftMatrix N k j = multiFactorAddChar j (-k) := by
      rw [← dftMatrix_transpose, Matrix.transpose_apply, dftMatrix_eq_multiFactorAddChar]
    rw [h1, h2, star_addChar_apply_neg, neg_neg, AddChar.sub_apply, mul_comm]
  simp_rw [hterm]
  rw [AddChar.sum_eq_ite]
  by_cases hij : i = j
  · subst hij
    simp
  · have hχ : multiFactorAddChar i - multiFactorAddChar j ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      apply hij
      apply multiFactorDualEquiv.injective
      simpa using h
    simp [hχ, hij]

/-- Orthogonality of rows of the multidimensional DFT matrix:
$\boldsymbol{U}_G \boldsymbol{U}_G^* = |G| \boldsymbol{I}_G$. -/
theorem dftMatrix_mul_conjTranspose_self :
    dftMatrix N * (dftMatrix N)ᴴ =
      (Fintype.card (MultiFactorGroup N) : ℂ) •
        (1 : Matrix (MultiFactorGroup N) (MultiFactorGroup N) ℂ) := by
  have hconj : ((dftMatrix N)ᴴ)ᵀ = (dftMatrix N)ᴴ := by
    ext i j; simp [mul_comm]
  calc dftMatrix N * (dftMatrix N)ᴴ
      = ((dftMatrix N)ᴴ * dftMatrix N)ᵀ := by
          rw [Matrix.transpose_mul, dftMatrix_transpose, hconj]
    _ = ((Fintype.card (MultiFactorGroup N) : ℂ) •
          (1 : Matrix (MultiFactorGroup N) (MultiFactorGroup N) ℂ))ᵀ := by
          rw [dftMatrix_conjTranspose_mul_self]
    _ = (Fintype.card (MultiFactorGroup N) : ℂ) •
          (1 : Matrix (MultiFactorGroup N) (MultiFactorGroup N) ℂ) := by simp

/-- Forward multidimensional DFT $\hat{\boldsymbol{f}} = \mathcal{F}(\boldsymbol{f}) =
|G|^{-1} \boldsymbol{U}_G \boldsymbol{f}$ on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$. -/
noncomputable def forwardDFT (f : MultiFactorGroup N → ℂ) : MultiFactorGroup N → ℂ :=
  (Fintype.card (MultiFactorGroup N) : ℂ)⁻¹ • (dftMatrix N *ᵥ f)

theorem forwardDFT_def (f : MultiFactorGroup N → ℂ) :
    forwardDFT f = (Fintype.card (MultiFactorGroup N) : ℂ)⁻¹ • (dftMatrix N *ᵥ f) := by rfl

@[simp, grind =]
theorem forwardDFT_apply (f : MultiFactorGroup N → ℂ) (j : MultiFactorGroup N) :
    forwardDFT f j =
      (Fintype.card (MultiFactorGroup N) : ℂ)⁻¹ *
        ∑ i : MultiFactorGroup N, dftMatrix N j i * f i := by
  simp [forwardDFT_def, Matrix.mulVec, dotProduct, smul_eq_mul]

/-- Inverse multidimensional DFT $\boldsymbol{f} = \mathcal{F}^{-1}(\hat{\boldsymbol{f}}) =
\boldsymbol{U}_G^* \hat{\boldsymbol{f}}$ on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$. -/
noncomputable def inverseDFT (fHat : MultiFactorGroup N → ℂ) : MultiFactorGroup N → ℂ :=
  (dftMatrix N)ᴴ *ᵥ fHat

theorem inverseDFT_def (fHat : MultiFactorGroup N → ℂ) :
    inverseDFT fHat = (dftMatrix N)ᴴ *ᵥ fHat := by rfl

@[simp, grind =]
theorem inverseDFT_apply (fHat : MultiFactorGroup N → ℂ) (i : MultiFactorGroup N) :
    inverseDFT fHat i = ∑ j : MultiFactorGroup N, star (dftMatrix N j i) * fHat j := by
  simp [inverseDFT_def, Matrix.mulVec, dotProduct]

/-- Predicate asserting $\boldsymbol{f} \stackrel{\mathcal{F}}{\rightleftharpoons}
\hat{\boldsymbol{f}}$ via `forwardDFT` and `inverseDFT`. -/
def IsFourierPair (f fHat : MultiFactorGroup N → ℂ) : Prop :=
  fHat = forwardDFT f ∧ f = inverseDFT fHat

/-- Exact compatibility between `forwardDFT` and `charForwardDFT` under Pontryagin self-duality
`multiFactorDualEquiv`. -/
theorem forwardDFT_eq_charForwardDFT (f : MultiFactorGroup N → ℂ) (j : MultiFactorGroup N) :
    forwardDFT f j = charForwardDFT f (multiFactorDualEquiv j) := by
  rw [forwardDFT_apply, charForwardDFT_apply, multiFactorDualEquiv_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dftMatrix_eq_multiFactorAddChar]

/-- Exact compatibility between `inverseDFT` and `charInverseDFT` under Pontryagin self-duality
`multiFactorDualEquiv`. -/
theorem inverseDFT_eq_charInverseDFT (fHat : MultiFactorGroup N → ℂ) (i : MultiFactorGroup N) :
    inverseDFT fHat i = charInverseDFT (fHat ∘ multiFactorDualEquiv.symm) i := by
  rw [inverseDFT_apply, charInverseDFT_apply]
  refine Fintype.sum_equiv multiFactorDualEquiv.toEquiv _ _ fun j ↦ ?_
  have h1 : (multiFactorDualEquiv.toEquiv j) i = multiFactorAddChar j i := by
    change (multiFactorDualEquiv j) i = multiFactorAddChar j i
    rw [multiFactorDualEquiv_apply]
  have h2 : (fHat ∘ multiFactorDualEquiv.symm) (multiFactorDualEquiv.toEquiv j) = fHat j :=
    congr_arg fHat (multiFactorDualEquiv.symm_apply_apply j)
  rw [h1, h2]
  congr 1
  rw [dftMatrix_eq_multiFactorAddChar, star_addChar_apply_neg, neg_neg]

@[simp]
theorem inverseDFT_forwardDFT (f : MultiFactorGroup N → ℂ) :
    inverseDFT (forwardDFT f) = f := by
  ext i
  rw [inverseDFT_eq_charInverseDFT]
  have hcomp : (forwardDFT f ∘ multiFactorDualEquiv.symm) = charForwardDFT f := by
    ext χ
    rw [Function.comp_apply, forwardDFT_eq_charForwardDFT, AddEquiv.apply_symm_apply]
  rw [hcomp, charInverseDFT_charForwardDFT]

@[simp]
theorem forwardDFT_inverseDFT (fHat : MultiFactorGroup N → ℂ) :
    forwardDFT (inverseDFT fHat) = fHat := by
  ext j
  rw [forwardDFT_eq_charForwardDFT]
  have hinv : inverseDFT fHat = charInverseDFT (fHat ∘ multiFactorDualEquiv.symm) :=
    funext (inverseDFT_eq_charInverseDFT fHat)
  rw [hinv, charForwardDFT_charInverseDFT, Function.comp_apply, AddEquiv.symm_apply_apply]

@[simp, grind =]
theorem isFourierPair_iff (f fHat : MultiFactorGroup N → ℂ) :
    IsFourierPair f fHat ↔ fHat = forwardDFT f := by
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rw [h, inverseDFT_forwardDFT]

theorem isFourierPair_forwardDFT (f : MultiFactorGroup N → ℂ) :
    IsFourierPair f (forwardDFT f) :=
  (isFourierPair_iff f _).mpr rfl

/-- The zeroth multidimensional DFT entry equals the population mean:
$\hat{f}_0 = \mu(\boldsymbol{f})$. -/
theorem forwardDFT_zero_eq_mean (f : MultiFactorGroup N → ℂ) :
    forwardDFT f 0 = mean f := by
  rw [forwardDFT_eq_charForwardDFT, map_zero, charForwardDFT_zero_eq_mean]

@[simp]
theorem forwardDFT_allOnes :
    forwardDFT (allOnes : MultiFactorGroup N → ℂ) = stdBasis 0 := by
  ext j
  rw [forwardDFT_eq_charForwardDFT, charForwardDFT_allOnes]
  by_cases hj : j = 0
  · subst hj
    rw [map_zero]
    simp
  · have hχ : multiFactorDualEquiv j ≠ 0 :=
      fun h ↦ hj (multiFactorDualEquiv.injective (h.trans (map_zero _).symm))
    rw [stdBasis_of_ne hχ, stdBasis_of_ne hj]

/-- Forward convolution theorem on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$:
$\mathcal{F}(\boldsymbol{f} \ast \boldsymbol{g}) =
|G| (\hat{\boldsymbol{f}} \cdot \hat{\boldsymbol{g}})$. -/
theorem forwardDFT_circularConv (f g : MultiFactorGroup N → ℂ) :
    forwardDFT (circularConv f g) =
      (Fintype.card (MultiFactorGroup N) : ℂ) • (forwardDFT f * forwardDFT g) := by
  ext j
  rw [forwardDFT_eq_charForwardDFT, charForwardDFT_circularConv, Pi.smul_apply, Pi.smul_apply,
    Pi.mul_apply, Pi.mul_apply, forwardDFT_eq_charForwardDFT, forwardDFT_eq_charForwardDFT]

/-- Dual convolution theorem on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$:
$\mathcal{F}(\boldsymbol{f} \cdot \boldsymbol{g}) =
\hat{\boldsymbol{f}} \ast \hat{\boldsymbol{g}}$. -/
theorem forwardDFT_mul (f g : MultiFactorGroup N → ℂ) :
    forwardDFT (f * g) = circularConv (forwardDFT f) (forwardDFT g) := by
  ext j
  rw [forwardDFT_eq_charForwardDFT, charForwardDFT_mul, circularConv_apply, circularConv_apply]
  refine Fintype.sum_equiv multiFactorDualEquiv.toEquiv.symm _ _ fun χ ↦ ?_
  have h1 : multiFactorDualEquiv (j - multiFactorDualEquiv.toEquiv.symm χ) =
      multiFactorDualEquiv j - χ := by
    change multiFactorDualEquiv (j - multiFactorDualEquiv.symm χ) = _
    rw [map_sub, AddEquiv.apply_symm_apply]
  have h2 : multiFactorDualEquiv (multiFactorDualEquiv.toEquiv.symm χ) = χ :=
    multiFactorDualEquiv.apply_symm_apply χ
  rw [forwardDFT_eq_charForwardDFT, forwardDFT_eq_charForwardDFT, h1, h2]

/-- Autoconvolution theorem on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$:
$\mathcal{F}(\boldsymbol{f}^m) = \ast^m \hat{\boldsymbol{f}}$. -/
theorem forwardDFT_pow (m : ℕ) (f : MultiFactorGroup N → ℂ) :
    forwardDFT (f ^ m) = iterConv m (forwardDFT f) := by
  induction m with
  | zero =>
    have hpow : (f ^ 0 : MultiFactorGroup N → ℂ) = allOnes := by ext i; simp
    rw [hpow, forwardDFT_allOnes, iterConv_zero]
  | succ m ih =>
    rw [pow_succ, forwardDFT_mul, ih, iterConv_succ]

/-- Parseval–Plancherel theorem on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$:
$\langle \boldsymbol{f}, \boldsymbol{g} \rangle =
|G| \langle \hat{\boldsymbol{f}}, \hat{\boldsymbol{g}} \rangle$. -/
theorem groupInner_eq_card_mul_forwardDFT (f g : MultiFactorGroup N → ℂ) :
    groupInner f g =
      (Fintype.card (MultiFactorGroup N) : ℂ) * groupInner (forwardDFT f) (forwardDFT g) := by
  rw [groupInner_eq_card_mul_charForwardDFT]
  congr 1
  rw [groupInner_def, groupInner_def]
  refine Fintype.sum_equiv multiFactorDualEquiv.toEquiv.symm _ _ fun χ ↦ ?_
  have h2 : multiFactorDualEquiv (multiFactorDualEquiv.toEquiv.symm χ) = χ :=
    multiFactorDualEquiv.apply_symm_apply χ
  rw [forwardDFT_eq_charForwardDFT, forwardDFT_eq_charForwardDFT, h2]

/-- Parseval–Plancherel squared-norm identity on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$:
$\|\boldsymbol{f}\|^2 = |G| \|\hat{\boldsymbol{f}}\|^2$. -/
theorem groupNorm_sq_eq_card_mul_forwardDFT (f : MultiFactorGroup N → ℂ) :
    groupNorm f ^ 2 =
      (Fintype.card (MultiFactorGroup N) : ℝ) * groupNorm (forwardDFT f) ^ 2 := by
  rw [groupNorm_sq_eq_card_mul_charForwardDFT]
  congr 1
  rw [groupNorm_sq, groupNorm_sq]
  refine Fintype.sum_equiv multiFactorDualEquiv.toEquiv.symm _ _ fun χ ↦ ?_
  have h2 : multiFactorDualEquiv (multiFactorDualEquiv.toEquiv.symm χ) = χ :=
    multiFactorDualEquiv.apply_symm_apply χ
  rw [forwardDFT_eq_charForwardDFT, h2]

/-- Fourier transform of the complex conjugate on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$:
$\mathcal{F}(\overline{\boldsymbol{g}}) = \overline{\hat{\boldsymbol{g}}}_\ominus$. -/
theorem forwardDFT_star (g : MultiFactorGroup N → ℂ) :
    forwardDFT (star g) = negOrder (star (forwardDFT g)) := by
  ext j
  rw [forwardDFT_eq_charForwardDFT, charForwardDFT_star, negOrder_apply, Pi.star_apply,
    negOrder_apply, Pi.star_apply, forwardDFT_eq_charForwardDFT, map_neg]

/-- Conjugate symmetry of `forwardDFT` for real-valued functions: if
$\overline{\boldsymbol{g}} = \boldsymbol{g}$, then
$\hat{\boldsymbol{g}}_\ominus = \overline{\hat{\boldsymbol{g}}}$. -/
theorem negOrder_forwardDFT_of_star_eq {g : MultiFactorGroup N → ℂ} (hg : star g = g) :
    negOrder (forwardDFT g) = star (forwardDFT g) := by
  calc negOrder (forwardDFT g)
      = negOrder (forwardDFT (star g)) := by rw [hg]
    _ = negOrder (negOrder (star (forwardDFT g))) := by rw [forwardDFT_star]
    _ = star (forwardDFT g) := negOrder_negOrder _

/-- Parseval identity for `dotProduct` on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$:
$\langle\!\langle \boldsymbol{f}, \boldsymbol{g} \rangle\!\rangle =
|G| \langle\!\langle \hat{\boldsymbol{f}}, \hat{\boldsymbol{g}}_\ominus \rangle\!\rangle$. -/
theorem dotProduct_eq_card_mul_forwardDFT (f g : MultiFactorGroup N → ℂ) :
    f ⬝ᵥ g =
      (Fintype.card (MultiFactorGroup N) : ℂ) * (forwardDFT f ⬝ᵥ negOrder (forwardDFT g)) := by
  rw [dotProduct_eq_card_mul_charForwardDFT]
  congr 1
  simp only [dotProduct, negOrder_apply]
  refine Fintype.sum_equiv multiFactorDualEquiv.toEquiv.symm _ _ fun χ ↦ ?_
  have h1 : multiFactorDualEquiv (-multiFactorDualEquiv.toEquiv.symm χ) = -χ := by
    change multiFactorDualEquiv (-multiFactorDualEquiv.symm χ) = -χ
    rw [map_neg, AddEquiv.apply_symm_apply]
  have h2 : multiFactorDualEquiv (multiFactorDualEquiv.toEquiv.symm χ) = χ :=
    multiFactorDualEquiv.apply_symm_apply χ
  rw [forwardDFT_eq_charForwardDFT, forwardDFT_eq_charForwardDFT, h1, h2]

/-- Standard self-dual group-algebra isomorphism on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$
(Remark 2): the unnormalized Fourier transform identifies the convolution algebra
`AddMonoidAlgebra ℂ G` with $(L(G), +, \cdot)$. -/
noncomputable def convToPointwiseAlgEquiv :
    AddMonoidAlgebra ℂ (MultiFactorGroup N) ≃ₐ[ℂ] (MultiFactorGroup N → ℂ) :=
  convToCharPointwiseAlgEquiv.trans
    (AlgEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ) multiFactorDualEquiv.toEquiv.symm)

/-- Dual self-dual group-algebra isomorphism on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$
(Remark 2): `forwardDFT` identifies $(L(G), +, \cdot)$ with the convolution group algebra
`AddMonoidAlgebra ℂ G`. -/
noncomputable def pointwiseToConvAlgEquiv :
    (MultiFactorGroup N → ℂ) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (MultiFactorGroup N) :=
  pointwiseToCharConvAlgEquiv.trans
    (AddMonoidAlgebra.domCongr ℂ ℂ multiFactorDualEquiv.symm)

end MultiFactorDFT

/-! ### Section 2.5.2: The $a$-Diminished Transform -/

section DiminishedTransformBasic

variable {G : Type*} [Zero G]

/-- The $a$-diminished vector $\hat{\boldsymbol{f}}^{(a)} =
\hat{\boldsymbol{f}} - a \boldsymbol{e}_0$ obtained by subtracting $a \in \mathbb{C}$ from the
zeroth entry. -/
noncomputable def diminishedTransform (a : ℂ) (fHat : G → ℂ) : G → ℂ :=
  fHat - a • stdBasis 0

theorem diminishedTransform_def (a : ℂ) (fHat : G → ℂ) :
    diminishedTransform a fHat = fHat - a • stdBasis 0 := by rfl

@[simp, grind =]
theorem diminishedTransform_zero_apply (a : ℂ) (fHat : G → ℂ) :
    diminishedTransform a fHat 0 = fHat 0 - a := by
  simp [diminishedTransform_def]

theorem diminishedTransform_ne_zero_apply (a : ℂ) (fHat : G → ℂ) {j : G} (hj : j ≠ 0) :
    diminishedTransform a fHat j = fHat j := by
  simp [diminishedTransform_def, stdBasis_of_ne hj]

/-- Undiminished base case ($a = 0$): $\hat{\boldsymbol{f}}^{(0)} = \hat{\boldsymbol{f}}$. -/
@[simp]
theorem diminishedTransform_zero_param (fHat : G → ℂ) :
    diminishedTransform 0 fHat = fHat := by
  simp [diminishedTransform_def]

end DiminishedTransformBasic

section DiminishedTransformGroup

variable {G : Type*} [AddCommGroup G]

@[simp]
theorem negOrder_diminishedTransform (a : ℂ) (fHat : G → ℂ) :
    negOrder (diminishedTransform a fHat) = diminishedTransform a (negOrder fHat) := by
  ext j
  by_cases hj : j = 0
  · subst hj; simp
  · have hnj : -j ≠ 0 := neg_ne_zero.mpr hj
    rw [negOrder_apply, diminishedTransform_ne_zero_apply a fHat hnj,
      diminishedTransform_ne_zero_apply a (negOrder fHat) hj, negOrder_apply]

end DiminishedTransformGroup

section DiminishedTransformDFT

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Bias-shift Fourier pair on a general finite abelian group:
$\mathcal{F}(\boldsymbol{f} - a \boldsymbol{1}) = \hat{\boldsymbol{f}}^{(a)}$. -/
theorem charForwardDFT_sub_const (a : ℂ) (f : G → ℂ) :
    charForwardDFT (f - a • allOnes) = diminishedTransform a (charForwardDFT f) := by
  rw [diminishedTransform_def, ← charForwardDFT_allOnes, charForwardDFT_def, charForwardDFT_def,
    charForwardDFT_def, AddChar.dft_sub, AddChar.dft_smul, smul_sub, smul_comm]

/-- Mean-diminished transform at $j = 0$: $(\hat{\boldsymbol{f}}^{(\mu)})_0 = 0$. -/
theorem diminishedTransform_mean_charForwardDFT_zero (f : G → ℂ) :
    diminishedTransform (mean f) (charForwardDFT f) 0 = 0 := by
  rw [diminishedTransform_zero_apply, charForwardDFT_zero_eq_mean, sub_self]

end DiminishedTransformDFT

section DiminishedTransformMultiFactor

variable {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]

/-- Bias-shift Fourier pair on $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$:
$\mathcal{F}(\boldsymbol{f} - a \boldsymbol{1}) = \hat{\boldsymbol{f}}^{(a)}$. -/
theorem forwardDFT_sub_const (a : ℂ) (f : MultiFactorGroup N → ℂ) :
    forwardDFT (f - a • allOnes) = diminishedTransform a (forwardDFT f) := by
  ext j
  by_cases hj : j = 0
  · subst hj
    rw [forwardDFT_eq_charForwardDFT, map_zero, charForwardDFT_sub_const,
      diminishedTransform_zero_apply, diminishedTransform_zero_apply,
      charForwardDFT_zero_eq_mean, forwardDFT_zero_eq_mean]
  · have hχ : multiFactorDualEquiv j ≠ 0 :=
      fun h ↦ hj (multiFactorDualEquiv.injective (h.trans (map_zero _).symm))
    rw [forwardDFT_eq_charForwardDFT, charForwardDFT_sub_const,
      diminishedTransform_ne_zero_apply _ _ hχ, diminishedTransform_ne_zero_apply _ _ hj,
      forwardDFT_eq_charForwardDFT]

/-- Mean-diminished multidimensional DFT at $j = 0$: $(\hat{\boldsymbol{f}}^{(\mu)})_0 = 0$. -/
theorem diminishedTransform_mean_forwardDFT_zero (f : MultiFactorGroup N → ℂ) :
    diminishedTransform (mean f) (forwardDFT f) 0 = 0 := by
  rw [diminishedTransform_zero_apply, forwardDFT_zero_eq_mean, sub_self]

end DiminishedTransformMultiFactor

end Papers.arxiv_2605_02248
