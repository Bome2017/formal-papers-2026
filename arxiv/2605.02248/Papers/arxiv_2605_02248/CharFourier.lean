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

public import Papers.arxiv_2605_02248.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Normalized Character-Dual Discrete Fourier Transform and Group-Algebra Duality

Formalizes the finite-abelian character-dual discrete Fourier transform and basic harmonic-analysis
theorems of Section 2.5 (including Section 2.5.1 and Remark 2) of Matthew A. Herman and Stephen
Doro, *Statistics of a multi-factor function from its Fourier transform* (`arXiv:2605.02248`),
under standard Lean axioms:

1. **Normalized character-dual DFT** (`charForwardDFT`, `charInverseDFT`, `IsCharFourierPair`),
   exact Fourier inversion, and zeroth-entry mean identity $\hat{f}_0 = \mu(\boldsymbol{f})$.
2. **Convolution and Parseval–Plancherel theorems** (`charForwardDFT_circularConv`,
   `charForwardDFT_mul`, `charForwardDFT_pow`, `groupInner_eq_card_mul_charForwardDFT`,
   `groupNorm_sq_eq_card_mul_charForwardDFT`, `charForwardDFT_star`,
   `negOrder_charForwardDFT_of_star_eq`, `dotProduct_eq_card_mul_charForwardDFT`).
3. **Group-algebra isomorphisms** (`convToCharPointwiseAlgEquiv` and
   `pointwiseToCharConvAlgEquiv`) between $(L(G), +, \ast)$, $(L(\widehat{G}), +, \cdot)$,
   $(L(G), +, \cdot)$, and `AddMonoidAlgebra ℂ (AddChar G ℂ)`.

## Main declarations

* `Papers.arxiv_2605_02248.charForwardDFT`, `Papers.arxiv_2605_02248.charInverseDFT`,
  `Papers.arxiv_2605_02248.IsCharFourierPair`: normalized forward/inverse DFT and Fourier-pair
  predicate on a finite abelian group $G$.
* `Papers.arxiv_2605_02248.convToCharPointwiseAlgEquiv`,
  `Papers.arxiv_2605_02248.pointwiseToCharConvAlgEquiv`: standard and dual group-algebra
  isomorphisms (Remark 2).

## Source correspondence

* `Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`:
  - `\label{Def:DFT}`,
    `\label{Eq:hat{f}=mu}` (lines 183–204): `charForwardDFT`, `charInverseDFT`,
    `IsCharFourierPair`, `charForwardDFT_zero_eq_mean`.
  - `\label{Def:ConvThm_fdotg_fconvg}`, Remark 2 (lines 206–239): `charForwardDFT_circularConv`,
    `charForwardDFT_mul`, `charForwardDFT_pow`, `groupInner_eq_card_mul_charForwardDFT`,
    `dotProduct_eq_card_mul_charForwardDFT`, `convToCharPointwiseAlgEquiv`,
    `pointwiseToCharConvAlgEquiv`.

## Formalization Notes

None in this section.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2605_02248

section CharStarHelper

variable {G : Type*} [AddCommGroup G] [Finite G]

private lemma star_addChar_apply_neg (χ : AddChar G ℂ) (x : G) :
    star (χ x) = χ (-x) := by
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]

end CharStarHelper

section CharDFT

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma card_complex_ne_zero : (Fintype.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Normalized forward discrete Fourier transform $\mathcal{F}(\boldsymbol{f})(\chi) =
|G|^{-1} \sum_{x \in G} \chi(-x) f(x)$ on a finite abelian group $G$. -/
noncomputable def charForwardDFT (f : G → ℂ) : AddChar G ℂ → ℂ :=
  (Fintype.card G : ℂ)⁻¹ • AddChar.dft f

theorem charForwardDFT_def (f : G → ℂ) :
    charForwardDFT f = (Fintype.card G : ℂ)⁻¹ • AddChar.dft f := by rfl

@[simp, grind =]
theorem charForwardDFT_apply (f : G → ℂ) (χ : AddChar G ℂ) :
    charForwardDFT f χ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ (-x) * f x := by
  simp [charForwardDFT_def, smul_eq_mul]

/-- Inverse discrete Fourier transform $\mathcal{F}^{-1}(\hat{\boldsymbol{f}})(x) =
\sum_{\chi \in \widehat{G}} \chi(x) \hat{f}(\chi)$ matching the $|G|^{-1}$-forward normalization. -/
noncomputable def charInverseDFT (fHat : AddChar G ℂ → ℂ) : G → ℂ :=
  (Fintype.card G : ℂ) • AddChar.dftInv fHat

theorem charInverseDFT_def (fHat : AddChar G ℂ → ℂ) :
    charInverseDFT fHat = (Fintype.card G : ℂ) • AddChar.dftInv fHat := by rfl

@[simp, grind =]
theorem charInverseDFT_apply (fHat : AddChar G ℂ → ℂ) (x : G) :
    charInverseDFT fHat x = ∑ χ : AddChar G ℂ, χ x * fHat χ := by
  rw [charInverseDFT_def, Pi.smul_apply, AddChar.dftInv_apply, smul_smul,
    mul_inv_cancel₀ card_complex_ne_zero, one_smul]
  simp [smul_eq_mul]

/-- Predicate asserting that $\boldsymbol{f}$ and $\hat{\boldsymbol{f}}$ form a Fourier pair
$\boldsymbol{f} \stackrel{\mathcal{F}}{\rightleftharpoons} \hat{\boldsymbol{f}}$ on $G$ and
$\widehat{G}$. -/
def IsCharFourierPair (f : G → ℂ) (fHat : AddChar G ℂ → ℂ) : Prop :=
  fHat = charForwardDFT f ∧ f = charInverseDFT fHat

@[simp]
theorem charInverseDFT_charForwardDFT (f : G → ℂ) :
    charInverseDFT (charForwardDFT f) = f := by
  rw [charForwardDFT_def, charInverseDFT_def, AddChar.dftInv_smul, smul_smul,
    mul_inv_cancel₀ card_complex_ne_zero, one_smul, AddChar.dftInv_dft]

@[simp]
theorem charForwardDFT_charInverseDFT (fHat : AddChar G ℂ → ℂ) :
    charForwardDFT (charInverseDFT fHat) = fHat := by
  rw [charForwardDFT_def, charInverseDFT_def, AddChar.dft_smul, smul_smul,
    inv_mul_cancel₀ card_complex_ne_zero, one_smul, AddChar.dft_dftInv]

@[simp, grind =]
theorem isCharFourierPair_iff (f : G → ℂ) (fHat : AddChar G ℂ → ℂ) :
    IsCharFourierPair f fHat ↔ fHat = charForwardDFT f := by
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rw [h, charInverseDFT_charForwardDFT]

theorem isCharFourierPair_charForwardDFT (f : G → ℂ) :
    IsCharFourierPair f (charForwardDFT f) :=
  (isCharFourierPair_iff f _).mpr rfl

/-- The zeroth Fourier coefficient equals the population mean: $\hat{f}_0 = \mu(\boldsymbol{f})$. -/
theorem charForwardDFT_zero_eq_mean (f : G → ℂ) :
    charForwardDFT f 0 = mean f := by
  rw [charForwardDFT_def, Pi.smul_apply, AddChar.dft_apply_zero, smul_eq_mul, mean_def]

@[simp]
theorem charForwardDFT_allOnes :
    charForwardDFT (allOnes : G → ℂ) = stdBasis 0 := by
  ext χ
  rw [charForwardDFT_apply]
  simp only [allOnes_apply, mul_one]
  have hsum : ∑ x : G, χ (-x) = ∑ x : G, (-χ) x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [AddChar.neg_apply, AddChar.map_neg_eq_inv]
  classical
  rw [hsum, AddChar.sum_eq_ite]
  by_cases hχ : χ = 0
  · subst hχ
    simp
  · have hnχ : -χ ≠ 0 := neg_ne_zero.mpr hχ
    simp [hnχ, stdBasis_of_ne hχ]

/-- Forward convolution theorem: $\mathcal{F}(\boldsymbol{f} \ast \boldsymbol{g}) =
|G| (\hat{\boldsymbol{f}} \cdot \hat{\boldsymbol{g}})$. -/
theorem charForwardDFT_circularConv (f g : G → ℂ) :
    charForwardDFT (circularConv f g) =
      (Fintype.card G : ℂ) • (charForwardDFT f * charForwardDFT g) := by
  rw [circularConv_eq_discreteConv, charForwardDFT_def, AddChar.dft_discreteConv]
  ext χ
  simp only [Pi.smul_apply, Pi.mul_apply, charForwardDFT_def, smul_eq_mul]
  have hcard := card_complex_ne_zero (G := G)
  calc (Fintype.card G : ℂ)⁻¹ * (AddChar.dft f χ * AddChar.dft g χ)
      = ((Fintype.card G : ℂ) * (Fintype.card G : ℂ)⁻¹) *
          ((Fintype.card G : ℂ)⁻¹ * (AddChar.dft f χ * AddChar.dft g χ)) := by
          rw [mul_inv_cancel₀ hcard, one_mul]
    _ = (Fintype.card G : ℂ) *
          (((Fintype.card G : ℂ)⁻¹ * AddChar.dft f χ) *
            ((Fintype.card G : ℂ)⁻¹ * AddChar.dft g χ)) := by ring

/-- Dual convolution theorem: $\mathcal{F}(\boldsymbol{f} \cdot \boldsymbol{g}) =
\hat{\boldsymbol{f}} \ast \hat{\boldsymbol{g}}$. -/
theorem charForwardDFT_mul (f g : G → ℂ) :
    charForwardDFT (f * g) = circularConv (charForwardDFT f) (charForwardDFT g) := by
  apply Function.LeftInverse.injective (charForwardDFT_charInverseDFT (G := G))
  rw [charInverseDFT_charForwardDFT]
  symm
  ext x
  simp only [charInverseDFT_apply, circularConv_apply, Pi.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [← charInverseDFT_charForwardDFT g, charInverseDFT_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  calc (∑ χ : AddChar G ℂ, χ x * (charForwardDFT f (χ - ψ) * charForwardDFT g ψ))
      = (∑ η : AddChar G ℂ, (η + ψ) x * (charForwardDFT f η * charForwardDFT g ψ)) := by
          refine Fintype.sum_equiv (Equiv.subRight ψ) _ _ fun χ ↦ ?_
          simp [Equiv.subRight_apply]
    _ = (∑ η : AddChar G ℂ, (η x * charForwardDFT f η) * (ψ x * charForwardDFT g ψ)) := by
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [AddChar.add_apply]
          ring
    _ = (∑ η : AddChar G ℂ, η x * charForwardDFT f η) * (ψ x * charForwardDFT g ψ) := by
          rw [← Finset.sum_mul]
    _ = f x * (ψ x * charForwardDFT g ψ) := by
          rw [← charInverseDFT_apply, charInverseDFT_charForwardDFT]

/-- Autoconvolution theorem: $\mathcal{F}(\boldsymbol{f}^m) = \ast^m \hat{\boldsymbol{f}}$ for
every integer $m \ge 0$. -/
theorem charForwardDFT_pow (m : ℕ) (f : G → ℂ) :
    charForwardDFT (f ^ m) = iterConv m (charForwardDFT f) := by
  induction m with
  | zero =>
    have hpow : (f ^ 0 : G → ℂ) = allOnes := by ext x; simp
    rw [hpow, charForwardDFT_allOnes, iterConv_zero]
  | succ m ih =>
    rw [pow_succ, charForwardDFT_mul, ih, iterConv_succ]

/-- Parseval–Plancherel theorem for `groupInner`:
$\langle \boldsymbol{f}, \boldsymbol{g} \rangle =
|G| \langle \hat{\boldsymbol{f}}, \hat{\boldsymbol{g}} \rangle$. -/
theorem groupInner_eq_card_mul_charForwardDFT (f g : G → ℂ) :
    groupInner f g =
      (Fintype.card G : ℂ) * groupInner (charForwardDFT f) (charForwardDFT g) := by
  have h := AddChar.sum_inner_dft_eq g f
  have hL : (∑ x : G, ⟪g x, f x⟫_ℂ) = groupInner f g := by
    rw [groupInner_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [RCLike.inner_apply]
  have hR : (∑ χ : AddChar G ℂ, ⟪AddChar.dft g χ, AddChar.dft f χ⟫_ℂ) =
      (Fintype.card G : ℂ) ^ 2 * groupInner (charForwardDFT f) (charForwardDFT g) := by
    rw [groupInner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.star_def, charForwardDFT_def, charForwardDFT_def,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_inv₀, map_natCast]
    have hcard := card_complex_ne_zero (G := G)
    calc AddChar.dft f χ * (starRingEnd ℂ) (AddChar.dft g χ)
        = ((Fintype.card G : ℂ) * (Fintype.card G : ℂ)⁻¹) ^ 2 *
            (AddChar.dft f χ * (starRingEnd ℂ) (AddChar.dft g χ)) := by
              rw [mul_inv_cancel₀ hcard, one_pow, one_mul]
      _ = (Fintype.card G : ℂ) ^ 2 *
            (((Fintype.card G : ℂ)⁻¹ * AddChar.dft f χ) *
              ((Fintype.card G : ℂ)⁻¹ * (starRingEnd ℂ) (AddChar.dft g χ))) := by ring
  rw [hL, hR] at h
  have hcard := card_complex_ne_zero (G := G)
  calc groupInner f g
      = (Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ) * groupInner f g) := by
          rw [inv_mul_cancel_left₀ hcard]
    _ = (Fintype.card G : ℂ)⁻¹ *
          ((Fintype.card G : ℂ) ^ 2 * groupInner (charForwardDFT f) (charForwardDFT g)) := by
          rw [← h]
    _ = (Fintype.card G : ℂ) * groupInner (charForwardDFT f) (charForwardDFT g) := by
          rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Parseval–Plancherel squared-norm identity:
$\|\boldsymbol{f}\|^2 = |G| \|\hat{\boldsymbol{f}}\|^2$. -/
theorem groupNorm_sq_eq_card_mul_charForwardDFT (f : G → ℂ) :
    groupNorm f ^ 2 = (Fintype.card G : ℝ) * groupNorm (charForwardDFT f) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_pow,
    ofReal_groupNorm_sq, ofReal_groupNorm_sq]
  exact groupInner_eq_card_mul_charForwardDFT f f

/-- Fourier transform of the complex conjugate:
$\mathcal{F}(\overline{\boldsymbol{g}}) = \overline{\hat{\boldsymbol{g}}}_\ominus$. -/
theorem charForwardDFT_star (g : G → ℂ) :
    charForwardDFT (star g) = negOrder (star (charForwardDFT g)) := by
  ext χ
  rw [charForwardDFT_apply, negOrder_apply, Pi.star_apply, charForwardDFT_apply,
    RCLike.star_def, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, map_mul]
  congr 1
  rw [← RCLike.star_def, star_addChar_apply_neg, neg_neg, AddChar.neg_apply, AddChar.map_neg_eq_inv]

/-- Conjugate symmetry of the Fourier transform for real-valued functions: if
$\overline{\boldsymbol{g}} = \boldsymbol{g}$, then
$\hat{\boldsymbol{g}}_\ominus = \overline{\hat{\boldsymbol{g}}}$. -/
theorem negOrder_charForwardDFT_of_star_eq {g : G → ℂ} (hg : star g = g) :
    negOrder (charForwardDFT g) = star (charForwardDFT g) := by
  calc negOrder (charForwardDFT g)
      = negOrder (charForwardDFT (star g)) := by rw [hg]
    _ = negOrder (negOrder (star (charForwardDFT g))) := by rw [charForwardDFT_star]
    _ = star (charForwardDFT g) := negOrder_negOrder _

/-- Parseval identity for the unconjugated dot product:
$\langle\!\langle \boldsymbol{f}, \boldsymbol{g} \rangle\!\rangle =
|G| \langle\!\langle \hat{\boldsymbol{f}}, \hat{\boldsymbol{g}}_\ominus \rangle\!\rangle$. -/
theorem dotProduct_eq_card_mul_charForwardDFT (f g : G → ℂ) :
    f ⬝ᵥ g = (Fintype.card G : ℂ) * (charForwardDFT f ⬝ᵥ negOrder (charForwardDFT g)) := by
  rw [dotProduct_eq_groupInner_star, groupInner_eq_card_mul_charForwardDFT, charForwardDFT_star]
  congr 1
  simp [groupInner_def, dotProduct]

private lemma addMonoidAlgebra_coeff_mul_eq {H : Type*} [AddCommGroup H] [Fintype H]
    (x y : AddMonoidAlgebra ℂ H) (h : H) :
    (x * y).coeff h = ∑ k : H, x.coeff k * y.coeff (h - k) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have heq : ∀ l : H, k + l = h ↔ l = h - k := fun l ↦
    ⟨eq_sub_of_add_eq', fun hl ↦ by subst hl; abel⟩
  simp [heq]

/-- Standard group-algebra isomorphism (Remark 2): the unnormalized Fourier transform `AddChar.dft`
identifies the convolution algebra `AddMonoidAlgebra ℂ G` with the pointwise algebra
$(L(\widehat{G}), +, \cdot)$. -/
noncomputable def convToCharPointwiseAlgEquiv :
    AddMonoidAlgebra ℂ G ≃ₐ[ℂ] (AddChar G ℂ → ℂ) :=
  AlgEquiv.ofBijective
    { toFun := fun f ↦ AddChar.dft (Finsupp.equivFunOnFinite f.coeff)
      map_one' := by
        ext χ
        rw [Pi.one_apply, AddChar.dft_apply]
        simp only [AddMonoidAlgebra.one_def, Finsupp.equivFunOnFinite_apply]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro x _ hx
          classical
          simp [Ne.symm hx]
        · intro hmem; exact absurd (Finset.mem_univ (0 : G)) hmem
      map_mul' := fun f g ↦ by
        have hconv : Finsupp.equivFunOnFinite (f * g).coeff =
            AddChar.discreteConv (Finsupp.equivFunOnFinite f.coeff)
              (Finsupp.equivFunOnFinite g.coeff) := by
          ext x
          rw [Finsupp.equivFunOnFinite_apply, addMonoidAlgebra_coeff_mul_eq,
            AddChar.discreteConv_apply]
          rfl
        rw [hconv, AddChar.dft_discreteConv]
      map_zero' := by
        have hz : Finsupp.equivFunOnFinite (0 : AddMonoidAlgebra ℂ G).coeff = 0 := by
          ext x; simp
        rw [hz, AddChar.dft_zero]
      map_add' := fun f g ↦ by
        have hadd : Finsupp.equivFunOnFinite (f + g).coeff =
            Finsupp.equivFunOnFinite f.coeff + Finsupp.equivFunOnFinite g.coeff := by
          ext x; simp
        rw [hadd, AddChar.dft_add]
      commutes' := fun c ↦ by
        ext χ
        rw [Algebra.algebraMap_eq_smul_one, Pi.algebraMap_apply, Algebra.algebraMap_self_apply]
        have hsmul : Finsupp.equivFunOnFinite (c • (1 : AddMonoidAlgebra ℂ G)).coeff =
            c • Finsupp.equivFunOnFinite (1 : AddMonoidAlgebra ℂ G).coeff := by
          ext x; simp
        rw [hsmul, AddChar.dft_smul, Pi.smul_apply, AddChar.dft_apply]
        simp only [AddMonoidAlgebra.one_def, Finsupp.equivFunOnFinite_apply, smul_eq_mul]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro x _ hx
          classical
          simp [Ne.symm hx]
        · intro hmem; exact absurd (Finset.mem_univ (0 : G)) hmem }
    ⟨fun f g h ↦ by
      have hc : f.coeff = g.coeff :=
        Finsupp.equivFunOnFinite.injective (AddChar.dft_injective h)
      exact AddMonoidAlgebra.coeff_inj.mp hc,
     fun F ↦ ⟨AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (AddChar.dftInv F)), by
      change AddChar.dft (AddChar.dftInv F) = F
      exact AddChar.dft_dftInv F⟩⟩

/-- Dual group-algebra isomorphism (Remark 2): `charForwardDFT` identifies the
pointwise-multiplication algebra $(L(G), +, \cdot)$ with the convolution group algebra
`AddMonoidAlgebra ℂ (AddChar G ℂ)`. -/
noncomputable def pointwiseToCharConvAlgEquiv :
    (G → ℂ) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (AddChar G ℂ) :=
  AlgEquiv.ofBijective
    { toFun := fun f ↦ AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (charForwardDFT f))
      map_one' := by
        rw [← AddMonoidAlgebra.coeff_inj]
        ext χ
        have hone : (1 : G → ℂ) = allOnes := by ext x; simp
        change charForwardDFT (1 : G → ℂ) χ =
          (1 : AddMonoidAlgebra ℂ (AddChar G ℂ)).coeff χ
        rw [hone, charForwardDFT_allOnes]
        classical
        rw [stdBasis_eq_piSingle, AddMonoidAlgebra.one_def]
        by_cases hχ : χ = 0
        · subst hχ; simp
        · simp [hχ]
      map_mul' := fun f g ↦ by
        rw [← AddMonoidAlgebra.coeff_inj]
        ext χ
        rw [addMonoidAlgebra_coeff_mul_eq]
        change charForwardDFT (f * g) χ =
          ∑ ψ : AddChar G ℂ, charForwardDFT f ψ * charForwardDFT g (χ - ψ)
        rw [charForwardDFT_mul, circularConv_eq_discreteConv, AddChar.discreteConv_apply]
      map_zero' := by
        rw [← AddMonoidAlgebra.coeff_inj]
        ext χ
        change charForwardDFT (0 : G → ℂ) χ = 0
        simp
      map_add' := fun f g ↦ by
        rw [← AddMonoidAlgebra.coeff_inj]
        ext χ
        change charForwardDFT (f + g) χ = charForwardDFT f χ + charForwardDFT g χ
        rw [charForwardDFT_def, charForwardDFT_def, charForwardDFT_def, AddChar.dft_add, smul_add]
        rfl
      commutes' := fun c ↦ by
        rw [← AddMonoidAlgebra.coeff_inj]
        ext χ
        have hc : (algebraMap ℂ (G → ℂ)) c = c • allOnes := by ext x; simp
        change charForwardDFT ((algebraMap ℂ (G → ℂ)) c) χ =
          (algebraMap ℂ (AddMonoidAlgebra ℂ (AddChar G ℂ)) c).coeff χ
        rw [hc, charForwardDFT_def, AddChar.dft_smul, smul_comm, ← charForwardDFT_def,
          charForwardDFT_allOnes]
        classical
        rw [Pi.smul_apply, stdBasis_eq_piSingle, Algebra.algebraMap_eq_smul_one,
          AddMonoidAlgebra.one_def]
        by_cases hχ : χ = 0
        · subst hχ; simp
        · simp [hχ] }
    ⟨fun f g h ↦ by
      have hc := AddMonoidAlgebra.coeff_inj.mpr h
      have h' : charForwardDFT f = charForwardDFT g :=
        Finsupp.equivFunOnFinite.symm.injective hc
      calc f = charInverseDFT (charForwardDFT f) := (charInverseDFT_charForwardDFT f).symm
        _ = charInverseDFT (charForwardDFT g) := by rw [h']
        _ = g := charInverseDFT_charForwardDFT g,
     fun y ↦ ⟨charInverseDFT (Finsupp.equivFunOnFinite y.coeff), by
      rw [← AddMonoidAlgebra.coeff_inj]
      ext χ
      change charForwardDFT (charInverseDFT (Finsupp.equivFunOnFinite y.coeff)) χ = y.coeff χ
      rw [charForwardDFT_charInverseDFT]
      rfl⟩⟩

end CharDFT

end Papers.arxiv_2605_02248
