module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Carenini, Leonardo Franchi, "A
   strengthening of Chang's lemma", arXiv:2605.07916, https://arxiv.org/abs/2605.07916. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.Energy
public import Papers.arxiv_2605_07916.FiniteFieldChang

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Localized Counting Lemma for Additive Energy over Finite-Field Vector Spaces

This module formalizes under standard Lean axioms the 4-point additive energy multilinear form
$\Lambda_4$, its exact Fourier expansion, the fibre-density model
$g(x) = \mathbb{E}_{y \in x + W} \mathbf{1}_A(y)$, the global and localized counting lemmas for
additive energy over $\mathbb{F}_p^n$, the classical Fourier $\ell^1$-weighted counting bound, and a
concrete non-degenerate 3-dimensional witness over $\mathbb{F}_3^3$ from Carenini and Franchi (*A
strengthening of Chang's lemma*, `arXiv:2605.07916`).

Given $A \subseteq \mathbb{F}_p^n$ of density $\alpha > 0$ and $\varepsilon \in (0, 1)$, the
classical Chang's lemma yields a bounded-codimension subspace $W \le \mathbb{F}_p^n$ whose
fibre-density model $g$ approximates the global additive energy $\Lambda_4(\mathbf{1}_A)$ up to
$\varepsilon^2 \alpha^3$, whereas inserting coset-constant bounded weights $q_1, q_2, q_3, q_4$ into
the classical Fourier argument incurs a factor
$\min_{1 \le i < j \le 4} \|\widehat{q}_i\|_{\ell^1} \|\widehat{q}_j\|_{\ell^1}$. Combining
cosetwise $\ell^1$ cancellation from the strengthened Chang's lemma with fiberwise Fourier analysis
on $W$ and $\mathbb{F}_p^n / W$ removes the Fourier $\ell^1$ weight dependence completely, giving
the uniform localized counting bound
$$\|\Lambda_4(q_1\mathbf{1}_A, q_2\mathbf{1}_A, q_3\mathbf{1}_A, q_4\mathbf{1}_A) -
  \Lambda_4(q_1 g, q_2 g, q_3 g, q_4 g)\| \le \varepsilon^2 \alpha^3$$
for all coset-constant functions $q_1, q_2, q_3, q_4$ satisfying $\|q_i\|_\infty \le 1$.

## Main declarations

* `Papers.arxiv_2605_07916.addQuadruples`, `Papers.arxiv_2605_07916.card_addQuadruples`,
  `Papers.arxiv_2605_07916.lambda4Form`, `Papers.arxiv_2605_07916.lambda4`,
  `Papers.arxiv_2605_07916.lambda4_fpIndicator_eq_addEnergy_div`,
  `Papers.arxiv_2605_07916.lambda4_fpIndicator_fp`,
  `Papers.arxiv_2605_07916.lambda4Form_eq_sum_fourierTransform`,
  `Papers.arxiv_2605_07916.lambda4_eq_sum_norm_fourierTransform_pow_four`,
  `Papers.arxiv_2605_07916.lambda4Form_eq_sum_fpFourier`,
  `Papers.arxiv_2605_07916.lambda4_eq_sum_norm_fpFourier_pow_four`:
  additive quadruples $x_1 + x_2 = x_3 + x_4$, 4-point multilinear form $\Lambda_4(f_1,f_2,f_3,f_4)$
  and diagonal $\Lambda_4(f)$, additive energy normalization, and exact Fourier identities on finite
  abelian groups and $\mathbb{F}_p^n$.
* `Papers.arxiv_2605_07916.fibreDensityModel`,
  `Papers.arxiv_2605_07916.forall_add_mem_eq_iff_forall_mkQ_eq`,
  `Papers.arxiv_2605_07916.expect_fibreDensityModel_eq_dens`,
  `Papers.arxiv_2605_07916.fpFourier_fibreDensityModel`:
  fibre-density model $g(x) = \mathbb{E}_{y \in x + W} \mathbf{1}_A(y)$, coset-constancy
  characterizations, boundedness, global expectation $\alpha$, and Fourier frequency projection onto
  $W^\perp$.
* `Papers.arxiv_2605_07916.subspaceCharRestrict`,
  `Papers.arxiv_2605_07916.subspaceCharRestrict_surjective`,
  `Papers.arxiv_2605_07916.cosetFourierMag`,
  `Papers.arxiv_2605_07916.norm_lambda4Form_sub_fibreDensityModel_le_of_coset_bound`,
  `Papers.arxiv_2605_07916.localized_counting`,
  `Papers.arxiv_2605_07916.localized_counting_mkQ`:
  character restriction $\mathbb{F}_p^n \twoheadrightarrow \widehat{W}$ with kernel $W^\perp$,
  well-defined coset Fourier magnitudes $a_\gamma(z)$, fiberwise decomposition and quotient
  $\Lambda_4(a_\gamma)$ bound, and the uniform localized counting lemma.
* `Papers.arxiv_2605_07916.norm_lambda4_sub_fibreDensityModel_le_of_subset_fpLargeSpectrum`,
  `Papers.arxiv_2605_07916.counting_lemma`,
  `Papers.arxiv_2605_07916.fpSpectralNorm`,
  `Papers.arxiv_2605_07916.norm_lambda4Form_sub_le_mul_fpSpectralNorm`,
  `Papers.arxiv_2605_07916.norm_lambda4Form_sub_le_inf_fpSpectralNorm`,
  `Papers.arxiv_2605_07916.classical_weighted_counting`:
  global additive-energy counting lemma and classical Fourier $\ell^1$-weighted bounds.
* `Papers.arxiv_2605_07916.f3OscWeight1`, `Papers.arxiv_2605_07916.f3OscWeight2`,
  `Papers.arxiv_2605_07916.localized_counting_f3Hyperplane`:
  concrete non-degenerate 3-dimensional witness over $\mathbb{F}_3^3$ with explicit oscillatory
  coset weights.

## Source correspondence

* `main.tex`:
  - Section 1.2 (lines 337–349, 360–362, 368–382): `addQuadruples`, `lambda4Form`, `lambda4`,
    `lambda4_fpIndicator_eq_addEnergy_div`, `lambda4_fpIndicator_fp`,
    `lambda4Form_eq_sum_fourierTransform`, `lambda4_eq_sum_norm_fourierTransform_pow_four`,
    `lambda4Form_eq_sum_fpFourier`, `lambda4_eq_sum_norm_fpFourier_pow_four`.
  - Section 1.2 (lines 351–362): `fibreDensityModel`, `fpFourier_fibreDensityModel`,
    `norm_lambda4_sub_fibreDensityModel_le_of_subset_fpLargeSpectrum`, `counting_lemma`.
  - Section 1.2 & Section 3 (lines 384–394, 617–795): `subspaceCharRestrict`,
    `subspaceCharRestrict_surjective`, `cosetFourierMag`,
    `norm_lambda4Form_sub_fibreDensityModel_le_of_coset_bound`, `localized_counting`,
    `localized_counting_mkQ`.
  - Section 1.2 (lines 395–407): `fpSpectralNorm`, `fpSpectralNorm_eq_spectralNorm`,
    `norm_lambda4Form_sub_le_mul_fpSpectralNorm`, `norm_lambda4Form_sub_le_inf_fpSpectralNorm`,
    `classical_weighted_counting`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2605_07916

/-! ### Additive Quadruples, 4-Point Multilinear Form $\Lambda_4$, and Fourier Identities -/

/-- Finite set of additive quadruples
$\{(x_1, x_2, x_3, x_4) \in G^4 : x_1 + x_2 = x_3 + x_4\}$ in a finite additive abelian group $G$.
-/
noncomputable def addQuadruples (G : Type*) [AddCommGroup G] [Fintype G] :
    Finset (G × G × G × G) :=
  @Finset.filter _ (fun t : G × G × G × G ↦ t.1 + t.2.1 = t.2.2.1 + t.2.2.2)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `addQuadruples`. -/
theorem addQuadruples_def (G : Type*) [AddCommGroup G] [Fintype G] :
    addQuadruples G =
      @Finset.filter _ (fun t : G × G × G × G ↦ t.1 + t.2.1 = t.2.2.1 + t.2.2.2)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `addQuadruples`. -/
@[simp, grind =]
theorem mem_addQuadruples_iff {G : Type*} [AddCommGroup G] [Fintype G] {t : G × G × G × G} :
    t ∈ addQuadruples G ↔ t.1 + t.2.1 = t.2.2.1 + t.2.2.2 := by
  classical
  rw [addQuadruples_def, Finset.mem_filter]
  simp

private def addQuadrupleEmbed (G : Type*) [AddCommGroup G] :
    (G × G × G) ↪ (G × G × G × G) where
  toFun u := (u.1, u.2.1, u.2.2, u.1 + u.2.1 - u.2.2)
  inj' u v h := by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)

private theorem addQuadruples_eq_map (G : Type*) [AddCommGroup G] [Fintype G] :
    addQuadruples G = (Finset.univ : Finset (G × G × G)).map (addQuadrupleEmbed G) := by
  ext ⟨x₁, x₂, x₃, x₄⟩
  simp only [mem_addQuadruples_iff, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ ⟨(x₁, x₂, x₃), ?_⟩, ?_⟩
  · change (x₁, x₂, x₃, x₁ + x₂ - x₃) = (x₁, x₂, x₃, x₄)
    rw [sub_eq_of_eq_add' h]
  · rintro ⟨⟨u₁, u₂, u₃⟩, h⟩
    change (u₁, u₂, u₃, u₁ + u₂ - u₃) = (x₁, x₂, x₃, x₄) at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    abel

/-- Every finite additive abelian group $G$ has exactly $|G|^3$ additive quadruples. -/
theorem card_addQuadruples (G : Type*) [AddCommGroup G] [Fintype G] :
    #(addQuadruples G) = Fintype.card G ^ 3 := by
  rw [addQuadruples_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
  ring

/-- `addQuadruples G` is non-empty for every finite additive abelian group $G$. -/
theorem addQuadruples_nonempty (G : Type*) [AddCommGroup G] [Fintype G] :
    (addQuadruples G).Nonempty := ⟨0, by simp⟩

private theorem expect_addQuadruples {G M : Type*} [AddCommGroup G] [Fintype G]
    [AddCommMonoid M] [Module ℚ≥0 M] (F : G × G × G × G → M) :
    (𝔼 t ∈ addQuadruples G, F t) =
      𝔼 u : G × G × G, F (u.1, u.2.1, u.2.2, u.1 + u.2.1 - u.2.2) := by
  rw [addQuadruples_eq_map, Finset.expect, Finset.card_map, Finset.sum_map]
  rfl

/-- Four-point additive-energy multilinear form
$\Lambda_4(f_1, f_2, f_3, f_4) =
\mathbb{E}_{x_1 + x_2 = x_3 + x_4} f_1(x_1)\,f_2(x_2)\,\overline{f_3(x_3)\,f_4(x_4)}$ on a finite
additive abelian group $G$. -/
noncomputable def lambda4Form {G : Type*} [AddCommGroup G] [Fintype G]
    (f₁ f₂ f₃ f₄ : G → ℂ) : ℂ :=
  𝔼 t ∈ addQuadruples G, f₁ t.1 * f₂ t.2.1 * star (f₃ t.2.2.1 * f₄ t.2.2.2)

/-- Function-level definitional unfolding of `lambda4Form`. -/
theorem lambda4Form_def {G : Type*} [AddCommGroup G] [Fintype G] :
    lambda4Form (G := G) = fun f₁ f₂ f₃ f₄ ↦
      𝔼 t ∈ addQuadruples G, f₁ t.1 * f₂ t.2.1 * star (f₃ t.2.2.1 * f₄ t.2.2.2) := rfl

/-- Evaluation unfolding of `lambda4Form`. -/
@[simp, grind =]
theorem lambda4Form_apply {G : Type*} [AddCommGroup G] [Fintype G] (f₁ f₂ f₃ f₄ : G → ℂ) :
    lambda4Form f₁ f₂ f₃ f₄ =
      𝔼 t ∈ addQuadruples G, f₁ t.1 * f₂ t.2.1 * star (f₃ t.2.2.1 * f₄ t.2.2.2) := rfl

/-- Normalized 4-point additive-energy functional
$\Lambda_4(f) = \Lambda_4(f, f, f, f) =
\mathbb{E}_{x_1 + x_2 = x_3 + x_4} f(x_1)\,f(x_2)\,\overline{f(x_3)\,f(x_4)}$ on a finite additive
abelian group $G$. -/
noncomputable def lambda4 {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) : ℂ :=
  lambda4Form f f f f

/-- Function-level definitional unfolding of `lambda4`. -/
theorem lambda4_def {G : Type*} [AddCommGroup G] [Fintype G] :
    lambda4 (G := G) = fun f ↦ lambda4Form f f f f := rfl

/-- Evaluation unfolding of `lambda4` as `lambda4Form f f f f`. -/
@[simp, grind =]
theorem lambda4_apply {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    lambda4 f = lambda4Form f f f f := rfl

/-- On an indicator `fpIndicator A`, $\Lambda_4(\mathbf{1}_A)$ equals the cardinality of additive
quadruples in $A^4$ divided by $|G|^3$. -/
theorem lambda4_fpIndicator_eq_card_filter_div {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) :
    lambda4 (fpIndicator A) =
      (#(Finset.filter (fun t : G × G × G × G ↦ t.1 + t.2.1 = t.2.2.1 + t.2.2.2)
          (A ×ˢ (A ×ˢ (A ×ˢ A)))) : ℂ) / (Fintype.card G : ℂ) ^ 3 := by
  rw [lambda4_apply, lambda4Form_apply, Finset.expect_eq_sum_div_card, card_addQuadruples,
    Nat.cast_pow]
  congr 1
  have hpt : ∀ t : G × G × G × G,
      fpIndicator A t.1 * fpIndicator A t.2.1 *
          star (fpIndicator A t.2.2.1 * fpIndicator A t.2.2.2) =
        if t ∈ A ×ˢ (A ×ˢ (A ×ˢ A)) then 1 else 0 := fun ⟨x₁, x₂, x₃, x₄⟩ ↦ by
    simp only [Finset.mem_product, star_mul, star_fpIndicator]
    by_cases h1 : x₁ ∈ A <;> by_cases h2 : x₂ ∈ A <;>
      by_cases h3 : x₃ ∈ A <;> by_cases h4 : x₄ ∈ A <;> simp [h1, h2, h3, h4]
  simp_rw [hpt, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext ⟨x₁, x₂, x₃, x₄⟩
  simp [and_comm]

/-- Additive-energy identity on a finite additive abelian group $G$:
$\Lambda_4(\mathbf{1}_A) = E(A, A) / |G|^3$, where `Finset.addEnergy A A` counts solutions in $A^4$
to $x_1 + x_2 = x_3 + x_4$. -/
theorem lambda4_fpIndicator_eq_addEnergy_div {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) :
    lambda4 (fpIndicator A) = (Finset.addEnergy A A : ℂ) / (Fintype.card G : ℂ) ^ 3 := by
  rw [lambda4_fpIndicator_eq_card_filter_div, Finset.addEnergy_eq_card_filter]
  congr 2
  refine Finset.card_equiv
    { toFun := fun t ↦ ((t.1, t.2.1), t.2.2.1, t.2.2.2)
      invFun := fun x ↦ (x.1.1, x.1.2, x.2.1, x.2.2)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl } ?_
  rintro ⟨x₁, x₂, x₃, x₄⟩
  simp [and_assoc]

/-- Finite-field specialization of the additive-energy identity on $\mathbb{F}_p^n$:
$\Lambda_4(\mathbf{1}_A) = |\{(x, y, z, w) \in A^4 : x + y = z + w\}| / |\mathbb{F}_p^n|^3 =
E(A, A) / |\mathbb{F}_p^n|^3$. -/
theorem lambda4_fpIndicator_fp {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) :
    lambda4 (fpIndicator A) =
      (#(Finset.filter
          (fun t : (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) ↦
            t.1 + t.2.1 = t.2.2.1 + t.2.2.2)
          (A ×ˢ (A ×ˢ (A ×ˢ A)))) : ℂ) / (Fintype.card (Fin n → ZMod p) : ℂ) ^ 3 ∧
    lambda4 (fpIndicator A) =
      (Finset.addEnergy A A : ℂ) / (Fintype.card (Fin n → ZMod p) : ℂ) ^ 3 :=
  ⟨lambda4_fpIndicator_eq_card_filter_div A, lambda4_fpIndicator_eq_addEnergy_div A⟩

private theorem star_expect_complex {α : Type*} (s : Finset α) (g : α → ℂ) :
    star (𝔼 x ∈ s, g x) = 𝔼 x ∈ s, star (g x) := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, star_div₀, star_sum,
    star_natCast]

private theorem re_expect_complex {α : Type*} (s : Finset α) (g : α → ℂ) :
    (𝔼 x ∈ s, g x).re = 𝔼 x ∈ s, (g x).re := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, div_eq_inv_mul, div_eq_inv_mul]
  let r : ℝ := (#s : ℝ)⁻¹
  have hcast : ((#s : ℂ)⁻¹ * ∑ x ∈ s, g x) = (r : ℂ) * ∑ x ∈ s, g x := by
    dsimp only [r]; push_cast; rfl
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]

private theorem expect_prod_three {G : Type*} [Fintype G] (a b c : G → ℂ) :
    (𝔼 u : G × G × G, a u.1 * b u.2.1 * c u.2.2) =
      (𝔼 x₁ : G, a x₁) * (𝔼 x₂ : G, b x₂) * (𝔼 x₃ : G, c x₃) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul]
  rw [div_mul_div_comm, div_mul_div_comm]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_mul, Finset.sum_mul]
  · ring

/-- Exact Fourier identity for `lambda4Form` on any finite additive abelian group $G$:
$\Lambda_4(f_1, f_2, f_3, f_4) = \sum_{\chi \in \widehat{G}}
\widehat{f}_1(\chi)\,\widehat{f}_2(\chi)\,\overline{\widehat{f}_3(\chi)\,\widehat{f}_4(\chi)}$. -/
theorem lambda4Form_eq_sum_fourierTransform {G : Type*} [AddCommGroup G] [Fintype G]
    (f₁ f₂ f₃ f₄ : G → ℂ) :
    lambda4Form f₁ f₂ f₃ f₄ =
      ∑ χ : AddChar G ℂ,
        AddChar.fourierTransform f₁ χ * AddChar.fourierTransform f₂ χ *
          star (AddChar.fourierTransform f₃ χ * AddChar.fourierTransform f₄ χ) := by
  rw [lambda4Form_apply, expect_addQuadruples]
  have hf₄ : ∀ z : G, f₄ z = ∑ χ : AddChar G ℂ, AddChar.fourierTransform f₄ χ * χ z := fun z ↦ by
    simpa [AddChar.invFourierTransform_apply] using
      (congrFun (AddChar.invFourierTransform_fourierTransform f₄) z).symm
  have hpt : ∀ u : G × G × G,
      f₁ u.1 * f₂ u.2.1 * star (f₃ u.2.2 * f₄ (u.1 + u.2.1 - u.2.2)) =
        ∑ χ : AddChar G ℂ, star (AddChar.fourierTransform f₄ χ) *
          ((f₁ u.1 * χ (-u.1)) * (f₂ u.2.1 * χ (-u.2.1)) *
            star (f₃ u.2.2 * χ (-u.2.2))) := fun ⟨x₁, x₂, x₃⟩ ↦ by
    rw [star_mul, hf₄ (x₁ + x₂ - x₃), star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hchar : star (χ (x₁ + x₂ - x₃)) = χ (-x₁) * χ (-x₂) * star (χ (-x₃)) := by
      have h1 : star (χ (x₁ + x₂ - x₃)) = χ (-(x₁ + x₂ - x₃)) := by
        rw [RCLike.star_def, ← χ.map_neg_eq_conj]
      have h2 : star (χ (-x₃)) = χ x₃ := by
        rw [RCLike.star_def, ← χ.map_neg_eq_conj, neg_neg]
      have h3 : -(x₁ + x₂ - x₃) = -x₁ + -x₂ + x₃ := by abel
      rw [h1, h2, h3, χ.map_add_eq_mul, χ.map_add_eq_mul]
    rw [star_mul, star_mul (f₃ _), hchar]
    ring
  simp_rw [hpt]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  have hsmul :
      (𝔼 u : G × G × G, star (AddChar.fourierTransform f₄ χ) *
        ((f₁ u.1 * χ (-u.1)) * (f₂ u.2.1 * χ (-u.2.1)) * star (f₃ u.2.2 * χ (-u.2.2)))) =
      star (AddChar.fourierTransform f₄ χ) *
        𝔼 u : G × G × G,
          (f₁ u.1 * χ (-u.1)) * (f₂ u.2.1 * χ (-u.2.1)) * star (f₃ u.2.2 * χ (-u.2.2)) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← Finset.mul_sum,
      mul_div_assoc]
  rw [hsmul, expect_prod_three (fun x ↦ f₁ x * χ (-x)) (fun x ↦ f₂ x * χ (-x))
    (fun x ↦ star (f₃ x * χ (-x))), ← star_expect_complex]
  simp only [← AddChar.fourierTransform_apply, star_mul]
  ring

/-- Exact fourth-moment Fourier identity for `lambda4` on any finite additive abelian group $G$:
$\Lambda_4(f) = \sum_{\chi \in \widehat{G}} \|\widehat{f}(\chi)\|^4$. -/
theorem lambda4_eq_sum_norm_fourierTransform_pow_four {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) :
    lambda4 f = ∑ χ : AddChar G ℂ, (‖AddChar.fourierTransform f χ‖ : ℂ) ^ 4 := by
  rw [lambda4_apply, lambda4Form_eq_sum_fourierTransform]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  set z := AddChar.fourierTransform f χ
  have hzz : z * star z = (‖z‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  calc z * z * star (z * z)
      = (z * star z) * (z * star z) := by rw [star_mul]; ring
    _ = (‖z‖ : ℂ) ^ 4 := by rw [hzz]; ring

/-- Finite-field specialization of the multilinear Fourier identity on $\mathbb{F}_p^n$:
$\Lambda_4(f_1, f_2, f_3, f_4) = \sum_{\xi \in \mathbb{F}_p^n}
\widehat{f}_1(\xi)\,\widehat{f}_2(\xi)\,\overline{\widehat{f}_3(\xi)\,\widehat{f}_4(\xi)}$. -/
theorem lambda4Form_eq_sum_fpFourier {p n : ℕ} [NeZero p] (f₁ f₂ f₃ f₄ : (Fin n → ZMod p) → ℂ) :
    lambda4Form f₁ f₂ f₃ f₄ =
      ∑ ξ : Fin n → ZMod p,
        fpFourier f₁ ξ * fpFourier f₂ ξ * star (fpFourier f₃ ξ * fpFourier f₄ ξ) := by
  rw [lambda4Form_eq_sum_fourierTransform]
  refine (Fintype.sum_equiv fpCharAddEquiv.toEquiv _ _ fun ξ ↦ ?_).symm
  change fpFourier f₁ ξ * fpFourier f₂ ξ * star (fpFourier f₃ ξ * fpFourier f₄ ξ) =
    AddChar.fourierTransform f₁ (fpChar ξ) * AddChar.fourierTransform f₂ (fpChar ξ) *
      star (AddChar.fourierTransform f₃ (fpChar ξ) * AddChar.fourierTransform f₄ (fpChar ξ))
  simp only [fpFourier_eq_fourierTransform]

/-- Finite-field specialization of the fourth-moment Fourier identity on $\mathbb{F}_p^n$:
$\Lambda_4(f) = \sum_{\xi \in \mathbb{F}_p^n} \|\widehat{f}(\xi)\|^4$. -/
theorem lambda4_eq_sum_norm_fpFourier_pow_four {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ) :
    lambda4 f = ∑ ξ : Fin n → ZMod p, (‖fpFourier f ξ‖ : ℂ) ^ 4 := by
  rw [lambda4_eq_sum_norm_fourierTransform_pow_four]
  refine (Fintype.sum_equiv fpCharAddEquiv.toEquiv _ _ fun ξ ↦ ?_).symm
  change (‖fpFourier f ξ‖ : ℂ) ^ 4 = (‖AddChar.fourierTransform f (fpChar ξ)‖ : ℂ) ^ 4
  rw [fpFourier_eq_fourierTransform]

/-! ### Fibre-Density Model $g(x) = \mathbb{E}_{y \in x + W} \mathbf{1}_A(y)$ and Coset Constancy -/

/-- Equivalence between translation invariance along elements of a subspace $W \le \mathbb{F}_p^n$
and factoring through the canonical quotient projection `W.mkQ`. -/
theorem forall_add_mem_eq_iff_forall_mkQ_eq {p n : ℕ} [Fact p.Prime] {α : Type*}
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (q : (Fin n → ZMod p) → α) :
    (∀ x, ∀ w ∈ W, q (x + w) = q x) ↔ (∀ x y, W.mkQ x = W.mkQ y → q x = q y) := by
  refine ⟨fun h x y hmk ↦ ?_, fun h x w hw ↦ h (x + w) x ?_⟩
  · have hmem : x - y ∈ W := (mem_cosetFiber_mkQ_iff W y x).mp (mem_cosetFiber_iff.mpr hmk)
    rw [← add_sub_cancel y x, h y (x - y) hmem]
  · rw [map_add, Submodule.mkQ_apply W w, (Submodule.Quotient.mk_eq_zero W).mpr hw, add_zero]

/-- Fibre-density model $g(x) = \mathbb{E}_{y \in x + W} \mathbf{1}_A(y)$ of a subset
$A \subseteq \mathbb{F}_p^n$ along cosets of a subspace $W \le \mathbb{F}_p^n$. -/
noncomputable def fibreDensityModel {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (x : Fin n → ZMod p) : ℂ :=
  𝔼 y ∈ cosetFiber W (W.mkQ x), fpIndicator A y

/-- Function-level definitional unfolding of `fibreDensityModel`. -/
theorem fibreDensityModel_def {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p)) :
    fibreDensityModel W A = fun x ↦ 𝔼 y ∈ cosetFiber W (W.mkQ x), fpIndicator A y := rfl

/-- Pointwise evaluation of `fibreDensityModel`. -/
@[simp, grind =]
theorem fibreDensityModel_apply {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (x : Fin n → ZMod p) :
    fibreDensityModel W A x = 𝔼 y ∈ cosetFiber W (W.mkQ x), fpIndicator A y := rfl

/-- `fibreDensityModel W A` takes equal values on elements in the same coset of `W`. -/
theorem fibreDensityModel_eq_of_mkQ_eq {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    {x y : Fin n → ZMod p} (hmk : W.mkQ x = W.mkQ y) :
    fibreDensityModel W A x = fibreDensityModel W A y := by
  simp [fibreDensityModel_apply, hmk]

/-- `fibreDensityModel W A` is invariant under translation by elements of `W`. -/
theorem fibreDensityModel_add_mem {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (x : Fin n → ZMod p) {w : Fin n → ZMod p} (hw : w ∈ W) :
    fibreDensityModel W A (x + w) = fibreDensityModel W A x :=
  (forall_add_mem_eq_iff_forall_mkQ_eq W (fibreDensityModel W A)).mpr
    (fun _ _ hmk ↦ fibreDensityModel_eq_of_mkQ_eq W A hmk) x w hw

/-- Complex conjugation leaves `fibreDensityModel W A` invariant. -/
theorem star_fibreDensityModel {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (x : Fin n → ZMod p) :
    star (fibreDensityModel W A x) = fibreDensityModel W A x := by
  rw [fibreDensityModel_apply, star_expect_complex]
  simp

/-- Every value of `fibreDensityModel W A` has zero imaginary part. -/
theorem fibreDensityModel_im {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (x : Fin n → ZMod p) :
    (fibreDensityModel W A x).im = 0 := by
  have h := congrArg Complex.im (star_fibreDensityModel W A x)
  rw [RCLike.star_def, Complex.conj_im] at h
  linarith

/-- Every value of `fibreDensityModel W A` has nonnegative real part. -/
theorem fibreDensityModel_re_nonneg {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (x : Fin n → ZMod p) :
    0 ≤ (fibreDensityModel W A x).re := by
  rw [fibreDensityModel_apply, re_expect_complex, Finset.expect_eq_sum_div_card]
  refine div_nonneg (Finset.sum_nonneg fun y _ ↦ ?_) (Nat.cast_nonneg _)
  by_cases hy : y ∈ A <;> simp [hy]

/-- `fibreDensityModel W A x` is the complex coercion of its real part. -/
theorem ofReal_re_fibreDensityModel {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (x : Fin n → ZMod p) :
    ((fibreDensityModel W A x).re : ℂ) = fibreDensityModel W A x := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im, fibreDensityModel_im]

/-- Pointwise unit norm bound $\|g(x)\| \le 1$ for `fibreDensityModel W A`. -/
theorem norm_fibreDensityModel_le_one {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (x : Fin n → ZMod p) :
    ‖fibreDensityModel W A x‖ ≤ 1 := by
  rw [fibreDensityModel_apply, Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  have hpos : (0 : ℝ) < (#(cosetFiber W (W.mkQ x)) : ℝ) :=
    Nat.cast_pos.mpr (cosetFiber_nonempty W (W.mkQ x)).card_pos
  rw [div_le_one hpos]
  calc ‖∑ y ∈ cosetFiber W (W.mkQ x), fpIndicator A y‖
      ≤ ∑ y ∈ cosetFiber W (W.mkQ x), ‖fpIndicator A y‖ := norm_sum_le _ _
    _ ≤ ∑ _y ∈ cosetFiber W (W.mkQ x), (1 : ℝ) :=
        Finset.sum_le_sum fun y _ ↦ norm_fpIndicator_le_one A y
    _ = (#(cosetFiber W (W.mkQ x)) : ℝ) := by simp

/-- The norm of `fibreDensityModel W A x` equals its real part. -/
theorem norm_fibreDensityModel_eq_re {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (x : Fin n → ZMod p) :
    ‖fibreDensityModel W A x‖ = (fibreDensityModel W A x).re := by
  conv_lhs => rw [← ofReal_re_fibreDensityModel W A x]
  rw [Complex.norm_real, Real.norm_of_nonneg (fibreDensityModel_re_nonneg W A x)]

/-- Uniform expectation of `fibreDensityModel W A` over $\mathbb{F}_p^n$ equals `A.dens`. -/
theorem expect_fibreDensityModel_eq_dens {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p)) :
    (𝔼 x : Fin n → ZMod p, fibreDensityModel W A x) = (A.dens : ℂ) := by
  rw [← expect_quotient_expect_cosetFiber W]
  have hfib : ∀ z : (Fin n → ZMod p) ⧸ W,
      (𝔼 x ∈ cosetFiber W z, fibreDensityModel W A x) =
        𝔼 u ∈ cosetFiber W z, fpIndicator A u := fun z ↦ by
    have hconst : ∀ x ∈ cosetFiber W z,
        fibreDensityModel W A x = 𝔼 u ∈ cosetFiber W z, fpIndicator A u := fun x hx ↦ by
      rw [fibreDensityModel_apply, mem_cosetFiber_iff.mp hx]
    rw [Finset.expect_congr rfl hconst, Finset.expect_const (cosetFiber_nonempty W z)]
  simp_rw [hfib, expect_quotient_expect_cosetFiber, expect_fpIndicator_eq_dens]

/-- Fourier frequency-projection identity for `fibreDensityModel W A`:
$\widehat{g}(\xi) = \widehat{\mathbf{1}_A}(\xi)$ when $\xi \in W^\perp$, and $\widehat{g}(\xi) = 0$
when $\xi \notin W^\perp$. -/
theorem fpFourier_fibreDensityModel {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (ξ : Fin n → ZMod p) [Decidable (ξ ∈ orthogonalSubspace W)] :
    fpFourier (fibreDensityModel W A) ξ =
      if ξ ∈ orthogonalSubspace W then fpFourier (fpIndicator A) ξ else 0 := by
  rw [fpFourier_apply, ← expect_quotient_expect_cosetFiber W]
  split_ifs with hξ
  · rw [fpFourier_apply, ← expect_quotient_expect_cosetFiber W]
    refine Finset.expect_congr rfl fun z _ ↦ ?_
    obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W z
    rw [← Submodule.mkQ_apply W x₀]
    have hL : ∀ x ∈ cosetFiber W (W.mkQ x₀),
        fibreDensityModel W A x * star (fpChar ξ x) =
          fibreDensityModel W A x₀ * star (fpChar ξ x₀) := fun x hx ↦ by
      have hmk : W.mkQ x = W.mkQ x₀ := mem_cosetFiber_iff.mp hx
      rw [fibreDensityModel_eq_of_mkQ_eq W A hmk, fpChar_eq_of_mem_orthogonalSubspace hξ hmk]
    have hR : ∀ x ∈ cosetFiber W (W.mkQ x₀),
        fpIndicator A x * star (fpChar ξ x) = fpIndicator A x * star (fpChar ξ x₀) := fun x hx ↦ by
      rw [fpChar_eq_of_mem_orthogonalSubspace hξ (mem_cosetFiber_iff.mp hx)]
    rw [Finset.expect_congr rfl hL, Finset.expect_const (cosetFiber_nonempty W (W.mkQ x₀)),
      Finset.expect_congr rfl hR, ← Finset.expect_mul, fibreDensityModel_apply]
  · refine Finset.expect_eq_zero fun z _ ↦ ?_
    obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W z
    rw [← Submodule.mkQ_apply W x₀]
    have hconst : ∀ x ∈ cosetFiber W (W.mkQ x₀),
        fibreDensityModel W A x * star (fpChar ξ x) =
          fibreDensityModel W A x₀ * star (fpChar ξ x) := fun x hx ↦ by
      rw [fibreDensityModel_eq_of_mkQ_eq W A (mem_cosetFiber_iff.mp hx)]
    rw [Finset.expect_congr rfl hconst, ← Finset.mul_expect,
      expect_cosetFiber_star_fpChar_eq_zero hξ, mul_zero]

/-! ### Character Restriction to $W$, Coset Magnitudes $a_\gamma(z)$, and Localized Counting -/

/-- Additive group homomorphism restricting frequency characters $\chi_\xi$ on $\mathbb{F}_p^n$ to
characters $\chi_\xi|_W \in \widehat{W}$ of a subspace $W \le \mathbb{F}_p^n$. -/
noncomputable def subspaceCharRestrict {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) : (Fin n → ZMod p) →+ AddChar W ℂ where
  toFun ξ := (fpChar ξ).compAddMonoidHom W.subtype.toAddMonoidHom
  map_zero' := by ext w; simp
  map_add' ξ η := by ext w; simp [fpChar_add]

/-- Definitional unfolding of `subspaceCharRestrict`. -/
theorem subspaceCharRestrict_def {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (ξ : Fin n → ZMod p) :
    subspaceCharRestrict W ξ = (fpChar ξ).compAddMonoidHom W.subtype.toAddMonoidHom := rfl

/-- Pointwise evaluation of `subspaceCharRestrict W ξ` on `w : W`. -/
@[simp, grind =]
theorem subspaceCharRestrict_apply {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (ξ : Fin n → ZMod p) (w : W) :
    subspaceCharRestrict W ξ w = fpChar ξ w.1 := rfl

/-- A frequency $\xi \in \mathbb{F}_p^n$ restricts to the trivial character on $W$ if and only if
$\xi \in W^\perp$. -/
theorem subspaceCharRestrict_eq_zero_iff {p n : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin n → ZMod p)} {ξ : Fin n → ZMod p} :
    subspaceCharRestrict W ξ = 0 ↔ ξ ∈ orthogonalSubspace W := by
  rw [DFunLike.ext_iff, mem_orthogonalSubspace_iff]
  refine ⟨fun h w hw ↦ ?_, fun h ⟨w, hw⟩ ↦ ?_⟩
  · have hw1 := h ⟨w, hw⟩
    rw [subspaceCharRestrict_apply, AddChar.zero_apply, fpChar_apply,
      ← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at hw1
    exact ZMod.injective_stdAddChar hw1
  · simp [h w hw]

/-- Every additive character $\gamma \in \widehat{W}$ extends to a character $\chi_\xi$ for some
$\xi \in \mathbb{F}_p^n$. -/
theorem subspaceCharRestrict_surjective {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) :
    Function.Surjective (subspaceCharRestrict W) := by
  let φ : (Fin n → ZMod p) ⧸ orthogonalSubspace W → AddChar W ℂ :=
    Quotient.lift (subspaceCharRestrict W) fun ξ η hrel ↦ by
      have hmk : (orthogonalSubspace W).mkQ ξ = (orthogonalSubspace W).mkQ η := Quotient.sound hrel
      have hmem : ξ - η ∈ orthogonalSubspace W :=
        (mem_cosetFiber_mkQ_iff (orthogonalSubspace W) η ξ).mp (mem_cosetFiber_iff.mpr hmk)
      have h0 : subspaceCharRestrict W (ξ - η) = 0 := subspaceCharRestrict_eq_zero_iff.mpr hmem
      rwa [map_sub, sub_eq_zero] at h0
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective (orthogonalSubspace W) u
    obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective (orthogonalSubspace W) v
    change subspaceCharRestrict W ξ = subspaceCharRestrict W η at huv
    have h0 : subspaceCharRestrict W (ξ - η) = 0 := by rw [map_sub, huv, sub_self]
    exact mem_cosetFiber_iff.mp ((mem_cosetFiber_mkQ_iff (orthogonalSubspace W) η ξ).mpr
      (subspaceCharRestrict_eq_zero_iff.mp h0))
  have hcard : Fintype.card ((Fin n → ZMod p) ⧸ orthogonalSubspace W) =
      Fintype.card (AddChar W ℂ) := by
    rw [Fintype.card_congr
      (LinearEquiv.ofFinrankEq _ _ (finrank_quotient_orthogonalSubspace W)).toEquiv,
      AddChar.card_eq]
  intro γ
  obtain ⟨u, rfl⟩ := ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩).2 γ
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective (orthogonalSubspace W) u
  exact ⟨ξ, rfl⟩

/-- Coset Fourier magnitude
$a_\gamma(z) = \|\widehat{h}_{x_0}(\gamma)\| =
\|\mathbb{E}_{x \in z} \mathbf{1}_A(x)\,\overline{\chi_\xi(x)}\|$ for a character
$\gamma \in \widehat{W}$ and coset $z = x_0 + W \in \mathbb{F}_p^n / W$, where
$h_{x_0}(w) = \mathbf{1}_A(x_0 + w)$ and $\chi_\xi|_W = \gamma$. -/
noncomputable def cosetFourierMag {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (γ : AddChar W ℂ) (z : (Fin n → ZMod p) ⧸ W) : ℝ :=
  Quotient.lift
    (fun x₀ : Fin n → ZMod p ↦
      ‖AddChar.fourierTransform (fun w : W ↦ fpIndicator A (x₀ + w.1)) γ‖)
    (fun x₁ x₂ hrel ↦ by
      have hmk : W.mkQ x₁ = W.mkQ x₂ := Quotient.sound hrel
      let u : W := ⟨x₁ - x₂, (mem_cosetFiber_mkQ_iff W x₂ x₁).mp (mem_cosetFiber_iff.mpr hmk)⟩
      have hsh : (fun w : W ↦ fpIndicator A (x₁ + w.1)) =
          fun w : W ↦ fpIndicator A (x₂ + (w + u).1) := by
        ext w; congr 1; change x₁ + w.1 = x₂ + (w.1 + (x₁ - x₂)); abel
      rw [hsh, AddChar.fourierTransform_translate_add
        (fun w : W ↦ fpIndicator A (x₂ + w.1)) u γ, norm_mul, AddChar.norm_apply, one_mul])
    z

/-- Definitional unfolding of `cosetFourierMag` on `W.mkQ x₀`. -/
theorem cosetFourierMag_def {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (γ : AddChar W ℂ) (x₀ : Fin n → ZMod p) :
    cosetFourierMag W A γ (W.mkQ x₀) =
      ‖AddChar.fourierTransform (fun w : W ↦ fpIndicator A (x₀ + w.1)) γ‖ := rfl

/-- Evaluation of `cosetFourierMag` on `Submodule.Quotient.mk x₀`. -/
@[simp, grind =]
theorem cosetFourierMag_mk {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (γ : AddChar W ℂ) (x₀ : Fin n → ZMod p) :
    cosetFourierMag W A γ (Submodule.Quotient.mk x₀) =
      ‖AddChar.fourierTransform (fun w : W ↦ fpIndicator A (x₀ + w.1)) γ‖ := rfl

/-- Evaluation of `cosetFourierMag` on `W.mkQ x₀`. -/
@[grind =]
theorem cosetFourierMag_mkQ {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (γ : AddChar W ℂ) (x₀ : Fin n → ZMod p) :
    cosetFourierMag W A γ (W.mkQ x₀) =
      ‖AddChar.fourierTransform (fun w : W ↦ fpIndicator A (x₀ + w.1)) γ‖ := rfl

/-- Nonnegativity of `cosetFourierMag`. -/
theorem cosetFourierMag_nonneg {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (γ : AddChar W ℂ) (z : (Fin n → ZMod p) ⧸ W) :
    0 ≤ cosetFourierMag W A γ z := by
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W z
  exact norm_nonneg _

/-- Well-defined coset expectation formula: whenever $\chi_\xi|_W = \gamma$, one has
$a_\gamma(z) = \|\mathbb{E}_{x \in z} \mathbf{1}_A(x)\,\overline{\chi_\xi(x)}\|$. -/
theorem cosetFourierMag_eq_norm_expect_cosetFiber {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    {ξ : Fin n → ZMod p} {γ : AddChar W ℂ} (hξ : subspaceCharRestrict W ξ = γ)
    (z : (Fin n → ZMod p) ⧸ W) :
    cosetFourierMag W A γ z =
      ‖𝔼 x ∈ cosetFiber W z, fpIndicator A x * star (fpChar ξ x)‖ := by
  subst hξ
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W z
  rw [← Submodule.mkQ_apply W x₀, cosetFourierMag_mkQ, expect_cosetFiber_mkQ]
  have hfac : (𝔼 w : W, fpIndicator A (x₀ + w.1) * star (fpChar ξ (x₀ + w.1))) =
      star (fpChar ξ x₀) *
        AddChar.fourierTransform (fun w : W ↦ fpIndicator A (x₀ + w.1))
          (subspaceCharRestrict W ξ) := by
    rw [AddChar.fourierTransform_apply, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [(subspaceCharRestrict W ξ).map_neg_eq_conj, subspaceCharRestrict_apply,
      (fpChar ξ).map_add_eq_mul, star_mul, RCLike.star_def]
    ring
  rw [hfac, norm_mul, norm_star, AddChar.norm_apply, one_mul]

/-- At the trivial character $\gamma = 0 \in \widehat{W}$, $a_0(x_0 + W)$ equals the real fibre
density $g(x_0)$. -/
theorem cosetFourierMag_zero_mkQ {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (x₀ : Fin n → ZMod p) :
    (cosetFourierMag W A 0 (W.mkQ x₀) : ℂ) = fibreDensityModel W A x₀ := by
  rw [cosetFourierMag_mkQ, AddChar.fourierTransform_zero_char, ← expect_cosetFiber_mkQ,
    ← fibreDensityModel_apply, norm_fibreDensityModel_eq_re, ofReal_re_fibreDensityModel]

/-- Fiberwise Parseval identity on $W$: $\sum_{\gamma \in \widehat{W}} a_\gamma(z)^2 = g(z)$, and
averaging over $z \in \mathbb{F}_p^n / W$ yields
$\sum_{\gamma \in \widehat{W}} \mathbb{E}_z a_\gamma(z)^2 = \alpha$. -/
theorem sum_expect_cosetFourierMag_sq_eq_dens {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p)) :
    (∑ γ : AddChar W ℂ, 𝔼 z : (Fin n → ZMod p) ⧸ W, cosetFourierMag W A γ z ^ 2) =
      (A.dens : ℝ) := by
  rw [← Finset.expect_sum_comm]
  have hfib : ∀ z : (Fin n → ZMod p) ⧸ W,
      (∑ γ : AddChar W ℂ, cosetFourierMag W A γ z ^ 2) =
        𝔼 x ∈ cosetFiber W z, ‖fpIndicator A x‖ ^ 2 := fun z ↦ by
    obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W z
    rw [← Submodule.mkQ_apply W x₀]
    simp_rw [cosetFourierMag_mkQ]
    rw [← AddChar.expect_norm_sq_eq_sum_fourierTransform, expect_cosetFiber_mkQ]
  simp_rw [hfib, expect_quotient_expect_cosetFiber, expect_norm_fpIndicator_sq_eq_dens]

private theorem expect_addQuadruples_nonneg_le {Q : Type*} [AddCommGroup Q] [Fintype Q]
    {a : Q → ℝ} (ha : ∀ z, 0 ≤ a z) :
    (𝔼 t ∈ addQuadruples Q, a t.1 * a t.2.1 * a t.2.2.1 * a t.2.2.2) ≤
      (𝔼 z : Q, a z) ^ 2 * 𝔼 z : Q, a z ^ 2 := by
  let Aℂ : Q → ℂ := fun z ↦ (a z : ℂ)
  have hlhs : (lambda4 Aℂ).re =
      𝔼 t ∈ addQuadruples Q, a t.1 * a t.2.1 * a t.2.2.1 * a t.2.2.2 := by
    rw [lambda4_apply, lambda4Form_apply, re_expect_complex]
    refine Finset.expect_congr rfl fun t _ ↦ ?_
    dsimp only [Aℂ]
    rw [star_mul, RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    norm_cast
    ring
  have hrhs : (lambda4 Aℂ).re = ∑ η : AddChar Q ℂ, ‖AddChar.fourierTransform Aℂ η‖ ^ 4 := by
    rw [lambda4_eq_sum_norm_fourierTransform_pow_four, Complex.re_sum]
    exact Finset.sum_congr rfl fun η _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hsup : ∀ η : AddChar Q ℂ, ‖AddChar.fourierTransform Aℂ η‖ ≤ 𝔼 z : Q, a z := fun η ↦ by
    refine (AddChar.norm_fourierTransform_le_expect_norm Aℂ η).trans_eq ?_
    exact Finset.expect_congr rfl fun z _ ↦ by
      dsimp only [Aℂ]; rw [Complex.norm_real, Real.norm_of_nonneg (ha z)]
  have hpar : (∑ η : AddChar Q ℂ, ‖AddChar.fourierTransform Aℂ η‖ ^ 2) = 𝔼 z : Q, a z ^ 2 := by
    rw [← AddChar.expect_norm_sq_eq_sum_fourierTransform]
    exact Finset.expect_congr rfl fun z _ ↦ by
      dsimp only [Aℂ]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hlhs, hrhs]
  calc (∑ η : AddChar Q ℂ, ‖AddChar.fourierTransform Aℂ η‖ ^ 4)
      ≤ ∑ η : AddChar Q ℂ, (𝔼 z : Q, a z) ^ 2 * ‖AddChar.fourierTransform Aℂ η‖ ^ 2 :=
        Finset.sum_le_sum fun η _ ↦ by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (hsup η) 2
          calc ‖AddChar.fourierTransform Aℂ η‖ ^ 4
              = ‖AddChar.fourierTransform Aℂ η‖ ^ 2 * ‖AddChar.fourierTransform Aℂ η‖ ^ 2 := by ring
            _ ≤ (𝔼 z : Q, a z) ^ 2 * ‖AddChar.fourierTransform Aℂ η‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (𝔼 z : Q, a z) ^ 2 * 𝔼 z : Q, a z ^ 2 := by rw [← Finset.mul_sum, hpar]

private theorem sum_quotient_submodule_eq {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (ψ : (Fin n → ZMod p) → ℂ) :
    (∑ x : Fin n → ZMod p, ψ x) =
      ∑ y : (Fin n → ZMod p) ⧸ W, ∑ w : W, ψ (Quotient.out y + w.1) := by
  rw [← sum_quotient_sum_cosetFiber W ψ]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hout : W.mkQ (Quotient.out y) = y := Quotient.out_eq y
  have hexp := expect_cosetFiber_mkQ W (Quotient.out y) ψ
  rw [hout, Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, card_cosetFiber] at hexp
  have hne : (Fintype.card W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (div_left_inj₀ hne).mp hexp

private theorem lambda4Form_quotient_fiber_eq {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (F₁ F₂ F₃ F₄ : (Fin n → ZMod p) → ℂ) :
    lambda4Form F₁ F₂ F₃ F₄ =
      𝔼 z : ((Fin n → ZMod p) ⧸ W) × ((Fin n → ZMod p) ⧸ W) × ((Fin n → ZMod p) ⧸ W),
        𝔼 w : W × W × W,
          F₁ (Quotient.out z.1 + w.1.1) * F₂ (Quotient.out z.2.1 + w.2.1.1) *
            star (F₃ (Quotient.out z.2.2 + w.2.2.1) *
              F₄ ((Quotient.out z.1 + Quotient.out z.2.1 - Quotient.out z.2.2) +
                (w.1 + w.2.1 - w.2.2).1)) := by
  rw [lambda4Form_apply, expect_addQuadruples]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod]
  have hcard : ((Fintype.card (Fin n → ZMod p) *
        (Fintype.card (Fin n → ZMod p) * Fintype.card (Fin n → ZMod p)) : ℕ) : ℂ) =
      ((Fintype.card ((Fin n → ZMod p) ⧸ W) *
        (Fintype.card ((Fin n → ZMod p) ⧸ W) * Fintype.card ((Fin n → ZMod p) ⧸ W)) : ℕ) : ℂ) *
      ((Fintype.card W * (Fintype.card W * Fintype.card W) : ℕ) : ℂ) := by
    have hq := card_quotient_mul_card_eq W
    rw [← hq]
    push_cast
    ring
  rw [← Finset.sum_div, div_div, mul_comm ((Fintype.card W * _ : ℕ) : ℂ), hcard]
  congr 1
  simp only [Fintype.sum_prod_type]
  rw [sum_quotient_submodule_eq W]
  refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
  simp_rw [sum_quotient_submodule_eq W]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
  refine (Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun z₃ _ ↦ Finset.sum_congr rfl fun w₁ _ ↦
    Finset.sum_congr rfl fun w₂ _ ↦ Finset.sum_congr rfl fun w₃ _ ↦ ?_
  have hadd : (Quotient.out z₁ + w₁.1) + (Quotient.out z₂ + w₂.1) - (Quotient.out z₃ + w₃.1) =
      (Quotient.out z₁ + Quotient.out z₂ - Quotient.out z₃) + (w₁ + w₂ - w₃).1 := by
    change _ = _ + (w₁.1 + w₂.1 - w₃.1); abel
  rw [hadd]

private theorem lambda4Form_coset_mul_sub_eq {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    (q₁ q₂ q₃ q₄ : (Fin n → ZMod p) → ℂ)
    (hq₁ : ∀ x, ∀ w ∈ W, q₁ (x + w) = q₁ x) (hq₂ : ∀ x, ∀ w ∈ W, q₂ (x + w) = q₂ x)
    (hq₃ : ∀ x, ∀ w ∈ W, q₃ (x + w) = q₃ x) (hq₄ : ∀ x, ∀ w ∈ W, q₄ (x + w) = q₄ x) :
    lambda4Form (q₁ * fpIndicator A) (q₂ * fpIndicator A)
        (q₃ * fpIndicator A) (q₄ * fpIndicator A) -
      lambda4Form (q₁ * fibreDensityModel W A) (q₂ * fibreDensityModel W A)
        (q₃ * fibreDensityModel W A) (q₄ * fibreDensityModel W A) =
    𝔼 z : ((Fin n → ZMod p) ⧸ W) × ((Fin n → ZMod p) ⧸ W) × ((Fin n → ZMod p) ⧸ W),
      q₁ (Quotient.out z.1) * q₂ (Quotient.out z.2.1) *
        star (q₃ (Quotient.out z.2.2) *
          q₄ (Quotient.out z.1 + Quotient.out z.2.1 - Quotient.out z.2.2)) *
        ∑ γ ∈ (Finset.univ : Finset (AddChar W ℂ)).erase 0,
          AddChar.fourierTransform (fun w : W ↦ fpIndicator A (Quotient.out z.1 + w.1)) γ *
            AddChar.fourierTransform (fun w : W ↦ fpIndicator A (Quotient.out z.2.1 + w.1)) γ *
            star (AddChar.fourierTransform
                (fun w : W ↦ fpIndicator A (Quotient.out z.2.2 + w.1)) γ *
              AddChar.fourierTransform (fun w : W ↦ fpIndicator A
                ((Quotient.out z.1 + Quotient.out z.2.1 - Quotient.out z.2.2) + w.1)) γ) := by
  classical
  let g := fibreDensityModel W A
  rw [lambda4Form_quotient_fiber_eq W, lambda4Form_quotient_fiber_eq W, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun z _ ↦ ?_
  set x₁ := Quotient.out z.1
  set x₂ := Quotient.out z.2.1
  set x₃ := Quotient.out z.2.2
  set x₄ := x₁ + x₂ - x₃
  let h₁ : W → ℂ := fun w ↦ fpIndicator A (x₁ + w.1)
  let h₂ : W → ℂ := fun w ↦ fpIndicator A (x₂ + w.1)
  let h₃ : W → ℂ := fun w ↦ fpIndicator A (x₃ + w.1)
  let h₄ : W → ℂ := fun w ↦ fpIndicator A (x₄ + w.1)
  have hL : (𝔼 w : W × W × W,
      (q₁ * fpIndicator A) (x₁ + w.1.1) * (q₂ * fpIndicator A) (x₂ + w.2.1.1) *
        star ((q₃ * fpIndicator A) (x₃ + w.2.2.1) *
          (q₄ * fpIndicator A) (x₄ + (w.1 + w.2.1 - w.2.2).1))) =
      q₁ x₁ * q₂ x₂ * star (q₃ x₃ * q₄ x₄) * lambda4Form h₁ h₂ h₃ h₄ := by
    rw [lambda4Form_apply, expect_addQuadruples, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Pi.mul_apply, hq₁ x₁ w.1.1 w.1.2, hq₂ x₂ w.2.1.1 w.2.1.2,
      hq₃ x₃ w.2.2.1 w.2.2.2, hq₄ x₄ (w.1 + w.2.1 - w.2.2).1 (w.1 + w.2.1 - w.2.2).2, star_mul]
    dsimp only [h₁, h₂, h₃, h₄]; ring
  have hR : (𝔼 w : W × W × W,
      (q₁ * g) (x₁ + w.1.1) * (q₂ * g) (x₂ + w.2.1.1) *
        star ((q₃ * g) (x₃ + w.2.2.1) * (q₄ * g) (x₄ + (w.1 + w.2.1 - w.2.2).1))) =
      q₁ x₁ * q₂ x₂ * star (q₃ x₃ * q₄ x₄) * (g x₁ * g x₂ * star (g x₃ * g x₄)) := by
    have hconst : ∀ w : W × W × W,
        (q₁ * g) (x₁ + w.1.1) * (q₂ * g) (x₂ + w.2.1.1) *
          star ((q₃ * g) (x₃ + w.2.2.1) * (q₄ * g) (x₄ + (w.1 + w.2.1 - w.2.2).1)) =
        q₁ x₁ * q₂ x₂ * star (q₃ x₃ * q₄ x₄) * (g x₁ * g x₂ * star (g x₃ * g x₄)) := fun w ↦ by
      dsimp only [g, Pi.mul_apply]
      rw [hq₁ x₁ w.1.1 w.1.2, hq₂ x₂ w.2.1.1 w.2.1.2, hq₃ x₃ w.2.2.1 w.2.2.2,
        hq₄ x₄ (w.1 + w.2.1 - w.2.2).1 (w.1 + w.2.1 - w.2.2).2,
        fibreDensityModel_add_mem W A x₁ w.1.2, fibreDensityModel_add_mem W A x₂ w.2.1.2,
        fibreDensityModel_add_mem W A x₃ w.2.2.2,
        fibreDensityModel_add_mem W A x₄ (w.1 + w.2.1 - w.2.2).2]
      simp only [star_mul]; ring
    rw [Finset.expect_congr rfl fun w _ ↦ hconst w, Finset.expect_const Finset.univ_nonempty]
  have h0 : ∀ x₀ : Fin n → ZMod p,
      AddChar.fourierTransform (fun w : W ↦ fpIndicator A (x₀ + w.1)) 0 = g x₀ := fun x₀ ↦ by
    rw [AddChar.fourierTransform_zero_char, ← expect_cosetFiber_mkQ, ← fibreDensityModel_apply]
  rw [hL, hR, lambda4Form_eq_sum_fourierTransform,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar W ℂ))]
  dsimp only [h₁, h₂, h₃, h₄]
  rw [h0 x₁, h0 x₂, h0 x₃, h0 x₄]; ring

/-- Deterministic localized counting estimate on a fixed subspace $W \le \mathbb{F}_p^n$: if every
$\xi \notin W^\perp$ satisfies the cosetwise $\ell^1$ cancellation bound
$\mathbb{E}_{z \in \mathbb{F}_p^n / W} \|\mathbb{E}_{x \in z + W}
\mathbf{1}_A(x)\,\overline{\chi_\xi(x)}\| \le \varepsilon\alpha$, then every quadruple of
coset-constant weights $q_1, q_2, q_3, q_4$ bounded by $1$ satisfies
$\|\Lambda_4(q_1\mathbf{1}_A, q_2\mathbf{1}_A, q_3\mathbf{1}_A, q_4\mathbf{1}_A) -
\Lambda_4(q_1 g, q_2 g, q_3 g, q_4 g)\| \le \varepsilon^2 \alpha^3$. -/
theorem norm_lambda4Form_sub_fibreDensityModel_le_of_coset_bound {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p)) {ε : ℝ}
    (hW : ∀ ξ ∉ orthogonalSubspace W,
      (𝔼 z : (Fin n → ZMod p) ⧸ W,
        ‖𝔼 x ∈ cosetFiber W z, fpIndicator A x * star (fpChar ξ x)‖) ≤ ε * (A.dens : ℝ))
    (q₁ q₂ q₃ q₄ : (Fin n → ZMod p) → ℂ)
    (hq₁ : ∀ x, ∀ w ∈ W, q₁ (x + w) = q₁ x) (hq₂ : ∀ x, ∀ w ∈ W, q₂ (x + w) = q₂ x)
    (hq₃ : ∀ x, ∀ w ∈ W, q₃ (x + w) = q₃ x) (hq₄ : ∀ x, ∀ w ∈ W, q₄ (x + w) = q₄ x)
    (hb₁ : ∀ x, ‖q₁ x‖ ≤ 1) (hb₂ : ∀ x, ‖q₂ x‖ ≤ 1)
    (hb₃ : ∀ x, ‖q₃ x‖ ≤ 1) (hb₄ : ∀ x, ‖q₄ x‖ ≤ 1) :
    ‖lambda4Form (q₁ * fpIndicator A) (q₂ * fpIndicator A)
        (q₃ * fpIndicator A) (q₄ * fpIndicator A) -
      lambda4Form (q₁ * fibreDensityModel W A) (q₂ * fibreDensityModel W A)
        (q₃ * fibreDensityModel W A) (q₄ * fibreDensityModel W A)‖ ≤
      ε ^ 2 * (A.dens : ℝ) ^ 3 := by
  classical
  let Q := (Fin n → ZMod p) ⧸ W
  rw [lambda4Form_coset_mul_sub_eq W A q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄]
  have hpt_norm : ∀ z : Q × Q × Q,
      ‖q₁ (Quotient.out z.1) * q₂ (Quotient.out z.2.1) *
          star (q₃ (Quotient.out z.2.2) *
            q₄ (Quotient.out z.1 + Quotient.out z.2.1 - Quotient.out z.2.2)) *
          ∑ γ ∈ (Finset.univ : Finset (AddChar W ℂ)).erase 0,
            AddChar.fourierTransform (fun w : W ↦ fpIndicator A (Quotient.out z.1 + w.1)) γ *
              AddChar.fourierTransform (fun w : W ↦ fpIndicator A (Quotient.out z.2.1 + w.1)) γ *
              star (AddChar.fourierTransform
                  (fun w : W ↦ fpIndicator A (Quotient.out z.2.2 + w.1)) γ *
                AddChar.fourierTransform (fun w : W ↦ fpIndicator A
                  ((Quotient.out z.1 + Quotient.out z.2.1 - Quotient.out z.2.2) + w.1)) γ)‖ ≤
        ∑ γ ∈ (Finset.univ : Finset (AddChar W ℂ)).erase 0,
          cosetFourierMag W A γ z.1 * cosetFourierMag W A γ z.2.1 *
            cosetFourierMag W A γ z.2.2 * cosetFourierMag W A γ (z.1 + z.2.1 - z.2.2) := fun z ↦ by
    rw [norm_mul]
    have hq_le : ‖q₁ (Quotient.out z.1) * q₂ (Quotient.out z.2.1) *
        star (q₃ (Quotient.out z.2.2) *
          q₄ (Quotient.out z.1 + Quotient.out z.2.1 - Quotient.out z.2.2))‖ ≤ 1 := by
      rw [norm_mul, norm_mul, norm_star, norm_mul]
      have h12 : ‖q₁ (Quotient.out z.1)‖ * ‖q₂ (Quotient.out z.2.1)‖ ≤ 1 :=
        (mul_le_mul (hb₁ _) (hb₂ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h34 : ‖q₃ (Quotient.out z.2.2)‖ *
          ‖q₄ (Quotient.out z.1 + Quotient.out z.2.1 - Quotient.out z.2.2)‖ ≤ 1 :=
        (mul_le_mul (hb₃ _) (hb₄ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul h12 h34 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq
        (one_mul 1)
    refine (mul_le_of_le_one_left (norm_nonneg _) hq_le).trans ((norm_sum_le _ _).trans_eq ?_)
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [norm_mul, norm_mul, norm_star, norm_mul]
    have hm1 : W.mkQ (Quotient.out z.1) = z.1 := Quotient.out_eq z.1
    have hm2 : W.mkQ (Quotient.out z.2.1) = z.2.1 := Quotient.out_eq z.2.1
    have hm3 : W.mkQ (Quotient.out z.2.2) = z.2.2 := Quotient.out_eq z.2.2
    have hm4 : W.mkQ (Quotient.out z.1 + Quotient.out z.2.1 - Quotient.out z.2.2) =
        z.1 + z.2.1 - z.2.2 := by rw [map_sub, map_add, hm1, hm2, hm3]
    rw [← cosetFourierMag_mkQ, ← cosetFourierMag_mkQ, ← cosetFourierMag_mkQ,
      ← cosetFourierMag_mkQ, hm1, hm2, hm3, hm4]
    ring
  have hexp_norm : ∀ (φ : Q × Q × Q → ℂ), ‖𝔼 u, φ u‖ ≤ 𝔼 u, ‖φ u‖ := fun φ ↦ by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
      Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
  have hγ_mean_sq : ∀ γ ∈ (Finset.univ : Finset (AddChar W ℂ)).erase 0,
      (𝔼 z : Q, cosetFourierMag W A γ z) ^ 2 ≤ ε ^ 2 * (A.dens : ℝ) ^ 2 := by
    intro γ hγ
    obtain ⟨ξ, hξ⟩ := subspaceCharRestrict_surjective W γ
    have hξW : ξ ∉ orthogonalSubspace W := fun hmem ↦
      (Finset.mem_erase.mp hγ).1 (hξ ▸ subspaceCharRestrict_eq_zero_iff.mpr hmem)
    have hmean_le : (𝔼 z : Q, cosetFourierMag W A γ z) ≤ ε * (A.dens : ℝ) := by
      simp_rw [cosetFourierMag_eq_norm_expect_cosetFiber W A hξ]
      exact hW ξ hξW
    have hmean_nn : 0 ≤ 𝔼 z : Q, cosetFourierMag W A γ z := by
      rw [Fintype.expect_eq_sum_div_card]
      exact div_nonneg (Finset.sum_nonneg fun z _ ↦ cosetFourierMag_nonneg W A γ z)
        (Nat.cast_nonneg _)
    exact (pow_le_pow_left₀ hmean_nn hmean_le 2).trans_eq (by ring)
  have hsq_exp_nn : ∀ γ : AddChar W ℂ, 0 ≤ 𝔼 z : Q, cosetFourierMag W A γ z ^ 2 := fun γ ↦ by
    rw [Fintype.expect_eq_sum_div_card]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  calc ‖𝔼 z : Q × Q × Q, _‖
      ≤ 𝔼 z : Q × Q × Q, ‖_‖ := hexp_norm _
    _ ≤ 𝔼 z : Q × Q × Q, ∑ γ ∈ (Finset.univ : Finset (AddChar W ℂ)).erase 0,
          cosetFourierMag W A γ z.1 * cosetFourierMag W A γ z.2.1 *
            cosetFourierMag W A γ z.2.2 * cosetFourierMag W A γ (z.1 + z.2.1 - z.2.2) :=
        Finset.expect_le_expect fun z _ ↦ hpt_norm z
    _ = ∑ γ ∈ (Finset.univ : Finset (AddChar W ℂ)).erase 0,
          𝔼 t ∈ addQuadruples Q,
            cosetFourierMag W A γ t.1 * cosetFourierMag W A γ t.2.1 *
              cosetFourierMag W A γ t.2.2.1 * cosetFourierMag W A γ t.2.2.2 := by
        rw [Finset.expect_sum_comm]
        exact Finset.sum_congr rfl fun γ _ ↦
          (expect_addQuadruples fun t : Q × Q × Q × Q ↦
            cosetFourierMag W A γ t.1 * cosetFourierMag W A γ t.2.1 *
              cosetFourierMag W A γ t.2.2.1 * cosetFourierMag W A γ t.2.2.2).symm
    _ ≤ ∑ γ ∈ (Finset.univ : Finset (AddChar W ℂ)).erase 0,
          (𝔼 z : Q, cosetFourierMag W A γ z) ^ 2 * 𝔼 z : Q, cosetFourierMag W A γ z ^ 2 :=
        Finset.sum_le_sum fun γ _ ↦ expect_addQuadruples_nonneg_le (cosetFourierMag_nonneg W A γ)
    _ ≤ ∑ γ ∈ (Finset.univ : Finset (AddChar W ℂ)).erase 0,
          (ε ^ 2 * (A.dens : ℝ) ^ 2) * 𝔼 z : Q, cosetFourierMag W A γ z ^ 2 :=
        Finset.sum_le_sum fun γ hγ ↦ mul_le_mul_of_nonneg_right (hγ_mean_sq γ hγ) (hsq_exp_nn γ)
    _ = ε ^ 2 * (A.dens : ℝ) ^ 2 *
          ∑ γ ∈ (Finset.univ : Finset (AddChar W ℂ)).erase 0,
            𝔼 z : Q, cosetFourierMag W A γ z ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ ε ^ 2 * (A.dens : ℝ) ^ 2 *
          ∑ γ : AddChar W ℂ, 𝔼 z : Q, cosetFourierMag W A γ z ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg hsq_exp_nn) (by positivity)
    _ = ε ^ 2 * (A.dens : ℝ) ^ 3 := by rw [sum_expect_cosetFourierMag_sq_eq_dens]; ring

/-- **Localized counting lemma for additive energy.** Let $A \subseteq \mathbb{F}_p^n$ be a
non-empty subset of density $\alpha$ and let $\varepsilon \in (0, 1)$. There exists a subspace
$W \le \mathbb{F}_p^n$ with $\mathrm{codim}(W) \le 2\varepsilon^{-2}\log(1/\alpha)$ such that, for
$g(x) = \mathbb{E}_{y \in x + W} \mathbf{1}_A(y)$ and every choice of functions
$q_1, q_2, q_3, q_4 \colon \mathbb{F}_p^n \to \mathbb{C}$ that are constant on cosets of $W$ and
satisfy $\|q_i(x)\| \le 1$, one has
$\|\Lambda_4(q_1\mathbf{1}_A, q_2\mathbf{1}_A, q_3\mathbf{1}_A, q_4\mathbf{1}_A) -
\Lambda_4(q_1 g, q_2 g, q_3 g, q_4 g)\| \le \varepsilon^2 \alpha^3$. -/
theorem localized_counting {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ W : Submodule (ZMod p) (Fin n → ZMod p),
      (Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ W) : ℝ) ≤
        2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ∀ q₁ q₂ q₃ q₄ : (Fin n → ZMod p) → ℂ,
        (∀ x, ∀ w ∈ W, q₁ (x + w) = q₁ x) →
        (∀ x, ∀ w ∈ W, q₂ (x + w) = q₂ x) →
        (∀ x, ∀ w ∈ W, q₃ (x + w) = q₃ x) →
        (∀ x, ∀ w ∈ W, q₄ (x + w) = q₄ x) →
        (∀ x, ‖q₁ x‖ ≤ 1) →
        (∀ x, ‖q₂ x‖ ≤ 1) →
        (∀ x, ‖q₃ x‖ ≤ 1) →
        (∀ x, ‖q₄ x‖ ≤ 1) →
        ‖lambda4Form (q₁ * fpIndicator A) (q₂ * fpIndicator A)
            (q₃ * fpIndicator A) (q₄ * fpIndicator A) -
          lambda4Form (q₁ * fibreDensityModel W A) (q₂ * fibreDensityModel W A)
            (q₃ * fibreDensityModel W A) (q₄ * fibreDensityModel W A)‖ ≤
          ε ^ 2 * (A.dens : ℝ) ^ 3 := by
  obtain ⟨V, hdim, hbound⟩ := chang_strengthened A hA hε0 hε1
  refine ⟨orthogonalSubspace V, ?_, fun q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄ hb₁ hb₂ hb₃ hb₄ ↦ ?_⟩
  · rwa [finrank_quotient_orthogonalSubspace]
  · refine norm_lambda4Form_sub_fibreDensityModel_le_of_coset_bound (orthogonalSubspace V) A
      (fun ξ hξ ↦ hbound ξ ?_) q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄ hb₁ hb₂ hb₃ hb₄
    rwa [orthogonalSubspace_orthogonalSubspace] at hξ

/-- Quotient-projection corollary of `localized_counting` with coset-constancy stated via
`W.mkQ x = W.mkQ y → qᵢ x = qᵢ y`. -/
theorem localized_counting_mkQ {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ W : Submodule (ZMod p) (Fin n → ZMod p),
      (Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ W) : ℝ) ≤
        2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ∀ q₁ q₂ q₃ q₄ : (Fin n → ZMod p) → ℂ,
        (∀ x y, W.mkQ x = W.mkQ y → q₁ x = q₁ y) →
        (∀ x y, W.mkQ x = W.mkQ y → q₂ x = q₂ y) →
        (∀ x y, W.mkQ x = W.mkQ y → q₃ x = q₃ y) →
        (∀ x y, W.mkQ x = W.mkQ y → q₄ x = q₄ y) →
        (∀ x, ‖q₁ x‖ ≤ 1) →
        (∀ x, ‖q₂ x‖ ≤ 1) →
        (∀ x, ‖q₃ x‖ ≤ 1) →
        (∀ x, ‖q₄ x‖ ≤ 1) →
        ‖lambda4Form (q₁ * fpIndicator A) (q₂ * fpIndicator A)
            (q₃ * fpIndicator A) (q₄ * fpIndicator A) -
          lambda4Form (q₁ * fibreDensityModel W A) (q₂ * fibreDensityModel W A)
            (q₃ * fibreDensityModel W A) (q₄ * fibreDensityModel W A)‖ ≤
          ε ^ 2 * (A.dens : ℝ) ^ 3 := by
  obtain ⟨W, hcodim, hloc⟩ := localized_counting A hA hε0 hε1
  refine ⟨W, hcodim, fun q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄ hb₁ hb₂ hb₃ hb₄ ↦
    hloc q₁ q₂ q₃ q₄
      ((forall_add_mem_eq_iff_forall_mkQ_eq W q₁).mpr hq₁)
      ((forall_add_mem_eq_iff_forall_mkQ_eq W q₂).mpr hq₂)
      ((forall_add_mem_eq_iff_forall_mkQ_eq W q₃).mpr hq₃)
      ((forall_add_mem_eq_iff_forall_mkQ_eq W q₄).mpr hq₄)
      hb₁ hb₂ hb₃ hb₄⟩

/-! ### Global Counting Lemma and Classical Fourier $\ell^1$-Weighted Counting Bound -/

/-- Direct Fourier-identity global counting bound: if $\mathrm{Spec}_\varepsilon(A) \subseteq V$,
then the fibre-density model $g$ on $W = V^\perp$ satisfies
$\|\Lambda_4(\mathbf{1}_A) - \Lambda_4(g)\| \le \varepsilon^2 \alpha^3$. -/
theorem norm_lambda4_sub_fibreDensityModel_le_of_subset_fpLargeSpectrum
    {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p))
    {V : Submodule (ZMod p) (Fin n → ZMod p)} {ε : ℝ}
    (hspec : (fpLargeSpectrum A ε : Set (Fin n → ZMod p)) ⊆ (V : Set (Fin n → ZMod p))) :
    ‖lambda4 (fpIndicator A) - lambda4 (fibreDensityModel (orthogonalSubspace V) A)‖ ≤
      ε ^ 2 * (A.dens : ℝ) ^ 3 := by
  classical
  let W := orthogonalSubspace V
  have hWV : orthogonalSubspace W = V := orthogonalSubspace_orthogonalSubspace V
  have hdiff : lambda4 (fpIndicator A) - lambda4 (fibreDensityModel W A) =
      ↑(∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → ZMod p ↦ ξ ∉ V),
        ‖fpFourier (fpIndicator A) ξ‖ ^ 4) := by
    rw [lambda4_eq_sum_norm_fpFourier_pow_four, lambda4_eq_sum_norm_fpFourier_pow_four,
      ← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [fpFourier_fibreDensityModel W A ξ]
    by_cases hξ : ξ ∈ V
    · have hξW : ξ ∈ orthogonalSubspace W := hWV.symm ▸ hξ
      simp [hξ, hξW]
    · have hξW : ξ ∉ orthogonalSubspace W := fun hm ↦ hξ (hWV ▸ hm)
      simp [hξ, hξW]
  rw [hdiff, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  calc (∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → ZMod p ↦ ξ ∉ V),
        ‖fpFourier (fpIndicator A) ξ‖ ^ 4)
      ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → ZMod p ↦ ξ ∉ V),
          (ε ^ 2 * (A.dens : ℝ) ^ 2) * ‖fpFourier (fpIndicator A) ξ‖ ^ 2 := by
        refine Finset.sum_le_sum fun ξ hξ ↦ ?_
        have hnotV : ξ ∉ V := (Finset.mem_filter.mp hξ).2
        have hle : ‖fpFourier (fpIndicator A) ξ‖ ≤ ε * (A.dens : ℝ) := by
          by_contra hlt
          push Not at hlt
          exact hnotV (hspec (Finset.mem_coe.mpr (mem_fpLargeSpectrum_iff.mpr hlt)))
        have hsq : ‖fpFourier (fpIndicator A) ξ‖ ^ 2 ≤ ε ^ 2 * (A.dens : ℝ) ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by ring)
        calc ‖fpFourier (fpIndicator A) ξ‖ ^ 4
            = ‖fpFourier (fpIndicator A) ξ‖ ^ 2 * ‖fpFourier (fpIndicator A) ξ‖ ^ 2 := by ring
          _ ≤ (ε ^ 2 * (A.dens : ℝ) ^ 2) * ‖fpFourier (fpIndicator A) ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = ε ^ 2 * (A.dens : ℝ) ^ 2 *
          ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → ZMod p ↦ ξ ∉ V),
            ‖fpFourier (fpIndicator A) ξ‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ ε ^ 2 * (A.dens : ℝ) ^ 2 *
          ∑ ξ : Fin n → ZMod p, ‖fpFourier (fpIndicator A) ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
          (by positivity)
    _ = ε ^ 2 * (A.dens : ℝ) ^ 3 := by
        rw [sum_norm_fpFourier_sq, expect_norm_fpIndicator_sq_eq_dens]; ring

/-- **Global counting lemma for additive energy.** Let $A \subseteq \mathbb{F}_p^n$ be a non-empty
subset of density $\alpha$ and let $\varepsilon \in (0, 1)$. There exists a subspace
$W \le \mathbb{F}_p^n$ with $\mathrm{codim}(W) \le 2\varepsilon^{-2}\log(1/\alpha)$ such that, for
$g(x) = \mathbb{E}_{y \in x + W} \mathbf{1}_A(y)$,
$\|\Lambda_4(\mathbf{1}_A) - \Lambda_4(g)\| \le \varepsilon^2 \alpha^3$. -/
theorem counting_lemma {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ W : Submodule (ZMod p) (Fin n → ZMod p),
      (Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ W) : ℝ) ≤
        2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ‖lambda4 (fpIndicator A) - lambda4 (fibreDensityModel W A)‖ ≤
        ε ^ 2 * (A.dens : ℝ) ^ 3 := by
  obtain ⟨V, hdim, hspec⟩ := chang_original A hA hε0 hε1
  refine ⟨orthogonalSubspace V, ?_,
    norm_lambda4_sub_fibreDensityModel_le_of_subset_fpLargeSpectrum A hspec⟩
  rwa [finrank_quotient_orthogonalSubspace]

/-- Fourier $\ell^1$ spectral norm $\|\widehat{q}\|_{\ell^1} = \sum_{\xi \in \mathbb{F}_p^n}
\|\widehat{q}(\xi)\|$ on `Fin n → ZMod p`. -/
noncomputable def fpSpectralNorm {p n : ℕ} [NeZero p] (q : (Fin n → ZMod p) → ℂ) : ℝ :=
  ∑ ξ : Fin n → ZMod p, ‖fpFourier q ξ‖

/-- Definitional unfolding of `fpSpectralNorm`. -/
theorem fpSpectralNorm_def {p n : ℕ} [NeZero p] (q : (Fin n → ZMod p) → ℂ) :
    fpSpectralNorm q = ∑ ξ : Fin n → ZMod p, ‖fpFourier q ξ‖ := rfl

/-- Nonnegativity of `fpSpectralNorm`. -/
theorem fpSpectralNorm_nonneg {p n : ℕ} [NeZero p] (q : (Fin n → ZMod p) → ℂ) :
    0 ≤ fpSpectralNorm q :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Bridge identifying `fpSpectralNorm` with `AddChar.spectralNorm` via `fpCharAddEquiv`. -/
theorem fpSpectralNorm_eq_spectralNorm {p n : ℕ} [NeZero p] (q : (Fin n → ZMod p) → ℂ) :
    fpSpectralNorm q = AddChar.spectralNorm q := by
  rw [fpSpectralNorm_def, AddChar.spectralNorm_def]
  refine Fintype.sum_equiv fpCharAddEquiv.toEquiv _ _ fun ξ ↦ ?_
  change ‖fpFourier q ξ‖ = ‖AddChar.fourierTransform q (fpChar ξ)‖
  rw [fpFourier_eq_fourierTransform]

/-- Any function $q \colon \mathbb{F}_p^n \to \mathbb{C}$ constant on cosets of $W$ has Fourier
transform supported inside $W^\perp$. -/
theorem fpFourier_eq_zero_of_notMem_orthogonalSubspace {p n : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin n → ZMod p)} {q : (Fin n → ZMod p) → ℂ}
    (hq : ∀ x, ∀ w ∈ W, q (x + w) = q x) {η : Fin n → ZMod p}
    (hη : η ∉ orthogonalSubspace W) :
    fpFourier q η = 0 := by
  have hmk_eq := (forall_add_mem_eq_iff_forall_mkQ_eq W q).mp hq
  rw [fpFourier_apply, ← expect_quotient_expect_cosetFiber W]
  refine Finset.expect_eq_zero fun z _ ↦ ?_
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W z
  rw [← Submodule.mkQ_apply W x₀]
  have hconst : ∀ x ∈ cosetFiber W (W.mkQ x₀),
      q x * star (fpChar η x) = q x₀ * star (fpChar η x) := fun x hx ↦ by
    rw [hmk_eq x x₀ (mem_cosetFiber_iff.mp hx)]
  rw [Finset.expect_congr rfl hconst, ← Finset.mul_expect,
    expect_cosetFiber_star_fpChar_eq_zero hη, mul_zero]

private theorem fpFourier_coset_mul_fibreDensityModel {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (A : Finset (Fin n → ZMod p))
    {q : (Fin n → ZMod p) → ℂ} (hq : ∀ x, ∀ w ∈ W, q (x + w) = q x) (ξ : Fin n → ZMod p)
    [Decidable (ξ ∈ orthogonalSubspace W)] :
    fpFourier (q * fibreDensityModel W A) ξ =
      if ξ ∈ orthogonalSubspace W then fpFourier (q * fpIndicator A) ξ else 0 := by
  classical
  rw [fpFourier_mul]
  split_ifs with hξ
  · rw [fpFourier_mul]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    by_cases hη : η ∈ orthogonalSubspace W
    · have hsub : ξ - η ∈ orthogonalSubspace W := (orthogonalSubspace W).sub_mem hξ hη
      rw [fpFourier_fibreDensityModel, ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
    · rw [fpFourier_eq_zero_of_notMem_orthogonalSubspace hq hη, zero_mul, zero_mul]
  · refine Finset.sum_eq_zero fun η _ ↦ ?_
    by_cases hη : η ∈ orthogonalSubspace W
    · have hsub : ξ - η ∉ orthogonalSubspace W := fun hm ↦
        hξ (by simpa using (orthogonalSubspace W).add_mem hm hη)
      rw [fpFourier_fibreDensityModel, ite_eq_right_iff.mpr fun h ↦ absurd h hsub, mul_zero]
    · rw [fpFourier_eq_zero_of_notMem_orthogonalSubspace hq hη, zero_mul]

private theorem sum_four_nonneg_le {ι : Type*} (S : Finset ι) (u₁ u₂ v₁ v₂ : ι → ℝ)
    (hu₂ : ∀ x ∈ S, 0 ≤ u₂ x) (hv₁ : ∀ x ∈ S, 0 ≤ v₁ x) (hv₂ : ∀ x ∈ S, 0 ≤ v₂ x)
    {M₁ M₂ L : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hL : 0 ≤ L)
    (hb₁ : ∀ x ∈ S, u₁ x ≤ M₁) (hb₂ : ∀ x ∈ S, u₂ x ≤ M₂)
    (hsq₁ : (∑ x ∈ S, v₁ x ^ 2) ≤ L) (hsq₂ : (∑ x ∈ S, v₂ x ^ 2) ≤ L) :
    (∑ x ∈ S, u₁ x * u₂ x * v₁ x * v₂ x) ≤ M₁ * M₂ * L := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S v₁ v₂
  have hsum_nn : 0 ≤ ∑ x ∈ S, v₁ x * v₂ x :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (hv₁ x hx) (hv₂ x hx)
  have hprod_sq : (∑ x ∈ S, v₁ x * v₂ x) ^ 2 ≤ L ^ 2 :=
    hcs.trans ((mul_le_mul hsq₁ hsq₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hL).trans_eq
      (by ring))
  have hsum_le : (∑ x ∈ S, v₁ x * v₂ x) ≤ L := by nlinarith
  calc (∑ x ∈ S, u₁ x * u₂ x * v₁ x * v₂ x)
      ≤ ∑ x ∈ S, M₁ * M₂ * (v₁ x * v₂ x) := Finset.sum_le_sum fun x hx ↦ by
        have hm12 := mul_le_mul (hb₁ x hx) (hb₂ x hx) (hu₂ x hx) hM₁
        calc u₁ x * u₂ x * v₁ x * v₂ x
            = (u₁ x * u₂ x) * (v₁ x * v₂ x) := by ring
          _ ≤ (M₁ * M₂) * (v₁ x * v₂ x) :=
              mul_le_mul_of_nonneg_right hm12 (mul_nonneg (hv₁ x hx) (hv₂ x hx))
    _ = M₁ * M₂ * ∑ x ∈ S, v₁ x * v₂ x := by rw [← Finset.mul_sum]
    _ ≤ M₁ * M₂ * L := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hM₁ hM₂)

/-- **Classical Fourier $\ell^1$-weighted counting bound (pair form).** If
$\mathrm{Spec}_\varepsilon(A) \subseteq V$ with $\varepsilon \ge 0$, $W = V^\perp$, and
$q_0, q_1, q_2, q_3 \colon \mathbb{F}_p^n \to \mathbb{C}$ are constant on cosets of $W$ with
$\|q_k(x)\| \le 1$, then for every $i < j$ in `Fin 4`,
$\|\Lambda_4(q_0\mathbf{1}_A, q_1\mathbf{1}_A, q_2\mathbf{1}_A, q_3\mathbf{1}_A) -
\Lambda_4(q_0 g, q_1 g, q_2 g, q_3 g)\| \le
\varepsilon^2 \alpha^3 \|\widehat{q}_i\|_{\ell^1} \|\widehat{q}_j\|_{\ell^1}$. -/
theorem norm_lambda4Form_sub_le_mul_fpSpectralNorm {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p))
    {V : Submodule (ZMod p) (Fin n → ZMod p)} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hspec : (fpLargeSpectrum A ε : Set (Fin n → ZMod p)) ⊆ (V : Set (Fin n → ZMod p)))
    (q : Fin 4 → (Fin n → ZMod p) → ℂ)
    (hq : ∀ k : Fin 4, ∀ x, ∀ w ∈ orthogonalSubspace V, q k (x + w) = q k x)
    (hb : ∀ k : Fin 4, ∀ x, ‖q k x‖ ≤ 1) {i j : Fin 4} (hij : i < j) :
    let W := orthogonalSubspace V
    ‖lambda4Form (q 0 * fpIndicator A) (q 1 * fpIndicator A)
        (q 2 * fpIndicator A) (q 3 * fpIndicator A) -
      lambda4Form (q 0 * fibreDensityModel W A) (q 1 * fibreDensityModel W A)
        (q 2 * fibreDensityModel W A) (q 3 * fibreDensityModel W A)‖ ≤
      ε ^ 2 * (A.dens : ℝ) ^ 3 * (fpSpectralNorm (q i) * fpSpectralNorm (q j)) := by
  classical
  intro W
  let S := Finset.univ.filter (fun ξ : Fin n → ZMod p ↦ ξ ∉ V)
  let b : Fin 4 → (Fin n → ZMod p) → ℝ := fun k ξ ↦ ‖fpFourier (q k * fpIndicator A) ξ‖
  have hWV : orthogonalSubspace W = V := orthogonalSubspace_orthogonalSubspace V
  have hdiff_le :
      ‖lambda4Form (q 0 * fpIndicator A) (q 1 * fpIndicator A)
          (q 2 * fpIndicator A) (q 3 * fpIndicator A) -
        lambda4Form (q 0 * fibreDensityModel W A) (q 1 * fibreDensityModel W A)
          (q 2 * fibreDensityModel W A) (q 3 * fibreDensityModel W A)‖ ≤
        ∑ ξ ∈ S, b 0 ξ * b 1 ξ * b 2 ξ * b 3 ξ := by
    rw [lambda4Form_eq_sum_fpFourier, lambda4Form_eq_sum_fpFourier, ← Finset.sum_sub_distrib]
    have hsplit :
        (∑ ξ : Fin n → ZMod p,
          (fpFourier (q 0 * fpIndicator A) ξ * fpFourier (q 1 * fpIndicator A) ξ *
              star (fpFourier (q 2 * fpIndicator A) ξ * fpFourier (q 3 * fpIndicator A) ξ) -
            fpFourier (q 0 * fibreDensityModel W A) ξ *
              fpFourier (q 1 * fibreDensityModel W A) ξ *
              star (fpFourier (q 2 * fibreDensityModel W A) ξ *
                fpFourier (q 3 * fibreDensityModel W A) ξ))) =
        ∑ ξ ∈ S, fpFourier (q 0 * fpIndicator A) ξ * fpFourier (q 1 * fpIndicator A) ξ *
          star (fpFourier (q 2 * fpIndicator A) ξ * fpFourier (q 3 * fpIndicator A) ξ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      simp_rw [fpFourier_coset_mul_fibreDensityModel W A (hq _) ξ]
      by_cases hξ : ξ ∈ V
      · have hξW : ξ ∈ orthogonalSubspace W := hWV.symm ▸ hξ
        simp [hξ, hξW]
      · have hξW : ξ ∉ orthogonalSubspace W := fun hm ↦ hξ (hWV ▸ hm)
        simp [hξ, hξW]
    rw [hsplit]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ξ _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_star, norm_mul]
    dsimp only [b]
    ring
  have hsup : ∀ k : Fin 4, ∀ ξ ∈ S, b k ξ ≤ ε * (A.dens : ℝ) * fpSpectralNorm (q k) := by
    intro k ξ hξ
    have hnotV : ξ ∉ V := (Finset.mem_filter.mp hξ).2
    dsimp only [b]
    rw [fpFourier_mul]
    calc ‖∑ η : Fin n → ZMod p, fpFourier (q k) η * fpFourier (fpIndicator A) (ξ - η)‖
        ≤ ∑ η : Fin n → ZMod p, ‖fpFourier (q k) η‖ * ‖fpFourier (fpIndicator A) (ξ - η)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
      _ ≤ ∑ η : Fin n → ZMod p, ‖fpFourier (q k) η‖ * (ε * (A.dens : ℝ)) := by
          refine Finset.sum_le_sum fun η _ ↦ ?_
          by_cases hη : η ∈ V
          · have hsub : ξ - η ∉ V := fun hm ↦ hnotV (by simpa using V.add_mem hm hη)
            have hle : ‖fpFourier (fpIndicator A) (ξ - η)‖ ≤ ε * (A.dens : ℝ) := by
              by_contra hlt
              push Not at hlt
              exact hsub (hspec (Finset.mem_coe.mpr (mem_fpLargeSpectrum_iff.mpr hlt)))
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          · have hηW : η ∉ orthogonalSubspace W := fun hm ↦ hη (hWV ▸ hm)
            rw [fpFourier_eq_zero_of_notMem_orthogonalSubspace (hq k) hηW, norm_zero,
              zero_mul, zero_mul]
      _ = ε * (A.dens : ℝ) * fpSpectralNorm (q k) := by
          rw [← Finset.sum_mul, ← fpSpectralNorm_def, mul_comm]
  have hl2 : ∀ k : Fin 4, (∑ ξ ∈ S, b k ξ ^ 2) ≤ (A.dens : ℝ) := fun k ↦ by
    calc (∑ ξ ∈ S, b k ξ ^ 2)
        ≤ ∑ ξ : Fin n → ZMod p, ‖fpFourier (q k * fpIndicator A) ξ‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = 𝔼 x : Fin n → ZMod p, ‖(q k * fpIndicator A) x‖ ^ 2 := sum_norm_fpFourier_sq _
      _ ≤ 𝔼 x : Fin n → ZMod p, ‖fpIndicator A x‖ ^ 2 := Finset.expect_le_expect fun x _ ↦ by
          rw [Pi.mul_apply, norm_mul, mul_pow]
          have hq1 : ‖q k x‖ ^ 2 ≤ 1 :=
            (pow_le_pow_left₀ (norm_nonneg _) (hb k x) 2).trans_eq (by norm_num)
          exact mul_le_of_le_one_left (sq_nonneg _) hq1
      _ = (A.dens : ℝ) := expect_norm_fpIndicator_sq_eq_dens A
  have hα_nn : 0 ≤ (A.dens : ℝ) := by positivity
  have hM_nn : ∀ k : Fin 4, 0 ≤ ε * (A.dens : ℝ) * fpSpectralNorm (q k) := fun k ↦
    mul_nonneg (mul_nonneg hε0 hα_nn) (fpSpectralNorm_nonneg (q k))
  have hb_nn : ∀ k : Fin 4, ∀ ξ ∈ S, 0 ≤ b k ξ := fun k _ _ ↦ norm_nonneg _
  have hcase : ∀ (k₁ k₂ l₁ l₂ : Fin 4),
      (∀ ξ, b 0 ξ * b 1 ξ * b 2 ξ * b 3 ξ = b k₁ ξ * b k₂ ξ * b l₁ ξ * b l₂ ξ) →
      (∑ ξ ∈ S, b 0 ξ * b 1 ξ * b 2 ξ * b 3 ξ) ≤
        ε ^ 2 * (A.dens : ℝ) ^ 3 * (fpSpectralNorm (q k₁) * fpSpectralNorm (q k₂)) :=
    fun k₁ k₂ l₁ l₂ hperm ↦ by
      rw [Finset.sum_congr rfl fun ξ _ ↦ hperm ξ]
      exact (sum_four_nonneg_le S (b k₁) (b k₂) (b l₁) (b l₂) (hb_nn k₂) (hb_nn l₁) (hb_nn l₂)
        (hM_nn k₁) (hM_nn k₂) hα_nn (hsup k₁) (hsup k₂) (hl2 l₁) (hl2 l₂)).trans_eq (by ring)
  refine hdiff_le.trans ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | dsimp only
  · exact hcase 0 1 2 3 fun _ ↦ by ring
  · exact hcase 0 2 1 3 fun _ ↦ by ring
  · exact hcase 0 3 1 2 fun _ ↦ by ring
  · exact hcase 1 2 0 3 fun _ ↦ by ring
  · exact hcase 1 3 0 2 fun _ ↦ by ring
  · exact hcase 2 3 0 1 fun _ ↦ by ring

/-- **Classical Fourier $\ell^1$-weighted counting bound (minimum over pairs).** Under
$\mathrm{Spec}_\varepsilon(A) \subseteq V$ ($\varepsilon \ge 0$), $W = V^\perp$, and coset-constant
weights $q_0, q_1, q_2, q_3$ bounded by $1$, one has
$\|\Lambda_4(q_0\mathbf{1}_A, q_1\mathbf{1}_A, q_2\mathbf{1}_A, q_3\mathbf{1}_A) -
\Lambda_4(q_0 g, q_1 g, q_2 g, q_3 g)\| \le \varepsilon^2 \alpha^3
\min_{0 \le i < j < 4} \|\widehat{q}_i\|_{\ell^1} \|\widehat{q}_j\|_{\ell^1}$. -/
theorem norm_lambda4Form_sub_le_inf_fpSpectralNorm {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p))
    {V : Submodule (ZMod p) (Fin n → ZMod p)} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hspec : (fpLargeSpectrum A ε : Set (Fin n → ZMod p)) ⊆ (V : Set (Fin n → ZMod p)))
    (q : Fin 4 → (Fin n → ZMod p) → ℂ)
    (hq : ∀ k : Fin 4, ∀ x, ∀ w ∈ orthogonalSubspace V, q k (x + w) = q k x)
    (hb : ∀ k : Fin 4, ∀ x, ‖q k x‖ ≤ 1) :
    let W := orthogonalSubspace V
    ‖lambda4Form (q 0 * fpIndicator A) (q 1 * fpIndicator A)
        (q 2 * fpIndicator A) (q 3 * fpIndicator A) -
      lambda4Form (q 0 * fibreDensityModel W A) (q 1 * fibreDensityModel W A)
        (q 2 * fibreDensityModel W A) (q 3 * fibreDensityModel W A)‖ ≤
      ε ^ 2 * (A.dens : ℝ) ^ 3 *
        (Finset.univ.filter (fun ij : Fin 4 × Fin 4 ↦ ij.1 < ij.2)).inf'
          ⟨(0, 1), by decide⟩
          (fun ij ↦ fpSpectralNorm (q ij.1) * fpSpectralNorm (q ij.2)) := by
  intro W
  let P := Finset.univ.filter (fun ij : Fin 4 × Fin 4 ↦ ij.1 < ij.2)
  have hne : P.Nonempty := ⟨(0, 1), by decide⟩
  obtain ⟨ij, hij_mem, hij_eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun ij : Fin 4 × Fin 4 ↦ fpSpectralNorm (q ij.1) * fpSpectralNorm (q ij.2))
  rw [hij_eq]
  exact norm_lambda4Form_sub_le_mul_fpSpectralNorm A hε0 hspec q hq hb
    (Finset.mem_filter.mp hij_mem).2

/-- **Classical Chang's-lemma weighted counting bound.** Combining the classical Chang's lemma with
`norm_lambda4Form_sub_le_inf_fpSpectralNorm` yields a subspace $W \le \mathbb{F}_p^n$ of codimension
at most $2\varepsilon^{-2}\log(1/\alpha)$ on which every coset-constant quadruple bounded by $1$
satisfies the Fourier $\ell^1$-weighted approximation bound. -/
theorem classical_weighted_counting {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ W : Submodule (ZMod p) (Fin n → ZMod p),
      (Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ W) : ℝ) ≤
        2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ∀ q : Fin 4 → (Fin n → ZMod p) → ℂ,
        (∀ k : Fin 4, ∀ x, ∀ w ∈ W, q k (x + w) = q k x) →
        (∀ k : Fin 4, ∀ x, ‖q k x‖ ≤ 1) →
        ‖lambda4Form (q 0 * fpIndicator A) (q 1 * fpIndicator A)
            (q 2 * fpIndicator A) (q 3 * fpIndicator A) -
          lambda4Form (q 0 * fibreDensityModel W A) (q 1 * fibreDensityModel W A)
            (q 2 * fibreDensityModel W A) (q 3 * fibreDensityModel W A)‖ ≤
          ε ^ 2 * (A.dens : ℝ) ^ 3 *
            (Finset.univ.filter (fun ij : Fin 4 × Fin 4 ↦ ij.1 < ij.2)).inf'
              ⟨(0, 1), by decide⟩
              (fun ij ↦ fpSpectralNorm (q ij.1) * fpSpectralNorm (q ij.2)) := by
  obtain ⟨V, hdim, hspec⟩ := chang_original A hA hε0 hε1
  refine ⟨orthogonalSubspace V, ?_, fun q hq hb ↦
    norm_lambda4Form_sub_le_inf_fpSpectralNorm A hε0.le hspec q hq hb⟩
  rwa [finrank_quotient_orthogonalSubspace]

/-! ### Concrete Non-Degenerate Intended-Domain Witness on `Fin 3 → ZMod 3` -/

/-- Explicit oscillatory character weight $q_1(x) = \chi_{(1,0,0)}(x) = \omega^{x_0}$ on
$\mathbb{F}_3^3$. -/
noncomputable def f3OscWeight1 (x : Fin 3 → ZMod 3) : ℂ :=
  fpChar f3Freq100 x

/-- Definitional unfolding of `f3OscWeight1`. -/
theorem f3OscWeight1_def : f3OscWeight1 = fun x ↦ fpChar f3Freq100 x := rfl

/-- Pointwise evaluation of `f3OscWeight1`. -/
@[simp, grind =]
theorem f3OscWeight1_apply (x : Fin 3 → ZMod 3) : f3OscWeight1 x = fpChar f3Freq100 x := rfl

/-- Explicit non-character phase-modulated weight $q_2 \colon \mathbb{F}_3^3 \to \mathbb{C}$ taking
values $1, i, -1$ on the three cosets of $\{x \in \mathbb{F}_3^3 : x_0 = 0\}$. -/
def f3OscWeight2 (x : Fin 3 → ZMod 3) : ℂ :=
  if x 0 = 0 then 1 else if x 0 = 1 then Complex.I else -1

/-- Definitional unfolding of `f3OscWeight2`. -/
theorem f3OscWeight2_def :
    f3OscWeight2 = fun x ↦ if x 0 = 0 then 1 else if x 0 = 1 then Complex.I else -1 := rfl

/-- Pointwise evaluation of `f3OscWeight2`. -/
@[simp, grind =]
theorem f3OscWeight2_apply (x : Fin 3 → ZMod 3) :
    f3OscWeight2 x = if x 0 = 0 then 1 else if x 0 = 1 then Complex.I else -1 := rfl

/-- Both `f3OscWeight1` and `f3OscWeight2` are non-constant and satisfy unit norm bounds across
`Fin 3 → ZMod 3`. -/
theorem f3OscWeights_nonconst_and_norm_le_one :
    f3OscWeight1 0 ≠ f3OscWeight1 f3Freq100 ∧
    f3OscWeight2 0 ≠ f3OscWeight2 f3Freq100 ∧
    (∀ x : Fin 3 → ZMod 3, ‖f3OscWeight1 x‖ ≤ 1) ∧
    (∀ x : Fin 3 → ZMod 3, ‖f3OscWeight2 x‖ ≤ 1) := by
  refine ⟨?_, ?_, fun x ↦ by simp [AddChar.norm_apply], fun x ↦ ?_⟩
  · intro h
    have hdot : dotProduct f3Freq100 f3Freq100 = 1 := by simp [f3Freq100_def]
    rw [f3OscWeight1_apply, f3OscWeight1_apply, AddChar.map_zero_eq_one, fpChar_apply, hdot,
      ← (ZMod.stdAddChar (N := 3)).map_zero_eq_one] at h
    exact zero_ne_one (ZMod.injective_stdAddChar h)
  · intro h
    have h0 : f3OscWeight2 0 = 1 := by simp [f3OscWeight2_apply]
    have h1 : f3OscWeight2 f3Freq100 = Complex.I := by simp [f3OscWeight2_apply, f3Freq100_def]
    rw [h0, h1] at h
    exact zero_ne_one (congrArg Complex.im h)
  · rw [f3OscWeight2_apply]
    split_ifs <;> simp

/-- Concrete intended-domain instantiation of `localized_counting` on `f3Hyperplane` in
$\mathbb{F}_3^3$ (density $1/3$) at $\varepsilon = 1/2$: every subspace $W \le \mathbb{F}_3^3$
witnessing `localized_counting` has non-trivial codimension $1 \le \mathrm{codim}(W) \le 8\log 3$,
is contained in $\{w \in \mathbb{F}_3^3 : w_0 = 0\}$ so that the explicit non-constant oscillatory
weights `f3OscWeight1` and `f3OscWeight2` are automatically constant on cosets of $W$, and satisfies
the localized counting bound $\le 1/108$ on them. -/
theorem localized_counting_f3Hyperplane :
    ∃ W : Submodule (ZMod 3) (Fin 3 → ZMod 3),
      1 ≤ Module.finrank (ZMod 3) ((Fin 3 → ZMod 3) ⧸ W) ∧
      (Module.finrank (ZMod 3) ((Fin 3 → ZMod 3) ⧸ W) : ℝ) ≤ 8 * Real.log 3 ∧
      (∀ w ∈ W, w 0 = 0) ∧
      (∀ x, ∀ w ∈ W, f3OscWeight1 (x + w) = f3OscWeight1 x) ∧
      (∀ x, ∀ w ∈ W, f3OscWeight2 (x + w) = f3OscWeight2 x) ∧
      ‖lambda4Form (f3OscWeight1 * fpIndicator f3Hyperplane)
          (f3OscWeight2 * fpIndicator f3Hyperplane)
          (f3OscWeight1 * fpIndicator f3Hyperplane)
          (f3OscWeight2 * fpIndicator f3Hyperplane) -
        lambda4Form (f3OscWeight1 * fibreDensityModel W f3Hyperplane)
          (f3OscWeight2 * fibreDensityModel W f3Hyperplane)
          (f3OscWeight1 * fibreDensityModel W f3Hyperplane)
          (f3OscWeight2 * fibreDensityModel W f3Hyperplane)‖ ≤ 1 / 108 := by
  classical
  obtain ⟨W, hcodim, hloc⟩ := localized_counting f3Hyperplane f3Hyperplane_nonempty
    (ε := 1 / 2) (by norm_num) (by norm_num)
  have hfour100 : fpFourier (fpIndicator f3Hyperplane) f3Freq100 = 1 / 3 := by
    rw [fpFourier_apply]
    have hterm : ∀ x : Fin 3 → ZMod 3,
        fpIndicator f3Hyperplane x * star (fpChar f3Freq100 x) = fpIndicator f3Hyperplane x := by
      intro x
      by_cases hx : x ∈ f3Hyperplane
      · have hdot : dotProduct f3Freq100 x = 0 := by
          simp [f3Freq100_def, mem_f3Hyperplane_iff.mp hx]
        rw [fpIndicator_of_mem hx, fpChar_apply, hdot, AddChar.map_zero_eq_one, star_one, mul_one]
      · simp [fpIndicator_of_notMem hx]
    simp_rw [hterm]
    rw [expect_fpIndicator_eq_dens, f3Hyperplane_dens]
    norm_num
  have hmem_orth : f3Freq100 ∈ orthogonalSubspace W := by
    by_contra hnot
    have hglob := hloc 1 1 1 1 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
    simp only [one_mul, ← lambda4_apply, f3Hyperplane_dens] at hglob
    have hsum_eq : lambda4 (fpIndicator f3Hyperplane) - lambda4 (fibreDensityModel W f3Hyperplane) =
        ↑(∑ ξ ∈ Finset.univ.filter (fun ξ : Fin 3 → ZMod 3 ↦ ξ ∉ orthogonalSubspace W),
          ‖fpFourier (fpIndicator f3Hyperplane) ξ‖ ^ 4) := by
      rw [lambda4_eq_sum_norm_fpFourier_pow_four, lambda4_eq_sum_norm_fpFourier_pow_four,
        ← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [fpFourier_fibreDensityModel]
      split_ifs <;> simp
    rw [hsum_eq, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hglob
    have hle_sum : ‖fpFourier (fpIndicator f3Hyperplane) f3Freq100‖ ^ 4 ≤
        ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin 3 → ZMod 3 ↦ ξ ∉ orthogonalSubspace W),
          ‖fpFourier (fpIndicator f3Hyperplane) ξ‖ ^ 4 :=
      Finset.single_le_sum (f := fun ξ ↦ ‖fpFourier (fpIndicator f3Hyperplane) ξ‖ ^ 4)
        (fun _ _ ↦ by positivity) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    rw [hfour100] at hle_sum
    norm_num at hle_sum hglob
    linarith
  have hw0 : ∀ w ∈ W, w 0 = 0 := fun w hw ↦ by
    simpa [f3Freq100_def] using hmem_orth w hw
  have h1le : 1 ≤ Module.finrank (ZMod 3) ((Fin 3 → ZMod 3) ⧸ W) := by
    have hne0 := f3Freq100_ne_zero_and_mem_fpLargeSpectrum.1
    have hspan : Submodule.span (ZMod 3) {f3Freq100} ≤ orthogonalSubspace W :=
      (Submodule.span_singleton_le_iff_mem f3Freq100 (orthogonalSubspace W)).mpr hmem_orth
    have hfr : 1 ≤ Module.finrank (ZMod 3) (orthogonalSubspace W) := by
      simpa [finrank_span_singleton hne0] using Submodule.finrank_mono hspan
    have hquot : Module.finrank (ZMod 3) ((Fin 3 → ZMod 3) ⧸ W) =
        Module.finrank (ZMod 3) (orthogonalSubspace W) := by
      conv_lhs => rw [← orthogonalSubspace_orthogonalSubspace W,
        finrank_quotient_orthogonalSubspace]
    omega
  have hcodim' : (Module.finrank (ZMod 3) ((Fin 3 → ZMod 3) ⧸ W) : ℝ) ≤ 8 * Real.log 3 := by
    rw [f3Hyperplane_dens] at hcodim
    exact hcodim.trans_eq (by norm_num)
  have hq1_const : ∀ x, ∀ w ∈ W, f3OscWeight1 (x + w) = f3OscWeight1 x := fun x w hw ↦ by
    simp [f3OscWeight1_apply, fpChar_apply, f3Freq100_def, hw0 w hw]
  have hq2_const : ∀ x, ∀ w ∈ W, f3OscWeight2 (x + w) = f3OscWeight2 x := fun x w hw ↦ by
    simp [f3OscWeight2_apply, hw0 w hw]
  obtain ⟨_, _, hb1, hb2⟩ := f3OscWeights_nonconst_and_norm_le_one
  refine ⟨W, h1le, hcodim', hw0, hq1_const, hq2_const, ?_⟩
  have hbnd := hloc f3OscWeight1 f3OscWeight2 f3OscWeight1 f3OscWeight2
    hq1_const hq2_const hq1_const hq2_const hb1 hb2 hb1 hb2
  rw [f3Hyperplane_dens] at hbnd
  exact hbnd.trans_eq (by norm_num)

end Papers.arxiv_2605_07916
