module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2606_03429.SpinModels

/-!
# Spatial Fourier Decomposition of $q$-State Spin Models

This module formalizes the complex and real (trigonometric) spatial discrete Fourier analysis of
high-order vector Potts ($q$-state spin) models from Section 2.3, Section 2.4.2, and Appendices
A.2, A.3, and A.4 of Aaron De Clercq, Merijn Moody, and Clélia de Mulatier, *"Modeling Discrete
Data with High-Order Vector Potts Models"* (`arXiv:2606.03429v1`).

## Main declarations

* `spinOpSet`, `spinOp_injective`, `card_spinOpSet`, `spinOpMulHom`: the finite multiplicative
  group $\Omega = \{\phi^{\boldsymbol{\mu}} \mid \boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n\}$
  of $q^n$ complex spin operators and its group homomorphism from
  $\mathrm{Multiplicative}((\mathbb{Z}/q\mathbb{Z})^n)$.
* `complexInner`, `complexInner_spinOp`, `linearIndependent_spinOp`: normalized Hermitian inner
  product $\langle f \mid h \rangle = q^{-n} \sum_{\boldsymbol{\alpha}} f(\boldsymbol{\alpha})^*
  h(\boldsymbol{\alpha})$ on $\mathbb{C}[(\mathbb{Z}/q\mathbb{Z})^n]$, orthonormality of $\Omega$,
  and linear independence over $\mathbb{C}$.
* `dualSpinOp`, `sum_spinOp_mul_neg`, `complexInner_dualSpinOp`: dual state evaluation functions
  $\phi_{\boldsymbol{\alpha}}(\boldsymbol{\mu}) = \phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$ and
  the completeness relation $\langle \phi_{\boldsymbol{\alpha}'} \mid \phi_{\boldsymbol{\alpha}}
  \rangle = \delta_{\boldsymbol{\alpha}, \boldsymbol{\alpha}'}$.
* `discreteFourierTransform`, `inverseFourierTransform`, `fourierLinearEquiv`, `spinOpBasis`:
  forward and inverse discrete Fourier transforms on $(\mathbb{Z}/q\mathbb{Z})^n$, inversion and
  coefficient-uniqueness theorems, linear equivalence, and the complex Fourier basis of
  $\mathbb{C}[(\mathbb{Z}/q\mathbb{Z})^n]$.
* `logProbFourierCoeff`, `logProb_complex_fourier_expansion`, `fourierCoeff_logProb_conj`,
  `fourierCoeff_logProb_zero_eq_neg_log_partitionFunction`,
  `eq_realSpinModelProb_of_logProbFourierCoeff`, `logProbFourierCoeff_realSpinModelProb`,
  `inverseFourierTransform_eq_complexInner_dualSpinOp`:
  Fourier expansion of the log-probability $\log P(\boldsymbol{\alpha})$ of any strictly positive
  probability distribution, conjugate symmetry $g_{-\boldsymbol{\mu}} = g_{\boldsymbol{\mu}}^*$,
  fixing of $g_{\boldsymbol{0}} = -\log Z(\boldsymbol{g})$ by normalization, and bijection with
  complete spin model distributions.
* `realInner`, `realInner_cos_sin`, `realInner_cos_cos`, `realInner_sin_sin`, `cosIndexSet`,
  `sinIndexSet`, `card_cosIndexSet_add_card_sinIndexSet`, `realFourierCoeffA`, `realFourierCoeffB`,
  `real_trig_fourier_expansion`, `real_trig_fourier_coefficients_unique`,
  `realInner_cos_eq_of_trig_expansion`, `realInner_sin_eq_of_trig_expansion`: normalized real inner
  product on $\mathbb{R}[(\mathbb{Z}/q\mathbb{Z})^n]$, trigonometric orthogonality relations, the
  $q^n$-element trigonometric basis $\Omega_R$, and the real Fourier inversion formulas for
  $a_{\boldsymbol{\mu}}$ and $b_{\boldsymbol{\mu}}$.
* `symPairwiseVec`, `antisymPairwiseVec`, `colorDot_symPairwise_eq_zero_iff`,
  `colorDot_antisymPairwise_eq_zero_iff`, `fig3aCombinedEnergy`, `fig3a_combined_energy_at_two`,
  `fig3a_combined_energy_other`: concrete one-body ($q = 5$) and pairwise ($q = 3$) interaction
  examples from Section 2.4.2 and Figure 3.

## Source correspondence

* Section 2.3.1, Property 1 (`eq:monomials:group_structure`): `spinOpSet`, `spinOp_injective`,
  `card_spinOpSet`, `spinOp_zero_fn`, `spinOp_add_fn`, `spinOp_neg_fn`, `spinOp_pow_q_fn`,
  `spinOpMulHom`.
* Section 2.3.1, Property 3 (`eq:def:HermitianInnerProd`, `eq:linearly_indep_monimials`) &
  Appendix A.2 (`app:FourierBasis:C`): `complexInner`, `complexInner_spinOp`,
  `linearIndependent_spinOp`.
* Section 2.3.1, Theorem 1 (`eq:expansion:Fourier_basis`) & Section 2.3.2, Property 5
  (`eq:pdf:FT:1`, `eq:pdf:FT`, `eq:pdf:IFT`) & Appendix A.4 (`app:Fouriercoeff`):
  `discreteFourierTransform`, `inverseFourierTransform`, `fourier_coefficients_unique`,
  `fourierLinearEquiv`, `spinOpBasis`, `logProb_complex_fourier_expansion`,
  `fourierCoeff_logProb_conj`, `fourierCoeff_logProb_zero_eq_neg_log_partitionFunction`,
  `eq_realSpinModelProb_of_logProbFourierCoeff`, `logProbFourierCoeff_realSpinModelProb`,
  `inverseFourierTransform_eq_complexInner_dualSpinOp`,
  `log_realSpinModelProb_eq_inverseFourierTransform`.
* Section 2.3.1, Theorem 2 (`eq:Omega:real`), Section 2.3.2, Property 6 (`eq:pdf:FT:a_b`) &
  Appendices A.3–A.4 (`app:FourierBasis:R`, `eq:linearly_indep_monimials:cos-sin`):
  `realInner`, `realInner_cos_sin`, `realInner_cos_cos`, `realInner_sin_sin`, `cosIndexSet`,
  `sinIndexSet`, `card_cosIndexSet_add_card_sinIndexSet`, `real_trig_fourier_expansion`,
  `real_trig_fourier_coefficients_unique`, `realInner_cos_eq_of_trig_expansion`,
  `realInner_sin_eq_of_trig_expansion`, `realFourierCoeffA_logProb_zero`.
* Section 2.3.1, Property 4 (`ppty:op:complete`): `dualSpinOp`, `sum_spinOp_mul_neg`,
  `complexInner_dualSpinOp`.
* Section 2.4.2, Examples 6–7 (`Ex:Pairwise_interactions`, Figure 3):
  `colorDot_symPairwise_eq_zero_iff`, `colorDot_antisymPairwise_eq_zero_iff`,
  `fig3a_combined_energy_at_two`, `fig3a_combined_energy_other`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-! ### Section 2.3.1 (Property 1): Group $\Omega$ of complex spin operators -/

/-- The finite set $\Omega = \{\phi^{\boldsymbol{\mu}} \mid \boldsymbol{\mu} \in
(\mathbb{Z}/q\mathbb{Z})^n\}$ of all $q^n$ complex spin operators on
$(\mathbb{Z}/q\mathbb{Z})^n$. -/
noncomputable def spinOpSet (q n : ℕ) [NeZero q] : Finset (ColorState q n → ℂ) :=
  Finset.univ.image (fun μ : InteractionVec q n ↦ spinOp μ)

/-- Definitional expansion of `spinOpSet`. -/
theorem spinOpSet_def (q n : ℕ) [NeZero q] :
    spinOpSet q n = Finset.univ.image (fun μ : InteractionVec q n ↦ spinOp μ) := by rfl

/-- Membership in `spinOpSet q n` characterizes functions of the form $\phi^{\boldsymbol{\mu}}$. -/
@[simp] theorem mem_spinOpSet {q n : ℕ} [NeZero q] (f : ColorState q n → ℂ) :
    f ∈ spinOpSet q n ↔ ∃ μ : InteractionVec q n, spinOp μ = f := by simp [spinOpSet]

/-- The trivial interaction vector $\boldsymbol{\mu} = \boldsymbol{0}$ yields the constant identity
operator $\phi^{\boldsymbol{0}} = 1$. -/
@[simp] theorem spinOp_zero_fn {q n : ℕ} :
    spinOp (0 : InteractionVec q n) = 1 := by ext α; exact spinOp_zero α

/-- Pointwise multiplication of complex spin operators corresponds to addition of interaction
vectors in $(\mathbb{Z}/q\mathbb{Z})^n$:
$\phi^{\boldsymbol{\mu}+\boldsymbol{\nu}} = \phi^{\boldsymbol{\mu}} \phi^{\boldsymbol{\nu}}$. -/
theorem spinOp_add_fn {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n) :
    spinOp (μ + ν) = spinOp μ * spinOp ν := by ext α; exact spinOp_add μ ν α

/-- Negating an interaction vector yields the pointwise multiplicative inverse spin operator:
$\phi^{-\boldsymbol{\mu}} = (\phi^{\boldsymbol{\mu}})^{-1}$. -/
theorem spinOp_neg_fn {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    spinOp (-μ) = (spinOp μ)⁻¹ := by ext α; exact spinOp_neg_eq_inv μ α

/-- Pointwise division of complex spin operators corresponds to subtraction of interaction vectors:
$\phi^{\boldsymbol{\mu}-\boldsymbol{\nu}} = \phi^{\boldsymbol{\mu}} / \phi^{\boldsymbol{\nu}}$. -/
theorem spinOp_sub_fn {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n) :
    spinOp (μ - ν) = spinOp μ / spinOp ν := by
  rw [sub_eq_add_neg, spinOp_add_fn, spinOp_neg_fn, div_eq_mul_inv]

/-- Natural-number scalar multiplication of an interaction vector raises the spin operator function
to the corresponding power. -/
theorem spinOp_nsmul_fn {q n : ℕ} [NeZero q] (r : ℕ) (μ : InteractionVec q n) :
    spinOp (r • μ) = (spinOp μ) ^ r := by ext α; exact spinOp_nsmul r μ α

/-- Every complex spin operator in $\Omega$ has multiplicative order dividing $q$:
$(\phi^{\boldsymbol{\mu}})^q = 1$. -/
@[simp] theorem spinOp_pow_q_fn {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    (spinOp μ) ^ q = 1 := by ext α; exact spinOp_pow_q μ α

/-- Distinct interaction vectors in $(\mathbb{Z}/q\mathbb{Z})^n$ define distinct spin operator
functions on $(\mathbb{Z}/q\mathbb{Z})^n$. -/
theorem spinOp_injective {q n : ℕ} [NeZero q] : Function.Injective (@spinOp q n) := by
  intro μ ν h; ext j
  have hj : spinOp μ (Pi.single j 1) = spinOp ν (Pi.single j 1) := congrFun h (Pi.single j 1)
  rw [spinOp_def, spinOp_def, colorDot_single_left, colorDot_single_left, one_mul, one_mul] at hj
  exact spinVar_injective hj

/-- The finite set $\Omega$ of complex spin operators contains exactly $q^n$ distinct operators. -/
theorem card_spinOpSet {q n : ℕ} [NeZero q] : (spinOpSet q n).card = q ^ n := by
  rw [spinOpSet_def, Finset.card_image_of_injective _ spinOp_injective, Finset.card_univ,
    Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_fin]

/-- The multiplicative group homomorphism from $\mathrm{Multiplicative}((\mathbb{Z}/q\mathbb{Z})^n)$
to the group of complex-valued functions on $(\mathbb{Z}/q\mathbb{Z})^n$ sending
$\boldsymbol{\mu} \mapsto \phi^{\boldsymbol{\mu}}$. -/
noncomputable def spinOpMulHom (q n : ℕ) [NeZero q] :
    Multiplicative (InteractionVec q n) →* (ColorState q n → ℂ) where
  toFun m := spinOp (Multiplicative.toAdd m)
  map_one' := spinOp_zero_fn
  map_mul' x y := spinOp_add_fn (Multiplicative.toAdd x) (Multiplicative.toAdd y)

/-- Evaluation of `spinOpMulHom` at a multiplicative interaction vector. -/
@[simp] theorem spinOpMulHom_apply {q n : ℕ} [NeZero q]
    (m : Multiplicative (InteractionVec q n)) :
    spinOpMulHom q n m = spinOp (Multiplicative.toAdd m) := by rfl

/-- The group homomorphism `spinOpMulHom` is injective. -/
theorem spinOpMulHom_injective {q n : ℕ} [NeZero q] :
    Function.Injective (spinOpMulHom q n) := fun _ _ h ↦
  Multiplicative.toAdd.injective (spinOp_injective h)

/-! ### Section 2.3.1 (Property 3) & Appendix A.2: Hermitian inner product and orthonormality -/

/-- The normalized Hermitian inner product
$\langle f \mid h \rangle = \frac{1}{q^n} \sum_{\boldsymbol{\alpha} \in (\mathbb{Z}/q\mathbb{Z})^n}
f(\boldsymbol{\alpha})^*\,h(\boldsymbol{\alpha})$ on the space
$\mathbb{C}[(\mathbb{Z}/q\mathbb{Z})^n]$ of complex functions over $(\mathbb{Z}/q\mathbb{Z})^n$. -/
noncomputable def complexInner {q n : ℕ} [NeZero q] (f h : ColorState q n → ℂ) : ℂ :=
  (1 / (q : ℂ) ^ n) * ∑ α : ColorState q n, starRingEnd ℂ (f α) * h α

/-- Definitional expansion of `complexInner`. -/
theorem complexInner_def {q n : ℕ} [NeZero q] (f h : ColorState q n → ℂ) :
    complexInner f h = (1 / (q : ℂ) ^ n) * ∑ α : ColorState q n, starRingEnd ℂ (f α) * h α := by
  rfl

/-- Conjugate symmetry of the normalized Hermitian inner product:
$\langle h \mid f \rangle = \langle f \mid h \rangle^*$. -/
theorem complexInner_conj_symm {q n : ℕ} [NeZero q] (f h : ColorState q n → ℂ) :
    complexInner h f = starRingEnd ℂ (complexInner f h) := by
  unfold complexInner
  rw [map_mul, map_div₀, map_one, map_pow, Complex.conj_natCast, map_sum]; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- The Hermitian inner product with zero on the left vanishes. -/
@[simp] theorem complexInner_zero_left {q n : ℕ} [NeZero q] (h : ColorState q n → ℂ) :
    complexInner 0 h = 0 := by simp [complexInner]

/-- The Hermitian inner product with zero on the right vanishes. -/
@[simp] theorem complexInner_zero_right {q n : ℕ} [NeZero q] (f : ColorState q n → ℂ) :
    complexInner f 0 = 0 := by simp [complexInner]

/-- Additivity of `complexInner` in its second argument. -/
theorem complexInner_add_right {q n : ℕ} [NeZero q] (f h₁ h₂ : ColorState q n → ℂ) :
    complexInner f (h₁ + h₂) = complexInner f h₁ + complexInner f h₂ := by
  unfold complexInner; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Additivity of `complexInner` in its first argument. -/
theorem complexInner_add_left {q n : ℕ} [NeZero q] (f₁ f₂ h : ColorState q n → ℂ) :
    complexInner (f₁ + f₂) h = complexInner f₁ h + complexInner f₂ h := by
  unfold complexInner; simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring

/-- Complex linearity of `complexInner` in its second argument. -/
theorem complexInner_smul_right {q n : ℕ} [NeZero q] (c : ℂ) (f h : ColorState q n → ℂ) :
    complexInner f (c • h) = c * complexInner f h := by
  unfold complexInner; simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Conjugate-linearity of `complexInner` in its first argument. -/
theorem complexInner_smul_left {q n : ℕ} [NeZero q] (c : ℂ) (f h : ColorState q n → ℂ) :
    complexInner (c • f) h = starRingEnd ℂ c * complexInner f h := by
  unfold complexInner; simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← mul_assoc, mul_comm (starRingEnd ℂ c), mul_assoc]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `complexInner` over finite sums in its second argument. -/
theorem complexInner_sum_right {q n : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (f : ColorState q n → ℂ) (H : ι → ColorState q n → ℂ) :
    complexInner f (fun α ↦ ∑ i ∈ s, H i α) = ∑ i ∈ s, complexInner f (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => change complexInner f 0 = 0; exact complexInner_zero_right f
  | @insert i s hi ih =>
    have hfun : (fun α ↦ ∑ j ∈ insert i s, H j α) = H i + (fun α ↦ ∑ j ∈ s, H j α) := by
      ext α; simp [Finset.sum_insert hi]
    rw [hfun, complexInner_add_right, ih, Finset.sum_insert hi]

/-- Conjugate-linearity of `complexInner` over finite sums in its first argument. -/
theorem complexInner_sum_left {q n : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (F : ι → ColorState q n → ℂ) (h : ColorState q n → ℂ) :
    complexInner (fun α ↦ ∑ i ∈ s, F i α) h = ∑ i ∈ s, complexInner (F i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => change complexInner 0 h = 0; exact complexInner_zero_left h
  | @insert i s hi ih =>
    have hfun : (fun α ↦ ∑ j ∈ insert i s, F j α) = F i + (fun α ↦ ∑ j ∈ s, F j α) := by
      ext α; simp [Finset.sum_insert hi]
    rw [hfun, complexInner_add_left, ih, Finset.sum_insert hi]

/-- Non-negativity of the real part of the self-inner product $\langle f \mid f \rangle$. -/
theorem complexInner_self_re_nonneg {q n : ℕ} [NeZero q] (f : ColorState q n → ℂ) :
    0 ≤ (complexInner f f).re := by
  unfold complexInner
  have hcast : (1 / (q : ℂ) ^ n) = ((1 / (q : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (by positivity) ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun α _ ↦ ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Orthonormality of complex spin operators with respect to `complexInner`:
$\langle \phi^{\boldsymbol{\mu}} \mid \phi^{\boldsymbol{\nu}} \rangle =
\delta_{\boldsymbol{\mu}, \boldsymbol{\nu}}$. -/
theorem complexInner_spinOp {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n) :
    complexInner (spinOp μ) (spinOp ν) = if μ = ν then 1 else 0 := by
  unfold complexInner
  have hsum :
      (∑ α : ColorState q n, starRingEnd ℂ (spinOp μ α) * spinOp ν α) =
        ∑ α : ColorState q n, spinOp (ν - μ) α :=
    Finset.sum_congr rfl fun α _ ↦ by rw [spinOp_sub, mul_comm]
  rw [hsum, sum_spinOp (ν - μ)]
  have hiff : ν - μ = 0 ↔ μ = ν := by rw [sub_eq_zero, eq_comm]
  by_cases h : μ = ν
  · subst h; simp only [sub_self, ↓reduceIte]
    exact one_div_mul_cancel (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  · have hsub : ν - μ ≠ 0 := fun h0 ↦ h (hiff.mp h0)
    simp [hsub, h]

/-- The family of complex spin operators $\{\phi^{\boldsymbol{\mu}}\}_{\boldsymbol{\mu} \in
(\mathbb{Z}/q\mathbb{Z})^n}$ is linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_spinOp {q n : ℕ} [NeZero q] :
    LinearIndependent ℂ (fun μ : InteractionVec q n ↦ spinOp μ) := by
  rw [Fintype.linearIndependent_iff]; intro g hg μ
  have h0 : complexInner (spinOp μ) (∑ ν : InteractionVec q n, g ν • spinOp ν) = 0 := by
    rw [hg, complexInner_zero_right]
  have heval :
      (∑ ν : InteractionVec q n, g ν • spinOp ν) =
        fun α ↦ ∑ ν : InteractionVec q n, (g ν • spinOp ν) α := by ext α; simp
  rw [heval, complexInner_sum_right] at h0
  have hsimp : (∑ ν : InteractionVec q n, complexInner (spinOp μ) (g ν • spinOp ν)) = g μ := by
    simp_rw [complexInner_smul_right, complexInner_spinOp]; simp
  rwa [hsimp] at h0

/-! ### Section 2.3.1 (Property 4): Completeness property of $\Omega$ in dual state variables -/

/-- The dual state evaluation function $\phi_{\boldsymbol{\alpha}}(\boldsymbol{\mu}) =
\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) =
\exp\left(\frac{2\pi i}{q}\boldsymbol{\alpha}\cdot\boldsymbol{\mu}\right)$ on interaction space. -/
noncomputable def dualSpinOp {q n : ℕ} (α : ColorState q n) (μ : InteractionVec q n) : ℂ :=
  spinOp μ α

/-- Definitional expansion of `dualSpinOp`. -/
theorem dualSpinOp_def {q n : ℕ} (α : ColorState q n) (μ : InteractionVec q n) :
    dualSpinOp α μ = spinOp μ α := by rfl

/-- By the symmetry $\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) =
\phi^{\boldsymbol{\alpha}}(\boldsymbol{\mu})$, the dual state function $\phi_{\boldsymbol{\alpha}}$
coincides with the spin operator indexed by $\boldsymbol{\alpha}$. -/
theorem dualSpinOp_eq_spinOp {q n : ℕ} (α : ColorState q n) :
    dualSpinOp α = spinOp α := by ext μ; rw [dualSpinOp_def, spinOp_comm]

/-- Completeness relation of $\Omega$ over interaction vectors:
$\frac{1}{q^n} \sum_{\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n}
\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})\,\phi^{-\boldsymbol{\mu}}(\boldsymbol{\alpha}') =
\delta_{\boldsymbol{\alpha}, \boldsymbol{\alpha}'}$. -/
theorem sum_spinOp_mul_neg {q n : ℕ} [NeZero q] (α α' : ColorState q n) :
    (1 / (q : ℂ) ^ n) * (∑ μ : InteractionVec q n, spinOp μ α * spinOp (-μ) α') =
      if α = α' then 1 else 0 := by
  have hterm :
      (∑ μ : InteractionVec q n, spinOp μ α * spinOp (-μ) α') =
        ∑ μ : InteractionVec q n, starRingEnd ℂ (spinOp α' μ) * spinOp α μ :=
    Finset.sum_congr rfl fun μ _ ↦ by rw [spinOp_neg_eq_conj, spinOp_comm μ α, spinOp_comm μ α',
      mul_comm]
  rw [hterm]
  change complexInner (spinOp α') (spinOp α) = if α = α' then 1 else 0
  rw [complexInner_spinOp]
  by_cases h : α = α'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Completeness property of $\Omega$ written in Hermitian inner-product form:
$\langle \phi_{\boldsymbol{\alpha}'} \mid \phi_{\boldsymbol{\alpha}} \rangle =
\delta_{\boldsymbol{\alpha}, \boldsymbol{\alpha}'}$. -/
theorem complexInner_dualSpinOp {q n : ℕ} [NeZero q] (α α' : ColorState q n) :
    complexInner (dualSpinOp α') (dualSpinOp α) = if α = α' then 1 else 0 := by
  rw [dualSpinOp_eq_spinOp, dualSpinOp_eq_spinOp, complexInner_spinOp]
  by_cases h : α = α'
  · subst h; simp
  · simp [h, Ne.symm h]

/-! ### Section 2.3.1 (Theorem 1), Section 2.3.2 (Property 5) & Appendix A.4: Complex Fourier -/

/-- The spatial discrete Fourier transform $\mathcal{F}[f](\boldsymbol{\mu}) =
\langle \phi^{\boldsymbol{\mu}} \mid f \rangle =
\frac{1}{q^n} \sum_{\boldsymbol{\alpha}} f(\boldsymbol{\alpha})\,[\phi^{\boldsymbol{\mu}}
(\boldsymbol{\alpha})]^*$ of a complex function on $(\mathbb{Z}/q\mathbb{Z})^n$. -/
noncomputable def discreteFourierTransform {q n : ℕ} [NeZero q] (f : ColorState q n → ℂ)
    (μ : InteractionVec q n) : ℂ := complexInner (spinOp μ) f

/-- Definitional expansion of `discreteFourierTransform`. -/
theorem discreteFourierTransform_def {q n : ℕ} [NeZero q] (f : ColorState q n → ℂ)
    (μ : InteractionVec q n) : discreteFourierTransform f μ = complexInner (spinOp μ) f := by rfl

/-- The spatial inverse discrete Fourier transform $\mathcal{F}^{-1}[G](\boldsymbol{\alpha}) =
\sum_{\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n}
G(\boldsymbol{\mu})\,\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$. -/
noncomputable def inverseFourierTransform {q n : ℕ} [NeZero q] (G : InteractionVec q n → ℂ)
    (α : ColorState q n) : ℂ := ∑ μ : InteractionVec q n, G μ * spinOp μ α

/-- Definitional expansion of `inverseFourierTransform`. -/
theorem inverseFourierTransform_def {q n : ℕ} [NeZero q] (G : InteractionVec q n → ℂ)
    (α : ColorState q n) :
    inverseFourierTransform G α = ∑ μ : InteractionVec q n, G μ * spinOp μ α := by rfl

/-- Explicit sum representation of the discrete Fourier transform:
$\mathcal{F}[f](\boldsymbol{\mu}) = \frac{1}{q^n} \sum_{\boldsymbol{\alpha}}
f(\boldsymbol{\alpha})\,\phi^{-\boldsymbol{\mu}}(\boldsymbol{\alpha})$. -/
theorem discreteFourierTransform_eq_sum {q n : ℕ} [NeZero q] (f : ColorState q n → ℂ)
    (μ : InteractionVec q n) :
    discreteFourierTransform f μ =
      (1 / (q : ℂ) ^ n) * ∑ α : ColorState q n, f α * spinOp (-μ) α := by
  unfold discreteFourierTransform complexInner; congr 1
  exact Finset.sum_congr rfl fun α _ ↦ by rw [spinOp_neg_eq_conj, mul_comm]

/-- Fourier inversion identity on state space: for any $f : (\mathbb{Z}/q\mathbb{Z})^n \to
\mathbb{C}$, $\mathcal{F}^{-1}[\mathcal{F}[f]](\boldsymbol{\alpha}) = f(\boldsymbol{\alpha})$. -/
@[simp] theorem inverseFourierTransform_discreteFourierTransform {q n : ℕ} [NeZero q]
    (f : ColorState q n → ℂ) (α : ColorState q n) :
    inverseFourierTransform (discreteFourierTransform f) α = f α := by
  unfold inverseFourierTransform; simp_rw [discreteFourierTransform_eq_sum]
  have hpull :
      (∑ μ : InteractionVec q n,
        ((1 / (q : ℂ) ^ n) * ∑ α' : ColorState q n, f α' * spinOp (-μ) α') * spinOp μ α) =
        ∑ α' : ColorState q n,
          f α' * ((1 / (q : ℂ) ^ n) * ∑ μ : InteractionVec q n, spinOp μ α * spinOp (-μ) α') := by
    simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull]; simp_rw [sum_spinOp_mul_neg α]; simp

/-- Fourier inversion identity on interaction space: for any $G : (\mathbb{Z}/q\mathbb{Z})^n \to
\mathbb{C}$, $\mathcal{F}[\mathcal{F}^{-1}[G]](\boldsymbol{\mu}) = G(\boldsymbol{\mu})$. -/
@[simp] theorem discreteFourierTransform_inverseFourierTransform {q n : ℕ} [NeZero q]
    (G : InteractionVec q n → ℂ) (μ : InteractionVec q n) :
    discreteFourierTransform (inverseFourierTransform G) μ = G μ := by
  unfold discreteFourierTransform inverseFourierTransform; rw [complexInner_sum_right]
  have hterm :
      (∑ x : InteractionVec q n, complexInner (spinOp μ) (fun α ↦ G x * spinOp x α)) =
        ∑ x : InteractionVec q n, G x * complexInner (spinOp μ) (spinOp x) :=
    Finset.sum_congr rfl fun x _ ↦ complexInner_smul_right (G x) (spinOp μ) (spinOp x)
  rw [hterm]; simp_rw [complexInner_spinOp]; simp

/-- Uniqueness of complex Fourier coefficients: if
$f(\boldsymbol{\alpha}) = \sum_{\boldsymbol{\mu}} g_{\boldsymbol{\mu}}
\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$ for all $\boldsymbol{\alpha}$, then
$g_{\boldsymbol{\mu}} = \mathcal{F}[f](\boldsymbol{\mu}) =
\langle \phi^{\boldsymbol{\mu}} \mid f \rangle$. -/
theorem fourier_coefficients_unique {q n : ℕ} [NeZero q] {f : ColorState q n → ℂ}
    {g : InteractionVec q n → ℂ}
    (h : ∀ α, f α = ∑ μ : InteractionVec q n, g μ * spinOp μ α)
    (μ : InteractionVec q n) : g μ = discreteFourierTransform f μ := by
  have hf : f = inverseFourierTransform g := funext h
  rw [hf, discreteFourierTransform_inverseFourierTransform]

/-- The $\mathbb{C}$-linear equivalence between state-space functions and Fourier coefficient
functions defined by the discrete Fourier transform. -/
noncomputable def fourierLinearEquiv {q n : ℕ} [NeZero q] :
    (ColorState q n → ℂ) ≃ₗ[ℂ] (InteractionVec q n → ℂ) where
  toFun := discreteFourierTransform
  map_add' f₁ f₂ := by ext μ; exact complexInner_add_right (spinOp μ) f₁ f₂
  map_smul' c f := by ext μ; exact complexInner_smul_right c (spinOp μ) f
  invFun := inverseFourierTransform
  left_inv f := funext (inverseFourierTransform_discreteFourierTransform f)
  right_inv G := funext (discreteFourierTransform_inverseFourierTransform G)

/-- Forward evaluation of `fourierLinearEquiv` is `discreteFourierTransform`. -/
@[simp] theorem fourierLinearEquiv_apply {q n : ℕ} [NeZero q] (f : ColorState q n → ℂ) :
    fourierLinearEquiv f = discreteFourierTransform f := by rfl

/-- Inverse evaluation of `fourierLinearEquiv` is `inverseFourierTransform`. -/
@[simp] theorem fourierLinearEquiv_symm_apply {q n : ℕ} [NeZero q]
    (G : InteractionVec q n → ℂ) :
    fourierLinearEquiv.symm G = inverseFourierTransform G := by rfl

/-- The complex Fourier basis $\Omega = \{\phi^{\boldsymbol{\mu}}\}_{\boldsymbol{\mu} \in
(\mathbb{Z}/q\mathbb{Z})^n}$ of the vector space $\mathbb{C}[(\mathbb{Z}/q\mathbb{Z})^n]$. -/
noncomputable def spinOpBasis {q n : ℕ} [NeZero q] :
    Module.Basis (InteractionVec q n) ℂ (ColorState q n → ℂ) :=
  Module.Basis.ofEquivFun fourierLinearEquiv

/-- The $\boldsymbol{\mu}$-th basis vector of `spinOpBasis` is `spinOp μ`. -/
@[simp] theorem spinOpBasis_apply {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    spinOpBasis μ = spinOp μ := by
  classical
  have hcoe := congrFun (Module.Basis.coe_ofEquivFun (fourierLinearEquiv (q := q) (n := n))) μ
  change spinOpBasis μ = fourierLinearEquiv.symm (Pi.single μ 1) at hcoe
  rw [hcoe, fourierLinearEquiv_symm_apply]; ext α; unfold inverseFourierTransform
  rw [Finset.sum_eq_single μ (fun ν _ hνμ ↦ by simp [Pi.single_eq_of_ne hνμ])
    (fun hμ ↦ absurd (Finset.mem_univ μ) hμ)]
  simp

/-- The coordinates of a function $f$ in `spinOpBasis` are given by `discreteFourierTransform f`. -/
@[simp] theorem spinOpBasis_repr_apply {q n : ℕ} [NeZero q] (f : ColorState q n → ℂ)
    (μ : InteractionVec q n) : spinOpBasis.repr f μ = discreteFourierTransform f μ := by rfl

/-- For any real-valued function $F : (\mathbb{Z}/q\mathbb{Z})^n \to \mathbb{R}$, its discrete
Fourier transform satisfies the conjugate symmetry
$\mathcal{F}[F](-\boldsymbol{\mu}) = (\mathcal{F}[F](\boldsymbol{\mu}))^*$. -/
theorem discreteFourierTransform_ofReal_neg {q n : ℕ} [NeZero q] (F : ColorState q n → ℝ)
    (μ : InteractionVec q n) :
    discreteFourierTransform (fun α ↦ (F α : ℂ)) (-μ) =
      starRingEnd ℂ (discreteFourierTransform (fun α ↦ (F α : ℂ)) μ) := by
  rw [discreteFourierTransform_eq_sum, discreteFourierTransform_eq_sum, neg_neg, map_mul,
    map_div₀, map_one, map_pow, Complex.conj_natCast, map_sum]; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← spinOp_neg_eq_conj, neg_neg]

/-- The complex Fourier coefficients $g_{\boldsymbol{\mu}} = \mathcal{F}[\log P](\boldsymbol{\mu}) =
\langle \phi^{\boldsymbol{\mu}} \mid \log P \rangle$ of the log-probability of a state distribution
$P : (\mathbb{Z}/q\mathbb{Z})^n \to \mathbb{R}$. -/
noncomputable def logProbFourierCoeff {q n : ℕ} [NeZero q] (P : ColorState q n → ℝ)
    (μ : InteractionVec q n) : ℂ :=
  discreteFourierTransform (fun α ↦ (Real.log (P α) : ℂ)) μ

/-- Definitional expansion of `logProbFourierCoeff`. -/
theorem logProbFourierCoeff_def {q n : ℕ} [NeZero q] (P : ColorState q n → ℝ)
    (μ : InteractionVec q n) :
    logProbFourierCoeff P μ = discreteFourierTransform (fun α ↦ (Real.log (P α) : ℂ)) μ := by rfl

/-- Fourier decomposition of the log-probability over the complex spin-operator basis $\Omega$:
$\log P(\boldsymbol{\alpha}) = \sum_{\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n}
g_{\boldsymbol{\mu}}\,\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$. -/
theorem logProb_complex_fourier_expansion {q n : ℕ} [NeZero q] (P : ColorState q n → ℝ)
    (α : ColorState q n) :
    (Real.log (P α) : ℂ) = ∑ μ : InteractionVec q n, logProbFourierCoeff P μ * spinOp μ α := by
  change (Real.log (P α) : ℂ) =
    inverseFourierTransform (discreteFourierTransform (fun β ↦ (Real.log (P β) : ℂ))) α
  exact (inverseFourierTransform_discreteFourierTransform
    (fun β ↦ (Real.log (P β) : ℂ)) α).symm

/-- The Fourier coefficients $g_{\boldsymbol{\mu}} = \mathcal{F}[\log P](\boldsymbol{\mu})$ of any
real distribution $P$ satisfy the conjugate symmetry $g_{-\boldsymbol{\mu}} =
g_{\boldsymbol{\mu}}^*$. -/
theorem fourierCoeff_logProb_conj {q n : ℕ} [NeZero q] (P : ColorState q n → ℝ)
    (μ : InteractionVec q n) :
    logProbFourierCoeff P (-μ) = starRingEnd ℂ (logProbFourierCoeff P μ) :=
  discreteFourierTransform_ofReal_neg (fun α ↦ Real.log (P α)) μ

/-- The Fourier coefficients of $\log P$ satisfy `IsConjugateParam`. -/
theorem isConjugateParam_logProbFourierCoeff {q n : ℕ} [NeZero q] (P : ColorState q n → ℝ) :
    IsConjugateParam (logProbFourierCoeff P) :=
  (IsConjugateParam_def _).mpr (fourierCoeff_logProb_conj P)

/-- The complete non-trivial interaction set $(\mathbb{Z}/q\mathbb{Z})^n \setminus
\{\boldsymbol{0}\}$ is closed under negation. -/
theorem isConjugateClosed_univ_erase_zero {q n : ℕ} [NeZero q] :
    IsConjugateClosed (Finset.univ.erase (0 : InteractionVec q n)) := by
  rw [IsConjugateClosed_def]; intro μ hμ; rw [Finset.mem_erase] at hμ ⊢
  exact ⟨neg_ne_zero.mpr hμ.1, Finset.mem_univ (-μ)⟩

/-- Real Fourier decomposition of $\log P(\boldsymbol{\alpha})$ into the zero-mode coefficient and
the real energy over $(\mathbb{Z}/q\mathbb{Z})^n \setminus \{\boldsymbol{0}\}$. -/
theorem logProb_eq_zero_mode_add_realEnergy {q n : ℕ} [NeZero q] (P : ColorState q n → ℝ)
    (α : ColorState q n) :
    Real.log (P α) =
      (logProbFourierCoeff P 0).re +
        realEnergy (Finset.univ.erase 0) (logProbFourierCoeff P) α := by
  have hC := logProb_complex_fourier_expansion P α
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : InteractionVec q n)),
    spinOp_zero, mul_one] at hC
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  rw [hre, realEnergy_def, complexEnergy_def]

/-- For a strictly positive normalized probability distribution $P$, the zero-mode Fourier
coefficient $g_{\boldsymbol{0}} = \mathcal{F}[\log P](\boldsymbol{0})$ is fixed by normalization to
$-\log Z(\boldsymbol{g})$. -/
theorem fourierCoeff_logProb_zero_eq_neg_log_partitionFunction {q n : ℕ} [NeZero q]
    (P : ColorState q n → ℝ) (hP_pos : ∀ α, 0 < P α)
    (hP_sum : ∑ α : ColorState q n, P α = 1) :
    (logProbFourierCoeff P 0).re =
      -Real.log (realPartitionFunction (Finset.univ.erase 0) (logProbFourierCoeff P)) ∧
    logProbFourierCoeff P 0 =
      (-Real.log (realPartitionFunction (Finset.univ.erase 0) (logProbFourierCoeff P)) : ℂ) := by
  have hexp : ∀ α : ColorState q n, P α = Real.exp ((logProbFourierCoeff P 0).re) *
      Real.exp (realEnergy (Finset.univ.erase 0) (logProbFourierCoeff P) α) := fun α ↦ by
    rw [← Real.exp_add, ← logProb_eq_zero_mode_add_realEnergy P α, Real.exp_log (hP_pos α)]
  have hsum_eq : 1 = Real.exp ((logProbFourierCoeff P 0).re) *
      realPartitionFunction (Finset.univ.erase 0) (logProbFourierCoeff P) := by
    rw [← hP_sum]; conv_lhs => arg 2; ext α; rw [hexp α]
    rw [← Finset.mul_sum, realPartitionFunction_def]
  have hexp_eq : Real.exp ((logProbFourierCoeff P 0).re) =
      (realPartitionFunction (Finset.univ.erase 0) (logProbFourierCoeff P))⁻¹ :=
    eq_inv_of_mul_eq_one_left hsum_eq.symm
  have hre : (logProbFourierCoeff P 0).re =
      -Real.log (realPartitionFunction (Finset.univ.erase 0) (logProbFourierCoeff P)) := by
    have hlog := congrArg Real.log hexp_eq
    rwa [Real.log_exp, Real.log_inv] at hlog
  refine ⟨hre, ?_⟩
  have him : (logProbFourierCoeff P 0).im = 0 := by
    have hconj := fourierCoeff_logProb_conj P 0
    rw [neg_zero] at hconj; exact Complex.conj_eq_iff_im.mp hconj.symm
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- Every strictly positive normalized probability distribution $P$ on $(\mathbb{Z}/q\mathbb{Z})^n$
is the state probability distribution of the complete $q$-state spin model with parameters
$g_{\boldsymbol{\mu}} = \mathcal{F}[\log P](\boldsymbol{\mu})$. -/
theorem eq_realSpinModelProb_of_logProbFourierCoeff {q n : ℕ} [NeZero q]
    (P : ColorState q n → ℝ) (hP_pos : ∀ α, 0 < P α)
    (hP_sum : ∑ α : ColorState q n, P α = 1) (α : ColorState q n) :
    P α = realSpinModelProb (Finset.univ.erase 0) (logProbFourierCoeff P) α := by
  have h0 := (fourierCoeff_logProb_zero_eq_neg_log_partitionFunction P hP_pos hP_sum).1
  have hZpos : 0 < realPartitionFunction (Finset.univ.erase 0) (logProbFourierCoeff P) :=
    realPartitionFunction_pos (Finset.univ.erase 0) (logProbFourierCoeff P)
  have hlog : Real.log (P α) = realEnergy (Finset.univ.erase 0) (logProbFourierCoeff P) α -
      Real.log (realPartitionFunction (Finset.univ.erase 0) (logProbFourierCoeff P)) := by
    rw [logProb_eq_zero_mode_add_realEnergy P α, h0]; ring
  rw [← Real.exp_log (hP_pos α), hlog, Real.exp_sub, Real.exp_log hZpos, realSpinModelProb_def]

/-- Inverse Fourier transform expressed in terms of the dual state evaluation function
$\phi_{\boldsymbol{\alpha}}$:
$\mathcal{F}^{-1}[G](\boldsymbol{\alpha}) = q^n\,\langle G^* \mid \phi_{\boldsymbol{\alpha}}
\rangle$. -/
theorem inverseFourierTransform_eq_complexInner_dualSpinOp {q n : ℕ} [NeZero q]
    (G : InteractionVec q n → ℂ) (α : ColorState q n) :
    inverseFourierTransform G α =
      (q : ℂ) ^ n * complexInner (fun μ ↦ starRingEnd ℂ (G μ)) (dualSpinOp α) := by
  unfold inverseFourierTransform complexInner dualSpinOp
  have hq : (q : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [← mul_assoc, mul_one_div_cancel hq, one_mul]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- The full Fourier spectrum $G(\boldsymbol{\mu})$ of a spin model $(\mathcal{M}, \boldsymbol{g})$
with $0 \notin \mathcal{M}$, given by $G(\boldsymbol{0}) = -\log Z_{\mathcal{M}}(\boldsymbol{g})$,
$G(\boldsymbol{\mu}) = g_{\boldsymbol{\mu}}$ for $\boldsymbol{\mu} \in \mathcal{M}$, and $0$
otherwise. -/
noncomputable def modelSpectrum {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (μ : InteractionVec q n) : ℂ :=
  if μ = 0 then (-Real.log (realPartitionFunction M g) : ℂ)
  else if μ ∈ M then g μ else 0

/-- Definitional expansion of `modelSpectrum`. -/
theorem modelSpectrum_def {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (μ : InteractionVec q n) :
    modelSpectrum M g μ =
      if μ = 0 then (-Real.log (realPartitionFunction M g) : ℂ)
      else if μ ∈ M then g μ else 0 := by rfl

/-- The log-probability $\log P(\boldsymbol{\alpha} \mid \mathcal{M}, \boldsymbol{g})$ of any
conjugate-symmetric spin model $(\mathcal{M}, \boldsymbol{g})$ with $\boldsymbol{0} \notin
\mathcal{M}$ is recovered by the inverse Fourier transform of `modelSpectrum M g`. -/
theorem log_realSpinModelProb_eq_inverseFourierTransform {q n : ℕ} [NeZero q]
    {M : Finset (InteractionVec q n)} (hM0 : (0 : InteractionVec q n) ∉ M)
    (hM : IsConjugateClosed M) {g : InteractionVec q n → ℂ} (hg : IsConjugateParam g)
    (α : ColorState q n) :
    (Real.log (realSpinModelProb M g α) : ℂ) =
      inverseFourierTransform (modelSpectrum M g) α := by
  have hZpos : 0 < realPartitionFunction M g := realPartitionFunction_pos M g
  rw [realSpinModelProb_def, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZpos),
    Real.log_exp]; unfold inverseFourierTransform
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : InteractionVec q n))]
  have hzero : modelSpectrum M g 0 * spinOp 0 α = (-Real.log (realPartitionFunction M g) : ℂ) := by
    simp [modelSpectrum]
  rw [hzero]
  have hrest :
      (∑ x ∈ Finset.univ.erase (0 : InteractionVec q n), modelSpectrum M g x * spinOp x α) =
        complexEnergy M g α := by
    rw [complexEnergy_def]
    have hfilter :
        (∑ x ∈ Finset.univ.erase (0 : InteractionVec q n), modelSpectrum M g x * spinOp x α) =
          ∑ x ∈ Finset.univ.erase (0 : InteractionVec q n),
            if x ∈ M then g x * spinOp x α else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      unfold modelSpectrum; simp only [hx0, ↓reduceIte]; split_ifs <;> simp
    rw [hfilter, ← Finset.sum_filter]
    have hset :
        Finset.filter (fun x ↦ x ∈ M) (Finset.univ.erase (0 : InteractionVec q n)) = M := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        and_iff_right_iff_imp]
      intro hxM rfl; exact hM0 hxM
    rw [hset]
  rw [hrest, complexEnergy_eq_ofReal_realEnergy hM hg α]; push_cast; ring

/-- Taking `logProbFourierCoeff` of the complete real spin model probability distribution
`realSpinModelProb (Finset.univ.erase 0) g` recovers every non-zero conjugate-symmetric interaction
parameter $g_{\boldsymbol{\mu}}$ ($\boldsymbol{\mu} \neq \boldsymbol{0}$). -/
theorem logProbFourierCoeff_realSpinModelProb {q n : ℕ} [NeZero q]
    {g : InteractionVec q n → ℂ} (hg : IsConjugateParam g)
    {μ : InteractionVec q n} (hμ : μ ≠ 0) :
    logProbFourierCoeff (realSpinModelProb (Finset.univ.erase 0) g) μ = g μ := by
  have hfun :
      (fun α ↦ (Real.log (realSpinModelProb (Finset.univ.erase 0) g α) : ℂ)) =
        inverseFourierTransform (modelSpectrum (Finset.univ.erase 0) g) :=
    funext (log_realSpinModelProb_eq_inverseFourierTransform (Finset.notMem_erase 0 _)
      isConjugateClosed_univ_erase_zero hg)
  rw [logProbFourierCoeff_def, hfun, discreteFourierTransform_inverseFourierTransform,
    modelSpectrum_def]
  have hmem : μ ∈ Finset.univ.erase (0 : InteractionVec q n) :=
    Finset.mem_erase.mpr ⟨hμ, Finset.mem_univ μ⟩
  simp [hμ, hmem]

/-! ### Section 2.3.1 (Theorem 2), Section 2.3.2 (Property 6) & Appendices A.3–A.4: Real Fourier -/

/-- The normalized real inner product
$\langle f \mid h \rangle = \frac{1}{q^n} \sum_{\boldsymbol{\alpha} \in (\mathbb{Z}/q\mathbb{Z})^n}
f(\boldsymbol{\alpha})\,h(\boldsymbol{\alpha})$ on the space
$\mathbb{R}[(\mathbb{Z}/q\mathbb{Z})^n]$ of real functions over $(\mathbb{Z}/q\mathbb{Z})^n$. -/
noncomputable def realInner {q n : ℕ} [NeZero q] (f h : ColorState q n → ℝ) : ℝ :=
  (1 / (q : ℝ) ^ n) * ∑ α : ColorState q n, f α * h α

/-- Definitional expansion of `realInner`. -/
theorem realInner_def {q n : ℕ} [NeZero q] (f h : ColorState q n → ℝ) :
    realInner f h = (1 / (q : ℝ) ^ n) * ∑ α : ColorState q n, f α * h α := by rfl

/-- Symmetry of the real inner product: $\langle f \mid h \rangle = \langle h \mid f \rangle$. -/
theorem realInner_comm {q n : ℕ} [NeZero q] (f h : ColorState q n → ℝ) :
    realInner f h = realInner h f := by
  unfold realInner; congr 1; exact Finset.sum_congr rfl fun α _ ↦ mul_comm (f α) (h α)

/-- The real inner product with zero on the left vanishes. -/
@[simp] theorem realInner_zero_left {q n : ℕ} [NeZero q] (h : ColorState q n → ℝ) :
    realInner 0 h = 0 := by simp [realInner]

/-- The real inner product with zero on the right vanishes. -/
@[simp] theorem realInner_zero_right {q n : ℕ} [NeZero q] (f : ColorState q n → ℝ) :
    realInner f 0 = 0 := by simp [realInner]

/-- Additivity of `realInner` in its second argument. -/
theorem realInner_add_right {q n : ℕ} [NeZero q] (f h₁ h₂ : ColorState q n → ℝ) :
    realInner f (h₁ + h₂) = realInner f h₁ + realInner f h₂ := by
  unfold realInner; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Additivity of `realInner` in its first argument. -/
theorem realInner_add_left {q n : ℕ} [NeZero q] (f₁ f₂ h : ColorState q n → ℝ) :
    realInner (f₁ + f₂) h = realInner f₁ h + realInner f₂ h := by
  unfold realInner; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

/-- Scalar linearity of `realInner` in its second argument. -/
theorem realInner_smul_right {q n : ℕ} [NeZero q] (c : ℝ) (f h : ColorState q n → ℝ) :
    realInner f (c • h) = c * realInner f h := by
  unfold realInner; simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar linearity of `realInner` in its first argument. -/
theorem realInner_smul_left {q n : ℕ} [NeZero q] (c : ℝ) (f h : ColorState q n → ℝ) :
    realInner (c • f) h = c * realInner f h := by
  rw [realInner_comm, realInner_smul_right, realInner_comm]

/-- Linearity of `realInner` over finite sums in its second argument. -/
theorem realInner_sum_right {q n : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (f : ColorState q n → ℝ) (H : ι → ColorState q n → ℝ) :
    realInner f (fun α ↦ ∑ i ∈ s, H i α) = ∑ i ∈ s, realInner f (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => change realInner f 0 = 0; exact realInner_zero_right f
  | @insert i s hi ih =>
    have hfun : (fun α ↦ ∑ j ∈ insert i s, H j α) = H i + (fun α ↦ ∑ j ∈ s, H j α) := by
      ext α; simp [Finset.sum_insert hi]
    rw [hfun, realInner_add_right, ih, Finset.sum_insert hi]

/-- Linearity of `realInner` over finite sums in its first argument. -/
theorem realInner_sum_left {q n : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (F : ι → ColorState q n → ℝ) (h : ColorState q n → ℝ) :
    realInner (fun α ↦ ∑ i ∈ s, F i α) h = ∑ i ∈ s, realInner (F i) h := by
  rw [realInner_comm, realInner_sum_right]
  exact Finset.sum_congr rfl fun i _ ↦ realInner_comm h (F i)

/-- Non-negativity of the self-inner product $\langle f \mid f \rangle \ge 0$. -/
theorem realInner_self_nonneg {q n : ℕ} [NeZero q] (f : ColorState q n → ℝ) :
    0 ≤ realInner f f := by
  unfold realInner
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun α _ ↦ mul_self_nonneg (f α))

/-- Compatibility between `complexInner` and `realInner` on real-valued functions. -/
theorem complexInner_ofReal {q n : ℕ} [NeZero q] (f h : ColorState q n → ℝ) :
    complexInner (fun α ↦ (f α : ℂ)) (fun α ↦ (h α : ℂ)) = (realInner f h : ℂ) := by
  unfold complexInner realInner; push_cast; simp only [Complex.conj_ofReal]

/-- Product-to-sum identity for cosine and sine spin operators:
$\varphi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})\,\psi^{\boldsymbol{\nu}}(\boldsymbol{\alpha}) =
\frac{1}{2}(\psi^{\boldsymbol{\mu}+\boldsymbol{\nu}}(\boldsymbol{\alpha}) -
\psi^{\boldsymbol{\mu}-\boldsymbol{\nu}}(\boldsymbol{\alpha}))$. -/
theorem realSpinOpCos_mul_realSpinOpSin {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n)
    (α : ColorState q n) :
    realSpinOpCos μ α * realSpinOpSin ν α =
      (realSpinOpSin (μ + ν) α - realSpinOpSin (μ - ν) α) / 2 := by
  have h1 := congrArg Complex.im (spinOp_add μ ν α)
  have h2 := congrArg Complex.im (spinOp_sub μ ν α)
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, ← realSpinOpCos_def,
    ← realSpinOpSin_def] at h1 h2
  linarith

/-- Product-to-sum identity for two cosine spin operators:
$\varphi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})\,\varphi^{\boldsymbol{\nu}}(\boldsymbol{\alpha}) =
\frac{1}{2}(\varphi^{\boldsymbol{\mu}-\boldsymbol{\nu}}(\boldsymbol{\alpha}) +
\varphi^{\boldsymbol{\mu}+\boldsymbol{\nu}}(\boldsymbol{\alpha}))$. -/
theorem realSpinOpCos_mul_realSpinOpCos {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n)
    (α : ColorState q n) :
    realSpinOpCos μ α * realSpinOpCos ν α =
      (realSpinOpCos (μ - ν) α + realSpinOpCos (μ + ν) α) / 2 := by
  have h1 := congrArg Complex.re (spinOp_add μ ν α)
  have h2 := congrArg Complex.re (spinOp_sub μ ν α)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, ← realSpinOpCos_def,
    ← realSpinOpSin_def] at h1 h2
  linarith

/-- Product-to-sum identity for two sine spin operators:
$\psi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})\,\psi^{\boldsymbol{\nu}}(\boldsymbol{\alpha}) =
\frac{1}{2}(\varphi^{\boldsymbol{\mu}-\boldsymbol{\nu}}(\boldsymbol{\alpha}) -
\varphi^{\boldsymbol{\mu}+\boldsymbol{\nu}}(\boldsymbol{\alpha}))$. -/
theorem realSpinOpSin_mul_realSpinOpSin {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n)
    (α : ColorState q n) :
    realSpinOpSin μ α * realSpinOpSin ν α =
      (realSpinOpCos (μ - ν) α - realSpinOpCos (μ + ν) α) / 2 := by
  have h1 := congrArg Complex.re (spinOp_add μ ν α)
  have h2 := congrArg Complex.re (spinOp_sub μ ν α)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, ← realSpinOpCos_def,
    ← realSpinOpSin_def] at h1 h2
  linarith

/-- Every cosine spin operator $\varphi^{\boldsymbol{\mu}}$ is orthogonal to every sine spin
operator $\psi^{\boldsymbol{\nu}}$ with respect to `realInner`. -/
theorem realInner_cos_sin {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n) :
    realInner (realSpinOpCos μ) (realSpinOpSin ν) = 0 := by
  unfold realInner
  simp_rw [realSpinOpCos_mul_realSpinOpSin, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, sum_realSpinOpSin, sub_self, zero_mul, mul_zero]

/-- Symmetry form of cosine-sine orthogonality:
$\langle \psi^{\boldsymbol{\mu}} \mid \varphi^{\boldsymbol{\nu}} \rangle = 0$. -/
theorem realInner_sin_cos {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n) :
    realInner (realSpinOpSin μ) (realSpinOpCos ν) = 0 := by
  rw [realInner_comm, realInner_cos_sin]

/-- Inner product of two cosine spin operators:
$\langle \varphi^{\boldsymbol{\mu}} \mid \varphi^{\boldsymbol{\nu}} \rangle =
\frac{\delta_{\boldsymbol{\mu}, \boldsymbol{\nu}} +
\delta_{\boldsymbol{\mu}, -\boldsymbol{\nu}}}{2}$. -/
theorem realInner_cos_cos {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n) :
    realInner (realSpinOpCos μ) (realSpinOpCos ν) =
      ((if μ = ν then (1 : ℝ) else 0) + (if μ = -ν then 1 else 0)) / 2 := by
  unfold realInner
  simp_rw [realSpinOpCos_mul_realSpinOpCos, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_add_distrib, sum_realSpinOpCos]
  have hq : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have h1 : (if μ - ν = 0 then (q : ℝ) ^ n else 0) = (q : ℝ) ^ n * if μ = ν then 1 else 0 := by
    by_cases h : μ = ν <;> simp [h, sub_eq_zero]
  have h2 : (if μ + ν = 0 then (q : ℝ) ^ n else 0) = (q : ℝ) ^ n * if μ = -ν then 1 else 0 := by
    by_cases h : μ = -ν <;> simp [h, add_eq_zero_iff_eq_neg]
  rw [h1, h2]; field_simp [hq]

/-- Inner product of two sine spin operators:
$\langle \psi^{\boldsymbol{\mu}} \mid \psi^{\boldsymbol{\nu}} \rangle =
\frac{\delta_{\boldsymbol{\mu}, \boldsymbol{\nu}} -
\delta_{\boldsymbol{\mu}, -\boldsymbol{\nu}}}{2}$. -/
theorem realInner_sin_sin {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n) :
    realInner (realSpinOpSin μ) (realSpinOpSin ν) =
      ((if μ = ν then (1 : ℝ) else 0) - (if μ = -ν then 1 else 0)) / 2 := by
  unfold realInner
  simp_rw [realSpinOpSin_mul_realSpinOpSin, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, sum_realSpinOpCos]
  have hq : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have h1 : (if μ - ν = 0 then (q : ℝ) ^ n else 0) = (q : ℝ) ^ n * if μ = ν then 1 else 0 := by
    by_cases h : μ = ν <;> simp [h, sub_eq_zero]
  have h2 : (if μ + ν = 0 then (q : ℝ) ^ n else 0) = (q : ℝ) ^ n * if μ = -ν then 1 else 0 := by
    by_cases h : μ = -ν <;> simp [h, add_eq_zero_iff_eq_neg]
  rw [h1, h2]; field_simp [hq]

/-- The cosine index set $\{\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n \mid
\boldsymbol{\mu} \le -\boldsymbol{\mu}\}$ ordered by base-$q$ representation. -/
def cosIndexSet (q n : ℕ) [NeZero q] : Finset (InteractionVec q n) :=
  Finset.univ.filter (fun μ ↦ baseQVal μ ≤ baseQVal (-μ))

/-- Definitional expansion of `cosIndexSet`. -/
theorem cosIndexSet_def (q n : ℕ) [NeZero q] :
    cosIndexSet q n = Finset.univ.filter (fun μ ↦ baseQVal μ ≤ baseQVal (-μ)) := by rfl

/-- Membership in `cosIndexSet q n` is equivalent to `baseQVal μ ≤ baseQVal (-μ)`. -/
@[simp] theorem mem_cosIndexSet {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    μ ∈ cosIndexSet q n ↔ baseQVal μ ≤ baseQVal (-μ) := by simp [cosIndexSet]

/-- The sine index set $\{\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n \mid
\boldsymbol{\mu} < -\boldsymbol{\mu}\}$ ordered by base-$q$ representation. -/
def sinIndexSet (q n : ℕ) [NeZero q] : Finset (InteractionVec q n) :=
  Finset.univ.filter (fun μ ↦ baseQVal μ < baseQVal (-μ))

/-- Definitional expansion of `sinIndexSet`. -/
theorem sinIndexSet_def (q n : ℕ) [NeZero q] :
    sinIndexSet q n = Finset.univ.filter (fun μ ↦ baseQVal μ < baseQVal (-μ)) := by rfl

/-- Membership in `sinIndexSet q n` is equivalent to `baseQVal μ < baseQVal (-μ)`. -/
@[simp] theorem mem_sinIndexSet {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    μ ∈ sinIndexSet q n ↔ baseQVal μ < baseQVal (-μ) := by simp [sinIndexSet]

/-- The zero interaction vector always belongs to `cosIndexSet q n`. -/
theorem zero_mem_cosIndexSet {q n : ℕ} [NeZero q] :
    (0 : InteractionVec q n) ∈ cosIndexSet q n := by simp

/-- Equal base-$q$ values for $\boldsymbol{\mu}$ and $-\boldsymbol{\mu}$ characterize
self-conjugate interaction vectors $\boldsymbol{\mu} = -\boldsymbol{\mu}$. -/
theorem baseQVal_eq_neg_iff {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    baseQVal μ = baseQVal (-μ) ↔ μ = -μ :=
  ⟨fun h ↦ baseQVal_injective h, fun h ↦ congrArg baseQVal h⟩

/-- The total number of real basis operators in $\Omega_R$ (cosine operators indexed by
`cosIndexSet q n` plus sine operators indexed by `sinIndexSet q n`) is $q^n$. -/
theorem card_cosIndexSet_add_card_sinIndexSet {q n : ℕ} [NeZero q] :
    (cosIndexSet q n).card + (sinIndexSet q n).card = q ^ n := by
  classical
  have hcompl : (sinIndexSet q n).card = ((cosIndexSet q n)ᶜ).card := by
    refine Finset.card_bij (fun μ _ ↦ -μ) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_
    · intro μ hμ; rw [Finset.mem_compl, mem_cosIndexSet, neg_neg, not_le]
      exact (mem_sinIndexSet μ).mp hμ
    · intro ν hν; rw [Finset.mem_compl, mem_cosIndexSet, not_le] at hν
      exact ⟨-ν, (mem_sinIndexSet (-ν)).mpr (by simpa using hν), neg_neg ν⟩
  rw [hcompl, Finset.card_add_card_compl, Fintype.card_pi, ZMod.card, Finset.prod_const,
    Finset.card_fin]

/-- Orthogonality of cosine operators restricted to `cosIndexSet q n`: distinct vectors in
`cosIndexSet q n` are orthogonal, and each vector has positive squared norm $1$ (if
$\boldsymbol{\mu} = -\boldsymbol{\mu}$) or $1/2$ (if $\boldsymbol{\mu} \neq -\boldsymbol{\mu}$). -/
theorem realInner_cos_cos_of_mem_cosIndexSet {q n : ℕ} [NeZero q] {μ ν : InteractionVec q n}
    (hμ : μ ∈ cosIndexSet q n) (hν : ν ∈ cosIndexSet q n) :
    realInner (realSpinOpCos μ) (realSpinOpCos ν) =
      if μ = ν then (if μ = -μ then 1 else 1 / 2) else 0 := by
  rw [realInner_cos_cos]
  by_cases hEq : μ = ν
  · subst hEq; simp only [↓reduceIte]; split_ifs <;> ring
  · have hNeg : μ ≠ -ν := by
      intro hneg
      have hle1 : baseQVal μ ≤ baseQVal (-μ) := (mem_cosIndexSet μ).mp hμ
      have hle2 : baseQVal ν ≤ baseQVal (-ν) := (mem_cosIndexSet ν).mp hν
      rw [hneg, neg_neg] at hle1
      exact hEq (hneg.trans (baseQVal_injective (le_antisymm hle1 hle2)))
    simp [hEq, hNeg]

/-- Orthogonality of sine operators restricted to `sinIndexSet q n`: distinct vectors in
`sinIndexSet q n` are orthogonal, and each vector has squared norm $1/2$. -/
theorem realInner_sin_sin_of_mem_sinIndexSet {q n : ℕ} [NeZero q] {μ ν : InteractionVec q n}
    (hμ : μ ∈ sinIndexSet q n) (hν : ν ∈ sinIndexSet q n) :
    realInner (realSpinOpSin μ) (realSpinOpSin ν) = if μ = ν then 1 / 2 else 0 := by
  rw [realInner_sin_sin]
  have hNeg : μ ≠ -ν := by
    intro hneg
    have hlt1 : baseQVal μ < baseQVal (-μ) := (mem_sinIndexSet μ).mp hμ
    have hlt2 : baseQVal ν < baseQVal (-ν) := (mem_sinIndexSet ν).mp hν
    rw [hneg, neg_neg] at hlt1; exact lt_asymm hlt1 hlt2
  simp only [hNeg, ↓reduceIte]; split_ifs <;> ring

/-- Real part of the complex discrete Fourier transform of a real function $F$:
$\mathrm{Re}[\mathcal{F}[F](\boldsymbol{\mu})] =
\langle \varphi^{\boldsymbol{\mu}} \mid F \rangle$. -/
theorem discreteFourierTransform_ofReal_re {q n : ℕ} [NeZero q] (F : ColorState q n → ℝ)
    (μ : InteractionVec q n) :
    (discreteFourierTransform (fun α ↦ (F α : ℂ)) μ).re = realInner (realSpinOpCos μ) F := by
  rw [discreteFourierTransform_eq_sum]
  have hcast : (1 / (q : ℂ) ^ n) = ((1 / (q : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, realInner_def]; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [spinOp_neg_eq_conj]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul,
    sub_zero, realSpinOpCos_def, mul_comm]

/-- Minus the imaginary part of the complex discrete Fourier transform of a real function $F$:
$-\mathrm{Im}[\mathcal{F}[F](\boldsymbol{\mu})] =
\langle \psi^{\boldsymbol{\mu}} \mid F \rangle$. -/
theorem neg_discreteFourierTransform_ofReal_im {q n : ℕ} [NeZero q] (F : ColorState q n → ℝ)
    (μ : InteractionVec q n) :
    -(discreteFourierTransform (fun α ↦ (F α : ℂ)) μ).im = realInner (realSpinOpSin μ) F := by
  rw [discreteFourierTransform_eq_sum]
  have hcast : (1 / (q : ℂ) ^ n) = ((1 / (q : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum, ← mul_neg, ← Finset.sum_neg_distrib, realInner_def]; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [spinOp_neg_eq_conj]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im, zero_mul,
    add_zero, realSpinOpSin_def, mul_neg, neg_neg, mul_comm]

/-- The cosine Fourier coefficient $a_{\boldsymbol{\mu}}$ of a real function
$F : (\mathbb{Z}/q\mathbb{Z})^n \to \mathbb{R}$, given by
$\langle \varphi^{\boldsymbol{\mu}} \mid F \rangle$ when $\boldsymbol{\mu} = -\boldsymbol{\mu}$
and $2\langle \varphi^{\boldsymbol{\mu}} \mid F \rangle$ otherwise. -/
noncomputable def realFourierCoeffA {q n : ℕ} [NeZero q] (F : ColorState q n → ℝ)
    (μ : InteractionVec q n) : ℝ :=
  if μ = -μ then realInner (realSpinOpCos μ) F else 2 * realInner (realSpinOpCos μ) F

/-- Definitional expansion of `realFourierCoeffA`. -/
theorem realFourierCoeffA_def {q n : ℕ} [NeZero q] (F : ColorState q n → ℝ)
    (μ : InteractionVec q n) :
    realFourierCoeffA F μ =
      if μ = -μ then realInner (realSpinOpCos μ) F else 2 * realInner (realSpinOpCos μ) F := by
  rfl

/-- The sine Fourier coefficient $b_{\boldsymbol{\mu}}$ of a real function
$F : (\mathbb{Z}/q\mathbb{Z})^n \to \mathbb{R}$, given by $0$ when
$\boldsymbol{\mu} = -\boldsymbol{\mu}$ and $2\langle \psi^{\boldsymbol{\mu}} \mid F \rangle$
otherwise. -/
noncomputable def realFourierCoeffB {q n : ℕ} [NeZero q] (F : ColorState q n → ℝ)
    (μ : InteractionVec q n) : ℝ :=
  if μ = -μ then 0 else 2 * realInner (realSpinOpSin μ) F

/-- Definitional expansion of `realFourierCoeffB`. -/
theorem realFourierCoeffB_def {q n : ℕ} [NeZero q] (F : ColorState q n → ℝ)
    (μ : InteractionVec q n) :
    realFourierCoeffB F μ =
      if μ = -μ then 0 else 2 * realInner (realSpinOpSin μ) F := by rfl

/-- The cosine Fourier coefficient $a_{\boldsymbol{\mu}}$ is even under negation:
$a_{-\boldsymbol{\mu}} = a_{\boldsymbol{\mu}}$. -/
theorem realFourierCoeffA_neg {q n : ℕ} [NeZero q] (F : ColorState q n → ℝ)
    (μ : InteractionVec q n) : realFourierCoeffA F (-μ) = realFourierCoeffA F μ := by
  unfold realFourierCoeffA
  have hcos : realSpinOpCos (-μ) = realSpinOpCos μ := funext (realSpinOpCos_neg μ)
  have hiff : -μ = - -μ ↔ μ = -μ := by rw [neg_neg, eq_comm]
  rw [hcos]; split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- The sine Fourier coefficient $b_{\boldsymbol{\mu}}$ is odd under negation:
$b_{-\boldsymbol{\mu}} = -b_{\boldsymbol{\mu}}$. -/
theorem realFourierCoeffB_neg {q n : ℕ} [NeZero q] (F : ColorState q n → ℝ)
    (μ : InteractionVec q n) : realFourierCoeffB F (-μ) = -realFourierCoeffB F μ := by
  unfold realFourierCoeffB
  have hsin : realInner (realSpinOpSin (-μ)) F = -realInner (realSpinOpSin μ) F := by
    have hneg : realSpinOpSin (-μ) = (-1 : ℝ) • realSpinOpSin μ := by
      ext α; simp [realSpinOpSin_neg]
    rw [hneg, realInner_smul_left]; ring
  have hiff : -μ = - -μ ↔ μ = -μ := by rw [neg_neg, eq_comm]
  rw [hsin]; split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring

/-- Trigonometric Fourier inversion formula for the cosine inner product: if
$F(\boldsymbol{\alpha}) = \sum_{\boldsymbol{\mu} \in \mathrm{cosIndexSet}} a_{\boldsymbol{\mu}}
\varphi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) +
\sum_{\boldsymbol{\mu} \in \mathrm{sinIndexSet}} b_{\boldsymbol{\mu}}
\psi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$ with $a_{-\boldsymbol{\mu}} = a_{\boldsymbol{\mu}}$,
then $\langle \varphi^{\boldsymbol{\nu}} \mid F \rangle = a_{\boldsymbol{\nu}}$ for
$\boldsymbol{\nu} = -\boldsymbol{\nu}$ and $a_{\boldsymbol{\nu}} / 2$ otherwise. -/
theorem realInner_cos_eq_of_trig_expansion {q n : ℕ} [NeZero q]
    {F : ColorState q n → ℝ} {a b : InteractionVec q n → ℝ}
    (ha : ∀ μ, a (-μ) = a μ)
    (hF : ∀ α, F α = (∑ μ ∈ cosIndexSet q n, a μ * realSpinOpCos μ α) +
      (∑ μ ∈ sinIndexSet q n, b μ * realSpinOpSin μ α))
    (ν : InteractionVec q n) :
    realInner (realSpinOpCos ν) F = if ν = -ν then a ν else a ν / 2 := by
  have hF_fun :
      F = (fun α ↦ ∑ μ ∈ cosIndexSet q n, a μ * realSpinOpCos μ α) +
        (fun α ↦ ∑ μ ∈ sinIndexSet q n, b μ * realSpinOpSin μ α) := funext hF
  rw [hF_fun, realInner_add_right, realInner_sum_right, realInner_sum_right]
  have hsin_zero :
      (∑ i ∈ sinIndexSet q n, realInner (realSpinOpCos ν) (fun α ↦ b i * realSpinOpSin i α)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [show (fun α ↦ b i * realSpinOpSin i α) = b i • realSpinOpSin i from rfl,
        realInner_smul_right, realInner_cos_sin, mul_zero]
  rw [hsin_zero, add_zero]
  have hcos_terms :
      (∑ i ∈ cosIndexSet q n, realInner (realSpinOpCos ν) (fun α ↦ a i * realSpinOpCos i α)) =
        ∑ i ∈ cosIndexSet q n,
          a i * (((if ν = i then (1 : ℝ) else 0) + (if ν = -i then 1 else 0)) / 2) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show (fun α ↦ a i * realSpinOpCos i α) = a i • realSpinOpCos i from rfl,
        realInner_smul_right, realInner_cos_cos]
  rw [hcos_terms]
  by_cases hν : ν ∈ cosIndexSet q n
  · rw [Finset.sum_eq_single ν]
    · simp only [↓reduceIte]; split_ifs <;> ring
    · intro i hi hiν
      have hneg : ν ≠ -i := by
        intro hni
        have h1 : baseQVal ν ≤ baseQVal (-ν) := (mem_cosIndexSet ν).mp hν
        have h2 : baseQVal i ≤ baseQVal (-i) := (mem_cosIndexSet i).mp hi
        rw [hni, neg_neg] at h1
        exact hiν (hni.trans (baseQVal_injective (le_antisymm h1 h2))).symm
      simp [Ne.symm hiν, hneg]
    · intro hnot; exact absurd hν hnot
  · have hneg_mem : -ν ∈ cosIndexSet q n := by
      rw [mem_cosIndexSet] at hν ⊢; rw [neg_neg]; omega
    have hnot_self : ν ≠ -ν := fun hself ↦ hν (hself ▸ hneg_mem)
    rw [Finset.sum_eq_single (-ν)]
    · rw [ha ν]; simp only [hnot_self, neg_neg, ↓reduceIte]; ring
    · intro i hi hi_neg
      have hne1 : ν ≠ i := fun hvi ↦ hν (hvi ▸ hi)
      have hne2 : ν ≠ -i := fun hvi ↦ hi_neg (by rw [hvi, neg_neg])
      simp [hne1, hne2]
    · intro hnot; exact absurd hneg_mem hnot

/-- Trigonometric Fourier inversion formula for the sine inner product: if
$F(\boldsymbol{\alpha}) = \sum_{\boldsymbol{\mu} \in \mathrm{cosIndexSet}} a_{\boldsymbol{\mu}}
\varphi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) +
\sum_{\boldsymbol{\mu} \in \mathrm{sinIndexSet}} b_{\boldsymbol{\mu}}
\psi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$ with $b_{-\boldsymbol{\mu}} = -b_{\boldsymbol{\mu}}$
and $b_{\boldsymbol{\mu}} = 0$ for $\boldsymbol{\mu} = -\boldsymbol{\mu}$, then
$\langle \psi^{\boldsymbol{\nu}} \mid F \rangle = 0$ for $\boldsymbol{\nu} = -\boldsymbol{\nu}$
and $b_{\boldsymbol{\nu}} / 2$ otherwise. -/
theorem realInner_sin_eq_of_trig_expansion {q n : ℕ} [NeZero q]
    {F : ColorState q n → ℝ} {a b : InteractionVec q n → ℝ}
    (hb : ∀ μ, b (-μ) = -b μ)
    (hF : ∀ α, F α = (∑ μ ∈ cosIndexSet q n, a μ * realSpinOpCos μ α) +
      (∑ μ ∈ sinIndexSet q n, b μ * realSpinOpSin μ α))
    (ν : InteractionVec q n) :
    realInner (realSpinOpSin ν) F = if ν = -ν then 0 else b ν / 2 := by
  have hF_fun :
      F = (fun α ↦ ∑ μ ∈ cosIndexSet q n, a μ * realSpinOpCos μ α) +
        (fun α ↦ ∑ μ ∈ sinIndexSet q n, b μ * realSpinOpSin μ α) := funext hF
  rw [hF_fun, realInner_add_right, realInner_sum_right, realInner_sum_right]
  have hcos_zero :
      (∑ i ∈ cosIndexSet q n, realInner (realSpinOpSin ν) (fun α ↦ a i * realSpinOpCos i α)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [show (fun α ↦ a i * realSpinOpCos i α) = a i • realSpinOpCos i from rfl,
        realInner_smul_right, realInner_sin_cos, mul_zero]
  rw [hcos_zero, zero_add]
  have hsin_terms :
      (∑ i ∈ sinIndexSet q n, realInner (realSpinOpSin ν) (fun α ↦ b i * realSpinOpSin i α)) =
        ∑ i ∈ sinIndexSet q n,
          b i * (((if ν = i then (1 : ℝ) else 0) - (if ν = -i then 1 else 0)) / 2) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show (fun α ↦ b i * realSpinOpSin i α) = b i • realSpinOpSin i from rfl,
        realInner_smul_right, realInner_sin_sin]
  rw [hsin_terms]
  split_ifs with hself
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : baseQVal i < baseQVal (-i) := (mem_sinIndexSet i).mp hi
    have hne1 : ν ≠ i := fun hvi ↦ (ne_of_lt hlt) (congrArg baseQVal (hvi ▸ hself))
    have hne2 : ν ≠ -i := by
      intro hvi
      have hself_i : i = -i := by rw [show i = -ν by rw [hvi, neg_neg], neg_neg, ← hself]
      exact (ne_of_lt hlt) (congrArg baseQVal hself_i)
    simp [hne1, hne2]
  · have hval_ne : baseQVal ν ≠ baseQVal (-ν) := fun h ↦ hself (baseQVal_injective h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hν_mem : ν ∈ sinIndexSet q n := (mem_sinIndexSet ν).mpr hlt
      rw [Finset.sum_eq_single ν]
      · simp only [↓reduceIte, hself]; ring
      · intro i hi hiν
        have hneg : ν ≠ -i := by
          intro hni
          have h2 : baseQVal i < baseQVal (-i) := (mem_sinIndexSet i).mp hi
          rw [hni, neg_neg] at hlt; exact lt_asymm hlt h2
        simp [Ne.symm hiν, hneg]
      · intro hnot; exact absurd hν_mem hnot
    · have hneg_mem : -ν ∈ sinIndexSet q n := by rw [mem_sinIndexSet, neg_neg]; exact hgt
      rw [Finset.sum_eq_single (-ν)]
      · simp only [hself, ↓reduceIte, neg_neg, zero_sub, hb ν]; ring
      · intro i hi hi_neg
        have hne1 : ν ≠ i := fun hvi ↦ lt_asymm ((mem_sinIndexSet ν).mp (hvi ▸ hi)) hgt
        have hne2 : ν ≠ -i := fun hvi ↦ hi_neg (by rw [hvi, neg_neg])
        simp [hne1, hne2]
      · intro hnot; exact absurd hneg_mem hnot

/-- Uniqueness of real trigonometric Fourier coefficients on `cosIndexSet q n` and
`sinIndexSet q n`. -/
theorem real_trig_fourier_coefficients_unique {q n : ℕ} [NeZero q]
    {F : ColorState q n → ℝ} {a b : InteractionVec q n → ℝ}
    (hF : ∀ α, F α = (∑ μ ∈ cosIndexSet q n, a μ * realSpinOpCos μ α) +
      (∑ μ ∈ sinIndexSet q n, b μ * realSpinOpSin μ α)) :
    (∀ μ ∈ cosIndexSet q n, a μ = realFourierCoeffA F μ) ∧
      (∀ μ ∈ sinIndexSet q n, b μ = realFourierCoeffB F μ) := by
  have hF_fun :
      F = (fun α ↦ ∑ μ ∈ cosIndexSet q n, a μ * realSpinOpCos μ α) +
        (fun α ↦ ∑ μ ∈ sinIndexSet q n, b μ * realSpinOpSin μ α) := funext hF
  refine ⟨fun ν hν ↦ ?_, fun ν hν ↦ ?_⟩
  · have hinner : realInner (realSpinOpCos ν) F = if ν = -ν then a ν else a ν / 2 := by
      rw [hF_fun, realInner_add_right, realInner_sum_right, realInner_sum_right]
      have hsin_zero :
          (∑ i ∈ sinIndexSet q n,
            realInner (realSpinOpCos ν) (fun α ↦ b i * realSpinOpSin i α)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [show (fun α ↦ b i * realSpinOpSin i α) = b i • realSpinOpSin i from rfl,
            realInner_smul_right, realInner_cos_sin, mul_zero]
      rw [hsin_zero, add_zero]
      have hcos_terms :
          (∑ i ∈ cosIndexSet q n,
            realInner (realSpinOpCos ν) (fun α ↦ a i * realSpinOpCos i α)) =
            ∑ i ∈ cosIndexSet q n,
              a i * (if ν = i then (if ν = -ν then 1 else 1 / 2) else 0) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [show (fun α ↦ a i * realSpinOpCos i α) = a i • realSpinOpCos i from rfl,
            realInner_smul_right, realInner_cos_cos_of_mem_cosIndexSet hν hi]
      rw [hcos_terms, Finset.sum_eq_single ν]
      · simp only [↓reduceIte]; split_ifs <;> ring
      · intro i _ hiν; simp [Ne.symm hiν]
      · intro hnot; exact absurd hν hnot
    rw [realFourierCoeffA_def, hinner]; split_ifs <;> ring
  · have hinner : realInner (realSpinOpSin ν) F = b ν / 2 := by
      rw [hF_fun, realInner_add_right, realInner_sum_right, realInner_sum_right]
      have hcos_zero :
          (∑ i ∈ cosIndexSet q n,
            realInner (realSpinOpSin ν) (fun α ↦ a i * realSpinOpCos i α)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [show (fun α ↦ a i * realSpinOpCos i α) = a i • realSpinOpCos i from rfl,
            realInner_smul_right, realInner_sin_cos, mul_zero]
      rw [hcos_zero, zero_add]
      have hsin_terms :
          (∑ i ∈ sinIndexSet q n,
            realInner (realSpinOpSin ν) (fun α ↦ b i * realSpinOpSin i α)) =
            ∑ i ∈ sinIndexSet q n, b i * (if ν = i then 1 / 2 else 0) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [show (fun α ↦ b i * realSpinOpSin i α) = b i • realSpinOpSin i from rfl,
            realInner_smul_right, realInner_sin_sin_of_mem_sinIndexSet hν hi]
      rw [hsin_terms, Finset.sum_eq_single ν]
      · simp only [↓reduceIte]; ring
      · intro i _ hiν; simp [Ne.symm hiν]
      · intro hnot; exact absurd hν hnot
    have hlt : baseQVal ν < baseQVal (-ν) := (mem_sinIndexSet ν).mp hν
    have hne : ν ≠ -ν := fun hEq ↦ (ne_of_lt hlt) (congrArg baseQVal hEq)
    rw [realFourierCoeffB_def, hinner, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; ring

/-- Trigonometric Fourier expansion of any real function $F : (\mathbb{Z}/q\mathbb{Z})^n \to
\mathbb{R}$ over the orthogonal basis $\Omega_R$. -/
theorem real_trig_fourier_expansion {q n : ℕ} [NeZero q] (F : ColorState q n → ℝ)
    (α : ColorState q n) :
    F α =
      (∑ μ ∈ cosIndexSet q n, realFourierCoeffA F μ * realSpinOpCos μ α) +
        (∑ μ ∈ sinIndexSet q n, realFourierCoeffB F μ * realSpinOpSin μ α) := by
  classical
  let g : InteractionVec q n → ℂ := discreteFourierTransform (fun β ↦ (F β : ℂ))
  have hC : (F α : ℂ) = ∑ μ : InteractionVec q n, g μ * spinOp μ α := by
    change (F α : ℂ) = inverseFourierTransform g α
    exact (inverseFourierTransform_discreteFourierTransform (fun β ↦ (F β : ℂ)) α).symm
  have hre_total := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.re_sum] at hre_total
  have hterm : ∀ μ : InteractionVec q n, (g μ * spinOp μ α).re =
      realInner (realSpinOpCos μ) F * realSpinOpCos μ α +
        realInner (realSpinOpSin μ) F * realSpinOpSin μ α := fun μ ↦ by
    rw [Complex.mul_re, discreteFourierTransform_ofReal_re,
      ← neg_discreteFourierTransform_ofReal_im, realSpinOpCos_def, realSpinOpSin_def]; ring
  simp_rw [hterm] at hre_total
  let S₀ : Finset (InteractionVec q n) := Finset.univ.filter (fun μ ↦ μ = -μ)
  let S₁ : Finset (InteractionVec q n) := sinIndexSet q n
  let S₂ : Finset (InteractionVec q n) := Finset.univ.filter (fun μ ↦ baseQVal (-μ) < baseQVal μ)
  have hDisj01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun μ h0 h1 ↦
    (ne_of_lt ((mem_sinIndexSet μ).mp h1)) (congrArg baseQVal (Finset.mem_filter.mp h0).2)
  have hDisj02 : Disjoint S₀ S₂ := Finset.disjoint_left.mpr fun μ h0 h2 ↦
    (ne_of_gt (Finset.mem_filter.mp h2).2) (congrArg baseQVal (Finset.mem_filter.mp h0).2)
  have hDisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun μ h1 h2 ↦
    lt_asymm ((mem_sinIndexSet μ).mp h1) (Finset.mem_filter.mp h2).2
  have hCosEq : cosIndexSet q n = S₀ ∪ S₁ := by
    ext μ; simp only [mem_cosIndexSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_sinIndexSet, S₀, S₁]
    rw [le_iff_eq_or_lt, baseQVal_eq_neg_iff]
  have hUnivEq : (Finset.univ : Finset (InteractionVec q n)) = (S₀ ∪ S₁) ∪ S₂ := by
    ext μ; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      mem_sinIndexSet, true_iff, S₀, S₁, S₂]
    rw [← baseQVal_eq_neg_iff]; omega
  rw [hUnivEq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hDisj02, hDisj12⟩),
    Finset.sum_union hDisj01] at hre_total
  have hS₂_eq_S₁ :
      (∑ μ ∈ S₂,
        (realInner (realSpinOpCos μ) F * realSpinOpCos μ α +
          realInner (realSpinOpSin μ) F * realSpinOpSin μ α)) =
        ∑ μ ∈ S₁,
          (realInner (realSpinOpCos μ) F * realSpinOpCos μ α +
            realInner (realSpinOpSin μ) F * realSpinOpSin μ α) := by
    refine Finset.sum_bij (fun μ _ ↦ -μ) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ ?_
    · intro μ hμ; rw [mem_sinIndexSet, neg_neg]; exact (Finset.mem_filter.mp hμ).2
    · intro ν hν; refine ⟨-ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg ν⟩
      simpa using (mem_sinIndexSet ν).mp hν
    · intro μ _
      have hcos_fn : realSpinOpCos (-μ) = realSpinOpCos μ := funext (realSpinOpCos_neg μ)
      have hsin_fn : realSpinOpSin (-μ) = (-1 : ℝ) • realSpinOpSin μ := by
        ext β; simp [realSpinOpSin_neg]
      rw [hcos_fn, hsin_fn, realInner_smul_left]; simp [Pi.smul_apply]
  rw [hS₂_eq_S₁] at hre_total
  rw [hCosEq, Finset.sum_union hDisj01]
  have hS₀_simp :
      (∑ μ ∈ S₀,
        (realInner (realSpinOpCos μ) F * realSpinOpCos μ α +
          realInner (realSpinOpSin μ) F * realSpinOpSin μ α)) =
        ∑ μ ∈ S₀, realFourierCoeffA F μ * realSpinOpCos μ α := by
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hEq : μ = -μ := (Finset.mem_filter.mp hμ).2
    rw [realFourierCoeffA_def, ite_eq_left_iff.mpr (fun h ↦ absurd hEq h),
      realSpinOpSin_eq_zero_of_neg_eq hEq.symm α, mul_zero, add_zero]
  have hS₁_simp :
      (∑ μ ∈ S₁,
        (realInner (realSpinOpCos μ) F * realSpinOpCos μ α +
          realInner (realSpinOpSin μ) F * realSpinOpSin μ α)) +
      (∑ μ ∈ S₁,
        (realInner (realSpinOpCos μ) F * realSpinOpCos μ α +
          realInner (realSpinOpSin μ) F * realSpinOpSin μ α)) =
        (∑ μ ∈ S₁, realFourierCoeffA F μ * realSpinOpCos μ α) +
          (∑ μ ∈ S₁, realFourierCoeffB F μ * realSpinOpSin μ α) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hlt : baseQVal μ < baseQVal (-μ) := (mem_sinIndexSet μ).mp hμ
    have hne : μ ≠ -μ := fun hEq ↦ (ne_of_lt hlt) (congrArg baseQVal hEq)
    rw [realFourierCoeffA_def, realFourierCoeffB_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; ring
  linarith [hre_total, hS₀_simp, hS₁_simp]

/-- For a strictly positive normalized probability distribution $P$, the zero-mode cosine
coefficient $a_{\boldsymbol{0}}$ of $\log P$ is equal to $-\log Z(\boldsymbol{g})$. -/
theorem realFourierCoeffA_logProb_zero {q n : ℕ} [NeZero q] (P : ColorState q n → ℝ)
    (hP_pos : ∀ α, 0 < P α) (hP_sum : ∑ α : ColorState q n, P α = 1) :
    realFourierCoeffA (fun α ↦ Real.log (P α)) 0 =
      -Real.log (realPartitionFunction (Finset.univ.erase 0) (logProbFourierCoeff P)) := by
  rw [realFourierCoeffA_def, ite_eq_left_iff.mpr (fun h ↦ absurd neg_zero.symm h),
    ← discreteFourierTransform_ofReal_re (fun α ↦ Real.log (P α)) 0]
  exact (fourierCoeff_logProb_zero_eq_neg_log_partitionFunction P hP_pos hP_sum).1

/-! ### Section 2.4.2: Concrete one-body ($q = 5$) and pairwise ($q = 3$) interaction examples -/

/-- The symmetric pairwise interaction vector $\boldsymbol{\mu} = (1, -1) = (1, q - 1)$ on a
2-spin system. -/
def symPairwiseVec (q : ℕ) : InteractionVec q 2 := ![1, -1]

/-- Definitional expansion of `symPairwiseVec`. -/
theorem symPairwiseVec_def (q : ℕ) : symPairwiseVec q = ![1, -1] := by rfl

/-- The antisymmetric pairwise interaction vector $\boldsymbol{\mu} = (1, 1)$ on a 2-spin system. -/
def antisymPairwiseVec (q : ℕ) : InteractionVec q 2 := ![1, 1]

/-- Definitional expansion of `antisymPairwiseVec`. -/
theorem antisymPairwiseVec_def (q : ℕ) : antisymPairwiseVec q = ![1, 1] := by rfl

/-- For a 2-spin state $\boldsymbol{\alpha} = (\alpha_0, \alpha_1)$, the modular dot product with
$\boldsymbol{\mu} = (1, -1)$ is $\alpha_0 - \alpha_1$. -/
@[simp] theorem colorDot_symPairwiseVec {q : ℕ} (α : ColorState q 2) :
    colorDot α (symPairwiseVec q) = α 0 - α 1 := by
  rw [colorDot_def, symPairwiseVec_def, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, mul_neg, mul_one, sub_eq_add_neg]

/-- The symmetric pairwise interaction $\boldsymbol{\mu} = (1, -1)$ aligns with the positive real
axis ($\boldsymbol{\alpha} \cdot \boldsymbol{\mu} = 0$) if and only if the two spins are in a
symmetric state $\alpha_0 = \alpha_1$. -/
theorem colorDot_symPairwise_eq_zero_iff {q : ℕ} (α : ColorState q 2) :
    colorDot α (symPairwiseVec q) = 0 ↔ α 0 = α 1 := by
  rw [colorDot_symPairwiseVec, sub_eq_zero]

/-- For a 2-spin state $\boldsymbol{\alpha} = (\alpha_0, \alpha_1)$, the modular dot product with
$\boldsymbol{\mu} = (1, 1)$ is $\alpha_0 + \alpha_1$. -/
@[simp] theorem colorDot_antisymPairwiseVec {q : ℕ} (α : ColorState q 2) :
    colorDot α (antisymPairwiseVec q) = α 0 + α 1 := by
  rw [colorDot_def, antisymPairwiseVec_def, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, mul_one]

/-- The antisymmetric pairwise interaction $\boldsymbol{\mu} = (1, 1)$ aligns with the positive
real axis ($\boldsymbol{\alpha} \cdot \boldsymbol{\mu} = 0$) if and only if the two spins are in an
antisymmetric state $\alpha_0 = -\alpha_1$. -/
theorem colorDot_antisymPairwise_eq_zero_iff {q : ℕ} (α : ColorState q 2) :
    colorDot α (antisymPairwiseVec q) = 0 ↔ α 0 = -α 1 := by
  rw [colorDot_antisymPairwiseVec, add_eq_zero_iff_eq_neg]

/-- In a 5-state 1-spin system ($q = 5, n = 1$), the combined projection log-weight
$r\,\mathrm{Re}[z_5^{-2}\phi^1(\boldsymbol{\alpha}) + z_5^{-4}\phi^2(\boldsymbol{\alpha})]$ of the
two one-body operators $\phi^1$ and $\phi^2$ with conjugate parameters $g_1^* = r z_5^2$ and
$g_2^* = r z_5^4$ aligned at the target state $\alpha_0 = 2$. -/
noncomputable def fig3aCombinedEnergy (r : ℝ) (α : ColorState 5 1) : ℝ :=
  r * ((spinVar (-2 : ZMod 5) * spinOp ![1] α).re +
    (spinVar (-4 : ZMod 5) * spinOp ![2] α).re)

/-- Definitional expansion of `fig3aCombinedEnergy`. -/
theorem fig3aCombinedEnergy_def (r : ℝ) (α : ColorState 5 1) :
    fig3aCombinedEnergy r α =
      r * ((spinVar (-2 : ZMod 5) * spinOp ![1] α).re +
        (spinVar (-4 : ZMod 5) * spinOp ![2] α).re) := by rfl

/-- At the target state $\alpha_0 = 2$, both one-body operators $\phi^1$ and $\phi^2$ are aligned
with their parameters, yielding the maximal combined log-weight $2r$. -/
theorem fig3a_combined_energy_at_two (r : ℝ) (α : ColorState 5 1) (hα : α 0 = 2) :
    fig3aCombinedEnergy r α = 2 * r := by
  unfold fig3aCombinedEnergy
  rw [spinOp_def, spinOp_def, colorDot_def, colorDot_def, Fin.sum_univ_one, Fin.sum_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_zero, hα, ← spinVar_add, ← spinVar_add]
  have h1 : (-2 : ZMod 5) + 2 * 1 = 0 := by decide
  have h2 : (-4 : ZMod 5) + 2 * 2 = 0 := by decide
  rw [h1, h2, spinVar_zero]; simp; ring

/-- At all four non-target states $\alpha_0 \in \{0, 1, 3, 4\}$ ($\alpha_0 \neq 2$), the combined
one-body operators $\phi^1$ and $\phi^2$ take the same lower log-weight $-r/2$, producing equal
state probabilities across all non-target categories. -/
theorem fig3a_combined_energy_other (r : ℝ) (α : ColorState 5 1) (hα : α 0 ≠ 2) :
    fig3aCombinedEnergy r α = -r / 2 := by
  unfold fig3aCombinedEnergy
  rw [spinOp_def, spinOp_def, colorDot_def, colorDot_def, Fin.sum_univ_one, Fin.sum_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_zero, ← spinVar_add, ← spinVar_add]
  let k : ZMod 5 := α 0 - 2
  have hk0 : k ≠ 0 := sub_ne_zero.mpr hα
  have h1 : (-2 : ZMod 5) + α 0 * 1 = 1 * k := by dsimp [k]; ring
  have h2 : (-4 : ZMod 5) + α 0 * 2 = 2 * k := by dsimp [k]; ring
  rw [h1, h2]
  have hsum := congrArg Complex.re (sum_spinVar_mul k)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), Complex.zero_re, Complex.re_sum] at hsum
  have hfive :
      (∑ a : ZMod 5, (spinVar (a * k)).re) =
        (spinVar ((0 : ZMod 5) * k)).re + (spinVar ((1 : ZMod 5) * k)).re +
          (spinVar ((2 : ZMod 5) * k)).re + (spinVar ((3 : ZMod 5) * k)).re +
          (spinVar ((4 : ZMod 5) * k)).re :=
    Fin.sum_univ_five (fun a : ZMod 5 ↦ (spinVar (a * k)).re)
  rw [hfive] at hsum
  have h0 : (spinVar ((0 : ZMod 5) * k)).re = 1 := by simp
  have h3 : (spinVar ((3 : ZMod 5) * k)).re = (spinVar ((2 : ZMod 5) * k)).re := by
    have h3eq : (3 : ZMod 5) * k = -((2 : ZMod 5) * k) := by
      have : (3 : ZMod 5) = -(2 : ZMod 5) := by decide
      rw [this, neg_mul]
    rw [h3eq, spinVar_neg_eq_conj, Complex.conj_re]
  have h4 : (spinVar ((4 : ZMod 5) * k)).re = (spinVar ((1 : ZMod 5) * k)).re := by
    have h4eq : (4 : ZMod 5) * k = -((1 : ZMod 5) * k) := by
      have : (4 : ZMod 5) = -(1 : ZMod 5) := by decide
      rw [this, neg_mul]
    rw [h4eq, spinVar_neg_eq_conj, Complex.conj_re]
  rw [h0, h3, h4] at hsum
  have hre : (spinVar ((1 : ZMod 5) * k)).re + (spinVar ((2 : ZMod 5) * k)).re = -1 / 2 := by
    linarith
  rw [hre]; ring

/-- For any positive coupling strength $r > 0$ in the two-operator $q = 5, n = 1$ model, the
log-weight at the target state $\alpha_0 = 2$ is strictly greater than the log-weight at every
other state $\alpha_0 \neq 2$. -/
theorem fig3a_combined_energy_lt_at_two {r : ℝ} (hr : 0 < r) (α β : ColorState 5 1)
    (hα : α 0 ≠ 2) (hβ : β 0 = 2) :
    fig3aCombinedEnergy r α < fig3aCombinedEnergy r β := by
  rw [fig3a_combined_energy_other r α hα, fig3a_combined_energy_at_two r β hβ]; linarith

end Papers.arxiv_2606_03429
