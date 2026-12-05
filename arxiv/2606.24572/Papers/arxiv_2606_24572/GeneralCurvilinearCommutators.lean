module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. Shikakhwa, "The Vector and Canonical
   Components of the Momentum Operator in 3D Euclidean Space Spanned by General Curvilinear
   Coordinates", arXiv:2606.24572 (v1), https://arxiv.org/abs/2606.24572, DOI:
   https://doi.org/10.1088/1361-6404/ae68c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24572.GeneralCurvilinear
public import Papers.arxiv_2606_24572.SphericalCoordinates

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# General Curvilinear Momentum Identities and Commutation Relations

Formalization of Eq. (`canonical momentum`) (Section 1), inverse Jacobian Kronecker delta
identities (Section 3), and commutation relations (Section 3.4) of `arXiv:2606.24572v1` under
standard Lean axioms, with a concrete check on `sphericalMap` at $(1, \pi/2, \pi)$.

## Main declarations

* `canonMom_eq_absJacobianDet`, `jacobian_inverse_delta_left`, `jacobian_inverse_delta_right`,
  `canonMom_coordMul_comm`, `partialDeriv_log_volumeFactor_comm`,
  `partialDeriv_sum_christoffelSecond_comm`, `canonMom_canonMom_comm`, `canonMom_momVec_comm`,
  `canonMom_hermitianMomVecComp_comm_sym`, `canonMom_hermitianMomVecComp_comm` (repaired Eq.
  (`non-vanishing CR2`) displaying $(\hbar^2/2)\sum_k(\partial_b\Gamma^b_{ak})\vec{u}^k$), and
  `sphericalMap_commutators_nonvacuous`.

## Source correspondence

* `pedagogical_momentum_GCC_arxiv.tex` (`arXiv:2606.24572v1`): Eq. (`canonical momentum`)
  (Section 1), inverse Jacobian Kronecker delta relations (Section 3), and Section 3.4
  commutation relations (`[q^a, p_b^H]`, `[p_a^H, p_b^H]`, Eq. (`non-vanishing CR1`), and
  repaired Eq. (`non-vanishing CR2`)).

## Formalization Notes

* Eq. (`non-vanishing CR2`) (`pedagogical_momentum_GCC_arxiv.tex:493-495`) factors
  `\Gamma^b_{ak}` outside the anticommutator `(\vec{u}^k p_b^H + p_b^H \vec{u}^k)`, omitting
  `(\hbar^2/2)\sum_k(\partial_b\Gamma^b_{ak})\vec{u}^k`; see `canonMom_hermitianMomVecComp_comm`
  and `README.md#formalization-notes`.
-/

public section

open scoped Matrix InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2606_24572

open PaperLib

/-! ### Jacobian volume representation and inverse Kronecker delta identities -/

section JacobianIdentities

variable {D : ℕ}

/-- Canonical scalar momentum expressed via the Jacobian determinant modulus `|det J_Φ|`. -/
theorem canonMom_eq_absJacobianDet (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D))
    (hΦ : ContDiffAt ℝ 2 Φ q) :
    canonMom hbar Φ a ψ q = (-Complex.I * (hbar : ℂ)) * (TauCeti.coordinateDeriv [a] ψ q +
      (((2 * |Curvilinear.jacobianDet Φ q|)⁻¹ * Curvilinear.partialDeriv a
        (fun y ↦ |Curvilinear.jacobianDet Φ y|) q : ℝ) : ℂ) * ψ q) := by
  have hΦ_ev := (hΦ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  rw [canonMom_def, symDeriv_def,
    Curvilinear.volumeFactor_eq_abs (hΦ.differentiableAt (by norm_num)),
    Curvilinear.partialDeriv_congr_eventuallyEq
      (hΦ_ev.mono fun _ hy ↦ Curvilinear.volumeFactor_eq_abs hy) a]

/-- Left inverse Jacobian Kronecker delta contraction
`∑_a (∂_a Φ^m) (∂_n Ψ^a ∘ Φ) = δ^m_n`. -/
theorem jacobian_inverse_delta_left
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΨ : DifferentiableAt ℝ Ψ (Φ q)) (hΦ : DifferentiableAt ℝ Φ q)
    (hΨΦ : ∀ᶠ y in nhds q, Ψ (Φ y) = y) (m n : Fin D) :
    ∑ a : Fin D, Curvilinear.partialDeriv a (fun y ↦ Φ y m) q *
        Curvilinear.partialDeriv n (fun x ↦ Ψ x a) (Φ q) =
      if m = n then 1 else 0 :=
  Curvilinear.sum_partialDeriv_fwd_mul_inv hΨ hΦ hΨΦ m n

/-- Right inverse Jacobian Kronecker delta contraction
`∑_m (∂_m Ψ^a ∘ Φ) (∂_b Φ^m) = δ^a_b`. -/
theorem jacobian_inverse_delta_right
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΨ : DifferentiableAt ℝ Ψ (Φ q)) (hΦ : DifferentiableAt ℝ Φ q)
    (hΨΦ : ∀ᶠ y in nhds q, Ψ (Φ y) = y) (a b : Fin D) :
    ∑ m : Fin D, Curvilinear.partialDeriv m (fun x ↦ Ψ x a) (Φ q) *
        Curvilinear.partialDeriv b (fun y ↦ Φ y m) q =
      if a = b then 1 else 0 :=
  Curvilinear.sum_partialDeriv_inv_mul_fwd hΨ hΦ hΨΦ a b

end JacobianIdentities

/-! ### Private regularity and canonical-momentum calculus helpers -/

section CommutatorHelpers

private abbrev Euc (D : ℕ) := EuclideanSpace ℝ (Fin D)
variable {D : ℕ}

private lemma eucR_sum_apply {ι : Type*} (s : Finset ι) (g : ι → Euc D) (m : Fin D) :
    (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m :=
  (congrArg (fun f : Fin D → ℝ ↦ f m)
    (map_sum (EuclideanSpace.equiv (Fin D) ℝ).toLinearMap g s)).trans (Finset.sum_apply m s _)

private lemma diffAt_symWeight {Φ : Euc D → Euc D} {q : Euc D}
    (hΦ : ContDiffAt ℝ 3 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (a : Fin D) :
    DifferentiableAt ℝ (fun y ↦ (2 * Curvilinear.volumeFactor Φ y)⁻¹ *
      Curvilinear.partialDeriv a (Curvilinear.volumeFactor Φ) y) q := by
  have hΦ2 : ContDiffAt ℝ 2 Φ q := hΦ.of_le (by norm_num)
  have hV2 := contDiffAt_volumeFactor (m := 2) hΦ hJ
  have hVne := mul_ne_zero two_ne_zero
    (Curvilinear.volumeFactor_ne_zero (hΦ2.differentiableAt (by norm_num)) hJ)
  exact (((differentiableAt_const 2).mul (hV2.differentiableAt (by norm_num))).inv hVne).mul
    (Curvilinear.differentiableAt_partialDeriv hV2 a)

private lemma diffAt_canonMom (hbar : ℝ) {Φ : Euc D → Euc D} {ψ : Euc D → ℂ} {q : Euc D}
    (hΦ : ContDiffAt ℝ 3 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ q) (a : Fin D) : DifferentiableAt ℝ (canonMom hbar Φ a ψ) q := by
  rw [show canonMom hbar Φ a ψ = fun y ↦ (-Complex.I * (hbar : ℂ)) *
      (TauCeti.coordinateDeriv [a] ψ y + (((2 * Curvilinear.volumeFactor Φ y)⁻¹ *
        Curvilinear.partialDeriv a (Curvilinear.volumeFactor Φ) y : ℝ) : ℂ) * ψ y) from
    funext fun y ↦ by rw [canonMom_def, symDeriv_def]]
  exact (differentiableAt_const _).mul ((differentiableAt_coordinateDeriv hψ a).add
    ((Complex.ofRealCLM.differentiableAt.comp q (diffAt_symWeight hΦ hJ a)).mul
      (hψ.differentiableAt (by norm_num))))

private lemma canonMom_congr (hbar : ℝ) {Φ : Euc D → Euc D} {f g : Euc D → ℂ} {q : Euc D}
    (h : f =ᶠ[nhds q] g) (a : Fin D) : canonMom hbar Φ a f q = canonMom hbar Φ a g q := by
  simp only [canonMom_def, symDeriv_def, coordinateDeriv_congr_eventuallyEq h a, h.eq_of_nhds]

private lemma canonMom_add (hbar : ℝ) {Φ : Euc D → Euc D} {f g : Euc D → ℂ} {q : Euc D}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin D) :
    canonMom hbar Φ a (fun y ↦ f y + g y) q = canonMom hbar Φ a f q + canonMom hbar Φ a g q := by
  simp only [canonMom_def, symDeriv_def, coordinateDeriv_add hf hg a]; ring

private lemma canonMom_const_mul (hbar : ℝ) (c : ℂ) {Φ : Euc D → Euc D} {f : Euc D → ℂ}
    {q : Euc D} (hf : DifferentiableAt ℝ f q) (a : Fin D) :
    canonMom hbar Φ a (fun y ↦ c * f y) q = c * canonMom hbar Φ a f q := by
  have hcd := coordinateDeriv_const_smul_complex (f := f) c hf a
  simp only [smul_eq_mul] at hcd; simp only [canonMom_def, symDeriv_def, hcd]; ring

private lemma canonMom_sum {ι : Type*} (s : Finset ι) (hbar : ℝ) {Φ : Euc D → Euc D}
    (F : ι → Euc D → ℂ) {q : Euc D} (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) q) (a : Fin D) :
    canonMom hbar Φ a (fun y ↦ ∑ k ∈ s, F k y) q = ∑ k ∈ s, canonMom hbar Φ a (F k) q := by
  simp only [canonMom_def, symDeriv_def, coordinateDeriv_finset_sum s F hF a, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib]

private lemma canonMom_mul (hbar : ℝ) {Φ : Euc D → Euc D} {f g : Euc D → ℂ} {q : Euc D}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin D) :
    canonMom hbar Φ a (fun y ↦ f y * g y) q = (-Complex.I * (hbar : ℂ)) * f q *
      TauCeti.coordinateDeriv [a] g q + g q * canonMom hbar Φ a f q := by
  simp only [canonMom_def, symDeriv_def, coordinateDeriv_mul_complex hf hg a]; ring

private lemma cd_canonMom (hbar : ℝ) {Φ : Euc D → Euc D} {ψ : Euc D → ℂ} {q : Euc D}
    (hΦ : ContDiffAt ℝ 3 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ q) (c d : Fin D) :
    TauCeti.coordinateDeriv [c] (canonMom hbar Φ d ψ) q = (-Complex.I * (hbar : ℂ)) *
      (TauCeti.coordinateDeriv [c] (TauCeti.coordinateDeriv [d] ψ) q +
        (Curvilinear.partialDeriv c (fun y ↦ (2 * Curvilinear.volumeFactor Φ y)⁻¹ *
          Curvilinear.partialDeriv d (Curvilinear.volumeFactor Φ) y) q : ℂ) * ψ q +
        (((2 * Curvilinear.volumeFactor Φ q)⁻¹ *
          Curvilinear.partialDeriv d (Curvilinear.volumeFactor Φ) q : ℝ) : ℂ) *
          TauCeti.coordinateDeriv [c] ψ q) := by
  let W : Euc D → ℝ := fun y ↦
    (2 * Curvilinear.volumeFactor Φ y)⁻¹ * Curvilinear.partialDeriv d (Curvilinear.volumeFactor Φ) y
  have hW := diffAt_symWeight hΦ hJ d; have hψ1 := hψ.differentiableAt (by norm_num)
  have hd_d := differentiableAt_coordinateDeriv hψ d
  have hWψ : DifferentiableAt ℝ (fun y ↦ (W y : ℂ) * ψ y) q :=
    (Complex.ofRealCLM.differentiableAt.comp q hW).fun_mul hψ1
  rw [show canonMom hbar Φ d ψ = fun y ↦ (-Complex.I * (hbar : ℂ)) •
      (TauCeti.coordinateDeriv [d] ψ y + (W y : ℂ) * ψ y) from
      funext fun y ↦ by rw [canonMom_def, symDeriv_def]; rfl,
    coordinateDeriv_const_smul_complex
      (f := fun y ↦ TauCeti.coordinateDeriv [d] ψ y + (W y : ℂ) * ψ y) _ (hd_d.add hWψ) c,
    smul_eq_mul, coordinateDeriv_add hd_d hWψ c, coordinateDeriv_ofReal_mul hW hψ1 c]; ring

private lemma cd2_contra_comp (Φ : Euc D → Euc D) {q : Euc D} (hΦ : ContDiffAt ℝ 3 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (k m : Fin D) :
    ContDiffAt ℝ 2 (fun y ↦ (Curvilinear.contravariantBasis Φ k y m : ℂ)) q :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp q ((EuclideanSpace.proj (𝕜 := ℝ) m).contDiff
    |>.contDiffAt.comp q (contDiffAt_contravariantBasis (m := 2) hΦ hJ k))

private lemma diffAt_chris (Φ : Euc D → Euc D) {q : Euc D} (hΦ : ContDiffAt ℝ 3 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (k i j : Fin D) :
    DifferentiableAt ℝ (Curvilinear.christoffelSecond Φ k i j) q := by
  have hfn : Curvilinear.christoffelSecond Φ k i j = fun y ↦ ∑ m : Fin D,
      Curvilinear.contravariantBasis Φ k y m *
        TauCeti.coordinateDeriv [i] (Curvilinear.covariantBasis Φ j) y m := by
    funext y; rw [Curvilinear.christoffelSecond_def, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hu := Curvilinear.differentiableAt_contravariantBasis (hΦ.of_le (by norm_num)) hJ k
  have hdu :=
    differentiableAt_coordinateDeriv (Curvilinear.contDiffAt_covariantBasis (m := 2) hΦ j) i
  rw [hfn]; exact DifferentiableAt.fun_sum fun m _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp q hu).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp q hdu)

private lemma sum_chris_eventuallyEq {Φ : Euc D → Euc D} {q : Euc D}
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (c : Fin D) :
    (fun y ↦ ∑ k : Fin D, Curvilinear.christoffelSecond Φ k c k y) =ᶠ[nhds q]
      fun y ↦ (Curvilinear.volumeFactor Φ y)⁻¹ *
        Curvilinear.partialDeriv c (Curvilinear.volumeFactor Φ) y :=
  ((hΦ.eventually (by norm_num)).and
    ((Curvilinear.differentiableAt_jacobianDet hΦ).continuousAt.eventually_ne hJ)).mono
    fun _ ⟨hyΦ, hyJ⟩ ↦ (Curvilinear.voss_weyl_identity hyΦ hyJ c).symm

end CommutatorHelpers

/-! ### Section 3.4: Canonical commutation relations and non-vanishing commutators -/

section Commutators

variable {D : ℕ}

/-- Canonical position-momentum commutation relation `[q^a, p_b^H] = i ħ δ^a_b`. -/
theorem canonMom_coordMul_comm (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a b : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D))
    (hψ : DifferentiableAt ℝ ψ q) :
    scalarComm (coordMul a) (canonMom hbar Φ b) ψ q =
      if a = b then Complex.I * (hbar : ℂ) * ψ q else 0 := by
  have ha : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y a) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).differentiableAt
  rw [scalarComm_def, coordMul_def, canonMom_def, symDeriv_def, canonMom_def, symDeriv_def,
    show coordMul a ψ = fun y ↦ (y a : ℂ) * ψ y from funext (coordMul_def a ψ),
    coordinateDeriv_ofReal_mul ha hψ b, Curvilinear.partialDeriv_coord b a q]
  by_cases hab : a = b
  · subst hab; simp; ring
  · simp [hab]; ring

/-- Symmetry of mixed partial derivatives of `log √g`:
`∂_a ((√g)⁻¹ ∂_b √g) = ∂_b ((√g)⁻¹ ∂_a √g)`. -/
theorem partialDeriv_log_volumeFactor_comm
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 3 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (a b : Fin D) :
    Curvilinear.partialDeriv a (fun y ↦ (Curvilinear.volumeFactor Φ y)⁻¹ *
        Curvilinear.partialDeriv b (Curvilinear.volumeFactor Φ) y) q =
      Curvilinear.partialDeriv b (fun y ↦ (Curvilinear.volumeFactor Φ y)⁻¹ *
        Curvilinear.partialDeriv a (Curvilinear.volumeFactor Φ) y) q := by
  have hΦ2 : ContDiffAt ℝ 2 Φ q := hΦ.of_le (by norm_num)
  have hV2 := contDiffAt_volumeFactor (m := 2) hΦ hJ
  have hV1 := hV2.differentiableAt (by norm_num)
  have hVne := Curvilinear.volumeFactor_ne_zero (hΦ2.differentiableAt (by norm_num)) hJ
  rw [Curvilinear.partialDeriv_mul (hV1.fun_inv hVne)
      (Curvilinear.differentiableAt_partialDeriv hV2 b) a,
    Curvilinear.partialDeriv_mul (hV1.fun_inv hVne)
      (Curvilinear.differentiableAt_partialDeriv hV2 a) b,
    Curvilinear.partialDeriv_inv hV1 hVne a, Curvilinear.partialDeriv_inv hV1 hVne b,
    Curvilinear.partialDeriv_comm hV2 a b]; ring

/-- Symmetry of partial derivatives of the contracted Christoffel symbol `∑_k Γ^k_{bk}`. -/
theorem partialDeriv_sum_christoffelSecond_comm
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 3 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (a b : Fin D) :
    Curvilinear.partialDeriv a (fun y ↦ ∑ k : Fin D, Curvilinear.christoffelSecond Φ k b k y) q =
      Curvilinear.partialDeriv b
        (fun y ↦ ∑ k : Fin D, Curvilinear.christoffelSecond Φ k a k y) q := by
  have hΦ2 : ContDiffAt ℝ 2 Φ q := hΦ.of_le (by norm_num)
  rw [Curvilinear.partialDeriv_congr_eventuallyEq (sum_chris_eventuallyEq hΦ2 hJ b) a,
    Curvilinear.partialDeriv_congr_eventuallyEq (sum_chris_eventuallyEq hΦ2 hJ a) b]
  exact partialDeriv_log_volumeFactor_comm hΦ hJ a b

/-- Canonical momentum components commute: `[p_a^H, p_b^H] = 0`. -/
theorem canonMom_canonMom_comm (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a b : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D))
    (hΦ : ContDiffAt ℝ 3 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ q) :
    scalarComm (canonMom hbar Φ a) (canonMom hbar Φ b) ψ q = 0 := by
  have hmul (c : Fin D) : (fun y ↦ (2 * Curvilinear.volumeFactor Φ y)⁻¹ *
      Curvilinear.partialDeriv c (Curvilinear.volumeFactor Φ) y) = fun y ↦ (2⁻¹ : ℝ) *
        ((Curvilinear.volumeFactor Φ y)⁻¹ *
          Curvilinear.partialDeriv c (Curvilinear.volumeFactor Φ) y) :=
    funext fun y ↦ by rw [mul_inv]; ring
  have hWcomm : Curvilinear.partialDeriv a (fun y ↦ (2 * Curvilinear.volumeFactor Φ y)⁻¹ *
        Curvilinear.partialDeriv b (Curvilinear.volumeFactor Φ) y) q =
      Curvilinear.partialDeriv b (fun y ↦ (2 * Curvilinear.volumeFactor Φ y)⁻¹ *
        Curvilinear.partialDeriv a (Curvilinear.volumeFactor Φ) y) q := by
    rw [hmul b, hmul a, Curvilinear.partialDeriv_const_mul, Curvilinear.partialDeriv_const_mul,
      partialDeriv_log_volumeFactor_comm hΦ hJ a b]
  rw [scalarComm_def, canonMom_def, symDeriv_def, cd_canonMom hbar hΦ hJ hψ a b]
  conv_lhs => arg 2; rw [canonMom_def, symDeriv_def, cd_canonMom hbar hΦ hJ hψ b a]
  rw [canonMom_def, symDeriv_def, canonMom_def, symDeriv_def, coordinateDeriv_comm hψ a b, hWcomm]
  ring

/-- Non-vanishing commutator between a canonical scalar momentum and the full vector momentum
operator: `[p_a^H, vec_p] ψ = ħ² ∑_j (∑_i Γ^i_{aj} ∂_i ψ + (1/2) (∂_j ∑_k Γ^k_{ak}) ψ) u^j`. -/
theorem canonMom_momVec_comm (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D))
    (hΦ : ContDiffAt ℝ 3 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ q) :
    scalarVecComm (canonMom hbar Φ a) (momVec hbar Φ) ψ q =
      (hbar ^ 2 : ℂ) • ∑ j : Fin D,
        ((∑ i : Fin D, (Curvilinear.christoffelSecond Φ i a j q : ℂ) *
            TauCeti.coordinateDeriv [i] ψ q) +
          ((2⁻¹ * Curvilinear.partialDeriv j (fun y ↦ ∑ k : Fin D,
            Curvilinear.christoffelSecond Φ k a k y) q : ℝ) : ℂ) * ψ q) •
          toComplexVec (Curvilinear.contravariantBasis Φ j q) := by
  have hΦ2 : ContDiffAt ℝ 2 Φ q := hΦ.of_le (by norm_num)
  have hd_u (j m : Fin D) := (cd2_contra_comp Φ hΦ hJ j m).differentiableAt (by norm_num)
  have hpd_w (j : Fin D) : Curvilinear.partialDeriv j (fun y ↦ (2 *
      Curvilinear.volumeFactor Φ y)⁻¹ * Curvilinear.partialDeriv a
        (Curvilinear.volumeFactor Φ) y) q = 2⁻¹ * Curvilinear.partialDeriv j (fun y ↦
          ∑ k : Fin D, Curvilinear.christoffelSecond Φ k a k y) q := by
    have hcongr : (fun y ↦ (2 * Curvilinear.volumeFactor Φ y)⁻¹ *
          Curvilinear.partialDeriv a (Curvilinear.volumeFactor Φ) y) =ᶠ[nhds q]
        fun y ↦ (2⁻¹ : ℝ) * ∑ k : Fin D, Curvilinear.christoffelSecond Φ k a k y :=
      (sum_chris_eventuallyEq hΦ2 hJ a).symm.mono fun _ hy ↦ by
        dsimp only at hy ⊢; rw [mul_inv, mul_assoc, hy]
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hcongr j, Curvilinear.partialDeriv_const_mul]
  ext m
  set c := -Complex.I * (hbar : ℂ)
  have hdj : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (fun y ↦
      TauCeti.coordinateDeriv [j] ψ y * (Curvilinear.contravariantBasis Φ j y m : ℂ)) q :=
    fun j _ ↦ (differentiableAt_coordinateDeriv hψ j).mul (hd_u j m)
  have h_lhs1 : canonMom hbar Φ a (fun y ↦ momVec hbar Φ ψ y m) q = c * ∑ j : Fin D,
      canonMom hbar Φ a (fun y ↦ TauCeti.coordinateDeriv [j] ψ y *
        (Curvilinear.contravariantBasis Φ j y m : ℂ)) q := by
    rw [show (fun y ↦ momVec hbar Φ ψ y m) = fun y ↦ c * ∑ j : Fin D,
        TauCeti.coordinateDeriv [j] ψ y * (Curvilinear.contravariantBasis Φ j y m : ℂ) from
        funext fun y ↦ by simp only [momVec_apply, Finset.mul_sum, c],
      canonMom_const_mul hbar _ (DifferentiableAt.fun_sum hdj) a,
      canonMom_sum Finset.univ hbar _ hdj a]
  have heach (j : Fin D) : c * canonMom hbar Φ a (fun y ↦ TauCeti.coordinateDeriv [j] ψ y *
        (Curvilinear.contravariantBasis Φ j y m : ℂ)) q - c * (TauCeti.coordinateDeriv [j]
          (canonMom hbar Φ a ψ) q * (Curvilinear.contravariantBasis Φ j q m : ℂ)) =
      c * (c * (TauCeti.coordinateDeriv [j] ψ q *
          (TauCeti.coordinateDeriv [a] (Curvilinear.contravariantBasis Φ j) q m : ℂ) -
        ((2⁻¹ * Curvilinear.partialDeriv j (fun y ↦ ∑ k : Fin D,
          Curvilinear.christoffelSecond Φ k a k y) q : ℝ) : ℂ) * ψ q *
          (Curvilinear.contravariantBasis Φ j q m : ℂ))) := by
    have hu := Curvilinear.differentiableAt_contravariantBasis hΦ2 hJ j
    have hum : DifferentiableAt ℝ (fun y ↦ Curvilinear.contravariantBasis Φ j y m) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp q hu
    rw [canonMom_mul hbar (differentiableAt_coordinateDeriv hψ j) (hd_u j m) a,
      coordinateDeriv_ofReal hum a, ← coordDeriv_apply_eq_partialDeriv hu a m,
      canonMom_def, symDeriv_def, cd_canonMom hbar hΦ hJ hψ j a,
      coordinateDeriv_comm hψ a j, hpd_w j, Complex.ofReal_mul]; ring
  have hswap : ∑ j : Fin D, TauCeti.coordinateDeriv [j] ψ q *
        (TauCeti.coordinateDeriv [a] (Curvilinear.contravariantBasis Φ j) q m : ℂ) =
      -∑ j : Fin D, (∑ i : Fin D, (Curvilinear.christoffelSecond Φ i a j q : ℂ) *
          TauCeti.coordinateDeriv [i] ψ q) * (Curvilinear.contravariantBasis Φ j q m : ℂ) := by
    simp_rw [Curvilinear.partialDeriv_contravariantBasis hΦ2 hJ _ a, PiLp.neg_apply,
      Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]
    congr 1; simp_rw [eucR_sum_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [scalarVecComm_apply, h_lhs1, momVec_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    show (-Complex.I * (hbar : ℂ)) = c from rfl]
  simp_rw [heach]; rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hswap]
  set A := ∑ j : Fin D, (∑ i : Fin D, (Curvilinear.christoffelSecond Φ i a j q : ℂ) *
    TauCeti.coordinateDeriv [i] ψ q) * (Curvilinear.contravariantBasis Φ j q m : ℂ)
  set B := ∑ j : Fin D, ((2⁻¹ * Curvilinear.partialDeriv j (fun y ↦ ∑ k : Fin D,
    Curvilinear.christoffelSecond Φ k a k y) q : ℝ) : ℂ) * ψ q *
    (Curvilinear.contravariantBasis Φ j q m : ℂ)
  rw [show c * (c * (-A - B)) = (hbar : ℂ) ^ 2 * (A + B) from by
    dsimp [c]; linear_combination -((hbar : ℂ) ^ 2 * (A + B)) * Complex.I_sq]
  simp only [PiLp.smul_apply, smul_eq_mul, euclideanSpaceC_sum_apply, toComplexVec_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetrized commutator between `canonMom` and `hermitianMomVecComp`:
`[p_a^H, vec_p_b^H] ψ = (i ħ / 2) ∑_k (Γ^b_{ak} u^k p_b^H + p_b^H (Γ^b_{ak} u^k)) ψ`. -/
theorem canonMom_hermitianMomVecComp_comm_sym (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a b : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D))
    (hΦ : ContDiffAt ℝ 3 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ q) :
    scalarVecComm (canonMom hbar Φ a) (hermitianMomVecComp hbar Φ b) ψ q =
      (Complex.I * (hbar : ℂ)) • ∑ k : Fin D, symVecScalarOp
        (fun y ↦ (Curvilinear.christoffelSecond Φ b a k y : ℂ) •
          toComplexVec (Curvilinear.contravariantBasis Φ k y))
        (canonMom hbar Φ b) ψ q := by
  have hΦ2 : ContDiffAt ℝ 2 Φ q := hΦ.of_le (by norm_num)
  have hΦ_ev := hΦ2.eventually (by norm_num)
  have hJ_ev := (Curvilinear.differentiableAt_jacobianDet hΦ2).continuousAt.eventually_ne hJ
  have hψ_ev := hψ.eventually (by norm_num); have hψ1 := hψ.differentiableAt (by norm_num)
  ext m
  let w : Euc D → ℂ := fun y ↦ (Curvilinear.contravariantBasis Φ b y m : ℂ)
  let g : Fin D → Euc D → ℂ := fun k y ↦ ψ y *
    ((Curvilinear.christoffelSecond Φ b a k y : ℂ) * (Curvilinear.contravariantBasis Φ k y m : ℂ))
  have hw2 : ContDiffAt ℝ 2 w q := cd2_contra_comp Φ hΦ hJ b m
  have hw1 := hw2.differentiableAt (by norm_num)
  have hdw1 := differentiableAt_coordinateDeriv hw2 a
  have h_herm_ev : (fun y ↦ hermitianMomVecComp hbar Φ b ψ y m) =ᶠ[nhds q] fun y ↦
      (2⁻¹ : ℂ) * (canonMom hbar Φ b ψ y * w y + canonMom hbar Φ b (fun z ↦ ψ z * w z) y) := by
    filter_upwards [hΦ_ev, hJ_ev, hψ_ev] with y hyΦ hyJ hyψ
    simp [hermitianMomVecComp_eq_symVecScalarOp hbar Φ b ψ y hyΦ hyJ
      (hyψ.differentiableAt (by norm_num)), w]
  have h_herm_q : hermitianMomVecComp hbar Φ b (canonMom hbar Φ a ψ) q m =
      (2⁻¹ : ℂ) * (canonMom hbar Φ b (canonMom hbar Φ a ψ) q * w q +
        canonMom hbar Φ b (fun z ↦ canonMom hbar Φ a ψ z * w z) q) := by
    simp [hermitianMomVecComp_eq_symVecScalarOp hbar Φ b (canonMom hbar Φ a ψ) q hΦ2 hJ
      (diffAt_canonMom hbar hΦ hJ hψ a), w]
  have h_cbψ := diffAt_canonMom hbar hΦ hJ hψ b; have h_caψ := diffAt_canonMom hbar hΦ hJ hψ a
  have h_cψw := diffAt_canonMom hbar hΦ hJ (hψ.mul hw2) b
  have h_comm {f : Euc D → ℂ} (hf : ContDiffAt ℝ 2 f q) :
      canonMom hbar Φ a (canonMom hbar Φ b f) q = canonMom hbar Φ b (canonMom hbar Φ a f) q :=
    sub_eq_zero.mp <| by simpa [scalarComm_def] using canonMom_canonMom_comm hbar Φ a b f q hΦ hJ hf
  have h_caψw_ev : (fun y ↦ canonMom hbar Φ a (fun z ↦ ψ z * w z) y) =ᶠ[nhds q] fun y ↦
      (-Complex.I * (hbar : ℂ)) * (ψ y * TauCeti.coordinateDeriv [a] w y) +
        canonMom hbar Φ a ψ y * w y := by
    filter_upwards [hψ_ev, hw2.eventually (by norm_num)] with y hyψ hyw
    rw [canonMom_mul hbar (hyψ.differentiableAt (by norm_num))
      (hyw.differentiableAt (by norm_num)) a]; ring
  have h_dw_eq : TauCeti.coordinateDeriv [a] w =ᶠ[nhds q] fun y ↦ -∑ k : Fin D,
      (Curvilinear.christoffelSecond Φ b a k y : ℂ) *
        (Curvilinear.contravariantBasis Φ k y m : ℂ) := by
    filter_upwards [hΦ_ev, hJ_ev] with y hyΦ hyJ
    have hub := Curvilinear.differentiableAt_contravariantBasis hyΦ hyJ b
    have hum : DifferentiableAt ℝ (fun z ↦ Curvilinear.contravariantBasis Φ b z m) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp y hub
    rw [coordinateDeriv_ofReal hum a, ← coordDeriv_apply_eq_partialDeriv hub a m,
      Curvilinear.partialDeriv_contravariantBasis hyΦ hyJ b a, PiLp.neg_apply, eucR_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_sum,
      Complex.ofReal_mul]
  have h_cb_dw : canonMom hbar Φ b (fun y ↦ ψ y * TauCeti.coordinateDeriv [a] w y) q =
      -∑ k : Fin D, canonMom hbar Φ b (g k) q := by
    have hd_k (k : Fin D) : DifferentiableAt ℝ (g k) q :=
      hψ1.mul ((Complex.ofRealCLM.differentiableAt.comp q (diffAt_chris Φ hΦ hJ b a k)).mul
        ((cd2_contra_comp Φ hΦ hJ k m).differentiableAt (by norm_num)))
    have hneg : (fun y ↦ ψ y * TauCeti.coordinateDeriv [a] w y) =ᶠ[nhds q]
        fun y ↦ (-1 : ℂ) * ∑ k : Fin D, g k y := h_dw_eq.mono fun y hy ↦ by
      dsimp only [g]; rw [hy, mul_neg, Finset.mul_sum]; ring
    rw [canonMom_congr (Φ := Φ) hbar hneg b,
      canonMom_const_mul (f := fun y ↦ ∑ k : Fin D, g k y) hbar _
        (DifferentiableAt.fun_sum fun k _ ↦ hd_k k) b,
      canonMom_sum Finset.univ hbar g (fun k _ ↦ hd_k k) b]; ring
  rw [scalarVecComm_apply, canonMom_congr (Φ := Φ) hbar h_herm_ev a, h_herm_q,
    canonMom_const_mul (f := fun y ↦ canonMom hbar Φ b ψ y * w y +
      canonMom hbar Φ b (fun z ↦ ψ z * w z) y) hbar _ ((h_cbψ.mul hw1).add h_cψw) a,
    canonMom_add (f := fun y ↦ canonMom hbar Φ b ψ y * w y)
      (g := fun y ↦ canonMom hbar Φ b (fun z ↦ ψ z * w z) y) hbar (h_cbψ.mul hw1) h_cψw a,
    canonMom_mul hbar h_cbψ hw1 a, h_comm (hψ.mul hw2),
    canonMom_congr (Φ := Φ) hbar h_caψw_ev b, canonMom_add
      (f := fun y ↦ (-Complex.I * (hbar : ℂ)) * (ψ y * TauCeti.coordinateDeriv [a] w y))
      (g := fun y ↦ canonMom hbar Φ a ψ y * w y) hbar
      ((differentiableAt_const _).mul (hψ1.fun_mul hdw1)) (h_caψ.mul hw1) b,
    canonMom_const_mul (f := fun y ↦ ψ y * TauCeti.coordinateDeriv [a] w y) hbar _
      (hψ1.fun_mul hdw1) b,
    h_dw_eq.eq_of_nhds, h_cb_dw, h_comm hψ]
  simp only [PiLp.smul_apply, smul_eq_mul, euclideanSpaceC_sum_apply, symVecScalarOp_apply,
    toComplexVec_apply, Finset.mul_sum]
  calc _ = (2⁻¹ : ℂ) * ((Complex.I * (hbar : ℂ)) * (canonMom hbar Φ b ψ q * (∑ k : Fin D,
      (Curvilinear.christoffelSecond Φ b a k q : ℂ) *
        (Curvilinear.contravariantBasis Φ k q m : ℂ)) +
      ∑ k : Fin D, canonMom hbar Φ b (g k) q)) := by ring
    _ = _ := by
      simp_rw [mul_add, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Expanded commutator `[p_a^H, vec_p_b^H] ψ` including the derivative correction term:
`(i ħ) ∑_k Γ^b_{ak} symVecScalarOp u^k p_b^H ψ + (ħ² / 2) ψ ∑_k (∂_b Γ^b_{ak}) u^k`. -/
theorem canonMom_hermitianMomVecComp_comm (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a b : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D))
    (hΦ : ContDiffAt ℝ 3 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ q) :
    scalarVecComm (canonMom hbar Φ a) (hermitianMomVecComp hbar Φ b) ψ q =
      (Complex.I * (hbar : ℂ)) • ∑ k : Fin D, (Curvilinear.christoffelSecond Φ b a k q : ℂ) •
          symVecScalarOp (fun y ↦ toComplexVec (Curvilinear.contravariantBasis Φ k y))
            (canonMom hbar Φ b) ψ q +
        (((hbar ^ 2 / 2 : ℝ) : ℂ) * ψ q) • ∑ k : Fin D,
          (Curvilinear.partialDeriv b (fun y ↦ Curvilinear.christoffelSecond Φ b a k y) q : ℂ) •
            toComplexVec (Curvilinear.contravariantBasis Φ k q) := by
  have hψ1 := hψ.differentiableAt (by norm_num)
  rw [canonMom_hermitianMomVecComp_comm_sym hbar Φ a b ψ q hΦ hJ hψ]
  ext m
  have hterm (k : Fin D) : symVecScalarOp (fun y ↦ (Curvilinear.christoffelSecond Φ b a k y : ℂ) •
      toComplexVec (Curvilinear.contravariantBasis Φ k y)) (canonMom hbar Φ b) ψ q m =
      (Curvilinear.christoffelSecond Φ b a k q : ℂ) * symVecScalarOp (fun y ↦ toComplexVec
        (Curvilinear.contravariantBasis Φ k y)) (canonMom hbar Φ b) ψ q m + (2⁻¹ : ℂ) *
        (-Complex.I * (hbar : ℂ)) * (Curvilinear.partialDeriv b
          (fun y ↦ Curvilinear.christoffelSecond Φ b a k y) q : ℂ) * ψ q *
          (Curvilinear.contravariantBasis Φ k q m : ℂ) := by
    have hc : DifferentiableAt ℝ (fun y ↦ (Curvilinear.christoffelSecond Φ b a k y : ℂ)) q :=
      Complex.ofRealCLM.differentiableAt.comp q (diffAt_chris Φ hΦ hJ b a k)
    have hu := (cd2_contra_comp Φ hΦ hJ k m).differentiableAt (by norm_num)
    simp only [symVecScalarOp_apply, PiLp.smul_apply, smul_eq_mul, toComplexVec_apply]
    rw [show (fun y ↦ ψ y * ((Curvilinear.christoffelSecond Φ b a k y : ℂ) *
          (Curvilinear.contravariantBasis Φ k y m : ℂ))) = fun y ↦
        (ψ y * (Curvilinear.contravariantBasis Φ k y m : ℂ)) *
          (Curvilinear.christoffelSecond Φ b a k y : ℂ) from funext fun _ ↦ by ring,
      canonMom_mul hbar (hψ1.fun_mul hu) hc b,
      coordinateDeriv_ofReal (diffAt_chris Φ hΦ hJ b a k) b]; ring
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanSpaceC_sum_apply,
    toComplexVec_apply]
  simp_rw [hterm, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc _ = -(Complex.I ^ 2) * (hbar : ℂ) ^ 2 / 2 * (Curvilinear.partialDeriv b (fun y ↦
          Curvilinear.christoffelSecond Φ b a k y) q : ℂ) * ψ q *
          (Curvilinear.contravariantBasis Φ k q m : ℂ) := by ring
    _ = _ := by rw [Complex.I_sq]; push_cast; ring

end Commutators

/-! ### Concrete non-vacuity check in spherical coordinates at (1, π/2, π) -/

section SphericalNonVacuity

private lemma spherical_chris_r_theta (y : Euc 3) (hy0 : y 0 ≠ 0) (hy1 : Real.sin (y 1) ≠ 0) :
    Curvilinear.christoffelSecond sphericalMap 0 1 0 y = 0 ∧
      Curvilinear.christoffelSecond sphericalMap 0 1 1 y = -y 0 ∧
      Curvilinear.christoffelSecond sphericalMap 0 1 2 y = 0 := by
  have hd0 : DifferentiableAt ℝ (fun z : Euc 3 ↦ z 0) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
  have hdet := contDiff_sphericalEtheta.contDiffAt.differentiableAt (by norm_num) (x := y)
  have hd1 : DifferentiableAt ℝ (fun z : Euc 3 ↦ Real.sin (z 1)) y :=
    (funext fun z ↦ by
      change -sphericalEtheta z 2 = Real.sin (z 1); rw [sphericalEtheta_apply_two, neg_neg] :
        (fun z : Euc 3 ↦ -((EuclideanSpace.proj (𝕜 := ℝ) 2) (sphericalEtheta z))) =
        fun z ↦ Real.sin (z 1)) ▸
      ((EuclideanSpace.proj (𝕜 := ℝ) 2).differentiableAt.comp y hdet).neg
  have hdep := contDiff_sphericalEphi.contDiffAt.differentiableAt (by norm_num) (x := y)
  have hsmul_cd {f : Euc 3 → ℝ} {v : Euc 3 → Euc 3}
      (hf : DifferentiableAt ℝ f y) (hv : DifferentiableAt ℝ v y) :
      TauCeti.coordinateDeriv [1] (fun z ↦ f z • v z) y =
        Curvilinear.partialDeriv 1 f y • v y + f y • TauCeti.coordinateDeriv [1] v y := by
    have hev := congrArg (· (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
      (hf.hasFDerivAt.smul hv.hasFDerivAt).fderiv
    rw [show (fun z ↦ f z • v z) = f • v from rfl]
    simpa [Curvilinear.partialDeriv_eq_fderiv, TauCeti.coordinateDeriv_cons,
      TauCeti.coordinateDeriv_nil, add_comm] using hev
  rw [Curvilinear.christoffelSecond_def, Curvilinear.christoffelSecond_def,
    Curvilinear.christoffelSecond_def, contravariantBasis_sphericalMap_zero hy0 hy1,
    funext covariantBasis_sphericalMap_zero, funext covariantBasis_sphericalMap_one,
    funext covariantBasis_sphericalMap_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [coordinateDeriv_one_sphericalEr, inner_sphericalEr_sphericalEtheta]
  · rw [hsmul_cd hd0 hdet, Curvilinear.partialDeriv_coord, coordinateDeriv_one_sphericalEtheta,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right,
      inner_sphericalEr_sphericalEtheta, inner_sphericalEr_self]; simp
  · rw [hsmul_cd (hd0.fun_mul hd1) hdep, coordinateDeriv_one_sphericalEphi, smul_zero, add_zero,
      real_inner_smul_right, inner_sphericalEr_sphericalEphi, mul_zero]

/-- Concrete non-vacuity check on `sphericalMap` at `q₀ = (1, π/2, π)`:
the commutator hypotheses hold jointly, `canonMom_coordMul_comm` and `canonMom_canonMom_comm`
evaluate cleanly, and `∂_r Γ^r_{θθ}(q₀) = -1 ≠ 0` yields the nonzero term `ħ² / 2` in the
`z`-component of `[p_θ^H, vec_p_r^H] (1)`. -/
theorem sphericalMap_commutators_nonvacuous (hbar : ℝ) :
    let q₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), Real.pi / 2, Real.pi]
    ContDiffAt ℝ 3 sphericalMap q₀ ∧
      Curvilinear.jacobianDet sphericalMap q₀ = 1 ∧
      scalarComm (coordMul 0) (canonMom hbar sphericalMap 0) (fun _ ↦ (1 : ℂ)) q₀ =
        Complex.I * (hbar : ℂ) ∧
      scalarComm (canonMom hbar sphericalMap 1) (canonMom hbar sphericalMap 0)
        (fun _ ↦ (1 : ℂ)) q₀ = 0 ∧
      Curvilinear.partialDeriv 0
        (fun y ↦ Curvilinear.christoffelSecond sphericalMap 0 1 1 y) q₀ = -1 ∧
      (scalarVecComm (canonMom hbar sphericalMap 1) (hermitianMomVecComp hbar sphericalMap 0)
        (fun _ ↦ (1 : ℂ)) q₀ - (Complex.I * (hbar : ℂ)) • ∑ k : Fin 3,
          (Curvilinear.christoffelSecond sphericalMap 0 1 k q₀ : ℂ) •
            symVecScalarOp (fun y ↦ toComplexVec (Curvilinear.contravariantBasis sphericalMap k y))
              (canonMom hbar sphericalMap 0) (fun _ ↦ (1 : ℂ)) q₀) 2 =
        ((hbar ^ 2 / 2 : ℝ) : ℂ) := by
  intro q₀
  have hq0 : q₀ 0 = 1 := rfl; have hq1 : q₀ 1 = Real.pi / 2 := rfl
  have hr : q₀ 0 ≠ 0 := by rw [hq0]; norm_num
  have hsin : Real.sin (q₀ 1) = 1 := by rw [hq1, Real.sin_pi_div_two]
  have hθ : Real.sin (q₀ 1) ≠ 0 := by rw [hsin]; norm_num
  have hΦ : ContDiffAt ℝ 3 sphericalMap q₀ := contDiff_sphericalMap.contDiffAt.of_le (by norm_num)
  have hJval : Curvilinear.jacobianDet sphericalMap q₀ = 1 := by
    rw [jacobianDet_sphericalMap, hq0, hsin]; norm_num
  have hJ : Curvilinear.jacobianDet sphericalMap q₀ ≠ 0 := by rw [hJval]; norm_num
  have hψ : ContDiffAt ℝ 2 (fun _ : Euc 3 ↦ (1 : ℂ)) q₀ := contDiffAt_const
  have hchris_ev (k : Fin 3) :
      (fun y ↦ Curvilinear.christoffelSecond sphericalMap 0 1 k y) =ᶠ[nhds q₀]
        match k with | 0 => fun _ ↦ (0 : ℝ) | 1 => fun y ↦ -y 0 | 2 => fun _ ↦ (0 : ℝ) := by
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.eventually_ne hr,
      (Real.continuous_sin.comp
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).continuousAt.eventually_ne hθ] with y h0 h1
    rcases spherical_chris_r_theta y h0 h1 with ⟨c0, c1, c2⟩; fin_cases k <;> simp [c0, c1, c2]
  have hpd (k : Fin 3) : Curvilinear.partialDeriv 0
      (fun y ↦ Curvilinear.christoffelSecond sphericalMap 0 1 k y) q₀ =
      if k = 1 then -1 else 0 := by
    fin_cases k <;> rw [Curvilinear.partialDeriv_congr_eventuallyEq (hchris_ev _) 0]
    · rw [Curvilinear.partialDeriv_const]; simp
    · rw [Curvilinear.partialDeriv_neg, Curvilinear.partialDeriv_coord]; simp
    · rw [Curvilinear.partialDeriv_const]; simp
  refine ⟨hΦ, hJval, ?_, canonMom_canonMom_comm hbar sphericalMap 1 0 _ q₀ hΦ hJ hψ, hpd 1, ?_⟩
  · simpa using canonMom_coordMul_comm hbar sphericalMap 0 0 (fun _ ↦ (1 : ℂ)) q₀
      (hψ.differentiableAt (by norm_num))
  · rw [canonMom_hermitianMomVecComp_comm hbar sphericalMap 1 0 (fun _ ↦ (1 : ℂ)) q₀ hΦ hJ hψ,
      add_sub_cancel_left]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.sum_univ_three, hpd,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_neg,
      Complex.ofReal_one, mul_one, toComplexVec_apply,
      contravariantBasis_sphericalMap_one hr hθ, hq0, inv_one, one_smul]
    rw [sphericalEtheta_apply_two, hq1, Real.sin_pi_div_two]; simp

end SphericalNonVacuity

end Papers.arxiv_2606_24572

end
