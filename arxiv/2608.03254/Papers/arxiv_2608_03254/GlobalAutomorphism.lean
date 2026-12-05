module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "Cyclic-by-abelian
   counterexamples to the second and third Zassenhaus conjectures", arXiv:2608.03254v1,
   https://arxiv.org/abs/2608.03254v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03254.NuUnit
public import Papers.arxiv_2608_03254.UnitsCongruences

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Construction of the Global Automorphism `α_r ∈ Aut(ℤ[G_r])`

Formalization of Section 6 of Brecht F. Verbeken's paper (`arXiv:2608.03254v1`) under standard
Lean axioms: `β ∈ Aut(ℤ[G₃])` and `a_β`, `a_σ`, `γ ∈ Aut(Γ)` and its boundary action, the
central-involution pullback and two-lattice counterexample for `\eqref{eq:twolatticeintersection}`,
`Θ`, `θ`, `λ ∈ Aut(Λ)` with `a_λ` and `\label{lem:lambdaboundary}`, and the global
augmentation-preserving automorphism `α_r ∈ Aut(ℤ[G_r])` with `\label{prop:uniformity}`.

## Main declarations

- `betaAut`, `ratENG3`, `muG3Unit`, `nuG3RatUnit`, `aBetaUnit`, `betaAut_rat_eq_conj_aBeta`,
  `isCentral_betaAut`, `aSigmaUnit`, `qLambdaAut_sigmaLambda_eq_conj_aSigma`.
- `gammaToG3`, `gammaToG5`, `gammaToOmega`, `lambdaToOmega`, `gammaAut`, `sigmaLambda5Mod3`,
  `omegaBoundaryAut`, `gammaToOmega_gammaAut`.
- `counterexample_eq_twolatticeintersection`, `centralInvolutionPullback_two_lattice_exact`,
  `centralInvolutionPullback_two_lattice_subset`, `thetaAut`, `thetaMinusAut`, `lambdaAut`,
  `tUnitQLambda`, `aLambdaUnit`, `qLambdaAut_lambdaAut_eq_conj_aLambda`,
  `lambdaToLambda3Mod5_lambdaAut`, `lambdaToLambda5Mod3_lambdaAut`, `lambdaToOmega_lambdaAut`.
- `alphaAut`, `alphaAut_unique`, `isAugmentationPreserving_alphaAut`,
  `uniformity_integral_construction`.

## Source correspondence (`arXiv:2608.03254v1`)

- §6.1 (`\eqref{eq:beta}`–`\eqref{eq:gammaboundary}`): `betaAut`, `aBetaUnit`,
  `betaAut_rat_eq_conj_aBeta`, `isCentral_betaAut`, `aSigmaUnit`,
  `qLambdaAut_sigmaLambda_eq_conj_aSigma`, `gammaAut`, `omegaBoundaryAut`,
  `gammaToOmega_gammaAut`.
- §6.2 (`\label{lem:centralinvolutionpullback}`, `\eqref{eq:theta}`, `\eqref{eq:lambda}`,
  `\label{lem:lambdaboundary}`): `counterexample_eq_twolatticeintersection`,
  `centralInvolutionPullback_two_lattice_exact`, `centralInvolutionPullback_two_lattice_subset`,
  `thetaAut`, `thetaMinusAut`, `lambdaAut`, `aLambdaUnit`, `qLambdaAut_lambdaAut_eq_conj_aLambda`,
  `lambdaToLambda3Mod5_lambdaAut`, `lambdaToLambda5Mod3_lambdaAut`, `lambdaToOmega_lambdaAut`.
- §6.3 (`\eqref{eq:alpha}`, `\eqref{eq:alphaprojections}`, `\label{prop:uniformity}`):
  `alphaAut`, `mk_gamma_alphaAut`, `mk_lambda_alphaAut`, `mapDomainRingHom_toG3_alphaAut`,
  `mapDomainRingHom_toG5_alphaAut`, `alphaAut_unique`, `isAugmentationPreserving_alphaAut`,
  `uniformity_integral_construction`.

## Formalization Notes

- In `\label{lem:centralinvolutionpullback}` (`\eqref{eq:twolatticeintersection}`,
  `main.tex:1106-1110`), `2R ∩ R_± = 2R_±` fails in general (witnessed on `ℤ[C₂]` by
  `counterexample_eq_twolatticeintersection`); the sharp identities `2R ∩ R_± = 2𝔞_± ⊆ 2R_±`
  (`centralInvolutionPullback_two_lattice_exact`, `centralInvolutionPullback_two_lattice_subset`)
  suffice for all downstream gluing.
-/

public section

namespace Papers.arxiv_2608_03254

open MonoidAlgebra
open scoped TensorProduct

/-! ### Helper Lemmas -/

private lemma idempotent_combine_mul {R : Type*} [Ring R] {e₁ e₂ : R}
    (hc₁ : e₁ ∈ Set.center R) (hc₂ : e₂ ∈ Set.center R) (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0) (hsum : e₁ + e₂ = 1) {a₁ a₂ b₁ b₂ : R}
    (h₁ : a₁ * b₁ = 1) (h₂ : a₂ * b₂ = 1) : (e₁ * a₁ + e₂ * a₂) * (e₁ * b₁ + e₂ * b₂) = 1 := by
  have c1 := _root_.Semigroup.mem_center_iff.mp hc₁
  have c2 := _root_.Semigroup.mem_center_iff.mp hc₂
  calc (e₁ * a₁ + e₂ * a₂) * (e₁ * b₁ + e₂ * b₂)
    _ = e₁ * (a₁ * e₁) * b₁ + e₁ * (a₁ * e₂) * b₂ +
          e₂ * (a₂ * e₁) * b₁ + e₂ * (a₂ * e₂) * b₂ := by
        simp only [add_mul, mul_add, mul_assoc]; abel
    _ = (e₁ * e₁) * (a₁ * b₁) + (e₁ * e₂) * (a₁ * b₂) +
          (e₂ * e₁) * (a₂ * b₁) + (e₂ * e₂) * (a₂ * b₂) := by
        rw [c1 a₁, c2 a₁, c1 a₂, c2 a₂]; simp only [mul_assoc]
    _ = 1 := by simp [he₁, he₂, h12, h21, h₁, h₂, hsum]

private noncomputable def idempotentCombineUnit {R : Type*} [Ring R] {e₁ e₂ : R}
    (hc₁ : e₁ ∈ Set.center R) (hc₂ : e₂ ∈ Set.center R) (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0) (hsum : e₁ + e₂ = 1) (u v : Rˣ) : Rˣ where
  val := e₁ * (u : R) + e₂ * (v : R)
  inv := e₁ * (↑u⁻¹ : R) + e₂ * (↑v⁻¹ : R)
  val_inv := idempotent_combine_mul hc₁ hc₂ he₁ he₂ h12 h21 hsum u.mul_inv v.mul_inv
  inv_val := idempotent_combine_mul hc₁ hc₂ he₁ he₂ h12 h21 hsum u.inv_mul v.inv_mul

private lemma central_idem_mul_conj {R : Type*} [Ring R] {e : R}
    (hc : e ∈ Set.center R) (he : e * e = e) (a x b : R) :
    e * (a * x * b) = (e * a) * x * (e * b) := by
  have h := _root_.Semigroup.mem_center_iff.mp hc
  symm; calc (e * a) * x * (e * b)
    _ = e * (a * (x * e)) * b := by simp only [mul_assoc]
    _ = e * ((a * e) * x) * b := by rw [h x]; simp only [mul_assoc]
    _ = (e * e) * (a * x * b) := by rw [h a]; simp only [mul_assoc]
    _ = e * (a * x * b) := by rw [he]

private lemma mul_conj_symm_idempotentCombineUnit {R : Type*} [Ring R] {e₁ e₂ : R}
    (hc₁ : e₁ ∈ Set.center R) (hc₂ : e₂ ∈ Set.center R) (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0) (hsum : e₁ + e₂ = 1) (u v : Rˣ) (x : R) :
    let w := idempotentCombineUnit hc₁ hc₂ he₁ he₂ h12 h21 hsum u v
    e₁ * (RingEquiv.conj w).symm x = e₁ * (RingEquiv.conj u).symm x ∧
      e₂ * (RingEquiv.conj w).symm x = e₂ * (RingEquiv.conj v).symm x := by
  intro w
  have hw1 : e₁ * (w : R) = e₁ * u := by
    change e₁ * (e₁ * u + e₂ * v) = _; simp [mul_add, ← mul_assoc, he₁, h12]
  have hw1i : e₁ * (↑w⁻¹ : R) = e₁ * ↑u⁻¹ := by
    change e₁ * (e₁ * ↑u⁻¹ + e₂ * ↑v⁻¹) = _; simp [mul_add, ← mul_assoc, he₁, h12]
  have hw2 : e₂ * (w : R) = e₂ * v := by
    change e₂ * (e₁ * u + e₂ * v) = _; simp [mul_add, ← mul_assoc, h21, he₂]
  have hw2i : e₂ * (↑w⁻¹ : R) = e₂ * ↑v⁻¹ := by
    change e₂ * (e₁ * ↑u⁻¹ + e₂ * ↑v⁻¹) = _; simp [mul_add, ← mul_assoc, h21, he₂]
  exact ⟨by rw [RingEquiv.conj_symm_apply, RingEquiv.conj_symm_apply,
      central_idem_mul_conj hc₁ he₁, hw1i, hw1, ← central_idem_mul_conj hc₁ he₁],
    by rw [RingEquiv.conj_symm_apply, RingEquiv.conj_symm_apply,
      central_idem_mul_conj hc₂ he₂, hw2i, hw2, ← central_idem_mul_conj hc₂ he₂]⟩

private lemma eq_of_idempotent_parts {R : Type*} [Ring R] {e₁ e₂ : R} (hsum : e₁ + e₂ = 1)
    {x y : R} (h1 : e₁ * x = e₁ * y) (h2 : e₂ * x = e₂ * y) : x = y := by
  calc x = (e₁ + e₂) * x := by rw [hsum, one_mul]
    _ = e₁ * y + e₂ * y := by rw [add_mul, h1, h2]
    _ = y := by rw [← add_mul, hsum, one_mul]

private lemma mapDomainRingHom_smul {R X Y : Type*} [CommRing R] [Group X] [Group Y]
    (φ : X →* Y) (c : R) (v : MonoidAlgebra R X) :
    mapDomainRingHom R φ (c • v) = c • mapDomainRingHom R φ v :=
  map_smul (mapDomainAlgHom R R φ) c v

private lemma hom_aut_symm {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (α : A ≃+* A) (β : B ≃+* B) (h : ∀ a, f (α a) = β (f a)) (a : A) :
    f (α.symm a) = β.symm (f a) :=
  β.injective <| by rw [β.apply_symm_apply, ← h, α.apply_symm_apply]

private noncomputable def zLambdaCombineUnit (r : ℕ) (v : (ℚ ⊗[ℤ] LambdaRing r)ˣ) :
    (ℚ ⊗[ℤ] LambdaRing r)ˣ :=
  idempotentCombineUnit (Ring.plusIdempotent_mem_center (zLambda r))
    (Ring.minusIdempotent_mem_center (zLambda r)) (Ring.plusIdempotent_mul_self (zLambda r))
    (Ring.minusIdempotent_mul_self (zLambda r))
    (Ring.plusIdempotent_mul_minusIdempotent (zLambda r))
    (Ring.minusIdempotent_mul_plusIdempotent (zLambda r))
    (Ring.plusIdempotent_add_minusIdempotent (zLambda r)) 1 v

private lemma eq_conj_symm_zLambdaCombineUnit (r : ℕ) (v : (ℚ ⊗[ℤ] LambdaRing r)ˣ)
    {x y : ℚ ⊗[ℤ] LambdaRing r}
    (hp : Ring.plusIdempotent (zLambda r) * y = Ring.plusIdempotent (zLambda r) * x)
    (hm : Ring.minusIdempotent (zLambda r) * y =
      Ring.minusIdempotent (zLambda r) * (RingEquiv.conj v).symm x) :
    y = (RingEquiv.conj (zLambdaCombineUnit r v)).symm x := by
  have hc := mul_conj_symm_idempotentCombineUnit (Ring.plusIdempotent_mem_center (zLambda r))
    (Ring.minusIdempotent_mem_center (zLambda r)) (Ring.plusIdempotent_mul_self (zLambda r))
    (Ring.minusIdempotent_mul_self (zLambda r))
    (Ring.plusIdempotent_mul_minusIdempotent (zLambda r))
    (Ring.minusIdempotent_mul_plusIdempotent (zLambda r))
    (Ring.plusIdempotent_add_minusIdempotent (zLambda r)) 1 v x
  exact eq_of_idempotent_parts (Ring.plusIdempotent_add_minusIdempotent (zLambda r))
    (by rw [hp]; simpa [zLambdaCombineUnit] using hc.1.symm) (hm.trans hc.2.symm)

/-! ### 1. Automorphism `β` of `ℤ[G₃]` (`\eqref{eq:beta}`) and `a_β` (`\eqref{eq:abeta}`) -/

/-- Automorphism `β ∈ Aut(ℤ[G₃])` (`\eqref{eq:beta}`) glued from `σ_H` on `ℤ[H]` and
`conj(ν^3)` on `Λ₃` along `g3StandardPullbackEquiv r`. -/
noncomputable def betaAut (r : ℕ) :
    MonoidAlgebra ℤ (G3Group r) ≃+* MonoidAlgebra ℤ (G3Group r) :=
  RingEquiv.glueViaPullback (g3StandardPullbackEquiv r) (mapDomainRingEquiv ℤ (sigmaH r))
    (RingEquiv.conj (nuLambda3Unit r)).symm
    (fun _ _ h ↦ hToHMod3_sigmaH_eq_lambda3ToHMod3_conj_symm_nuLambda3Unit r h)
    (fun _ _ h ↦ by
      rw [RingEquiv.symm_symm]
      exact hToHMod3_sigmaH_symm_eq_lambda3ToHMod3_conj_nuLambda3Unit r h)

/-- Projection of `betaAut r` along `g3ToHHom r : G₃ →* H` equals `σ_H`. -/
theorem mapDomainRingHom_g3ToHHom_betaAut (r : ℕ) (a : MonoidAlgebra ℤ (G3Group r)) :
    mapDomainRingHom ℤ (g3ToHHom r) (betaAut r a) =
      mapDomainRingEquiv ℤ (sigmaH r) (mapDomainRingHom ℤ (g3ToHHom r) a) := by
  rw [← pullbackFst_g3StandardPullbackEquiv, ← pullbackFst_g3StandardPullbackEquiv]
  exact RingEquiv.pullbackFst_glueViaPullback (g3StandardPullbackEquiv r) _ _ _ _ a

@[simp] theorem mk_lambda3_betaAut (r : ℕ) (a : MonoidAlgebra ℤ (G3Group r)) :
    Ideal.Quotient.mk (Ideal.span {subgroupNorm ℤ (g3NSubgroup r)}) (betaAut r a) =
      (RingEquiv.conj (nuLambda3Unit r)).symm
        (Ideal.Quotient.mk (Ideal.span {subgroupNorm ℤ (g3NSubgroup r)}) a) := by
  rw [← pullbackSnd_g3StandardPullbackEquiv, ← pullbackSnd_g3StandardPullbackEquiv]
  exact RingEquiv.pullbackSnd_glueViaPullback (g3StandardPullbackEquiv r) _ _ _ _ a

/-- Rational central idempotent `e_N = (1 / 3) • N̂` in `ℚ[G₃]`. -/
noncomputable def ratENG3 (r : ℕ) : MonoidAlgebra ℚ (G3Group r) :=
  (1 / 3 : ℚ) • subgroupNorm ℚ (g3NSubgroup r)
theorem ratENG3_def (r : ℕ) :
    ratENG3 r = (1 / 3 : ℚ) • subgroupNorm ℚ (g3NSubgroup r) := by rfl

/-- `ratENG3 r` lies in `Set.center (ℚ[G₃])`. -/
theorem ratENG3_mem_center (r : ℕ) :
    ratENG3 r ∈ Set.center (MonoidAlgebra ℚ (G3Group r)) := by
  rw [ratENG3_def, _root_.Semigroup.mem_center_iff]; intro a
  rw [smul_mul_assoc, mul_smul_comm,
    _root_.Semigroup.mem_center_iff.mp (subgroupNorm_mem_center ℚ (g3NSubgroup r)) a]

/-- `ratENG3 r` is idempotent in `ℚ[G₃]`. -/
@[simp] theorem ratENG3_mul_self (r : ℕ) : ratENG3 r * ratENG3 r = ratENG3 r := by
  rw [ratENG3_def, smul_mul_smul_comm, subgroupNorm_mul_self, natCard_g3NSubgroup r,
    ← Nat.cast_smul_eq_nsmul ℚ 3, smul_smul]; norm_num

private def sectionHToG3 (r : ℕ) : HGroup r →* G3Group r :=
  SemidirectProduct.map { toFun := fun q ↦ (1, q), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    (MonoidHom.id W) (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))

private lemma mapDomainRingHom_g3ToHHom_ratENG3 (r : ℕ) :
    mapDomainRingHom ℚ (g3ToHHom r) (ratENG3 r) = 1 := by
  rw [ratENG3_def, mapDomainRingHom_smul, subgroupNorm_def, map_sum]
  have hterm : ∀ x : g3NSubgroup r,
      mapDomainRingHom ℚ (g3ToHHom r) (single (x : G3Group r) (1 : ℚ)) = 1 := fun x ↦ by
    rw [mapDomainRingHom_apply, mapDomain_single,
      show g3ToHHom r x.1 = 1 from MonoidHom.mem_ker.mp (g3NSubgroup_def r ▸ x.2), one_def]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, natCard_g3NSubgroup r, ← Nat.cast_smul_eq_nsmul ℚ 3, smul_smul]
  norm_num

private lemma ratENG3_mul_eq_ratENG3_mul_section (r : ℕ) (a : MonoidAlgebra ℚ (G3Group r)) :
    ratENG3 r * a = ratENG3 r * mapDomainRingHom ℚ (sectionHToG3 r)
      (mapDomainRingHom ℚ (g3ToHHom r) a) := by
  induction a using induction_linear with
  | zero => simp | add _ _ ha hb => rw [mul_add, map_add, map_add, mul_add, ha, hb]
  | single g c =>
    let n : G3Group r := SemidirectProduct.inl (g.left.1, 1)
    have hn : n ∈ g3NSubgroup r := by simp [n]
    have hg : g = n * sectionHToG3 r (g3ToHHom r g) := by ext <;> simp [n, sectionHToG3]
    have hns : single g c = single n (1 : ℚ) * single (sectionHToG3 r (g3ToHHom r g)) c := by
      rw [single_mul_single, one_mul, ← hg]
    have hmul : ratENG3 r * single n (1 : ℚ) = ratENG3 r := by
      rw [← _root_.Semigroup.mem_center_iff.mp (ratENG3_mem_center r) (single n 1), ratENG3_def,
        mul_smul_comm, single_mul_subgroupNorm hn]
    conv_lhs => rw [hns]
    rw [← mul_assoc, hmul, mapDomainRingHom_apply, mapDomainRingHom_apply, mapDomain_single,
      mapDomain_single]

/-- `ratENG3 r * a = 0` iff `mapDomainRingHom ℚ (g3ToHHom r) a = 0`. -/
theorem ratENG3_mul_eq_zero_iff (r : ℕ) (a : MonoidAlgebra ℚ (G3Group r)) :
    ratENG3 r * a = 0 ↔ mapDomainRingHom ℚ (g3ToHHom r) a = 0 :=
  ⟨fun h ↦ by
      have h1 := congrArg (mapDomainRingHom ℚ (g3ToHHom r)) h
      rwa [map_mul, map_zero, mapDomainRingHom_g3ToHHom_ratENG3, one_mul] at h1,
    fun h ↦ by rw [ratENG3_mul_eq_ratENG3_mul_section, h, map_zero, mul_zero]⟩

/-- Unit `μ ∈ (ℚ[G₃])ˣ`. -/
noncomputable def muG3Unit (r : ℕ) : (MonoidAlgebra ℚ (G3Group r))ˣ :=
  muUnitIn ℚ (SemidirectProduct.inr : W →* G3Group r)
/-- Unit `ν³ ∈ (ℚ[G₃])ˣ`. -/
noncomputable def nuG3RatUnit (r : ℕ) : (MonoidAlgebra ℚ (G3Group r))ˣ :=
  Units.map (intToRatRingHom (G3Group r) : _ →* _) (nuG3Unit r ^ 3)
/-- Rational implementer `a_β = e_N μ + (1 - e_N) ν³ ∈ (ℚ[G₃])ˣ` (`\eqref{eq:abeta}`). -/
noncomputable def aBetaUnit (r : ℕ) : (MonoidAlgebra ℚ (G3Group r))ˣ :=
  idempotentCombineUnit (ratENG3_mem_center r)
    (sub_mem_center Set.one_mem_center (ratENG3_mem_center r)) (ratENG3_mul_self r)
    (by simp [sub_mul, mul_sub]) (by rw [mul_sub, mul_one, ratENG3_mul_self, sub_self])
    (by rw [sub_mul, one_mul, ratENG3_mul_self, sub_self]) (add_sub_cancel _ _)
    (muG3Unit r) (nuG3RatUnit r)
@[simp] theorem coe_aBetaUnit (r : ℕ) :
    (aBetaUnit r : MonoidAlgebra ℚ (G3Group r)) =
      ratENG3 r * (muG3Unit r : MonoidAlgebra ℚ (G3Group r)) +
        (1 - ratENG3 r) * (nuG3RatUnit r : MonoidAlgebra ℚ (G3Group r)) := by rfl

private lemma mapDomainRingHom_muElement {X Y : Type*} [Group X] [Group Y]
    (φ : X →* Y) (w : X) : mapDomainRingHom ℚ φ (muElement ℚ w) = muElement ℚ (φ w) := by
  have hh : mapDomainRingHom ℚ φ (halfIdem ℚ (w ^ 4)) = halfIdem ℚ (φ w ^ 4) := by
    rw [halfIdem_def, halfIdem_def, mapDomainRingHom_smul, map_add, map_one,
      mapDomainRingHom_apply, mapDomain_single, map_pow]
  have hs : mapDomainRingHom ℚ φ (wSumElem ℚ w) = wSumElem ℚ (φ w) := by
    rw [wSumElem_def, wSumElem_def, map_add, mapDomainRingHom_apply, mapDomain_single,
      mapDomainRingHom_apply, mapDomain_single, map_inv]
  rw [muElement_def, muElement_def, map_add, map_mul, map_sub, map_one, hh, hs]

private lemma mapDomainRingHom_g3ToHHom_intToRat (r : ℕ) (a : MonoidAlgebra ℤ (G3Group r)) :
    mapDomainRingHom ℚ (g3ToHHom r) (intToRatRingHom (G3Group r) a) =
      intToRatRingHom (HGroup r) (mapDomainRingHom ℤ (g3ToHHom r) a) := by
  induction a using induction_linear with
  | zero => simp | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single g c => simp [mapDomainRingHom_apply, intToRatRingHom_single]

private lemma intToRatRingHom_mapDomainRingEquiv_sigmaH (r : ℕ) (a : MonoidAlgebra ℤ (HGroup r)) :
    intToRatRingHom (HGroup r) (mapDomainRingEquiv ℤ (sigmaH r) a) =
      mapDomainRingEquiv ℚ (sigmaH r) (intToRatRingHom (HGroup r) a) := by
  induction a using induction_linear with
  | zero => simp | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single h c => simp [intToRatRingHom_single]

/-- On `ℚ[G₃]`, `β` is inner conjugation by `a_β` (`\eqref{eq:abeta}`). -/
theorem betaAut_rat_eq_conj_aBeta (r : ℕ) (a : MonoidAlgebra ℤ (G3Group r)) :
    intToRatRingHom (G3Group r) (betaAut r a) =
      (RingEquiv.conj (aBetaUnit r)).symm (intToRatRingHom (G3Group r) a) := by
  let x := intToRatRingHom (G3Group r) a
  let y := intToRatRingHom (G3Group r) (betaAut r a)
  have hcomb : ratENG3 r * (RingEquiv.conj (aBetaUnit r)).symm x =
        ratENG3 r * (RingEquiv.conj (muG3Unit r)).symm x ∧
      (1 - ratENG3 r) * (RingEquiv.conj (aBetaUnit r)).symm x =
        (1 - ratENG3 r) * (RingEquiv.conj (nuG3RatUnit r)).symm x :=
    mul_conj_symm_idempotentCombineUnit (ratENG3_mem_center r)
      (sub_mem_center Set.one_mem_center (ratENG3_mem_center r)) (ratENG3_mul_self r)
      (by simp [sub_mul, mul_sub]) (by rw [mul_sub, mul_one, ratENG3_mul_self, sub_self])
      (by rw [sub_mul, one_mul, ratENG3_mul_self, sub_self]) (add_sub_cancel _ _)
      (muG3Unit r) (nuG3RatUnit r) x
  have h1 : ratENG3 r * y = ratENG3 r * (RingEquiv.conj (muG3Unit r)).symm x := by
    rw [← sub_eq_zero, ← mul_sub, ratENG3_mul_eq_zero_iff, map_sub, sub_eq_zero]
    have hmu : mapDomainRingHom ℚ (g3ToHHom r) (muG3Unit r : _) = (muUnitH ℚ r : _) := by
      rw [muG3Unit, coe_muUnitIn, mapDomainRingHom_muElement, coe_muUnitH]; congr 1; ext <;> simp
    have hmui :
        mapDomainRingHom ℚ (g3ToHHom r) (↑(muG3Unit r)⁻¹ : _) = (↑(muUnitH ℚ r)⁻¹ : _) := by
      have hm := congrArg (fun z ↦ (↑(muUnitH ℚ r)⁻¹ : MonoidAlgebra ℚ (HGroup r)) * z)
        (show (muUnitH ℚ r : _) * mapDomainRingHom ℚ (g3ToHHom r) (↑(muG3Unit r)⁻¹ : _) = 1 by
          rw [← hmu, ← map_mul, Units.mul_inv, map_one])
      rwa [← mul_assoc, Units.inv_mul, one_mul, mul_one] at hm
    change mapDomainRingHom ℚ (g3ToHHom r) (intToRatRingHom (G3Group r) (betaAut r a)) = _
    rw [mapDomainRingHom_g3ToHHom_intToRat, mapDomainRingHom_g3ToHHom_betaAut,
      intToRatRingHom_mapDomainRingEquiv_sigmaH, ← mapDomainRingHom_g3ToHHom_intToRat,
      mapDomainRingEquiv_sigmaH_eq_conj_in ℚ r, RingEquiv.conj_symm_apply,
      RingEquiv.conj_symm_apply, map_mul, map_mul, hmu, hmui]
  have h2 : (1 - ratENG3 r) * y = (1 - ratENG3 r) * (RingEquiv.conj (nuG3RatUnit r)).symm x := by
    have hmk : Ideal.Quotient.mk (Ideal.span {subgroupNorm ℤ (g3NSubgroup r)})
        (betaAut r a - (RingEquiv.conj (nuG3Unit r ^ 3)).symm a) = 0 := by
      rw [map_sub, mk_lambda3_betaAut, RingEquiv.conj_symm_apply, RingEquiv.conj_symm_apply,
        map_mul, map_mul, nuLambda3Unit_def, ← map_inv, Units.coe_map, Units.coe_map]
      exact sub_self _
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
    have hnorm : intToRatRingHom (G3Group r) (subgroupNorm ℤ (g3NSubgroup r)) =
        (3 : ℚ) • ratENG3 r := by
      rw [ratENG3_def, smul_smul, show (3 : ℚ) * (1 / 3 : ℚ) = 1 by norm_num, one_smul,
        subgroupNorm_def, subgroupNorm_def, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [intToRatRingHom_single, Int.cast_one]
    have hdiff : y - (RingEquiv.conj (nuG3RatUnit r)).symm x =
        intToRatRingHom (G3Group r) b * ((3 : ℚ) • ratENG3 r) := by
      have hrat := congrArg (intToRatRingHom (G3Group r)) hb
      rw [map_mul, hnorm, map_sub, RingEquiv.conj_symm_apply, map_mul, map_mul] at hrat
      rw [RingEquiv.conj_symm_apply]; simpa [y, x, nuG3RatUnit] using hrat.symm
    rw [← sub_eq_zero, ← mul_sub, hdiff, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      ← _root_.Semigroup.mem_center_iff.mp
        (sub_mem_center Set.one_mem_center (ratENG3_mem_center r)) _,
      mul_assoc, show (1 - ratENG3 r) * ratENG3 r = 0 by
        rw [sub_mul, one_mul, ratENG3_mul_self, sub_self], mul_zero, smul_zero]
  exact eq_of_idempotent_parts (add_sub_cancel (ratENG3 r) 1)
    (h1.trans hcomb.1.symm) (h2.trans hcomb.2.symm)

/-- `β ∈ Aut(ℤ[G₃])` is central (fixes `Set.center (ℤ[G₃])` pointwise). -/
theorem isCentral_betaAut (r : ℕ) : (betaAut r).IsCentral := by
  rw [RingEquiv.isCentral_iff]; intro z hz
  have hz_rat : intToRatRingHom (G3Group r) z ∈ Set.center (MonoidAlgebra ℚ (G3Group r)) := by
    rw [_root_.Semigroup.mem_center_iff]; intro w
    induction w using induction_linear with
    | zero => simp | add _ _ ha hb => rw [add_mul, mul_add, ha, hb]
    | single g q =>
      have hsq : single g q = q • intToRatRingHom (G3Group r) (single g 1) := by
        simp [intToRatRingHom_single, smul_single]
      rw [hsq, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul,
        _root_.Semigroup.mem_center_iff.mp hz (single g 1)]
  apply intToRatRingHom_injective (G3Group r)
  rw [betaAut_rat_eq_conj_aBeta]
  exact RingEquiv.isCentral_iff.mp (RingEquiv.isCentral_conj (aBetaUnit r)).symm _ hz_rat

/-! ### 2. Rational Implementer `a_σ` (`\eqref{eq:asigma}`) -/

/-- Rational implementer `a_σ = e_+ + e_- u v ∈ (ℚ ⊗[ℤ] Λ)ˣ` (`\eqref{eq:asigma}`). -/
noncomputable def aSigmaUnit (r : ℕ) : (ℚ ⊗[ℤ] LambdaRing r)ˣ :=
  zLambdaCombineUnit r (uUnitQLambda r * vUnitQLambda r)
@[simp] theorem coe_aSigmaUnit (r : ℕ) :
    (aSigmaUnit r : ℚ ⊗[ℤ] LambdaRing r) =
      Ring.plusIdempotent (zLambda r) +
        Ring.minusIdempotent (zLambda r) *
          ((uUnitQLambda r : ℚ ⊗[ℤ] LambdaRing r) * (vUnitQLambda r : ℚ ⊗[ℤ] LambdaRing r)) := by
  change Ring.plusIdempotent (zLambda r) * 1 +
    Ring.minusIdempotent (zLambda r) * ((uUnitQLambda r : _) * (vUnitQLambda r : _)) = _
  rw [mul_one]

private lemma epsUV_apply (r : ℕ) (y : LambdaRing r) : epsUV r y = epsU r (epsV r y) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y; exact epsUV_mk r a

/-- On `ℚ ⊗[ℤ] Λ`, `σ_Λ` is conjugation by `a_σ` (`\eqref{eq:asigma}`). -/
theorem qLambdaAut_sigmaLambda_eq_conj_aSigma (r : ℕ) :
    qLambdaAut (sigmaLambda r) = (RingEquiv.conj (aSigmaUnit r)).symm := by
  ext x
  have huv : (RingEquiv.conj (uUnitQLambda r * vUnitQLambda r)).symm x =
      qLambdaAut (epsUV r) x := by
    have hmul : (RingEquiv.conj (uUnitQLambda r * vUnitQLambda r)).symm x =
        (RingEquiv.conj (vUnitQLambda r)).symm ((RingEquiv.conj (uUnitQLambda r)).symm x) := by
      simp [RingEquiv.conj_symm_apply, mul_assoc]
    rw [hmul, u_conj_on_qLambda, v_conj_on_qLambda]
    refine TensorProduct.inductionOn x (fun q y ↦ ?_)
      (fun _ _ ha hb ↦ by rw [map_add, map_add, map_add, ha, hb])
    rw [qLambdaAut_tmul, qLambdaAut_tmul, qLambdaAut_tmul, epsUV_apply, epsU_epsV]
  exact eq_conj_symm_zLambdaCombineUnit r (uUnitQLambda r * vUnitQLambda r)
    (sigma_qLambda_eq_self_on_plus r x) (by rw [sigma_qLambda_eq_epsUV_on_minus, ← huv])

/-! ### 3. Automorphism `γ` of `Γ` (`\eqref{eq:gamma}`) and Boundary Action -/

/-- Canonical projection `Γ →+* ℤ[G₃]` from `Γ ≃+* ℤ[G₃] ×_{ℤ[H]} ℤ[G₅]`. -/
noncomputable def gammaToG3 (r : ℕ) : GammaRing r →+* MonoidAlgebra ℤ (G3Group r) :=
  ((mapDomainRingHom ℤ (g3ToHHom r)).pullbackFst (mapDomainRingHom ℤ (g5ToHHom r))).comp
    (gammaPullbackEquiv r).toRingHom
/-- Canonical projection `Γ →+* ℤ[G₅]` from `Γ ≃+* ℤ[G₃] ×_{ℤ[H]} ℤ[G₅]`. -/
noncomputable def gammaToG5 (r : ℕ) : GammaRing r →+* MonoidAlgebra ℤ (G5Group r) :=
  ((mapDomainRingHom ℤ (g3ToHHom r)).pullbackSnd (mapDomainRingHom ℤ (g5ToHHom r))).comp
    (gammaPullbackEquiv r).toRingHom
@[simp, grind =] theorem gammaToG3_mk (r : ℕ) (a : IntG r) :
    gammaToG3 r (Ideal.Quotient.mk (idealI r) a) = mapDomainRingHom ℤ (toG3Hom r) a :=
  pullbackFst_gammaPullbackEquiv_mk r a
@[simp, grind =] theorem gammaToG5_mk (r : ℕ) (a : IntG r) :
    gammaToG5 r (Ideal.Quotient.mk (idealI r) a) = mapDomainRingHom ℤ (toG5Hom r) a :=
  pullbackSnd_gammaPullbackEquiv_mk r a

/-- Canonical boundary quotient homomorphism `Γ →+* Ω`. -/
noncomputable def gammaToOmega (r : ℕ) : GammaRing r →+* OmegaRing r :=
  Ideal.quotientMapSupLeft (idealI r) (idealJ r)
/-- Canonical boundary quotient homomorphism `Λ →+* Ω`. -/
noncomputable def lambdaToOmega (r : ℕ) : LambdaRing r →+* OmegaRing r :=
  Ideal.quotientMapSupRight (idealI r) (idealJ r)
@[simp, grind =] theorem gammaToOmega_mk (r : ℕ) (a : IntG r) :
    gammaToOmega r (Ideal.Quotient.mk (idealI r) a) =
      Ideal.Quotient.mk (idealI r ⊔ idealJ r) a :=
  Ideal.quotientMapSupLeft_mk (idealI r) (idealJ r) a
@[simp, grind =] theorem lambdaToOmega_mk (r : ℕ) (a : IntG r) :
    lambdaToOmega r (Ideal.Quotient.mk (idealJ r) a) =
      Ideal.Quotient.mk (idealI r ⊔ idealJ r) a :=
  Ideal.quotientMapSupRight_mk (idealI r) (idealJ r) a

private lemma mapDomainRingHom_g5ToHHom_sigmaG5 (r : ℕ) (y : MonoidAlgebra ℤ (G5Group r)) :
    mapDomainRingHom ℤ (g5ToHHom r) (mapDomainRingEquiv ℤ (sigmaG5 r) y) =
      mapDomainRingEquiv ℤ (sigmaH r) (mapDomainRingHom ℤ (g5ToHHom r) y) := by
  induction y using induction_linear with
  | zero => simp | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single g c => simp [mapDomainRingHom_apply]

/-- Automorphism `γ ∈ Aut(Γ)` (`\eqref{eq:gamma}`) glued from `β` on `ℤ[G₃]` and `σ` on `ℤ[G₅]`.
-/
noncomputable def gammaAut (r : ℕ) : GammaRing r ≃+* GammaRing r :=
  RingEquiv.glueViaPullback (gammaPullbackEquiv r) (betaAut r) (mapDomainRingEquiv ℤ (sigmaG5 r))
    (fun _ _ hxy ↦ by
      rw [mapDomainRingHom_g3ToHHom_betaAut, mapDomainRingHom_g5ToHHom_sigmaG5, hxy])
    (fun x y hxy ↦ by
      rw [hom_aut_symm _ (betaAut r) (mapDomainRingEquiv ℤ (sigmaH r))
          (mapDomainRingHom_g3ToHHom_betaAut r) x,
        hom_aut_symm _ (mapDomainRingEquiv ℤ (sigmaG5 r)) (mapDomainRingEquiv ℤ (sigmaH r))
          (mapDomainRingHom_g5ToHHom_sigmaG5 r) y, hxy])

@[simp] theorem gammaToG3_gammaAut (r : ℕ) (x : GammaRing r) :
    gammaToG3 r (gammaAut r x) = betaAut r (gammaToG3 r x) :=
  RingEquiv.pullbackFst_glueViaPullback (gammaPullbackEquiv r) (betaAut r)
    (mapDomainRingEquiv ℤ (sigmaG5 r)) _ _ x
@[simp] theorem gammaToG5_gammaAut (r : ℕ) (x : GammaRing r) :
    gammaToG5 r (gammaAut r x) = mapDomainRingEquiv ℤ (sigmaG5 r) (gammaToG5 r x) :=
  RingEquiv.pullbackSnd_glueViaPullback (gammaPullbackEquiv r) (betaAut r)
    (mapDomainRingEquiv ℤ (sigmaG5 r)) _ _ x

private lemma mapDomainRingEquiv_sigmaG5_involutive (r : ℕ) (a : MonoidAlgebra ℤ (G5Group r)) :
    mapDomainRingEquiv ℤ (sigmaG5 r) (mapDomainRingEquiv ℤ (sigmaG5 r) a) = a := by
  induction a using induction_linear with
  | zero => simp | add _ _ ha hb => rw [map_add, map_add, ha, hb]
  | single g c => simp [show sigmaG5 r (sigmaG5 r g) = g by ext <;> simp]

private lemma mapDomainRingEquiv_sigmaG5_norm (r : ℕ) :
    mapDomainRingEquiv ℤ (sigmaG5 r) (subgroupNorm ℤ (g5MSubgroup r)) =
      subgroupNorm ℤ (g5MSubgroup r) := by
  rw [subgroupNorm_def, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ by
    rw [mapDomainRingEquiv_single,
      show sigmaG5 r g.1 = g.1 by ext <;> simp [((mem_g5MSubgroup_iff r g.1).mp g.2).2]]

/-- Involutive automorphism of `Λ₅ / 3Λ₅` induced by `sigmaG5 r`. -/
noncomputable def sigmaLambda5Mod3 (r : ℕ) : Lambda5Mod3 r ≃+* Lambda5Mod3 r :=
  let e5 := mapDomainRingEquiv ℤ (sigmaG5 r)
  let h5 : Lambda5Ring r →+* Lambda5Ring r :=
    Ideal.quotientMap (Ideal.span {subgroupNorm ℤ (g5MSubgroup r)}) e5.toRingHom <| by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      change e5 (subgroupNorm ℤ (g5MSubgroup r)) ∈ _
      rw [mapDomainRingEquiv_sigmaG5_norm]; exact Ideal.mem_span_singleton_self _
  let h3 : Lambda5Mod3 r →+* Lambda5Mod3 r :=
    Ideal.quotientMap (Ideal.span {(3 : Lambda5Ring r)}) h5 <| by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_ofNat]
      exact Ideal.mem_span_singleton_self _
  have hinv : h3.comp h3 = RingHom.id (Lambda5Mod3 r) :=
    Ideal.Quotient.ringHom_ext <| Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply, h3, h5, Ideal.quotientMap_mk,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e5, mapDomainRingEquiv_sigmaG5_involutive]
  RingEquiv.ofRingHom h3 h3 hinv hinv

@[simp] theorem sigmaLambda5Mod3_symm (r : ℕ) :
    (sigmaLambda5Mod3 r).symm = sigmaLambda5Mod3 r := by rfl
@[simp] theorem sigmaLambda5Mod3_lambda5ToMod3_mk (r : ℕ) (a : MonoidAlgebra ℤ (G5Group r)) :
    sigmaLambda5Mod3 r (lambda5ToMod3 r
        (Ideal.Quotient.mk (Ideal.span {subgroupNorm ℤ (g5MSubgroup r)}) a)) =
      lambda5ToMod3 r (Ideal.Quotient.mk (Ideal.span {subgroupNorm ℤ (g5MSubgroup r)})
        (mapDomainRingEquiv ℤ (sigmaG5 r) a)) := by
  rw [sigmaLambda5Mod3, lambda5ToMod3_def, RingEquiv.ofRingHom_apply, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk]; rfl
@[simp] theorem sigmaLambda5Mod3_toLambda5Mod3 (r : ℕ) (a : IntG r) :
    sigmaLambda5Mod3 r (toLambda5Mod3 r a) =
      toLambda5Mod3 r (mapDomainRingEquiv ℤ (sigma r) a) := by
  have hcomp : mapDomainRingEquiv ℤ (sigmaG5 r) (mapDomainRingHom ℤ (toG5Hom r) a) =
      mapDomainRingHom ℤ (toG5Hom r) (mapDomainRingEquiv ℤ (sigma r) a) := by
    induction a using induction_linear with
    | zero => simp | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | single g c => simp [mapDomainRingHom_apply]
  rw [toLambda5Mod3_def, RingHom.comp_apply, RingHom.comp_apply,
    sigmaLambda5Mod3_lambda5ToMod3_mk, hcomp, RingHom.comp_apply, RingHom.comp_apply]

/-- Boundary automorphism of `Ω ≃+* (Λ₃ / 5Λ₃) × (Λ₅ / 3Λ₅)` acting as `id` on `Λ₃ / 5Λ₃` and
as `sigmaLambda5Mod3 r` on `Λ₅ / 3Λ₅`. -/
noncomputable def omegaBoundaryAut (r : ℕ) : OmegaRing r ≃+* OmegaRing r :=
  (omegaSplittingEquiv r).trans
    ((RingEquiv.prodCongr (RingEquiv.refl (Lambda3Mod5 r)) (sigmaLambda5Mod3 r)).trans
      (omegaSplittingEquiv r).symm)
@[simp] theorem omegaToLambda3Mod5_omegaBoundaryAut (r : ℕ) (x : OmegaRing r) :
    omegaToLambda3Mod5 r (omegaBoundaryAut r x) = omegaToLambda3Mod5 r x := by
  rw [← omegaSplittingEquiv_fst, omegaBoundaryAut, RingEquiv.trans_apply, RingEquiv.trans_apply,
    RingEquiv.apply_symm_apply]; exact omegaSplittingEquiv_fst r x
@[simp] theorem omegaToLambda5Mod3_omegaBoundaryAut (r : ℕ) (x : OmegaRing r) :
    omegaToLambda5Mod3 r (omegaBoundaryAut r x) =
      sigmaLambda5Mod3 r (omegaToLambda5Mod3 r x) := by
  rw [← omegaSplittingEquiv_snd, omegaBoundaryAut, RingEquiv.trans_apply, RingEquiv.trans_apply,
    RingEquiv.apply_symm_apply]
  exact congrArg (sigmaLambda5Mod3 r) (omegaSplittingEquiv_snd r x)

/-- Boundary action of `γ` on `Ω` (`\eqref{eq:gammaboundary}`). -/
theorem gammaToOmega_gammaAut (r : ℕ) (x : GammaRing r) :
    gammaToOmega r (gammaAut r x) = omegaBoundaryAut r (gammaToOmega r x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (gammaAut r (Ideal.Quotient.mk (idealI r) a))
  apply (omegaSplittingEquiv r).injective; ext
  · rw [omegaSplittingEquiv_fst, omegaSplittingEquiv_fst, omegaToLambda3Mod5_omegaBoundaryAut,
      ← hb, gammaToOmega_mk, gammaToOmega_mk, omegaToLambda3Mod5_mk, omegaToLambda3Mod5_mk,
      toLambda3Mod5_def, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      RingHom.comp_apply, ← gammaToG3_mk, hb, gammaToG3_gammaAut, gammaToG3_mk,
      mk_lambda3_betaAut, lambda3ToMod5_conj_symm_nuLambda3Unit]
  · rw [omegaSplittingEquiv_snd, omegaSplittingEquiv_snd, omegaToLambda5Mod3_omegaBoundaryAut,
      ← hb, gammaToOmega_mk, gammaToOmega_mk, omegaToLambda5Mod3_mk, omegaToLambda5Mod3_mk,
      toLambda5Mod3_def, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      RingHom.comp_apply, ← gammaToG5_mk, hb, gammaToG5_gammaAut, gammaToG5_mk,
      sigmaLambda5Mod3_lambda5ToMod3_mk]

/-! ### 4. Central-Involution Pullback, Two-Lattice Counterexample, `Θ`, `λ`, and Boundary Action -/

section CentralInvolutionCounterexample

/-- Local central-involution witness on `ℤ[C₂]` for `counterexample_eq_twolatticeintersection`. -/
local instance instLocalCentralInvolutionZModTwo :
    Ring.IsCentralInvolution (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)) :=
  isCentralInvolution_single ℤ
    (_root_.Semigroup.mem_center_iff.mpr fun x ↦ mul_comm x _) (by decide)

/-- Counterexample for `\eqref{eq:twolatticeintersection}` (`main.tex:1106-1110`):
on `R = ℤ[C₂]` with `z = single (Multiplicative.ofAdd 1) 1`, both literal equalities
`2R ∩ R_+ = 2R_+` and `2R ∩ R_- = 2R_-` fail (`1 ± z ∈ 2R_± \ 2R`). -/
theorem counterexample_eq_twolatticeintersection :
    (({x : ℚ ⊗[ℤ] MonoidAlgebra ℤ (Multiplicative (ZMod 2)) |
          ∃ r, x = Ring.ratInclude _ (2 * r)} ∩
        Set.range (Subtype.val :
          Ring.PlusProjRing (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)) → _)) ≠
        {x | ∃ a : Ring.PlusProjRing (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)),
          x = ((2 : Ring.PlusProjRing
            (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ))) * a).1}) ∧
      (({x : ℚ ⊗[ℤ] MonoidAlgebra ℤ (Multiplicative (ZMod 2)) |
          ∃ r, x = Ring.ratInclude _ (2 * r)} ∩
        Set.range (Subtype.val :
          Ring.MinusProjRing (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)) → _)) ≠
        {x | ∃ b : Ring.MinusProjRing (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)),
          x = ((2 : Ring.MinusProjRing
            (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ))) * b).1}) := by
  refine ⟨ratInclude_two_mul_inter_range_plusProjRing_ne_two_mul_zmod_two, fun heq ↦ ?_⟩
  let z : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) :=
    single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)
  have hmem : Ring.ratInclude _ (1 - z) ∈
      {x | ∃ b : Ring.MinusProjRing z, x = ((2 : Ring.MinusProjRing z) * b).1} :=
    ⟨1, by rw [Ring.MinusProjRing.val_two_mul, Ring.MinusProjRing.val_one,
      Ring.two_nsmul_minusIdempotent]⟩
  rw [← heq] at hmem; obtain ⟨⟨r, hr⟩, -⟩ := hmem
  have hc := congrArg (fun w : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) ↦ w.coeff 1)
    (Ring.ratInclude_injective _ hr)
  have hne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by decide
  have hlhs : (1 - z).coeff 1 = 1 := by simp [z, one_def, coeff_sub, coeff_single, hne]
  have hrhs : (2 * r).coeff 1 = 2 * r.coeff 1 := by
    rw [two_mul, coeff_add, Finsupp.add_apply]; ring
  omega

end CentralInvolutionCounterexample

/-- Sharp `2`-lattice intersection identities `2R ∩ R_+ = 2𝔞_+` and `2R ∩ R_- = 2𝔞_-` repairing
`\eqref{eq:twolatticeintersection}` in `\label{lem:centralinvolutionpullback}`. -/
theorem centralInvolutionPullback_two_lattice_exact {R : Type*} [Ring R] (z : R)
    [Ring.IsCentralInvolution z] :
    (({x : ℚ ⊗[ℤ] R | ∃ r : R, x = Ring.ratInclude R (2 * r)} ∩
        Set.range (Subtype.val : Ring.PlusProjRing z → ℚ ⊗[ℤ] R)) =
      {x : ℚ ⊗[ℤ] R | ∃ a ∈ Ring.aPlusIdeal z, x = ((2 : Ring.PlusProjRing z) * a).1}) ∧
    (({x : ℚ ⊗[ℤ] R | ∃ r : R, x = Ring.ratInclude R (2 * r)} ∩
        Set.range (Subtype.val : Ring.MinusProjRing z → ℚ ⊗[ℤ] R)) =
      {x : ℚ ⊗[ℤ] R | ∃ b ∈ Ring.aMinusIdeal z, x = ((2 : Ring.MinusProjRing z) * b).1}) :=
  ⟨Ring.ratInclude_two_mul_inter_range_plusProjRing_eq z,
    Ring.ratInclude_two_mul_inter_range_minusProjRing_eq z⟩

/-- Sufficient inclusions `2R ∩ R_+ ⊆ 2R_+` and `2R ∩ R_- ⊆ 2R_-` for downstream gluing. -/
theorem centralInvolutionPullback_two_lattice_subset {R : Type*} [Ring R] (z : R)
    [Ring.IsCentralInvolution z] :
    (({x : ℚ ⊗[ℤ] R | ∃ r : R, x = Ring.ratInclude R (2 * r)} ∩
        Set.range (Subtype.val : Ring.PlusProjRing z → ℚ ⊗[ℤ] R)) ⊆
      {x : ℚ ⊗[ℤ] R | ∃ a : Ring.PlusProjRing z, x = ((2 : Ring.PlusProjRing z) * a).1}) ∧
    (({x : ℚ ⊗[ℤ] R | ∃ r : R, x = Ring.ratInclude R (2 * r)} ∩
        Set.range (Subtype.val : Ring.MinusProjRing z → ℚ ⊗[ℤ] R)) ⊆
      {x : ℚ ⊗[ℤ] R | ∃ b : Ring.MinusProjRing z, x = ((2 : Ring.MinusProjRing z) * b).1}) :=
  ⟨Ring.ratInclude_two_mul_inter_range_plusProjRing_subset z,
    Ring.ratInclude_two_mul_inter_range_minusProjRing_subset z⟩

/-- Automorphism `Θ = ε_v ∘ conj(t¹⁵) ∈ Aut(Λ)` (`\eqref{eq:theta}`). -/
noncomputable def thetaAut (r : ℕ) : LambdaRing r ≃+* LambdaRing r :=
  ((RingEquiv.conj (tUnit r ^ 15)).symm).trans (epsV r)

/-- `Θ` fixes the central involution `zLambda r`. -/
theorem thetaAut_zLambda (r : ℕ) : thetaAut r (zLambda r) = zLambda r := by
  change epsV r ((RingEquiv.conj (tUnit r ^ 15)).symm (zLambda r)) = zLambda r
  rw [RingEquiv.isCentral_iff.mp (RingEquiv.isCentral_conj (tUnit r ^ 15)).symm _
    (instIsCentralInvolutionZLambda r).mem_center, epsV_zLambda]

/-- `Θ x - x ∈ 2Λ` for every `x : LambdaRing r`. -/
theorem thetaAut_sub_self_two_mul (r : ℕ) (x : LambdaRing r) :
    ∃ d : LambdaRing r, thetaAut r x - x = 2 * d := by
  let U : (LambdaRing r)ˣ := tUnit r ^ 15
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : LambdaRing r, (U : LambdaRing r) - 1 = 2 * d₁ := by
    simpa [U, Units.val_pow_eq_pow_val] using tUnit_pow_fifteen_mod_two r
  have hUinv : (↑U⁻¹ : LambdaRing r) - 1 = 2 * (-(↑U⁻¹ : LambdaRing r) * d₁) := by
    rw [show (↑U⁻¹ : LambdaRing r) - 1 = -(↑U⁻¹ : LambdaRing r) * ((U : LambdaRing r) - 1) by
        rw [neg_mul, mul_sub, Units.inv_mul, mul_one, neg_sub],
      hd₁, ← mul_assoc, (Commute.ofNat_right (-(↑U⁻¹ : LambdaRing r)) 2).eq, mul_assoc]
  have hconj : (RingEquiv.conj U).symm x - x =
      2 * ((-(↑U⁻¹ : LambdaRing r) * d₁) * x * (U : LambdaRing r) + x * d₁) := by
    rw [RingEquiv.conj_symm_apply, show (↑U⁻¹ : LambdaRing r) * x * (U : LambdaRing r) - x =
        ((↑U⁻¹ : LambdaRing r) - 1) * x * (U : LambdaRing r) + x * ((U : LambdaRing r) - 1) by
        simp only [sub_mul, mul_sub, one_mul, mul_one]; abel,
      hUinv, hd₁, mul_add, ← mul_assoc, ← mul_assoc, (Commute.ofNat_right x 2).eq]
    simp only [mul_assoc]
  obtain ⟨d₂, hd₂⟩ := epsV_sub_self_two_mul r ((RingEquiv.conj U).symm x)
  refine ⟨d₂ + ((-(↑U⁻¹ : LambdaRing r) * d₁) * x * (U : LambdaRing r) + x * d₁), ?_⟩
  change epsV r ((RingEquiv.conj U).symm x) - x = _
  rw [mul_add, ← hd₂, ← hconj]; abel

/-- Restriction `θ = Θ|_{(1 - e)Λ} ∈ Aut((1 - e)Λ)` (`\eqref{eq:theta}`). -/
noncomputable def thetaMinusAut (r : ℕ) :
    Ring.MinusProjRing (zLambda r) ≃+* Ring.MinusProjRing (zLambda r) :=
  Ring.minusProjAut (zLambda r) (thetaAut r) (thetaAut_zLambda r)
/-- Automorphism `λ ∈ Aut(Λ)` (`\eqref{eq:lambda}`) glued from `id` on `e_+ Λ` and `θ` on
`(1 - e_+) Λ`. -/
noncomputable def lambdaAut (r : ℕ) : LambdaRing r ≃+* LambdaRing r :=
  Ring.glueCentralInvolutionAut (zLambda r) (thetaAut r) (thetaAut_zLambda r)
    (thetaAut_sub_self_two_mul r)
/-- Image of `tUnit r` in `(ℚ ⊗[ℤ] Λ)ˣ`. -/
noncomputable def tUnitQLambda (r : ℕ) : (ℚ ⊗[ℤ] LambdaRing r)ˣ :=
  Units.map (Ring.ratInclude (LambdaRing r) : LambdaRing r →* _) (tUnit r)
@[simp, grind =] theorem coe_tUnitQLambda (r : ℕ) :
    (tUnitQLambda r : ℚ ⊗[ℤ] LambdaRing r) = Ring.ratInclude (LambdaRing r) (tElem r) := by
  rw [tUnitQLambda, Units.coe_map, MonoidHom.coe_ofClass, coe_tUnit]
/-- Rational implementer `a_λ = e_+ + e_- t¹⁵ v ∈ (ℚ ⊗[ℤ] Λ)ˣ`. -/
noncomputable def aLambdaUnit (r : ℕ) : (ℚ ⊗[ℤ] LambdaRing r)ˣ :=
  zLambdaCombineUnit r (tUnitQLambda r ^ 15 * vUnitQLambda r)
@[simp] theorem coe_aLambdaUnit (r : ℕ) :
    (aLambdaUnit r : ℚ ⊗[ℤ] LambdaRing r) =
      Ring.plusIdempotent (zLambda r) +
        Ring.minusIdempotent (zLambda r) *
          ((tUnitQLambda r : ℚ ⊗[ℤ] LambdaRing r) ^ 15 *
            (vUnitQLambda r : ℚ ⊗[ℤ] LambdaRing r)) := by
  change Ring.plusIdempotent (zLambda r) * 1 +
    Ring.minusIdempotent (zLambda r) *
      (((tUnitQLambda r ^ 15 : (ℚ ⊗[ℤ] LambdaRing r)ˣ) : _) * (vUnitQLambda r : _)) = _
  rw [mul_one, Units.val_pow_eq_pow_val]

private lemma qLambdaAut_conj_tUnit_pow (r : ℕ) :
    qLambdaAut (RingEquiv.conj (tUnit r ^ 15)).symm =
      (RingEquiv.conj (tUnitQLambda r ^ 15)).symm := by
  ext x
  refine TensorProduct.inductionOn x (fun q y ↦ ?_)
    (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
  rw [show q ⊗ₜ[ℤ] y = q • Ring.ratInclude (LambdaRing r) y by
      rw [Ring.ratInclude_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    qLambdaAut_smul, qLambdaAut_ratInclude, RingEquiv.conj_symm_apply, RingEquiv.conj_symm_apply,
    mul_smul_comm, smul_mul_assoc, map_mul, map_mul]
  congr 1; simp [tUnitQLambda, ← map_pow, ← map_inv]

/-- On `ℚ ⊗[ℤ] Λ`, `λ` is conjugation by `a_λ`. -/
theorem qLambdaAut_lambdaAut_eq_conj_aLambda (r : ℕ) :
    qLambdaAut (lambdaAut r) = (RingEquiv.conj (aLambdaUnit r)).symm := by
  have htheta : qLambdaAut (thetaAut r) =
      (RingEquiv.conj (tUnitQLambda r ^ 15 * vUnitQLambda r)).symm := by
    ext x
    have hcomp : qLambdaAut (thetaAut r) x =
        qLambdaAut (epsV r) (qLambdaAut (RingEquiv.conj (tUnit r ^ 15)).symm x) := by
      refine TensorProduct.inductionOn x (fun q y ↦ ?_)
        (fun _ _ ha hb ↦ by rw [map_add, map_add, map_add, ha, hb])
      rw [qLambdaAut_tmul, qLambdaAut_tmul, qLambdaAut_tmul]; rfl
    rw [hcomp, qLambdaAut_conj_tUnit_pow, ← v_conj_on_qLambda]
    simp [RingEquiv.conj_symm_apply, mul_assoc]
  ext x
  refine TensorProduct.inductionOn x (fun q y ↦ ?_)
    (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
  rw [show q ⊗ₜ[ℤ] y = q • Ring.ratInclude (LambdaRing r) y by
      rw [Ring.ratInclude_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    qLambdaAut_smul, qLambdaAut_ratInclude, RingEquiv.conj_symm_apply, mul_smul_comm,
    smul_mul_assoc, ← RingEquiv.conj_symm_apply]
  congr 1
  refine eq_conj_symm_zLambdaCombineUnit r (tUnitQLambda r ^ 15 * vUnitQLambda r) ?_ ?_
  · rw [lambdaAut, Ring.ratInclude_glueCentralInvolutionAut, mul_add, ← mul_assoc, ← mul_assoc,
      Ring.plusIdempotent_mul_self, Ring.plusIdempotent_mul_minusIdempotent, zero_mul, add_zero]
  · rw [lambdaAut, Ring.ratInclude_glueCentralInvolutionAut, mul_add, ← mul_assoc, ← mul_assoc,
      Ring.minusIdempotent_mul_plusIdempotent, zero_mul, zero_add, Ring.minusIdempotent_mul_self,
      ← qLambdaAut_ratInclude, htheta]

private lemma mul_vElem_eq_vElem_mul_epsV (r : ℕ) (x : LambdaRing r) :
    x * vElem r = vElem r * epsV r x := by
  apply Ring.ratInclude_injective (LambdaRing r)
  rw [map_mul, map_mul, ← coe_vUnitQLambda, ← qLambdaAut_ratInclude, ← v_conj_on_qLambda,
    RingEquiv.conj_symm_apply, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

private lemma mul_uElem_eq_uElem_mul_epsU (r : ℕ) (x : LambdaRing r) :
    x * uElem r = uElem r * epsU r x := by
  apply Ring.ratInclude_injective (LambdaRing r)
  rw [map_mul, map_mul, ← coe_uUnitQLambda, ← qLambdaAut_ratInclude, ← u_conj_on_qLambda,
    RingEquiv.conj_symm_apply, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

private lemma lambda_epsV_congr {B : Type*} [Ring B] (r : ℕ) (π : LambdaRing r →+* B)
    (πG : IntG r →+* B) (K : Ideal (IntG r)) (hmk : ∀ a, π (Ideal.Quotient.mk (idealJ r) a) = πG a)
    (hker : RingHom.ker πG = K)
    (hK : ∀ {a}, a ∈ K → intGTwistEquiv r (signCharV r) a ∈ K) {y₁ y₂ : LambdaRing r}
    (h : π y₁ = π y₂) : π (epsV r y₁) = π (epsV r y₂) := by
  obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  rw [hmk, hmk, ← sub_eq_zero, ← map_sub] at h
  have hk' := hK (hker ▸ RingHom.mem_ker.mpr h)
  rw [epsV_mk, epsV_mk, hmk, hmk, ← sub_eq_zero, ← map_sub, ← map_sub]
  exact RingHom.mem_ker.mp (hker.symm ▸ hk')

private lemma two_mul_sigmaLambda (r : ℕ) (x : LambdaRing r) :
    2 * sigmaLambda r x = (1 + zLambda r) * x + (1 - zLambda r) * epsUV r x := by
  apply Ring.ratInclude_injective (LambdaRing r)
  rw [map_mul, map_ofNat, map_add, map_mul, map_mul, ← Ring.two_mul_plusIdempotent,
    ← Ring.two_mul_minusIdempotent, mul_assoc, mul_assoc, ← mul_add, ← qLambdaAut_ratInclude,
    ← qLambdaAut_ratInclude, ← sigma_qLambda_eq_self_on_plus, ← sigma_qLambda_eq_epsUV_on_minus,
    ← add_mul, Ring.plusIdempotent_add_minusIdempotent, one_mul]

private lemma conj_tUnit_pow_fifteen_boundary {B : Type*} [Ring B] (r : ℕ)
    (π : LambdaRing r →+* B) (ε : LambdaRing r ≃+* LambdaRing r) (hε : ε.symm = ε)
    (hstep : ∀ y : LambdaRing r, π y * π (tElem r) = π (tElem r) * π (ε y)) (x : LambdaRing r) :
    π ((RingEquiv.conj (tUnit r ^ 15)).symm x) = π (ε x) := by
  have hε2 : ε (ε x) = x := by nth_rw 1 [← hε]; exact RingEquiv.symm_apply_apply ε x
  have hsub : ∀ k : ℕ, π x * (π (tElem r) ^ 2) ^ k = (π (tElem r) ^ 2) ^ k * π x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, sq, ← mul_assoc (π x), hstep x, mul_assoc,
        hstep (ε x), hε2]; simp only [mul_assoc]
  have h15 : π x * π (tElem r) ^ 15 = π (tElem r) ^ 15 * π (ε x) := by
    calc π x * π (tElem r) ^ 15
      _ = (π x * (π (tElem r) ^ 2) ^ 7) * π (tElem r) := by rw [mul_assoc, ← pow_mul, ← pow_succ]
      _ = (π (tElem r) ^ 2) ^ 7 * (π x * π (tElem r)) := by rw [hsub 7, mul_assoc]
      _ = π (tElem r) ^ 15 * π (ε x) := by rw [hstep x, ← mul_assoc, ← pow_mul, ← pow_succ]
  have hmul := congrArg (π (↑(tUnit r ^ 15)⁻¹ : LambdaRing r) * ·) h15
  have hinv : π (↑(tUnit r ^ 15)⁻¹ : LambdaRing r) * π (tElem r) ^ 15 = 1 := by
    rw [← map_pow, ← coe_tUnit, ← Units.val_pow_eq_pow_val, ← map_mul, Units.inv_mul, map_one]
  rw [← mul_assoc, ← mul_assoc, hinv, one_mul, ← map_pow, ← coe_tUnit, ← Units.val_pow_eq_pow_val,
    ← map_mul, ← map_mul] at hmul
  rw [RingEquiv.conj_symm_apply]; exact hmul

/-- Part 1 of `\label{lem:lambdaboundary}`: `λ` induces the identity on `Λ₃ / 5Λ₃`. -/
theorem lambdaToLambda3Mod5_lambdaAut (r : ℕ) (x : LambdaRing r) :
    lambdaToLambda3Mod5 r (lambdaAut r x) = lambdaToLambda3Mod5 r x := by
  let π₃ := lambdaToLambda3Mod5 r
  have h5 : (5 : Lambda3Mod5 r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h32 : (3 : Lambda3Mod5 r) * 2 = 1 := by
    rw [show (3 : Lambda3Mod5 r) * 2 = 5 + 1 by norm_num, h5, zero_add]
  have hconj : π₃ ((RingEquiv.conj (tUnit r ^ 15)).symm x) = π₃ (epsV r x) :=
    conj_tUnit_pow_fifteen_boundary r π₃ (epsV r) (epsV_symm r)
      (fun y ↦ by simpa [π₃, map_mul] using congrArg π₃ (mul_vElem_eq_vElem_mul_epsV r y)) x
  have htheta : π₃ (thetaAut r x) = π₃ x := by
    change π₃ (epsV r ((RingEquiv.conj (tUnit r ^ 15)).symm x)) = π₃ x
    rw [lambda_epsV_congr r π₃ (toLambda3Mod5 r) (idealK3 r) (lambdaToLambda3Mod5_mk r)
      (ker_toLambda3Mod5 r) (intGTwistEquiv_signCharV_mem_idealK3 r) hconj]
    nth_rw 1 [← epsV_symm]; rw [RingEquiv.symm_apply_apply]
  have h2 := congrArg π₃ (Ring.two_mul_glueCentralInvolutionAut (zLambda r) (thetaAut r)
    (thetaAut_zLambda r) (thetaAut_sub_self_two_mul r) x)
  rw [map_mul, map_ofNat, map_add, map_mul, map_mul, htheta, ← add_mul, ← map_add,
    show (1 + zLambda r) + (1 - zLambda r) = (2 : LambdaRing r) by
      rw [show (2 : LambdaRing r) = 1 + 1 by norm_num]; abel, map_ofNat] at h2
  have h3 := congrArg ((3 : Lambda3Mod5 r) * ·) h2
  rwa [← mul_assoc, ← mul_assoc, h32, one_mul, one_mul] at h3

/-- Part 2 of `\label{lem:lambdaboundary}`: `λ` induces `σ` on `Λ₅ / 3Λ₅`. -/
theorem lambdaToLambda5Mod3_lambdaAut (r : ℕ) (x : LambdaRing r) :
    lambdaToLambda5Mod3 r (lambdaAut r x) = sigmaLambda5Mod3 r (lambdaToLambda5Mod3 r x) := by
  let π₅ := lambdaToLambda5Mod3 r
  have h3 : (3 : Lambda5Mod3 r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h22 : (2 : Lambda5Mod3 r) * 2 = 1 := by
    rw [show (2 : Lambda5Mod3 r) * 2 = 3 + 1 by norm_num, h3, zero_add]
  have hconj : π₅ ((RingEquiv.conj (tUnit r ^ 15)).symm x) = π₅ (epsU r x) :=
    conj_tUnit_pow_fifteen_boundary r π₅ (epsU r) (epsU_symm r)
      (fun y ↦ by simpa [π₅, map_mul] using congrArg π₅ (mul_uElem_eq_uElem_mul_epsU r y)) x
  have htheta : π₅ (thetaAut r x) = π₅ (epsUV r x) := by
    change π₅ (epsV r ((RingEquiv.conj (tUnit r ^ 15)).symm x)) = π₅ (epsUV r x)
    rw [lambda_epsV_congr r π₅ (toLambda5Mod3 r) (idealK5 r) (lambdaToLambda5Mod3_mk r)
      (ker_toLambda5Mod3 r) (intGTwistEquiv_signCharV_mem_idealK5 r) hconj, epsUV_apply, epsU_epsV]
  have h2 := congrArg π₅ (Ring.two_mul_glueCentralInvolutionAut (zLambda r) (thetaAut r)
    (thetaAut_zLambda r) (thetaAut_sub_self_two_mul r) x)
  rw [map_mul, map_ofNat, map_add, map_mul, map_mul, htheta, ← map_mul, ← map_mul, ← map_add,
    ← two_mul_sigmaLambda, map_mul, map_ofNat] at h2
  have hmul2 := congrArg ((2 : Lambda5Mod3 r) * ·) h2
  rw [← mul_assoc, ← mul_assoc, h22, one_mul, one_mul] at hmul2
  refine hmul2.trans ?_; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; simp [π₅]

/-- Boundary action of `λ` on `Ω` (`\label{lem:lambdaboundary}`). -/
theorem lambdaToOmega_lambdaAut (r : ℕ) (x : LambdaRing r) :
    lambdaToOmega r (lambdaAut r x) = omegaBoundaryAut r (lambdaToOmega r x) := by
  have h3 (y : LambdaRing r) :
      omegaToLambda3Mod5 r (lambdaToOmega r y) = lambdaToLambda3Mod5 r y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [lambdaToOmega_mk, omegaToLambda3Mod5_mk, lambdaToLambda3Mod5_mk]
  have h5 (y : LambdaRing r) :
      omegaToLambda5Mod3 r (lambdaToOmega r y) = lambdaToLambda5Mod3 r y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [lambdaToOmega_mk, omegaToLambda5Mod3_mk, lambdaToLambda5Mod3_mk]
  apply (omegaSplittingEquiv r).injective; ext
  · rw [omegaSplittingEquiv_fst, omegaSplittingEquiv_fst, omegaToLambda3Mod5_omegaBoundaryAut,
      h3, h3, lambdaToLambda3Mod5_lambdaAut]
  · rw [omegaSplittingEquiv_snd, omegaSplittingEquiv_snd, omegaToLambda5Mod3_omegaBoundaryAut,
      h5, h5, lambdaToLambda5Mod3_lambdaAut]

/-- `lambdaAut r` preserves `RingHom.ker (lambdaToLambda3Mod5 r)`. -/
theorem lambdaAut_mem_ker_lambdaToLambda3Mod5_iff (r : ℕ) (x : LambdaRing r) :
    lambdaAut r x ∈ RingHom.ker (lambdaToLambda3Mod5 r) ↔
      x ∈ RingHom.ker (lambdaToLambda3Mod5 r) := by
  rw [RingHom.mem_ker, RingHom.mem_ker, lambdaToLambda3Mod5_lambdaAut]

/-- `lambdaAut r` preserves `RingHom.ker (lambdaToLambda5Mod3 r)`. -/
theorem lambdaAut_mem_ker_lambdaToLambda5Mod3_iff (r : ℕ) (x : LambdaRing r) :
    lambdaAut r x ∈ RingHom.ker (lambdaToLambda5Mod3 r) ↔
      x ∈ RingHom.ker (lambdaToLambda5Mod3 r) := by
  rw [RingHom.mem_ker, RingHom.mem_ker, lambdaToLambda5Mod3_lambdaAut,
    map_eq_zero_iff _ (sigmaLambda5Mod3 r).injective]

/-! ### 5. Global Automorphism `α_r` (`\eqref{eq:alpha}`, `\label{prop:uniformity}`) -/

/-- Global automorphism `α_r ∈ Aut(ℤ[G_r])` (`\eqref{eq:alpha}`) glued from `γ` on `Γ` and `λ`
on `Λ` along `intGPullbackEquiv r`. -/
noncomputable def alphaAut (r : ℕ) : IntG r ≃+* IntG r :=
  RingEquiv.glueViaPullback (intGPullbackEquiv r) (gammaAut r) (lambdaAut r)
    (fun x y hxy ↦ by
      change gammaToOmega r (gammaAut r x) = lambdaToOmega r (lambdaAut r y)
      rw [gammaToOmega_gammaAut, lambdaToOmega_lambdaAut]
      exact congrArg (omegaBoundaryAut r) hxy)
    (fun x y hxy ↦ by
      change gammaToOmega r ((gammaAut r).symm x) = lambdaToOmega r ((lambdaAut r).symm y)
      rw [hom_aut_symm _ (gammaAut r) (omegaBoundaryAut r) (gammaToOmega_gammaAut r) x,
        hom_aut_symm _ (lambdaAut r) (omegaBoundaryAut r) (lambdaToOmega_lambdaAut r) y]
      exact congrArg (omegaBoundaryAut r).symm hxy)

@[simp] theorem mk_gamma_alphaAut (r : ℕ) (a : IntG r) :
    Ideal.Quotient.mk (idealI r) (alphaAut r a) =
      gammaAut r (Ideal.Quotient.mk (idealI r) a) := by
  rw [← pullbackFst_intGPullbackEquiv, ← pullbackFst_intGPullbackEquiv]
  exact RingEquiv.pullbackFst_glueViaPullback (intGPullbackEquiv r) (gammaAut r) (lambdaAut r)
    _ _ a
@[simp] theorem mk_lambda_alphaAut (r : ℕ) (a : IntG r) :
    Ideal.Quotient.mk (idealJ r) (alphaAut r a) =
      lambdaAut r (Ideal.Quotient.mk (idealJ r) a) := by
  rw [← pullbackSnd_intGPullbackEquiv, ← pullbackSnd_intGPullbackEquiv]
  exact RingEquiv.pullbackSnd_glueViaPullback (intGPullbackEquiv r) (gammaAut r) (lambdaAut r)
    _ _ a

/-- Projection of `alphaAut r` along `toG3Hom r : G_r →* G₃` equals `betaAut r`. -/
theorem mapDomainRingHom_toG3_alphaAut (r : ℕ) (a : IntG r) :
    mapDomainRingHom ℤ (toG3Hom r) (alphaAut r a) =
      betaAut r (mapDomainRingHom ℤ (toG3Hom r) a) := by
  rw [← gammaToG3_mk, mk_gamma_alphaAut, gammaToG3_gammaAut, gammaToG3_mk]

/-- Projection of `alphaAut r` along `toG5Hom r : G_r →* G₅` equals `σ` on `ℤ[G₅]`. -/
theorem mapDomainRingHom_toG5_alphaAut (r : ℕ) (a : IntG r) :
    mapDomainRingHom ℤ (toG5Hom r) (alphaAut r a) =
      mapDomainRingEquiv ℤ (sigmaG5 r) (mapDomainRingHom ℤ (toG5Hom r) a) := by
  rw [← gammaToG5_mk, mk_gamma_alphaAut, gammaToG5_gammaAut, gammaToG5_mk]

/-- Uniqueness of `alphaAut r` among automorphisms inducing `gammaAut r` on `Γ` and `lambdaAut r`
on `Λ`. -/
theorem alphaAut_unique (r : ℕ) {α' : IntG r ≃+* IntG r}
    (hGamma : ∀ a : IntG r,
      Ideal.Quotient.mk (idealI r) (α' a) = gammaAut r (Ideal.Quotient.mk (idealI r) a))
    (hLambda : ∀ a : IntG r,
      Ideal.Quotient.mk (idealJ r) (α' a) = lambdaAut r (Ideal.Quotient.mk (idealJ r) a)) :
    α' = alphaAut r :=
  RingEquiv.eq_glueViaPullback (intGPullbackEquiv r) (gammaAut r) (lambdaAut r) _ _
    (fun a ↦ by simpa using hGamma a) (fun a ↦ by simpa using hLambda a)

private lemma augmentation_eq_augmentation_toG5 (r : ℕ) (a : IntG r) :
    MonoidAlgebra.augmentation ℤ (VerbekenGroup r) a =
      MonoidAlgebra.augmentation ℤ (G5Group r) (mapDomainRingHom ℤ (toG5Hom r) a) := by
  induction a using induction_linear with
  | zero => simp | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single g c => simp [mapDomainRingHom_apply]

/-- `alphaAut r` is augmentation-preserving (`MonoidAlgebra.IsAugmentationPreserving`). -/
theorem isAugmentationPreserving_alphaAut (r : ℕ) :
    IsAugmentationPreserving (alphaAut r) := by
  rw [isAugmentationPreserving_iff]; intro a
  rw [augmentation_eq_augmentation_toG5 r (alphaAut r a), mapDomainRingHom_toG5_alphaAut,
    isAugmentationPreserving_iff.mp (isAugmentationPreserving_mapDomainRingEquiv (sigmaG5 r)) _,
    ← augmentation_eq_augmentation_toG5 r a]

/-- Uniformity of the integral construction (`\label{prop:uniformity}`): for every `r > 1` with
`Nat.Coprime r 30`, `VerbekenGroup r` is cyclic-by-abelian with `|Q| = r`, and the uniformly
defined augmentation-preserving automorphism `alphaAut r` induces `betaAut r` on `ℤ[G₃]`,
`sigmaG5 r` on `ℤ[G₅]`, and `lambdaAut r` on `Λ`, with rational implementers `aBetaUnit r`,
`aSigmaUnit r`, `aLambdaUnit r`, while `sigma r`, `epsU r`, and `epsV r` fix `qElem r`. -/
theorem uniformity_integral_construction {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    Group.IsCyclicByAbelian (VerbekenGroup r) ∧
      Nat.card (hQSubgroup r) = r ∧
      IsAugmentationPreserving (alphaAut r) ∧
      (∀ a : IntG r, mapDomainRingHom ℤ (toG3Hom r) (alphaAut r a) =
        betaAut r (mapDomainRingHom ℤ (toG3Hom r) a)) ∧
      (∀ a : IntG r, mapDomainRingHom ℤ (toG5Hom r) (alphaAut r a) =
        mapDomainRingEquiv ℤ (sigmaG5 r) (mapDomainRingHom ℤ (toG5Hom r) a)) ∧
      (∀ a : IntG r, Ideal.Quotient.mk (idealJ r) (alphaAut r a) =
        lambdaAut r (Ideal.Quotient.mk (idealJ r) a)) ∧
      (∀ a : MonoidAlgebra ℤ (G3Group r), intToRatRingHom (G3Group r) (betaAut r a) =
        (RingEquiv.conj (aBetaUnit r)).symm (intToRatRingHom (G3Group r) a)) ∧
      qLambdaAut (sigmaLambda r) = (RingEquiv.conj (aSigmaUnit r)).symm ∧
      qLambdaAut (lambdaAut r) = (RingEquiv.conj (aLambdaUnit r)).symm ∧
      sigma r (qElem r) = qElem r ∧
      epsU r (Ideal.Quotient.mk (idealJ r) (single (qElem r) 1)) =
        Ideal.Quotient.mk (idealJ r) (single (qElem r) 1) ∧
      epsV r (Ideal.Quotient.mk (idealJ r) (single (qElem r) 1)) =
        Ideal.Quotient.mk (idealJ r) (single (qElem r) 1) := by
  have _ : NeZero r := ⟨by omega⟩
  exact ⟨isCyclicByAbelian_verbekenGroup hcop, natCard_hQSubgroup r,
    isAugmentationPreserving_alphaAut r, mapDomainRingHom_toG3_alphaAut r,
    mapDomainRingHom_toG5_alphaAut r, mk_lambda_alphaAut r, betaAut_rat_eq_conj_aBeta r,
    qLambdaAut_sigmaLambda_eq_conj_aSigma r, qLambdaAut_lambdaAut_eq_conj_aLambda r,
    sigma_qElem r, epsU_qElem r, epsV_qElem r⟩

end Papers.arxiv_2608_03254
