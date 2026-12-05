module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Bovdi, D. Leites, "Gordan-Rankin-Cohen
   operators on the spaces of weighted densities in superdimension $1\vert 1$",
   arXiv:2603.08280v2 (2026-04-27), https://arxiv.org/abs/2603.08280v2. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_08280/README.md.
-/

public import Papers.arxiv_2603_08280.Osp12Embedding

/-!
# Odd Derivation $D_\theta$ and Contact Weighted-Density Module $\mathcal{F}_w$

Formalization of Section 2.2 ($D_\theta = \theta\partial_t - \partial_\theta$ and the
$\mathfrak{k}(1|1)$-module $\mathcal{F}_w$) of V. Bovdi and D. Leites,
*Gordan-Rankin-Cohen operators on the spaces of weighted densities in superdimension
$1\vert 1$* (`arXiv:2603.08280v2`, 2026-04-27), proved under standard Lean axioms.

## Main declarations

- `dThetaOp`: the odd derivation $D_\theta = \theta\partial_t - \partial_\theta$ on
  $\Lambda_R(1, 1)$, with parity shift (`dThetaOp_mem_grading`), odd Leibniz rule
  (`dThetaOp_mul`), commutation with $\partial_t$ (`dThetaOp_specialDeriv_inl`), fundamental
  square identity $(D_\theta)^2 = -\partial_t$ (`dThetaOp_dThetaOp`), and supercommutation with
  $\nabla_- = K_\theta$ and $\nabla_+ = K_{t\theta}$.
- `contactDensityAction`, `contactDensityAction_bracket`: the $\mathfrak{k}(1|1)$-module action
  on weighted densities $\mathcal{F}_w$.
-/

public section

namespace Papers.arxiv_2603_08280

/-! ### Section 2.2: Odd Derivation $D_\theta = \theta\partial_t - \partial_\theta$ -/

section DThetaOperator

open Superalgebra LieSuperalgebra

private lemma units_smul_mul {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) ∧ a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_comm_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u : ℤˣ) (c : R) (x : M) : u • (c • x) = c • (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_add {M : Type*} [AddCommGroup M] (u : ℤˣ) (x y : M) :
    u • (x + y) = u • x + u • y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_sub {M : Type*} [AddCommGroup M] (u : ℤˣ) (x y : M) :
    u • (x - y) = u • x - u • y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sub_eq_add_neg, add_comm]

private lemma units_smul_neg {M : Type*} [AddCommGroup M] (u : ℤˣ) (x : M) :
    u • (-x) = -(u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Odd derivation `D_θ = θ ∂_t - ∂_θ` on `DividedPowerGrassmann R 1 1`. -/
@[expose] noncomputable def dThetaOp (R : Type*) [CommRing R] :
    DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1 :=
  (LinearMap.mulLeft R (coordTheta R)).comp (specialDeriv R (Sum.inl 0)) -
    specialDeriv R (Sum.inr 0)

section DThetaAPI
variable {R : Type*} [CommRing R]

theorem dThetaOp_apply (f : DividedPowerGrassmann R 1 1) :
    dThetaOp R f =
      coordTheta R * specialDeriv R (Sum.inl 0) f - specialDeriv R (Sum.inr 0) f := rfl

/-- `dThetaOp R` is a parity-`1` superderivation of `DividedPowerGrassmann R 1 1`. -/
theorem isSuperderivation_dThetaOp :
    Superalgebra.IsSuperderivation (dpGrassmannGrading R 1 1) 1 (dThetaOp R) := by
  rw [Superalgebra.isSuperderivation_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun a f hf ↦ ?_, fun a f hf g ↦ ?_⟩
  · rw [dThetaOp_apply]
    refine Submodule.sub_mem _ ?_ ?_
    · rw [add_comm a 1]
      refine SetLike.mul_mem_graded coordTheta_mem_dpGrassmannGrading_one ?_
      simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf
    · simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr 0)).map_mem hf
  · simp only [dThetaOp_apply]
    have hdt := (isSuperderivation_specialDeriv R (Sum.inl 0)).leibniz hf g
    have hdθ := (isSuperderivation_specialDeriv R (Sum.inr 0)).leibniz hf g
    simp only [varParity_inl, varParity_inr, koszulSign_zero_left, one_smul] at hdt hdθ
    rw [hdt, hdθ, mul_add, ← mul_assoc (coordTheta R) f (specialDeriv R (Sum.inl 0) g),
      Superalgebra.IsSuperCommutative.mul_comm_koszul coordTheta_mem_dpGrassmannGrading_one hf,
      (units_smul_mul _ _ _).1, mul_assoc, mul_sub, smul_sub, sub_mul, mul_assoc]
    abel_nf

/-- Parity shift: `D_θ(Λ_a) ⊆ Λ_{a + 1}`. -/
theorem dThetaOp_mem_grading {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) :
    dThetaOp R f ∈ dpGrassmannGrading R 1 1 (a + 1) :=
  (isSuperderivation_dThetaOp (R := R)).map_mem hf

/-- Odd superderivation Leibniz rule `D_θ(f * g) = D_θ(f) * g + (-1)^a f * D_θ(g)`. -/
theorem dThetaOp_mul {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    dThetaOp R (f * g) = dThetaOp R f * g + koszulSign 1 a • (f * dThetaOp R g) :=
  (isSuperderivation_dThetaOp (R := R)).leibniz hf g

@[simp]
theorem dThetaOp_one : dThetaOp R (1 : DividedPowerGrassmann R 1 1) = 0 :=
  (isSuperderivation_dThetaOp (R := R)).map_one

@[simp]
theorem dThetaOp_coordT : dThetaOp R (coordT R) = coordTheta R := by
  rw [dThetaOp_apply, coordT_def, specialDeriv_genVar, specialDeriv_genVar]
  simp only [reduceCtorEq, ↓reduceIte, mul_one, sub_zero]

@[simp]
theorem dThetaOp_coordTheta : dThetaOp R (coordTheta R) = -1 := by
  rw [dThetaOp_apply, coordTheta_def, specialDeriv_genVar, specialDeriv_genVar]
  simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]

/-- `D_θ` commutes with `∂_t = specialDeriv R (Sum.inl 0)`. -/
theorem dThetaOp_specialDeriv_inl (f : DividedPowerGrassmann R 1 1) :
    dThetaOp R (specialDeriv R (Sum.inl 0) f) =
      specialDeriv R (Sum.inl 0) (dThetaOp R f) := by
  rw [dThetaOp_apply, dThetaOp_apply, map_sub, coordTheta_def]
  have hleib := (isSuperderivation_specialDeriv R (Sum.inl 0)).leibniz
    coordTheta_mem_dpGrassmannGrading_one (specialDeriv R (Sum.inl 0) f)
  rw [coordTheta_def, specialDeriv_genVar, varParity_inl] at hleib
  simp only [reduceCtorEq, ↓reduceIte, zero_mul, zero_add, koszulSign_zero_left, one_smul] at hleib
  rw [hleib, specialDeriv_comp_comm R (Sum.inl 0) (Sum.inr 0), varParity_inl, varParity_inr,
    koszulSign_zero_left, one_smul]

/-- `D_θ` commutes with all iterates `(∂_t)^k`. -/
theorem dThetaOp_specialDeriv_inl_pow (k : ℕ) (f : DividedPowerGrassmann R 1 1) :
    dThetaOp R ((specialDeriv R (Sum.inl 0) ^ k) f) =
      (specialDeriv R (Sum.inl 0) ^ k) (dThetaOp R f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, dThetaOp_specialDeriv_inl, ih]

/-- Fundamental square identity `(D_θ)^2 = -∂_t`. -/
theorem dThetaOp_dThetaOp (f : DividedPowerGrassmann R 1 1) :
    dThetaOp R (dThetaOp R f) = -specialDeriv R (Sum.inl 0) f := by
  rw [dThetaOp_apply, dThetaOp_apply, map_sub, coordTheta_def]
  have hleib1 := (isSuperderivation_specialDeriv R (Sum.inl 0)).leibniz
    coordTheta_mem_dpGrassmannGrading_one (specialDeriv R (Sum.inl 0) f)
  rw [coordTheta_def, specialDeriv_genVar, varParity_inl] at hleib1
  simp only [reduceCtorEq, ↓reduceIte, zero_mul, zero_add, koszulSign_zero_left, one_smul]
    at hleib1
  have hleib2 := (isSuperderivation_specialDeriv R (Sum.inr 0)).leibniz
    coordTheta_mem_dpGrassmannGrading_one (specialDeriv R (Sum.inl 0) f)
  rw [coordTheta_def, specialDeriv_genVar, varParity_inr] at hleib2
  simp only [↓reduceIte, one_mul, koszulSign_one_one, Units.neg_smul, one_smul] at hleib2
  rw [hleib1, mul_sub, ← mul_assoc, genVar_inr_mul_self, zero_mul, zero_sub, map_sub, hleib2,
    specialDeriv_comp_comm R (Sum.inl 0) (Sum.inr 0), specialDeriv_inr_self, sub_zero]
  simp only [varParity_inl, varParity_inr, koszulSign_zero_left, one_smul]
  abel

-- Comparison and supercommutation identities with `∇_- = K_θ` and `∇_+ = K_{tθ}`:

/-- Explicit action `∇_- f = θ ∂_t f + ∂_θ f`. -/
theorem wittAction_nablaMinus_apply (f : DividedPowerGrassmann R 1 1) :
    wittAction R (nablaMinus R) f =
      coordTheta R * specialDeriv R (Sum.inl 0) f + specialDeriv R (Sum.inr 0) f := by
  rw [nablaMinus_eq, map_add, LinearMap.add_apply, wittAction_apply, wittAction_apply,
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton]
  simp

/-- Comparison identity `∇_- f + D_θ f = 2 (θ ∂_t f)`. -/
theorem wittAction_nablaMinus_add_dThetaOp (f : DividedPowerGrassmann R 1 1) :
    wittAction R (nablaMinus R) f + dThetaOp R f =
      (2 : R) • (coordTheta R * specialDeriv R (Sum.inl 0) f) := by
  rw [wittAction_nablaMinus_apply, dThetaOp_apply, two_smul]
  abel

/-- Comparison identity `∇_- f - D_θ f = 2 ∂_θ f`. -/
theorem wittAction_nablaMinus_sub_dThetaOp (f : DividedPowerGrassmann R 1 1) :
    wittAction R (nablaMinus R) f - dThetaOp R f =
      (2 : R) • specialDeriv R (Sum.inr 0) f := by
  rw [wittAction_nablaMinus_apply, dThetaOp_apply, two_smul]
  abel

/-- Odd supercommutation `[∇_-, D_θ]_+ = 0`: `∇_-(D_θ f) + D_θ(∇_- f) = 0`. -/
theorem wittAction_nablaMinus_dThetaOp_add (f : DividedPowerGrassmann R 1 1) :
    wittAction R (nablaMinus R) (dThetaOp R f) +
      dThetaOp R (wittAction R (nablaMinus R) f) = 0 := by
  have h1 : wittAction R (nablaMinus R) (dThetaOp R f) =
      (2 : R) • (coordTheta R * specialDeriv R (Sum.inl 0) (dThetaOp R f)) -
        dThetaOp R (dThetaOp R f) :=
    eq_sub_of_add_eq (wittAction_nablaMinus_add_dThetaOp (dThetaOp R f))
  have h2 : dThetaOp R (wittAction R (nablaMinus R) f) =
      dThetaOp R ((2 : R) • (coordTheta R * specialDeriv R (Sum.inl 0) f)) -
        dThetaOp R (dThetaOp R f) := by
    rw [← map_sub, eq_sub_of_add_eq (wittAction_nablaMinus_add_dThetaOp f)]
  have h3 : dThetaOp R (coordTheta R * specialDeriv R (Sum.inl 0) f) =
      -(specialDeriv R (Sum.inl 0) f) -
        coordTheta R * specialDeriv R (Sum.inl 0) (dThetaOp R f) := by
    rw [dThetaOp_mul coordTheta_mem_dpGrassmannGrading_one, dThetaOp_coordTheta,
      koszulSign_one_one, Units.neg_smul, one_smul, neg_one_mul, dThetaOp_specialDeriv_inl]
    abel
  rw [h1, h2, map_smul, h3, dThetaOp_dThetaOp, two_smul, two_smul]
  abel

/-- Explicit vector-field formula `∇_+ = K_{tθ} = tθ ∂_t + t ∂_θ`. -/
theorem nablaPlus_eq :
    nablaPlus R = Pi.single (Sum.inl 0) (coordTTheta R) + Pi.single (Sum.inr 0) (coordT R) := by
  funext z; cases z with
  | inl i =>
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      rw [nablaPlus_def, contactVectorField_apply_inl, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide), add_zero]
      have hE : oddEulerOp R 1 (coordTTheta R) = coordTTheta R := by
        rw [coordTTheta_def, oddEulerOp_dpGrassmannMonomial]; simp
      rw [hE, two_smul, add_sub_cancel_right]
  | inr i =>
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      rw [nablaPlus_def,
        contactVectorField_apply_inr_of_mem coordTTheta_mem_dpGrassmannGrading_one 0,
        Pi.add_apply, Pi.single_eq_of_ne (by decide), Pi.single_eq_same, zero_add]
      have hdt : specialDeriv R (Sum.inl 0) (coordTTheta R) = coordTheta R := by
        rw [coordTTheta_def, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp),
          coordTheta_def, genVar_inr]
        congr 1; ext j; fin_cases j; simp
      have hdθ : specialDeriv R (Sum.inr 0) (coordTTheta R) = coordT R := by
        rw [coordTTheta_def, specialDeriv_inr_monomial, ite_eq_left_iff.mpr (by simp),
          coordT_def, genVar_inl]
        have hks : Finset.koszulSign (R := ℤ) ({0} : Finset (Fin 1)) 0 = 1 := by
          rw [← Finset.insert_empty, Finset.koszulSign_insert_self, Finset.koszulSign_empty]
        rw [hks, one_smul]; congr 1; ext j; fin_cases j; simp
      rw [hdt, hdθ, coordTheta_def, genVar_inr_mul_self, sub_zero,
        koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]

/-- Factorization `∇_+ f = t * ∇_- f` on `DividedPowerGrassmann R 1 1`. -/
theorem wittAction_nablaPlus_apply (f : DividedPowerGrassmann R 1 1) :
    wittAction R (nablaPlus R) f = coordT R * wittAction R (nablaMinus R) f := by
  rw [nablaPlus_eq, map_add, LinearMap.add_apply, wittAction_apply, wittAction_apply,
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, wittAction_nablaMinus_apply, ← coordT_mul_coordTheta]
  simp [mul_add, mul_assoc]

/-- Supercommutation of `∇_+ = K_{tθ}` with `D_θ`: `∇_+(D_θ f) + D_θ(∇_+ f) = -(θ * D_θ f)`. -/
theorem wittAction_nablaPlus_dThetaOp_add (f : DividedPowerGrassmann R 1 1) :
    wittAction R (nablaPlus R) (dThetaOp R f) +
      dThetaOp R (wittAction R (nablaPlus R) f) =
      -(coordTheta R * dThetaOp R f) := by
  rw [wittAction_nablaPlus_apply, wittAction_nablaPlus_apply,
    dThetaOp_mul coordT_mem_dpGrassmannGrading_zero, dThetaOp_coordT, koszulSign_zero_right,
    one_smul]
  have h0 : coordT R * wittAction R (nablaMinus R) (dThetaOp R f) +
      (coordTheta R * wittAction R (nablaMinus R) f +
        coordT R * dThetaOp R (wittAction R (nablaMinus R) f)) =
      coordTheta R * wittAction R (nablaMinus R) f := by
    calc
      coordT R * wittAction R (nablaMinus R) (dThetaOp R f) +
          (coordTheta R * wittAction R (nablaMinus R) f +
            coordT R * dThetaOp R (wittAction R (nablaMinus R) f))
        = coordT R * (wittAction R (nablaMinus R) (dThetaOp R f) +
            dThetaOp R (wittAction R (nablaMinus R) f)) +
          coordTheta R * wittAction R (nablaMinus R) f := by rw [mul_add]; abel
      _ = coordTheta R * wittAction R (nablaMinus R) f := by
          rw [wittAction_nablaMinus_dThetaOp_add, mul_zero, zero_add]
  rw [h0]
  have h1 : wittAction R (nablaMinus R) f =
      (2 : R) • specialDeriv R (Sum.inr 0) f + dThetaOp R f :=
    sub_eq_iff_eq_add.mp (wittAction_nablaMinus_sub_dThetaOp f)
  rw [h1, mul_add, mul_smul_comm, two_smul]
  have hθd : coordTheta R * specialDeriv R (Sum.inr 0) f = -(coordTheta R * dThetaOp R f) := by
    rw [dThetaOp_apply, mul_sub, ← mul_assoc, coordTheta_def, genVar_inr_mul_self,
      zero_mul, zero_sub]
    exact (neg_neg _).symm
  rw [hθd]
  abel

end DThetaAPI

end DThetaOperator

/-! ### Contact Weighted-Density Module $\mathcal{F}_w$ over $\mathfrak{k}(1|1)$ -/

section ContactDensityModule

open Superalgebra LieSuperalgebra

/-- Action of the contact Lie superalgebra `k(1|1)` on the space `F_w` of weighted densities of
weight `w : R`: `(K_f ·_w g) = K_f(g) + w (∂_t f) g`. -/
@[expose] noncomputable def contactDensityAction (R : Type*) [CommRing R] (w : R) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1 :=
  LinearMap.mk₂ R
    (fun f g ↦ wittAction R (contactVectorField R 1 f) g +
      w • (specialDeriv R (Sum.inl 0) f * g))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_mul, smul_add]; abel)
    (fun c f g ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_add, smul_comm w c])
    (fun _ _ _ ↦ by simp only [map_add, mul_add, smul_add]; abel)
    (fun c f g ↦ by
      simp only [map_smul, mul_smul_comm, smul_add, smul_comm w c])

section ContactDensityAPI
variable {R : Type*} [CommRing R]

theorem contactDensityAction_apply (w : R) (f g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R w f g =
      wittAction R (contactVectorField R 1 f) g + w • (specialDeriv R (Sum.inl 0) f * g) := rfl

/-- `contactDensityAction R w` preserves the `ZMod 2`-grading: `Λ_a × Λ_b → Λ_{a + b}`. -/
theorem contactDensityAction_mem_grading {a b : ZMod 2} {f g : DividedPowerGrassmann R 1 1}
    (w : R) (hf : f ∈ dpGrassmannGrading R 1 1 a) (hg : g ∈ dpGrassmannGrading R 1 1 b) :
    contactDensityAction R w f g ∈ dpGrassmannGrading R 1 1 (a + b) := by
  rw [contactDensityAction_apply]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ w ?_)
  · rw [add_comm a b]
    exact (isSuperderivation_wittAction (R := R) (m := 1) (n := 1) (d := a)
      (contactVectorField_mem_wittGrading (a := a) hf)).map_mem hg
  · refine SetLike.mul_mem_graded ?_ hg
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf

private lemma wittAction_contactVectorField_apply_of_mem {c : ZMod 2}
    {u : DividedPowerGrassmann R 1 1} (hu : u ∈ dpGrassmannGrading R 1 1 c)
    (v : DividedPowerGrassmann R 1 1) :
    wittAction R (contactVectorField R 1 u) v =
      ((2 : R) • u - oddEulerOp R 1 u) * specialDeriv R (Sum.inl 0) v -
        koszulSign c 1 •
          ((specialDeriv R (Sum.inr 0) u -
              coordTheta R * specialDeriv R (Sum.inl 0) u) *
            specialDeriv R (Sum.inr 0) v) := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [wittAction_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_singleton, hdef0, contactVectorField_apply_inl,
    contactVectorField_apply_inr_of_mem hu 0, neg_mul, (units_smul_mul _ _ _).1, sub_eq_add_neg]
  rfl

private lemma specialDeriv_inl_contactBracket_of_mem {a b : ZMod 2}
    {f g : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (hg : g ∈ dpGrassmannGrading R 1 1 b) :
    specialDeriv R (Sum.inl 0) (contactBracket R 1 f g) =
      wittAction R (contactVectorField R 1 f) (specialDeriv R (Sum.inl 0) g) -
        koszulSign a b •
          wittAction R (contactVectorField R 1 g) (specialDeriv R (Sum.inl 0) f) := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  have hE_f : (2 : R) • f - oddEulerOp R 1 f ∈ dpGrassmannGrading R 1 1 a :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hf) (oddEulerOp_mem_grading hf)
  have hE_g : (2 : R) • g - oddEulerOp R 1 g ∈ dpGrassmannGrading R 1 1 b :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hg) (oddEulerOp_mem_grading hg)
  have hdt_f : specialDeriv R (Sum.inl 0) f ∈ dpGrassmannGrading R 1 1 a := by
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf
  have hdt2_f : specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) f) ∈
      dpGrassmannGrading R 1 1 a := by
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hdt_f
  have hdt_g : specialDeriv R (Sum.inl 0) g ∈ dpGrassmannGrading R 1 1 b := by
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hg
  have hdθ_f : specialDeriv R (Sum.inr 0) f ∈ dpGrassmannGrading R 1 1 (a + 1) := by
    simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr 0)).map_mem hf
  have hdθ_g : specialDeriv R (Sum.inr 0) g ∈ dpGrassmannGrading R 1 1 (b + 1) := by
    simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr 0)).map_mem hg
  have hdθ_dt_f : specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) f) ∈
      dpGrassmannGrading R 1 1 (a + 1) := by
    simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr 0)).map_mem hdt_f
  have hcomm_dt : ∀ u : DividedPowerGrassmann R 1 1,
      specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inr 0) u) =
        specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) u) := fun u ↦ by
    rw [specialDeriv_comp_comm, varParity_inl, varParity_inr, koszulSign_zero_left, one_smul]
  have hdt_θ : ∀ u : DividedPowerGrassmann R 1 1,
      specialDeriv R (Sum.inl 0) (coordTheta R * u) =
        coordTheta R * specialDeriv R (Sum.inl 0) u := fun u ↦ by
    have h := (isSuperderivation_specialDeriv R (m := 1) (n := 1) (Sum.inl 0)).leibniz
      coordTheta_mem_dpGrassmannGrading_one u
    rw [coordTheta_def, specialDeriv_genVar, varParity_inl] at h
    simpa [coordTheta_def] using h
  have hE_def : ∀ u : DividedPowerGrassmann R 1 1,
      oddEulerOp R 1 u = coordTheta R * specialDeriv R (Sum.inr 0) u := fun u ↦ by
    rw [oddEulerOp_apply, Finset.univ_unique, Finset.sum_singleton, hdef0]; rfl
  rw [contactBracket_apply_of_mem hf g, Finset.univ_unique, Finset.sum_singleton, hdef0,
    map_sub, map_sub, wittAction_contactVectorField_apply_of_mem hf,
    wittAction_contactVectorField_apply_of_mem hg]
  have hdt_op := isSuperderivation_specialDeriv R (m := 1) (n := 1) (Sum.inl 0)
  rw [hdt_op.leibniz hE_f, hdt_op.leibniz hdt_f,
    Units.smul_def (koszulSign a 1)
      ((specialDeriv R (Sum.inr 0) f) * (specialDeriv R (Sum.inr 0) g)),
    map_zsmul, ← Units.smul_def, hdt_op.leibniz hdθ_f,
    Superalgebra.IsSuperCommutative.mul_comm_koszul hE_g hdt2_f]
  simp only [map_sub, map_smul, varParity_inl, koszulSign_zero_left, one_smul,
    hcomm_dt, hdt_θ, hE_def]
  have hθ_f : (koszulSign a b * koszulSign b 1) •
      ((coordTheta R * specialDeriv R (Sum.inl 0) g) *
        specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) f)) =
      coordTheta R * specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) f) *
        specialDeriv R (Sum.inl 0) g := by
    rw [mul_assoc (coordTheta R),
      Superalgebra.IsSuperCommutative.mul_comm_koszul hdt_g hdθ_dt_f,
      (units_smul_mul _ _ _).2, smul_smul, ← mul_assoc (coordTheta R)]
    have h1 : koszulSign a b * koszulSign b 1 * koszulSign b (a + 1) = 1 := by
      rcases eq_zero_or_eq_one a with rfl | rfl <;>
        rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
    rw [h1, one_smul]
  have hθ_g : specialDeriv R (Sum.inl 0) f *
      (coordTheta R * specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) g)) =
      koszulSign a 1 • (coordTheta R * specialDeriv R (Sum.inl 0) f *
        specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) g)) := by
    rw [← mul_assoc (specialDeriv R (Sum.inl 0) f),
      Superalgebra.IsSuperCommutative.mul_comm_koszul
        hdt_f coordTheta_mem_dpGrassmannGrading_one,
      (units_smul_mul _ _ _).1]
  have hcross : (koszulSign a b * koszulSign b 1) •
      (specialDeriv R (Sum.inr 0) g *
        specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) f)) =
      (-koszulSign a 1) • (specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) f) *
        specialDeriv R (Sum.inr 0) g) := by
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul hdθ_g hdθ_dt_f, smul_smul]
    congr 1
    rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  simp only [add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_neg, smul_smul, koszulSign_comm b a, koszulSign_mul_self, one_smul,
    sub_eq_add_neg]
  rw [hθ_f, hθ_g, hcross, Units.neg_smul]
  abel_nf

/-- `contactDensityAction R w` is a Lie supermodule representation of `k(1|1)` on `F_w`:
`ρ_w({f, g}_{k.b.}) h = ρ_w(f)(ρ_w(g) h) - (-1)^{ab} ρ_w(g)(ρ_w(f) h)`. -/
theorem contactDensityAction_bracket (w : R) {a b : ZMod 2}
    {f g : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (hg : g ∈ dpGrassmannGrading R 1 1 b)
    (h : DividedPowerGrassmann R 1 1) :
    contactDensityAction R w (contactBracket R 1 f g) h =
      contactDensityAction R w f (contactDensityAction R w g h) -
        koszulSign a b • contactDensityAction R w g (contactDensityAction R w f h) := by
  have hKf := contactVectorField_mem_wittGrading (a := a) hf
  have hKg := contactVectorField_mem_wittGrading (a := b) hg
  have hdt_f : specialDeriv R (Sum.inl 0) f ∈ dpGrassmannGrading R 1 1 a := by
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf
  have hdt_g : specialDeriv R (Sum.inl 0) g ∈ dpGrassmannGrading R 1 1 b := by
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hg
  rw [contactDensityAction_apply, ← wittBracket_contactVectorField,
    wittAction_wittBracket_of_mem hKf hKg, Superalgebra.supercommutator_linearMap_apply,
    specialDeriv_inl_contactBracket_of_mem hf hg,
    contactDensityAction_apply, contactDensityAction_apply,
    contactDensityAction_apply, contactDensityAction_apply]
  simp only [map_add, map_smul, sub_mul, mul_add, mul_smul_comm, smul_add, smul_sub]
  rw [(isSuperderivation_wittAction (R := R) (m := 1) (n := 1) (d := a) hKf).leibniz hdt_g h,
    (isSuperderivation_wittAction (R := R) (m := 1) (n := 1) (d := b) hKg).leibniz hdt_f h,
    ← mul_assoc (specialDeriv R (Sum.inl 0) f) (specialDeriv R (Sum.inl 0) g) h,
    Superalgebra.IsSuperCommutative.mul_comm_koszul hdt_f hdt_g]
  simp only [(units_smul_mul (koszulSign a b) _ _).1, mul_assoc (specialDeriv R (Sum.inl 0) g),
    smul_add, smul_smul, koszulSign_comm b a, sub_eq_add_neg]
  rw [← units_smul_comm_smul (koszulSign a b) w, ← units_smul_comm_smul (koszulSign a b) w,
    ← units_smul_comm_smul (koszulSign a b) w, ← units_smul_comm_smul (koszulSign a b) (w * w)]
  simp only [smul_smul, koszulSign_mul_self, one_smul]
  abel_nf

-- Specializations of `contactDensityAction R w` to `osp(1|2)` generators:

theorem contactDensityAction_one (w : R) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R w 1 g = wittAction R (ospEvenNeg R) g := by
  rw [contactDensityAction_apply, ospEvenNeg_def, specialDeriv_one, zero_mul, smul_zero, add_zero]

theorem contactDensityAction_coordT (w : R) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R w (coordT R) g = wittAction R (ospEvenCartan R) g + w • g := by
  rw [contactDensityAction_apply, ospEvenCartan_def, coordT_def, specialDeriv_genVar]
  simp only [↓reduceIte, one_mul]

theorem contactDensityAction_coordTheta (w : R) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R w (coordTheta R) g = wittAction R (nablaMinus R) g := by
  rw [contactDensityAction_apply, nablaMinus_def, coordTheta_def, specialDeriv_genVar]
  simp only [reduceCtorEq, ↓reduceIte, zero_mul, smul_zero, add_zero]

theorem contactDensityAction_coordTTheta (w : R) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R w (coordTTheta R) g =
      wittAction R (nablaPlus R) g + w • (coordTheta R * g) := by
  have hdt : specialDeriv R (Sum.inl 0) (coordTTheta R) = coordTheta R := by
    rw [coordTTheta_def, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp),
      coordTheta_def, genVar_inr]
    congr 1; ext i; fin_cases i; simp
  rw [contactDensityAction_apply, nablaPlus_def, hdt]

/-- Intertwining of `∇_+` with `D_θ` between `F_w` and `F_{w + 1}`:
`ρ_{w + 1}(∇_+)(D_θ f) + D_θ(ρ_w(∇_+) f) = -(w • f)`. -/
theorem contactDensityAction_nablaPlus_dThetaOp_add (w : R)
    (f : DividedPowerGrassmann R 1 1) :
    contactDensityAction R (w + 1) (coordTTheta R) (dThetaOp R f) +
      dThetaOp R (contactDensityAction R w (coordTTheta R) f) = -(w • f) := by
  rw [contactDensityAction_coordTTheta, contactDensityAction_coordTTheta, map_add, map_smul,
    dThetaOp_mul coordTheta_mem_dpGrassmannGrading_one, dThetaOp_coordTheta,
    koszulSign_one_one, Units.neg_smul, one_smul, neg_one_mul, add_smul, one_smul,
    smul_add, smul_neg, smul_neg]
  have hsum : wittAction R (nablaPlus R) (dThetaOp R f) +
      dThetaOp R (wittAction R (nablaPlus R) f) = -(coordTheta R * dThetaOp R f) :=
    wittAction_nablaPlus_dThetaOp_add f
  calc
    wittAction R (nablaPlus R) (dThetaOp R f) +
        (w • (coordTheta R * dThetaOp R f) + coordTheta R * dThetaOp R f) +
        (dThetaOp R (wittAction R (nablaPlus R) f) +
          (-(w • f) + -(w • (coordTheta R * dThetaOp R f))))
      = (wittAction R (nablaPlus R) (dThetaOp R f) +
          dThetaOp R (wittAction R (nablaPlus R) f)) +
        coordTheta R * dThetaOp R f + -(w • f) := by abel
    _ = -(w • f) := by rw [hsum]; abel

/-- Commutation of `(∂_t)^k` with `ρ_w(∇_+)` on `F_w` for all `k : ℕ`. -/
theorem contactDensityAction_nablaPlus_specialDeriv_inl_pow (w : R) (k : ℕ)
    (f : DividedPowerGrassmann R 1 1) :
    (specialDeriv R (Sum.inl 0) ^ k) (contactDensityAction R w (coordTTheta R) f) =
      contactDensityAction R (w + (2 * k : ℕ)) (coordTTheta R)
        ((specialDeriv R (Sum.inl 0) ^ k) f) -
        (k : R) • dThetaOp R ((specialDeriv R (Sum.inl 0) ^ (k - 1)) f) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : ∀ (u : R) (g : DividedPowerGrassmann R 1 1),
          specialDeriv R (Sum.inl 0) (contactDensityAction R u (coordTTheta R) g) =
            contactDensityAction R (u + 2) (coordTTheta R) (specialDeriv R (Sum.inl 0) g) -
              dThetaOp R g := fun u g ↦ by
        rw [contactDensityAction_coordTTheta, contactDensityAction_coordTTheta,
          wittAction_nablaPlus_apply, wittAction_nablaPlus_apply, map_add, map_smul,
          coordT_def, coordTheta_def]
        have hleib1 := (isSuperderivation_specialDeriv R (Sum.inl 0)).leibniz
          coordT_mem_dpGrassmannGrading_zero (wittAction R (nablaMinus R) g)
        rw [coordT_def, specialDeriv_genVar, varParity_inl] at hleib1
        simp only [↓reduceIte, one_mul, koszulSign_zero_left, one_smul] at hleib1
        have hleib2 := (isSuperderivation_specialDeriv R (Sum.inl 0)).leibniz
          coordTheta_mem_dpGrassmannGrading_one g
        rw [coordTheta_def, specialDeriv_genVar, varParity_inl] at hleib2
        simp only [reduceCtorEq, ↓reduceIte, zero_mul, zero_add, koszulSign_zero_left, one_smul]
          at hleib2
        have hcomm_nm : specialDeriv R (Sum.inl 0) (wittAction R (nablaMinus R) g) =
            wittAction R (nablaMinus R) (specialDeriv R (Sum.inl 0) g) := by
          have h1 := eq_add_of_sub_eq (wittAction_nablaMinus_sub_dThetaOp g)
          have h2 := eq_add_of_sub_eq
            (wittAction_nablaMinus_sub_dThetaOp (specialDeriv R (Sum.inl 0) g))
          rw [h1, h2, map_add, map_smul, dThetaOp_specialDeriv_inl,
            specialDeriv_comp_comm R (Sum.inl 0) (Sum.inr 0), varParity_inl, varParity_inr,
            koszulSign_zero_left, one_smul]
        have hnm_eq : wittAction R (nablaMinus R) g =
            (2 : R) • (coordTheta R * specialDeriv R (Sum.inl 0) g) - dThetaOp R g :=
          eq_sub_of_add_eq (wittAction_nablaMinus_add_dThetaOp g)
        rw [hleib1, hleib2, hcomm_nm, hnm_eq, coordTheta_def, add_smul u (2 : R)]
        abel
      rw [pow_succ', mul_apply_eq_comp, ih, map_sub, map_smul, hstep,
        ← dThetaOp_specialDeriv_inl, Nat.add_sub_cancel]
      conv_rhs => rw [mul_apply_eq_comp]
      cases k with
      | zero =>
          simp only [Nat.mul_zero, Nat.cast_zero, add_zero, pow_zero, one_apply_eq_self,
            zero_smul, sub_zero]
          have h2 : ((2 * (0 + 1) : ℕ) : R) = 2 := by push_cast; ring
          have h1 : ((0 + 1 : ℕ) : R) = 1 := by push_cast; ring
          rw [h2, h1, one_smul]
      | succ k =>
          have hwt : w + ((2 * (k + 1) : ℕ) : R) + 2 = w + ((2 * (k + 1 + 1) : ℕ) : R) := by
            push_cast; ring
          rw [hwt, Nat.add_sub_cancel, pow_succ' _ k, mul_apply_eq_comp]
          simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          abel

end ContactDensityAPI

end ContactDensityModule

end Papers.arxiv_2603_08280
end
