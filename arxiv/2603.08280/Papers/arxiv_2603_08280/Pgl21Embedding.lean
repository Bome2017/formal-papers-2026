module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Bovdi, D. Leites, "Gordan-Rankin-Cohen
   operators on the spaces of weighted densities in superdimension $1\vert 1$",
   arXiv:2603.08280v2, https://arxiv.org/abs/2603.08280v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_08280/README.md.
-/
public import Papers.arxiv_2603_08280.Gl11Modules

/-!
# $\mathfrak{pgl}(2|1) \subset \mathfrak{vect}(1|1)$ and Weighted Density Modules

Formalization of Section 3.4 (`\label{wild}`, eqs. `\eqref{vvol}`, `\eqref{Div}`,
`\eqref{sys}`) of V. Bovdi and D. Leites, *Gordan-Rankin-Cohen operators on the spaces of
weighted densities in superdimension $1\vert 1$* (`arXiv:2603.08280v2`), proved under standard
Lean axioms:

1. **Superdivergence and weighted density Lie derivative (`\eqref{vvol}`, `\eqref{Div}`)**:
   `superDiv`, the 1-cocycle identity `superDiv_wittBracket`, and the `vect(1|1)`-supermodule
   representation `vectDensityAction` on weighted densities
   $\mathcal{F}_w = \mathcal{F}\mathrm{vol}^w$.
2. **Graded embedding $\mathfrak{pgl}(2|1) \subset \mathfrak{vect}(1|1)$**:
   `pgl21Submodule`, its Lie superalgebra structure `instLieSuperalgebraPgl21`, the `8`-element
   basis `pgl21Basis` (`finrank = 8`), the graded identifications
   $\mathfrak{pgl}(2|1)_{-1} = \mathfrak{vect}(1|1)_{-1}$ and
   $\mathfrak{pgl}(2|1)_0 = \mathfrak{vect}(1|1)_0$, and the `4`-element basis
   $\{s_x, s_\xi, d_0, d_1\}$ of $\mathfrak{vect}(1|1)_1$ with divergence-free $d_0, d_1 \notin
   \mathfrak{pgl}(2|1)$.
3. **Reduction of positive-part annihilation to `\eqref{sys}`**:
   Because $[X_+, s_\xi] = s_x$ and $\mathfrak{pgl}(2|1)_1 = \mathrm{Span}(s_x, s_\xi)$, any vector
   in a $\mathfrak{pgl}(2|1)$-supermodule annihilated by $X_+$ and $s_\xi$ is annihilated by all of
   $\mathfrak{pgl}(2|1)_1$.
-/

namespace Papers.arxiv_2603_08280

open Superalgebra LieSuperalgebra

public section

/-! ### Section 3.4: Superdivergence (`\eqref{Div}`) and level-1 generators -/

section SuperDivergence

variable (R : Type*) [CommRing R]

/-- Superdivergence `Div(f ∂_x + g ∂_ξ) = ∂_x f + (-1)^{p(g)} ∂_ξ g` on `WittSuperalgebra R 1 1`. -/
noncomputable def superDiv : WittSuperalgebra R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1 where
  toFun D :=
    specialDeriv R (Sum.inl 0) (D (Sum.inl 0)) +
      specialDeriv R (Sum.inr 0) (proj (dpGrassmannGrading R 1 1) 0 (D (Sum.inr 0))) -
      specialDeriv R (Sum.inr 0) (proj (dpGrassmannGrading R 1 1) 1 (D (Sum.inr 0)))
  map_add' _ _ := by simp only [Pi.add_apply, map_add]; abel
  map_smul' _ _ := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add, smul_sub]

/-- Level-`-1` even generator `∂_x` of `vect(1|1)`. -/
noncomputable def delX : WittSuperalgebra R 1 1 := Pi.single (Sum.inl 0) 1

/-- Level-`-1` odd generator `∂_ξ` of `vect(1|1)`. -/
noncomputable def delXi : WittSuperalgebra R 1 1 := Pi.single (Sum.inr 0) 1

/-- Divided-power monomial `x^{(2)}` in `Λ_R(1, 1)`. -/
noncomputable def dpX2 : DividedPowerGrassmann R 1 1 := dpGrassmannMonomial R (Pi.single 0 2) ∅

/-- Monomial `x ξ` in `Λ_R(1, 1)`. -/
noncomputable def dpXXi : DividedPowerGrassmann R 1 1 := dpGrassmannMonomial R (Pi.single 0 1) {0}

/-- Level-`+1` even generator `s_x = 2 x^{(2)} ∂_x + x ξ ∂_ξ` of `pgl(2|1)`. -/
noncomputable def sX : WittSuperalgebra R 1 1 :=
  Pi.single (Sum.inl 0) ((2 : R) • dpX2 R) + Pi.single (Sum.inr 0) (dpXXi R)

/-- Level-`+1` odd generator `s_ξ = x ξ ∂_x` of `pgl(2|1)`. -/
noncomputable def sXi : WittSuperalgebra R 1 1 := Pi.single (Sum.inl 0) (dpXXi R)

/-- Divergence-free level-`+1` even basis vector `d_0 = 2 x^{(2)} ∂_x + 2 x ξ ∂_ξ`. -/
noncomputable def d0 : WittSuperalgebra R 1 1 :=
  Pi.single (Sum.inl 0) ((2 : R) • dpX2 R) + Pi.single (Sum.inr 0) ((2 : R) • dpXXi R)

/-- Divergence-free level-`+1` odd basis vector `d_1 = 2 x^{(2)} ∂_ξ`. -/
noncomputable def d1 : WittSuperalgebra R 1 1 := Pi.single (Sum.inr 0) ((2 : R) • dpX2 R)

lemma delX_def : delX R = Pi.single (Sum.inl 0) 1 := by rfl
lemma delXi_def : delXi R = Pi.single (Sum.inr 0) 1 := by rfl
lemma dpX2_def : dpX2 R = dpGrassmannMonomial R (Pi.single 0 2) ∅ := by rfl
lemma dpXXi_def : dpXXi R = dpGrassmannMonomial R (Pi.single 0 1) {0} := by rfl
lemma sX_def :
    sX R = Pi.single (Sum.inl 0) ((2 : R) • dpX2 R) + Pi.single (Sum.inr 0) (dpXXi R) := by rfl
lemma sXi_def : sXi R = Pi.single (Sum.inl 0) (dpXXi R) := by rfl
lemma d0_def : d0 R =
    Pi.single (Sum.inl 0) ((2 : R) • dpX2 R) + Pi.single (Sum.inr 0) ((2 : R) • dpXXi R) := by rfl
lemma d1_def : d1 R = Pi.single (Sum.inr 0) ((2 : R) • dpX2 R) := by rfl

end SuperDivergence

section SuperDivergenceAPI

variable {R : Type*} [CommRing R]

theorem superDiv_apply (D : WittSuperalgebra R 1 1) : superDiv R D =
    specialDeriv R (Sum.inl 0) (D (Sum.inl 0)) +
      specialDeriv R (Sum.inr 0) (proj (dpGrassmannGrading R 1 1) 0 (D (Sum.inr 0))) -
      specialDeriv R (Sum.inr 0) (proj (dpGrassmannGrading R 1 1) 1 (D (Sum.inr 0))) := by rfl

/-- On even vector fields `D ∈ wittGrading R 1 1 0`, `Div(D) = ∂_x(D_x) - ∂_ξ(D_ξ)`. -/
theorem superDiv_eq_of_mem_wittGrading_zero {D : WittSuperalgebra R 1 1}
    (hD : D ∈ wittGrading R 1 1 0) :
    superDiv R D =
      specialDeriv R (Sum.inl 0) (D (Sum.inl 0)) - specialDeriv R (Sum.inr 0) (D (Sum.inr 0)) := by
  have hg : D (Sum.inr 0) ∈ dpGrassmannGrading R 1 1 1 := by
    simpa using mem_wittGrading_iff.mp hD (Sum.inr 0)
  rw [superDiv_apply, proj_of_mem_ne _ hg (by decide), proj_of_mem_same _ hg, map_zero, add_zero]

/-- On odd vector fields `D ∈ wittGrading R 1 1 1`, `Div(D) = ∂_x(D_x) + ∂_ξ(D_ξ)`. -/
theorem superDiv_eq_of_mem_wittGrading_one {D : WittSuperalgebra R 1 1}
    (hD : D ∈ wittGrading R 1 1 1) :
    superDiv R D =
      specialDeriv R (Sum.inl 0) (D (Sum.inl 0)) + specialDeriv R (Sum.inr 0) (D (Sum.inr 0)) := by
  have hg : D (Sum.inr 0) ∈ dpGrassmannGrading R 1 1 0 := by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using mem_wittGrading_iff.mp hD (Sum.inr 0)
  rw [superDiv_apply, proj_of_mem_same _ hg, proj_of_mem_ne _ hg (by decide), map_zero, sub_zero]

/-- Homogeneous formula for `superDiv` on `D ∈ wittGrading R 1 1 d`. -/
theorem superDiv_eq_of_mem_wittGrading {d : ZMod 2} {D : WittSuperalgebra R 1 1}
    (hD : D ∈ wittGrading R 1 1 d) :
    superDiv R D = specialDeriv R (Sum.inl 0) (D (Sum.inl 0)) +
      koszulSign 1 (d + 1) • specialDeriv R (Sum.inr 0) (D (Sum.inr 0)) := by
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [superDiv_eq_of_mem_wittGrading_zero hD, zero_add, koszulSign_one_one, Units.neg_smul,
      one_smul, sub_eq_add_neg]
  · rw [superDiv_eq_of_mem_wittGrading_one hD, show (1 : ZMod 2) + 1 = 0 by decide,
      koszulSign_zero_right, one_smul]

/-- `superDiv R` preserves the `ZMod 2`-grading (`wittGrading R 1 1 d` to `dpGrassmannGrading`). -/
theorem superDiv_mem_dpGrassmannGrading {d : ZMod 2} {D : WittSuperalgebra R 1 1}
    (hD : D ∈ wittGrading R 1 1 d) : superDiv R D ∈ dpGrassmannGrading R 1 1 d := by
  have hf : D (Sum.inl 0) ∈ dpGrassmannGrading R 1 1 d := by
    simpa using mem_wittGrading_iff.mp hD (Sum.inl 0)
  have h1 : specialDeriv R (Sum.inl 0) (D (Sum.inl 0)) ∈ dpGrassmannGrading R 1 1 d := by
    simpa using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [superDiv_eq_of_mem_wittGrading_zero hD]
    have hg : D (Sum.inr 0) ∈ dpGrassmannGrading R 1 1 1 := by
      simpa using mem_wittGrading_iff.mp hD (Sum.inr 0)
    have h2 : specialDeriv R (Sum.inr 0) (D (Sum.inr 0)) ∈ dpGrassmannGrading R 1 1 0 := by
      simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
        (isSuperderivation_specialDeriv R (Sum.inr 0)).map_mem hg
    exact (dpGrassmannGrading R 1 1 0).sub_mem h1 h2
  · rw [superDiv_eq_of_mem_wittGrading_one hD]
    have hg : D (Sum.inr 0) ∈ dpGrassmannGrading R 1 1 0 := by
      simpa [show (1 : ZMod 2) + 1 = 0 by decide] using mem_wittGrading_iff.mp hD (Sum.inr 0)
    have h2 : specialDeriv R (Sum.inr 0) (D (Sum.inr 0)) ∈ dpGrassmannGrading R 1 1 1 := by
      simpa using (isSuperderivation_specialDeriv R (Sum.inr 0)).map_mem hg
    exact (dpGrassmannGrading R 1 1 1).add_mem h1 h2

private lemma specialDeriv_inl_x : specialDeriv R (Sum.inl 0)
    (dpGrassmannMonomial R (Pi.single (0 : Fin 1) 1) (∅ : Finset (Fin 1))) = 1 := by
  rw [← genVar_inl, specialDeriv_genVar]; simp

private lemma specialDeriv_inr_x : specialDeriv R (Sum.inr 0)
    (dpGrassmannMonomial R (Pi.single (0 : Fin 1) 1) (∅ : Finset (Fin 1))) = 0 := by
  rw [← genVar_inl, specialDeriv_genVar]; simp

private lemma specialDeriv_inl_xi : specialDeriv R (Sum.inl 0)
    (dpGrassmannMonomial R (0 : Fin 1 → ℕ) ({0} : Finset (Fin 1))) = 0 := by
  rw [← genVar_inr, specialDeriv_genVar]; simp

private lemma specialDeriv_inr_xi : specialDeriv R (Sum.inr 0)
    (dpGrassmannMonomial R (0 : Fin 1 → ℕ) ({0} : Finset (Fin 1))) = 1 := by
  rw [← genVar_inr, specialDeriv_genVar]; simp

private lemma specialDeriv_inl_dpX2 :
    specialDeriv R (Sum.inl 0) (dpX2 R) = genVar R (Sum.inl 0) := by
  rw [dpX2, specialDeriv_inl_monomial, Pi.single_eq_same, ite_eq_left (by omega), genVar_inl]
  congr 1; funext k; fin_cases k; simp

private lemma specialDeriv_inr_dpX2 : specialDeriv R (Sum.inr 0) (dpX2 R) = 0 := by
  simp [dpX2, specialDeriv_inr_monomial]

private lemma specialDeriv_inl_dpXXi :
    specialDeriv R (Sum.inl 0) (dpXXi R) = genVar R (Sum.inr 0) := by
  rw [dpXXi, specialDeriv_inl_monomial, Pi.single_eq_same, ite_eq_left (by omega), genVar_inr]
  congr 1; funext k; fin_cases k; simp

private lemma specialDeriv_inr_dpXXi :
    specialDeriv R (Sum.inr 0) (dpXXi R) = genVar R (Sum.inl 0) := by
  have hks : Finset.koszulSign (R := ℤ) ({0} : Finset (Fin 1)) 0 = 1 := by
    rw [← Finset.insert_empty, Finset.koszulSign_insert_self, Finset.koszulSign_empty]
  rw [dpXXi, specialDeriv_inr_monomial, ite_eq_left (Finset.mem_singleton_self 0), genVar_inl, hks]
  simp

private lemma pi_single_mem_wittGrading (y : Fin 1 ⊕ Fin 1) (d : ZMod 2)
    {f : DividedPowerGrassmann R 1 1} (hf : f ∈ dpGrassmannGrading R 1 1 (d + varParity y)) :
    (Pi.single y f : WittSuperalgebra R 1 1) ∈ wittGrading R 1 1 d :=
  mem_wittGrading_iff.mpr fun z ↦ by
    by_cases hz : z = y
    · subst hz; simpa using hf
    · simp [Pi.single_eq_of_ne hz]

private lemma dpX2_mem_grading : dpX2 R ∈ dpGrassmannGrading R 1 1 0 := by
  simpa [dpX2] using dpGrassmannMonomial_mem_grading (R := R) (Pi.single 0 2) ∅

private lemma dpXXi_mem_grading : dpXXi R ∈ dpGrassmannGrading R 1 1 1 := by
  simpa [dpXXi] using dpGrassmannMonomial_mem_grading (R := R) (Pi.single 0 1) {0}

theorem delX_mem_wittGrading : delX R ∈ wittGrading R 1 1 0 :=
  pi_single_mem_wittGrading (Sum.inl 0) 0 (by simpa using SetLike.GradedOne.one_mem)

theorem delXi_mem_wittGrading : delXi R ∈ wittGrading R 1 1 1 :=
  pi_single_mem_wittGrading (Sum.inr 0) 1
    (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using SetLike.GradedOne.one_mem)

theorem sX_mem_wittGrading : sX R ∈ wittGrading R 1 1 0 :=
  (wittGrading R 1 1 0).add_mem (pi_single_mem_wittGrading (Sum.inl 0) 0
      (by simpa using (dpGrassmannGrading R 1 1 0).smul_mem (2 : R) dpX2_mem_grading))
    (pi_single_mem_wittGrading (Sum.inr 0) 0 (by simpa using dpXXi_mem_grading))

theorem sXi_mem_wittGrading : sXi R ∈ wittGrading R 1 1 1 :=
  pi_single_mem_wittGrading (Sum.inl 0) 1 (by simpa using dpXXi_mem_grading)

theorem d0_mem_wittGrading : d0 R ∈ wittGrading R 1 1 0 :=
  (wittGrading R 1 1 0).add_mem (pi_single_mem_wittGrading (Sum.inl 0) 0
      (by simpa using (dpGrassmannGrading R 1 1 0).smul_mem (2 : R) dpX2_mem_grading))
    (pi_single_mem_wittGrading (Sum.inr 0) 0
      (by simpa using (dpGrassmannGrading R 1 1 1).smul_mem (2 : R) dpXXi_mem_grading))

theorem d1_mem_wittGrading : d1 R ∈ wittGrading R 1 1 1 :=
  pi_single_mem_wittGrading (Sum.inr 0) 1 (by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
      (dpGrassmannGrading R 1 1 0).smul_mem (2 : R) dpX2_mem_grading)

/-- Superdivergence `Div(s_x) = x`. -/
@[simp] theorem superDiv_sX : superDiv R (sX R) = genVar R (Sum.inl 0) := by
  rw [superDiv_eq_of_mem_wittGrading_zero sX_mem_wittGrading]
  simp [sX, specialDeriv_inl_dpX2, specialDeriv_inr_dpXXi]; module

/-- Superdivergence `Div(s_ξ) = ξ`. -/
@[simp] theorem superDiv_sXi : superDiv R (sXi R) = genVar R (Sum.inr 0) := by
  rw [superDiv_eq_of_mem_wittGrading_one sXi_mem_wittGrading]; simp [sXi, specialDeriv_inl_dpXXi]

/-- Superdivergence `Div(d_0) = 0`. -/
@[simp] theorem superDiv_d0 : superDiv R (d0 R) = 0 := by
  rw [superDiv_eq_of_mem_wittGrading_zero d0_mem_wittGrading]
  simp [d0, specialDeriv_inl_dpX2, specialDeriv_inr_dpXXi]

/-- Superdivergence `Div(d_1) = 0`. -/
@[simp] theorem superDiv_d1 : superDiv R (d1 R) = 0 := by
  rw [superDiv_eq_of_mem_wittGrading_one d1_mem_wittGrading]; simp [d1, specialDeriv_inr_dpX2]

end SuperDivergenceAPI

/-! ### Section 3.4: Weighted density Lie derivative (`\eqref{vvol}`) and divergence cocycle -/

section VectDensityModule

/-- Lie derivative action `L_D(f vol^w) = (D(f) + w Div(D) f) vol^w` of `vect(1|1)` on the space
`F_w` of weighted densities of weight `w`. -/
noncomputable def vectDensityAction (R : Type*) [CommRing R] (w : R) :
    WittSuperalgebra R 1 1 →ₗ[R]
      (DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1) where
  toFun D := wittAction R D + w • LinearMap.mulLeft R (superDiv R D)
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
      add_mul, smul_add]; abel
  map_smul' c _ := LinearMap.ext fun _ ↦ by
    simp only [map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      smul_mul_assoc, RingHom.id_apply, smul_add, smul_comm c w]

section VectDensityAPI

variable {R : Type*} [CommRing R]

@[simp] theorem vectDensityAction_apply (w : R) (D : WittSuperalgebra R 1 1)
    (f : DividedPowerGrassmann R 1 1) :
    vectDensityAction R w D f = wittAction R D f + w • (superDiv R D * f) := by rfl

/-- `vectDensityAction R w D` is homogeneous of parity `d` whenever `D ∈ wittGrading R 1 1 d`. -/
theorem vectDensityAction_mem_grading (w : R) {d p : ZMod 2} {D : WittSuperalgebra R 1 1}
    (hD : D ∈ wittGrading R 1 1 d) {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) :
    vectDensityAction R w D f ∈ dpGrassmannGrading R 1 1 (p + d) := by
  rw [vectDensityAction_apply]
  refine (dpGrassmannGrading R 1 1 (p + d)).add_mem
    ((isSuperderivation_wittAction hD).map_mem hf)
    ((dpGrassmannGrading R 1 1 (p + d)).smul_mem w ?_)
  rw [add_comm p d]
  exact SetLike.mul_mem_graded (superDiv_mem_dpGrassmannGrading hD) hf

private lemma units_smul_mul {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) ∧ a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_comm_smul {M : Type*} [AddCommGroup M] [Module R M]
    (u : ℤˣ) (c : R) (x : M) : u • (c • x) = c • (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma specialDeriv_inr_self (f : DividedPowerGrassmann R 1 1) :
    specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inr 0) f) = 0 := by
  rw [← (dpGrassmannBasis R 1 1).linearCombination_repr f, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun ⟨α, u⟩ _ ↦ ?_
  rw [map_smul, map_smul, dpGrassmannBasis_apply, specialDeriv_inr_monomial]
  by_cases h0 : (0 : Fin 1) ∈ u
  · rw [ite_eq_left h0, map_zsmul, specialDeriv_inr_monomial,
      ite_eq_right (Finset.notMem_erase 0 u), zsmul_zero, smul_zero]
  · rw [ite_eq_right h0, map_zero, smul_zero]

private lemma wittAction_one_one_apply (D : WittSuperalgebra R 1 1)
    (f : DividedPowerGrassmann R 1 1) :
    wittAction R D f = D (Sum.inl 0) * specialDeriv R (Sum.inl 0) f +
      D (Sum.inr 0) * specialDeriv R (Sum.inr 0) f := by
  rw [wittAction_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_singleton, show (default : Fin 1) = 0 from Subsingleton.elim _ _]

private noncomputable def superDivCross (i j : ZMod 2)
    (D₁ D₂ : WittSuperalgebra R 1 1) : DividedPowerGrassmann R 1 1 :=
  specialDeriv R (Sum.inl 0) (D₁ (Sum.inl 0)) * specialDeriv R (Sum.inl 0) (D₂ (Sum.inl 0)) +
    specialDeriv R (Sum.inl 0) (D₁ (Sum.inr 0)) * specialDeriv R (Sum.inr 0) (D₂ (Sum.inl 0)) +
    koszulSign 1 (i + j + 1) •
      (specialDeriv R (Sum.inr 0) (D₁ (Sum.inl 0)) * specialDeriv R (Sum.inl 0) (D₂ (Sum.inr 0)) +
        specialDeriv R (Sum.inr 0) (D₁ (Sum.inr 0)) * specialDeriv R (Sum.inr 0) (D₂ (Sum.inr 0)))

private lemma comp_rearrange_helper {G : Type*} [AddCommGroup G]
    (a₁ a₂ b₁ b₂ c₁ c₂ d : G) :
    (a₁ + a₂ + (b₁ + b₂)) + (c₁ + c₂ + d) =
      (a₂ + c₂ + b₂) + (a₁ + b₁ + (c₁ + d)) := by abel

private lemma cross_symm_helper {G : Type*} [AddCommGroup G] (i j : ZMod 2)
    (p₁ p₂ p₃ p₄ : G) :
    koszulSign i j • p₁ + koszulSign (i + 1) (j + 1) • p₂ +
      koszulSign 1 (i + j + 1) • (koszulSign (i + 1) (j + 1) • p₃ + koszulSign i j • p₄) =
      koszulSign i j • (p₁ + p₃ + koszulSign 1 (j + i + 1) • (p₂ + p₄)) := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp only [zero_add, add_zero, show (1 : ZMod 2) + 1 = 0 by decide,
      koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
      one_smul, Units.neg_smul] <;> abel

private lemma superDiv_wittAction_comp {i j : ZMod 2} {D₁ D₂ : WittSuperalgebra R 1 1}
    (hD₁ : D₁ ∈ wittGrading R 1 1 i) (hD₂ : D₂ ∈ wittGrading R 1 1 j) :
    superDiv R (fun z ↦ wittAction R D₁ (D₂ z)) =
      wittAction R D₁ (superDiv R D₂) + superDivCross i j D₁ D₂ := by
  have hcomp : (fun z ↦ wittAction R D₁ (D₂ z)) ∈ wittGrading R 1 1 (i + j) :=
    mem_wittGrading_iff.mpr fun z ↦ by
      rw [show i + j + varParity z = (j + varParity z) + i by abel]
      exact (isSuperderivation_wittAction hD₁).map_mem (mem_wittGrading_iff.mp hD₂ z)
  have hf₁ : D₁ (Sum.inl 0) ∈ dpGrassmannGrading R 1 1 i := by
    simpa using mem_wittGrading_iff.mp hD₁ (Sum.inl 0)
  have hg₁ : D₁ (Sum.inr 0) ∈ dpGrassmannGrading R 1 1 (i + 1) := by
    simpa using mem_wittGrading_iff.mp hD₁ (Sum.inr 0)
  rw [superDiv_eq_of_mem_wittGrading hcomp, superDiv_eq_of_mem_wittGrading hD₂,
    wittAction_one_one_apply, wittAction_one_one_apply, wittAction_one_one_apply]
  have hdx1 := (isSuperderivation_specialDeriv R (Sum.inl 0)).leibniz hf₁
    (specialDeriv R (Sum.inl 0) (D₂ (Sum.inl 0)))
  have hdx2 := (isSuperderivation_specialDeriv R (Sum.inl 0)).leibniz hg₁
    (specialDeriv R (Sum.inr 0) (D₂ (Sum.inl 0)))
  have hdxi1 := (isSuperderivation_specialDeriv R (Sum.inr 0)).leibniz hf₁
    (specialDeriv R (Sum.inl 0) (D₂ (Sum.inr 0)))
  have hdxi2 := (isSuperderivation_specialDeriv R (Sum.inr 0)).leibniz hg₁
    (specialDeriv R (Sum.inr 0) (D₂ (Sum.inr 0)))
  simp only [varParity_inl, varParity_inr, koszulSign_zero_left, one_smul] at hdx1 hdx2 hdxi1 hdxi2
  have hcomm1 : specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inr 0) (D₂ (Sum.inl 0))) =
      specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) (D₂ (Sum.inl 0))) := by
    simpa [varParity_inl, koszulSign_zero_left] using
      specialDeriv_comp_comm R (Sum.inl 0) (Sum.inr 0) (D₂ (Sum.inl 0))
  have hcomm2 : specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) (D₂ (Sum.inr 0))) =
      specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inr 0) (D₂ (Sum.inr 0))) := by
    simpa [varParity_inl, koszulSign_zero_right] using
      specialDeriv_comp_comm R (Sum.inr 0) (Sum.inl 0) (D₂ (Sum.inr 0))
  have hsign : koszulSign 1 (i + j + 1) * koszulSign 1 i = koszulSign 1 (j + 1) := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
  rw [map_add, map_add, map_add, map_add, hdx1, hdx2, hdxi1, hdxi2, hcomm1, hcomm2,
    specialDeriv_inr_self, mul_zero, smul_zero, add_zero, superDivCross]
  conv_rhs =>
    rw [Units.smul_def (koszulSign 1 (j + 1)), map_zsmul, map_zsmul, ← Units.smul_def,
      ← Units.smul_def, specialDeriv_inr_self, smul_zero, add_zero]
  simp only [mul_add, smul_add, smul_smul, hsign, (units_smul_mul _ _ _).2]
  exact comp_rearrange_helper _ _ _ _ _ _ _

private lemma dp_mul_comm_koszul {a b : ZMod 2} {x y : DividedPowerGrassmann R 1 1}
    (hx : x ∈ dpGrassmannGrading R 1 1 a) (hy : y ∈ dpGrassmannGrading R 1 1 b) :
    x * y = koszulSign a b • (y * x) :=
  Superalgebra.IsSuperCommutative.mul_comm_koszul hx hy

private lemma sub_add_right_helper {G : Type*} [AddCommGroup G] (x c y : G) :
    (x + c) - (y + c) = x - y := by abel

private lemma bracket_rearrange_helper {G : Type*} [AddCommGroup G] (a₁ a₂ b₁ b₂ c₁ c₂ d : G) :
    a₁ + -a₂ + (b₁ + -b₂) =
      a₁ + (b₁ + c₁) + (c₂ + d) + -(a₂ + (b₂ + c₂) + (c₁ + d)) := by abel

private lemma dx_inl_mem {k : ZMod 2} {D : WittSuperalgebra R 1 1}
    (hD : D ∈ wittGrading R 1 1 k) :
    specialDeriv R (Sum.inl 0) (D (Sum.inl 0)) ∈ dpGrassmannGrading R 1 1 k := by
  simpa [varParity_inl] using
    (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem (mem_wittGrading_iff.mp hD (Sum.inl 0))

private lemma dx_inr_mem {k : ZMod 2} {D : WittSuperalgebra R 1 1}
    (hD : D ∈ wittGrading R 1 1 k) :
    specialDeriv R (Sum.inl 0) (D (Sum.inr 0)) ∈ dpGrassmannGrading R 1 1 (k + 1) := by
  simpa [varParity_inl] using
    (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem (mem_wittGrading_iff.mp hD (Sum.inr 0))

private lemma dxi_inl_mem {k : ZMod 2} {D : WittSuperalgebra R 1 1}
    (hD : D ∈ wittGrading R 1 1 k) :
    specialDeriv R (Sum.inr 0) (D (Sum.inl 0)) ∈ dpGrassmannGrading R 1 1 (k + 1) := by
  simpa [varParity_inr] using
    (isSuperderivation_specialDeriv R (Sum.inr 0)).map_mem (mem_wittGrading_iff.mp hD (Sum.inl 0))

private lemma dxi_inr_mem {k : ZMod 2} {D : WittSuperalgebra R 1 1}
    (hD : D ∈ wittGrading R 1 1 k) :
    specialDeriv R (Sum.inr 0) (D (Sum.inr 0)) ∈ dpGrassmannGrading R 1 1 k := by
  have h :=
    (isSuperderivation_specialDeriv R (Sum.inr 0)).map_mem (mem_wittGrading_iff.mp hD (Sum.inr 0))
  rwa [varParity_inr, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero] at h

private lemma superDivCross_symm {i j : ZMod 2} {D₁ D₂ : WittSuperalgebra R 1 1}
    (hD₁ : D₁ ∈ wittGrading R 1 1 i) (hD₂ : D₂ ∈ wittGrading R 1 1 j) :
    superDivCross i j D₁ D₂ = koszulSign i j • superDivCross j i D₂ D₁ := by
  rw [superDivCross, superDivCross,
    dp_mul_comm_koszul (dx_inl_mem hD₁) (dx_inl_mem hD₂),
    dp_mul_comm_koszul (dx_inr_mem hD₁) (dxi_inl_mem hD₂),
    dp_mul_comm_koszul (dxi_inl_mem hD₁) (dx_inr_mem hD₂),
    dp_mul_comm_koszul (dxi_inr_mem hD₁) (dxi_inr_mem hD₂)]
  exact cross_symm_helper i j _ _ _ _

/-- 1-cocycle identity for `superDiv` on `WittSuperalgebra R 1 1`:
`Div([D₁, D₂]) = D₁(Div D₂) - (-1)^{ij} D₂(Div D₁)` for `D₁ ∈ g_i` and `D₂ ∈ g_j`. -/
theorem superDiv_wittBracket {i j : ZMod 2} {D₁ D₂ : WittSuperalgebra R 1 1}
    (hD₁ : D₁ ∈ wittGrading R 1 1 i) (hD₂ : D₂ ∈ wittGrading R 1 1 j) :
    superDiv R (wittBracket R D₁ D₂) =
      wittAction R D₁ (superDiv R D₂) - koszulSign i j • wittAction R D₂ (superDiv R D₁) := by
  have hbr : wittBracket R D₁ D₂ =
      (fun z ↦ wittAction R D₁ (D₂ z)) - koszulSign i j • (fun z ↦ wittAction R D₂ (D₁ z)) :=
    funext fun z ↦ wittBracket_apply_of_mem hD₁ hD₂ z
  rw [hbr, map_sub, Units.smul_def, map_zsmul, ← Units.smul_def,
    superDiv_wittAction_comp hD₁ hD₂, superDiv_wittAction_comp hD₂ hD₁,
    smul_add, ← superDivCross_symm hD₁ hD₂]
  exact sub_add_right_helper _ _ _

/-- `vectDensityAction R w` is a Lie supermodule representation of `vect(1|1)` on `F_w`:
`L_{[D₁, D₂]} = [L_{D₁}, L_{D₂}]` for homogeneous vector fields `D₁ ∈ g_i` and `D₂ ∈ g_j`. -/
theorem vectDensityAction_wittBracket (w : R) {i j : ZMod 2} {D₁ D₂ : WittSuperalgebra R 1 1}
    (hD₁ : D₁ ∈ wittGrading R 1 1 i) (hD₂ : D₂ ∈ wittGrading R 1 1 j) :
    vectDensityAction R w (wittBracket R D₁ D₂) =
      supercommutator i j (vectDensityAction R w D₁) (vectDensityAction R w D₂) := by
  have hdiv₁ := superDiv_mem_dpGrassmannGrading hD₁
  have hdiv₂ := superDiv_mem_dpGrassmannGrading hD₂
  refine LinearMap.ext fun f ↦ ?_
  rw [Superalgebra.supercommutator_linearMap_apply, vectDensityAction_apply,
    wittAction_wittBracket_of_mem hD₁ hD₂, Superalgebra.supercommutator_linearMap_apply,
    superDiv_wittBracket hD₁ hD₂, vectDensityAction_apply, vectDensityAction_apply,
    vectDensityAction_apply, vectDensityAction_apply]
  simp only [map_add, map_smul, sub_mul, mul_add, mul_smul_comm, smul_add, smul_sub]
  rw [(isSuperderivation_wittAction hD₁).leibniz hdiv₂ f,
    (isSuperderivation_wittAction hD₂).leibniz hdiv₁ f,
    ← mul_assoc (superDiv R D₁) (superDiv R D₂) f,
    dp_mul_comm_koszul hdiv₁ hdiv₂]
  simp only [(units_smul_mul (koszulSign i j) _ _).1, mul_assoc (superDiv R D₂),
    smul_add, smul_smul, koszulSign_comm j i, sub_eq_add_neg]
  rw [← units_smul_comm_smul (koszulSign i j) w, ← units_smul_comm_smul (koszulSign i j) w,
    ← units_smul_comm_smul (koszulSign i j) w, ← units_smul_comm_smul (koszulSign i j) (w * w)]
  simp only [smul_smul, koszulSign_mul_self, one_smul]
  exact bracket_rearrange_helper _ _ _ _ _ _ _

end VectDensityAPI

end VectDensityModule

/-! ### Section 3.4: Embedded $\mathfrak{pgl}(2|1) \subset \mathfrak{vect}(1|1)$ -/

section Pgl21Embedding

/-- Embedded graded Lie superalgebra `pgl(2|1) ⊂ vect(1|1)`, spanned by level `-1`
(`∂_x, ∂_ξ`), level `0` (`X_-, H_1, H_2, X_+`), and level `+1` (`s_x, s_ξ`). -/
noncomputable def pgl21Submodule (R : Type*) [CommRing R] : Submodule R (WittSuperalgebra R 1 1) :=
  Submodule.span R {delX R, delXi R, XMinus R, H1 R, H2 R, XPlus R, sX R, sXi R}

/-- Positive-degree part `pgl(2|1)_1 = Span(s_x, s_ξ)` inside `vect(1|1)`. -/
noncomputable def pgl21PosSubmodule (R : Type*) [CommRing R] :
    Submodule R (WittSuperalgebra R 1 1) :=
  Submodule.span R {sX R, sXi R}

lemma pgl21Submodule_def (R : Type*) [CommRing R] :
    pgl21Submodule R =
      Submodule.span R {delX R, delXi R, XMinus R, H1 R, H2 R, XPlus R, sX R, sXi R} := by rfl

lemma pgl21PosSubmodule_def (R : Type*) [CommRing R] :
    pgl21PosSubmodule R = Submodule.span R {sX R, sXi R} := by rfl

end Pgl21Embedding

section Pgl21BracketAPI

variable {R : Type*} [CommRing R]

private lemma wittBracket_pi_single_of_mem {i j : ZMod 2} {y₁ y₂ : Fin 1 ⊕ Fin 1}
    {f₁ f₂ : DividedPowerGrassmann R 1 1}
    (hf₁ : f₁ ∈ dpGrassmannGrading R 1 1 (i + varParity y₁))
    (hf₂ : f₂ ∈ dpGrassmannGrading R 1 1 (j + varParity y₂)) (z : Fin 1 ⊕ Fin 1) :
    wittBracket R (Pi.single y₁ f₁) (Pi.single y₂ f₂) z =
      (if z = y₂ then f₁ * specialDeriv R y₁ f₂ else 0) -
        koszulSign i j • (if z = y₁ then f₂ * specialDeriv R y₂ f₁ else 0) := by
  rw [wittBracket_apply_of_mem (pi_single_mem_wittGrading y₁ i hf₁)
      (pi_single_mem_wittGrading y₂ j hf₂) z, wittAction_apply, wittAction_apply,
    Finset.sum_eq_single y₁ (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
      (fun h ↦ absurd (Finset.mem_univ y₁) h),
    Finset.sum_eq_single y₂ (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
      (fun h ↦ absurd (Finset.mem_univ y₂) h)]
  simp only [Pi.single_eq_same]
  rcases eq_or_ne z y₂ with rfl | hz₂ <;> rcases eq_or_ne z y₁ with rfl | hz₁ <;> simp [*]

private lemma wittBracket_single_eq (i j : ZMod 2) {y₁ y₂ : Fin 1 ⊕ Fin 1}
    {f₁ f₂ : DividedPowerGrassmann R 1 1}
    (hf₁ : f₁ ∈ dpGrassmannGrading R 1 1 (i + varParity y₁))
    (hf₂ : f₂ ∈ dpGrassmannGrading R 1 1 (j + varParity y₂))
    {rhs : WittSuperalgebra R 1 1}
    (hrhs : ∀ z : Fin 1 ⊕ Fin 1,
      (if z = y₂ then f₁ * specialDeriv R y₁ f₂ else 0) -
        koszulSign i j • (if z = y₁ then f₂ * specialDeriv R y₂ f₁ else 0) = rhs z) :
    wittBracket R (Pi.single y₁ f₁) (Pi.single y₂ f₂) = rhs :=
  funext fun z ↦ (wittBracket_pi_single_of_mem hf₁ hf₂ z).trans (hrhs z)

private lemma mul_x_x : dpGrassmannMonomial R (Pi.single 0 1) (∅ : Finset (Fin 1)) *
    dpGrassmannMonomial R (Pi.single 0 1) (∅ : Finset (Fin 1)) = (2 : R) • dpX2 R := by
  conv_lhs => arg 1; rw [← genVar_inl (R := R) 0]
  rw [genVar_inl_mul_dpGrassmannMonomial, Pi.single_eq_same, dpX2,
    show (Pi.single (0 : Fin 1) 1) + Pi.single (0 : Fin 1) 1 = Pi.single (0 : Fin 1) 2 from
      funext fun k ↦ by fin_cases k; simp, ← Nat.cast_smul_eq_nsmul (R := R)]; simp

private lemma mul_x_xi : dpGrassmannMonomial R (Pi.single 0 1) (∅ : Finset (Fin 1)) *
    dpGrassmannMonomial R (0 : Fin 1 → ℕ) ({0} : Finset (Fin 1)) = dpXXi R := by
  rw [← genVar_inl, genVar_inl_mul_dpGrassmannMonomial, dpXXi]; simp

private lemma mul_xi_x : dpGrassmannMonomial R (0 : Fin 1 → ℕ) ({0} : Finset (Fin 1)) *
    dpGrassmannMonomial R (Pi.single 0 1) (∅ : Finset (Fin 1)) = dpXXi R := by
  rw [← genVar_inr, genVar_inr_mul_dpGrassmannMonomial, dpXXi]; simp

private lemma mul_xi_xi : dpGrassmannMonomial R (0 : Fin 1 → ℕ) ({0} : Finset (Fin 1)) *
    dpGrassmannMonomial R (0 : Fin 1 → ℕ) ({0} : Finset (Fin 1)) =
      (0 : DividedPowerGrassmann R 1 1) := by
  rw [← genVar_inr]; exact genVar_inr_mul_self (R := R) (0 : Fin 1)

private lemma mul_dpXXi_xi :
    dpXXi R * dpGrassmannMonomial R (0 : Fin 1 → ℕ) ({0} : Finset (Fin 1)) = 0 := by
  rw [← mul_x_xi, mul_assoc, mul_xi_xi, mul_zero]

private lemma smul2_dpX2_mul_xi :
    (2 : R) • (dpX2 R * dpGrassmannMonomial R (0 : Fin 1 → ℕ) ({0} : Finset (Fin 1))) =
      dpGrassmannMonomial R (Pi.single 0 1) (∅ : Finset (Fin 1)) * dpXXi R := by
  rw [← smul_mul_assoc, ← mul_x_x, mul_assoc, mul_x_xi]

private lemma dpXXi_mul_x :
    dpXXi R * dpGrassmannMonomial R (Pi.single 0 1) (∅ : Finset (Fin 1)) =
      dpGrassmannMonomial R (Pi.single 0 1) (∅ : Finset (Fin 1)) * dpXXi R := by
  rw [← mul_x_xi, mul_assoc, mul_xi_x, mul_x_xi]

private lemma genVar_mem_shifted (x y : Fin 1 ⊕ Fin 1) (d : ZMod 2)
    (hd : d + varParity (m := 1) (n := 1) y = varParity (m := 1) (n := 1) x) :
    genVar R x ∈ dpGrassmannGrading R 1 1 (d + varParity (m := 1) (n := 1) y) := by
  rw [hd]; exact genVar_mem_grading (R := R) x

private lemma one_mem_shifted (y : Fin 1 ⊕ Fin 1) (d : ZMod 2)
    (hd : d + varParity (m := 1) (n := 1) y = 0) :
    (1 : DividedPowerGrassmann R 1 1) ∈ dpGrassmannGrading R 1 1 (d + varParity y) := by
  rw [hd]; exact SetLike.GradedOne.one_mem

private lemma smul2_dpX2_mem : (2 : R) • dpX2 R ∈
    dpGrassmannGrading R 1 1 (0 + varParity (m := 1) (n := 1) (Sum.inl 0)) := by
  simpa using (dpGrassmannGrading R 1 1 0).smul_mem (2 : R) dpX2_mem_grading

private lemma dpXXi_mem_inr0 :
    dpXXi R ∈ dpGrassmannGrading R 1 1 (0 + varParity (m := 1) (n := 1) (Sum.inr 0)) := by
  simpa using dpXXi_mem_grading

private lemma dpXXi_mem_inl1 :
    dpXXi R ∈ dpGrassmannGrading R 1 1 (1 + varParity (m := 1) (n := 1) (Sum.inl 0)) := by
  simpa using dpXXi_mem_grading

private lemma wittBracket_single_sX (d : ZMod 2) {y : Fin 1 ⊕ Fin 1}
    {f : DividedPowerGrassmann R 1 1} (hf : f ∈ dpGrassmannGrading R 1 1 (d + varParity y))
    {rhs : WittSuperalgebra R 1 1}
    (h0 : f * specialDeriv R y ((2 : R) • dpX2 R) -
      koszulSign d 0 •
        (if Sum.inl 0 = y then ((2 : R) • dpX2 R) * specialDeriv R (Sum.inl 0) f else 0) -
      koszulSign d 0 • (if Sum.inl 0 = y then dpXXi R * specialDeriv R (Sum.inr 0) f else 0) =
        rhs (Sum.inl 0))
    (h1 : f * specialDeriv R y (dpXXi R) -
      koszulSign d 0 •
        (if Sum.inr 0 = y then ((2 : R) • dpX2 R) * specialDeriv R (Sum.inl 0) f else 0) -
      koszulSign d 0 • (if Sum.inr 0 = y then dpXXi R * specialDeriv R (Sum.inr 0) f else 0) =
        rhs (Sum.inr 0)) :
    wittBracket R (Pi.single y f) (sX R) = rhs := by
  ext z; rw [sX, map_add, Pi.add_apply, wittBracket_pi_single_of_mem hf smul2_dpX2_mem z,
    wittBracket_pi_single_of_mem hf dpXXi_mem_inr0 z]
  rcases z with i | i <;> fin_cases i
  · dsimp only [Fin.zero_eta]; rw [← h0]; simp [sub_eq_add_neg]
  · dsimp only [Fin.zero_eta]; rw [← h1]; simp [sub_eq_add_neg]; abel

private lemma wittBracket_sX_single (d : ZMod 2) {y : Fin 1 ⊕ Fin 1}
    {f : DividedPowerGrassmann R 1 1} (hf : f ∈ dpGrassmannGrading R 1 1 (d + varParity y))
    {rhs : WittSuperalgebra R 1 1}
    (h0 : (if Sum.inl 0 = y then ((2 : R) • dpX2 R) * specialDeriv R (Sum.inl 0) f else 0) +
      (if Sum.inl 0 = y then dpXXi R * specialDeriv R (Sum.inr 0) f else 0) -
      koszulSign 0 d • (f * specialDeriv R y ((2 : R) • dpX2 R)) = rhs (Sum.inl 0))
    (h1 : (if Sum.inr 0 = y then ((2 : R) • dpX2 R) * specialDeriv R (Sum.inl 0) f else 0) +
      (if Sum.inr 0 = y then dpXXi R * specialDeriv R (Sum.inr 0) f else 0) -
      koszulSign 0 d • (f * specialDeriv R y (dpXXi R)) = rhs (Sum.inr 0)) :
    wittBracket R (sX R) (Pi.single y f) = rhs := by
  ext z; rw [sX, map_add, LinearMap.add_apply, Pi.add_apply,
    wittBracket_pi_single_of_mem smul2_dpX2_mem hf z,
    wittBracket_pi_single_of_mem dpXXi_mem_inr0 hf z]
  rcases z with i | i <;> fin_cases i
  · dsimp only [Fin.zero_eta]; rw [← h0]; simp [sub_eq_add_neg]; abel
  · dsimp only [Fin.zero_eta]; rw [← h1]; simp [sub_eq_add_neg]; abel

@[simp] theorem wittBracket_delX_delX : wittBracket R (delX R) (delX R) = 0 :=
  wittBracket_self_of_mem_zero delX_mem_wittGrading
@[simp] theorem wittBracket_delX_delXi : wittBracket R (delX R) (delXi R) = 0 :=
  wittBracket_single_eq 0 1 (one_mem_shifted _ 0 (by decide)) (one_mem_shifted _ 1 (by decide))
    fun z ↦ by rcases z with i | i <;> fin_cases i <;> simp
@[simp] theorem wittBracket_delXi_delXi : wittBracket R (delXi R) (delXi R) = 0 :=
  wittBracket_single_eq 1 1 (one_mem_shifted _ 1 (by decide)) (one_mem_shifted _ 1 (by decide))
    fun z ↦ by rcases z with i | i <;> fin_cases i <;> simp
@[simp] theorem wittBracket_XMinus_delX : wittBracket R (XMinus R) (delX R) = 0 :=
  wittBracket_single_eq 1 0 (genVar_mem_shifted _ _ 1 (by decide)) (one_mem_shifted _ 0 (by decide))
    fun z ↦ by rcases z with i | i <;> fin_cases i <;> simp [specialDeriv_inl_xi]
@[simp] theorem wittBracket_XMinus_delXi : wittBracket R (XMinus R) (delXi R) = delX R :=
  wittBracket_single_eq 1 1 (genVar_mem_shifted _ _ 1 (by decide)) (one_mem_shifted _ 1 (by decide))
    fun z ↦ by rcases z with i | i <;> fin_cases i <;> simp [delX, specialDeriv_inr_xi]
@[simp] theorem wittBracket_H1_delX : wittBracket R (H1 R) (delX R) = -delX R :=
  wittBracket_single_eq 0 0 (genVar_mem_shifted _ _ 0 (by decide)) (one_mem_shifted _ 0 (by decide))
    fun z ↦ by rcases z with i | i <;> fin_cases i <;> simp [delX, specialDeriv_inl_x]
@[simp] theorem wittBracket_H1_delXi : wittBracket R (H1 R) (delXi R) = 0 :=
  wittBracket_single_eq 0 1 (genVar_mem_shifted _ _ 0 (by decide)) (one_mem_shifted _ 1 (by decide))
    fun z ↦ by rcases z with i | i <;> fin_cases i <;> simp [specialDeriv_inr_x]
@[simp] theorem wittBracket_H2_delX : wittBracket R (H2 R) (delX R) = 0 :=
  wittBracket_single_eq 0 0 (genVar_mem_shifted _ _ 0 (by decide)) (one_mem_shifted _ 0 (by decide))
    fun z ↦ by rcases z with i | i <;> fin_cases i <;> simp [specialDeriv_inl_xi]
@[simp] theorem wittBracket_H2_delXi : wittBracket R (H2 R) (delXi R) = -delXi R :=
  wittBracket_single_eq 0 1 (genVar_mem_shifted _ _ 0 (by decide)) (one_mem_shifted _ 1 (by decide))
    fun z ↦ by rcases z with i | i <;> fin_cases i <;> simp [delXi, specialDeriv_inr_xi]
@[simp] theorem wittBracket_XPlus_delX : wittBracket R (XPlus R) (delX R) = -delXi R :=
  wittBracket_single_eq 1 0 (genVar_mem_shifted _ _ 1 (by decide)) (one_mem_shifted _ 0 (by decide))
    fun z ↦ by rcases z with i | i <;> fin_cases i <;> simp [delXi, specialDeriv_inl_x]
@[simp] theorem wittBracket_XPlus_delXi : wittBracket R (XPlus R) (delXi R) = 0 :=
  wittBracket_single_eq 1 1 (genVar_mem_shifted _ _ 1 (by decide)) (one_mem_shifted _ 1 (by decide))
    fun z ↦ by rcases z with i | i <;> fin_cases i <;> simp [specialDeriv_inr_x]
@[simp] theorem wittBracket_XMinus_sXi : wittBracket R (XMinus R) (sXi R) = 0 :=
  wittBracket_single_eq 1 1 (genVar_mem_shifted _ _ 1 (by decide)) dpXXi_mem_inl1
    fun z ↦ by
      rcases z with i | i <;> fin_cases i <;>
        simp [specialDeriv_inl_dpXXi, specialDeriv_inl_xi, mul_xi_xi]
@[simp] theorem wittBracket_XMinus_sX : wittBracket R (XMinus R) (sX R) = sXi R :=
  wittBracket_single_sX 1 (genVar_mem_shifted _ _ 1 (by decide))
    (by simp [sXi, specialDeriv_inl_dpX2, specialDeriv_inl_xi, specialDeriv_inr_xi, mul_xi_x];
        module)
    (by simp [sXi, specialDeriv_inl_dpXXi, mul_xi_xi])
@[simp] theorem wittBracket_H1_sX : wittBracket R (H1 R) (sX R) = sX R :=
  wittBracket_single_sX 0 (genVar_mem_shifted _ _ 0 (by decide))
    (by simp [sX, specialDeriv_inl_dpX2, specialDeriv_inl_x, specialDeriv_inr_x, mul_x_x]; module)
    (by simp [sX, specialDeriv_inl_dpXXi, mul_x_xi])
@[simp] theorem wittBracket_H2_sX : wittBracket R (H2 R) (sX R) = 0 :=
  wittBracket_single_sX 0 (genVar_mem_shifted _ _ 0 (by decide))
    (by simp [specialDeriv_inr_dpX2])
    (by simp [specialDeriv_inr_dpXXi, specialDeriv_inl_xi, specialDeriv_inr_xi, mul_xi_x])
@[simp] theorem wittBracket_H1_sXi : wittBracket R (H1 R) (sXi R) = 0 :=
  wittBracket_single_eq 0 1 (genVar_mem_shifted _ _ 0 (by decide)) dpXXi_mem_inl1
    fun z ↦ by
      rcases z with i | i <;> fin_cases i <;>
        simp [specialDeriv_inl_dpXXi, specialDeriv_inl_x, mul_x_xi]
@[simp] theorem wittBracket_H2_sXi : wittBracket R (H2 R) (sXi R) = sXi R :=
  wittBracket_single_eq 0 1 (genVar_mem_shifted _ _ 0 (by decide)) dpXXi_mem_inl1
    fun z ↦ by
      rcases z with i | i <;> fin_cases i <;>
        simp [sXi, specialDeriv_inr_dpXXi, specialDeriv_inl_xi, mul_xi_x]
@[simp] theorem wittBracket_XPlus_sX : wittBracket R (XPlus R) (sX R) = 0 :=
  wittBracket_single_sX 1 (genVar_mem_shifted _ _ 1 (by decide))
    (by simp [specialDeriv_inr_dpX2])
    (by simp [specialDeriv_inr_dpXXi, specialDeriv_inl_x, specialDeriv_inr_x, mul_x_x])
@[simp] theorem wittBracket_XPlus_sXi : wittBracket R (XPlus R) (sXi R) = sX R :=
  wittBracket_single_eq 1 1 (genVar_mem_shifted _ _ 1 (by decide)) dpXXi_mem_inl1
    fun z ↦ by
      rcases z with i | i <;> fin_cases i <;>
        simp [sX, specialDeriv_inr_dpXXi, specialDeriv_inl_x, mul_x_x]
@[simp] theorem wittBracket_sXi_XPlus : wittBracket R (sXi R) (XPlus R) = sX R := by
  rw [wittBracket_skew sXi_mem_wittGrading XPlus_mem_wittGrading, wittBracket_XPlus_sXi,
    koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
@[simp] theorem wittBracket_sX_delX : wittBracket R (sX R) (delX R) = -((2 : R) • H1 R + H2 R) :=
  wittBracket_sX_single 0 (one_mem_shifted _ 0 (by decide))
    (by simp [H1_def, H2_def, specialDeriv_inl_dpX2])
    (by simp [H1_def, H2_def, specialDeriv_inl_dpXXi])
@[simp] theorem wittBracket_sX_delXi : wittBracket R (sX R) (delXi R) = -XPlus R :=
  wittBracket_sX_single 1 (one_mem_shifted _ 1 (by decide))
    (by simp [XPlus_def, specialDeriv_inr_dpX2])
    (by simp [XPlus_def, specialDeriv_inr_dpXXi])
@[simp] theorem wittBracket_sXi_delX : wittBracket R (sXi R) (delX R) = -XMinus R :=
  wittBracket_single_eq 1 0 dpXXi_mem_inl1 (one_mem_shifted _ 0 (by decide))
    fun z ↦ by
      rcases z with i | i <;> fin_cases i <;> simp [XMinus_def, specialDeriv_inl_dpXXi]
@[simp] theorem wittBracket_sXi_delXi : wittBracket R (sXi R) (delXi R) = H1 R :=
  wittBracket_single_eq 1 1 dpXXi_mem_inl1 (one_mem_shifted _ 1 (by decide))
    fun z ↦ by
      rcases z with i | i <;> fin_cases i <;> simp [H1_def, specialDeriv_inr_dpXXi]
@[simp] theorem wittBracket_sX_sX : wittBracket R (sX R) (sX R) = 0 :=
  wittBracket_self_of_mem_zero sX_mem_wittGrading
@[simp] theorem wittBracket_sX_sXi : wittBracket R (sX R) (sXi R) = 0 :=
  wittBracket_sX_single 1 dpXXi_mem_inl1
    (by simp only [↓reduceIte, specialDeriv_inl_dpXXi, specialDeriv_inr_dpXXi,
          specialDeriv_inl_dpX2, genVar_inl, genVar_inr, map_smul, smul_mul_assoc, mul_smul_comm,
          Pi.zero_apply, koszulSign_zero_left, one_smul]
        rw [smul2_dpX2_mul_xi, dpXXi_mul_x]; module)
    (by simp [specialDeriv_inl_dpXXi, mul_dpXXi_xi])
@[simp] theorem wittBracket_sXi_sXi : wittBracket R (sXi R) (sXi R) = 0 :=
  wittBracket_single_eq 1 1 dpXXi_mem_inl1 dpXXi_mem_inl1
    fun z ↦ by rcases z with i | i <;> fin_cases i <;> simp [specialDeriv_inl_dpXXi, mul_dpXXi_xi]

theorem gl11Submodule_le_pgl21Submodule : gl11Submodule R ≤ pgl21Submodule R := by
  rw [gl11Submodule_def, pgl21Submodule, Submodule.span_le]
  rintro x (rfl | rfl | rfl | rfl) <;> apply Submodule.subset_span <;> simp

theorem pgl21PosSubmodule_le_pgl21Submodule : pgl21PosSubmodule R ≤ pgl21Submodule R := by
  rw [pgl21PosSubmodule, pgl21Submodule, Submodule.span_le]
  rintro x (rfl | rfl) <;> apply Submodule.subset_span <;> simp

private lemma wittBracket_mem_pgl21_symm {x y : WittSuperalgebra R 1 1} {dx dy : ZMod 2}
    (hx : x ∈ wittGrading R 1 1 dx) (hy : y ∈ wittGrading R 1 1 dy)
    (hyx : wittBracket R y x ∈ pgl21Submodule R) : wittBracket R x y ∈ pgl21Submodule R := by
  rw [wittBracket_skew hx hy]
  exact (pgl21Submodule R).neg_mem ((pgl21Submodule R).smul_of_tower_mem (koszulSign dx dy) hyx)

private lemma wittBracket_pgl21_generators {x y : WittSuperalgebra R 1 1}
    (hx : x ∈ ({delX R, delXi R, XMinus R, H1 R, H2 R, XPlus R, sX R, sXi R} :
      Set (WittSuperalgebra R 1 1)))
    (hy : y ∈ ({delX R, delXi R, XMinus R, H1 R, H2 R, XPlus R, sX R, sXi R} :
      Set (WittSuperalgebra R 1 1))) : wittBracket R x y ∈ pgl21Submodule R := by
  have hmem : ∀ z ∈ ({delX R, delXi R, XMinus R, H1 R, H2 R, XPlus R, sX R, sXi R} :
      Set (WittSuperalgebra R 1 1)), z ∈ pgl21Submodule R := fun _ hz ↦ Submodule.subset_span hz
  have hsX_delX : wittBracket R (sX R) (delX R) ∈ pgl21Submodule R := by
    rw [wittBracket_sX_delX, neg_add]; exact (pgl21Submodule R).add_mem
      ((pgl21Submodule R).neg_mem ((pgl21Submodule R).smul_mem 2 (hmem _ (by simp))))
      ((pgl21Submodule R).neg_mem (hmem _ (by simp)))
  have h0_pm1 : ∀ {z w : WittSuperalgebra R 1 1},
      z ∈ ({XMinus R, H1 R, H2 R, XPlus R} : Set (WittSuperalgebra R 1 1)) →
      w ∈ ({delX R, delXi R, sX R, sXi R} : Set (WittSuperalgebra R 1 1)) →
      wittBracket R z w ∈ pgl21Submodule R := by
    intro z w hz hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw
    rcases hz with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> simp [hmem]
  have hpm1_pm1 : ∀ {z w : WittSuperalgebra R 1 1},
      z ∈ ({delX R, delXi R, sX R, sXi R} : Set (WittSuperalgebra R 1 1)) →
      w ∈ ({delX R, delXi R, sX R, sXi R} : Set (WittSuperalgebra R 1 1)) →
      wittBracket R z w ∈ pgl21Submodule R := by
    intro z w hz hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw
    rcases hz with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
    all_goals try simp only [wittBracket_sX_delX, neg_add_rev]
    all_goals try simp [hmem]
    · exact wittBracket_mem_pgl21_symm delX_mem_wittGrading sX_mem_wittGrading hsX_delX
    · exact wittBracket_mem_pgl21_symm delX_mem_wittGrading sXi_mem_wittGrading (by simp [hmem])
    · exact wittBracket_mem_pgl21_symm delXi_mem_wittGrading delX_mem_wittGrading (by simp)
    · exact wittBracket_mem_pgl21_symm delXi_mem_wittGrading sX_mem_wittGrading (by simp [hmem])
    · exact wittBracket_mem_pgl21_symm delXi_mem_wittGrading sXi_mem_wittGrading (by simp [hmem])
    · exact (pgl21Submodule R).add_mem ((pgl21Submodule R).neg_mem (hmem _ (by simp)))
        ((pgl21Submodule R).neg_mem ((pgl21Submodule R).smul_mem 2 (hmem _ (by simp))))
    · exact wittBracket_mem_pgl21_symm sXi_mem_wittGrading sX_mem_wittGrading
        (by rw [wittBracket_sX_sXi (R := R)]; simp)
  have h0_grad : ∀ {z : WittSuperalgebra R 1 1},
      z ∈ ({XMinus R, H1 R, H2 R, XPlus R} : Set (WittSuperalgebra R 1 1)) →
      ∃ d, z ∈ wittGrading R 1 1 d := by
    rintro z (rfl | rfl | rfl | rfl); exacts [⟨1, XMinus_mem_wittGrading⟩,
      ⟨0, H1_mem_wittGrading⟩, ⟨0, H2_mem_wittGrading⟩, ⟨1, XPlus_mem_wittGrading⟩]
  have hpm1_grad : ∀ {z : WittSuperalgebra R 1 1},
      z ∈ ({delX R, delXi R, sX R, sXi R} : Set (WittSuperalgebra R 1 1)) →
      ∃ d, z ∈ wittGrading R 1 1 d := by
    rintro z (rfl | rfl | rfl | rfl); exacts [⟨0, delX_mem_wittGrading⟩,
      ⟨1, delXi_mem_wittGrading⟩, ⟨0, sX_mem_wittGrading⟩, ⟨1, sXi_mem_wittGrading⟩]
  have hsplit : ∀ {z : WittSuperalgebra R 1 1},
      z ∈ ({delX R, delXi R, XMinus R, H1 R, H2 R, XPlus R, sX R, sXi R} :
        Set (WittSuperalgebra R 1 1)) →
      z ∈ ({XMinus R, H1 R, H2 R, XPlus R} : Set (WittSuperalgebra R 1 1)) ∨
        z ∈ ({delX R, delXi R, sX R, sXi R} : Set (WittSuperalgebra R 1 1)) := by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with h | h | h | h | h | h | h | h <;> simp [h]
  rcases hsplit hx with hx0 | hx1 <;> rcases hsplit hy with hy0 | hy1
  · exact gl11Submodule_le_pgl21Submodule
      (wittBracket_mem_gl11Submodule (Submodule.subset_span hx0) (Submodule.subset_span hy0))
  · exact h0_pm1 hx0 hy1
  · obtain ⟨dx, hdx⟩ := hpm1_grad hx1; obtain ⟨dy, hdy⟩ := h0_grad hy0
    exact wittBracket_mem_pgl21_symm hdx hdy (h0_pm1 hy0 hx1)
  · exact hpm1_pm1 hx1 hy1

/-- `pgl21Submodule R` is closed under `wittBracket R`. -/
theorem wittBracket_mem_pgl21Submodule {A B : WittSuperalgebra R 1 1}
    (hA : A ∈ pgl21Submodule R) (hB : B ∈ pgl21Submodule R) :
    wittBracket R A B ∈ pgl21Submodule R :=
  Submodule.span_induction (fun y hy ↦ Submodule.span_induction
    (fun x hx ↦ wittBracket_pgl21_generators hx hy) (by simp)
    (fun _ _ _ _ ha hb ↦ by
      rw [map_add, LinearMap.add_apply]; exact (pgl21Submodule R).add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul, LinearMap.smul_apply]; exact (pgl21Submodule R).smul_mem c ha)
    hA) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact (pgl21Submodule R).add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact (pgl21Submodule R).smul_mem c ha) hB

/-- `pgl21Submodule R` is a `ZMod 2`-graded submodule of `WittSuperalgebra R 1 1`. -/
theorem isGradedSubmodule_pgl21Submodule :
    IsGradedSubmodule (wittGrading R 1 1) (pgl21Submodule R) := fun d _ hx ↦
  Submodule.span_induction (fun y hy ↦ by
    have hhom : ∃ k : ZMod 2, y ∈ wittGrading R 1 1 k := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, delX_mem_wittGrading⟩, ⟨1, delXi_mem_wittGrading⟩, ⟨1, XMinus_mem_wittGrading⟩,
        ⟨0, H1_mem_wittGrading⟩, ⟨0, H2_mem_wittGrading⟩, ⟨1, XPlus_mem_wittGrading⟩,
        ⟨0, sX_mem_wittGrading⟩, ⟨1, sXi_mem_wittGrading⟩]
    obtain ⟨k, hk⟩ := hhom
    by_cases hdk : k = d
    · subst hdk; rw [proj_of_mem_same _ hk]; exact Submodule.subset_span hy
    · rw [proj_of_mem_ne _ hk hdk]; exact Submodule.zero_mem _) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact (pgl21Submodule R).add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact (pgl21Submodule R).smul_mem c ha) hx

/-- Internal `ZMod 2` direct-sum decomposition of `pgl21Submodule R`. -/
noncomputable scoped instance instDecompositionPgl21 :
    DirectSum.Decomposition (subGrading (wittGrading R 1 1) (pgl21Submodule R)) :=
  decompositionSubGrading (wittGrading R 1 1) isGradedSubmodule_pgl21Submodule

/-- Canonical `LieSuperalgebra` structure on `pgl(2|1) = pgl21Submodule R`. -/
noncomputable scoped instance instLieSuperalgebraPgl21 :
    LieSuperalgebra R (subGrading (wittGrading R 1 1) (pgl21Submodule R)) :=
  LieSuperalgebra.subalgebra (wittGrading R 1 1) isGradedSubmodule_pgl21Submodule
    fun _ hA _ hB ↦ wittBracket_mem_pgl21Submodule hA hB

end Pgl21BracketAPI

/-! ### Section 3.4: Graded structure, bases, and $\dim \mathfrak{pgl}(2|1) = 8$ -/

section Pgl21GradingAndBasis

/-- Coordinate linear form extracting the `∂_x` (`1 ∂_x`) coefficient on `WittSuperalgebra`. -/
noncomputable def coeffDelX (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 →ₗ[R] R :=
  ((dpGrassmannBasis R 1 1).coord (0, ∅)).comp (LinearMap.proj (Sum.inl 0))

/-- Coordinate linear form extracting the `∂_ξ` (`1 ∂_ξ`) coefficient on `WittSuperalgebra`. -/
noncomputable def coeffDelXi (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 →ₗ[R] R :=
  ((dpGrassmannBasis R 1 1).coord (0, ∅)).comp (LinearMap.proj (Sum.inr 0))

/-- Coordinate linear form extracting the `x ξ ∂_ξ` (`s_x`) coefficient on `WittSuperalgebra`. -/
noncomputable def coeffSX (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 →ₗ[R] R :=
  ((dpGrassmannBasis R 1 1).coord (Pi.single 0 1, {0})).comp (LinearMap.proj (Sum.inr 0))

/-- Coordinate linear form extracting the `x ξ ∂_x` (`s_ξ`) coefficient on `WittSuperalgebra`. -/
noncomputable def coeffSXi (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 →ₗ[R] R :=
  ((dpGrassmannBasis R 1 1).coord (Pi.single 0 1, {0})).comp (LinearMap.proj (Sum.inl 0))

/-- Coordinate linear form extracting the `x^{(2)} ∂_x` coefficient on `WittSuperalgebra`. -/
noncomputable def coeffX2Inl (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 →ₗ[R] R :=
  ((dpGrassmannBasis R 1 1).coord (Pi.single 0 2, ∅)).comp (LinearMap.proj (Sum.inl 0))

/-- Coordinate linear form extracting the `x^{(2)} ∂_ξ` coefficient on `WittSuperalgebra`. -/
noncomputable def coeffX2Inr (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 →ₗ[R] R :=
  ((dpGrassmannBasis R 1 1).coord (Pi.single 0 2, ∅)).comp (LinearMap.proj (Sum.inr 0))

section Pgl21CoordLemmas

variable {R : Type*} [CommRing R]

private lemma pi_single_mem_wittGradedPart (y : Fin 1 ⊕ Fin 1) (r : ℤ) (α : Fin 1 → ℕ)
    (u : Finset (Fin 1)) (hdeg : ((α 0 + u.card : ℕ) : ℤ) = r + 1) :
    (Pi.single y (dpGrassmannMonomial R α u) : WittSuperalgebra R 1 1) ∈ wittGradedPart R r := by
  intro z β v hne
  by_cases hz : z = y
  · subst hz; rw [Pi.single_eq_same, dpGrassmannBasis_repr_monomial, Finsupp.single_apply] at hne
    split_ifs at hne with hp
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact hdeg
    · simp at hne
  · simp [Pi.single_eq_of_ne hz] at hne

theorem delX_mem_wittGradedPart : delX R ∈ wittGradedPart R (-1) := by
  simpa [delX, dpGrassmannMonomial_zero_empty] using
    pi_single_mem_wittGradedPart (R := R) (Sum.inl 0) (-1) 0 ∅ (by simp)

theorem delXi_mem_wittGradedPart : delXi R ∈ wittGradedPart R (-1) := by
  simpa [delXi, dpGrassmannMonomial_zero_empty] using
    pi_single_mem_wittGradedPart (R := R) (Sum.inr 0) (-1) 0 ∅ (by simp)

theorem sX_mem_wittGradedPart : sX R ∈ wittGradedPart R 1 := by
  rw [sX, dpX2, dpXXi, Pi.single_smul']
  exact (wittGradedPart R 1).add_mem
    ((wittGradedPart R 1).smul_mem 2
      (pi_single_mem_wittGradedPart (Sum.inl 0) 1 (Pi.single 0 2) ∅ (by simp)))
    (pi_single_mem_wittGradedPart (Sum.inr 0) 1 (Pi.single 0 1) {0} (by simp))

theorem sXi_mem_wittGradedPart : sXi R ∈ wittGradedPart R 1 :=
  pi_single_mem_wittGradedPart (Sum.inl 0) 1 (Pi.single 0 1) {0} (by simp)

theorem d0_mem_wittGradedPart : d0 R ∈ wittGradedPart R 1 := by
  rw [d0, dpX2, dpXXi, Pi.single_smul', Pi.single_smul']
  exact (wittGradedPart R 1).add_mem
    ((wittGradedPart R 1).smul_mem 2
      (pi_single_mem_wittGradedPart (Sum.inl 0) 1 (Pi.single 0 2) ∅ (by simp)))
    ((wittGradedPart R 1).smul_mem 2
      (pi_single_mem_wittGradedPart (Sum.inr 0) 1 (Pi.single 0 1) {0} (by simp)))

theorem d1_mem_wittGradedPart : d1 R ∈ wittGradedPart R 1 := by
  rw [d1, dpX2, Pi.single_smul']
  exact (wittGradedPart R 1).smul_mem 2
    (pi_single_mem_wittGradedPart (Sum.inr 0) 1 (Pi.single 0 2) ∅ (by simp))

/-- `{delX R, delXi R}` spans `wittGradedPart R (-1) = vect(1|1)_{-1}`. -/
theorem span_delX_delXi_eq_wittGradedPart_neg_one :
    Submodule.span R {delX R, delXi R} = wittGradedPart R (-1) := by
  refine le_antisymm ?_ fun Y hY ↦ ?_
  · rw [Submodule.span_le]; rintro x (rfl | rfl)
    exacts [delX_mem_wittGradedPart, delXi_mem_wittGradedPart]
  · have hcoord : ∀ (f : DividedPowerGrassmann R 1 1),
        (∀ α u, (dpGrassmannBasis R 1 1).repr f (α, u) ≠ 0 → α 0 + u.card = 0) →
        f = ((dpGrassmannBasis R 1 1).coord (0, ∅) f) • 1 := by
      intro f hf; apply (dpGrassmannBasis R 1 1).repr.injective; ext ⟨α, u⟩
      by_cases hne : (dpGrassmannBasis R 1 1).repr f (α, u) = 0
      · rw [hne]; by_cases hp : (α, u) = (0, (∅ : Finset (Fin 1)))
        · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          simp [Module.Basis.coord_apply, ← dpGrassmannMonomial_zero_empty, hne]
        · simp [← dpGrassmannMonomial_zero_empty, dpGrassmannBasis_repr_monomial, Ne.symm hp]
      · have h0 := hf α u hne
        have hu : u = ∅ := Finset.card_eq_zero.mp (by omega)
        have hα : α = 0 := funext fun k ↦ by fin_cases k; simp at h0 ⊢; omega
        subst hu; subst hα
        simp [Module.Basis.coord_apply, ← dpGrassmannMonomial_zero_empty,
          dpGrassmannBasis_repr_monomial]
    have heq : Y = coeffDelX R Y • delX R + coeffDelXi R Y • delXi R := by
      funext z; rcases z with i | j
      · fin_cases i
        have h0 := hcoord (Y (Sum.inl 0)) fun α u hne ↦ by have := hY (Sum.inl 0) α u hne; omega
        simpa [coeffDelX, delX, delXi, Pi.single_eq_of_ne] using h0
      · fin_cases j
        have h0 := hcoord (Y (Sum.inr 0)) fun α u hne ↦ by have := hY (Sum.inr 0) α u hne; omega
        simpa [coeffDelXi, delX, delXi, Pi.single_eq_of_ne] using h0
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma pgl21_coords_on_generators :
    (coeffDelX R (delX R) = 1 ∧ coeffDelX R (delXi R) = 0 ∧ coeffDelX R (XMinus R) = 0 ∧
      coeffDelX R (H1 R) = 0 ∧ coeffDelX R (H2 R) = 0 ∧ coeffDelX R (XPlus R) = 0 ∧
      coeffDelX R (sX R) = 0 ∧ coeffDelX R (sXi R) = 0) ∧
    (coeffDelXi R (delX R) = 0 ∧ coeffDelXi R (delXi R) = 1 ∧ coeffDelXi R (XMinus R) = 0 ∧
      coeffDelXi R (H1 R) = 0 ∧ coeffDelXi R (H2 R) = 0 ∧ coeffDelXi R (XPlus R) = 0 ∧
      coeffDelXi R (sX R) = 0 ∧ coeffDelXi R (sXi R) = 0) ∧
    (coeffXMinus R (delX R) = 0 ∧ coeffXMinus R (delXi R) = 0 ∧
      coeffXMinus R (sX R) = 0 ∧ coeffXMinus R (sXi R) = 0) ∧
    (coeffH1 R (delX R) = 0 ∧ coeffH1 R (delXi R) = 0 ∧
      coeffH1 R (sX R) = 0 ∧ coeffH1 R (sXi R) = 0) ∧
    (coeffH2 R (delX R) = 0 ∧ coeffH2 R (delXi R) = 0 ∧
      coeffH2 R (sX R) = 0 ∧ coeffH2 R (sXi R) = 0) ∧
    (coeffXPlus R (delX R) = 0 ∧ coeffXPlus R (delXi R) = 0 ∧
      coeffXPlus R (sX R) = 0 ∧ coeffXPlus R (sXi R) = 0) ∧
    (coeffSX R (delX R) = 0 ∧ coeffSX R (delXi R) = 0 ∧ coeffSX R (XMinus R) = 0 ∧
      coeffSX R (H1 R) = 0 ∧ coeffSX R (H2 R) = 0 ∧ coeffSX R (XPlus R) = 0 ∧
      coeffSX R (sX R) = 1 ∧ coeffSX R (sXi R) = 0) ∧
    (coeffSXi R (delX R) = 0 ∧ coeffSXi R (delXi R) = 0 ∧ coeffSXi R (XMinus R) = 0 ∧
      coeffSXi R (H1 R) = 0 ∧ coeffSXi R (H2 R) = 0 ∧ coeffSXi R (XPlus R) = 0 ∧
      coeffSXi R (sX R) = 0 ∧ coeffSXi R (sXi R) = 1) := by
  have h10 : (Pi.single (0 : Fin 1) 1 : Fin 1 → ℕ) ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp at this
  have h20 : (Pi.single (0 : Fin 1) 2 : Fin 1 → ℕ) ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp at this
  have h21 : (Pi.single (0 : Fin 1) 2 : Fin 1 → ℕ) ≠ Pi.single 0 1 := fun h ↦ by
    have := congrFun h 0; simp at this
  have hcXM : ∀ Y : WittSuperalgebra R 1 1,
      coeffXMinus R Y = (dpGrassmannBasis R 1 1).coord (0, {0}) (Y (Sum.inl 0)) := fun _ ↦ rfl
  have hcH1 : ∀ Y : WittSuperalgebra R 1 1,
      coeffH1 R Y = (dpGrassmannBasis R 1 1).coord (Pi.single 0 1, ∅) (Y (Sum.inl 0)) := fun _ ↦ rfl
  have hcH2 : ∀ Y : WittSuperalgebra R 1 1,
      coeffH2 R Y = (dpGrassmannBasis R 1 1).coord (0, {0}) (Y (Sum.inr 0)) := fun _ ↦ rfl
  have hcXPlus : ∀ Y : WittSuperalgebra R 1 1,
      coeffXPlus R Y = (dpGrassmannBasis R 1 1).coord (Pi.single 0 1, ∅) (Y (Sum.inr 0)) :=
    fun _ ↦ rfl
  simp [coeffDelX, coeffDelXi, hcXM, hcH1, hcH2, hcXPlus, coeffSX, coeffSXi,
    delX, delXi, XMinus_def, H1_def, H2_def, XPlus_def, sX, sXi, dpX2, dpXXi,
    ← dpGrassmannMonomial_zero_empty, Module.Basis.coord_apply, dpGrassmannBasis_repr_monomial,
    genVar_inl, genVar_inr, h10, h10.symm, h20.symm, h21.symm]

theorem linear_comb_mem_pgl21 (c : Fin 8 → R) :
    c 0 • delX R + c 1 • delXi R + c 2 • XMinus R + c 3 • H1 R +
      c 4 • H2 R + c 5 • XPlus R + c 6 • sX R + c 7 • sXi R ∈ pgl21Submodule R := by
  have hmem : ∀ z ∈ ({delX R, delXi R, XMinus R, H1 R, H2 R, XPlus R, sX R, sXi R} :
      Set (WittSuperalgebra R 1 1)), z ∈ pgl21Submodule R := fun _ hz ↦ Submodule.subset_span hz
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (hmem _ (by simp))

/-- Every `Y ∈ pgl21Submodule R` decomposes uniquely into its `8` generator coordinates. -/
theorem eq_linear_comb_pgl21 {Y : WittSuperalgebra R 1 1} (hY : Y ∈ pgl21Submodule R) :
    Y = coeffDelX R Y • delX R + coeffDelXi R Y • delXi R + coeffXMinus R Y • XMinus R +
      coeffH1 R Y • H1 R + coeffH2 R Y • H2 R + coeffXPlus R Y • XPlus R +
      coeffSX R Y • sX R + coeffSXi R Y • sXi R := by
  have hc := pgl21_coords_on_generators (R := R)
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by
      simp only [map_add, add_smul]; conv_lhs => rw [ha, hb]
      abel)
    (fun c _ _ ha ↦ by
      simp only [map_smul, smul_eq_mul, mul_smul, ← smul_add]; exact congrArg (c • ·) ha) hY
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hc]

variable (R) in
/-- Canonical `8`-element `R`-basis `(∂_x, ∂_ξ, X_-, H_1, H_2, X_+, s_x, s_ξ)` of `pgl(2|1)`. -/
noncomputable def pgl21Basis :
    Module.Basis (Fin 8) R (pgl21Submodule R) :=
  Module.Basis.ofEquivFun
    { toFun := fun Y ↦ ![coeffDelX R Y.1, coeffDelXi R Y.1, coeffXMinus R Y.1, coeffH1 R Y.1,
        coeffH2 R Y.1, coeffXPlus R Y.1, coeffSX R Y.1, coeffSXi R Y.1]
      invFun := fun c ↦ ⟨c 0 • delX R + c 1 • delXi R + c 2 • XMinus R + c 3 • H1 R +
        c 4 • H2 R + c 5 • XPlus R + c 6 • sX R + c 7 • sXi R, linear_comb_mem_pgl21 c⟩
      left_inv := fun Y ↦ Subtype.ext (eq_linear_comb_pgl21 Y.2).symm
      right_inv := fun c ↦ by
        have hc := pgl21_coords_on_generators (R := R)
        ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, hc]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

/-- Linear independence of the `8` generators of `pgl(2|1)` inside `WittSuperalgebra R 1 1`. -/
theorem linearIndependent_pgl21_generators :
    LinearIndependent R
      ![delX R, delXi R, XMinus R, H1 R, H2 R, XPlus R, sX R, sXi R] := by
  have hli := (pgl21Basis R).linearIndependent.map' (pgl21Submodule R).subtype
    (Submodule.ker_subtype _)
  have hfun : (pgl21Submodule R).subtype ∘ (pgl21Basis R) =
      ![delX R, delXi R, XMinus R, H1 R, H2 R, XPlus R, sX R, sXi R] := by
    ext i z; fin_cases i <;> simp [pgl21Basis, Module.Basis.ofEquivFun]
  rwa [hfun] at hli

/-- Over any field `F`, `dim_F pgl(2|1) = 8`. -/
theorem finrank_pgl21Submodule (F : Type*) [Field F] : Module.finrank F (pgl21Submodule F) = 8 := by
  rw [Module.finrank_eq_card_basis (pgl21Basis F), Fintype.card_fin]

/-- Graded identification `pgl(2|1)_{-1} = vect(1|1)_{-1}`. -/
theorem pgl21Submodule_inf_wittGradedPart_neg_one :
    pgl21Submodule R ⊓ wittGradedPart R (-1) = wittGradedPart R (-1) := by
  rw [inf_eq_right, ← span_delX_delXi_eq_wittGradedPart_neg_one, Submodule.span_le]
  rintro x (rfl | rfl) <;> exact Submodule.subset_span (by simp)

/-- Graded identification `pgl(2|1)_0 = vect(1|1)_0`. -/
theorem pgl21Submodule_inf_wittGradedPart_zero :
    pgl21Submodule R ⊓ wittGradedPart R 0 = wittGradedPart R 0 := by
  rw [inf_eq_right, ← gl11Submodule_eq_wittGradedPart_zero]
  exact gl11Submodule_le_pgl21Submodule

/-- Graded identification `pgl(2|1)_1 = Span(s_x, s_ξ)`. -/
theorem pgl21Submodule_inf_wittGradedPart_one :
    pgl21Submodule R ⊓ wittGradedPart R 1 = pgl21PosSubmodule R := by
  refine le_antisymm ?_ ?_
  · rintro Y ⟨hYpgl, hY1⟩
    have hzero : ∀ (y : Fin 1 ⊕ Fin 1) (α : Fin 1 → ℕ) (u : Finset (Fin 1)),
        α 0 + u.card ≠ 2 → (dpGrassmannBasis R 1 1).coord (α, u) (Y y) = 0 := by
      intro y α u hne
      rw [Module.Basis.coord_apply]
      by_contra h
      have hdeg := hY1 y α u h
      omega
    have hc0 : coeffDelX R Y = 0 := hzero (Sum.inl 0) 0 ∅ (by simp)
    have hc1 : coeffDelXi R Y = 0 := hzero (Sum.inr 0) 0 ∅ (by simp)
    have hc2 : coeffXMinus R Y = 0 := hzero (Sum.inl 0) 0 {0} (by simp)
    have hc3 : coeffH1 R Y = 0 := hzero (Sum.inl 0) (Pi.single 0 1) ∅ (by simp)
    have hc4 : coeffH2 R Y = 0 := hzero (Sum.inr 0) 0 {0} (by simp)
    have hc5 : coeffXPlus R Y = 0 := hzero (Sum.inr 0) (Pi.single 0 1) ∅ (by simp)
    have heq := eq_linear_comb_pgl21 hYpgl
    rw [hc0, hc1, hc2, hc3, hc4, hc5] at heq
    simp only [zero_smul, zero_add] at heq
    rw [heq, pgl21PosSubmodule]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [le_inf_iff]
    refine ⟨pgl21PosSubmodule_le_pgl21Submodule, ?_⟩
    rw [pgl21PosSubmodule, Submodule.span_le]
    rintro x (rfl | rfl)
    exacts [sX_mem_wittGradedPart, sXi_mem_wittGradedPart]

/-- The divergence-free vector field `d_0` does not belong to `pgl(2|1)` when `2 ≠ 0`. -/
theorem d0_notMem_pgl21Submodule [NeZero (2 : R)] : d0 R ∉ pgl21Submodule R := by
  intro hd0
  have hrel : ∀ Y ∈ pgl21Submodule R, coeffX2Inl R Y = 2 * coeffSX R Y := fun Y hY ↦ by
    have h21 : (Pi.single (0 : Fin 1) 2 : Fin 1 → ℕ) ≠ Pi.single 0 1 := fun h ↦ by
      have := congrFun h 0; simp at this
    have h20 : (Pi.single (0 : Fin 1) 2 : Fin 1 → ℕ) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp at this
    rw [eq_linear_comb_pgl21 hY]
    simp [coeffX2Inl, coeffSX, delX, delXi, XMinus_def, H1_def, H2_def, XPlus_def, sX, sXi,
      dpX2, dpXXi, ← dpGrassmannMonomial_zero_empty, Module.Basis.coord_apply,
      dpGrassmannBasis_repr_monomial, genVar_inl, genVar_inr, h21, h20]
    ring
  have hlhs : coeffX2Inl R (d0 R) = 2 := by
    simp [coeffX2Inl, d0, dpX2, dpXXi, Module.Basis.coord_apply, dpGrassmannBasis_repr_monomial]
  have hrhs : coeffSX R (d0 R) = 2 := by
    simp [coeffSX, d0, dpX2, dpXXi, Module.Basis.coord_apply, dpGrassmannBasis_repr_monomial]
  have h24 : (2 : R) = 2 * 2 := hlhs.symm.trans ((hrel (d0 R) hd0).trans (by rw [hrhs]))
  have h20' : (2 : R) = 0 := by linear_combination -h24
  exact NeZero.ne (2 : R) h20'

/-- The divergence-free vector field `d_1` does not belong to `pgl(2|1)` when `2 ≠ 0`. -/
theorem d1_notMem_pgl21Submodule [NeZero (2 : R)] : d1 R ∉ pgl21Submodule R := by
  intro hd1
  have hrel : ∀ Y ∈ pgl21Submodule R, coeffX2Inr R Y = 0 := fun Y hY ↦ by
    have h21 : (Pi.single (0 : Fin 1) 2 : Fin 1 → ℕ) ≠ Pi.single 0 1 := fun h ↦ by
      have := congrFun h 0; simp at this
    have h20 : (Pi.single (0 : Fin 1) 2 : Fin 1 → ℕ) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp at this
    rw [eq_linear_comb_pgl21 hY]
    simp [coeffX2Inr, delX, delXi, XMinus_def, H1_def, H2_def, XPlus_def, sX, sXi,
      dpX2, dpXXi, ← dpGrassmannMonomial_zero_empty, Module.Basis.coord_apply,
      dpGrassmannBasis_repr_monomial, genVar_inl, genVar_inr, h21, h20]
  have hlhs : coeffX2Inr R (d1 R) = 2 := by
    simp [coeffX2Inr, d1, dpX2, Module.Basis.coord_apply, dpGrassmannBasis_repr_monomial]
  exact NeZero.ne (2 : R) (hlhs.symm.trans (hrel (d1 R) hd1))

end Pgl21CoordLemmas

private lemma level_one_inl_helper {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u b a c : R) (hu : u = a * 2 + c * 2) (m₁ m₂ : M) :
    u • m₁ + b • m₂ = (a * 2) • m₁ + b • m₂ + (c * 2) • m₁ := by
  rw [hu, add_smul]; abel

private lemma level_one_inr_helper {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u₁ u₂ a c d : R) (hu₁ : u₁ = d * 2) (hu₂ : u₂ = a + c * 2) (m₁ m₂ : M) :
    u₁ • m₁ + u₂ • m₂ = a • m₂ + (c * 2) • m₂ + (d * 2) • m₁ := by
  rw [hu₁, hu₂, add_smul]; abel

section LevelOneBasis

variable (F : Type*) [Field F] [NeZero (2 : F)]

/-- Coordinate decomposition of `Y ∈ wittGradedPart F 1` in the basis `(s_x, s_ξ, d_0, d_1)`. -/
theorem eq_linear_comb_wittGradedPart_one {Y : WittSuperalgebra F 1 1}
    (hY : Y ∈ wittGradedPart F 1) :
    Y = (coeffX2Inl F Y - coeffSX F Y) • sX F + coeffSXi F Y • sXi F +
      (coeffSX F Y - coeffX2Inl F Y / 2) • d0 F + (coeffX2Inr F Y / 2) • d1 F := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hcoord : ∀ (f : DividedPowerGrassmann F 1 1),
      (∀ α u, (dpGrassmannBasis F 1 1).repr f (α, u) ≠ 0 → α 0 + u.card = 2) →
      f = ((dpGrassmannBasis F 1 1).coord (Pi.single 0 2, ∅) f) • dpX2 F +
          ((dpGrassmannBasis F 1 1).coord (Pi.single 0 1, {0}) f) • dpXXi F := by
    intro f hf; apply (dpGrassmannBasis F 1 1).repr.injective; ext ⟨α, u⟩
    have hcard : u.card ≤ 1 := by simpa using Finset.card_le_univ u
    by_cases hne : (dpGrassmannBasis F 1 1).repr f (α, u) = 0
    · rw [hne]; by_cases hp1 : (α, u) = (Pi.single 0 2, (∅ : Finset (Fin 1)))
      · rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
        simp [Module.Basis.coord_apply, dpX2, dpXXi, dpGrassmannBasis_repr_monomial, hne]
      · by_cases hp2 : (α, u) = (Pi.single 0 1, ({0} : Finset (Fin 1)))
        · rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
          simp [Module.Basis.coord_apply, dpX2, dpXXi, dpGrassmannBasis_repr_monomial, hne]
        · simp [dpX2, dpXXi, dpGrassmannBasis_repr_monomial, Ne.symm hp1, Ne.symm hp2]
    · have h1 := hf α u hne
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc | hc
      · have hu := Finset.card_eq_zero.mp hc; subst hu
        have hα : α = Pi.single 0 2 := funext fun k ↦ by fin_cases k; simp at h1 ⊢; omega
        subst hα; simp [Module.Basis.coord_apply, dpX2, dpXXi, dpGrassmannBasis_repr_monomial]
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc; fin_cases a; subst ha
        have hα : α = Pi.single 0 1 := funext fun k ↦ by fin_cases k; simp at h1 ⊢; omega
        subst hα; simp [Module.Basis.coord_apply, dpX2, dpXXi, dpGrassmannBasis_repr_monomial]
  have hsX0 : sX F (Sum.inl 0) = (2 : F) • dpX2 F := by simp [sX]
  have hsXi0 : sXi F (Sum.inl 0) = dpXXi F := by simp [sXi]
  have hd00 : d0 F (Sum.inl 0) = (2 : F) • dpX2 F := by simp [d0]
  have hd10 : d1 F (Sum.inl 0) = 0 := by simp [d1]
  have hsX1 : sX F (Sum.inr 0) = dpXXi F := by simp [sX]
  have hsXi1 : sXi F (Sum.inr 0) = 0 := by simp [sXi]
  have hd01 : d0 F (Sum.inr 0) = (2 : F) • dpXXi F := by simp [d0]
  have hd11 : d1 F (Sum.inr 0) = (2 : F) • dpX2 F := by simp [d1]
  funext z; rcases z with i | j
  · fin_cases i
    have h0 := hcoord (Y (Sum.inl 0)) fun α u hne ↦ by have := hY (Sum.inl 0) α u hne; omega
    simp only [Fin.zero_eta] at h0 ⊢
    change Y (Sum.inl 0) = coeffX2Inl F Y • dpX2 F + coeffSXi F Y • dpXXi F at h0
    rw [h0]
    simp only [Pi.add_apply, Pi.smul_apply, hsX0, hsXi0, hd00, hd10, smul_zero, add_zero, smul_smul]
    exact level_one_inl_helper (coeffX2Inl F Y) (coeffSXi F Y)
      (coeffX2Inl F Y - coeffSX F Y) (coeffSX F Y - coeffX2Inl F Y / 2)
      (by field_simp; ring) (dpX2 F) (dpXXi F)
  · fin_cases j
    have h0 := hcoord (Y (Sum.inr 0)) fun α u hne ↦ by have := hY (Sum.inr 0) α u hne; omega
    simp only [Fin.zero_eta] at h0 ⊢
    change Y (Sum.inr 0) = coeffX2Inr F Y • dpX2 F + coeffSX F Y • dpXXi F at h0
    rw [h0]
    simp only [Pi.add_apply, Pi.smul_apply, hsX1, hsXi1, hd01, hd11, smul_zero, add_zero, smul_smul]
    exact level_one_inr_helper (coeffX2Inr F Y) (coeffSX F Y)
      (coeffX2Inl F Y - coeffSX F Y) (coeffSX F Y - coeffX2Inl F Y / 2) (coeffX2Inr F Y / 2)
      (div_mul_cancel₀ _ h2).symm (by field_simp; ring) (dpX2 F) (dpXXi F)

/-- Canonical `4`-element basis `(s_x, s_ξ, d_0, d_1)` of `vect(1|1)_1 = wittGradedPart F 1`:
two generators `s_x, s_ξ ∈ pgl(2|1)` and two divergence-free elements `d_0, d_1 ∉ pgl(2|1)`. -/
noncomputable def wittGradedPartOneBasis :
    Module.Basis (Fin 4) F (wittGradedPart F 1) :=
  Module.Basis.ofEquivFun
    { toFun := fun Y ↦ ![coeffX2Inl F Y.1 - coeffSX F Y.1, coeffSXi F Y.1,
        coeffSX F Y.1 - coeffX2Inl F Y.1 / 2, coeffX2Inr F Y.1 / 2]
      invFun := fun c ↦ ⟨c 0 • sX F + c 1 • sXi F + c 2 • d0 F + c 3 • d1 F,
        Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ sX_mem_wittGradedPart)
          (Submodule.smul_mem _ _ sXi_mem_wittGradedPart))
          (Submodule.smul_mem _ _ d0_mem_wittGradedPart))
          (Submodule.smul_mem _ _ d1_mem_wittGradedPart)⟩
      left_inv := fun Y ↦ Subtype.ext (eq_linear_comb_wittGradedPart_one F Y.2).symm
      right_inv := fun c ↦ by
        have h2 : (2 : F) ≠ 0 := two_ne_zero
        have h21 : (Pi.single (0 : Fin 1) 2 : Fin 1 → ℕ) ≠ Pi.single 0 1 := fun h ↦ by
          have := congrFun h 0; simp at this
        ext i; fin_cases i <;>
          simp [coeffX2Inl, coeffX2Inr, coeffSX, coeffSXi, sX, sXi, d0, d1, dpX2, dpXXi,
            Module.Basis.coord_apply, dpGrassmannBasis_repr_monomial, h21, h21.symm] <;>
          field_simp <;> ring
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring }

/-- `{s_x, s_ξ, d_0, d_1}` spans `wittGradedPart F 1 = vect(1|1)_1`. -/
theorem span_sX_sXi_d0_d1_eq_wittGradedPart_one :
    Submodule.span F {sX F, sXi F, d0 F, d1 F} = wittGradedPart F 1 := by
  refine le_antisymm ?_ fun Y hY ↦ ?_
  · rw [Submodule.span_le]; rintro x (rfl | rfl | rfl | rfl)
    exacts [sX_mem_wittGradedPart, sXi_mem_wittGradedPart,
      d0_mem_wittGradedPart, d1_mem_wittGradedPart]
  · rw [eq_linear_comb_wittGradedPart_one F hY]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- `{s_x, s_ξ, d_0, d_1}` is linearly independent in `WittSuperalgebra F 1 1`. -/
theorem linearIndependent_sX_sXi_d0_d1 :
    LinearIndependent F ![sX F, sXi F, d0 F, d1 F] := by
  have hli := (wittGradedPartOneBasis F).linearIndependent.map'
    (wittGradedPart F 1).subtype (Submodule.ker_subtype _)
  have hfun : (wittGradedPart F 1).subtype ∘ (wittGradedPartOneBasis F) =
      ![sX F, sXi F, d0 F, d1 F] := by
    ext i z; fin_cases i <;> simp [wittGradedPartOneBasis, Module.Basis.ofEquivFun]
  rwa [hfun] at hli

/-- `dim_F vect(1|1)_1 = 4`. -/
theorem finrank_wittGradedPart_one : Module.finrank F (wittGradedPart F 1) = 4 := by
  rw [Module.finrank_eq_card_basis (wittGradedPartOneBasis F), Fintype.card_fin]

end LevelOneBasis

end Pgl21GradingAndBasis

/-! ### Section 3.4: $\mathfrak{pgl}(2|1)$-supermodules and reduction to `\eqref{sys}` -/

section Pgl21SupermoduleSys

/-- A parity-compatible, superbracket-preserving `pgl(2|1)`-representation on `(M, ℳ)`. -/
def IsPgl21Supermodule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M)
    (act : pgl21Submodule R →ₗ[R] (M →ₗ[R] M)) : Prop :=
  (∀ (i : ZMod 2) (X : pgl21Submodule R),
    X ∈ subGrading (wittGrading R 1 1) (pgl21Submodule R) i →
    TauCeti.LinearMap.IsHomogeneous (act X) ℳ ℳ i) ∧
  (∀ (i j : ZMod 2) (X Y : pgl21Submodule R),
    X ∈ subGrading (wittGrading R 1 1) (pgl21Submodule R) i →
    Y ∈ subGrading (wittGrading R 1 1) (pgl21Submodule R) j →
    act (LieSuperalgebra.bracket (R := R)
      (ℒ := subGrading (wittGrading R 1 1) (pgl21Submodule R)) X Y) =
      supercommutator i j (act X) (act Y))

/-- Weighted densities `F_w` form a `pgl(2|1)`-supermodule via `vectDensityAction R w`. -/
theorem isPgl21Supermodule_vectDensityAction (R : Type*) [CommRing R] (w : R) :
    IsPgl21Supermodule (dpGrassmannGrading R 1 1)
      ((vectDensityAction R w).comp (pgl21Submodule R).subtype) :=
  ⟨fun _ _ hX ↦ by
     rw [TauCeti.LinearMap.isHomogeneous_def]
     exact fun _ _ hf ↦ vectDensityAction_mem_grading w hX hf,
   fun _ _ _ _ hX hY ↦ vectDensityAction_wittBracket w hX hY⟩

/-- The raising element `X_+` inside `pgl21Submodule R`. -/
noncomputable def XPlusPgl21 (R : Type*) [CommRing R] : pgl21Submodule R :=
  ⟨XPlus R, Submodule.subset_span (by simp)⟩

/-- The even level-`+1` element `s_x` inside `pgl21Submodule R`. -/
noncomputable def sXPgl21 (R : Type*) [CommRing R] : pgl21Submodule R :=
  ⟨sX R, Submodule.subset_span (by simp)⟩

/-- The odd level-`+1` element `s_ξ` inside `pgl21Submodule R`. -/
noncomputable def sXiPgl21 (R : Type*) [CommRing R] : pgl21Submodule R :=
  ⟨sXi R, Submodule.subset_span (by simp)⟩

/-- Reduction of positive-part annihilation to `X_+(v) = 0` and `s_ξ(v) = 0`:
in any `pgl(2|1)`-supermodule, `[X_+, s_ξ] = s_x`, so any vector killed by both `X_+` and `s_ξ`
is automatically killed by `s_x` and hence by all of `pgl(2|1)_1 = Span(s_x, s_ξ)`. -/
theorem pgl21Pos_annihilated_of_XPlus_sXi_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {ℳ : ZMod 2 → Submodule R M} {act : pgl21Submodule R →ₗ[R] (M →ₗ[R] M)}
    (hmod : IsPgl21Supermodule ℳ act) {v : M}
    (hXp : act (XPlusPgl21 R) v = 0) (hsXi : act (sXiPgl21 R) v = 0) :
    act (sXPgl21 R) v = 0 ∧
      ∀ Z : pgl21Submodule R, Z.1 ∈ pgl21PosSubmodule R → act Z v = 0 := by
  have hbr : LieSuperalgebra.bracket (R := R)
      (ℒ := subGrading (wittGrading R 1 1) (pgl21Submodule R))
      (XPlusPgl21 R) (sXiPgl21 R) = sXPgl21 R :=
    Subtype.ext (wittBracket_XPlus_sXi (R := R))
  have hsX : act (sXPgl21 R) v = 0 := by
    have heq := LinearMap.congr_fun
      (hmod.2 1 1 (XPlusPgl21 R) (sXiPgl21 R) XPlus_mem_wittGrading sXi_mem_wittGrading) v
    rw [← hbr, heq, Superalgebra.supercommutator_linearMap_apply]
    simp [hXp, hsXi]
  refine ⟨hsX, fun Z hZ ↦ ?_⟩
  have hvanish : ∀ w ∈ pgl21PosSubmodule R,
      ∀ hw : w ∈ pgl21Submodule R, act ⟨w, hw⟩ v = 0 := fun w hwpos ↦
    Submodule.span_induction (fun y hy hw ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hsX
      · exact hsXi)
      (fun _ ↦ by change act 0 v = 0; simp)
      (fun x y _ _ ihx ihy hw ↦ by
        have hx := pgl21PosSubmodule_le_pgl21Submodule ‹x ∈ pgl21PosSubmodule R›
        have hy := pgl21PosSubmodule_le_pgl21Submodule ‹y ∈ pgl21PosSubmodule R›
        have hxy : (⟨x + y, hw⟩ : pgl21Submodule R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [hxy, map_add, LinearMap.add_apply, ihx hx, ihy hy, add_zero])
      (fun c x _ ihx hw ↦ by
        have hx := pgl21PosSubmodule_le_pgl21Submodule ‹x ∈ pgl21PosSubmodule R›
        have hcx : (⟨c • x, hw⟩ : pgl21Submodule R) = c • ⟨x, hx⟩ := rfl
        rw [hcx, map_smul, LinearMap.smul_apply, ihx hx, smul_zero]) hwpos
  exact hvanish Z.1 hZ Z.2

end Pgl21SupermoduleSys

end

end Papers.arxiv_2603_08280
