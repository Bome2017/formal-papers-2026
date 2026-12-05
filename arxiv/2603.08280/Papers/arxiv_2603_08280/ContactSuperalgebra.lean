module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Bovdi, D. Leites, "Gordan-Rankin-Cohen
   operators on the spaces of weighted densities in superdimension $1\vert 1$",
   arXiv:2603.08280, https://arxiv.org/abs/2603.08280v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_08280/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.LieSuperalgebra.DividedPowerGrassmann
public import PaperLib.Algebra.LieSuperalgebra.Hamiltonian

/-!
# Contact Vector Fields and Contact Superalgebra $\mathfrak{k}(1|n)$

Formalization of Section 2.1 (`\label{SS11c}`, eqs. `\eqref{Kf}` and
`\eqref{kb}`) of V. Bovdi and D. Leites, *Gordan-Rankin-Cohen operators on the spaces of
weighted densities in superdimension $1\vert 1$* (`arXiv:2603.08280`), proved under standard
Lean axioms.

## Main declarations

- `oddEulerOp`, `contactVectorField`, `contactBracket`: the odd Euler operator
  $E = \sum_i \theta_i \partial_{\theta_i}$, contact vector fields $K_f$, and contact bracket
  $\{f, g\}_{k.b.}$ on $\Lambda_R(1, n)$.
- `wittBracket_contactVectorField`, `contactBracketLieSuperalgebra`, `contactSuperalgebra`,
  `contactSuperalgebraLieSuperalgebra`: the Lie superalgebra homomorphism
  $[K_f, K_g] = K_{\{f, g\}_{k.b.}}$ and $\mathfrak{k}(1|n)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_08280

/-! ### Section 2.1: Contact Vector Fields $K_f$ and Contact Bracket $\{f, g\}_{k.b.}$ -/

section ContactSuperalgebra

open Superalgebra LieSuperalgebra

private lemma units_smul_mul {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) ∧ a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_comm_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u : ℤˣ) (c : R) (x : M) : u • (c • x) = c • (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Odd Euler operator `E = ∑ i, θ_i ∂_{θ_i}` on `DividedPowerGrassmann R 1 n`. -/
noncomputable def oddEulerOp (R : Type*) [CommRing R] (n : ℕ) :
    DividedPowerGrassmann R 1 n →ₗ[R] DividedPowerGrassmann R 1 n :=
  ∑ i : Fin n, (LinearMap.mulLeft R (genVar R (Sum.inr i))).comp (specialDeriv R (Sum.inr i))

section OddEulerAPI
variable {R : Type*} [CommRing R] {n : ℕ}

theorem oddEulerOp_apply (f : DividedPowerGrassmann R 1 n) :
    oddEulerOp R n f = ∑ i : Fin n, genVar R (Sum.inr i) * specialDeriv R (Sum.inr i) f := by
  simp [oddEulerOp, LinearMap.sum_apply]

/-- `oddEulerOp R n` acts on `dpGrassmannMonomial R α u` by multiplication by `u.card`. -/
theorem oddEulerOp_dpGrassmannMonomial (α : Fin 1 → ℕ) (u : Finset (Fin n)) :
    oddEulerOp R n (dpGrassmannMonomial R α u) = (u.card : R) • dpGrassmannMonomial R α u := by
  rw [oddEulerOp_apply]
  have hterm : ∀ i : Fin n, genVar R (Sum.inr i) * specialDeriv R (Sum.inr i)
      (dpGrassmannMonomial R α u) = if i ∈ u then dpGrassmannMonomial R α u else 0 := fun i ↦ by
    rw [specialDeriv_inr_monomial]
    split_ifs with hiu
    · rw [mul_smul_comm, genVar_inr_mul_dpGrassmannMonomial,
        ite_eq_right (fun h ↦ False.elim (Finset.notMem_erase i u h)), smul_smul]
      have hks : Finset.koszulSign (R := ℤ) u i * Finset.koszulSign (R := ℤ) (u.erase i) i = 1 := by
        conv_lhs => arg 1; rw [← Finset.insert_erase hiu, Finset.koszulSign_insert_self]
        exact Finset.koszulSign_mul_self _ _
      rw [hks, one_smul, Finset.insert_erase hiu]
    · rw [mul_zero]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- `oddEulerOp R n` preserves the `ZMod 2`-grading `dpGrassmannGrading R 1 n`. -/
theorem oddEulerOp_mem_grading {d : ZMod 2} {f : DividedPowerGrassmann R 1 n}
    (hf : f ∈ dpGrassmannGrading R 1 n d) :
    oddEulerOp R n f ∈ dpGrassmannGrading R 1 n d := by
  rw [← (dpGrassmannBasis R 1 n).linearCombination_repr f, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun ⟨α, u⟩ hp ↦ ?_
  rw [map_smul, dpGrassmannBasis_apply, oddEulerOp_dpGrassmannMonomial]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    ((mem_dpGrassmannGrading_iff_repr.mp hf α u (Finsupp.mem_support_iff.mp hp)) ▸
      dpGrassmannMonomial_mem_grading α u))

/-- `oddEulerOp R n` is an even derivation of `DividedPowerGrassmann R 1 n`. -/
theorem oddEulerOp_mul (f g : DividedPowerGrassmann R 1 n) :
    oddEulerOp R n (f * g) = oddEulerOp R n f * g + f * oddEulerOp R n g := by
  let Evec : WittSuperalgebra R 1 n := fun z ↦ match z with
    | Sum.inl _ => 0
    | Sum.inr i => genVar R (Sum.inr i)
  have hE : Evec ∈ wittGrading R 1 n 0 := mem_wittGrading_iff.mpr fun z ↦ by
    cases z with
    | inl _ => exact Submodule.zero_mem _
    | inr i => simpa [Evec] using genVar_mem_grading (R := R) (m := 1) (Sum.inr i)
  have hact : ∀ u : DividedPowerGrassmann R 1 n,
      wittAction R Evec u = oddEulerOp R n u := fun u ↦ by
    rw [wittAction_apply, oddEulerOp_apply, Fintype.sum_sum_type]
    simp [Evec]
  rw [← hact, ← hact, ← hact]
  have hleib0 :=
    (isSuperderivation_wittAction hE).leibniz (proj_mem (dpGrassmannGrading R 1 n) 0 f) g
  have hleib1 :=
    (isSuperderivation_wittAction hE).leibniz (proj_mem (dpGrassmannGrading R 1 n) 1 f) g
  simp only [koszulSign_zero_left, one_smul] at hleib0 hleib1
  have hsum : wittAction R Evec (f * g) =
      wittAction R Evec (proj (dpGrassmannGrading R 1 n) 0 f * g) +
        wittAction R Evec (proj (dpGrassmannGrading R 1 n) 1 f * g) := by
    rw [← map_add, ← add_mul, proj_zero_add_proj_one]
  rw [hsum, hleib0, hleib1]
  have h01 : wittAction R Evec f =
      wittAction R Evec (proj (dpGrassmannGrading R 1 n) 0 f) +
        wittAction R Evec (proj (dpGrassmannGrading R 1 n) 1 f) := by
    rw [← map_add, proj_zero_add_proj_one]
  have hf_split : f * wittAction R Evec g =
      proj (dpGrassmannGrading R 1 n) 0 f * wittAction R Evec g +
        proj (dpGrassmannGrading R 1 n) 1 f * wittAction R Evec g := by
    rw [← add_mul, proj_zero_add_proj_one]
  rw [h01, add_mul, hf_split]
  abel

/-- `oddEulerOp R n` commutes with `∂_t = specialDeriv R (Sum.inl 0)`. -/
theorem oddEulerOp_specialDeriv_inl (f : DividedPowerGrassmann R 1 n) :
    oddEulerOp R n (specialDeriv R (Sum.inl 0) f) =
      specialDeriv R (Sum.inl 0) (oddEulerOp R n f) := by
  have hlin : (oddEulerOp R n).comp (specialDeriv R (Sum.inl 0)) =
      (specialDeriv R (Sum.inl 0)).comp (oddEulerOp R n) :=
    (dpGrassmannBasis R 1 n).ext fun ⟨α, u⟩ ↦ by
      simp only [LinearMap.comp_apply, dpGrassmannBasis_apply, oddEulerOp_dpGrassmannMonomial,
        specialDeriv_inl_monomial, map_smul]
      split_ifs
      · exact oddEulerOp_dpGrassmannMonomial _ _
      · simp only [map_zero, smul_zero]
  exact LinearMap.congr_fun hlin f

/-- Commutation relation `∂_{θ_i} (E f) = ∂_{θ_i} f + E (∂_{θ_i} f)`. -/
theorem specialDeriv_inr_oddEulerOp (i : Fin n) (f : DividedPowerGrassmann R 1 n) :
    specialDeriv R (Sum.inr i) (oddEulerOp R n f) =
      specialDeriv R (Sum.inr i) f + oddEulerOp R n (specialDeriv R (Sum.inr i) f) := by
  have hlin : (specialDeriv R (Sum.inr i)).comp (oddEulerOp R n) =
      specialDeriv R (Sum.inr i) + (oddEulerOp R n).comp (specialDeriv R (Sum.inr i)) :=
    (dpGrassmannBasis R 1 n).ext fun ⟨α, u⟩ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, dpGrassmannBasis_apply,
        oddEulerOp_dpGrassmannMonomial, specialDeriv_inr_monomial, map_smul]
      split_ifs with hiu
      · rw [← Int.cast_smul_eq_zsmul R,
          map_smul (oddEulerOp R n) ((u.koszulSign i : ℤ) : R)
            (dpGrassmannMonomial R α (u.erase i)),
          oddEulerOp_dpGrassmannMonomial, smul_smul, smul_smul,
          ← one_smul R (dpGrassmannMonomial R α (u.erase i)), smul_smul, ← add_smul,
          Finset.card_erase_of_mem hiu, Nat.cast_pred (Finset.card_pos.mpr ⟨i, hiu⟩)]
        congr 1
        · ring
        · exact (one_smul R (dpGrassmannMonomial R α (u.erase i))).symm
      · simp
  exact LinearMap.congr_fun hlin f

/-- Commutation relation `∂_{θ_i} ((2 - E)(f)) = (2 - E)(∂_{θ_i} f) - ∂_{θ_i} f`. -/
theorem specialDeriv_inr_two_sub_oddEulerOp (i : Fin n) (f : DividedPowerGrassmann R 1 n) :
    specialDeriv R (Sum.inr i) ((2 : R) • f - oddEulerOp R n f) =
      ((2 : R) • specialDeriv R (Sum.inr i) f - oddEulerOp R n (specialDeriv R (Sum.inr i) f)) -
        specialDeriv R (Sum.inr i) f := by
  rw [map_sub, map_smul, specialDeriv_inr_oddEulerOp]; abel

/-- `∂_{θ_i} ∘ ∂_{θ_i} = 0` on `DividedPowerGrassmann R 1 n`. -/
theorem specialDeriv_inr_self (i : Fin n) (f : DividedPowerGrassmann R 1 n) :
    specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inr i) f) = 0 := by
  have hlin : (specialDeriv R (Sum.inr i)).comp (specialDeriv R (Sum.inr i)) = 0 :=
    (dpGrassmannBasis R 1 n).ext fun ⟨α, u⟩ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, dpGrassmannBasis_apply,
        specialDeriv_inr_monomial]
      split_ifs with hiu
      · rw [map_zsmul, specialDeriv_inr_monomial,
          ite_eq_right (fun h ↦ False.elim (Finset.notMem_erase i u h)), smul_zero]
      · simp
  exact LinearMap.congr_fun hlin f

private theorem specialDeriv_inl_theta_mul (i : Fin n) (f : DividedPowerGrassmann R 1 n) :
    specialDeriv R (Sum.inl 0) (genVar R (Sum.inr i) * f) =
      genVar R (Sum.inr i) * specialDeriv R (Sum.inl 0) f := by
  have hleib := (isSuperderivation_specialDeriv R (Sum.inl (0 : Fin 1))).leibniz
    (genVar_mem_grading (R := R) (m := 1) (n := n) (Sum.inr i)) f
  rw [hleib, specialDeriv_genVar, ite_eq_right (fun h ↦ absurd h Sum.inl_ne_inr),
    zero_mul, zero_add, varParity_inl, koszulSign_zero_left, one_smul]

private theorem specialDeriv_inr_theta_mul (j i : Fin n) (f : DividedPowerGrassmann R 1 n) :
    specialDeriv R (Sum.inr j) (genVar R (Sum.inr i) * f) =
      (if j = i then (1 : R) else 0) • f -
        genVar R (Sum.inr i) * specialDeriv R (Sum.inr j) f := by
  have hleib := (isSuperderivation_specialDeriv R (Sum.inr j)).leibniz
    (genVar_mem_grading (R := R) (m := 1) (n := n) (Sum.inr i)) f
  rw [hleib, specialDeriv_genVar]
  simp only [varParity_inr]
  rw [koszulSign_one_one, Units.neg_smul, one_smul, sub_eq_add_neg]
  congr 1; by_cases hji : j = i <;> simp [hji]

private theorem theta_mul_comm_of_mem {a : ZMod 2} {f : DividedPowerGrassmann R 1 n}
    (hf : f ∈ dpGrassmannGrading R 1 n a) (i : Fin n) :
    genVar R (Sum.inr i) * f = koszulSign 1 a • (f * genVar R (Sum.inr i)) :=
  Superalgebra.IsSuperCommutative.mul_comm_koszul
    (genVar_mem_grading (R := R) (m := 1) (n := n) (Sum.inr i)) hf

private theorem sum_theta_mul_two_sub_oddEulerOp (h : Fin n → DividedPowerGrassmann R 1 n) :
    ∑ i : Fin n, genVar R (Sum.inr i) *
      (((2 : R) • h i - oddEulerOp R n (h i)) - h i) =
      (2 : R) • (∑ i : Fin n, genVar R (Sum.inr i) * h i) -
        oddEulerOp R n (∑ i : Fin n, genVar R (Sum.inr i) * h i) := by
  have hE : oddEulerOp R n (∑ i : Fin n, genVar R (Sum.inr i) * h i) =
      (∑ i : Fin n, genVar R (Sum.inr i) * h i) +
        ∑ i : Fin n, genVar R (Sum.inr i) * oddEulerOp R n (h i) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [oddEulerOp_mul, oddEulerOp_apply]
    have hEi : ∑ j : Fin n, genVar R (Sum.inr j) *
        specialDeriv R (Sum.inr j) (genVar R (m := 1) (Sum.inr i)) =
        genVar R (Sum.inr i) := by
      simp_rw [specialDeriv_genVar (R := R) (m := 1) (n := n)]; simp
    rw [hEi]
  rw [hE, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_sub, mul_sub, mul_smul_comm]; abel

end OddEulerAPI

private lemma contactVectorField_inl_smul {R : Type*} [CommRing R] (n : ℕ) (c : R)
    (f : DividedPowerGrassmann R 1 n) :
    (2 : R) • (c • f) - oddEulerOp R n (c • f) = c • ((2 : R) • f - oddEulerOp R n f) := by
  rw [smul_sub, smul_comm (2 : R) c, map_smul]

private lemma contactVectorField_inr_smul {R : Type*} [CommRing R] (n : ℕ) (i : Fin n) (c : R)
    (f : DividedPowerGrassmann R 1 n) :
    -((specialDeriv R (Sum.inr i) (proj (dpGrassmannGrading R 1 n) 0 (c • f)) -
        genVar R (Sum.inr i) *
          specialDeriv R (Sum.inl 0) (proj (dpGrassmannGrading R 1 n) 0 (c • f))) +
      koszulSign 1 1 •
        (specialDeriv R (Sum.inr i) (proj (dpGrassmannGrading R 1 n) 1 (c • f)) -
          genVar R (Sum.inr i) *
            specialDeriv R (Sum.inl 0) (proj (dpGrassmannGrading R 1 n) 1 (c • f)))) =
    c • -((specialDeriv R (Sum.inr i) (proj (dpGrassmannGrading R 1 n) 0 f) -
        genVar R (Sum.inr i) *
          specialDeriv R (Sum.inl 0) (proj (dpGrassmannGrading R 1 n) 0 f)) +
      koszulSign 1 1 •
        (specialDeriv R (Sum.inr i) (proj (dpGrassmannGrading R 1 n) 1 f) -
          genVar R (Sum.inr i) *
            specialDeriv R (Sum.inl 0) (proj (dpGrassmannGrading R 1 n) 1 f))) := by
  simp only [map_smul, mul_smul_comm]
  rcases Int.units_eq_one_or (koszulSign 1 1) with h | h
  · simp only [h, one_smul, smul_add, smul_sub, smul_neg]
  · simp only [h, Units.smul_def, smul_add, smul_sub, smul_neg, smul_comm ((-1 : ℤˣ) : ℤ) c]

/-- Contact vector field `K_f ∈ W_R(1, n)` associated to `f ∈ Λ_R(1, n)`:
for homogeneous `f ∈ Λ_a`, `(K_f)_t = (2 - E)(f)` and
`(K_f)_{θ_i} = -(-1)^a (∂_{θ_i} f - θ_i ∂_t f)`. -/
noncomputable def contactVectorField (R : Type*) [CommRing R] (n : ℕ) :
    DividedPowerGrassmann R 1 n →ₗ[R] WittSuperalgebra R 1 n where
  toFun f z := match z with
    | Sum.inl _ => (2 : R) • f - oddEulerOp R n f
    | Sum.inr i =>
        -((specialDeriv R (Sum.inr i) (proj (dpGrassmannGrading R 1 n) 0 f) -
            genVar R (Sum.inr i) *
              specialDeriv R (Sum.inl 0) (proj (dpGrassmannGrading R 1 n) 0 f)) +
          koszulSign 1 1 •
            (specialDeriv R (Sum.inr i) (proj (dpGrassmannGrading R 1 n) 1 f) -
              genVar R (Sum.inr i) *
                specialDeriv R (Sum.inl 0) (proj (dpGrassmannGrading R 1 n) 1 f)))
  map_add' _ _ := funext fun z ↦ by
    cases z with
    | inl _ =>
        simp only [Pi.add_apply, smul_add, map_add, sub_eq_add_neg, neg_add]
        ac_rfl
    | inr i =>
        simp only [Pi.add_apply, map_add, mul_add, sub_eq_add_neg, neg_add, smul_add]
        generalize proj (dpGrassmannGrading R 1 n) 0 = p0
        generalize proj (dpGrassmannGrading R 1 n) 1 = p1
        ac_rfl
  map_smul' c f := funext fun z ↦ by
    cases z with
    | inl _ => exact contactVectorField_inl_smul n c f
    | inr i => exact contactVectorField_inr_smul n i c f

section ContactVectorFieldAPI
variable {R : Type*} [CommRing R] {n : ℕ}

@[simp]
theorem contactVectorField_apply_inl (f : DividedPowerGrassmann R 1 n) :
    contactVectorField R n f (Sum.inl 0) = (2 : R) • f - oddEulerOp R n f := rfl

theorem contactVectorField_apply_inr_of_mem {a : ZMod 2} {f : DividedPowerGrassmann R 1 n}
    (hf : f ∈ dpGrassmannGrading R 1 n a) (i : Fin n) :
    contactVectorField R n f (Sum.inr i) =
      -(koszulSign a 1 •
        (specialDeriv R (Sum.inr i) f - genVar R (Sum.inr i) * specialDeriv R (Sum.inl 0) f)) := by
  dsimp only [contactVectorField, LinearMap.coe_mk, AddHom.coe_mk]
  rcases eq_zero_or_eq_one a with rfl | rfl
  · rw [proj_of_mem_same _ hf, proj_of_mem_ne _ hf (by decide), map_zero, map_zero, mul_zero,
      sub_zero, smul_zero, add_zero, koszulSign_zero_left, one_smul]
  · rw [proj_of_mem_ne _ hf (by decide), proj_of_mem_same _ hf, map_zero, map_zero, mul_zero,
      sub_zero, zero_add]

/-- `contactVectorField R n` is an even linear map: `f ∈ Λ_a → K_f ∈ W_a`. -/
theorem contactVectorField_mem_wittGrading {a : ZMod 2} {f : DividedPowerGrassmann R 1 n}
    (hf : f ∈ dpGrassmannGrading R 1 n a) :
    contactVectorField R n f ∈ wittGrading R 1 n a :=
  mem_wittGrading_iff.mpr fun z ↦ by
    cases z with
    | inl i =>
        have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
        rw [varParity_inl, add_zero, contactVectorField_apply_inl]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hf) (oddEulerOp_mem_grading hf)
    | inr i =>
        rw [varParity_inr, contactVectorField_apply_inr_of_mem hf i, Units.smul_def]
        refine Submodule.neg_mem _ (zsmul_mem (Submodule.sub_mem _ ?_ ?_) _)
        · exact (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hf
        · rw [add_comm a 1]
          refine SetLike.mul_mem_graded ?_ ?_
          · simpa [varParity_inr] using
              genVar_mem_grading (R := R) (m := 1) (n := n) (Sum.inr i)
          · simpa [varParity_inl] using
              (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf

/-- Over an additively torsion-free ring `R`, `contactVectorField R n` is injective. -/
theorem contactVectorField_injective [IsAddTorsionFree R] :
    Function.Injective (contactVectorField R n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  have hhom : ∀ a : ZMod 2, proj (dpGrassmannGrading R 1 n) a f = 0 := fun a ↦ by
    set fa := proj (dpGrassmannGrading R 1 n) a f
    have hfa : fa ∈ dpGrassmannGrading R 1 n a := proj_mem _ a f
    have hinl : (2 : R) • fa - oddEulerOp R n fa = 0 := by
      have h0 := congrFun hf (Sum.inl 0)
      rw [contactVectorField_apply_inl, Pi.zero_apply] at h0
      have hp := congrArg (proj (dpGrassmannGrading R 1 n) a) h0
      rw [map_sub, map_smul, map_zero] at hp
      have hcomm : proj (dpGrassmannGrading R 1 n) a (oddEulerOp R n f) = oddEulerOp R n fa := by
        conv_lhs => rw [← proj_zero_add_proj_one (dpGrassmannGrading R 1 n) f]
        rw [map_add, map_add]
        rcases eq_zero_or_eq_one a with rfl | rfl
        · rw [proj_of_mem_same _ (oddEulerOp_mem_grading (proj_mem _ 0 f)),
            proj_of_mem_ne _ (oddEulerOp_mem_grading (proj_mem _ 1 f)) (by decide), add_zero]
        · rw [proj_of_mem_ne _ (oddEulerOp_mem_grading (proj_mem _ 0 f)) (by decide),
            proj_of_mem_same _ (oddEulerOp_mem_grading (proj_mem _ 1 f)), zero_add]
      rwa [hcomm] at hp
    have hinr : ∀ i : Fin n, specialDeriv R (Sum.inr i) fa =
        genVar R (Sum.inr i) * specialDeriv R (Sum.inl 0) fa := fun i ↦ by
      have hi := congrFun hf (Sum.inr i)
      rw [Pi.zero_apply] at hi
      have hsplit : contactVectorField R n f (Sum.inr i) =
          contactVectorField R n (proj (dpGrassmannGrading R 1 n) 0 f) (Sum.inr i) +
            contactVectorField R n (proj (dpGrassmannGrading R 1 n) 1 f) (Sum.inr i) := by
        conv_lhs =>
          rw [← proj_zero_add_proj_one (dpGrassmannGrading R 1 n) f, map_add, Pi.add_apply]
      rw [hsplit, contactVectorField_apply_inr_of_mem (proj_mem _ 0 f) i,
        contactVectorField_apply_inr_of_mem (proj_mem _ 1 f) i, koszulSign_zero_left,
        one_smul] at hi
      have hmem0 : specialDeriv R (Sum.inr i) (proj (dpGrassmannGrading R 1 n) 0 f) -
          genVar R (Sum.inr i) *
            specialDeriv R (Sum.inl 0) (proj (dpGrassmannGrading R 1 n) 0 f) ∈
          dpGrassmannGrading R 1 n 1 := Submodule.sub_mem _
        (by simpa [varParity_inr] using
          (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem (proj_mem _ 0 f))
        (by rw [← add_zero (1 : ZMod 2)]
            refine SetLike.mul_mem_graded ?_ ?_
            · simpa [varParity_inr] using
                genVar_mem_grading (R := R) (m := 1) (n := n) (Sum.inr i)
            · simpa [varParity_inl] using
                (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem (proj_mem _ 0 f))
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have hmem1 : specialDeriv R (Sum.inr i) (proj (dpGrassmannGrading R 1 n) 1 f) -
          genVar R (Sum.inr i) *
            specialDeriv R (Sum.inl 0) (proj (dpGrassmannGrading R 1 n) 1 f) ∈
          dpGrassmannGrading R 1 n 0 := Submodule.sub_mem _
        (by simpa [varParity_inr, h11] using
          (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem (proj_mem _ 1 f))
        (by rw [← h11]
            refine SetLike.mul_mem_graded ?_ ?_
            · simpa [varParity_inr] using
                genVar_mem_grading (R := R) (m := 1) (n := n) (Sum.inr i)
            · simpa [varParity_inl] using
                (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem (proj_mem _ 1 f))
      rcases eq_zero_or_eq_one a with rfl | rfl
      · have hp := congrArg (proj (dpGrassmannGrading R 1 n) 1) hi
        rw [map_add, map_neg, map_neg, Units.smul_def, map_zsmul, map_zero,
          proj_of_mem_same _ hmem0, proj_of_mem_ne _ hmem1 (by decide), zsmul_zero, neg_zero,
          add_zero, neg_eq_zero] at hp
        exact sub_eq_zero.mp hp
      · have hp := congrArg (proj (dpGrassmannGrading R 1 n) 0) hi
        rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, map_add, map_neg, map_zero,
          proj_of_mem_ne _ hmem0 (by decide), proj_of_mem_same _ hmem1, neg_zero, zero_add] at hp
        exact sub_eq_zero.mp hp
    have hE0 : oddEulerOp R n fa = 0 := by
      rw [oddEulerOp_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hinr i, ← mul_assoc, genVar_inr_mul_self, zero_mul]
    rw [hE0, sub_zero, two_smul R fa, ← two_nsmul fa] at hinl
    apply (dpGrassmannBasis R 1 n).repr.injective
    ext m
    have hm := DFunLike.congr_fun (congrArg (dpGrassmannBasis R 1 n).repr hinl) m
    simp only [map_nsmul, map_zero, Finsupp.coe_nsmul, Pi.smul_apply, Finsupp.coe_zero,
      Pi.zero_apply] at hm
    exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0) (AddCommute.all _ _)
      (hm.trans (nsmul_zero 2).symm)
  rw [← proj_zero_add_proj_one (dpGrassmannGrading R 1 n) f, hhom 0, hhom 1, add_zero]

end ContactVectorFieldAPI

/-- The contact superbracket `{f, g}_{k.b.}` on `DividedPowerGrassmann R 1 n`:
for homogeneous `f ∈ Λ_a`,
`{f, g}_{k.b.} = (2 - E)(f) ∂_t g - (∂_t f)(2 - E)(g) - (-1)^a ∑_i (∂_{θ_i} f)(∂_{θ_i} g)`. -/
noncomputable def contactBracket (R : Type*) [CommRing R] (n : ℕ) :
    DividedPowerGrassmann R 1 n →ₗ[R]
      DividedPowerGrassmann R 1 n →ₗ[R] DividedPowerGrassmann R 1 n :=
  LinearMap.mk₂ R
    (fun f g ↦
      ((2 : R) • f - oddEulerOp R n f) * specialDeriv R (Sum.inl 0) g -
        specialDeriv R (Sum.inl 0) f * ((2 : R) • g - oddEulerOp R n g) -
        ∑ i : Fin n,
          (specialDeriv R (Sum.inr i) (proj (dpGrassmannGrading R 1 n) 0 f) *
              specialDeriv R (Sum.inr i) g +
            koszulSign 1 1 •
              (specialDeriv R (Sum.inr i) (proj (dpGrassmannGrading R 1 n) 1 f) *
                specialDeriv R (Sum.inr i) g)))
    (fun f₁ f₂ g ↦ by
      simp only [smul_add, map_add, add_mul, sub_mul, Finset.sum_add_distrib]
      abel)
    (fun c f g ↦ by
      simp only [map_smul, smul_mul_assoc]
      rw [smul_comm (2 : R) c, ← smul_sub, smul_mul_assoc]
      rcases Int.units_eq_one_or (koszulSign 1 1) with h | h <;>
        simp only [h, Units.smul_def, Units.val_one, Units.val_neg, one_zsmul, neg_zsmul,
          smul_neg, smul_add, smul_sub, Finset.smul_sum])
    (fun f g₁ g₂ ↦ by
      simp only [smul_add, map_add, mul_add, mul_sub, Finset.sum_add_distrib]
      abel)
    (fun c f g ↦ by
      simp only [map_smul, mul_smul_comm]
      rw [smul_comm (2 : R) c, ← smul_sub, mul_smul_comm]
      rcases Int.units_eq_one_or (koszulSign 1 1) with h | h <;>
        simp only [h, Units.smul_def, Units.val_one, Units.val_neg, one_zsmul, neg_zsmul,
          smul_neg, smul_add, smul_sub, Finset.smul_sum])

section ContactBracketAPI
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Explicit homogeneous formula for `contactBracket R n f g` when `f ∈ Λ_a`. -/
theorem contactBracket_apply_of_mem {a : ZMod 2} {f : DividedPowerGrassmann R 1 n}
    (hf : f ∈ dpGrassmannGrading R 1 n a) (g : DividedPowerGrassmann R 1 n) :
    contactBracket R n f g =
      ((2 : R) • f - oddEulerOp R n f) * specialDeriv R (Sum.inl 0) g -
        specialDeriv R (Sum.inl 0) f * ((2 : R) • g - oddEulerOp R n g) -
        ∑ i : Fin n, koszulSign a 1 •
          (specialDeriv R (Sum.inr i) f * specialDeriv R (Sum.inr i) g) := by
  dsimp only [contactBracket, LinearMap.mk₂_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_zero_or_eq_one a with rfl | rfl
  · rw [proj_of_mem_same _ hf, proj_of_mem_ne _ hf (by decide), map_zero, zero_mul, smul_zero,
      add_zero, koszulSign_zero_left, one_smul]
  · rw [proj_of_mem_ne _ hf (by decide), proj_of_mem_same _ hf, map_zero, zero_mul, zero_add]

/-- Homogeneity of the contact bracket: `{Λ_a, Λ_b}_{k.b.} ⊆ Λ_{a + b}`. -/
theorem contactBracket_mem_grading {a b : ZMod 2} {f g : DividedPowerGrassmann R 1 n}
    (hf : f ∈ dpGrassmannGrading R 1 n a) (hg : g ∈ dpGrassmannGrading R 1 n b) :
    contactBracket R n f g ∈ dpGrassmannGrading R 1 n (a + b) := by
  rw [contactBracket_apply_of_mem hf g]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) (Submodule.sum_mem _ fun i _ ↦ ?_)
  · exact SetLike.mul_mem_graded
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ hf) (oddEulerOp_mem_grading hf))
      (by simpa [varParity_inl] using
        (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hg)
  · exact SetLike.mul_mem_graded
      (by simpa [varParity_inl] using
        (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf)
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ hg) (oddEulerOp_mem_grading hg))
  · rw [Units.smul_def]
    refine zsmul_mem ?_ _
    have hpar : a + 1 + (b + 1) = a + b := by
      rcases eq_zero_or_eq_one a with rfl | rfl <;> rcases eq_zero_or_eq_one b with rfl | rfl <;>
        decide
    rw [← hpar]
    exact SetLike.mul_mem_graded
      (by simpa [varParity_inr] using
        (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hf)
      (by simpa [varParity_inr] using
        (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hg)

private lemma contactAction_inr_tail_sum {a : ZMod 2}
    {f g : DividedPowerGrassmann R 1 n}
    (hdt_f : specialDeriv R (Sum.inl 0) f ∈ dpGrassmannGrading R 1 n a) (j : Fin n) :
    ∑ i : Fin n, genVar R (Sum.inr i) *
      (koszulSign a 1 • (specialDeriv R (Sum.inl 0) f *
        (-specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g) +
          genVar R (Sum.inr j) *
            specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g)))) =
      specialDeriv R (Sum.inl 0) f *
        ((specialDeriv R (Sum.inr j) (oddEulerOp R n g) - specialDeriv R (Sum.inr j) g) -
          genVar R (Sum.inr j) * specialDeriv R (Sum.inl 0) (oddEulerOp R n g)) := by
  have hpair : ∀ i : Fin n, genVar R (Sum.inr i) *
      (koszulSign a 1 • (specialDeriv R (Sum.inl 0) f *
        (-specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g) +
          genVar R (Sum.inr j) *
            specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g)))) =
      specialDeriv R (Sum.inl 0) f *
        (specialDeriv R (Sum.inr j)
            (genVar R (Sum.inr i) * specialDeriv R (Sum.inr i) g) -
          (if j = i then (1 : R) else 0) • specialDeriv R (Sum.inr i) g -
          genVar R (Sum.inr j) *
            (genVar R (Sum.inr i) *
              specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g))) := fun i ↦ by
    rw [(units_smul_mul _ _ _).2, ← mul_assoc, theta_mul_comm_of_mem hdt_f i,
      (units_smul_mul _ _ _).1, smul_smul, koszulSign_comm 1 a, koszulSign_mul_self, one_smul,
      mul_assoc, specialDeriv_inr_theta_mul j i (specialDeriv R (Sum.inr i) g), mul_add,
      mul_neg, ← mul_assoc (genVar R (Sum.inr i)) (genVar R (Sum.inr j)),
      Superalgebra.IsSuperCommutative.mul_comm_koszul
        (genVar_mem_grading (R := R) (m := 1) (n := n) (Sum.inr i))
        (genVar_mem_grading (R := R) (m := 1) (n := n) (Sum.inr j)),
      varParity_inr i, varParity_inr j, koszulSign_one_one, Units.neg_smul, one_smul, neg_mul,
      mul_assoc]
    congr 1; abel
  simp only [hpair, ← Finset.mul_sum, Finset.sum_sub_distrib, ← map_sum]
  have hE_dt : ∑ i : Fin n, genVar R (Sum.inr i) *
      specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g) =
      oddEulerOp R n (specialDeriv R (Sum.inl 0) g) := (oddEulerOp_apply _).symm
  have h_ite_ji : ∑ i : Fin n,
      (if j = i then (1 : R) else 0) • specialDeriv R (Sum.inr i) g =
      specialDeriv R (Sum.inr j) g := by simp
  rw [hE_dt, h_ite_ji, ← oddEulerOp_apply, oddEulerOp_specialDeriv_inl]

-- Large supercommutator expansion over Fin n
private theorem contactAction_contactVectorField_inr_of_mem {a b : ZMod 2}
    {f g : DividedPowerGrassmann R 1 n}
    (hf : f ∈ dpGrassmannGrading R 1 n a) (hg : g ∈ dpGrassmannGrading R 1 n b) (j : Fin n) :
    wittAction R (contactVectorField R n f) (contactVectorField R n g (Sum.inr j)) =
      -(koszulSign b 1 • (((2 : R) • f - oddEulerOp R n f) *
        specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) g))) +
      koszulSign (a + b) 1 • (genVar R (Sum.inr j) *
        (((2 : R) • f - oddEulerOp R n f) *
          specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) g))) -
      koszulSign (a + b) 1 • (∑ i : Fin n,
        specialDeriv R (Sum.inr i) f * specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g)) -
      koszulSign (a + b) 1 • (specialDeriv R (Sum.inr j) f * specialDeriv R (Sum.inl 0) g) -
      koszulSign b 1 • (genVar R (Sum.inr j) *
        (∑ i : Fin n, specialDeriv R (Sum.inr i) f *
          specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g))) -
      koszulSign b 1 • (specialDeriv R (Sum.inl 0) f *
        (specialDeriv R (Sum.inr j) (oddEulerOp R n g) - specialDeriv R (Sum.inr j) g)) +
      koszulSign (a + b) 1 • (genVar R (Sum.inr j) *
        (specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inl 0) g +
          specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inl 0) (oddEulerOp R n g))) := by
  have hE_f : (2 : R) • f - oddEulerOp R n f ∈ dpGrassmannGrading R 1 n a :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hf) (oddEulerOp_mem_grading hf)
  have hdt_f : specialDeriv R (Sum.inl 0) f ∈ dpGrassmannGrading R 1 n a := by
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf
  have hcomm_dt_i : ∀ {c : ZMod 2} {u : DividedPowerGrassmann R 1 n}
      (_ : u ∈ dpGrassmannGrading R 1 n c) (i : Fin n),
      specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inr i) u) =
        specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) u) := fun _ i ↦ by
    rw [specialDeriv_comp_comm, varParity_inl, varParity_inr, koszulSign_zero_left, one_smul]
  have hcomm_ij : ∀ (i : Fin n) (u : DividedPowerGrassmann R 1 n),
      specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) u) =
        -(specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inr j) u)) := fun i u ↦ by
    rw [specialDeriv_comp_comm, varParity_inr, varParity_inr, koszulSign_one_one, Units.neg_smul,
      one_smul]
  have h_inl_dt : specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inr j) g -
      genVar R (Sum.inr j) * specialDeriv R (Sum.inl 0) g) =
      specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) g) -
        genVar R (Sum.inr j) *
          specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) g) := by
    rw [map_sub, hcomm_dt_i hg j, specialDeriv_inl_theta_mul]
  have h_inr_other : ∀ i : Fin n,
      specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inr j) g -
        genVar R (Sum.inr j) * specialDeriv R (Sum.inl 0) g) =
      -specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g) -
        (if i = j then (1 : R) else 0) • specialDeriv R (Sum.inl 0) g +
        genVar R (Sum.inr j) * specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g) :=
    fun i ↦ by
      rw [map_sub, hcomm_ij i g, specialDeriv_inr_theta_mul]; abel
  rw [contactVectorField_apply_inr_of_mem hg j, map_neg, Units.smul_def, map_zsmul,
    ← Units.smul_def, wittAction_apply, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [hdef0, contactVectorField_apply_inl]
  simp_rw [contactVectorField_apply_inr_of_mem hf, neg_mul, Finset.sum_neg_distrib,
    (units_smul_mul _ _ _).1, ← sub_eq_add_neg]
  rw [h_inl_dt, mul_sub]
  have hθf : ((2 : R) • f - oddEulerOp R n f) *
      (genVar R (Sum.inr j) * specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) g)) =
      genVar R (Sum.inr j) * (koszulSign a 1 • (((2 : R) • f - oddEulerOp R n f) *
        specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) g))) := by
    rw [← mul_assoc,
      Superalgebra.IsSuperCommutative.mul_comm_koszul hE_f
        (genVar_mem_grading (R := R) (m := 1) (n := n) (Sum.inr j)),
      varParity_inr, (units_smul_mul _ _ _).1, (units_smul_mul _ _ _).2, mul_assoc]
  rw [hθf]
  have hsum_step : ∀ i : Fin n, koszulSign a 1 •
      ((specialDeriv R (Sum.inr i) f - genVar R (Sum.inr i) * specialDeriv R (Sum.inl 0) f) *
        specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inr j) g -
          genVar R (Sum.inr j) * specialDeriv R (Sum.inl 0) g)) =
      -(koszulSign a 1 • (specialDeriv R (Sum.inr i) f *
        specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g))) -
      (if i = j then (1 : R) else 0) •
        (koszulSign a 1 • (specialDeriv R (Sum.inr j) f * specialDeriv R (Sum.inl 0) g)) -
      genVar R (Sum.inr j) *
        (specialDeriv R (Sum.inr i) f *
          specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g)) +
      (if i = j then (1 : R) else 0) •
        (genVar R (Sum.inr j) * (koszulSign a 1 •
          (specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inl 0) g))) -
      genVar R (Sum.inr i) * (koszulSign a 1 • (specialDeriv R (Sum.inl 0) f *
        (-specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g) +
          genVar R (Sum.inr j) *
            specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g)))) := fun i ↦ by
    rw [h_inr_other i, sub_mul, mul_add, mul_sub, mul_add, mul_sub]
    have hdi_f : specialDeriv R (Sum.inr i) f ∈ dpGrassmannGrading R 1 n (a + 1) := by
      simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hf
    have hθ_di : specialDeriv R (Sum.inr i) f *
        (genVar R (Sum.inr j) * specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g)) =
        -(genVar R (Sum.inr j) * (koszulSign a 1 • (specialDeriv R (Sum.inr i) f *
          specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g)))) := by
      have hs : koszulSign (a + 1) 1 = -koszulSign a 1 := by
        rcases eq_zero_or_eq_one a with rfl | rfl <;> decide
      rw [← mul_assoc,
        Superalgebra.IsSuperCommutative.mul_comm_koszul hdi_f
          (genVar_mem_grading (R := R) (m := 1) (n := n) (Sum.inr j)),
        varParity_inr, hs, Units.neg_smul, neg_mul,
        (units_smul_mul (koszulSign a 1) (genVar R (Sum.inr j) * _) _).1, mul_assoc,
        (units_smul_mul (koszulSign a 1) (genVar R (Sum.inr j)) _).2]
    have hθ_dt : genVar R (Sum.inr i) * specialDeriv R (Sum.inl 0) f *
        ((if i = j then (1 : R) else 0) • specialDeriv R (Sum.inl 0) g) =
        (if i = j then (1 : R) else 0) •
          (genVar R (Sum.inr j) * (specialDeriv R (Sum.inl 0) f *
            specialDeriv R (Sum.inl 0) g)) := by
      by_cases hij : i = j
      · subst hij; simp [mul_assoc]
      · simp [hij]
    have h1_di : specialDeriv R (Sum.inr i) f *
        ((if i = j then (1 : R) else 0) • specialDeriv R (Sum.inl 0) g) =
        (if i = j then (1 : R) else 0) •
          (specialDeriv R (Sum.inr j) f * specialDeriv R (Sum.inl 0) g) := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hstep_alg : ∀ (x1 x2 x3 x4 x5 x6 : DividedPowerGrassmann R 1 n),
        (x1 - x2 + -x3 - (-x4 - x5 + x6)) = (x1 - x2 - x3 + x5 - (-x4 + x6)) :=
      fun _ _ _ _ _ _ ↦ by abel
    rw [hθ_di, hθ_dt, h1_di, mul_neg, mul_add, mul_neg]
    rw [smul_sub, smul_add, smul_sub, smul_add, smul_sub, smul_neg, smul_neg, smul_neg]
    rw [units_smul_comm_smul (koszulSign a 1), units_smul_comm_smul (koszulSign a 1)]
    rw [(units_smul_mul (koszulSign a 1) (genVar R (Sum.inr j)) _).2,
      smul_smul, koszulSign_mul_self, one_smul]
    rw [(units_smul_mul (koszulSign a 1) (genVar R (Sum.inr j)) _).2,
      (units_smul_mul (koszulSign a 1) (genVar R (Sum.inr i)) _).2]
    rw [mul_add, smul_add, mul_neg, mul_neg, smul_neg, mul_assoc, mul_assoc]
    exact hstep_alg _ _ _ _ _ _
  simp only [hsum_step, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h_ite : ∀ (x : DividedPowerGrassmann R 1 n),
      ∑ i : Fin n, (if i = j then (1 : R) else 0) • x = x := fun x ↦ by simp
  rw [h_ite _, h_ite _, contactAction_inr_tail_sum hdt_f j]
  have hsign_ab : koszulSign b 1 * koszulSign 1 a = koszulSign (a + b) 1 := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hsign_ab' : koszulSign b 1 * koszulSign a 1 = koszulSign (a + b) 1 := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hθj_dt : specialDeriv R (Sum.inl 0) f *
      (genVar R (Sum.inr j) * specialDeriv R (Sum.inl 0) (oddEulerOp R n g)) =
      koszulSign 1 a • (genVar R (Sum.inr j) *
        (specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inl 0) (oddEulerOp R n g))) := by
    symm
    rw [← mul_assoc (genVar R (Sum.inr j)), theta_mul_comm_of_mem hdt_f j,
      (units_smul_mul _ _ _).1, smul_smul, koszulSign_mul_self, one_smul, mul_assoc]
  have hsum_neg_sign : koszulSign b 1 • ∑ x : Fin n,
      -(koszulSign a 1 • (specialDeriv R (Sum.inr x) f *
        specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr x) g))) =
      -(koszulSign (a + b) 1 • ∑ x : Fin n,
        specialDeriv R (Sum.inr x) f *
          specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr x) g)) := by
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum, smul_neg, smul_smul, hsign_ab']
  simp only [mul_sub, mul_add, hθj_dt, hsum_neg_sign,
    (units_smul_mul (koszulSign a 1) (genVar R (Sum.inr j)) _).2,
    ← Finset.mul_sum, smul_add, smul_sub, smul_smul, hsign_ab, hsign_ab']
  abel

private theorem wittBracket_contactVectorField_inl_of_mem {a b : ZMod 2}
    {f g : DividedPowerGrassmann R 1 n}
    (hf : f ∈ dpGrassmannGrading R 1 n a) (hg : g ∈ dpGrassmannGrading R 1 n b) :
    wittBracket R (contactVectorField R n f) (contactVectorField R n g) (Sum.inl 0) =
      contactVectorField R n (contactBracket R n f g) (Sum.inl 0) := by
  have hKf := contactVectorField_mem_wittGrading hf
  have hKg := contactVectorField_mem_wittGrading hg
  have hact : ∀ {c : ZMod 2} {u : DividedPowerGrassmann R 1 n}
      (_ : u ∈ dpGrassmannGrading R 1 n c) (v : DividedPowerGrassmann R 1 n),
      wittAction R (contactVectorField R n u) v =
        ((2 : R) • u - oddEulerOp R n u) * specialDeriv R (Sum.inl 0) v -
          ∑ i : Fin n, koszulSign c 1 •
            ((specialDeriv R (Sum.inr i) u - genVar R (Sum.inr i) * specialDeriv R (Sum.inl 0) u) *
              specialDeriv R (Sum.inr i) v) := fun hu v ↦ by
    rw [wittAction_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
    have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
    rw [hdef0, contactVectorField_apply_inl]
    simp_rw [contactVectorField_apply_inr_of_mem hu, neg_mul, Finset.sum_neg_distrib,
      (units_smul_mul _ _ _).1, sub_eq_add_neg]
  rw [wittBracket_apply_of_mem hKf hKg (Sum.inl 0), contactVectorField_apply_inl,
    contactVectorField_apply_inl, contactVectorField_apply_inl, hact hf, hact hg,
    contactBracket_apply_of_mem hf g]
  have hE_prod : ∀ u v : DividedPowerGrassmann R 1 n,
      (2 : R) • (u * v) - oddEulerOp R n (u * v) =
        ((2 : R) • u - oddEulerOp R n u) * v - u * oddEulerOp R n v := fun u v ↦ by
    rw [oddEulerOp_mul, sub_mul, smul_mul_assoc]; abel
  have hE_prod_alt : ∀ u v : DividedPowerGrassmann R 1 n,
      (2 : R) • (u * v) - oddEulerOp R n (u * v) =
        (((2 : R) • u - oddEulerOp R n u) - u) * v +
          u * (((2 : R) • v - oddEulerOp R n v) - v) := fun u v ↦ by
    rw [oddEulerOp_mul, sub_mul, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm,
      two_smul]; abel
  have hE_bracket : oddEulerOp R n
      (((2 : R) • f - oddEulerOp R n f) * specialDeriv R (Sum.inl 0) g -
        specialDeriv R (Sum.inl 0) f * ((2 : R) • g - oddEulerOp R n g) -
        ∑ i : Fin n, koszulSign a 1 •
          (specialDeriv R (Sum.inr i) f * specialDeriv R (Sum.inr i) g)) =
      oddEulerOp R n (((2 : R) • f - oddEulerOp R n f) * specialDeriv R (Sum.inl 0) g) -
        oddEulerOp R n (specialDeriv R (Sum.inl 0) f * ((2 : R) • g - oddEulerOp R n g)) -
        oddEulerOp R n (∑ i : Fin n, koszulSign a 1 •
          (specialDeriv R (Sum.inr i) f * specialDeriv R (Sum.inr i) g)) := by
    rw [map_sub, map_sub]
  rw [hE_bracket, smul_sub (2 : R), smul_sub (2 : R),
    sub_sub_sub_comm (_ - _) (_ : DividedPowerGrassmann R 1 n)
      (_ - _) (_ : DividedPowerGrassmann R 1 n),
    sub_sub_sub_comm ((2 : R) • _) ((2 : R) • _) (oddEulerOp R n _) (oddEulerOp R n _),
    hE_prod, hE_prod]
  have hdtf : specialDeriv R (Sum.inl 0) ((2 : R) • f - oddEulerOp R n f) =
      (2 : R) • specialDeriv R (Sum.inl 0) f -
        oddEulerOp R n (specialDeriv R (Sum.inl 0) f) := by
    rw [map_sub, map_smul, oddEulerOp_specialDeriv_inl]
  have hdtg : specialDeriv R (Sum.inl 0) ((2 : R) • g - oddEulerOp R n g) =
      (2 : R) • specialDeriv R (Sum.inl 0) g -
        oddEulerOp R n (specialDeriv R (Sum.inl 0) g) := by
    rw [map_sub, map_smul, oddEulerOp_specialDeriv_inl]
  rw [hdtf, hdtg]
  have hsum1 : ∑ i : Fin n, koszulSign a 1 •
      ((specialDeriv R (Sum.inr i) f - genVar R (Sum.inr i) * specialDeriv R (Sum.inl 0) f) *
        specialDeriv R (Sum.inr i) ((2 : R) • g - oddEulerOp R n g)) =
      (∑ i : Fin n, koszulSign a 1 •
        (specialDeriv R (Sum.inr i) f *
          (((2 : R) • specialDeriv R (Sum.inr i) g -
            oddEulerOp R n (specialDeriv R (Sum.inr i) g)) -
            specialDeriv R (Sum.inr i) g))) -
      specialDeriv R (Sum.inl 0) f *
        oddEulerOp R n ((2 : R) • g - oddEulerOp R n g) := by
    simp_rw [specialDeriv_inr_two_sub_oddEulerOp, sub_mul, smul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    have hcomm_dt : ∀ i : Fin n, koszulSign a 1 •
        (genVar R (Sum.inr i) * specialDeriv R (Sum.inl 0) f *
          (((2 : R) • specialDeriv R (Sum.inr i) g -
            oddEulerOp R n (specialDeriv R (Sum.inr i) g)) -
            specialDeriv R (Sum.inr i) g)) =
        specialDeriv R (Sum.inl 0) f * (genVar R (Sum.inr i) *
          (((2 : R) • specialDeriv R (Sum.inr i) g -
            oddEulerOp R n (specialDeriv R (Sum.inr i) g)) -
            specialDeriv R (Sum.inr i) g)) := fun i ↦ by
      have hdt_mem : specialDeriv R (Sum.inl 0) f ∈ dpGrassmannGrading R 1 n a := by
        simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf
      rw [theta_mul_comm_of_mem hdt_mem i, (units_smul_mul _ _ _).1,
        smul_smul, koszulSign_comm, koszulSign_mul_self, one_smul, mul_assoc]
    simp_rw [hcomm_dt, ← Finset.mul_sum, sum_theta_mul_two_sub_oddEulerOp]
    simp only [← oddEulerOp_apply, map_sub, map_smul]
  have hsum2 : koszulSign a b • ∑ i : Fin n, koszulSign b 1 •
      ((specialDeriv R (Sum.inr i) g - genVar R (Sum.inr i) * specialDeriv R (Sum.inl 0) g) *
        specialDeriv R (Sum.inr i) ((2 : R) • f - oddEulerOp R n f)) =
      -(∑ i : Fin n, koszulSign a 1 •
        ((((2 : R) • specialDeriv R (Sum.inr i) f -
          oddEulerOp R n (specialDeriv R (Sum.inr i) f)) -
          specialDeriv R (Sum.inr i) f) *
          specialDeriv R (Sum.inr i) g)) -
      koszulSign a b • (specialDeriv R (Sum.inl 0) g *
        oddEulerOp R n ((2 : R) • f - oddEulerOp R n f)) := by
    simp_rw [specialDeriv_inr_two_sub_oddEulerOp, sub_mul, smul_sub]
    rw [Finset.sum_sub_distrib, smul_sub]
    congr 1
    · rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdi_f : (((2 : R) • specialDeriv R (Sum.inr i) f -
          oddEulerOp R n (specialDeriv R (Sum.inr i) f)) -
          specialDeriv R (Sum.inr i) f) ∈ dpGrassmannGrading R 1 n (a + 1) := by
        have h1 : specialDeriv R (Sum.inr i) f ∈ dpGrassmannGrading R 1 n (a + 1) := by
          simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hf
        exact Submodule.sub_mem _
          (Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (oddEulerOp_mem_grading h1)) h1
      have hdi_g : specialDeriv R (Sum.inr i) g ∈ dpGrassmannGrading R 1 n (b + 1) := by
        simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hg
      rw [Superalgebra.IsSuperCommutative.mul_comm_koszul hdi_g hdi_f,
        smul_smul, smul_smul]
      have hsign : koszulSign a b * koszulSign b 1 * koszulSign (b + 1) (a + 1) =
          -koszulSign a 1 := by
        rcases eq_zero_or_eq_one a with rfl | rfl <;>
          rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
      rw [hsign, Units.neg_smul]
      congr 1; rw [sub_mul, sub_mul, smul_sub, smul_sub]
    · have hcomm_dt : ∀ i : Fin n, koszulSign b 1 •
          (genVar R (Sum.inr i) * specialDeriv R (Sum.inl 0) g *
            (((2 : R) • specialDeriv R (Sum.inr i) f -
              oddEulerOp R n (specialDeriv R (Sum.inr i) f)) -
              specialDeriv R (Sum.inr i) f)) =
          specialDeriv R (Sum.inl 0) g * (genVar R (Sum.inr i) *
            (((2 : R) • specialDeriv R (Sum.inr i) f -
              oddEulerOp R n (specialDeriv R (Sum.inr i) f)) -
              specialDeriv R (Sum.inr i) f)) := fun i ↦ by
        have hdt_mem : specialDeriv R (Sum.inl 0) g ∈ dpGrassmannGrading R 1 n b := by
          simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hg
        rw [theta_mul_comm_of_mem hdt_mem i, (units_smul_mul _ _ _).1,
          smul_smul, koszulSign_comm, koszulSign_mul_self, one_smul, mul_assoc]
      simp_rw [hcomm_dt, ← Finset.mul_sum, sum_theta_mul_two_sub_oddEulerOp]
      simp only [← oddEulerOp_apply, map_sub, map_smul]
  have hcomm_dt_E : koszulSign a b • (specialDeriv R (Sum.inl 0) g *
      oddEulerOp R n ((2 : R) • f - oddEulerOp R n f)) =
      oddEulerOp R n ((2 : R) • f - oddEulerOp R n f) * specialDeriv R (Sum.inl 0) g := by
    have hdt_g : specialDeriv R (Sum.inl 0) g ∈ dpGrassmannGrading R 1 n b := by
      simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hg
    have hEf : oddEulerOp R n ((2 : R) • f - oddEulerOp R n f) ∈
        dpGrassmannGrading R 1 n a :=
      oddEulerOp_mem_grading (Submodule.sub_mem _ (Submodule.smul_mem _ _ hf)
        (oddEulerOp_mem_grading hf))
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul hdt_g hEf, smul_smul, koszulSign_comm,
      koszulSign_mul_self, one_smul]
  have hsum3 : (2 : R) • ∑ i : Fin n, koszulSign a 1 •
      (specialDeriv R (Sum.inr i) f * specialDeriv R (Sum.inr i) g) -
      oddEulerOp R n (∑ i : Fin n, koszulSign a 1 •
        (specialDeriv R (Sum.inr i) f * specialDeriv R (Sum.inr i) g)) =
      (∑ i : Fin n, koszulSign a 1 •
        ((((2 : R) • specialDeriv R (Sum.inr i) f -
          oddEulerOp R n (specialDeriv R (Sum.inr i) f)) -
          specialDeriv R (Sum.inr i) f) *
          specialDeriv R (Sum.inr i) g)) +
      (∑ i : Fin n, koszulSign a 1 •
        (specialDeriv R (Sum.inr i) f *
          (((2 : R) • specialDeriv R (Sum.inr i) g -
            oddEulerOp R n (specialDeriv R (Sum.inr i) g)) -
            specialDeriv R (Sum.inr i) g))) := by
    rw [Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul_of_tower, smul_comm (2 : R), ← smul_sub, hE_prod_alt, smul_add]
  have hcomm_prod : koszulSign a b •
      (((2 : R) • g - oddEulerOp R n g) *
        ((2 : R) • specialDeriv R (Sum.inl 0) f -
          oddEulerOp R n (specialDeriv R (Sum.inl 0) f))) =
      ((2 : R) • specialDeriv R (Sum.inl 0) f -
        oddEulerOp R n (specialDeriv R (Sum.inl 0) f)) *
        ((2 : R) • g - oddEulerOp R n g) := by
    have h1 : (2 : R) • g - oddEulerOp R n g ∈ dpGrassmannGrading R 1 n b :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hg) (oddEulerOp_mem_grading hg)
    have hdt : specialDeriv R (Sum.inl 0) f ∈ dpGrassmannGrading R 1 n a := by
      simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf
    have h2 : (2 : R) • specialDeriv R (Sum.inl 0) f -
        oddEulerOp R n (specialDeriv R (Sum.inl 0) f) ∈ dpGrassmannGrading R 1 n a :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hdt) (oddEulerOp_mem_grading hdt)
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul h1 h2, smul_smul, koszulSign_comm,
      koszulSign_mul_self, one_smul]
  rw [hsum1, smul_sub (koszulSign a b), hsum2, hcomm_dt_E, hcomm_prod, hsum3]
  simp only [mul_sub, sub_mul, two_smul, add_mul, mul_add]
  abel

private theorem wittBracket_contactVectorField_inr_part1 (a b : ZMod 2)
    (f g : DividedPowerGrassmann R 1 n) (j : Fin n) :
    -(koszulSign b 1 • (((2 : R) • f - oddEulerOp R n f) *
      specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) g))) +
    -(koszulSign (a + b) 1 • (∑ i : Fin n,
      specialDeriv R (Sum.inr i) f * specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g))) +
    -(koszulSign (a + b) 1 • (specialDeriv R (Sum.inr j) f * specialDeriv R (Sum.inl 0) g)) +
    -(koszulSign b 1 • (specialDeriv R (Sum.inl 0) f *
      (specialDeriv R (Sum.inr j) (oddEulerOp R n g) - specialDeriv R (Sum.inr j) g))) +
    (koszulSign (a + b) 1 •
      (specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) f) *
        ((2 : R) • g - oddEulerOp R n g)) +
      koszulSign b 1 • (∑ i : Fin n,
        specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) f) *
          specialDeriv R (Sum.inr i) g) +
      koszulSign b 1 • (specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inr j) g) +
      koszulSign (a + b) 1 •
        ((specialDeriv R (Sum.inr j) (oddEulerOp R n f) - specialDeriv R (Sum.inr j) f) *
          specialDeriv R (Sum.inl 0) g)) =
    -(koszulSign (a + b) 1 •
      (((2 : R) • specialDeriv R (Sum.inr j) f -
          specialDeriv R (Sum.inr j) (oddEulerOp R n f)) *
        specialDeriv R (Sum.inl 0) g +
      koszulSign 1 a • (((2 : R) • f - oddEulerOp R n f) *
        specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) g)) +
      -(specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) f) *
          ((2 : R) • g - oddEulerOp R n g) +
        koszulSign 1 a • (specialDeriv R (Sum.inl 0) f *
          ((2 : R) • specialDeriv R (Sum.inr j) g -
            specialDeriv R (Sum.inr j) (oddEulerOp R n g)))) +
      -(∑ i : Fin n, koszulSign a 1 •
        (specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) f) *
            specialDeriv R (Sum.inr i) g +
          koszulSign 1 (a + 1) • (specialDeriv R (Sum.inr i) f *
            specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g)))))) := by
  have hs1 : koszulSign (a + b) 1 * koszulSign 1 a = koszulSign b 1 := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hs2 : koszulSign (a + b) 1 * (koszulSign a 1 * koszulSign 1 (a + 1)) =
      -(koszulSign (a + b) 1) := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hs3 : koszulSign (a + b) 1 * koszulSign a 1 = koszulSign b 1 := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hx_alg : ∀ {M : Type u_1} [Ring M] (u v w : M),
      -(u * w) + (v - u) * w = -(((2 : ℤ) • u - v) * w) := by
    intro M _ u v w
    rw [sub_mul, sub_mul, two_zsmul, add_mul]
    abel
  have hy_alg : ∀ {M : Type u_1} [Ring M] (u v w : M),
      -(w * (v - u)) + w * u = w * ((2 : ℤ) • u - v) := by
    intro M _ u v w
    rw [mul_sub, mul_sub, two_zsmul, mul_add]
    abel
  have hperm8 : ∀ {M : Type u_1} [AddCommMonoid M] (a1 a2 a3 a4 b1 b2 b3 b4 : M),
      a1 + a2 + a3 + a4 + (b1 + b2 + b3 + b4) = (a3 + b4) + (a4 + b3) + (a1 + a2 + b1 + b2) := by
    intros; ac_rfl
  have hrhs_expand_alg : ∀ {M : Type u_1} [AddCommGroup M] (x1 x2 x3 x4 x5 x6 : M),
      -(x1 + x2 + -(x3 + x4) + -(x5 + -x6)) =
        -x1 + -x2 + x3 + x4 + (x5 + -x6) := by
    intros; abel
  have hpair1 :
      -(koszulSign (a + b) 1 • (specialDeriv R (Sum.inr j) f * specialDeriv R (Sum.inl 0) g)) +
      koszulSign (a + b) 1 •
        ((specialDeriv R (Sum.inr j) (oddEulerOp R n f) - specialDeriv R (Sum.inr j) f) *
          specialDeriv R (Sum.inl 0) g) =
      -(koszulSign (a + b) 1 •
        (((2 : R) • specialDeriv R (Sum.inr j) f -
            specialDeriv R (Sum.inr j) (oddEulerOp R n f)) *
          specialDeriv R (Sum.inl 0) g)) := by
    have hx :
        -(specialDeriv R (Sum.inr j) f * specialDeriv R (Sum.inl 0) g) +
        (specialDeriv R (Sum.inr j) (oddEulerOp R n f) - specialDeriv R (Sum.inr j) f) *
          specialDeriv R (Sum.inl 0) g =
        -(((2 : R) • specialDeriv R (Sum.inr j) f -
            specialDeriv R (Sum.inr j) (oddEulerOp R n f)) *
          specialDeriv R (Sum.inl 0) g) := by
      rw [two_smul, ← two_zsmul]
      exact hx_alg _ _ _
    rw [← smul_neg, ← smul_add, hx, smul_neg]
  have hpair2 :
      -(koszulSign b 1 • (specialDeriv R (Sum.inl 0) f *
        (specialDeriv R (Sum.inr j) (oddEulerOp R n g) - specialDeriv R (Sum.inr j) g))) +
      koszulSign b 1 • (specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inr j) g) =
      koszulSign b 1 • (specialDeriv R (Sum.inl 0) f *
        ((2 : R) • specialDeriv R (Sum.inr j) g -
          specialDeriv R (Sum.inr j) (oddEulerOp R n g))) := by
    have hy :
        -(specialDeriv R (Sum.inl 0) f *
          (specialDeriv R (Sum.inr j) (oddEulerOp R n g) - specialDeriv R (Sum.inr j) g)) +
        specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inr j) g =
        specialDeriv R (Sum.inl 0) f *
          ((2 : R) • specialDeriv R (Sum.inr j) g -
            specialDeriv R (Sum.inr j) (oddEulerOp R n g)) := by
      rw [two_smul, ← two_zsmul]
      exact hy_alg _ _ _
    rw [← smul_neg, ← smul_add, hy]
  have hrhs_expand :
      -(koszulSign (a + b) 1 •
        (((2 : R) • specialDeriv R (Sum.inr j) f -
            specialDeriv R (Sum.inr j) (oddEulerOp R n f)) *
          specialDeriv R (Sum.inl 0) g +
        koszulSign 1 a • (((2 : R) • f - oddEulerOp R n f) *
          specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) g)) +
        -(specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) f) *
            ((2 : R) • g - oddEulerOp R n g) +
          koszulSign 1 a • (specialDeriv R (Sum.inl 0) f *
            ((2 : R) • specialDeriv R (Sum.inr j) g -
              specialDeriv R (Sum.inr j) (oddEulerOp R n g)))) +
        -(∑ i : Fin n, koszulSign a 1 •
          (specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) f) *
              specialDeriv R (Sum.inr i) g +
            koszulSign 1 (a + 1) • (specialDeriv R (Sum.inr i) f *
              specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g)))))) =
      -(koszulSign (a + b) 1 •
          (((2 : R) • specialDeriv R (Sum.inr j) f -
              specialDeriv R (Sum.inr j) (oddEulerOp R n f)) *
            specialDeriv R (Sum.inl 0) g)) +
        -(koszulSign b 1 • (((2 : R) • f - oddEulerOp R n f) *
          specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) g))) +
        koszulSign (a + b) 1 •
          (specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) f) *
            ((2 : R) • g - oddEulerOp R n g)) +
        koszulSign b 1 • (specialDeriv R (Sum.inl 0) f *
          ((2 : R) • specialDeriv R (Sum.inr j) g -
            specialDeriv R (Sum.inr j) (oddEulerOp R n g))) +
        (koszulSign b 1 • (∑ i : Fin n,
          specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) f) *
            specialDeriv R (Sum.inr i) g) +
        -(koszulSign (a + b) 1 • (∑ i : Fin n,
          specialDeriv R (Sum.inr i) f *
            specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g)))) := by
    have hsum_inner :
        koszulSign (a + b) 1 • (∑ i : Fin n, koszulSign a 1 •
          (specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) f) *
              specialDeriv R (Sum.inr i) g +
            koszulSign 1 (a + 1) • (specialDeriv R (Sum.inr i) f *
              specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g)))) =
        koszulSign b 1 • (∑ i : Fin n,
          specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) f) *
            specialDeriv R (Sum.inr i) g) +
        -(koszulSign (a + b) 1 • (∑ i : Fin n,
          specialDeriv R (Sum.inr i) f *
            specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g))) := by
      rw [Finset.smul_sum]
      simp_rw [smul_add, smul_smul, hs3, hs2, Units.neg_smul]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.smul_sum, Finset.smul_sum]
    rw [smul_add, smul_add, smul_add, smul_neg, smul_neg, smul_add,
      smul_smul, hs1, smul_smul, hs1, hsum_inner]
    exact hrhs_expand_alg _ _ _ _ _ _
  rw [hrhs_expand, hperm8, hpair1, hpair2]
  ac_rfl

private theorem wittBracket_contactVectorField_inr_part2 (a b : ZMod 2)
    (f g : DividedPowerGrassmann R 1 n) (j : Fin n) :
    koszulSign (a + b) 1 • (genVar R (Sum.inr j) *
      (((2 : R) • f - oddEulerOp R n f) *
        specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) g))) +
    -(koszulSign b 1 • (genVar R (Sum.inr j) *
      (∑ i : Fin n, specialDeriv R (Sum.inr i) f *
        specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g)))) +
    koszulSign (a + b) 1 • (genVar R (Sum.inr j) *
      (specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inl 0) g +
        specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inl 0) (oddEulerOp R n g))) +
    (-(koszulSign (a + b) 1 • (genVar R (Sum.inr j) *
        (specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) f) *
          ((2 : R) • g - oddEulerOp R n g)))) +
      -(koszulSign b 1 • (genVar R (Sum.inr j) *
        (∑ i : Fin n, specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) f) *
          specialDeriv R (Sum.inr i) g))) +
      -(koszulSign (a + b) 1 • (genVar R (Sum.inr j) *
        (specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inl 0) g +
          specialDeriv R (Sum.inl 0) (oddEulerOp R n f) * specialDeriv R (Sum.inl 0) g)))) =
    koszulSign (a + b) 1 • (genVar R (Sum.inr j) *
      (((2 : R) • specialDeriv R (Sum.inl 0) f -
          specialDeriv R (Sum.inl 0) (oddEulerOp R n f)) *
        specialDeriv R (Sum.inl 0) g +
      ((2 : R) • f - oddEulerOp R n f) *
        specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) g) +
      -(specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) f) *
          ((2 : R) • g - oddEulerOp R n g) +
        specialDeriv R (Sum.inl 0) f *
          ((2 : R) • specialDeriv R (Sum.inl 0) g -
            specialDeriv R (Sum.inl 0) (oddEulerOp R n g))) +
      -(∑ i : Fin n, koszulSign a 1 •
        (specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) f) *
            specialDeriv R (Sum.inr i) g +
          specialDeriv R (Sum.inr i) f *
            specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g))))) := by
  have hs3 : koszulSign (a + b) 1 * koszulSign a 1 = koszulSign b 1 := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hrhs_sum :
      koszulSign (a + b) 1 • (genVar R (Sum.inr j) *
        -(∑ i : Fin n, koszulSign a 1 •
          (specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) f) *
              specialDeriv R (Sum.inr i) g +
            specialDeriv R (Sum.inr i) f *
              specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g)))) =
      -(koszulSign b 1 • (genVar R (Sum.inr j) *
        (∑ i : Fin n, specialDeriv R (Sum.inr i) f *
          specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g)))) +
      -(koszulSign b 1 • (genVar R (Sum.inr j) *
        (∑ i : Fin n, specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) f) *
          specialDeriv R (Sum.inr i) g))) := by
    have hcomm_sum :
        (∑ i : Fin n,
          (specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) f) *
              specialDeriv R (Sum.inr i) g +
            specialDeriv R (Sum.inr i) f *
              specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g))) =
        (∑ i : Fin n, specialDeriv R (Sum.inr i) f *
            specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g)) +
          ∑ i : Fin n, specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) f) *
            specialDeriv R (Sum.inr i) g := by
      rw [Finset.sum_add_distrib, add_comm]
    rw [← Finset.smul_sum, hcomm_sum, mul_neg, (units_smul_mul _ _ _).2, smul_neg,
      smul_smul, hs3, mul_add, smul_add, neg_add]
  have h4 :
      ((2 : R) • f - oddEulerOp R n f) *
          specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) g) +
        (specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inl 0) g +
          specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inl 0) (oddEulerOp R n g)) +
        (-(specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) f) *
            ((2 : R) • g - oddEulerOp R n g)) +
          -(specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inl 0) g +
            specialDeriv R (Sum.inl 0) (oddEulerOp R n f) * specialDeriv R (Sum.inl 0) g)) =
      ((2 : R) • specialDeriv R (Sum.inl 0) f -
          specialDeriv R (Sum.inl 0) (oddEulerOp R n f)) *
        specialDeriv R (Sum.inl 0) g +
      ((2 : R) • f - oddEulerOp R n f) *
        specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) g) +
      -(specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) f) *
          ((2 : R) • g - oddEulerOp R n g) +
        specialDeriv R (Sum.inl 0) f *
          ((2 : R) • specialDeriv R (Sum.inl 0) g -
            specialDeriv R (Sum.inl 0) (oddEulerOp R n g))) := by
    simp only [sub_mul, mul_sub, two_smul, add_mul, mul_add, neg_add, neg_sub]
    abel
  have h4_wrap := congrArg
    (fun (x : DividedPowerGrassmann R 1 n) ↦ koszulSign (a + b) 1 • (genVar R (Sum.inr j) * x)) h4
  simp only [mul_add, mul_neg, smul_add, smul_neg, neg_add] at h4_wrap ⊢
  have hperm8 : ∀ {M : Type u_1} [AddCommMonoid M] (x1 y1 x2 x3 x4 y2 x5 x6 : M),
      (x1 + y1 + (x2 + x3)) + (x4 + y2 + (x5 + x6)) =
        (x1 + (x2 + x3) + (x4 + (x5 + x6))) + (y1 + y2) := by
    intros; ac_rfl
  rw [hperm8 (M := DividedPowerGrassmann R 1 n), h4_wrap, ← hrhs_sum, ← smul_add, ← mul_add]
  simp only [mul_neg, smul_neg, smul_add]

-- High-degree multilinear expansion over Fin n
private theorem wittBracket_contactVectorField_inr_of_mem {a b : ZMod 2}
    {f g : DividedPowerGrassmann R 1 n}
    (hf : f ∈ dpGrassmannGrading R 1 n a) (hg : g ∈ dpGrassmannGrading R 1 n b) (j : Fin n) :
    wittBracket R (contactVectorField R n f) (contactVectorField R n g) (Sum.inr j) =
      contactVectorField R n (contactBracket R n f g) (Sum.inr j) := by
  have hKf := contactVectorField_mem_wittGrading hf
  have hKg := contactVectorField_mem_wittGrading hg
  have hfg := contactBracket_mem_grading hf hg
  rw [wittBracket_apply_of_mem hKf hKg (Sum.inr j),
    contactVectorField_apply_inr_of_mem hfg j,
    contactAction_contactVectorField_inr_of_mem hf hg j,
    contactAction_contactVectorField_inr_of_mem hg hf j, contactBracket_apply_of_mem hf g]
  have hE_f : (2 : R) • f - oddEulerOp R n f ∈ dpGrassmannGrading R 1 n a :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hf) (oddEulerOp_mem_grading hf)
  have hE_g : (2 : R) • g - oddEulerOp R n g ∈ dpGrassmannGrading R 1 n b :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hg) (oddEulerOp_mem_grading hg)
  have hdt_f : specialDeriv R (Sum.inl 0) f ∈ dpGrassmannGrading R 1 n a := by
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf
  have hdt_g : specialDeriv R (Sum.inl 0) g ∈ dpGrassmannGrading R 1 n b := by
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hg
  have hdj_f : specialDeriv R (Sum.inr j) f ∈ dpGrassmannGrading R 1 n (a + 1) := by
    simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr j)).map_mem hf
  have hdj_g : specialDeriv R (Sum.inr j) g ∈ dpGrassmannGrading R 1 n (b + 1) := by
    simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr j)).map_mem hg
  have hcomm_dt_j : ∀ {c : ZMod 2} {u : DividedPowerGrassmann R 1 n}
      (_ : u ∈ dpGrassmannGrading R 1 n c),
      specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inr j) u) =
        specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) u) := fun _ ↦ by
    rw [specialDeriv_comp_comm, varParity_inl, varParity_inr, koszulSign_zero_left, one_smul]
  have hcomm_dt_i : ∀ {c : ZMod 2} {u : DividedPowerGrassmann R 1 n}
      (_ : u ∈ dpGrassmannGrading R 1 n c) (i : Fin n),
      specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inr i) u) =
        specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) u) := fun _ i ↦ by
    rw [specialDeriv_comp_comm, varParity_inl, varParity_inr, koszulSign_zero_left, one_smul]
  have hsw1 : koszulSign a b • (koszulSign a 1 • (((2 : R) • g - oddEulerOp R n g) *
      specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) f))) =
      koszulSign (a + b) 1 •
        (specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) f) *
          ((2 : R) • g - oddEulerOp R n g)) := by
    have h1 : specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) f) ∈
        dpGrassmannGrading R 1 n (a + 1) := by
      rw [← hcomm_dt_j hf]
      simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hdj_f
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul hE_g h1, smul_smul, smul_smul]
    congr 1; rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hsw2 : koszulSign a b • (koszulSign (b + a) 1 • (genVar R (Sum.inr j) *
      (((2 : R) • g - oddEulerOp R n g) *
        specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) f)))) =
      koszulSign (a + b) 1 • (genVar R (Sum.inr j) *
        (specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) f) *
          ((2 : R) • g - oddEulerOp R n g))) := by
    have h1 : specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) f) ∈
        dpGrassmannGrading R 1 n a := by
      simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hdt_f
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul hE_g h1, (units_smul_mul _ _ _).2,
      smul_smul, smul_smul]
    congr 1; rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hsw3 : koszulSign a b • (koszulSign (b + a) 1 • (∑ i : Fin n,
      specialDeriv R (Sum.inr i) g * specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) f))) =
      koszulSign b 1 • (∑ i : Fin n,
        specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) f) *
          specialDeriv R (Sum.inr i) g) := by
    rw [smul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : specialDeriv R (Sum.inr i) g ∈ dpGrassmannGrading R 1 n (b + 1) := by
      simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hg
    have h2 : specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) f) ∈
        dpGrassmannGrading R 1 n a := by
      have hdi : specialDeriv R (Sum.inr i) f ∈ dpGrassmannGrading R 1 n (a + 1) := by
        simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hf
      simpa [varParity_inr, show a + 1 + 1 = a by
        rcases eq_zero_or_eq_one a with rfl | rfl <;> decide] using
        (isSuperderivation_specialDeriv R (Sum.inr j)).map_mem hdi
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul h1 h2, smul_smul]
    congr 1; rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hsw4 : koszulSign a b • (koszulSign (b + a) 1 •
      (specialDeriv R (Sum.inr j) g * specialDeriv R (Sum.inl 0) f)) =
      koszulSign b 1 • (specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inr j) g) := by
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul hdj_g hdt_f, smul_smul, smul_smul]
    congr 1; rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hsw5 : koszulSign a b • (koszulSign a 1 • (genVar R (Sum.inr j) *
      (∑ i : Fin n, specialDeriv R (Sum.inr i) g *
        specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) f)))) =
      -(koszulSign b 1 • (genVar R (Sum.inr j) *
        (∑ i : Fin n, specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) f) *
          specialDeriv R (Sum.inr i) g))) := by
    rw [smul_smul, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : specialDeriv R (Sum.inr i) g ∈ dpGrassmannGrading R 1 n (b + 1) := by
      simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hg
    have h2 : specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) f) ∈
        dpGrassmannGrading R 1 n (a + 1) := by
      simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hdt_f
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul h1 h2, (units_smul_mul _ _ _).2,
      smul_smul, ← Units.neg_smul]
    congr 1; rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hsw6 : koszulSign a b • (koszulSign a 1 • (specialDeriv R (Sum.inl 0) g *
      (specialDeriv R (Sum.inr j) (oddEulerOp R n f) - specialDeriv R (Sum.inr j) f))) =
      koszulSign (a + b) 1 •
        ((specialDeriv R (Sum.inr j) (oddEulerOp R n f) - specialDeriv R (Sum.inr j) f) *
          specialDeriv R (Sum.inl 0) g) := by
    have h1 : specialDeriv R (Sum.inr j) (oddEulerOp R n f) - specialDeriv R (Sum.inr j) f ∈
        dpGrassmannGrading R 1 n (a + 1) := Submodule.sub_mem _
      (by simpa [varParity_inr] using
        (isSuperderivation_specialDeriv R (Sum.inr j)).map_mem (oddEulerOp_mem_grading hf))
      hdj_f
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul hdt_g h1, smul_smul, smul_smul]
    congr 1; rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hsw7 : koszulSign a b • (koszulSign (b + a) 1 • (genVar R (Sum.inr j) *
      (specialDeriv R (Sum.inl 0) g * specialDeriv R (Sum.inl 0) f +
        specialDeriv R (Sum.inl 0) g * specialDeriv R (Sum.inl 0) (oddEulerOp R n f)))) =
      koszulSign (a + b) 1 • (genVar R (Sum.inr j) *
        (specialDeriv R (Sum.inl 0) f * specialDeriv R (Sum.inl 0) g +
          specialDeriv R (Sum.inl 0) (oddEulerOp R n f) * specialDeriv R (Sum.inl 0) g)) := by
    have hEf_dt : specialDeriv R (Sum.inl 0) (oddEulerOp R n f) ∈
        dpGrassmannGrading R 1 n a := by
      simpa [varParity_inl] using
        (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem (oddEulerOp_mem_grading hf)
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul hdt_g hdt_f,
      Superalgebra.IsSuperCommutative.mul_comm_koszul hdt_g hEf_dt, ← smul_add,
      (units_smul_mul _ _ _).2, smul_smul, smul_smul]
    congr 1; rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hdj_B : specialDeriv R (Sum.inr j)
      (((2 : R) • f - oddEulerOp R n f) * specialDeriv R (Sum.inl 0) g -
        specialDeriv R (Sum.inl 0) f * ((2 : R) • g - oddEulerOp R n g) -
        ∑ i : Fin n, koszulSign a 1 •
          (specialDeriv R (Sum.inr i) f * specialDeriv R (Sum.inr i) g)) =
      ((2 : R) • specialDeriv R (Sum.inr j) f -
          specialDeriv R (Sum.inr j) (oddEulerOp R n f)) *
        specialDeriv R (Sum.inl 0) g +
      koszulSign 1 a • (((2 : R) • f - oddEulerOp R n f) *
        specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) g)) -
      (specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inl 0) f) *
          ((2 : R) • g - oddEulerOp R n g) +
        koszulSign 1 a • (specialDeriv R (Sum.inl 0) f *
          ((2 : R) • specialDeriv R (Sum.inr j) g -
            specialDeriv R (Sum.inr j) (oddEulerOp R n g)))) -
      ∑ i : Fin n, koszulSign a 1 •
        (specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) f) *
            specialDeriv R (Sum.inr i) g +
          koszulSign 1 (a + 1) • (specialDeriv R (Sum.inr i) f *
            specialDeriv R (Sum.inr j) (specialDeriv R (Sum.inr i) g))) := by
    have hdj_op := isSuperderivation_specialDeriv R (m := 1) (Sum.inr j)
    rw [map_sub, map_sub, hdj_op.leibniz hE_f, hdj_op.leibniz hdt_f, map_sum]
    simp only [map_sub, map_smul, varParity_inr]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdi_f : specialDeriv R (Sum.inr i) f ∈ dpGrassmannGrading R 1 n (a + 1) := by
      simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hf
    rw [LinearMap.map_smul_of_tower, hdj_op.leibniz hdi_f, varParity_inr]
  have hdt_B : specialDeriv R (Sum.inl 0)
      (((2 : R) • f - oddEulerOp R n f) * specialDeriv R (Sum.inl 0) g -
        specialDeriv R (Sum.inl 0) f * ((2 : R) • g - oddEulerOp R n g) -
        ∑ i : Fin n, koszulSign a 1 •
          (specialDeriv R (Sum.inr i) f * specialDeriv R (Sum.inr i) g)) =
      ((2 : R) • specialDeriv R (Sum.inl 0) f -
          specialDeriv R (Sum.inl 0) (oddEulerOp R n f)) *
        specialDeriv R (Sum.inl 0) g +
      ((2 : R) • f - oddEulerOp R n f) *
        specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) g) -
      (specialDeriv R (Sum.inl 0) (specialDeriv R (Sum.inl 0) f) *
          ((2 : R) • g - oddEulerOp R n g) +
        specialDeriv R (Sum.inl 0) f *
          ((2 : R) • specialDeriv R (Sum.inl 0) g -
            specialDeriv R (Sum.inl 0) (oddEulerOp R n g))) -
      ∑ i : Fin n, koszulSign a 1 •
        (specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) f) *
            specialDeriv R (Sum.inr i) g +
          specialDeriv R (Sum.inr i) f *
            specialDeriv R (Sum.inr i) (specialDeriv R (Sum.inl 0) g)) := by
    have hdt_op := isSuperderivation_specialDeriv R (n := n) (Sum.inl (0 : Fin 1))
    rw [map_sub, map_sub, hdt_op.leibniz hE_f, hdt_op.leibniz hdt_f, map_sum]
    simp only [map_sub, map_smul, varParity_inl, koszulSign_zero_left, one_smul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdi_f : specialDeriv R (Sum.inr i) f ∈ dpGrassmannGrading R 1 n (a + 1) := by
      simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr i)).map_mem hf
    rw [LinearMap.map_smul_of_tower, hdt_op.leibniz hdi_f, varParity_inl, koszulSign_zero_left,
      one_smul, hcomm_dt_i hf i, hcomm_dt_i hg i]
  rw [hdj_B, hdt_B]
  simp only [smul_add, smul_neg, sub_eq_add_neg] at *
  rw [hsw1, hsw2, hsw3, hsw4, hsw5, hsw6, hsw7]
  have hs1 : koszulSign (a + b) 1 * koszulSign 1 a = koszulSign b 1 := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have hs2 : koszulSign (a + b) 1 * (koszulSign a 1 * koszulSign 1 (a + 1)) =
      -(koszulSign (a + b) 1) := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
  have htot := congrArg₂ (· + ·)
    (wittBracket_contactVectorField_inr_part1 a b f g j)
    (wittBracket_contactVectorField_inr_part2 a b f g j)
  simp only [sub_eq_add_neg, neg_add, neg_neg, smul_add, smul_neg, Finset.smul_sum,
    smul_smul, hs1, hs2] at htot ⊢
  rw [← htot]
  abel

private theorem wittBracket_contactVectorField_of_mem {a b : ZMod 2}
    {f g : DividedPowerGrassmann R 1 n}
    (hf : f ∈ dpGrassmannGrading R 1 n a) (hg : g ∈ dpGrassmannGrading R 1 n b) :
    wittBracket R (contactVectorField R n f) (contactVectorField R n g) =
      contactVectorField R n (contactBracket R n f g) := by
  funext z; cases z with
  | inl j =>
      have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      exact wittBracket_contactVectorField_inl_of_mem hf hg
  | inr j => exact wittBracket_contactVectorField_inr_of_mem hf hg j

/-- Fundamental Lie superalgebra homomorphism `[K_f, K_g] = K_{\{f, g\}_{k.b.}}` in
`WittSuperalgebra R 1 n`. -/
theorem wittBracket_contactVectorField (f g : DividedPowerGrassmann R 1 n) :
    wittBracket R (contactVectorField R n f) (contactVectorField R n g) =
      contactVectorField R n (contactBracket R n f g) := by
  have h00 := wittBracket_contactVectorField_of_mem
    (proj_mem (dpGrassmannGrading R 1 n) 0 f) (proj_mem (dpGrassmannGrading R 1 n) 0 g)
  have h01 := wittBracket_contactVectorField_of_mem
    (proj_mem (dpGrassmannGrading R 1 n) 0 f) (proj_mem (dpGrassmannGrading R 1 n) 1 g)
  have h10 := wittBracket_contactVectorField_of_mem
    (proj_mem (dpGrassmannGrading R 1 n) 1 f) (proj_mem (dpGrassmannGrading R 1 n) 0 g)
  have h11 := wittBracket_contactVectorField_of_mem
    (proj_mem (dpGrassmannGrading R 1 n) 1 f) (proj_mem (dpGrassmannGrading R 1 n) 1 g)
  conv_lhs =>
    rw [← proj_zero_add_proj_one (dpGrassmannGrading R 1 n) f,
      ← proj_zero_add_proj_one (dpGrassmannGrading R 1 n) g]
  conv_rhs =>
    rw [← proj_zero_add_proj_one (dpGrassmannGrading R 1 n) f,
      ← proj_zero_add_proj_one (dpGrassmannGrading R 1 n) g]
  simp only [map_add, LinearMap.add_apply, h00, h01, h10, h11]

/-- Graded skew-symmetry of the contact superbracket over an additively torsion-free ring `R`. -/
theorem contactBracket_skew [IsAddTorsionFree R] {a b : ZMod 2}
    {f g : DividedPowerGrassmann R 1 n}
    (hf : f ∈ dpGrassmannGrading R 1 n a) (hg : g ∈ dpGrassmannGrading R 1 n b) :
    contactBracket R n f g = -(koszulSign a b • contactBracket R n g f) := by
  apply contactVectorField_injective
  rw [← wittBracket_contactVectorField, map_neg, Units.smul_def, map_zsmul, ← Units.smul_def,
    ← wittBracket_contactVectorField,
    wittBracket_skew (contactVectorField_mem_wittGrading hf)
      (contactVectorField_mem_wittGrading hg)]

/-- Graded Jacobi identity for the contact superbracket over an additively torsion-free ring `R`. -/
theorem contactBracket_jacobi [IsAddTorsionFree R] {a b : ZMod 2}
    {f g : DividedPowerGrassmann R 1 n} (h : DividedPowerGrassmann R 1 n)
    (hf : f ∈ dpGrassmannGrading R 1 n a) (hg : g ∈ dpGrassmannGrading R 1 n b) :
    contactBracket R n f (contactBracket R n g h) =
      contactBracket R n (contactBracket R n f g) h +
        koszulSign a b • contactBracket R n g (contactBracket R n f h) := by
  have hhom : ∀ {c : ZMod 2} {u : DividedPowerGrassmann R 1 n},
      u ∈ dpGrassmannGrading R 1 n c →
      contactBracket R n f (contactBracket R n g u) =
        contactBracket R n (contactBracket R n f g) u +
          koszulSign a b • contactBracket R n g (contactBracket R n f u) := fun {c u} hu ↦ by
    apply contactVectorField_injective
    simp only [map_add, Units.smul_def, map_zsmul, ← wittBracket_contactVectorField]
    have hKf := contactVectorField_mem_wittGrading hf
    have hKg := contactVectorField_mem_wittGrading hg
    have hKu := contactVectorField_mem_wittGrading hu
    have hcyc := congrArg (fun x ↦ koszulSign a c • x) (wittBracket_jacobi hKf hKg hKu)
    simp only [smul_add, smul_zero, smul_smul, koszulSign_mul_self, one_smul] at hcyc
    have h2 : (koszulSign a c * koszulSign b a) •
        wittBracket R (contactVectorField R n g)
          (wittBracket R (contactVectorField R n u) (contactVectorField R n f)) =
        -(koszulSign a b • wittBracket R (contactVectorField R n g)
          (wittBracket R (contactVectorField R n f) (contactVectorField R n u))) := by
      rw [wittBracket_skew hKu hKf, map_neg, smul_neg, LinearMap.map_smul_of_tower, smul_smul,
        koszulSign_comm c a, koszulSign_comm b a, mul_right_comm, koszulSign_mul_self, one_mul]
    have h3 : (koszulSign a c * koszulSign c b) •
        wittBracket R (contactVectorField R n u)
          (wittBracket R (contactVectorField R n f) (contactVectorField R n g)) =
        -wittBracket R (wittBracket R (contactVectorField R n f) (contactVectorField R n g))
          (contactVectorField R n u) := by
      rw [wittBracket_skew hKu (wittBracket_mem_grading hKf hKg), smul_neg, smul_smul,
        koszulSign_add_right, koszulSign_comm c a, ← mul_assoc, mul_right_comm (koszulSign a c),
        koszulSign_mul_self, one_mul, koszulSign_mul_self, one_smul]
    rw [h2, h3] at hcyc
    simp only [Units.smul_def] at hcyc ⊢
    exact eq_of_sub_eq_zero (by rw [← hcyc]; abel)
  conv_lhs => rw [← proj_zero_add_proj_one (dpGrassmannGrading R 1 n) h]
  conv_rhs => rw [← proj_zero_add_proj_one (dpGrassmannGrading R 1 n) h]
  simp only [map_add, smul_add, hhom (proj_mem _ 0 h), hhom (proj_mem _ 1 h)]
  abel

end ContactBracketAPI

/-- Over an additively torsion-free ring `R`, `DividedPowerGrassmann R 1 n` equipped with
`contactBracket R n` is a Lie superalgebra. -/
@[instance_reducible]
noncomputable def contactBracketLieSuperalgebra (R : Type*) [CommRing R] [IsAddTorsionFree R]
    (n : ℕ) : LieSuperalgebra R (dpGrassmannGrading R 1 n) where
  bracket := contactBracket R n
  bracket_mem_grading _ _ _ _ hf hg := contactBracket_mem_grading hf hg
  bracket_skew _ _ _ _ hf hg := contactBracket_skew hf hg
  bracket_jacobi _ _ _ _ h hf hg := contactBracket_jacobi h hf hg

/-- The contact Lie superalgebra `k(1|n) = range (contactVectorField R n) ≤ W_R(1, n)`. -/
noncomputable def contactSuperalgebra (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (WittSuperalgebra R 1 n) :=
  LinearMap.range (contactVectorField R n)

theorem mem_contactSuperalgebra_iff {R : Type*} [CommRing R] {n : ℕ}
    {E : WittSuperalgebra R 1 n} :
    E ∈ contactSuperalgebra R n ↔ ∃ f : DividedPowerGrassmann R 1 n, contactVectorField R n f = E :=
  Iff.rfl

/-- `contactSuperalgebra R n` is a `ZMod 2`-graded submodule of `WittSuperalgebra R 1 n`. -/
theorem isGradedSubmodule_contactSuperalgebra {R : Type*} [CommRing R] {n : ℕ} :
    IsGradedSubmodule (wittGrading R 1 n) (contactSuperalgebra R n) := by
  rintro d _ ⟨f, rfl⟩
  have hproj : proj (wittGrading R 1 n) d (contactVectorField R n f) =
      contactVectorField R n (proj (dpGrassmannGrading R 1 n) d f) := by
    conv_lhs => rw [← proj_zero_add_proj_one (dpGrassmannGrading R 1 n) f, map_add, map_add]
    have h0 := contactVectorField_mem_wittGrading (proj_mem (dpGrassmannGrading R 1 n) 0 f)
    have h1 := contactVectorField_mem_wittGrading (proj_mem (dpGrassmannGrading R 1 n) 1 f)
    rcases eq_zero_or_eq_one d with rfl | rfl
    · rw [proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
    · rw [proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]
  exact ⟨proj (dpGrassmannGrading R 1 n) d f, hproj.symm⟩

/-- `contactSuperalgebra R n` is closed under `wittBracket R`. -/
theorem wittBracket_mem_contactSuperalgebra {R : Type*} [CommRing R] {n : ℕ}
    {E F : WittSuperalgebra R 1 n}
    (hE : E ∈ contactSuperalgebra R n) (hF : F ∈ contactSuperalgebra R n) :
    wittBracket R E F ∈ contactSuperalgebra R n := by
  rcases hE with ⟨f, rfl⟩
  rcases hF with ⟨g, rfl⟩
  exact ⟨contactBracket R n f g, (wittBracket_contactVectorField f g).symm⟩

/-- Induced Lie superalgebra structure on `k(1|n) = contactSuperalgebra R n`. -/
@[instance_reducible]
noncomputable def contactSuperalgebraLieSuperalgebra (R : Type*) [CommRing R] (n : ℕ) :
    let _ := decompositionSubGrading (wittGrading R 1 n)
      (isGradedSubmodule_contactSuperalgebra (R := R) (n := n))
    LieSuperalgebra R (subGrading (wittGrading R 1 n) (contactSuperalgebra R n)) :=
  LieSuperalgebra.subalgebra (wittGrading R 1 n) isGradedSubmodule_contactSuperalgebra
    fun _ hE _ hF ↦ wittBracket_mem_contactSuperalgebra hE hF

end ContactSuperalgebra

end Papers.arxiv_2603_08280
end
