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

public import Papers.arxiv_2603_08280.ContactDensityModule

/-!
# Even Gordan-Rankin-Cohen Operators on Contact Weighted Densities

Formalization of the even Gordan-Rankin-Cohen bidifferential operators
$\llbracket f, g\rrbracket_{2n}$ and their $\mathfrak{osp}(1|2)$-equivariance
(`Theorem \ref{ThGRC2}`, Section 2.2) of V. Bovdi and D. Leites,
*Gordan-Rankin-Cohen operators on the spaces of weighted densities in superdimension
$1\vert 1$* (`arXiv:2603.08280v2`, 2026-04-27), proved under standard Lean axioms.

## Main declarations

- `grcBracketEven`, `IsEvenGRCCoeffs`, `grcBracketEven_apply_of_mem`,
  `grcBracketEven_apply_of_mem_zero`, `grcBracketEven_zero`, `grcBracketEven_mem_grading`,
  `grcBracketEven_nablaMinus_equivariant`, `grcBracketEven_nablaPlus_equivariant`.
-/

public section

namespace Papers.arxiv_2603_08280

/-! ### Even Gordan-Rankin-Cohen Operators (`Theorem \ref{ThGRC2}`) -/

section GRCEvenBrackets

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

private lemma specialDeriv_inl_pow_mem_grading {R : Type*} [CommRing R] {a : ZMod 2}
    {f : DividedPowerGrassmann R 1 1} (hf : f ∈ dpGrassmannGrading R 1 1 a) (k : ℕ) :
    (specialDeriv R (Sum.inl 0) ^ k) f ∈ dpGrassmannGrading R 1 1 a := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem ih

/-- Even Gordan-Rankin-Cohen bidifferential operator `⟦f, g⟧_{2n}`:
on homogeneous `f ∈ Λ_a`, `⟦f, g⟧_{2n}` is
`∑_{i=0}^n (c_i / (i!(n-i)!)) f^{(i)} g^{(n-i)} -`
`∑_{i=0}^{n-1} (e_i / (i!(n-1-i)!)) (-1)^a D_θ(f^{(i)}) D_θ(g^{(n-1-i)})`. -/
@[expose]
noncomputable def grcBracketEven (R : Type*) [Field R] [CharZero R] (n : ℕ) (c e : ℕ → R) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1 :=
  let facUnit (a b : ℕ) : R :=
    (Units.mk0 ((Nat.factorial a * Nat.factorial b : ℕ) : R)
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
        (Nat.factorial_ne_zero _))) : R)
  LinearMap.mk₂ R
    (fun f g ↦
      (∑ i ∈ Finset.range (n + 1),
        (c i / facUnit i (n - i)) •
          (((specialDeriv R (Sum.inl 0) ^ i) f) *
            ((specialDeriv R (Sum.inl 0) ^ (n - i)) g))) -
      (∑ i ∈ Finset.range n,
        (e i / facUnit i (n - 1 - i)) •
          (dThetaOp R ((specialDeriv R (Sum.inl 0) ^ i)
              (proj (dpGrassmannGrading R 1 1) 0 f)) *
              dThetaOp R ((specialDeriv R (Sum.inl 0) ^ (n - 1 - i)) g) +
            koszulSign 1 1 •
              (dThetaOp R ((specialDeriv R (Sum.inl 0) ^ i)
                  (proj (dpGrassmannGrading R 1 1) 1 f)) *
                dThetaOp R ((specialDeriv R (Sum.inl 0) ^ (n - 1 - i)) g)))))
    (fun f₁ f₂ g ↦ by
      simp only [map_add, add_mul, smul_add, Finset.sum_add_distrib]
      abel)
    (fun r f g ↦ by
      simp only [map_smul, smul_mul_assoc, smul_add, smul_sub, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · rw [smul_comm r]
      · rw [smul_comm r (e i / _), units_smul_comm_smul, smul_comm r (e i / _)])
    (fun f g₁ g₂ ↦ by
      simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib]
      abel)
    (fun r f g ↦ by
      simp only [map_smul, mul_smul_comm, smul_add, smul_sub, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · rw [smul_comm r]
      · rw [smul_comm r (e i / _), units_smul_comm_smul, smul_comm r (e i / _)])

/-- Even-case recurrence conditions on `(c, e)` for GRC-operators
`F_{w₁} ⊗ F_{w₂} → F_{w₁ + w₂ + 2n}` (corresponding to weights `μ₁ = -w₁, μ₂ = -w₂`). -/
@[expose] def IsEvenGRCCoeffs {R : Type*} [CommRing R] (w₁ w₂ : R) (n : ℕ) (c e : ℕ → R) : Prop :=
  (∀ i < n, c i = -(w₁ + (i : R)) * e i) ∧
  (∀ i < n, c (i + 1) = (w₂ + ((n - 1 - i : ℕ) : R)) * e i)

section GRCEvenBracketAPI
variable {R : Type*} [Field R]

/-- Explicit formula for `grcBracketEven` on homogeneous `f ∈ Λ_a`. -/
theorem grcBracketEven_apply_of_mem [CharZero R] {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (n : ℕ) (c e : ℕ → R)
    (g : DividedPowerGrassmann R 1 1) :
    grcBracketEven R n c e f g =
      (∑ i ∈ Finset.range (n + 1),
        (c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) •
          (((specialDeriv R (Sum.inl 0) ^ i) f) *
            ((specialDeriv R (Sum.inl 0) ^ (n - i)) g))) -
      (∑ i ∈ Finset.range n,
        (e i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
          (koszulSign 1 a •
            (dThetaOp R ((specialDeriv R (Sum.inl 0) ^ i) f) *
              dThetaOp R ((specialDeriv R (Sum.inl 0) ^ (n - 1 - i)) g)))) := by
  dsimp only [grcBracketEven, LinearMap.mk₂_apply]
  simp only [Units.val_mk0]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rcases eq_zero_or_eq_one a with rfl | rfl
  · rw [proj_of_mem_same _ hf, proj_of_mem_ne _ hf (by decide), map_zero, map_zero, zero_mul,
      smul_zero, add_zero, koszulSign_zero_right, one_smul]
  · rw [proj_of_mem_ne _ hf (by decide), proj_of_mem_same _ hf, map_zero, map_zero, zero_mul,
      zero_add]

/-- On even functions `f ∈ Λ_0`, `grcBracketEven` omits the Koszul sign factor `(-1)^a`. -/
theorem grcBracketEven_apply_of_mem_zero [CharZero R] {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 0) (n : ℕ) (c e : ℕ → R)
    (g : DividedPowerGrassmann R 1 1) :
    grcBracketEven R n c e f g =
      (∑ i ∈ Finset.range (n + 1),
        (c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) •
          (((specialDeriv R (Sum.inl 0) ^ i) f) *
            ((specialDeriv R (Sum.inl 0) ^ (n - i)) g))) -
      (∑ i ∈ Finset.range n,
        (e i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
          (dThetaOp R ((specialDeriv R (Sum.inl 0) ^ i) f) *
            dThetaOp R ((specialDeriv R (Sum.inl 0) ^ (n - 1 - i)) g))) := by
  rw [grcBracketEven_apply_of_mem hf]
  simp [koszulSign_zero_right]

@[simp]
theorem grcBracketEven_zero [CharZero R] (c e : ℕ → R) (f g : DividedPowerGrassmann R 1 1) :
    grcBracketEven R 0 c e f g = c 0 • (f * g) := by
  dsimp only [grcBracketEven, LinearMap.mk₂_apply]
  simp

/-- `grcBracketEven` preserves parity: `Λ_a × Λ_b → Λ_{a + b}`. -/
theorem grcBracketEven_mem_grading [CharZero R] {a b : ZMod 2} {f g : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (hg : g ∈ dpGrassmannGrading R 1 1 b)
    (n : ℕ) (c e : ℕ → R) :
    grcBracketEven R n c e f g ∈ dpGrassmannGrading R 1 1 (a + b) := by
  rw [grcBracketEven_apply_of_mem hf]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    (Submodule.sum_mem _ fun i _ ↦ ?_)
  · exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded
      (specialDeriv_inl_pow_mem_grading hf i) (specialDeriv_inl_pow_mem_grading hg (n - i)))
  · rw [Units.smul_def]
    refine Submodule.smul_mem _ _ (zsmul_mem ?_ _)
    have hpar : a + 1 + (b + 1) = a + b := by
      rcases eq_zero_or_eq_one a with rfl | rfl <;>
        rcases eq_zero_or_eq_one b with rfl | rfl <;> decide
    rw [← hpar]
    exact SetLike.mul_mem_graded (dThetaOp_mem_grading (specialDeriv_inl_pow_mem_grading hf i))
      (dThetaOp_mem_grading (specialDeriv_inl_pow_mem_grading hg (n - 1 - i)))

private lemma wittAction_nablaMinus_mem_grading {a : ZMod 2}
    {f : DividedPowerGrassmann R 1 1} (hf : f ∈ dpGrassmannGrading R 1 1 a) :
    wittAction R (nablaMinus R) f ∈ dpGrassmannGrading R 1 1 (a + 1) := by
  rw [wittAction_nablaMinus_apply]
  refine Submodule.add_mem _ ?_ ?_
  · rw [add_comm a 1]
    refine SetLike.mul_mem_graded coordTheta_mem_dpGrassmannGrading_one ?_
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hf
  · simpa [varParity_inr] using (isSuperderivation_specialDeriv R (Sum.inr 0)).map_mem hf

private lemma nablaMinus_specialDeriv_inl_pow (k : ℕ) (u : DividedPowerGrassmann R 1 1) :
    wittAction R (nablaMinus R) ((specialDeriv R (Sum.inl 0) ^ k) u) =
      (specialDeriv R (Sum.inl 0) ^ k) (wittAction R (nablaMinus R) u) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : ∀ v : DividedPowerGrassmann R 1 1,
          wittAction R (nablaMinus R) (specialDeriv R (Sum.inl 0) v) =
            specialDeriv R (Sum.inl 0) (wittAction R (nablaMinus R) v) := fun v ↦ by
        have ha := eq_add_of_sub_eq (wittAction_nablaMinus_sub_dThetaOp v)
        have hb := eq_add_of_sub_eq
          (wittAction_nablaMinus_sub_dThetaOp (specialDeriv R (Sum.inl 0) v))
        rw [ha, hb, map_add, map_smul, dThetaOp_specialDeriv_inl,
          specialDeriv_comp_comm R (Sum.inl 0) (Sum.inr 0), varParity_inl, varParity_inr,
          koszulSign_zero_left, one_smul]
      rw [pow_succ', mul_apply_eq_comp, h1, ih, mul_apply_eq_comp]

private lemma isSuperderivation_wittAction_nablaMinus :
    IsSuperderivation (dpGrassmannGrading R 1 1) 1 (wittAction R (nablaMinus R)) :=
  isSuperderivation_wittAction (R := R) (m := 1) (n := 1) (d := (1 : ZMod 2))
    (contactVectorField_mem_wittGrading (a := (1 : ZMod 2))
      coordTheta_mem_dpGrassmannGrading_one)

private lemma isSuperderivation_wittAction_nablaPlus :
    IsSuperderivation (dpGrassmannGrading R 1 1) 1 (wittAction R (nablaPlus R)) :=
  isSuperderivation_wittAction (R := R) (m := 1) (n := 1) (d := (1 : ZMod 2))
    (contactVectorField_mem_wittGrading (a := (1 : ZMod 2))
      coordTTheta_mem_dpGrassmannGrading_one)

local notation "∂t" => specialDeriv R (Sum.inl 0)
local notation "Dθ" => dThetaOp R

private lemma grcBracketEven_nablaMinus_term_e (a : ZMod 2)
    {u : DividedPowerGrassmann R 1 1} (hu : u ∈ dpGrassmannGrading R 1 1 (a + 1))
    (v : DividedPowerGrassmann R 1 1) :
    wittAction R (nablaMinus R) (u * v) =
      wittAction R (nablaMinus R) u * v -
        koszulSign 1 a • (u * wittAction R (nablaMinus R) v) := by
  have hnm_der := isSuperderivation_wittAction_nablaMinus (R := R)
  have hs1 : koszulSign 1 (a + 1) = -koszulSign 1 a := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;> decide
  rw [hnm_der.leibniz hu, hs1, Units.neg_smul, sub_eq_add_neg]

/-- `∇_- = K_θ` equivariance of `grcBracketEven`. -/
theorem grcBracketEven_nablaMinus_equivariant [CharZero R] (w₁ w₂ : R) (n : ℕ) (c e : ℕ → R)
    {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R (w₁ + w₂ + (2 * n : ℕ)) (coordTheta R)
        (grcBracketEven R n c e f g) =
      grcBracketEven R n c e (contactDensityAction R w₁ (coordTheta R) f) g +
        koszulSign 1 a •
          grcBracketEven R n c e f (contactDensityAction R w₂ (coordTheta R) g) := by
  have hnm_mem := wittAction_nablaMinus_mem_grading hf
  have hnm_der := isSuperderivation_wittAction_nablaMinus (R := R)
  rw [contactDensityAction_coordTheta, contactDensityAction_coordTheta,
    contactDensityAction_coordTheta, grcBracketEven_apply_of_mem hf,
    grcBracketEven_apply_of_mem hnm_mem, grcBracketEven_apply_of_mem hf]
  simp only [map_sub, map_sum, map_smul, smul_sub, Finset.smul_sum]
  rw [sub_add_sub_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hnm_der.leibniz (specialDeriv_inl_pow_mem_grading hf i),
      nablaMinus_specialDeriv_inl_pow, nablaMinus_specialDeriv_inl_pow,
      smul_add, units_smul_comm_smul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs1 : koszulSign 1 (a + 1) = -koszulSign 1 a := by
      rcases eq_zero_or_eq_one a with rfl | rfl <;> decide
    have hs3 : koszulSign 1 a * koszulSign 1 a = 1 := koszulSign_mul_self 1 a
    rw [Units.smul_def (koszulSign 1 a), map_zsmul, ← Units.smul_def,
      grcBracketEven_nablaMinus_term_e a
        (dThetaOp_mem_grading (specialDeriv_inl_pow_mem_grading hf i)),
      eq_neg_of_add_eq_zero_left (wittAction_nablaMinus_dThetaOp_add ((∂t ^ i) f)),
      eq_neg_of_add_eq_zero_left (wittAction_nablaMinus_dThetaOp_add ((∂t ^ (n - 1 - i)) g)),
      nablaMinus_specialDeriv_inl_pow, nablaMinus_specialDeriv_inl_pow, neg_mul, mul_neg]
    simp only [hs1, Units.neg_smul, sub_neg_eq_add, smul_add, smul_neg]
    congr 1
    exact (units_smul_comm_smul (koszulSign 1 a) _
      (koszulSign 1 a •
        (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) (wittAction R (nablaMinus R) g))))).symm

private lemma dThetaOp_nablaPlus_specialDeriv_inl_pow (w : R) (k : ℕ)
    (u : DividedPowerGrassmann R 1 1) :
    Dθ ((∂t ^ k) (contactDensityAction R w (coordTTheta R) u)) =
      -(wittAction R (nablaPlus R) (Dθ ((∂t ^ k) u))) -
        (w + (2 * k + 1 : ℕ)) • (coordTheta R * Dθ ((∂t ^ k) u)) -
        (w + (k : R)) • ((∂t ^ k) u) := by
  rw [contactDensityAction_nablaPlus_specialDeriv_inl_pow, map_sub, map_smul, dThetaOp_dThetaOp]
  have h2k : ((2 * k + 1 : ℕ) : R) = ((2 * k : ℕ) : R) + 1 := by push_cast; ring
  have h2k' : ((2 * k : ℕ) : R) = (k : R) + (k : R) := by push_cast; ring
  have h1 := eq_sub_of_add_eq' (contactDensityAction_nablaPlus_dThetaOp_add
    (w + (2 * k : ℕ)) ((∂t ^ k) u))
  rw [h2k, ← add_assoc w ((2 * k : ℕ) : R) 1, h1, contactDensityAction_coordTTheta]
  have hshift : (k : R) • ∂t ((∂t ^ (k - 1)) u) = (k : R) • ((∂t ^ k) u) := by
    cases k with
    | zero => simp
    | succ k =>
        rw [Nat.add_sub_cancel]
        conv_rhs => rw [pow_succ', mul_apply_eq_comp]
  rw [smul_neg, hshift]
  simp only [add_smul]
  rw [h2k', add_smul]
  abel

private lemma grcBracketEven_nablaPlus_term_c_left (w₁ : R) (n i : ℕ) (ci : R)
    (f g : DividedPowerGrassmann R 1 1) :
    ci • (((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) * ((∂t ^ (n - i)) g)) =
      ci • (wittAction R (nablaPlus R) ((∂t ^ i) f) * ((∂t ^ (n - i)) g)) +
        (ci * (w₁ + ((2 * i : ℕ) : R))) • (coordTheta R * (((∂t ^ i) f) * ((∂t ^ (n - i)) g))) -
        (ci * (i : R)) • (Dθ ((∂t ^ (i - 1)) f) * ((∂t ^ (n - i)) g)) := by
  rw [contactDensityAction_nablaPlus_specialDeriv_inl_pow, contactDensityAction_coordTTheta,
    sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (coordTheta R),
    smul_sub, smul_add, smul_smul, smul_smul]

private lemma grcBracketEven_nablaPlus_term_c_right (w₂ : R) (n i : ℕ) (ci : R)
    {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    koszulSign 1 a •
      (ci • (((∂t ^ i) f) * ((∂t ^ (n - i)) (contactDensityAction R w₂ (coordTTheta R) g)))) =
      ci • (koszulSign 1 a • (((∂t ^ i) f) * wittAction R (nablaPlus R) ((∂t ^ (n - i)) g))) +
        (ci * (w₂ + ((2 * (n - i) : ℕ) : R))) •
          (coordTheta R * (((∂t ^ i) f) * ((∂t ^ (n - i)) g))) -
        ci • (koszulSign 1 a • (((n - i : ℕ) : R) •
          (((∂t ^ i) f) * Dθ ((∂t ^ (n - i - 1)) g)))) := by
  rw [contactDensityAction_nablaPlus_specialDeriv_inl_pow, contactDensityAction_coordTTheta,
    mul_sub, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc ((∂t ^ i) f) (coordTheta R),
    Superalgebra.IsSuperCommutative.mul_comm_koszul
      (specialDeriv_inl_pow_mem_grading hf i) coordTheta_mem_dpGrassmannGrading_one,
    (units_smul_mul _ _ _).1, mul_assoc,
    units_smul_comm_smul (koszulSign 1 a) ci,
    units_smul_sub, units_smul_add,
    units_smul_comm_smul (koszulSign 1 a) (w₂ + ((2 * (n - i) : ℕ) : R)),
    smul_smul, koszulSign_comm a 1, koszulSign_mul_self, one_smul,
    smul_sub, smul_add, smul_smul]

private lemma grcBracketEven_nablaPlus_term_c (w₁ w₂ : R) (n i : ℕ) (hi : i ≤ n) (ci : R)
    {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    ci • (((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) * ((∂t ^ (n - i)) g)) +
      koszulSign 1 a •
        (ci • (((∂t ^ i) f) * ((∂t ^ (n - i)) (contactDensityAction R w₂ (coordTTheta R) g)))) =
      (wittAction R (nablaPlus R) (ci • (((∂t ^ i) f) * ((∂t ^ (n - i)) g))) +
        (w₁ + w₂ + (2 * n : ℕ)) • (coordTheta R * (ci • (((∂t ^ i) f) * ((∂t ^ (n - i)) g))))) -
      (ci • ((i : R) • (Dθ ((∂t ^ (i - 1)) f) * ((∂t ^ (n - i)) g)))) -
      (ci • (koszulSign 1 a • (((n - i : ℕ) : R) •
        (((∂t ^ i) f) * Dθ ((∂t ^ (n - i - 1)) g))))) := by
  have hnp_der := isSuperderivation_wittAction_nablaPlus (R := R)
  have hwt : w₁ + ((2 * i : ℕ) : R) + (w₂ + ((2 * (n - i) : ℕ) : R)) =
      w₁ + w₂ + ((2 * n : ℕ) : R) := by
    have hni : ((i + (n - i) : ℕ) : R) = (n : R) := congrArg Nat.cast (Nat.add_sub_of_le hi)
    push_cast at hni ⊢; linear_combination 2 * hni
  have hsc : (ci * (w₁ + ((2 * i : ℕ) : R))) •
        (coordTheta R * (((∂t ^ i) f) * ((∂t ^ (n - i)) g))) +
      (ci * (w₂ + ((2 * (n - i) : ℕ) : R))) •
        (coordTheta R * (((∂t ^ i) f) * ((∂t ^ (n - i)) g))) =
      ((w₁ + w₂ + ((2 * n : ℕ) : R)) * ci) •
        (coordTheta R * (((∂t ^ i) f) * ((∂t ^ (n - i)) g))) := by
    rw [← add_smul]; congr 1; linear_combination ci * hwt
  rw [grcBracketEven_nablaPlus_term_c_left, grcBracketEven_nablaPlus_term_c_right w₂ n i ci hf g,
    map_smul, hnp_der.leibniz (specialDeriv_inl_pow_mem_grading hf i),
    smul_add, mul_smul_comm ci (coordTheta R), smul_smul, smul_smul, ← hsc]
  abel

private lemma grcBracketEven_nablaPlus_term_e1 (w₁ w₂ : R) (n i : ℕ) (ei : R)
    {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    wittAction R (nablaPlus R)
        (ei • (koszulSign 1 a • (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g)))) +
      (w₁ + w₂ + (2 * n : ℕ)) • (coordTheta R *
        (ei • (koszulSign 1 a • (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g))))) =
      ei • (koszulSign 1 a •
        (wittAction R (nablaPlus R) (Dθ ((∂t ^ i) f)) * Dθ ((∂t ^ (n - 1 - i)) g))) -
      ei • (Dθ ((∂t ^ i) f) * wittAction R (nablaPlus R) (Dθ ((∂t ^ (n - 1 - i)) g))) +
      ei • ((w₁ + (w₂ + (2 * n : ℕ))) •
        (koszulSign 1 a • (coordTheta R * (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g))))) := by
  have hnp_der := isSuperderivation_wittAction_nablaPlus (R := R)
  have hs1 : koszulSign 1 (a + 1) = -koszulSign 1 a := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;> decide
  have hs3 : koszulSign 1 a * koszulSign 1 a = 1 := koszulSign_mul_self 1 a
  rw [map_smul, Units.smul_def (koszulSign 1 a), map_zsmul, ← Units.smul_def, ← Units.smul_def,
    mul_smul_comm, mul_smul_comm,
    hnp_der.leibniz (dThetaOp_mem_grading (specialDeriv_inl_pow_mem_grading hf i)),
    hs1, Units.neg_smul, units_smul_add, units_smul_neg, smul_smul, hs3, one_smul,
    smul_add, smul_neg, smul_comm _ ei, add_assoc w₁ w₂, ← sub_eq_add_neg]

private lemma grcBracketEven_nablaPlus_term_e2 (w₁ : R) (i n : ℕ) (ei : R) (a : ZMod 2)
    (f g : DividedPowerGrassmann R 1 1) :
    ei • (koszulSign 1 (a + 1) •
      (Dθ ((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) *
        Dθ ((∂t ^ (n - 1 - i)) g))) =
      ei • (koszulSign 1 a •
        (wittAction R (nablaPlus R) (Dθ ((∂t ^ i) f)) * Dθ ((∂t ^ (n - 1 - i)) g))) +
      ei • ((w₁ + ((2 * i + 1 : ℕ) : R)) •
        (koszulSign 1 a • (coordTheta R * (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g))))) +
      ei • ((w₁ + (i : R)) •
        (koszulSign 1 a • (((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g)))) := by
  have hs1 : koszulSign 1 (a + 1) = -koszulSign 1 a := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;> decide
  rw [dThetaOp_nablaPlus_specialDeriv_inl_pow, hs1, Units.neg_smul,
    sub_mul, sub_mul, neg_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (coordTheta R),
    smul_neg, units_smul_sub, units_smul_sub]
  simp only [smul_sub, smul_neg, units_smul_comm_smul (koszulSign 1 a)]
  abel

private lemma grcBracketEven_nablaPlus_term_e3 (w₂ : R) (n i : ℕ) (ei : R)
    {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    koszulSign 1 a • (ei • (koszulSign 1 a • (Dθ ((∂t ^ i) f) *
      Dθ ((∂t ^ (n - 1 - i)) (contactDensityAction R w₂ (coordTTheta R) g))))) =
      -(ei • (Dθ ((∂t ^ i) f) * wittAction R (nablaPlus R) (Dθ ((∂t ^ (n - 1 - i)) g)))) +
      ei • ((w₂ + ((2 * (n - 1 - i) + 1 : ℕ) : R)) •
        (koszulSign 1 a • (coordTheta R * (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g))))) -
      ei • ((w₂ + ((n - 1 - i : ℕ) : R)) • (Dθ ((∂t ^ i) f) * ((∂t ^ (n - 1 - i)) g))) := by
  have hs2 : koszulSign 1 a * koszulSign (a + 1) 1 = -1 := by
    rcases eq_zero_or_eq_one a with rfl | rfl <;> decide
  have hs3 : koszulSign 1 a * koszulSign 1 a = 1 := koszulSign_mul_self 1 a
  rw [dThetaOp_nablaPlus_specialDeriv_inl_pow, mul_sub, mul_sub, mul_neg,
    mul_smul_comm, mul_smul_comm, ← mul_assoc (Dθ ((∂t ^ i) f)) (coordTheta R),
    Superalgebra.IsSuperCommutative.mul_comm_koszul
      (dThetaOp_mem_grading (specialDeriv_inl_pow_mem_grading hf i))
      coordTheta_mem_dpGrassmannGrading_one,
    (units_smul_mul _ _ _).1, mul_assoc]
  simp only [units_smul_comm_smul, smul_smul, hs2, hs3, Units.neg_smul, one_smul,
    sub_eq_add_neg, smul_add, smul_neg]
  abel

private lemma grcBracketEven_nablaPlus_term_e_aux (w₁ w₂ : R) (n i : ℕ) (hi : i < n)
    (c e : ℕ → R) (hce : IsEvenGRCCoeffs w₁ w₂ n c e) (d : R)
    {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    (wittAction R (nablaPlus R)
        ((e i / d) • (koszulSign 1 a • (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g)))) +
      (w₁ + w₂ + (2 * n : ℕ)) • (coordTheta R *
        ((e i / d) • (koszulSign 1 a • (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g)))))) =
      ((e i / d) • (koszulSign 1 (a + 1) •
        (Dθ ((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) *
          Dθ ((∂t ^ (n - 1 - i)) g))) +
      koszulSign 1 a • ((e i / d) • (koszulSign 1 a • (Dθ ((∂t ^ i) f) *
        Dθ ((∂t ^ (n - 1 - i)) (contactDensityAction R w₂ (coordTTheta R) g)))))) +
      (c (i + 1) / d) • (Dθ ((∂t ^ i) f) * ((∂t ^ (n - 1 - i)) g)) +
      (c i / d) • (koszulSign 1 a • (((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g))) := by
  have hwt : w₁ + ((2 * i + 1 : ℕ) : R) + (w₂ + ((2 * (n - 1 - i) + 1 : ℕ) : R)) =
      w₁ + (w₂ + ((2 * n : ℕ) : R)) := by
    have hni : ((i + (n - 1 - i) + 1 : ℕ) : R) = (n : R) := congrArg Nat.cast (by omega)
    push_cast at hni ⊢; linear_combination 2 * hni
  have hc_l : (e i / d) * (w₁ + (i : R)) = -(c i / d) := by
    rw [div_mul_eq_mul_div, mul_comm (e i), hce.1 i hi, neg_mul, neg_div, neg_neg]
  have hc_r : (e i / d) * (w₂ + ((n - 1 - i : ℕ) : R)) = c (i + 1) / d := by
    rw [div_mul_eq_mul_div, mul_comm (e i), hce.2 i hi]
  rw [grcBracketEven_nablaPlus_term_e1 w₁ w₂ n i (e i / d) hf g,
    grcBracketEven_nablaPlus_term_e2 w₁ i n (e i / d) a f g,
    grcBracketEven_nablaPlus_term_e3 w₂ n i (e i / d) hf g]
  simp only [smul_smul]
  rw [hc_l, hc_r, ← hwt]
  simp only [mul_add, add_smul, neg_smul]
  abel_nf

private lemma grcBracketEven_nablaPlus_shift1 [CharZero R] (n : ℕ) (c : ℕ → R)
    (f g : DividedPowerGrassmann R 1 1) :
    (∑ i ∈ Finset.range (n + 1),
      (c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) •
        ((i : R) • (Dθ ((∂t ^ (i - 1)) f) * ((∂t ^ (n - i)) g)))) =
    (∑ i ∈ Finset.range n,
      (c (i + 1) / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
        (Dθ ((∂t ^ i) f) * ((∂t ^ (n - 1 - i)) g))) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsub : n - (i + 1) = n - 1 - i := by omega
  rw [Nat.add_sub_cancel, hsub, Nat.factorial_succ i, Nat.cast_mul, smul_smul]
  congr 1
  have hne1 : ((i + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have hne2 : ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  push_cast; field_simp

private lemma grcBracketEven_nablaPlus_shift2 [CharZero R] (n : ℕ) (c : ℕ → R) (a : ZMod 2)
    (f g : DividedPowerGrassmann R 1 1) :
    (∑ i ∈ Finset.range (n + 1),
      (c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) •
        (koszulSign 1 a • (((n - i : ℕ) : R) •
          (((∂t ^ i) f) * Dθ ((∂t ^ (n - i - 1)) g))))) =
    (∑ i ∈ Finset.range n,
      (c i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
        (koszulSign 1 a • (((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g)))) := by
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, zero_smul, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsub : n - i = (n - 1 - i) + 1 := by omega
  rw [hsub, Nat.add_sub_cancel, Nat.factorial_succ (n - 1 - i), Nat.cast_mul,
    units_smul_comm_smul, smul_smul]
  congr 1
  have hne1 : (((n - 1 - i) + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hne2 : ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  push_cast; field_simp

private lemma grcBracketEven_nablaPlus_sum_c [CharZero R] (w₁ w₂ : R) (n : ℕ) (c : ℕ → R)
    {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    (∑ i ∈ Finset.range (n + 1),
      (wittAction R (nablaPlus R)
          ((c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) •
            (((∂t ^ i) f) * ((∂t ^ (n - i)) g))) +
        (w₁ + w₂ + (2 * n : ℕ)) • (coordTheta R *
          ((c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) •
            (((∂t ^ i) f) * ((∂t ^ (n - i)) g)))))) =
    (∑ i ∈ Finset.range (n + 1),
      ((c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) •
        (((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) * ((∂t ^ (n - i)) g)) +
      koszulSign 1 a • ((c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) •
        (((∂t ^ i) f) * ((∂t ^ (n - i)) (contactDensityAction R w₂ (coordTTheta R) g)))))) +
    (∑ i ∈ Finset.range n,
      (c (i + 1) / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
        (Dθ ((∂t ^ i) f) * ((∂t ^ (n - 1 - i)) g))) +
    (∑ i ∈ Finset.range n,
      (c i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
        (koszulSign 1 a • (((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g)))) := by
  rw [Finset.sum_congr rfl fun i hi ↦
    grcBracketEven_nablaPlus_term_c w₁ w₂ n i
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) hf g,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    grcBracketEven_nablaPlus_shift1, grcBracketEven_nablaPlus_shift2]
  abel

private lemma grcBracketEven_nablaPlus_sum_e (w₁ w₂ : R) (n : ℕ) (c e : ℕ → R)
    (hce : IsEvenGRCCoeffs w₁ w₂ n c e)
    {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    (∑ i ∈ Finset.range n,
      (wittAction R (nablaPlus R)
          ((e i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
            (koszulSign 1 a • (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g)))) +
        (w₁ + w₂ + (2 * n : ℕ)) • (coordTheta R *
          ((e i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
            (koszulSign 1 a • (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g))))))) =
    (∑ i ∈ Finset.range n,
      ((e i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
        (koszulSign 1 (a + 1) •
          (Dθ ((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) *
            Dθ ((∂t ^ (n - 1 - i)) g))) +
      koszulSign 1 a • ((e i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
        (koszulSign 1 a • (Dθ ((∂t ^ i) f) *
          Dθ ((∂t ^ (n - 1 - i)) (contactDensityAction R w₂ (coordTTheta R) g))))))) +
    (∑ i ∈ Finset.range n,
      (c (i + 1) / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
        (Dθ ((∂t ^ i) f) * ((∂t ^ (n - 1 - i)) g))) +
    (∑ i ∈ Finset.range n,
      (c i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
        (koszulSign 1 a • (((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g)))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦
    grcBracketEven_nablaPlus_term_e_aux w₁ w₂ n i (Finset.mem_range.mp hi) c e hce
      ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R) hf g

/-- `∇_+ = K_{tθ}` equivariance of `grcBracketEven`: when `(c, e)` satisfies
`IsEvenGRCCoeffs w₁ w₂ n c e`, `grcBracketEven R n c e` intertwines the `∇_+`-actions on
`F_{w₁} ⊗ F_{w₂}` and `F_{w₁ + w₂ + 2n}`. -/
theorem grcBracketEven_nablaPlus_equivariant [CharZero R] (w₁ w₂ : R) (n : ℕ) (c e : ℕ → R)
    (hce : IsEvenGRCCoeffs w₁ w₂ n c e)
    {a : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R (w₁ + w₂ + (2 * n : ℕ)) (coordTTheta R)
        (grcBracketEven R n c e f g) =
      grcBracketEven R n c e (contactDensityAction R w₁ (coordTTheta R) f) g +
        koszulSign 1 a •
          grcBracketEven R n c e f (contactDensityAction R w₂ (coordTTheta R) g) := by
  have hnp_mem : contactDensityAction R w₁ (coordTTheta R) f ∈
      dpGrassmannGrading R 1 1 (a + 1) := by
    rw [add_comm a 1]
    exact contactDensityAction_mem_grading w₁ coordTTheta_mem_dpGrassmannGrading_one hf
  rw [grcBracketEven_apply_of_mem hf, grcBracketEven_apply_of_mem hnp_mem,
    grcBracketEven_apply_of_mem hf, contactDensityAction_coordTTheta, map_sub, map_sum, map_sum,
    mul_sub, Finset.mul_sum, Finset.mul_sum, smul_sub, Finset.smul_sum, Finset.smul_sum,
    sub_add_sub_comm, smul_sub, Finset.smul_sum, Finset.smul_sum, sub_add_sub_comm,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = (∑ i ∈ Finset.range (n + 1),
          (wittAction R (nablaPlus R)
              ((c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) •
                (((∂t ^ i) f) * ((∂t ^ (n - i)) g))) +
            (w₁ + w₂ + (2 * n : ℕ)) • (coordTheta R *
              ((c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) •
                (((∂t ^ i) f) * ((∂t ^ (n - i)) g)))))) -
        (∑ i ∈ Finset.range n,
          (wittAction R (nablaPlus R)
              ((e i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
                (koszulSign 1 a • (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g)))) +
            (w₁ + w₂ + (2 * n : ℕ)) • (coordTheta R *
              ((e i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
                (koszulSign 1 a • (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - 1 - i)) g))))))) := by
      abel
    _ = _ := by
      rw [grcBracketEven_nablaPlus_sum_c w₁ w₂ n c hf g,
        grcBracketEven_nablaPlus_sum_e w₁ w₂ n c e hce hf g,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      abel

end GRCEvenBracketAPI

end GRCEvenBrackets

end Papers.arxiv_2603_08280
end
