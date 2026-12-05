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
public import Papers.arxiv_2603_08280.ContactGRCEven

/-!
# Odd Gordan-Rankin-Cohen Operators on Contact Weighted Densities

Formalization of the odd Gordan-Rankin-Cohen bidifferential operators
$\llbracket f, g\rrbracket_{2n+1}$ and their $\mathfrak{osp}(1|2)$-equivariance
(`Theorem \ref{ThGRC2}`, Section 2.2) of V. Bovdi and D. Leites,
*Gordan-Rankin-Cohen operators on the spaces of weighted densities in superdimension
$1\vert 1$* (`arXiv:2603.08280v2`, 2026-04-27), proved under standard Lean axioms.
Re-exports `ContactDensityModule` and `ContactGRCEven`.

## Main declarations

- `grcBracketOdd`, `IsOddGRCCoeffs`, `grcBracketOdd_apply_of_mem`,
  `grcBracketOdd_apply_of_mem_zero`, `grcBracketOdd_mem_grading`,
  `grcBracketOdd_nablaMinus_equivariant`, `grcBracketOdd_nablaPlus_equivariant`.
-/

public section

namespace Papers.arxiv_2603_08280

/-! ### Odd Gordan-Rankin-Cohen Operators (`Theorem \ref{ThGRC2}`) -/

section GRCOddBrackets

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

/-- Odd Gordan-Rankin-Cohen bidifferential operator `⟦f, g⟧_{2n+1}`:
on homogeneous `f ∈ Λ_p`,
`⟦f, g⟧_{2n+1} = ∑_{i=0}^n (a_i D_θ(f^{(i)}) g^{(n-i)} + b_i (-1)^p f^{(i)} D_θ(g^{(n-i)}))`. -/
@[expose] noncomputable def grcBracketOdd (R : Type*) [Field R] (n : ℕ) (a b : ℕ → R) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1 :=
  LinearMap.mk₂ R
    (fun f g ↦
      ∑ i ∈ Finset.range (n + 1),
        (a i • (dThetaOp R ((specialDeriv R (Sum.inl 0) ^ i) f) *
            ((specialDeriv R (Sum.inl 0) ^ (n - i)) g)) +
          b i • (((specialDeriv R (Sum.inl 0) ^ i)
              (proj (dpGrassmannGrading R 1 1) 0 f)) *
              dThetaOp R ((specialDeriv R (Sum.inl 0) ^ (n - i)) g) +
            koszulSign 1 1 •
              (((specialDeriv R (Sum.inl 0) ^ i)
                  (proj (dpGrassmannGrading R 1 1) 1 f)) *
                dThetaOp R ((specialDeriv R (Sum.inl 0) ^ (n - i)) g)))))
    (fun f₁ f₂ g ↦ by
      simp only [map_add, add_mul, smul_add, Finset.sum_add_distrib]
      abel)
    (fun r f g ↦ by
      simp only [map_smul, smul_mul_assoc, smul_add, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_comm r (a i), smul_comm r (b i), units_smul_comm_smul, smul_comm r (b i)])
    (fun f g₁ g₂ ↦ by
      simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib]
      abel)
    (fun r f g ↦ by
      simp only [map_smul, mul_smul_comm, smul_add, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_comm r (a i), smul_comm r (b i), units_smul_comm_smul, smul_comm r (b i)])

/-- Odd-case recurrence conditions on `(a, b)` for GRC-operators
`F_{w₁} ⊗ F_{w₂} → F_{w₁ + w₂ + 2n + 1}` (corresponding to weights `μ₁ = -w₁, μ₂ = -w₂`). -/
@[expose] def IsOddGRCCoeffs {R : Type*} [CommRing R] (w₁ w₂ : R) (n : ℕ) (a b : ℕ → R) : Prop :=
  (∀ i ≤ n, (w₁ + (i : R)) * a i + (w₂ + ((n - i : ℕ) : R)) * b i = 0) ∧
  (∀ i < n, ((n - i : ℕ) : R) * a i = ((i + 1 : ℕ) : R) * b (i + 1))

section GRCOddBracketAPI
variable {R : Type*} [Field R]

/-- Explicit formula for `grcBracketOdd` on homogeneous `f ∈ Λ_p`. -/
theorem grcBracketOdd_apply_of_mem {p : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (n : ℕ) (a b : ℕ → R)
    (g : DividedPowerGrassmann R 1 1) :
    grcBracketOdd R n a b f g =
      ∑ i ∈ Finset.range (n + 1),
        (a i • (dThetaOp R ((specialDeriv R (Sum.inl 0) ^ i) f) *
            ((specialDeriv R (Sum.inl 0) ^ (n - i)) g)) +
          b i • (koszulSign 1 p •
            (((specialDeriv R (Sum.inl 0) ^ i) f) *
              dThetaOp R ((specialDeriv R (Sum.inl 0) ^ (n - i)) g)))) := by
  dsimp only [grcBracketOdd, LinearMap.mk₂_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rcases eq_zero_or_eq_one p with rfl | rfl
  · rw [proj_of_mem_same _ hf, proj_of_mem_ne _ hf (by decide), map_zero, zero_mul, smul_zero,
      add_zero, koszulSign_zero_right, one_smul]
  · rw [proj_of_mem_ne _ hf (by decide), proj_of_mem_same _ hf, map_zero, zero_mul, zero_add]

/-- On even functions `f ∈ Λ_0`, `grcBracketOdd` omits the Koszul sign factor `(-1)^p`. -/
theorem grcBracketOdd_apply_of_mem_zero {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 0) (n : ℕ) (a b : ℕ → R)
    (g : DividedPowerGrassmann R 1 1) :
    grcBracketOdd R n a b f g =
      ∑ i ∈ Finset.range (n + 1),
        (a i • (dThetaOp R ((specialDeriv R (Sum.inl 0) ^ i) f) *
            ((specialDeriv R (Sum.inl 0) ^ (n - i)) g)) +
          b i • (((specialDeriv R (Sum.inl 0) ^ i) f) *
            dThetaOp R ((specialDeriv R (Sum.inl 0) ^ (n - i)) g))) := by
  rw [grcBracketOdd_apply_of_mem hf]
  simp [koszulSign_zero_right]

/-- `grcBracketOdd` shifts parity by `1`: `Λ_p × Λ_q → Λ_{p + q + 1}`. -/
theorem grcBracketOdd_mem_grading {p q : ZMod 2} {f g : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (hg : g ∈ dpGrassmannGrading R 1 1 q)
    (n : ℕ) (a b : ℕ → R) :
    grcBracketOdd R n a b f g ∈ dpGrassmannGrading R 1 1 (p + q + 1) := by
  rw [grcBracketOdd_apply_of_mem hf]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.add_mem _ ?_ ?_
  · refine Submodule.smul_mem _ _ ?_
    have hpar : p + 1 + q = p + q + 1 := by abel
    rw [← hpar]
    exact SetLike.mul_mem_graded (dThetaOp_mem_grading (specialDeriv_inl_pow_mem_grading hf i))
      (specialDeriv_inl_pow_mem_grading hg (n - i))
  · rw [Units.smul_def]
    refine Submodule.smul_mem _ _ (zsmul_mem ?_ _)
    have hpar : p + (q + 1) = p + q + 1 := by abel
    rw [← hpar]
    exact SetLike.mul_mem_graded (specialDeriv_inl_pow_mem_grading hf i)
      (dThetaOp_mem_grading (specialDeriv_inl_pow_mem_grading hg (n - i)))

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

/-- `∇_- = K_θ` equivariance of `grcBracketOdd`. -/
theorem grcBracketOdd_nablaMinus_equivariant (w₁ w₂ : R) (n : ℕ) (a b : ℕ → R)
    {p : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R (w₁ + w₂ + (2 * n + 1 : ℕ)) (coordTheta R)
        (grcBracketOdd R n a b f g) +
      grcBracketOdd R n a b (contactDensityAction R w₁ (coordTheta R) f) g +
      koszulSign 1 p •
        grcBracketOdd R n a b f (contactDensityAction R w₂ (coordTheta R) g) = 0 := by
  have hnm_mem := wittAction_nablaMinus_mem_grading hf
  have hnm_der := isSuperderivation_wittAction_nablaMinus (R := R)
  rw [contactDensityAction_coordTheta, contactDensityAction_coordTheta,
    contactDensityAction_coordTheta, grcBracketOdd_apply_of_mem hf,
    grcBracketOdd_apply_of_mem hnm_mem, grcBracketOdd_apply_of_mem hf]
  simp only [map_sum, map_add, map_smul, Finset.smul_sum, smul_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Units.smul_def (koszulSign 1 p), map_zsmul, ← Units.smul_def,
    hnm_der.leibniz (dThetaOp_mem_grading (specialDeriv_inl_pow_mem_grading hf i)),
    hnm_der.leibniz (specialDeriv_inl_pow_mem_grading hf i),
    eq_neg_of_add_eq_zero_left (wittAction_nablaMinus_dThetaOp_add ((∂t ^ i) f)),
    eq_neg_of_add_eq_zero_left (wittAction_nablaMinus_dThetaOp_add ((∂t ^ (n - i)) g)),
    nablaMinus_specialDeriv_inl_pow, nablaMinus_specialDeriv_inl_pow, neg_mul, mul_neg]
  have hs1 : koszulSign 1 (p + 1) = -koszulSign 1 p := by
    rcases eq_zero_or_eq_one p with rfl | rfl <;> decide
  have hs2 : koszulSign 1 p * koszulSign 1 p = 1 := koszulSign_mul_self 1 p
  simp only [hs1, Units.neg_smul, smul_add, smul_neg, units_smul_comm_smul,
    smul_smul, hs2, one_smul]
  abel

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

private lemma grcBracketOdd_nablaPlus_term_a1 (w₁ w₂ : R) (n i : ℕ) (ai : R)
    {p : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (g : DividedPowerGrassmann R 1 1) :
    wittAction R (nablaPlus R) (ai • (Dθ ((∂t ^ i) f) * ((∂t ^ (n - i)) g))) +
      (w₁ + w₂ + (2 * n + 1 : ℕ)) •
        (coordTheta R * (ai • (Dθ ((∂t ^ i) f) * ((∂t ^ (n - i)) g)))) =
      ai • (wittAction R (nablaPlus R) (Dθ ((∂t ^ i) f)) * ((∂t ^ (n - i)) g)) -
      ai • (koszulSign 1 p • (Dθ ((∂t ^ i) f) * wittAction R (nablaPlus R) ((∂t ^ (n - i)) g))) +
      ai • ((w₁ + (w₂ + (2 * n + 1 : ℕ))) •
        (coordTheta R * (Dθ ((∂t ^ i) f) * ((∂t ^ (n - i)) g)))) := by
  have hnp_der := isSuperderivation_wittAction_nablaPlus (R := R)
  have hs1 : koszulSign 1 (p + 1) = -koszulSign 1 p := by
    rcases eq_zero_or_eq_one p with rfl | rfl <;> decide
  rw [map_smul, mul_smul_comm,
    hnp_der.leibniz (dThetaOp_mem_grading (specialDeriv_inl_pow_mem_grading hf i)),
    hs1, Units.neg_smul, smul_add, smul_neg, smul_comm _ ai, ← sub_eq_add_neg, add_assoc]

private lemma grcBracketOdd_nablaPlus_term_a2 (w₁ : R) (i n : ℕ) (ai : R)
    (f g : DividedPowerGrassmann R 1 1) :
    ai • (Dθ ((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) * ((∂t ^ (n - i)) g)) =
      -(ai • (wittAction R (nablaPlus R) (Dθ ((∂t ^ i) f)) * ((∂t ^ (n - i)) g))) -
      ai • ((w₁ + ((2 * i + 1 : ℕ) : R)) •
        (coordTheta R * (Dθ ((∂t ^ i) f) * ((∂t ^ (n - i)) g)))) -
      ai • ((w₁ + (i : R)) • (((∂t ^ i) f) * ((∂t ^ (n - i)) g))) := by
  rw [dThetaOp_nablaPlus_specialDeriv_inl_pow, sub_mul, sub_mul, neg_mul,
    smul_mul_assoc, smul_mul_assoc, mul_assoc (coordTheta R), smul_sub, smul_sub, smul_neg]

private lemma grcBracketOdd_nablaPlus_term_a3 (w₂ : R) (n i : ℕ) (ai : R)
    {p : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (g : DividedPowerGrassmann R 1 1) :
    koszulSign 1 p •
      (ai • (Dθ ((∂t ^ i) f) * ((∂t ^ (n - i)) (contactDensityAction R w₂ (coordTTheta R) g)))) =
      ai • (koszulSign 1 p • (Dθ ((∂t ^ i) f) * wittAction R (nablaPlus R) ((∂t ^ (n - i)) g))) -
      ai • ((w₂ + ((2 * (n - i) : ℕ) : R)) •
        (coordTheta R * (Dθ ((∂t ^ i) f) * ((∂t ^ (n - i)) g)))) -
      ai • (((n - i : ℕ) : R) • (koszulSign 1 p •
        (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - i - 1)) g)))) := by
  have hs3 : koszulSign 1 p * koszulSign (p + 1) 1 = -1 := by
    rcases eq_zero_or_eq_one p with rfl | rfl <;> decide
  rw [contactDensityAction_nablaPlus_specialDeriv_inl_pow, contactDensityAction_coordTTheta,
    mul_sub, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc (Dθ ((∂t ^ i) f)) (coordTheta R),
    Superalgebra.IsSuperCommutative.mul_comm_koszul
      (dThetaOp_mem_grading (specialDeriv_inl_pow_mem_grading hf i))
      coordTheta_mem_dpGrassmannGrading_one,
    (units_smul_mul _ _ _).1, mul_assoc,
    units_smul_comm_smul, units_smul_sub, units_smul_add, units_smul_comm_smul,
    units_smul_comm_smul, smul_smul, hs3, Units.neg_smul, one_smul]
  simp only [sub_eq_add_neg, smul_add, smul_neg, smul_smul]

private lemma grcBracketOdd_nablaPlus_term_a (w₁ w₂ : R) (n i : ℕ) (hi : i ≤ n) (ai : R)
    {p : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (g : DividedPowerGrassmann R 1 1) :
    (wittAction R (nablaPlus R) (ai • (Dθ ((∂t ^ i) f) * ((∂t ^ (n - i)) g))) +
      (w₁ + w₂ + (2 * n + 1 : ℕ)) •
        (coordTheta R * (ai • (Dθ ((∂t ^ i) f) * ((∂t ^ (n - i)) g))))) +
    ai • (Dθ ((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) * ((∂t ^ (n - i)) g)) +
    koszulSign 1 p •
      (ai • (Dθ ((∂t ^ i) f) *
        ((∂t ^ (n - i)) (contactDensityAction R w₂ (coordTTheta R) g)))) =
      -(ai • ((w₁ + (i : R)) • (((∂t ^ i) f) * ((∂t ^ (n - i)) g)))) -
      ai • (((n - i : ℕ) : R) • (koszulSign 1 p •
        (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - i - 1)) g)))) := by
  have hwt : w₁ + ((2 * i + 1 : ℕ) : R) + (w₂ + ((2 * (n - i) : ℕ) : R)) =
      w₁ + (w₂ + ((2 * n + 1 : ℕ) : R)) := by
    have hni : ((i + (n - i) : ℕ) : R) = (n : R) := congrArg Nat.cast (Nat.add_sub_of_le hi)
    push_cast at hni ⊢; linear_combination 2 * hni
  rw [grcBracketOdd_nablaPlus_term_a1 w₁ w₂ n i ai hf g,
    grcBracketOdd_nablaPlus_term_a2 w₁ i n ai f g,
    grcBracketOdd_nablaPlus_term_a3 w₂ n i ai hf g, ← hwt, add_smul, smul_add]
  abel

private lemma grcBracketOdd_nablaPlus_term_b1 (w₁ w₂ : R) (n i : ℕ) (bi : R)
    {p : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (g : DividedPowerGrassmann R 1 1) :
    wittAction R (nablaPlus R) (bi • (koszulSign 1 p • (((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) g)))) +
      (w₁ + w₂ + (2 * n + 1 : ℕ)) •
        (coordTheta R * (bi • (koszulSign 1 p • (((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) g))))) =
      bi • (koszulSign 1 p • (wittAction R (nablaPlus R) ((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) g))) +
      bi • (((∂t ^ i) f) * wittAction R (nablaPlus R) (Dθ ((∂t ^ (n - i)) g))) +
      bi • ((w₁ + (w₂ + (2 * n + 1 : ℕ))) •
        (koszulSign 1 p • (coordTheta R * (((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) g))))) := by
  have hnp_der := isSuperderivation_wittAction_nablaPlus (R := R)
  have hs2 : koszulSign 1 p * koszulSign 1 p = 1 := koszulSign_mul_self 1 p
  rw [map_smul, Units.smul_def (koszulSign 1 p), map_zsmul, ← Units.smul_def, ← Units.smul_def,
    mul_smul_comm, mul_smul_comm, hnp_der.leibniz (specialDeriv_inl_pow_mem_grading hf i),
    units_smul_add, smul_smul, hs2, one_smul, smul_add,
    smul_comm _ bi, add_assoc w₁ w₂, add_assoc]

private lemma grcBracketOdd_nablaPlus_term_b2 (w₁ : R) (i n : ℕ) (bi : R) (p : ZMod 2)
    (f g : DividedPowerGrassmann R 1 1) :
    bi • (koszulSign 1 (p + 1) •
      (((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) * Dθ ((∂t ^ (n - i)) g))) =
      -(bi • (koszulSign 1 p •
        (wittAction R (nablaPlus R) ((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) g)))) -
      bi • ((w₁ + ((2 * i : ℕ) : R)) •
        (koszulSign 1 p • (coordTheta R * (((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) g))))) +
      bi • ((i : R) • (koszulSign 1 p • (Dθ ((∂t ^ (i - 1)) f) * Dθ ((∂t ^ (n - i)) g)))) := by
  have hs1 : koszulSign 1 (p + 1) = -koszulSign 1 p := by
    rcases eq_zero_or_eq_one p with rfl | rfl <;> decide
  rw [contactDensityAction_nablaPlus_specialDeriv_inl_pow, contactDensityAction_coordTTheta,
    hs1, Units.neg_smul, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
    mul_assoc (coordTheta R), smul_neg, units_smul_sub, units_smul_add,
    units_smul_comm_smul, units_smul_comm_smul, smul_sub, smul_add]
  abel

private lemma grcBracketOdd_nablaPlus_term_b3 (w₂ : R) (n i : ℕ) (bi : R)
    {p : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (g : DividedPowerGrassmann R 1 1) :
    koszulSign 1 p • (bi • (koszulSign 1 p •
      (((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) (contactDensityAction R w₂ (coordTTheta R) g))))) =
      -(bi • (((∂t ^ i) f) * wittAction R (nablaPlus R) (Dθ ((∂t ^ (n - i)) g)))) -
      bi • ((w₂ + ((2 * (n - i) + 1 : ℕ) : R)) •
        (koszulSign 1 p • (coordTheta R * (((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) g))))) -
      bi • ((w₂ + ((n - i : ℕ) : R)) • (((∂t ^ i) f) * ((∂t ^ (n - i)) g))) := by
  have hs2 : koszulSign 1 p * koszulSign 1 p = 1 := koszulSign_mul_self 1 p
  rw [dThetaOp_nablaPlus_specialDeriv_inl_pow, mul_sub, mul_sub, mul_neg,
    mul_smul_comm, mul_smul_comm, ← mul_assoc ((∂t ^ i) f) (coordTheta R),
    Superalgebra.IsSuperCommutative.mul_comm_koszul
      (specialDeriv_inl_pow_mem_grading hf i) coordTheta_mem_dpGrassmannGrading_one,
    (units_smul_mul _ _ _).1, mul_assoc, koszulSign_comm p 1,
    units_smul_comm_smul, smul_smul, hs2, one_smul, smul_sub, smul_sub, smul_neg]

private lemma grcBracketOdd_nablaPlus_term_b (w₁ w₂ : R) (n i : ℕ) (hi : i ≤ n) (bi : R)
    {p : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (g : DividedPowerGrassmann R 1 1) :
    (wittAction R (nablaPlus R) (bi • (koszulSign 1 p • (((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) g)))) +
      (w₁ + w₂ + (2 * n + 1 : ℕ)) •
        (coordTheta R * (bi • (koszulSign 1 p • (((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) g)))))) +
    bi • (koszulSign 1 (p + 1) •
      (((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) * Dθ ((∂t ^ (n - i)) g))) +
    koszulSign 1 p • (bi • (koszulSign 1 p •
      (((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) (contactDensityAction R w₂ (coordTTheta R) g))))) =
      -(bi • ((w₂ + ((n - i : ℕ) : R)) • (((∂t ^ i) f) * ((∂t ^ (n - i)) g)))) +
      bi • ((i : R) • (koszulSign 1 p • (Dθ ((∂t ^ (i - 1)) f) * Dθ ((∂t ^ (n - i)) g)))) := by
  have hwt : w₁ + ((2 * i : ℕ) : R) + (w₂ + ((2 * (n - i) + 1 : ℕ) : R)) =
      w₁ + (w₂ + ((2 * n + 1 : ℕ) : R)) := by
    have hni : ((i + (n - i) : ℕ) : R) = (n : R) := congrArg Nat.cast (Nat.add_sub_of_le hi)
    push_cast at hni ⊢; linear_combination 2 * hni
  rw [grcBracketOdd_nablaPlus_term_b1 w₁ w₂ n i bi hf g,
    grcBracketOdd_nablaPlus_term_b2 w₁ i n bi p f g,
    grcBracketOdd_nablaPlus_term_b3 w₂ n i bi hf g, ← hwt, add_smul, smul_add]
  abel

/-- `∇_+ = K_{tθ}` equivariance of `grcBracketOdd`: when `(a, b)` satisfies
`IsOddGRCCoeffs w₁ w₂ n a b`, `grcBracketOdd R n a b` intertwines the `∇_+`-actions on
`F_{w₁} ⊗ F_{w₂}` and `F_{w₁ + w₂ + 2n + 1}`. -/
theorem grcBracketOdd_nablaPlus_equivariant (w₁ w₂ : R) (n : ℕ) (a b : ℕ → R)
    (hab : IsOddGRCCoeffs w₁ w₂ n a b)
    {p : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R (w₁ + w₂ + (2 * n + 1 : ℕ)) (coordTTheta R)
        (grcBracketOdd R n a b f g) +
      grcBracketOdd R n a b (contactDensityAction R w₁ (coordTTheta R) f) g +
      koszulSign 1 p •
        grcBracketOdd R n a b f (contactDensityAction R w₂ (coordTTheta R) g) = 0 := by
  have hnp_mem : contactDensityAction R w₁ (coordTTheta R) f ∈
      dpGrassmannGrading R 1 1 (p + 1) := by
    rw [add_comm p 1]
    exact contactDensityAction_mem_grading w₁ coordTTheta_mem_dpGrassmannGrading_one hf
  have hsum_cancel :
      (∑ i ∈ Finset.range (n + 1),
        (-(a i • (((n - i : ℕ) : R) • (koszulSign 1 p •
          (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - i - 1)) g))))) +
        b i • ((i : R) • (koszulSign 1 p •
          (Dθ ((∂t ^ (i - 1)) f) * Dθ ((∂t ^ (n - i)) g)))))) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.cast_zero, zero_smul, smul_zero, add_zero, Nat.add_sub_cancel]
    rw [neg_add_eq_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hsub1 : n - i - 1 = n - 1 - i := by omega
    have hsub2 : n - (i + 1) = n - 1 - i := by omega
    rw [hsub1, hsub2, smul_smul, smul_smul, mul_comm (a i), mul_comm (b (i + 1)), hab.2 i hi]
  rw [grcBracketOdd_apply_of_mem hf, grcBracketOdd_apply_of_mem hnp_mem,
    grcBracketOdd_apply_of_mem hf, contactDensityAction_coordTTheta, map_sum, Finset.mul_sum,
    Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hsum_cancel]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  have ha := grcBracketOdd_nablaPlus_term_a w₁ w₂ n i hi (a i) hf g
  have hb := grcBracketOdd_nablaPlus_term_b w₁ w₂ n i hi (b i) hf g
  have hab_i : -(a i • ((w₁ + (i : R)) • (((∂t ^ i) f) * ((∂t ^ (n - i)) g)))) -
      b i • ((w₂ + ((n - i : ℕ) : R)) • (((∂t ^ i) f) * ((∂t ^ (n - i)) g))) = 0 := by
    rw [smul_smul, smul_smul, ← neg_smul, sub_eq_add_neg, ← neg_smul, ← add_smul,
      mul_comm (a i), mul_comm (b i), ← neg_add, hab.1 i hi, neg_zero, zero_smul]
  have htot := congrArg₂ (· + ·) ha hb
  simp only [map_add, mul_add, smul_add] at htot ⊢
  calc
    _ = (wittAction R (nablaPlus R) (a i • (Dθ ((∂t ^ i) f) * ((∂t ^ (n - i)) g))) +
          (w₁ + w₂ + (2 * n + 1 : ℕ)) •
            (coordTheta R * a i • (Dθ ((∂t ^ i) f) * ((∂t ^ (n - i)) g))) +
          a i • (Dθ ((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) *
            ((∂t ^ (n - i)) g)) +
          koszulSign 1 p • a i • (Dθ ((∂t ^ i) f) *
            ((∂t ^ (n - i)) (contactDensityAction R w₂ (coordTTheta R) g)))) +
        (wittAction R (nablaPlus R)
            (b i • (koszulSign 1 p • (((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) g)))) +
          (w₁ + w₂ + (2 * n + 1 : ℕ)) •
            (coordTheta R *
              b i • (koszulSign 1 p • (((∂t ^ i) f) * Dθ ((∂t ^ (n - i)) g)))) +
          b i • (koszulSign 1 (p + 1) •
            (((∂t ^ i) (contactDensityAction R w₁ (coordTTheta R) f)) *
              Dθ ((∂t ^ (n - i)) g))) +
          koszulSign 1 p • b i • (koszulSign 1 p • (((∂t ^ i) f) *
            Dθ ((∂t ^ (n - i)) (contactDensityAction R w₂ (coordTTheta R) g))))) := by
      abel
    _ = (-(a i • ((w₁ + (i : R)) • (((∂t ^ i) f) * ((∂t ^ (n - i)) g)))) -
          b i • ((w₂ + ((n - i : ℕ) : R)) • (((∂t ^ i) f) * ((∂t ^ (n - i)) g)))) +
        (-(a i • (((n - i : ℕ) : R) • (koszulSign 1 p •
            (Dθ ((∂t ^ i) f) * Dθ ((∂t ^ (n - i - 1)) g))))) +
          b i • ((i : R) • (koszulSign 1 p •
            (Dθ ((∂t ^ (i - 1)) f) * Dθ ((∂t ^ (n - i)) g))))) := by
      rw [htot]; abel
    _ = _ := by rw [hab_i, zero_add]


end GRCOddBracketAPI

end GRCOddBrackets

end Papers.arxiv_2603_08280
end
