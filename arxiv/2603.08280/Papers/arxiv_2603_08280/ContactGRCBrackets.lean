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

public import Papers.arxiv_2603_08280.ContactGRCOperators
public import Papers.arxiv_2603_08280.ContactSingularVectors

/-!
# Singular-Vector-to-GRC Bridge, Full $\mathfrak{osp}(1|2)$-Equivariance, and Star Products

Formalization of `Theorem \ref{ThGRC2}` (full $\mathfrak{osp}(1|2)$-equivariance, necessity
converses, and the bridge from Section 2.2 singular vectors to GRC operators), `Example \ref{Ex1}`
(eqs. `\eqref{10}`, `\eqref{11}`), and Section 2.3 (eq. `\eqref{A11}`) of V. Bovdi and D. Leites,
*Gordan-Rankin-Cohen operators on the spaces of weighted densities in superdimension $1\vert 1$*
(`arXiv:2603.08280v2`, 2026-04-27), proved under standard Lean axioms.

## Main declarations

- `grcBracketEven_osp12_equivariant`, `grcBracketEven_osp12Submodule_equivariant`,
  `isEvenGRCCoeffs_of_nablaPlus_equivariant`, `grcBracketEven_osp12_equivariant_iff`,
  `grcBracketOdd_osp12_equivariant`, `grcBracketOdd_osp12Submodule_equivariant`,
  `isOddGRCCoeffs_of_nablaPlus_equivariant`, `grcBracketOdd_osp12_equivariant_iff`: full
  $\mathfrak{osp}(1|2)$-equivariance (`osp12Submodule R`) and necessity-converse `↔`
  characterizations of the even and odd GRC operators (`Theorem \ref{ThGRC2}`).
- `evenSingular_iff_isEvenGRCCoeffs`, `evenSingular_induces_osp12_equivariant_grc`,
  `undoubled_even_grc_not_nablaPlus_equivariant`, `fullOddSingular_iff_isOddGRCCoeffs`,
  `fullOddSingular_induces_osp12_equivariant_grc`, `oddSingular_imp_isOddGRCCoeffs`: direct
  correspondence between $\mathfrak{osp}(1|2)$-singular vectors of weights $(-\mu_1, -\mu_2) =
  (w_1, w_2)$ and $\mathfrak{osp}(1|2)$-equivariant GRC operators (`Theorem \ref{ThGRC2}`),
  including the factor-of-$2$ normalization on $c_i$ in the even case.
- `grcBracketOne`, `grcBracketOneGraded`, `dThetaOp_k11_equivariant`,
  `grcBracketOneGraded_k11_equivariant`, `grcBracketOne_k11_equivariant`,
  `grcBracketOne_k11_even_equivariant`: full $\mathfrak{k}(1|1)$-equivariance of the first-order
  GRC bracket $\llbracket f, g\rrbracket_1 = a D_\theta(f) g + (-1)^{p(f)} b f D_\theta(g) :
  \mathcal{F}_0 \otimes \mathcal{F}_0 \to \mathcal{F}_1$ (`Example \ref{Ex1}`, eqs.
  `\eqref{10}`, `\eqref{11}`), for arbitrary $(a, b)$ and both parities (`grcBracketOneGraded`),
  matching `grcBracketOne` on even $f \in \Lambda_0$.
- `ContactDensityDirectSum`, `tDegreeBound`, `contactEvenStarProduct`, `contactOddStarProduct`,
  `IsAssociativeContactStarProduct`, `IsAssociativeOddContactStarProduct`,
  `isAssociativeContactStarProduct_zero_order`: formalization of the associative star-product
  problem (`\eqref{A11}`) on $\mathcal{F}_\bullet = \bigoplus_w \mathcal{F}_w$ and
  $\Pi(\mathcal{F}_\bullet)$.
-/

public section

namespace Papers.arxiv_2603_08280

/-! ### `Example \ref{Ex1}`: Full $\mathfrak{k}(1|1)$-Invariance (`\eqref{10}`, `\eqref{11}`) -/

section ExampleOne

open Superalgebra LieSuperalgebra

private lemma units_smul_mul {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) ∧ a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_comm_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u : ℤˣ) (c : R) (x : M) : u • (c • x) = c • (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_eq {M : Type*} [AddCommGroup M] (u : ℤˣ) (x : M) :
    u • x = (u : ℤ) • x := rfl

private lemma wittAction_contactVectorField_apply_of_mem {R : Type*} [CommRing R] {c : ZMod 2}
    {u : DividedPowerGrassmann R 1 1} (hu : u ∈ dpGrassmannGrading R 1 1 c)
    (v : DividedPowerGrassmann R 1 1) :
    wittAction R (contactVectorField R 1 u) v =
      ((2 : R) • u - oddEulerOp R 1 u) * specialDeriv R (Sum.inl 0) v +
        koszulSign c 1 • (dThetaOp R u * specialDeriv R (Sum.inr 0) v) := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [wittAction_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_singleton, hdef0, contactVectorField_apply_inl,
    contactVectorField_apply_inr_of_mem hu 0, neg_mul, (units_smul_mul _ _ _).1,
    sub_eq_add_neg]
  have hd : -(specialDeriv R (Sum.inr 0) u - coordTheta R * specialDeriv R (Sum.inl 0) u) =
      dThetaOp R u := by rw [dThetaOp_apply]; abel
  rw [← smul_neg, ← neg_mul, ← coordTheta_def, hd]

/-- First-order GRC bracket `⟦f, g⟧_1 = a D_θ(f) g + b f D_θ(g)`. -/
noncomputable def grcBracketOne (R : Type*) [CommRing R] (a b : R)
    (f g : DividedPowerGrassmann R 1 1) : DividedPowerGrassmann R 1 1 :=
  a • (dThetaOp R f * g) + b • (f * dThetaOp R g)

/-- `ZMod 2`-graded bilinear version of `grcBracketOne` including the Koszul sign `(-1)^{p(f)}`
on `f * D_θ(g)` so that `k(1|1)`-equivariance holds for both even and odd inputs. -/
noncomputable def grcBracketOneGraded (R : Type*) [CommRing R] (a b : R) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1 :=
  LinearMap.mk₂ R
    (fun f g ↦
      a • (dThetaOp R f * g) +
        b • (proj (dpGrassmannGrading R 1 1) 0 f * dThetaOp R g +
          koszulSign 1 1 • (proj (dpGrassmannGrading R 1 1) 1 f * dThetaOp R g)))
    (fun _ _ _ ↦ by simp only [map_add, add_mul, smul_add]; abel)
    (fun r f g ↦ by
      simp only [map_smul, smul_mul_assoc, smul_add, smul_comm a r, smul_comm b r,
        units_smul_comm_smul])
    (fun _ _ _ ↦ by simp only [map_add, mul_add, smul_add]; abel)
    (fun r f g ↦ by
      simp only [map_smul, mul_smul_comm, smul_add, smul_comm a r, smul_comm b r,
        units_smul_comm_smul])

section ExampleOneAPI
variable {R : Type*} [CommRing R]

theorem grcBracketOne_def (a b : R) (f g : DividedPowerGrassmann R 1 1) :
    grcBracketOne R a b f g = a • (dThetaOp R f * g) + b • (f * dThetaOp R g) := by rfl

theorem grcBracketOneGraded_apply_of_mem {p : ZMod 2} {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (a b : R) (g : DividedPowerGrassmann R 1 1) :
    grcBracketOneGraded R a b f g =
      a • (dThetaOp R f * g) + b • (koszulSign 1 p • (f * dThetaOp R g)) := by
  dsimp only [grcBracketOneGraded, LinearMap.mk₂_apply]
  congr 2
  rcases eq_zero_or_eq_one p with rfl | rfl
  · rw [proj_of_mem_same _ hf, proj_of_mem_ne _ hf (by decide), zero_mul, smul_zero, add_zero,
      koszulSign_zero_right, one_smul]
  · rw [proj_of_mem_ne _ hf (by decide), proj_of_mem_same _ hf, zero_mul, zero_add]

theorem grcBracketOne_eq_grcBracketOneGraded_of_mem_zero {f : DividedPowerGrassmann R 1 1}
    (hf : f ∈ dpGrassmannGrading R 1 1 0) (a b : R) (g : DividedPowerGrassmann R 1 1) :
    grcBracketOne R a b f g = grcBracketOneGraded R a b f g := by
  rw [grcBracketOne_def, grcBracketOneGraded_apply_of_mem hf, koszulSign_zero_right, one_smul]

theorem grcBracketOne_eq_grcBracketOdd_zero {K : Type*} [Field K]
    {f : DividedPowerGrassmann K 1 1} (hf : f ∈ dpGrassmannGrading K 1 1 0)
    (a b : K) (g : DividedPowerGrassmann K 1 1) :
    grcBracketOdd K 0 (fun _ ↦ a) (fun _ ↦ b) f g = grcBracketOne K a b f g := by
  rw [grcBracketOdd_apply_of_mem_zero hf, Finset.range_one, Finset.sum_singleton, pow_zero,
    one_apply_eq_self, one_apply_eq_self, grcBracketOne_def]

private lemma dThetaOp_oddEulerOp_add (u : DividedPowerGrassmann R 1 1) :
    dThetaOp R (oddEulerOp R 1 u) + oddEulerOp R 1 (dThetaOp R u) = dThetaOp R u := by
  have hE1 : oddEulerOp R 1 u = coordTheta R * specialDeriv R (Sum.inr 0) u := by
    rw [oddEulerOp_apply, Finset.univ_unique, Finset.sum_singleton]; rfl
  have hE2 : oddEulerOp R 1 (dThetaOp R u) =
      coordTheta R * specialDeriv R (Sum.inr 0) (dThetaOp R u) := by
    rw [oddEulerOp_apply, Finset.univ_unique, Finset.sum_singleton]; rfl
  rw [hE1, hE2, dThetaOp_mul coordTheta_mem_dpGrassmannGrading_one, dThetaOp_coordTheta,
    koszulSign_one_one, Units.neg_smul, one_smul, neg_one_mul, dThetaOp_apply, dThetaOp_apply]
  have hdθ_dt : specialDeriv R (Sum.inr 0) (coordTheta R * specialDeriv R (Sum.inl 0) u) =
      specialDeriv R (Sum.inl 0) u -
        coordTheta R * specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) u) := by
    have hleib := (isSuperderivation_specialDeriv R (Sum.inr 0)).leibniz
      coordTheta_mem_dpGrassmannGrading_one (specialDeriv R (Sum.inl 0) u)
    rw [coordTheta_def, specialDeriv_genVar, varParity_inr] at hleib
    simp only [↓reduceIte, one_mul, koszulSign_one_one, Units.neg_smul, one_smul] at hleib
    rw [← coordTheta_def] at hleib
    rw [hleib]; abel
  have hdθ_dθ : specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inr 0) u) = 0 :=
    specialDeriv_inr_self 0 u
  have hcomm := specialDeriv_comp_comm R (Sum.inr 0) (Sum.inl 0) u
  simp only [varParity_inr, varParity_inl, koszulSign_zero_right, one_smul] at hcomm
  rw [map_sub, hdθ_dt, hdθ_dθ, sub_zero, sub_zero,
    mul_sub, hcomm, ← mul_assoc, coordTheta_def, genVar_inr_mul_self, zero_mul,
    neg_zero, add_zero, ← coordTheta_def]
  abel

private lemma koszulSign_assoc_1_c_p (c p : ZMod 2) :
    koszulSign 1 c * koszulSign c p = koszulSign c (p + 1) := by
  rcases eq_zero_or_eq_one c with rfl | rfl <;>
    rcases eq_zero_or_eq_one p with rfl | rfl <;> decide

private lemma koszulSign_1_add_cancel (c p : ZMod 2) :
    koszulSign 1 c * koszulSign 1 (p + c) = koszulSign 1 p := by
  rcases eq_zero_or_eq_one c with rfl | rfl <;>
    rcases eq_zero_or_eq_one p with rfl | rfl <;> decide

private lemma koszulSign_triple_comm (c p : ZMod 2) :
    koszulSign 1 c * (koszulSign c p * koszulSign 1 p) =
      (koszulSign 1 p * koszulSign c p) * koszulSign 1 c := by
  rcases eq_zero_or_eq_one c with rfl | rfl <;>
    rcases eq_zero_or_eq_one p with rfl | rfl <;> decide

private lemma dThetaOp_specialDeriv_inr_add (u : DividedPowerGrassmann R 1 1) :
    dThetaOp R (specialDeriv R (Sum.inr 0) u) +
      specialDeriv R (Sum.inr 0) (dThetaOp R u) =
      specialDeriv R (Sum.inl 0) u := by
  rw [dThetaOp_apply, dThetaOp_apply, map_sub]
  have hdθ_dt : specialDeriv R (Sum.inr 0) (coordTheta R * specialDeriv R (Sum.inl 0) u) =
      specialDeriv R (Sum.inl 0) u -
        coordTheta R * specialDeriv R (Sum.inr 0) (specialDeriv R (Sum.inl 0) u) := by
    have hleib := (isSuperderivation_specialDeriv R (Sum.inr 0)).leibniz
      coordTheta_mem_dpGrassmannGrading_one (specialDeriv R (Sum.inl 0) u)
    rw [coordTheta_def, specialDeriv_genVar, varParity_inr] at hleib
    simp only [↓reduceIte, one_mul, koszulSign_one_one, Units.neg_smul, one_smul] at hleib
    rw [← coordTheta_def] at hleib
    rw [hleib]; abel
  have hcomm := specialDeriv_comp_comm R (Sum.inr 0) (Sum.inl 0) u
  simp only [varParity_inr, varParity_inl, koszulSign_zero_right, one_smul] at hcomm
  rw [hdθ_dt, specialDeriv_inr_self, sub_zero, sub_zero, hcomm]
  abel

/-- Fundamental `k(1|1)`-intertwining law for `D_θ : F_0 → F_1`: for every `h ∈ Λ_c` and
`u ∈ Λ_R(1, 1)`, `ρ_1(h)(D_θ u) = (-1)^c D_θ(ρ_0(h) u)`. -/
theorem dThetaOp_k11_equivariant {c : ZMod 2} {h : DividedPowerGrassmann R 1 1}
    (hh : h ∈ dpGrassmannGrading R 1 1 c) (u : DividedPowerGrassmann R 1 1) :
    contactDensityAction R 1 h (dThetaOp R u) =
      koszulSign 1 c • dThetaOp R (contactDensityAction R 0 h u) := by
  rw [contactDensityAction_apply, contactDensityAction_apply, one_smul, zero_smul, add_zero,
    wittAction_contactVectorField_apply_of_mem hh (dThetaOp R u),
    wittAction_contactVectorField_apply_of_mem hh u, map_add]
  conv_rhs =>
    rw [units_smul_eq (koszulSign c 1), map_zsmul (dThetaOp R), ← units_smul_eq]
  have hEh : (2 : R) • h - oddEulerOp R 1 h ∈ dpGrassmannGrading R 1 1 c :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hh) (oddEulerOp_mem_grading hh)
  rw [dThetaOp_mul hEh, dThetaOp_mul (dThetaOp_mem_grading hh), dThetaOp_dThetaOp,
    dThetaOp_specialDeriv_inl]
  have hDE : dThetaOp R ((2 : R) • h - oddEulerOp R 1 h) =
      dThetaOp R h + oddEulerOp R 1 (dThetaOp R h) := by
    rw [map_sub, map_smul, two_smul,
      eq_sub_of_add_eq (dThetaOp_oddEulerOp_add h)]
    abel
  have hEd : oddEulerOp R 1 (dThetaOp R h) =
      coordTheta R * specialDeriv R (Sum.inl 0) h := by
    have h1 := eq_sub_of_add_eq (dThetaOp_oddEulerOp_add h)
    have hE1 : oddEulerOp R 1 h = coordTheta R * specialDeriv R (Sum.inr 0) h := by
      rw [oddEulerOp_apply, Finset.univ_unique, Finset.sum_singleton]; rfl
    rw [hE1, dThetaOp_mul coordTheta_mem_dpGrassmannGrading_one, dThetaOp_coordTheta,
      koszulSign_one_one, Units.neg_smul, one_smul, neg_one_mul, dThetaOp_apply,
      specialDeriv_inr_self, sub_zero, ← mul_assoc, coordTheta_def, genVar_inr_mul_self,
      zero_mul, neg_zero, add_zero] at h1
    calc
      oddEulerOp R 1 (dThetaOp R h)
        = dThetaOp R h - (dThetaOp R h - oddEulerOp R 1 (dThetaOp R h)) := by abel
      _ = dThetaOp R h - -(specialDeriv R (Sum.inr 0) h) := by rw [← h1]
      _ = coordTheta R * specialDeriv R (Sum.inl 0) h := by rw [dThetaOp_apply]; abel
  have hdθ_u : dThetaOp R (specialDeriv R (Sum.inr 0) u) =
      specialDeriv R (Sum.inl 0) u - specialDeriv R (Sum.inr 0) (dThetaOp R u) :=
    eq_sub_of_add_eq (dThetaOp_specialDeriv_inr_add u)
  rw [hDE, hEd, hdθ_u, add_mul, mul_sub, neg_mul]
  simp only [smul_add, smul_neg, smul_smul]
  have hdt_h : specialDeriv R (Sum.inl 0) h ∈ dpGrassmannGrading R 1 1 c := by
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hh
  have hθ_dt : (coordTheta R * specialDeriv R (Sum.inl 0) h) * specialDeriv R (Sum.inl 0) u =
      koszulSign 1 c • (specialDeriv R (Sum.inl 0) h *
        (coordTheta R * specialDeriv R (Sum.inl 0) u)) := by
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul
        coordTheta_mem_dpGrassmannGrading_one hdt_h,
      (units_smul_mul _ _ _).1, mul_assoc]
  have hs1 : koszulSign 1 c * koszulSign 1 c = 1 := koszulSign_mul_self 1 c
  have hs2 : koszulSign 1 c * koszulSign c 1 = 1 := by
    rw [koszulSign_comm c 1, koszulSign_mul_self]
  have hs3 : koszulSign 1 c * (koszulSign c 1 * koszulSign 1 (c + 1)) = -koszulSign 1 c := by
    rcases eq_zero_or_eq_one c with rfl | rfl <;> decide
  rw [hθ_dt, smul_smul, hs1, hs2, hs3, one_smul, Units.neg_smul, one_smul,
    dThetaOp_apply, mul_sub, one_smul, koszulSign_comm c 1]
  rcases eq_zero_or_eq_one c with rfl | rfl <;>
    simp only [koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul] <;>
    abel

/-- Full `k(1|1)`-equivariance of `grcBracketOneGraded R a b : F_0 ⊗ F_0 → F_1`. -/
theorem grcBracketOneGraded_k11_equivariant {c p : ZMod 2}
    {h f : DividedPowerGrassmann R 1 1}
    (hh : h ∈ dpGrassmannGrading R 1 1 c) (hf : f ∈ dpGrassmannGrading R 1 1 p)
    (a b : R) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R 1 h (grcBracketOneGraded R a b f g) =
      koszulSign 1 c •
        (grcBracketOneGraded R a b (contactDensityAction R 0 h f) g +
          koszulSign c p • grcBracketOneGraded R a b f (contactDensityAction R 0 h g)) := by
  have h0f : contactDensityAction R 0 h f ∈ dpGrassmannGrading R 1 1 (p + c) := by
    rw [add_comm p c]
    exact contactDensityAction_mem_grading 0 hh hf
  have hKh := isSuperderivation_wittAction (R := R) (m := 1) (n := 1) (d := c)
    (contactVectorField_mem_wittGrading (a := c) hh)
  have hdt_h : specialDeriv R (Sum.inl 0) h ∈ dpGrassmannGrading R 1 1 c := by
    simpa [varParity_inl] using (isSuperderivation_specialDeriv R (Sum.inl 0)).map_mem hh
  set Kf := wittAction R (contactVectorField R 1 h) f
  set Kg := wittAction R (contactVectorField R 1 h) g
  set dth := specialDeriv R (Sum.inl 0) h
  set Dθf := dThetaOp R f
  set Dθg := dThetaOp R g
  have hd_f : wittAction R (contactVectorField R 1 h) Dθf =
      koszulSign 1 c • dThetaOp R Kf - dth * Dθf := by
    have h1 := dThetaOp_k11_equivariant hh f
    rw [contactDensityAction_apply, contactDensityAction_apply, one_smul, zero_smul, add_zero]
      at h1
    exact eq_sub_of_add_eq h1
  have hd_g : wittAction R (contactVectorField R 1 h) Dθg =
      koszulSign 1 c • dThetaOp R Kg - dth * Dθg := by
    have h1 := dThetaOp_k11_equivariant hh g
    rw [contactDensityAction_apply, contactDensityAction_apply, one_smul, zero_smul, add_zero]
      at h1
    exact eq_sub_of_add_eq h1
  have hcomm_df : dth * (Dθf * g) = koszulSign c (p + 1) • (Dθf * (dth * g)) := by
    rw [← mul_assoc,
      Superalgebra.IsSuperCommutative.mul_comm_koszul hdt_h (dThetaOp_mem_grading hf),
      (units_smul_mul _ _ _).1, mul_assoc]
  have hcomm_f : dth * (f * Dθg) = koszulSign c p • (f * (dth * Dθg)) := by
    rw [← mul_assoc, Superalgebra.IsSuperCommutative.mul_comm_koszul hdt_h hf,
      (units_smul_mul _ _ _).1, mul_assoc]
  have hLHS : contactDensityAction R 1 h (grcBracketOneGraded R a b f g) =
      a • koszulSign 1 c • (dThetaOp R Kf * g) +
      a • koszulSign c (p + 1) • (Dθf * Kg) +
      b • koszulSign 1 p • (Kf * Dθg) +
      b • ((koszulSign 1 p * koszulSign c p) * koszulSign 1 c) •
        (f * dThetaOp R Kg) := by
    rw [grcBracketOneGraded_apply_of_mem hf, contactDensityAction_apply, one_smul,
      map_add, map_smul, map_smul,
      units_smul_eq (koszulSign 1 p), map_zsmul (wittAction R (contactVectorField R 1 h)),
      ← units_smul_eq, hKh.leibniz (dThetaOp_mem_grading hf), hKh.leibniz hf]
    change a • (wittAction R (contactVectorField R 1 h) Dθf * g +
        koszulSign c (p + 1) • (Dθf * Kg)) +
      b • koszulSign 1 p • (Kf * Dθg + koszulSign c p • (f *
        wittAction R (contactVectorField R 1 h) Dθg)) +
      dth * (a • (Dθf * g) + b • koszulSign 1 p • (f * Dθg)) = _
    rw [hd_f, hd_g, sub_mul, mul_sub, mul_add,
      mul_smul_comm a dth, mul_smul_comm b dth,
      (units_smul_mul (koszulSign 1 p) dth (f * Dθg)).2,
      hcomm_df, hcomm_f]
    simp only [smul_add, smul_sub, smul_smul]
    rw [(units_smul_mul _ _ _).1,
      (units_smul_mul (koszulSign 1 c) f (dThetaOp R Kg)).2,
      smul_smul, mul_assoc dth, hcomm_df]
    abel
  have hRHS : koszulSign 1 c •
        (grcBracketOneGraded R a b (contactDensityAction R 0 h f) g +
          koszulSign c p • grcBracketOneGraded R a b f (contactDensityAction R 0 h g)) =
      a • koszulSign 1 c • (dThetaOp R Kf * g) +
      a • koszulSign c (p + 1) • (Dθf * Kg) +
      b • koszulSign 1 p • (Kf * Dθg) +
      b • ((koszulSign 1 p * koszulSign c p) * koszulSign 1 c) •
        (f * dThetaOp R Kg) := by
    rw [grcBracketOneGraded_apply_of_mem h0f, grcBracketOneGraded_apply_of_mem hf,
      contactDensityAction_apply, contactDensityAction_apply, zero_smul, zero_smul,
      add_zero, add_zero]
    simp only [smul_add, smul_smul, units_smul_comm_smul]
    rw [koszulSign_assoc_1_c_p, koszulSign_1_add_cancel, koszulSign_triple_comm]
    abel
  rw [hLHS, hRHS]

/-- Full `k(1|1)`-equivariance of `grcBracketOne R a 0 : F_0 ⊗ F_0 → F_1` on even functions
`f ∈ Λ_0` for all `h ∈ Λ_c` and `g`. -/
theorem grcBracketOne_k11_equivariant {c : ZMod 2} {h f : DividedPowerGrassmann R 1 1}
    (hh : h ∈ dpGrassmannGrading R 1 1 c) (hf : f ∈ dpGrassmannGrading R 1 1 0)
    (a : R) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R 1 h (grcBracketOne R a 0 f g) =
      koszulSign 1 c •
        (grcBracketOne R a 0 (contactDensityAction R 0 h f) g +
          grcBracketOne R a 0 f (contactDensityAction R 0 h g)) := by
  have h0f : contactDensityAction R 0 h f ∈ dpGrassmannGrading R 1 1 c := by
    simpa using contactDensityAction_mem_grading 0 hh hf
  rw [grcBracketOne_eq_grcBracketOneGraded_of_mem_zero hf,
    grcBracketOneGraded_k11_equivariant hh hf, koszulSign_zero_right, one_smul,
    grcBracketOne_eq_grcBracketOneGraded_of_mem_zero hf,
    grcBracketOneGraded_apply_of_mem h0f, grcBracketOne_def, zero_smul, add_zero]
  simp only [smul_add, zero_smul, add_zero]

/-- Even `k(1|1)_0`-equivariance of `grcBracketOne R a b : F_0 ⊗ F_0 → F_1` for arbitrary
`(a, b)` on even functions `f ∈ Λ_0`. -/
theorem grcBracketOne_k11_even_equivariant {h f : DividedPowerGrassmann R 1 1}
    (hh : h ∈ dpGrassmannGrading R 1 1 0) (hf : f ∈ dpGrassmannGrading R 1 1 0)
    (a b : R) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R 1 h (grcBracketOne R a b f g) =
      grcBracketOne R a b (contactDensityAction R 0 h f) g +
        grcBracketOne R a b f (contactDensityAction R 0 h g) := by
  have h0f : contactDensityAction R 0 h f ∈ dpGrassmannGrading R 1 1 0 := by
    simpa using contactDensityAction_mem_grading 0 hh hf
  have h1 := grcBracketOneGraded_k11_equivariant hh hf a b g
  rw [koszulSign_zero_right, koszulSign_zero_right, one_smul, one_smul,
    ← grcBracketOne_eq_grcBracketOneGraded_of_mem_zero hf,
    ← grcBracketOne_eq_grcBracketOneGraded_of_mem_zero h0f,
    ← grcBracketOne_eq_grcBracketOneGraded_of_mem_zero hf] at h1
  exact h1

end ExampleOneAPI

end ExampleOne

/-! ### `Theorem \ref{ThGRC2}`: Singular-Vector Bridge & Full $\mathfrak{osp}(1|2)$-Equivariance -/

section Osp12GRCBridge

open Superalgebra LieSuperalgebra

private lemma map_units_smul_linear {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (L : M →ₗ[R] N) (u : ℤˣ) (x : M) :
    L (u • x) = u • L x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bilinear_sub_units_smul_left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] M) (x y z : M) (u : ℤˣ) :
    B (x - u • y) z = B x z - u • B y z := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bilinear_sub_units_smul_right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] M) (z x y : M) (u : ℤˣ) :
    B z (x - u • y) = B z x - u • B z y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma koszul_bracket_cancel {G : Type*} [AddCommGroup G] (d c₁ c₂ p : ZMod 2)
    (x₁₂ x₂₁ m₁₂ m₂₁ y₁₂ y₂₁ : G) :
    koszulSign d c₂ •
        (koszulSign d c₁ • (x₁₂ + koszulSign c₁ (c₂ + p) • m₂₁) +
          koszulSign c₂ p • (koszulSign d c₁ • (m₁₂ + koszulSign c₁ p • y₁₂))) -
      koszulSign c₁ c₂ •
        (koszulSign d c₁ •
          (koszulSign d c₂ • (x₂₁ + koszulSign c₂ (c₁ + p) • m₁₂) +
            koszulSign c₁ p • (koszulSign d c₂ • (m₂₁ + koszulSign c₂ p • y₂₁)))) =
    koszulSign d (c₁ + c₂) •
      ((x₁₂ - koszulSign c₁ c₂ • x₂₁) +
        koszulSign (c₁ + c₂) p • (y₁₂ - koszulSign c₁ c₂ • y₂₁)) := by
  rcases eq_zero_or_eq_one d with rfl | rfl <;>
    rcases eq_zero_or_eq_one c₁ with rfl | rfl <;>
    rcases eq_zero_or_eq_one c₂ with rfl | rfl <;>
    rcases eq_zero_or_eq_one p with rfl | rfl <;>
    simp only [show (1 : ZMod 2) + 1 = 0 by decide, zero_add, add_zero,
      koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
      one_smul, Units.neg_smul] <;>
    abel

private def IsHomogeneousContactEquivariant {R : Type*} [CommRing R]
    (w₁ w₂ w₃ : R) (d c : ZMod 2)
    (B : DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1)
    (h : DividedPowerGrassmann R 1 1) : Prop :=
  ∀ {p : ZMod 2} {f : DividedPowerGrassmann R 1 1},
    f ∈ dpGrassmannGrading R 1 1 p →
    ∀ (g : DividedPowerGrassmann R 1 1),
      contactDensityAction R w₃ h (B f g) =
        koszulSign d c •
          (B (contactDensityAction R w₁ h f) g +
            koszulSign c p • B f (contactDensityAction R w₂ h g))

private lemma isHomogeneousContactEquivariant_zero {R : Type*} [CommRing R]
    (w₁ w₂ w₃ : R) (d c : ZMod 2)
    (B : DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1) :
    IsHomogeneousContactEquivariant w₁ w₂ w₃ d c B 0 :=
  fun _ _ ↦ by simp

private lemma isHomogeneousContactEquivariant_add {R : Type*} [CommRing R]
    {w₁ w₂ w₃ : R} {d c : ZMod 2}
    {B : DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1}
    {h₁ h₂ : DividedPowerGrassmann R 1 1}
    (H₁ : IsHomogeneousContactEquivariant w₁ w₂ w₃ d c B h₁)
    (H₂ : IsHomogeneousContactEquivariant w₁ w₂ w₃ d c B h₂) :
    IsHomogeneousContactEquivariant w₁ w₂ w₃ d c B (h₁ + h₂) :=
  fun hf g ↦ by
    simp only [map_add, LinearMap.add_apply, H₁ hf g, H₂ hf g, smul_add]
    abel

private lemma isHomogeneousContactEquivariant_smul {R : Type*} [CommRing R]
    {w₁ w₂ w₃ : R} {d c : ZMod 2}
    {B : DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1}
    (r : R) {h : DividedPowerGrassmann R 1 1}
    (H : IsHomogeneousContactEquivariant w₁ w₂ w₃ d c B h) :
    IsHomogeneousContactEquivariant w₁ w₂ w₃ d c B (r • h) :=
  fun {p _} hf g ↦ by
    have comm_dc : ∀ x : DividedPowerGrassmann R 1 1,
        koszulSign d c • (r • x) = r • (koszulSign d c • x) :=
      fun x ↦ by rcases Int.units_eq_one_or (koszulSign d c) with h0 | h0 <;> simp [h0]
    have comm_cp : ∀ x : DividedPowerGrassmann R 1 1,
        koszulSign c p • (r • x) = r • (koszulSign c p • x) :=
      fun x ↦ by rcases Int.units_eq_one_or (koszulSign c p) with h0 | h0 <;> simp [h0]
    simp only [map_smul, LinearMap.smul_apply, H hf g, comm_cp, ← smul_add, comm_dc]

private lemma isHomogeneousContactEquivariant_contactBracket {R : Type*} [CommRing R]
    {w₁ w₂ w₃ : R} {d c₁ c₂ : ZMod 2}
    {B : DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1}
    {h₁ h₂ : DividedPowerGrassmann R 1 1}
    (hh₁ : h₁ ∈ dpGrassmannGrading R 1 1 c₁) (hh₂ : h₂ ∈ dpGrassmannGrading R 1 1 c₂)
    (heq₁ : IsHomogeneousContactEquivariant w₁ w₂ w₃ d c₁ B h₁)
    (heq₂ : IsHomogeneousContactEquivariant w₁ w₂ w₃ d c₂ B h₂) :
    IsHomogeneousContactEquivariant w₁ w₂ w₃ d (c₁ + c₂) B (contactBracket R 1 h₁ h₂) := by
  intro p f hf g
  have hf₁ := contactDensityAction_mem_grading w₁ hh₁ hf
  have hf₂ := contactDensityAction_mem_grading w₁ hh₂ hf
  rw [contactDensityAction_bracket w₃ hh₁ hh₂ (B f g),
    heq₂ hf g, map_units_smul_linear, map_add, map_units_smul_linear,
    heq₁ hf₂ g, heq₁ hf (contactDensityAction R w₂ h₂ g),
    heq₁ hf g, map_units_smul_linear, map_add, map_units_smul_linear,
    heq₂ hf₁ g, heq₂ hf (contactDensityAction R w₂ h₁ g),
    contactDensityAction_bracket w₁ hh₁ hh₂ f,
    contactDensityAction_bracket w₂ hh₁ hh₂ g,
    bilinear_sub_units_smul_left, bilinear_sub_units_smul_right]
  exact koszul_bracket_cancel d c₁ c₂ p _ _ _ _ _ _

private lemma generator_proj_witness {R : Type*} [CommRing R]
    {w₁ w₂ w₃ : R} {opPar c₀ : ZMod 2}
    {B : DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1}
    {u : DividedPowerGrassmann R 1 1} (hu : u ∈ dpGrassmannGrading R 1 1 c₀)
    (heq : IsHomogeneousContactEquivariant w₁ w₂ w₃ opPar c₀ B u) (d : ZMod 2) :
    ∃ v ∈ dpGrassmannGrading R 1 1 d,
      contactVectorField R 1 v = proj (wittGrading R 1 1) d (contactVectorField R 1 u) ∧
      IsHomogeneousContactEquivariant w₁ w₂ w₃ opPar d B v := by
  have hKu := contactVectorField_mem_wittGrading hu
  by_cases hdc : d = c₀
  · subst hdc
    exact ⟨u, hu, (proj_of_mem_same _ hKu).symm, heq⟩
  · exact ⟨0, Submodule.zero_mem _,
      by rw [map_zero, proj_of_mem_ne _ hKu (Ne.symm hdc)],
      isHomogeneousContactEquivariant_zero w₁ w₂ w₃ opPar d B⟩

private lemma isHomogeneousContactEquivariant_of_nabla {R : Type*} [CommRing R] [Invertible (2 : R)]
    {w₁ w₂ w₃ : R} {opPar : ZMod 2}
    {B : DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1}
    (hθ : IsHomogeneousContactEquivariant w₁ w₂ w₃ opPar 1 B (coordTheta R))
    (htθ : IsHomogeneousContactEquivariant w₁ w₂ w₃ opPar 1 B (coordTTheta R))
    (d : ZMod 2) {X : WittSuperalgebra R 1 1} (hX : X ∈ osp12Submodule R) :
    ∃ v ∈ dpGrassmannGrading R 1 1 d,
      contactVectorField R 1 v = proj (wittGrading R 1 1) d X ∧
      IsHomogeneousContactEquivariant w₁ w₂ w₃ opPar d B v := by
  have h1 : IsHomogeneousContactEquivariant w₁ w₂ w₃ opPar 0 B 1 := by
    rw [← contactBracket_coordTheta_coordTheta, show (0 : ZMod 2) = 1 + 1 by decide]
    exact isHomogeneousContactEquivariant_contactBracket
      coordTheta_mem_dpGrassmannGrading_one coordTheta_mem_dpGrassmannGrading_one hθ hθ
  have ht : IsHomogeneousContactEquivariant w₁ w₂ w₃ opPar 0 B (coordT R) := by
    rw [← contactBracket_coordTTheta_coordTheta, show (0 : ZMod 2) = 1 + 1 by decide]
    exact isHomogeneousContactEquivariant_contactBracket
      coordTTheta_mem_dpGrassmannGrading_one coordTheta_mem_dpGrassmannGrading_one htθ hθ
  have ht2 : IsHomogeneousContactEquivariant w₁ w₂ w₃ opPar 0 B (coordTDiv2 R) := by
    rw [← invOf_smul_smul (2 : R) (coordTDiv2 R), ← contactBracket_coordTTheta_coordTTheta,
      show (0 : ZMod 2) = 1 + 1 by decide]
    exact isHomogeneousContactEquivariant_smul ⅟(2 : R)
      (isHomogeneousContactEquivariant_contactBracket
        coordTTheta_mem_dpGrassmannGrading_one coordTTheta_mem_dpGrassmannGrading_one htθ htθ)
  change X ∈ Submodule.span R
    {ospEvenNeg R, ospEvenCartan R, ospEvenPos R, nablaMinus R, nablaPlus R} at hX
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ (rfl | rfl | rfl | rfl | rfl)
    · rw [ospEvenNeg_def]; exact generator_proj_witness one_mem_dpGrassmannGrading_zero h1 d
    · rw [ospEvenCartan_def]; exact generator_proj_witness coordT_mem_dpGrassmannGrading_zero ht d
    · rw [ospEvenPos_def]; exact generator_proj_witness coordTDiv2_mem_dpGrassmannGrading_zero ht2 d
    · rw [nablaMinus_def]; exact generator_proj_witness coordTheta_mem_dpGrassmannGrading_one hθ d
    · rw [nablaPlus_def]; exact generator_proj_witness coordTTheta_mem_dpGrassmannGrading_one htθ d
  · exact ⟨0, Submodule.zero_mem _, by rw [map_zero, map_zero],
      isHomogeneousContactEquivariant_zero w₁ w₂ w₃ opPar d B⟩
  · rintro Y₁ Y₂ _ _ ⟨v₁, hv₁, hK₁, heq₁⟩ ⟨v₂, hv₂, hK₂, heq₂⟩
    exact ⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, by rw [map_add, map_add, hK₁, hK₂],
      isHomogeneousContactEquivariant_add heq₁ heq₂⟩
  · rintro r Y _ ⟨v, hv, hK, heq⟩
    exact ⟨r • v, Submodule.smul_mem _ r hv, by rw [map_smul, map_smul, hK],
      isHomogeneousContactEquivariant_smul r heq⟩

/-- Full `osp(1|2)`-equivariance of `grcBracketEven` for any homogeneous contact potential
`h ∈ Λ_d` with `K_h ∈ osp12Submodule R` when `(c, e)` satisfies `IsEvenGRCCoeffs`. -/
theorem grcBracketEven_osp12_equivariant {R : Type*} [Field R] [CharZero R]
    (w₁ w₂ : R) (n : ℕ) (c e : ℕ → R) (hce : IsEvenGRCCoeffs w₁ w₂ n c e)
    {d a : ZMod 2} {h f : DividedPowerGrassmann R 1 1}
    (hh : h ∈ dpGrassmannGrading R 1 1 d)
    (hX : contactVectorField R 1 h ∈ osp12Submodule R)
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R (w₁ + w₂ + (2 * n : ℕ)) h (grcBracketEven R n c e f g) =
      grcBracketEven R n c e (contactDensityAction R w₁ h f) g +
        koszulSign d a •
          grcBracketEven R n c e f (contactDensityAction R w₂ h g) := by
  let _ : Invertible (2 : R) := invertibleOfNonzero two_ne_zero
  have hθ : IsHomogeneousContactEquivariant w₁ w₂ (w₁ + w₂ + (2 * n : ℕ)) 0 1
      (grcBracketEven R n c e) (coordTheta R) := fun hf' g' ↦ by
    rw [koszulSign_zero_left, one_smul]
    exact grcBracketEven_nablaMinus_equivariant w₁ w₂ n c e hf' g'
  have htθ : IsHomogeneousContactEquivariant w₁ w₂ (w₁ + w₂ + (2 * n : ℕ)) 0 1
      (grcBracketEven R n c e) (coordTTheta R) := fun hf' g' ↦ by
    rw [koszulSign_zero_left, one_smul]
    exact grcBracketEven_nablaPlus_equivariant w₁ w₂ n c e hce hf' g'
  obtain ⟨v, _, hKv, heqv⟩ := isHomogeneousContactEquivariant_of_nabla hθ htθ d hX
  rw [proj_of_mem_same _ (contactVectorField_mem_wittGrading hh)] at hKv
  have hvh : v = h := contactVectorField_injective hKv
  subst hvh
  have hres := heqv hf g
  rw [koszulSign_zero_left, one_smul] at hres
  exact hres

/-- Full `osp(1|2)`-equivariance of `grcBracketEven` quantified directly over every homogeneous
vector field `X ∈ osp12Submodule R`. -/
theorem grcBracketEven_osp12Submodule_equivariant {R : Type*} [Field R] [CharZero R]
    (w₁ w₂ : R) (n : ℕ) (c e : ℕ → R) (hce : IsEvenGRCCoeffs w₁ w₂ n c e)
    {d a : ZMod 2} {X : WittSuperalgebra R 1 1}
    (hX : X ∈ osp12Submodule R) (hXd : X ∈ wittGrading R 1 1 d)
    {f : DividedPowerGrassmann R 1 1} (hf : f ∈ dpGrassmannGrading R 1 1 a)
    (g : DividedPowerGrassmann R 1 1) :
    (∃! h : DividedPowerGrassmann R 1 1, contactVectorField R 1 h = X) ∧
    ∀ h : DividedPowerGrassmann R 1 1, contactVectorField R 1 h = X →
      contactDensityAction R (w₁ + w₂ + (2 * n : ℕ)) h (grcBracketEven R n c e f g) =
        grcBracketEven R n c e (contactDensityAction R w₁ h f) g +
          koszulSign d a •
            grcBracketEven R n c e f (contactDensityAction R w₂ h g) := by
  let _ : Invertible (2 : R) := invertibleOfNonzero two_ne_zero
  have hθ : IsHomogeneousContactEquivariant w₁ w₂ (w₁ + w₂ + (2 * n : ℕ)) 0 1
      (grcBracketEven R n c e) (coordTheta R) := fun hf' g' ↦ by
    rw [koszulSign_zero_left, one_smul]
    exact grcBracketEven_nablaMinus_equivariant w₁ w₂ n c e hf' g'
  have htθ : IsHomogeneousContactEquivariant w₁ w₂ (w₁ + w₂ + (2 * n : ℕ)) 0 1
      (grcBracketEven R n c e) (coordTTheta R) := fun hf' g' ↦ by
    rw [koszulSign_zero_left, one_smul]
    exact grcBracketEven_nablaPlus_equivariant w₁ w₂ n c e hce hf' g'
  obtain ⟨v, hv, hKv, _⟩ := isHomogeneousContactEquivariant_of_nabla hθ htθ d hX
  rw [proj_of_mem_same _ hXd] at hKv
  refine ⟨⟨v, hKv, fun h hh ↦ contactVectorField_injective (hh.trans hKv.symm)⟩, fun h hh ↦ ?_⟩
  have hhv : h = v := contactVectorField_injective (hh.trans hKv.symm)
  subst hhv
  exact grcBracketEven_osp12_equivariant w₁ w₂ n c e hce hv (hKv.symm ▸ hX) hf g

/-- Full `osp(1|2)`-equivariance of `grcBracketOdd` for any homogeneous contact potential
`h ∈ Λ_d` with `K_h ∈ osp12Submodule R` when `(a, b)` satisfies `IsOddGRCCoeffs`. -/
theorem grcBracketOdd_osp12_equivariant {R : Type*} [Field R] [CharZero R]
    (w₁ w₂ : R) (n : ℕ) (a b : ℕ → R) (hab : IsOddGRCCoeffs w₁ w₂ n a b)
    {d p : ZMod 2} {h f : DividedPowerGrassmann R 1 1}
    (hh : h ∈ dpGrassmannGrading R 1 1 d)
    (hX : contactVectorField R 1 h ∈ osp12Submodule R)
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (g : DividedPowerGrassmann R 1 1) :
    contactDensityAction R (w₁ + w₂ + (2 * n + 1 : ℕ)) h (grcBracketOdd R n a b f g) =
      koszulSign 1 d •
        (grcBracketOdd R n a b (contactDensityAction R w₁ h f) g +
          koszulSign d p •
            grcBracketOdd R n a b f (contactDensityAction R w₂ h g)) := by
  let _ : Invertible (2 : R) := invertibleOfNonzero two_ne_zero
  have hθ : IsHomogeneousContactEquivariant w₁ w₂ (w₁ + w₂ + (2 * n + 1 : ℕ)) 1 1
      (grcBracketOdd R n a b) (coordTheta R) := fun hf' g' ↦ by
    have h0 := grcBracketOdd_nablaMinus_equivariant w₁ w₂ n a b hf' g'
    rw [add_assoc] at h0
    rw [koszulSign_one_one, Units.neg_smul, one_smul]
    exact eq_neg_of_add_eq_zero_left h0
  have htθ : IsHomogeneousContactEquivariant w₁ w₂ (w₁ + w₂ + (2 * n + 1 : ℕ)) 1 1
      (grcBracketOdd R n a b) (coordTTheta R) := fun hf' g' ↦ by
    have h0 := grcBracketOdd_nablaPlus_equivariant w₁ w₂ n a b hab hf' g'
    rw [add_assoc] at h0
    rw [koszulSign_one_one, Units.neg_smul, one_smul]
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨v, _, hKv, heqv⟩ := isHomogeneousContactEquivariant_of_nabla hθ htθ d hX
  rw [proj_of_mem_same _ (contactVectorField_mem_wittGrading hh)] at hKv
  have hvh : v = h := contactVectorField_injective hKv
  subst hvh
  exact heqv hf g

/-- Full `osp(1|2)`-equivariance of `grcBracketOdd` quantified directly over every homogeneous
vector field `X ∈ osp12Submodule R`. -/
theorem grcBracketOdd_osp12Submodule_equivariant {R : Type*} [Field R] [CharZero R]
    (w₁ w₂ : R) (n : ℕ) (a b : ℕ → R) (hab : IsOddGRCCoeffs w₁ w₂ n a b)
    {d p : ZMod 2} {X : WittSuperalgebra R 1 1}
    (hX : X ∈ osp12Submodule R) (hXd : X ∈ wittGrading R 1 1 d)
    {f : DividedPowerGrassmann R 1 1} (hf : f ∈ dpGrassmannGrading R 1 1 p)
    (g : DividedPowerGrassmann R 1 1) :
    (∃! h : DividedPowerGrassmann R 1 1, contactVectorField R 1 h = X) ∧
    ∀ h : DividedPowerGrassmann R 1 1, contactVectorField R 1 h = X →
      contactDensityAction R (w₁ + w₂ + (2 * n + 1 : ℕ)) h (grcBracketOdd R n a b f g) =
        koszulSign 1 d •
          (grcBracketOdd R n a b (contactDensityAction R w₁ h f) g +
            koszulSign d p •
              grcBracketOdd R n a b f (contactDensityAction R w₂ h g)) := by
  let _ : Invertible (2 : R) := invertibleOfNonzero two_ne_zero
  have hθ : IsHomogeneousContactEquivariant w₁ w₂ (w₁ + w₂ + (2 * n + 1 : ℕ)) 1 1
      (grcBracketOdd R n a b) (coordTheta R) := fun hf' g' ↦ by
    have h0 := grcBracketOdd_nablaMinus_equivariant w₁ w₂ n a b hf' g'
    rw [add_assoc] at h0
    rw [koszulSign_one_one, Units.neg_smul, one_smul]
    exact eq_neg_of_add_eq_zero_left h0
  have htθ : IsHomogeneousContactEquivariant w₁ w₂ (w₁ + w₂ + (2 * n + 1 : ℕ)) 1 1
      (grcBracketOdd R n a b) (coordTTheta R) := fun hf' g' ↦ by
    have h0 := grcBracketOdd_nablaPlus_equivariant w₁ w₂ n a b hab hf' g'
    rw [add_assoc] at h0
    rw [koszulSign_one_one, Units.neg_smul, one_smul]
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨v, hv, hKv, _⟩ := isHomogeneousContactEquivariant_of_nabla hθ htθ d hX
  rw [proj_of_mem_same _ hXd] at hKv
  refine ⟨⟨v, hKv, fun h hh ↦ contactVectorField_injective (hh.trans hKv.symm)⟩, fun h hh ↦ ?_⟩
  have hhv : h = v := contactVectorField_injective (hh.trans hKv.symm)
  subst hhv
  exact grcBracketOdd_osp12_equivariant w₁ w₂ n a b hab hv (hKv.symm ▸ hX) hf g

private lemma specialDeriv_inl_pow_monomial {R : Type*} [CommRing R]
    (α : Fin 1 → ℕ) (u : Finset (Fin 1)) (k : ℕ) :
    (specialDeriv R (Sum.inl 0) ^ k) (dpGrassmannMonomial R α u) =
      if k ≤ α 0 then dpGrassmannMonomial R (fun _ ↦ α 0 - k) u else 0 := by
  induction k with
  | zero =>
      simp only [pow_zero, one_apply_eq_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      exact congrArg (fun β ↦ dpGrassmannMonomial R β u) (by ext i; fin_cases i; simp)
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      split_ifs with hk1 hk2 hk2
      · rw [specialDeriv_inl_monomial, ite_eq_left_iff.mpr (fun h ↦ by omega)]
        exact congrArg (fun β ↦ dpGrassmannMonomial R β u)
          (by ext i; fin_cases i; simp [Nat.sub_sub])
      · rw [specialDeriv_inl_monomial, ite_eq_right_iff.mpr (fun h ↦ by omega)]
      · omega
      · simp

private noncomputable def tPow (R : Type*) [CommRing R] (k : ℕ) : DividedPowerGrassmann R 1 1 :=
  dpGrassmannMonomial R (fun _ ↦ k) ∅

private noncomputable def tPowTheta (R : Type*) [CommRing R] (k : ℕ) :
    DividedPowerGrassmann R 1 1 :=
  dpGrassmannMonomial R (fun _ ↦ k) {0}

private lemma tPow_zero {R : Type*} [CommRing R] : tPow R 0 = 1 :=
  dpGrassmannMonomial_zero_empty R

private lemma tPow_mem_grading {R : Type*} [CommRing R] (k : ℕ) :
    tPow R k ∈ dpGrassmannGrading R 1 1 0 := by
  simpa [tPow] using dpGrassmannMonomial_mem_grading (R := R) (fun _ : Fin 1 ↦ k) ∅

private lemma tPowTheta_mem_grading {R : Type*} [CommRing R] (k : ℕ) :
    tPowTheta R k ∈ dpGrassmannGrading R 1 1 1 := by
  simpa [tPowTheta] using dpGrassmannMonomial_mem_grading (R := R) (fun _ : Fin 1 ↦ k) {0}

private lemma tPowTheta_mul_tPowTheta {R : Type*} [CommRing R] (j k : ℕ) :
    tPowTheta R j * tPowTheta R k = 0 :=
  dpGrassmannMonomial_mul_of_not_disjoint R _ _ (by simp)

private lemma coordTheta_mul_tPow {R : Type*} [CommRing R] (k : ℕ) :
    coordTheta R * tPow R k = tPowTheta R k := by
  rw [coordTheta_def, tPow, genVar_inr_mul_dpGrassmannMonomial]
  simp [Finset.koszulSign_empty, tPowTheta]

private lemma coordTheta_mul_tPowTheta {R : Type*} [CommRing R] (k : ℕ) :
    coordTheta R * tPowTheta R k = 0 := by
  rw [coordTheta_def, tPowTheta, genVar_inr_mul_dpGrassmannMonomial]
  simp

private lemma coordT_mul_monomial {R : Type*} [CommRing R] (k : ℕ) (u : Finset (Fin 1)) :
    coordT R * dpGrassmannMonomial R (fun _ ↦ k) u =
      ((k + 1 : ℕ) : R) • dpGrassmannMonomial R (fun _ ↦ k + 1) u := by
  rw [coordT_def, genVar_inl_mul_dpGrassmannMonomial, ← Nat.cast_smul_eq_nsmul R]
  congr 2; ext i; fin_cases i; simp

private lemma specialDeriv_inl_pow_tPow {R : Type*} [CommRing R] (j k : ℕ) :
    (specialDeriv R (Sum.inl 0) ^ j) (tPow R k) = if j ≤ k then tPow R (k - j) else 0 :=
  specialDeriv_inl_pow_monomial (fun _ ↦ k) ∅ j

private lemma specialDeriv_inl_pow_tPowTheta {R : Type*} [CommRing R] (j k : ℕ) :
    (specialDeriv R (Sum.inl 0) ^ j) (tPowTheta R k) =
      if j ≤ k then tPowTheta R (k - j) else 0 :=
  specialDeriv_inl_pow_monomial (fun _ ↦ k) {0} j

private lemma coordTheta_mul_specialDeriv_inl_tPowTheta {R : Type*} [CommRing R] (k : ℕ) :
    coordTheta R * specialDeriv R (Sum.inl 0) (tPowTheta R k) = 0 := by
  rw [tPowTheta, specialDeriv_inl_monomial]
  split_ifs with hk
  · have hupd : Function.update (fun _ : Fin 1 ↦ k) 0 (k - 1) = fun _ ↦ k - 1 := by
      ext i; fin_cases i; simp
    rw [hupd]; exact coordTheta_mul_tPowTheta (k - 1)
  · rw [mul_zero]

private lemma specialDeriv_inr_tPowTheta {R : Type*} [CommRing R] (k : ℕ) :
    specialDeriv R (Sum.inr 0) (tPowTheta R k) = tPow R k := by
  rw [tPowTheta, specialDeriv_inr_monomial]
  have hks : Finset.koszulSign (R := ℤ) ({0} : Finset (Fin 1)) 0 = 1 := by
    rw [← Finset.insert_empty, Finset.koszulSign_insert_self, Finset.koszulSign_empty]
  simp only [Finset.mem_singleton_self, ↓reduceIte, hks, one_smul, Finset.erase_singleton]
  rfl

private lemma dThetaOp_tPow {R : Type*} [CommRing R] (k : ℕ) :
    dThetaOp R (tPow R k) = if 0 < k then tPowTheta R (k - 1) else 0 := by
  rw [dThetaOp_apply, tPow, specialDeriv_inl_monomial, specialDeriv_inr_monomial]
  simp only [Finset.notMem_empty, ↓reduceIte, sub_zero]
  split_ifs with hk
  · have hupd : Function.update (fun _ : Fin 1 ↦ k) 0 (k - 1) = fun _ ↦ k - 1 := by
      ext i; fin_cases i; simp
    rw [hupd]; exact coordTheta_mul_tPow (k - 1)
  · rw [mul_zero]

private lemma dThetaOp_tPowTheta {R : Type*} [CommRing R] (k : ℕ) :
    dThetaOp R (tPowTheta R k) = -tPow R k := by
  rw [dThetaOp_apply, coordTheta_mul_specialDeriv_inl_tPowTheta, specialDeriv_inr_tPowTheta,
    zero_sub]

private lemma contactDensityAction_coordTTheta_tPow {R : Type*} [CommRing R] (w : R) (k : ℕ) :
    contactDensityAction R w (coordTTheta R) (tPow R k) = (w + (k : R)) • tPowTheta R k := by
  rw [contactDensityAction_coordTTheta, wittAction_nablaPlus_apply, wittAction_nablaMinus_apply,
    coordTheta_mul_tPow, tPow, specialDeriv_inl_monomial, specialDeriv_inr_monomial]
  simp only [Finset.notMem_empty, ↓reduceIte, add_zero]
  cases k with
  | zero => simp [tPowTheta]
  | succ k =>
      have hupd : Function.update (fun _ : Fin 1 ↦ k + 1) 0 (k + 1 - 1) = fun _ ↦ k := by
        ext i; fin_cases i; simp
      simp only [Nat.succ_pos, ↓reduceIte, hupd]
      rw [show dpGrassmannMonomial R (fun _ ↦ k) ∅ = tPow R k from rfl, coordTheta_mul_tPow,
        tPowTheta, coordT_mul_monomial,
        show dpGrassmannMonomial R (fun _ ↦ k + 1) {0} = tPowTheta R (k + 1) from rfl,
        ← add_smul, add_comm]

private lemma contactDensityAction_coordTTheta_tPowTheta {R : Type*} [CommRing R] (w : R) (k : ℕ) :
    contactDensityAction R w (coordTTheta R) (tPowTheta R k) =
      ((k + 1 : ℕ) : R) • tPow R (k + 1) := by
  rw [contactDensityAction_coordTTheta, wittAction_nablaPlus_apply, wittAction_nablaMinus_apply,
    coordTheta_mul_tPowTheta, smul_zero, add_zero, coordTheta_mul_specialDeriv_inl_tPowTheta,
    specialDeriv_inr_tPowTheta, zero_add]
  exact coordT_mul_monomial k ∅

private lemma eq_zero_of_smul_one_eq_zero {R : Type*} [CommRing R] {r : R}
    (h : r • (1 : DividedPowerGrassmann R 1 1) = 0) : r = 0 := by
  have h1 : (1 : DividedPowerGrassmann R 1 1) = dpGrassmannBasis R 1 1 (0, ∅) := by
    rw [dpGrassmannBasis_apply, dpGrassmannMonomial_zero_empty]
  have hr := congrArg (fun x ↦ (dpGrassmannBasis R 1 1).repr x (0, ∅)) h
  rw [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, h1,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hr
  exact hr

private lemma grcBracketEven_tPow_tPowTheta_eq_zero {R : Type*} [Field R] [CharZero R]
    {n i : ℕ} (hi : i < n) (c e : ℕ → R) :
    grcBracketEven R n c e (tPow R i) (tPowTheta R (n - 1 - i)) = 0 := by
  rw [grcBracketEven_apply_of_mem_zero (tPow_mem_grading i),
    Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · intro j _
    rw [specialDeriv_inl_pow_tPow, specialDeriv_inl_pow_tPowTheta]
    split_ifs with h1 h2
    · rw [dThetaOp_tPow, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul, smul_zero]
    all_goals simp
  · intro j _
    rw [specialDeriv_inl_pow_tPow, specialDeriv_inl_pow_tPowTheta]
    split_ifs <;> first | omega | simp

private lemma grcBracketEven_tPowTheta_tPow_eq_zero {R : Type*} [Field R] [CharZero R]
    {n i : ℕ} (hi : i < n) (c e : ℕ → R) :
    grcBracketEven R n c e (tPowTheta R i) (tPow R (n - 1 - i)) = 0 := by
  rw [grcBracketEven_apply_of_mem (tPowTheta_mem_grading i),
    Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · intro j _
    rw [specialDeriv_inl_pow_tPowTheta, specialDeriv_inl_pow_tPow]
    split_ifs with h1 h2
    · rw [dThetaOp_tPow, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, smul_zero, smul_zero]
    all_goals simp
  · intro j _
    rw [specialDeriv_inl_pow_tPowTheta, specialDeriv_inl_pow_tPow]
    split_ifs <;> first | omega | simp

private lemma grcBracketEven_tPow_tPow {R : Type*} [Field R] [CharZero R]
    {n k : ℕ} (hk : k ≤ n) (c e : ℕ → R) :
    grcBracketEven R n c e (tPow R k) (tPow R (n - k)) =
      (c k / ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : R)) • 1 := by
  rw [grcBracketEven_apply_of_mem_zero (tPow_mem_grading k), Finset.sum_eq_single k,
    Finset.sum_eq_zero, sub_zero]
  · rw [specialDeriv_inl_pow_tPow, specialDeriv_inl_pow_tPow]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, tPow_zero, mul_one]
  · intro j _
    rw [specialDeriv_inl_pow_tPow, specialDeriv_inl_pow_tPow]
    split_ifs <;> simp [dThetaOp_tPow, tPowTheta_mul_tPowTheta]
  · intro j hj hjk
    rw [Finset.mem_range] at hj
    rw [specialDeriv_inl_pow_tPow, specialDeriv_inl_pow_tPow]
    split_ifs <;> first | omega | simp
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem

private lemma grcBracketEven_tPowTheta_tPowTheta {R : Type*} [Field R] [CharZero R]
    {n i : ℕ} (hi : i < n) (c e : ℕ → R) :
    grcBracketEven R n c e (tPowTheta R i) (tPowTheta R (n - 1 - i)) =
      (e i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) • 1 := by
  rw [grcBracketEven_apply_of_mem (tPowTheta_mem_grading i), Finset.sum_eq_zero,
    Finset.sum_eq_single i, zero_sub]
  · rw [specialDeriv_inl_pow_tPowTheta, specialDeriv_inl_pow_tPowTheta]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, dThetaOp_tPowTheta, tPow_zero, neg_mul_neg,
      mul_one, koszulSign_one_one, Units.neg_smul, one_smul, smul_neg, neg_neg]
  · intro j hj hji
    rw [Finset.mem_range] at hj
    rw [specialDeriv_inl_pow_tPowTheta, specialDeriv_inl_pow_tPowTheta]
    split_ifs <;> first | omega | simp
  · intro hmem
    exact absurd (Finset.mem_range.mpr hi) hmem
  · intro j _
    rw [specialDeriv_inl_pow_tPowTheta, specialDeriv_inl_pow_tPowTheta]
    split_ifs <;> simp [tPowTheta_mul_tPowTheta]

/-- Necessity converse for `Theorem \ref{ThGRC2}` (even case): `∇_+ = K_{tθ}`-equivariance of
`grcBracketEven R n c e` forces the recurrence relations `IsEvenGRCCoeffs w₁ w₂ n c e`. -/
theorem isEvenGRCCoeffs_of_nablaPlus_equivariant {R : Type*} [Field R] [CharZero R]
    {w₁ w₂ : R} {n : ℕ} {c e : ℕ → R}
    (heq : ∀ {a : ZMod 2} {f : DividedPowerGrassmann R 1 1},
      f ∈ dpGrassmannGrading R 1 1 a → ∀ g : DividedPowerGrassmann R 1 1,
        contactDensityAction R (w₁ + w₂ + (2 * n : ℕ)) (coordTTheta R)
            (grcBracketEven R n c e f g) =
          grcBracketEven R n c e (contactDensityAction R w₁ (coordTTheta R) f) g +
            koszulSign 1 a •
              grcBracketEven R n c e f (contactDensityAction R w₂ (coordTTheta R) g)) :
    IsEvenGRCCoeffs w₁ w₂ n c e := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h := heq (tPow_mem_grading i) (tPowTheta R (n - 1 - i))
    rw [grcBracketEven_tPow_tPowTheta_eq_zero hi, map_zero, contactDensityAction_coordTTheta_tPow,
      contactDensityAction_coordTTheta_tPowTheta, map_smul, LinearMap.smul_apply, map_smul,
      koszulSign_zero_right, one_smul, show n - 1 - i + 1 = n - i by omega,
      grcBracketEven_tPowTheta_tPowTheta hi, grcBracketEven_tPow_tPow (Nat.le_of_lt hi),
      smul_smul, smul_smul, ← add_smul] at h
    have h0 := eq_zero_of_smul_one_eq_zero h.symm
    have hfac : Nat.factorial (n - i) = (n - i) * Nat.factorial (n - 1 - i) := by
      conv_lhs => rw [show n - i = (n - 1 - i) + 1 by omega]
      rw [Nat.factorial_succ, show n - 1 - i + 1 = n - i by omega]
    have hne_i : (Nat.factorial i : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_m : (Nat.factorial (n - 1 - i) : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_d : ((n - i : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac] at h0
    push_cast at h0
    field_simp [hne_i, hne_m, hne_d] at h0
    linear_combination h0
  · have h := heq (tPowTheta_mem_grading i) (tPow R (n - 1 - i))
    rw [grcBracketEven_tPowTheta_tPow_eq_zero hi, map_zero,
      contactDensityAction_coordTTheta_tPowTheta, contactDensityAction_coordTTheta_tPow,
      map_smul, LinearMap.smul_apply, map_smul, koszulSign_one_one, Units.neg_smul, one_smul,
      show n - 1 - i = n - (i + 1) by omega, grcBracketEven_tPow_tPow (Nat.succ_le_of_lt hi),
      show n - (i + 1) = n - 1 - i by omega, grcBracketEven_tPowTheta_tPowTheta hi,
      smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul] at h
    have h0 := eq_zero_of_smul_one_eq_zero h.symm
    have hfac : Nat.factorial (i + 1) = (i + 1) * Nat.factorial i := Nat.factorial_succ i
    have hne_i : (Nat.factorial i : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_m : (Nat.factorial (n - 1 - i) : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_d : ((i + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    rw [hfac] at h0
    push_cast at h0
    field_simp [hne_i, hne_m, hne_d] at h0
    linear_combination h0

/-- Full `osp(1|2)`-equivariance characterization for `grcBracketEven` (`Theorem \ref{ThGRC2}`):
`grcBracketEven R n c e` is `osp(1|2)`-equivariant if and only if `(c, e)` satisfies
`IsEvenGRCCoeffs w₁ w₂ n c e`. -/
theorem grcBracketEven_osp12_equivariant_iff {R : Type*} [Field R] [CharZero R]
    (w₁ w₂ : R) (n : ℕ) (c e : ℕ → R) :
    (∀ {d a : ZMod 2} {h f : DividedPowerGrassmann R 1 1},
      h ∈ dpGrassmannGrading R 1 1 d →
      contactVectorField R 1 h ∈ osp12Submodule R →
      f ∈ dpGrassmannGrading R 1 1 a →
      ∀ g : DividedPowerGrassmann R 1 1,
        contactDensityAction R (w₁ + w₂ + (2 * n : ℕ)) h (grcBracketEven R n c e f g) =
          grcBracketEven R n c e (contactDensityAction R w₁ h f) g +
            koszulSign d a •
              grcBracketEven R n c e f (contactDensityAction R w₂ h g)) ↔
      IsEvenGRCCoeffs w₁ w₂ n c e := by
  refine ⟨fun heq ↦ isEvenGRCCoeffs_of_nablaPlus_equivariant fun hf g ↦
    heq coordTTheta_mem_dpGrassmannGrading_one
      (by rw [← nablaPlus_def]; exact Submodule.subset_span (by simp)) hf g,
    fun hce _ _ _ _ hh hX hf g ↦ grcBracketEven_osp12_equivariant w₁ w₂ n c e hce hh hX hf g⟩

private lemma grcBracketOdd_tPow_tPow_eq_zero {R : Type*} [Field R]
    {n k : ℕ} (hk : k ≤ n) (a b : ℕ → R) :
    grcBracketOdd R n a b (tPow R k) (tPow R (n - k)) = 0 := by
  rw [grcBracketOdd_apply_of_mem_zero (tPow_mem_grading k)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [specialDeriv_inl_pow_tPow, specialDeriv_inl_pow_tPow]
  split_ifs with h1 h2
  · rw [dThetaOp_tPow, dThetaOp_tPow, ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
    simp
  · simp
  · simp
  · simp

private lemma grcBracketOdd_tPowTheta_tPowTheta_eq_zero {R : Type*} [Field R]
    {n i : ℕ} (hi : i < n) (a b : ℕ → R) :
    grcBracketOdd R n a b (tPowTheta R i) (tPowTheta R (n - 1 - i)) = 0 := by
  rw [grcBracketOdd_apply_of_mem (tPowTheta_mem_grading i)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [specialDeriv_inl_pow_tPowTheta, specialDeriv_inl_pow_tPowTheta]
  split_ifs <;> first | omega | simp

private lemma grcBracketOdd_tPowTheta_tPow {R : Type*} [Field R]
    {n k : ℕ} (hk : k ≤ n) (a b : ℕ → R) :
    grcBracketOdd R n a b (tPowTheta R k) (tPow R (n - k)) = (-a k) • 1 := by
  rw [grcBracketOdd_apply_of_mem (tPowTheta_mem_grading k), Finset.sum_eq_single k]
  · rw [specialDeriv_inl_pow_tPowTheta, specialDeriv_inl_pow_tPow]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, dThetaOp_tPowTheta, tPow_zero, dThetaOp_one,
      neg_mul, one_mul, mul_zero, smul_zero, add_zero, neg_smul, smul_neg]
  · intro j hj hjk
    rw [Finset.mem_range] at hj
    rw [specialDeriv_inl_pow_tPowTheta, specialDeriv_inl_pow_tPow]
    split_ifs <;> first | omega | simp
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem

private lemma grcBracketOdd_tPow_tPowTheta {R : Type*} [Field R]
    {n k : ℕ} (hk : k ≤ n) (a b : ℕ → R) :
    grcBracketOdd R n a b (tPow R k) (tPowTheta R (n - k)) = (-b k) • 1 := by
  rw [grcBracketOdd_apply_of_mem_zero (tPow_mem_grading k), Finset.sum_eq_single k]
  · rw [specialDeriv_inl_pow_tPow, specialDeriv_inl_pow_tPowTheta]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, dThetaOp_tPowTheta, tPow_zero, dThetaOp_one,
      zero_mul, smul_zero, zero_add, one_mul, neg_smul, smul_neg]
  · intro j hj hjk
    rw [Finset.mem_range] at hj
    rw [specialDeriv_inl_pow_tPow, specialDeriv_inl_pow_tPowTheta]
    split_ifs <;> first | omega | simp
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem

/-- Necessity converse for `Theorem \ref{ThGRC2}` (odd case): `∇_+ = K_{tθ}`-equivariance of
`grcBracketOdd R n a b` forces the recurrence relations `IsOddGRCCoeffs w₁ w₂ n a b`. -/
theorem isOddGRCCoeffs_of_nablaPlus_equivariant {R : Type*} [Field R]
    {w₁ w₂ : R} {n : ℕ} {a b : ℕ → R}
    (heq : ∀ {p : ZMod 2} {f : DividedPowerGrassmann R 1 1},
      f ∈ dpGrassmannGrading R 1 1 p → ∀ g : DividedPowerGrassmann R 1 1,
        contactDensityAction R (w₁ + w₂ + (2 * n + 1 : ℕ)) (coordTTheta R)
            (grcBracketOdd R n a b f g) =
          koszulSign 1 1 •
            (grcBracketOdd R n a b (contactDensityAction R w₁ (coordTTheta R) f) g +
              koszulSign 1 p •
                grcBracketOdd R n a b f (contactDensityAction R w₂ (coordTTheta R) g))) :
    IsOddGRCCoeffs w₁ w₂ n a b := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h := heq (tPow_mem_grading i) (tPow R (n - i))
    rw [grcBracketOdd_tPow_tPow_eq_zero hi, map_zero, contactDensityAction_coordTTheta_tPow,
      contactDensityAction_coordTTheta_tPow, map_smul, LinearMap.smul_apply, map_smul,
      koszulSign_zero_right, one_smul, koszulSign_one_one, Units.neg_smul, one_smul,
      grcBracketOdd_tPowTheta_tPow hi, grcBracketOdd_tPow_tPowTheta hi,
      smul_smul, smul_smul, ← add_smul, ← neg_smul] at h
    have h0 := eq_zero_of_smul_one_eq_zero h.symm
    linear_combination h0
  · have h := heq (tPowTheta_mem_grading i) (tPowTheta R (n - 1 - i))
    rw [grcBracketOdd_tPowTheta_tPowTheta_eq_zero hi, map_zero,
      contactDensityAction_coordTTheta_tPowTheta, contactDensityAction_coordTTheta_tPowTheta,
      map_smul, LinearMap.smul_apply, map_smul,
      show n - 1 - i = n - (i + 1) by omega,
      grcBracketOdd_tPow_tPowTheta (Nat.succ_le_of_lt hi),
      show n - (i + 1) + 1 = n - i by omega,
      grcBracketOdd_tPowTheta_tPow (Nat.le_of_lt hi)] at h
    simp only [koszulSign_one_one, Units.neg_smul, one_smul, smul_smul] at h
    rw [← sub_eq_add_neg, ← sub_smul, ← neg_smul] at h
    have h0 := eq_zero_of_smul_one_eq_zero h.symm
    linear_combination -h0

/-- Full `osp(1|2)`-equivariance characterization for `grcBracketOdd` (`Theorem \ref{ThGRC2}`):
`grcBracketOdd R n a b` is `osp(1|2)`-equivariant if and only if `(a, b)` satisfies
`IsOddGRCCoeffs w₁ w₂ n a b`. -/
theorem grcBracketOdd_osp12_equivariant_iff {R : Type*} [Field R] [CharZero R]
    (w₁ w₂ : R) (n : ℕ) (a b : ℕ → R) :
    (∀ {d p : ZMod 2} {h f : DividedPowerGrassmann R 1 1},
      h ∈ dpGrassmannGrading R 1 1 d →
      contactVectorField R 1 h ∈ osp12Submodule R →
      f ∈ dpGrassmannGrading R 1 1 p →
      ∀ g : DividedPowerGrassmann R 1 1,
        contactDensityAction R (w₁ + w₂ + (2 * n + 1 : ℕ)) h (grcBracketOdd R n a b f g) =
          koszulSign 1 d •
            (grcBracketOdd R n a b (contactDensityAction R w₁ h f) g +
              koszulSign d p •
                grcBracketOdd R n a b f (contactDensityAction R w₂ h g))) ↔
      IsOddGRCCoeffs w₁ w₂ n a b := by
  refine ⟨fun heq ↦ isOddGRCCoeffs_of_nablaPlus_equivariant fun hf g ↦
    heq coordTTheta_mem_dpGrassmannGrading_one
      (by rw [← nablaPlus_def]; exact Submodule.subset_span (by simp)) hf g,
    fun hab _ _ _ _ hh hX hf g ↦ grcBracketOdd_osp12_equivariant w₁ w₂ n a b hab hh hX hf g⟩

/-- Bridge between even-level `osp(1|2)`-singular vectors `v_{2n}` of weights
`(μ₁, μ₂) = (-w₁, -w₂)` and `IsEvenGRCCoeffs` via `cGRC_i = 2 c_i` (coming from `K_1 = 2 ∂_t`). -/
theorem evenSingular_iff_isEvenGRCCoeffs {R : Type*} [Field R] [CharZero R]
    (w₁ w₂ : R) (n : ℕ) (c : Fin (n + 1) → R) (e : Fin n → R) :
    tensorNablaPlus R (-w₁) (-w₂) (evenSingularCandidate R n c e) = 0 ↔
      IsEvenGRCCoeffs w₁ w₂ n
        (fun i ↦ if h : i < n + 1 then 2 * c ⟨i, h⟩ else 0)
        (fun i ↦ if h : i < n then e ⟨i, h⟩ else 0) := by
  rw [tensorNablaPlus_evenSingularCandidate_eq_zero_iff]
  constructor
  · intro hsys
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have h1 := (hsys ⟨i, hi⟩).1
      simp only [show i < n + 1 by omega, hi, ↓reduceDIte]
      have hcast : (⟨i, by omega⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).castSucc := rfl
      rw [hcast]; linear_combination -h1
    · have h2 := (hsys ⟨i, hi⟩).2
      simp only [show i + 1 < n + 1 by omega, hi, ↓reduceDIte]
      have hsucc : (⟨i + 1, by omega⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).succ := rfl
      have hsub : n - 1 - i = n - i - 1 := by omega
      rw [hsucc, hsub]; linear_combination -h2
  · rintro ⟨hc0, hc1⟩ i
    have hi : i.1 < n := i.2
    have eq0 := hc0 i.1 hi
    have eq1 := hc1 i.1 hi
    simp only [show i.1 < n + 1 by omega, show i.1 + 1 < n + 1 by omega, hi, ↓reduceDIte,
      Fin.eta] at eq0 eq1
    have hcast : (⟨i.1, by omega⟩ : Fin (n + 1)) = i.castSucc := rfl
    have hsucc : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = i.succ := rfl
    have hsub : n - 1 - i.1 = n - i.1 - 1 := by omega
    rw [hcast] at eq0
    rw [hsucc, hsub] at eq1
    exact ⟨by linear_combination -eq0, by linear_combination -eq1⟩

/-- Every even `osp(1|2)`-singular vector `v_{2n}` of weights `(-w₁, -w₂)` induces a fully
`osp(1|2)`-equivariant even GRC operator `grcBracketEven R n cGRC eGRC` (with `cGRC_i = 2 c_i`). -/
theorem evenSingular_induces_osp12_equivariant_grc {R : Type*} [Field R] [CharZero R]
    (w₁ w₂ : R) (n : ℕ) (c : Fin (n + 1) → R) (e : Fin n → R)
    (hsing : tensorNablaPlus R (-w₁) (-w₂) (evenSingularCandidate R n c e) = 0)
    {d a : ZMod 2} {h f : DividedPowerGrassmann R 1 1}
    (hh : h ∈ dpGrassmannGrading R 1 1 d)
    (hX : contactVectorField R 1 h ∈ osp12Submodule R)
    (hf : f ∈ dpGrassmannGrading R 1 1 a) (g : DividedPowerGrassmann R 1 1) :
    let cGRC := fun i ↦ if hi : i < n + 1 then 2 * c ⟨i, hi⟩ else 0
    let eGRC := fun i ↦ if hi : i < n then e ⟨i, hi⟩ else 0
    contactDensityAction R (w₁ + w₂ + (2 * n : ℕ)) h (grcBracketEven R n cGRC eGRC f g) =
      grcBracketEven R n cGRC eGRC (contactDensityAction R w₁ h f) g +
        koszulSign d a •
          grcBracketEven R n cGRC eGRC f (contactDensityAction R w₂ h g) :=
  grcBracketEven_osp12_equivariant w₁ w₂ n _ _
    ((evenSingular_iff_isEvenGRCCoeffs w₁ w₂ n c e).mp hsing) hh hX hf g

/-- Counterexample demonstrating that substituting the undoubled `IsEvenSingularSystem`
coefficients `(c_0, c_1) = (1, 0)`, `e_0 = 1` at `(n, w₁, w₂) = (1, -2, 0)` (`μ₁ = 2, μ₂ = 0`)
into `grcBracketEven` fails `∇_+`-equivariance on `(f, g) = (1, t)`, whereas doubling `cGRC_0 = 2`
restores `∇_+`-equivariance. -/
theorem undoubled_even_grc_not_nablaPlus_equivariant :
    IsEvenSingularSystem ℚ 2 0 1 ![1, 0] ![1] ∧
    (let B := grcBracketEven ℚ 1
        (fun i ↦ if i = 0 then (1 : ℚ) else 0)
        (fun i ↦ if i = 0 then (1 : ℚ) else 0);
      contactDensityAction ℚ ((-2 : ℚ) + 0 + (2 * 1 : ℕ)) (coordTTheta ℚ)
          (B 1 (coordT ℚ)) ≠
        B (contactDensityAction ℚ (-2) (coordTTheta ℚ) 1) (coordT ℚ) +
          koszulSign 1 0 • B 1 (contactDensityAction ℚ 0 (coordTTheta ℚ) (coordT ℚ))) ∧
    (let B₂ := grcBracketEven ℚ 1
        (fun i ↦ if i = 0 then (2 : ℚ) else 0)
        (fun i ↦ if i = 0 then (1 : ℚ) else 0);
      contactDensityAction ℚ ((-2 : ℚ) + 0 + (2 * 1 : ℕ)) (coordTTheta ℚ)
          (B₂ 1 (coordT ℚ)) =
        B₂ (contactDensityAction ℚ (-2) (coordTTheta ℚ) 1) (coordT ℚ) +
          koszulSign 1 0 • B₂ 1 (contactDensityAction ℚ 0 (coordTTheta ℚ) (coordT ℚ))) := by
  refine ⟨fun i ↦ by fin_cases i; norm_num, ?_, ?_⟩
  · dsimp only
    set B := grcBracketEven ℚ 1
      (fun i ↦ if i = 0 then (1 : ℚ) else 0)
      (fun i ↦ if i = 0 then (1 : ℚ) else 0)
    have hdt_t : specialDeriv ℚ (Sum.inl 0) (coordT ℚ) = 1 := by
      rw [coordT_def, specialDeriv_genVar]; simp
    have hdt_θ : specialDeriv ℚ (Sum.inl 0) (coordTheta ℚ) = 0 := by
      rw [coordTheta_def, specialDeriv_genVar]; simp
    have hdt_tθ : specialDeriv ℚ (Sum.inl 0) (coordTTheta ℚ) = coordTheta ℚ := by
      rw [coordTTheta_def, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp),
        coordTheta_def, genVar_inr]
      congr 1; ext j; fin_cases j; simp
    have hnp_1 : wittAction ℚ (nablaPlus ℚ) 1 = 0 := by
      rw [wittAction_nablaPlus_apply, wittAction_nablaMinus_apply, specialDeriv_one,
        specialDeriv_one, mul_zero, add_zero, mul_zero]
    have hnp_t : wittAction ℚ (nablaPlus ℚ) (coordT ℚ) = coordTTheta ℚ := by
      rw [wittAction_nablaPlus_apply, wittAction_nablaMinus_apply, hdt_t, mul_one,
        coordT_def, specialDeriv_genVar]
      simp only [reduceCtorEq, ↓reduceIte, add_zero]
      rw [← coordT_def, coordT_mul_coordTheta]
    have hB_1_t : B 1 (coordT ℚ) = 1 := by
      rw [grcBracketEven_apply_of_mem_zero one_mem_dpGrassmannGrading_zero,
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp [pow_zero, pow_one, hdt_t]
    have hLHS : contactDensityAction ℚ ((-2 : ℚ) + 0 + (2 * 1 : ℕ)) (coordTTheta ℚ)
        (B 1 (coordT ℚ)) = 0 := by
      rw [hB_1_t, show ((-2 : ℚ) + 0 + (2 * 1 : ℕ)) = 0 by norm_num,
        contactDensityAction_coordTTheta, hnp_1, zero_smul, add_zero]
    have hB_θ_t : B (coordTheta ℚ) (coordT ℚ) = 0 := by
      rw [grcBracketEven_apply_of_mem coordTheta_mem_dpGrassmannGrading_one,
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp [pow_zero, pow_one, hdt_t, hdt_θ, koszulSign_one_one, Units.neg_smul]
    have hB_1_tθ : B 1 (coordTTheta ℚ) = coordTheta ℚ := by
      rw [grcBracketEven_apply_of_mem_zero one_mem_dpGrassmannGrading_zero,
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp [pow_zero, pow_one, hdt_tθ]
    have hact_l : contactDensityAction ℚ (-2) (coordTTheta ℚ) 1 = (-2 : ℚ) • coordTheta ℚ := by
      rw [contactDensityAction_coordTTheta, hnp_1, zero_add, mul_one]
    have hact_r : contactDensityAction ℚ 0 (coordTTheta ℚ) (coordT ℚ) = coordTTheta ℚ := by
      rw [contactDensityAction_coordTTheta, hnp_t, zero_smul, add_zero]
    rw [hLHS, hact_l, hact_r, map_smul, LinearMap.smul_apply, hB_θ_t, smul_zero, zero_add,
      koszulSign_zero_right, one_smul, hB_1_tθ]
    intro h0
    have hd := congrArg (specialDeriv ℚ (Sum.inr 0)) h0
    rw [map_zero, coordTheta_def, specialDeriv_genVar] at hd
    simp only [↓reduceIte] at hd
    have h1 : (1 : DividedPowerGrassmann ℚ 1 1) = dpGrassmannBasis ℚ 1 1 (0, ∅) := by
      rw [dpGrassmannBasis_apply, dpGrassmannMonomial_zero_empty]
    have hrepr := congrArg (fun x ↦ (dpGrassmannBasis ℚ 1 1).repr x (0, ∅)) hd
    rw [map_zero, Finsupp.zero_apply, h1, Module.Basis.repr_self, Finsupp.single_eq_same] at hrepr
    exact zero_ne_one hrepr
  · exact grcBracketEven_nablaPlus_equivariant (-2 : ℚ) 0 1 _ _
      ⟨fun i hi ↦ by interval_cases i; norm_num, fun i hi ↦ by interval_cases i; norm_num⟩
      one_mem_dpGrassmannGrading_zero (coordT ℚ)

/-- Bridge between full-range odd `osp(1|2)`-singular vectors `v_{2n+1}` of weights
`(μ₁, μ₂) = (-w₁, -w₂)` and `IsOddGRCCoeffs`. -/
theorem fullOddSingular_iff_isOddGRCCoeffs {R : Type*} [Field R] [CharZero R]
    (w₁ w₂ : R) (n : ℕ) (a b : Fin (n + 1) → R) :
    tensorNablaPlus R (-w₁) (-w₂) (fullOddSingularCandidate R n a b) = 0 ↔
      IsOddGRCCoeffs w₁ w₂ n
        (fun i ↦ if h : i < n + 1 then a ⟨i, h⟩ else 0)
        (fun i ↦ if h : i < n + 1 then b ⟨i, h⟩ else 0) := by
  rw [tensorNablaPlus_fullOddSingularCandidate_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hlt : i < n + 1 := Nat.lt_succ_of_le hi
      have eq1 := h1 ⟨i, hlt⟩
      simp only [hlt, ↓reduceDIte] at eq1 ⊢
      linear_combination -eq1
    · have eq2 := h2 ⟨i, hi⟩
      simp only [show i < n + 1 by omega, show i + 1 < n + 1 by omega, ↓reduceDIte]
      exact eq2
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have eq1 := h1 i.1 (Nat.lt_succ_iff.mp i.2)
      simp only [i.2, ↓reduceDIte, Fin.eta] at eq1
      linear_combination -eq1
    · have eq2 := h2 i.1 i.2
      simp only [show i.1 < n + 1 by omega, show i.1 + 1 < n + 1 by omega, ↓reduceDIte] at eq2
      exact eq2

/-- Every full-range odd `osp(1|2)`-singular vector `v_{2n+1}` of weights `(-w₁, -w₂)` induces a
fully `osp(1|2)`-equivariant odd GRC operator `grcBracketOdd R n aGRC bGRC`. -/
theorem fullOddSingular_induces_osp12_equivariant_grc {R : Type*} [Field R] [CharZero R]
    (w₁ w₂ : R) (n : ℕ) (a b : Fin (n + 1) → R)
    (hsing : tensorNablaPlus R (-w₁) (-w₂) (fullOddSingularCandidate R n a b) = 0)
    {d p : ZMod 2} {h f : DividedPowerGrassmann R 1 1}
    (hh : h ∈ dpGrassmannGrading R 1 1 d)
    (hX : contactVectorField R 1 h ∈ osp12Submodule R)
    (hf : f ∈ dpGrassmannGrading R 1 1 p) (g : DividedPowerGrassmann R 1 1) :
    let aGRC := fun i ↦ if hi : i < n + 1 then a ⟨i, hi⟩ else 0
    let bGRC := fun i ↦ if hi : i < n + 1 then b ⟨i, hi⟩ else 0
    contactDensityAction R (w₁ + w₂ + (2 * n + 1 : ℕ)) h (grcBracketOdd R n aGRC bGRC f g) =
      koszulSign 1 d •
        (grcBracketOdd R n aGRC bGRC (contactDensityAction R w₁ h f) g +
          koszulSign d p •
            grcBracketOdd R n aGRC bGRC f (contactDensityAction R w₂ h g)) :=
  grcBracketOdd_osp12_equivariant w₁ w₂ n _ _
    ((fullOddSingular_iff_isOddGRCCoeffs w₁ w₂ n a b).mp hsing) hh hX hf g

/-- Truncated odd singular vectors (`oddSingularCandidate`, with `b_n = 0`) are the `b_n = 0`
specialization of `fullOddSingular_iff_isOddGRCCoeffs` and satisfy `IsOddGRCCoeffs`. -/
theorem oddSingular_imp_isOddGRCCoeffs {R : Type*} [Field R] [CharZero R]
    (w₁ w₂ : R) (n : ℕ) (a : Fin (n + 1) → R) (b : Fin n → R)
    (hsing : tensorNablaPlus R (-w₁) (-w₂) (oddSingularCandidate R n a b) = 0) :
    IsOddGRCCoeffs w₁ w₂ n
      (fun i ↦ if h : i < n + 1 then a ⟨i, h⟩ else 0)
      (fun i ↦ if h : i < n then b ⟨i, h⟩ else 0) := by
  rw [oddSingularCandidate_eq_fullOddSingularCandidate, fullOddSingular_iff_isOddGRCCoeffs] at hsing
  have hbeq : (fun i ↦ if h : i < n + 1 then (if h' : i < n then b ⟨i, h'⟩ else 0) else 0) =
      (fun i ↦ if h : i < n then b ⟨i, h⟩ else 0) := by
    ext i; split_ifs <;> first | rfl | omega
  rw [hbeq] at hsing
  exact hsing

end Osp12GRCBridge

/-! ### Section 2.3: Associative Star-Product Open Problem (`\eqref{A11}`) -/

section ContactStarProduct

open Superalgebra LieSuperalgebra

/-- Direct sum `F_• = ⊕_{w : R} F_w` of all weighted-density spaces (and parity-reversed
`Π(F_•)`), modeled over `DividedPowerGrassmann R 1 1`. -/
abbrev ContactDensityDirectSum (R : Type*) [CommRing R] :=
  DirectSum R (fun _ : R ↦ DividedPowerGrassmann R 1 1)

/-- Strict upper bound on the `t`-divided-power degree of `f ∈ Λ_R(1, 1)`. -/
noncomputable def tDegreeBound {R : Type*} [CommRing R] (f : DividedPowerGrassmann R 1 1) : ℕ :=
  ((dpGrassmannBasis R 1 1).repr f).support.sup (fun p ↦ p.1 0) + 1

/-- For `k ≥ tDegreeBound f`, `(∂_t)^k f = 0`. -/
theorem specialDeriv_inl_pow_eq_zero_of_tDegreeBound_le {R : Type*} [CommRing R]
    {f : DividedPowerGrassmann R 1 1} {k : ℕ} (hk : tDegreeBound f ≤ k) :
    (specialDeriv R (Sum.inl 0) ^ k) f = 0 := by
  rw [← (dpGrassmannBasis R 1 1).linearCombination_repr f, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hle : p.1 0 ≤ ((dpGrassmannBasis R 1 1).repr f).support.sup (fun q ↦ q.1 0) :=
    Finset.le_sup (f := fun q : (Fin 1 → ℕ) × Finset (Fin 1) ↦ q.1 0) hp
  unfold tDegreeBound at hk
  rw [map_smul, dpGrassmannBasis_apply, specialDeriv_inl_pow_monomial,
    ite_eq_right_iff.mpr (fun h ↦ by omega), smul_zero]

private lemma tDegreeBound_proj_le {R : Type*} [CommRing R] (d : ZMod 2)
    (f : DividedPowerGrassmann R 1 1) :
    tDegreeBound (proj (dpGrassmannGrading R 1 1) d f) ≤ tDegreeBound f := by
  unfold tDegreeBound
  refine Nat.add_le_add_right (Finset.sup_mono fun p hp ↦ ?_) 1
  rw [Finsupp.mem_support_iff] at hp ⊢
  have hrepr := repr_proj_dpGrassmannGrading (R := R) d f p.1 p.2
  rw [hrepr] at hp
  split_ifs at hp with hcard
  · exact hp
  · exact absurd rfl hp

/-- Vanishing of `grcBracketEven` for `n ≥ tDegreeBound f + tDegreeBound g + 1`. -/
theorem grcBracketEven_eq_zero_of_bound_le {R : Type*} [Field R] [CharZero R]
    (c e : ℕ → R) {f g : DividedPowerGrassmann R 1 1} {n : ℕ}
    (hn : tDegreeBound f + tDegreeBound g + 1 ≤ n) :
    grcBracketEven R n c e f g = 0 := by
  have h00 := proj_mem (dpGrassmannGrading R 1 1) 0 f
  have h01 := proj_mem (dpGrassmannGrading R 1 1) 1 f
  have hf_split : grcBracketEven R n c e f g =
      grcBracketEven R n c e (proj (dpGrassmannGrading R 1 1) 0 f) g +
        grcBracketEven R n c e (proj (dpGrassmannGrading R 1 1) 1 f) g := by
    rw [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one]
  have hzero_hom : ∀ {a : ZMod 2} {u : DividedPowerGrassmann R 1 1},
      u ∈ dpGrassmannGrading R 1 1 a → tDegreeBound u ≤ tDegreeBound f →
      grcBracketEven R n c e u g = 0 := fun {a u} hu hbu ↦ by
    rw [grcBracketEven_apply_of_mem hu]
    have hs1 : ∑ i ∈ Finset.range (n + 1),
        (c i / ((Nat.factorial i * Nat.factorial (n - i) : ℕ) : R)) •
          (((specialDeriv R (Sum.inl 0) ^ i) u) *
            ((specialDeriv R (Sum.inl 0) ^ (n - i)) g)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      by_cases hfi : tDegreeBound u ≤ i
      · rw [specialDeriv_inl_pow_eq_zero_of_tDegreeBound_le hfi, zero_mul, smul_zero]
      · have hgi : tDegreeBound g ≤ n - i := by omega
        rw [specialDeriv_inl_pow_eq_zero_of_tDegreeBound_le hgi, mul_zero, smul_zero]
    have hs2 : ∑ i ∈ Finset.range n,
        (e i / ((Nat.factorial i * Nat.factorial (n - 1 - i) : ℕ) : R)) •
          (koszulSign 1 a •
            (dThetaOp R ((specialDeriv R (Sum.inl 0) ^ i) u) *
              dThetaOp R ((specialDeriv R (Sum.inl 0) ^ (n - 1 - i)) g))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      by_cases hfi : tDegreeBound u ≤ i
      · rw [specialDeriv_inl_pow_eq_zero_of_tDegreeBound_le hfi, map_zero, zero_mul,
          smul_zero, smul_zero]
      · have hgi : tDegreeBound g ≤ n - 1 - i := by omega
        rw [specialDeriv_inl_pow_eq_zero_of_tDegreeBound_le hgi, map_zero, mul_zero,
          smul_zero, smul_zero]
    rw [hs1, hs2, sub_zero]
  rw [hf_split, hzero_hom h00 (tDegreeBound_proj_le 0 f),
    hzero_hom h01 (tDegreeBound_proj_le 1 f), add_zero]

/-- Vanishing of `grcBracketOdd` for `n ≥ tDegreeBound f + tDegreeBound g + 1`. -/
theorem grcBracketOdd_eq_zero_of_bound_le {R : Type*} [Field R]
    (a b : ℕ → R) {f g : DividedPowerGrassmann R 1 1} {n : ℕ}
    (hn : tDegreeBound f + tDegreeBound g + 1 ≤ n) :
    grcBracketOdd R n a b f g = 0 := by
  have h00 := proj_mem (dpGrassmannGrading R 1 1) 0 f
  have h01 := proj_mem (dpGrassmannGrading R 1 1) 1 f
  have hf_split : grcBracketOdd R n a b f g =
      grcBracketOdd R n a b (proj (dpGrassmannGrading R 1 1) 0 f) g +
        grcBracketOdd R n a b (proj (dpGrassmannGrading R 1 1) 1 f) g := by
    rw [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one]
  have hzero_hom : ∀ {p : ZMod 2} {u : DividedPowerGrassmann R 1 1},
      u ∈ dpGrassmannGrading R 1 1 p → tDegreeBound u ≤ tDegreeBound f →
      grcBracketOdd R n a b u g = 0 := fun {p u} hu hbu ↦ by
    rw [grcBracketOdd_apply_of_mem hu]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    by_cases hfi : tDegreeBound u ≤ i
    · rw [specialDeriv_inl_pow_eq_zero_of_tDegreeBound_le hfi, map_zero, zero_mul, zero_mul,
        smul_zero, smul_zero, smul_zero, add_zero]
    · have hgi : tDegreeBound g ≤ n - i := by omega
      rw [specialDeriv_inl_pow_eq_zero_of_tDegreeBound_le hgi, map_zero, mul_zero, mul_zero,
        smul_zero, smul_zero, smul_zero, add_zero]
  rw [hf_split, hzero_hom h00 (tDegreeBound_proj_le 0 f),
    hzero_hom h01 (tDegreeBound_proj_le 1 f), add_zero]

private noncomputable def gradedStarComponentOfBound {R : Type*} [CommRing R] [DecidableEq R]
    (idx : ℕ → R)
    (B : ℕ → DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] DividedPowerGrassmann R 1 1)
    (hvanish : ∀ n f g, tDegreeBound f + tDegreeBound g + 1 ≤ n → B n f g = 0) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] ContactDensityDirectSum R :=
  let term (n : ℕ) (f g : DividedPowerGrassmann R 1 1) : ContactDensityDirectSum R :=
    DirectSum.lof R R (fun _ : R ↦ DividedPowerGrassmann R 1 1) (idx n) (B n f g)
  have hsum : ∀ {M N : ℕ} (f g : DividedPowerGrassmann R 1 1),
      tDegreeBound f + tDegreeBound g + 1 ≤ M → M ≤ N →
      (∑ n ∈ Finset.range M, term n f g) = ∑ n ∈ Finset.range N, term n f g :=
    fun {M N} f g hM hMN ↦ Finset.sum_subset (Finset.range_mono hMN) fun n _ hmem ↦ by
      rw [Finset.mem_range, not_lt] at hmem
      simp only [term, hvanish n f g (le_trans hM hmem), map_zero]
  LinearMap.mk₂ R
    (fun f g ↦ ∑ n ∈ Finset.range (tDegreeBound f + tDegreeBound g + 1), term n f g)
    (fun f₁ f₂ g ↦ by
      set N := max (tDegreeBound (f₁ + f₂)) (max (tDegreeBound f₁) (tDegreeBound f₂)) +
        tDegreeBound g + 1
      rw [hsum (f₁ + f₂) g le_rfl (by omega : _ ≤ N), hsum f₁ g le_rfl (by omega : _ ≤ N),
        hsum f₂ g le_rfl (by omega : _ ≤ N), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by simp only [term, map_add, LinearMap.add_apply])
    (fun s f g ↦ by
      set N := max (tDegreeBound (s • f)) (tDegreeBound f) + tDegreeBound g + 1
      rw [hsum (s • f) g le_rfl (by omega : _ ≤ N), hsum f g le_rfl (by omega : _ ≤ N),
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by simp only [term, map_smul, LinearMap.smul_apply])
    (fun f g₁ g₂ ↦ by
      set N := tDegreeBound f +
        max (tDegreeBound (g₁ + g₂)) (max (tDegreeBound g₁) (tDegreeBound g₂)) + 1
      rw [hsum f (g₁ + g₂) le_rfl (by omega : _ ≤ N), hsum f g₁ le_rfl (by omega : _ ≤ N),
        hsum f g₂ le_rfl (by omega : _ ≤ N), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by simp only [term, map_add])
    (fun s f g ↦ by
      set N := tDegreeBound f + max (tDegreeBound (s • g)) (tDegreeBound g) + 1
      rw [hsum f (s • g) le_rfl (by omega : _ ≤ N), hsum f g le_rfl (by omega : _ ≤ N),
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by simp only [term, map_smul])

/-- Homogeneous `(w₁, w₂)` component of the even GRC star product. -/
noncomputable def gradedEvenStarComponent {R : Type*} [Field R] [CharZero R] [DecidableEq R]
    (r : ℕ → R) (c e : R → R → ℕ → ℕ → R) (w₁ w₂ : R) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] ContactDensityDirectSum R :=
  gradedStarComponentOfBound (fun n ↦ w₁ + w₂ + (2 * n : ℕ))
    (fun n ↦ r n • grcBracketEven R n (c w₁ w₂ n) (e w₁ w₂ n))
    (fun _ _ _ hn ↦ by simp [grcBracketEven_eq_zero_of_bound_le _ _ hn])

/-- Homogeneous `(w₁, w₂)` component of the odd-shifted GRC star product. -/
noncomputable def gradedOddStarComponent {R : Type*} [Field R] [DecidableEq R]
    (s : ℕ → R) (a b : R → R → ℕ → ℕ → R) (w₁ w₂ : R) :
    DividedPowerGrassmann R 1 1 →ₗ[R]
      DividedPowerGrassmann R 1 1 →ₗ[R] ContactDensityDirectSum R :=
  gradedStarComponentOfBound (fun n ↦ w₁ + w₂ + (2 * n + 1 : ℕ))
    (fun n ↦ s n • grcBracketOdd R n (a w₁ w₂ n) (b w₁ w₂ n))
    (fun _ _ _ hn ↦ by simp [grcBracketOdd_eq_zero_of_bound_le _ _ hn])

/-- Bilinear star-product candidate `f * g = ∑_{n ∈ ℕ} r_n ⟦f, g⟧_{2n}` on
`F_• = ⊕_{w : R} F_w`. -/
noncomputable def contactEvenStarProduct (R : Type*) [Field R] [CharZero R]
    (r : ℕ → R) (c e : R → R → ℕ → ℕ → R) :
    ContactDensityDirectSum R →ₗ[R]
      ContactDensityDirectSum R →ₗ[R] ContactDensityDirectSum R :=
  let _ : DecidableEq R := Classical.typeDecidableEq R
  DirectSum.toModule R R (ContactDensityDirectSum R →ₗ[R] ContactDensityDirectSum R)
    fun w₁ ↦ LinearMap.flip
      (DirectSum.toModule R R (DividedPowerGrassmann R 1 1 →ₗ[R] ContactDensityDirectSum R)
        fun w₂ ↦ (gradedEvenStarComponent r c e w₁ w₂).flip)

/-- Bilinear star-product candidate `f * g = ∑_{n ∈ ℕ} s_n ⟦f, g⟧_{2n+1}` on `Π(F_•)`. -/
noncomputable def contactOddStarProduct (R : Type*) [Field R]
    (s : ℕ → R) (a b : R → R → ℕ → ℕ → R) :
    ContactDensityDirectSum R →ₗ[R]
      ContactDensityDirectSum R →ₗ[R] ContactDensityDirectSum R :=
  let _ : DecidableEq R := Classical.typeDecidableEq R
  DirectSum.toModule R R (ContactDensityDirectSum R →ₗ[R] ContactDensityDirectSum R)
    fun w₁ ↦ LinearMap.flip
      (DirectSum.toModule R R (DividedPowerGrassmann R 1 1 →ₗ[R] ContactDensityDirectSum R)
        fun w₂ ↦ (gradedOddStarComponent s a b w₁ w₂).flip)

/-- Associativity predicate for the even GRC star product on `F_• = ⊕_{w : R} F_w`. -/
def IsAssociativeContactStarProduct (R : Type*) [Field R] [CharZero R]
    (r : ℕ → R) (c e : R → R → ℕ → ℕ → R) : Prop :=
  ∀ f g h : ContactDensityDirectSum R,
    contactEvenStarProduct R r c e (contactEvenStarProduct R r c e f g) h =
      contactEvenStarProduct R r c e f (contactEvenStarProduct R r c e g h)

/-- Associativity predicate for the odd-shifted GRC star product on `Π(F_•)`. -/
def IsAssociativeOddContactStarProduct (R : Type*) [Field R]
    (s : ℕ → R) (a b : R → R → ℕ → ℕ → R) : Prop :=
  ∀ f g h : ContactDensityDirectSum R,
    contactOddStarProduct R s a b (contactOddStarProduct R s a b f g) h =
      contactOddStarProduct R s a b f (contactOddStarProduct R s a b g h)

/-- Base-case witness: the zero-order product `r = Pi.single 0 1`, `c _ _ 0 0 = 1` defines an
associative multiplication on `F_• = ⊕_{w : R} F_w`. -/
theorem isAssociativeContactStarProduct_zero_order (R : Type*) [Field R] [CharZero R] :
    IsAssociativeContactStarProduct R (Pi.single 0 1)
      (fun _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 0) := by
  let _ : DecidableEq R := Classical.typeDecidableEq R
  have hlof : ∀ (w₁ w₂ : R) (u v : DividedPowerGrassmann R 1 1),
      contactEvenStarProduct R (Pi.single 0 1) (fun _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 0)
        (DirectSum.lof R R (fun _ : R ↦ DividedPowerGrassmann R 1 1) w₁ u)
        (DirectSum.lof R R (fun _ : R ↦ DividedPowerGrassmann R 1 1) w₂ v) =
      DirectSum.lof R R (fun _ : R ↦ DividedPowerGrassmann R 1 1) (w₁ + w₂) (u * v) := by
    intro w₁ w₂ u v
    dsimp only [contactEvenStarProduct]
    rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof, LinearMap.flip_apply]
    dsimp only [gradedEvenStarComponent, gradedStarComponentOfBound, LinearMap.mk₂_apply]
    rw [Finset.sum_eq_single 0]
    · simp [grcBracketEven_zero]
    · intro n _ hn0
      simp [Pi.single_eq_of_ne hn0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
  have hof : ∀ (w : R) (u : DividedPowerGrassmann R 1 1),
      DirectSum.of (fun _ : R ↦ DividedPowerGrassmann R 1 1) w u =
        DirectSum.lof R R (fun _ : R ↦ DividedPowerGrassmann R 1 1) w u := fun _ _ ↦ rfl
  intro f g h
  induction f using DirectSum.induction_on with
  | zero => simp
  | of w₁ u =>
      induction g using DirectSum.induction_on with
      | zero => simp
      | of w₂ v =>
          induction h using DirectSum.induction_on with
          | zero => simp
          | of w₃ z =>
              simp only [hof, hlof, add_assoc, mul_assoc]
          | add h₁ h₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | add g₁ g₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

end ContactStarProduct

end Papers.arxiv_2603_08280
end
