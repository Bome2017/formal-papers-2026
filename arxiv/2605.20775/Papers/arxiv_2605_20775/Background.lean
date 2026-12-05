module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Benayadi, Sofiane Bouarroudj, Hamza El
   Ouali, "Pseudo-Euclidean Novikov Superalgebras: Structure and Properties", arXiv:2605.20775,
   https://arxiv.org/abs/2605.20775, DOI: https://doi.org/10.1016/j.bulsci.2026.103971. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20775.Defs
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Section 2 Background: Superdimension, Operator Identities, LR-Superalgebras, and Levi-Civita

Formalization of Section 2 and the Approach 1 / Approach 2 equivalence at the
opening of Section 3 of Benayadi–Bouarroudj–El Ouali (`arXiv:2605.20775`):

- Super-adjoint characterizations and Lemma `\ref{evendimension}` (`even_finrank_odd_part`,
  `finrank_even_eq_finrank_odd`, `even_finrank_of_odd`).
- Lie-admissibility of left- and right-symmetric superalgebras, operator characterizations
  (`Eq. \eqref{mul}`, `Eq. \eqref{Nvleft}`, `Eq. \eqref{Leibniz}`), and opposite product `mulOp`.
- Proposition `\ref{My LR}` (`IsLRSuper.isLieAdmissibleSuper`,
  `IsLRSuper.isTwoStepSolvableLieSuper`).
- Proposition `\ref{LVCT}` (`IsLeviCivitaProd`, `leviCivitaProd`, `existsUnique_isLeviCivitaProd`),
  curvature (`superCurvature`, `leviCivitaCurvature`), flatness (Remark L675), and Approaches 1 & 2
  (Remark L782).

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), lines 449–825.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

private lemma map_units_smul' {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_linearMap_apply' {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_units_smul' {K : Type*} [CommRing K] (a : K) (u : ℤˣ) (b : K) :
    a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_eq_intCast_mul {K : Type*} [Ring K] (u : ℤˣ) (a : K) :
    u • a = ((u : ℤ) : K) * a := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma eq_zero_of_eq_neg {K : Type*} [Field K] [CharZero K] {a : K} (h : a = -a) :
    a = 0 := by
  have h2 : (2 : K) * a = 0 := by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel a
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Super-adjoints and Lemma `\ref{evendimension}` (Superdimension constraints) -/

section SuperDimAndAdjoint

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For an even product `mul` and homogeneous `u ∈ 𝒜 d`, `leftMul mul u` has parity `d`. -/
theorem isHomogeneous_leftMul {𝒜 : ZMod 2 → Submodule K V} {mul : V →ₗ[K] V →ₗ[K] V}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) {d : ZMod 2} {u : V} (hu : u ∈ 𝒜 d) :
    TauCeti.LinearMap.IsHomogeneous (leftMul mul u) 𝒜 𝒜 d :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hv ↦ by
    simpa only [leftMul_apply, add_zero, add_comm d i] using hmul hu hv

/-- For an even product `mul` and homogeneous `u ∈ 𝒜 d`, `rightMul 𝒜 mul u` has parity `d`. -/
theorem isHomogeneous_rightMul {𝒜 : ZMod 2 → Submodule K V} [DirectSum.Decomposition 𝒜]
    {mul : V →ₗ[K] V →ₗ[K] V} (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) {d : ZMod 2} {u : V}
    (hu : u ∈ 𝒜 d) : TauCeti.LinearMap.IsHomogeneous (rightMul 𝒜 mul u) 𝒜 𝒜 d :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun i v hv ↦ by
    rw [rightMul_apply_of_mem 𝒜 mul hu hv, koszulSign_smul_eq_ite]
    have hvu : mul v u ∈ 𝒜 (i + d) := by simpa only [add_zero] using hmul hv hu
    split_ifs
    · exact neg_mem hvu
    · exact hvu

/-- `IsLeftMulSkew` is equivalent to every homogeneous left multiplication operator being
`B`-super-antisymmetric. -/
theorem isLeftMulSkew_iff_isSuperSkewEnd {𝒜 : ZMod 2 → Submodule K V} {B : LinearMap.BilinForm K V}
    {mul : V →ₗ[K] V →ₗ[K] V} (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) :
    IsLeftMulSkew 𝒜 B mul ↔
      ∀ (d : ZMod 2) (u : V), u ∈ 𝒜 d → IsSuperSkewEnd 𝒜 B d (leftMul mul u) := by
  simp only [isLeftMulSkew_iff, isSuperSkewEnd_iff, leftMul_apply]
  exact ⟨fun h d u hu ↦ ⟨isHomogeneous_leftMul hmul hu, fun j v hv w ↦ h d j u v hu hv w⟩,
    fun h d j u v hu hv w ↦ (h d u hu).2 j v hv w⟩

variable [FiniteDimensional K V] {𝒱 : ZMod 2 → Submodule K V} [DirectSum.Decomposition 𝒱]

/-- Characterization of `B`-supersymmetric endomorphisms via `superAdjoint`: `f* = f`. -/
theorem isSuperSymmEnd_iff_superAdjoint_eq {p d : ZMod 2} {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 p B) {f : V →ₗ[K] V}
    (hf : TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d) :
    IsSuperSymmEnd 𝒱 B d f ↔ superAdjoint hPE d f = f := by
  rw [isSuperSymmEnd_iff]
  exact ⟨fun ⟨_, hS⟩ ↦ ((isSuperAdjoint_iff.mpr ⟨hf, hf, hS⟩).eq_superAdjoint hPE).symm,
    fun hEq ↦ ⟨hf, fun _ _ hu v ↦ by simpa only [hEq] using apply_superAdjoint hPE hf hu v⟩⟩

/-- Characterization of `B`-super-antisymmetric endomorphisms via `superAdjoint`: `f* = -f`. -/
theorem isSuperSkewEnd_iff_superAdjoint_eq_neg {p d : ZMod 2} {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 p B) {f : V →ₗ[K] V}
    (hf : TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d) :
    IsSuperSkewEnd 𝒱 B d f ↔ superAdjoint hPE d f = -f := by
  rw [isSuperSkewEnd_iff]
  refine ⟨fun ⟨_, hSk⟩ ↦ ((isSuperAdjoint_iff.mpr ⟨hf, hf.neg, fun i u hu v ↦ by
      rw [LinearMap.neg_apply, map_neg, smul_neg]; exact hSk i u hu v⟩).eq_superAdjoint hPE).symm,
    fun hEq ↦ ⟨hf, fun _ _ hu v ↦ ?_⟩⟩
  have h := apply_superAdjoint hPE hf hu v
  rwa [hEq, LinearMap.neg_apply, map_neg, smul_neg] at h

/-- Lemma `\ref{evendimension}`(i): on a finite-dimensional even pseudo-Euclidean superspace over a
field of characteristic zero, the odd subspace `V_1` has even dimension. -/
theorem IsPseudoEuclideanSuperspace.even_finrank_odd_part [CharZero K] {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 0 B) : Even (Module.finrank K (𝒱 1)) := by
  obtain ⟨hH, hS, hndB⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have halt : (B.restrict (𝒱 1)).IsAlt := fun x ↦ eq_zero_of_eq_neg <| by
    change B x.1 x.1 = -B x.1 x.1
    simpa only [koszulSign_one_one, Units.neg_smul, one_smul] using
      (isSuperSymmForm_iff.mp hS) 1 1 x.1 x.1 x.2 x.2
  have hnd : (B.restrict (𝒱 1)).Nondegenerate :=
    ⟨fun x hx ↦ Subtype.ext (hndB.1 x.1 fun y ↦ by
        rw [← proj_zero_add_proj_one 𝒱 y, map_add,
          (isHomogeneousForm_iff.mp hH) 1 0 x.1 _ x.2 (proj_mem 𝒱 0 y) (by decide), zero_add]
        exact hx ⟨proj 𝒱 1 y, proj_mem 𝒱 1 y⟩),
     fun x hx ↦ Subtype.ext (hndB.2 x.1 fun y ↦ by
        rw [← proj_zero_add_proj_one 𝒱 y, map_add, LinearMap.add_apply,
          (isHomogeneousForm_iff.mp hH) 0 1 _ x.1 (proj_mem 𝒱 0 y) x.2 (by decide), zero_add]
        exact hx ⟨proj 𝒱 1 y, proj_mem 𝒱 1 y⟩)⟩
  exact halt.even_finrank hnd

/-- Lemma `\ref{evendimension}`(ii) (part 1): on a finite-dimensional odd pseudo-Euclidean
superspace, the even and odd subspaces have equal dimension. -/
theorem IsPseudoEuclideanSuperspace.finrank_even_eq_finrank_odd {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 1 B) :
    Module.finrank K (𝒱 0) = Module.finrank K (𝒱 1) := by
  obtain ⟨hH, _, hndB⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hH' := isHomogeneousForm_iff.mp hH
  let φ₀ : ↥(𝒱 0) →ₗ[K] Module.Dual K ↥(𝒱 1) :=
    (LinearMap.lcomp K K (𝒱 1).subtype).comp (LinearMap.comp B (𝒱 0).subtype)
  let φ₁ : ↥(𝒱 1) →ₗ[K] Module.Dual K ↥(𝒱 0) :=
    (LinearMap.lcomp K K (𝒱 0).subtype).comp (LinearMap.comp B (𝒱 1).subtype)
  have hφ₀ : Function.Injective φ₀ := (injective_iff_map_eq_zero φ₀).mpr fun x hx ↦
    Subtype.ext (hndB.1 x.1 fun y ↦ by
      rw [← proj_zero_add_proj_one 𝒱 y, map_add, hH' 0 0 x.1 _ x.2 (proj_mem 𝒱 0 y) (by decide),
        zero_add]
      exact LinearMap.congr_fun hx ⟨proj 𝒱 1 y, proj_mem 𝒱 1 y⟩)
  have hφ₁ : Function.Injective φ₁ := (injective_iff_map_eq_zero φ₁).mpr fun x hx ↦
    Subtype.ext (hndB.1 x.1 fun y ↦ by
      rw [← proj_zero_add_proj_one 𝒱 y, map_add, hH' 1 1 x.1 _ x.2 (proj_mem 𝒱 1 y) (by decide),
        add_zero]
      exact LinearMap.congr_fun hx ⟨proj 𝒱 0 y, proj_mem 𝒱 0 y⟩)
  exact le_antisymm
    (by simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hφ₀)
    (by simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hφ₁)

/-- Lemma `\ref{evendimension}`(ii) (part 2): a finite-dimensional odd pseudo-Euclidean superspace
has even total dimension. -/
theorem IsPseudoEuclideanSuperspace.even_finrank_of_odd {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 1 B) : Even (Module.finrank K V) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (𝒱 0) (𝒱 1)
  rw [Superalgebra.sup_eq_top 𝒱, Superalgebra.inf_eq_bot 𝒱, finrank_top, finrank_bot,
    add_zero, ← hPE.finrank_even_eq_finrank_odd] at h
  exact ⟨Module.finrank K ↥(𝒱 0), h⟩

end SuperDimAndAdjoint

/-! ### Operator identities, opposite product, and Lie-admissibility (Section 2.2) -/

section SuperalgebraOps

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]

private lemma rightMul_rightMul_of_mem {mul : A →ₗ[K] A →ₗ[K] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) {i j k : ZMod 2} {u v w : A}
    (hu : u ∈ 𝒜 i) (hv : v ∈ 𝒜 j) (hw : w ∈ 𝒜 k) :
    rightMul 𝒜 mul u (rightMul 𝒜 mul v w) =
      (koszulSign (i + j) k * koszulSign i j) • mul (mul w v) u := by
  have hwv : mul w v ∈ 𝒜 (k + j) := by simpa only [add_zero] using hmul hw hv
  rw [rightMul_apply_of_mem 𝒜 mul hv hw, map_units_smul',
    rightMul_apply_of_mem 𝒜 mul hu hwv, smul_smul, koszulSign_add_right, koszulSign_add_left]
  congr 1; ac_rfl

/-- Every left-symmetric superalgebra is Lie-admissible (Section 2.2, L541). -/
theorem IsLeftSymmSuper.isLieAdmissibleSuper {mul : A →ₗ[K] A →ₗ[K] A}
    (hLS : IsLeftSymmSuper 𝒜 mul) : IsLieAdmissibleSuper 𝒜 mul := by
  obtain ⟨he, hass⟩ := (isLeftSymmSuper_iff 𝒜).mp hLS
  refine ⟨he, fun i j k x y z hx hy hz ↦ ?_⟩
  rw [superJacobiatorHom_unnormSuperComm he hx hy hz, hass i j x y hx hy z,
    hass j k y z hy hz x, hass k i z x hz hx y, smul_smul, smul_smul, smul_smul,
    koszulSign_comm k i]
  abel

/-- Every right-symmetric superalgebra is Lie-admissible (Section 2.2, L541). -/
theorem IsRightSymmSuper.isLieAdmissibleSuper {mul : A →ₗ[K] A →ₗ[K] A}
    (hRS : IsRightSymmSuper 𝒜 mul) : IsLieAdmissibleSuper 𝒜 mul := by
  obtain ⟨he, hass⟩ := (isRightSymmSuper_iff 𝒜).mp hRS
  refine ⟨he, fun i j k x y z hx hy hz ↦ ?_⟩
  rw [superJacobiatorHom_unnormSuperComm he hx hy hz, hass j k y z hy hz x,
    hass k i z x hz hx y, hass i j x y hx hy z, smul_smul, smul_smul, smul_smul,
    mul_comm (koszulSign i k) (koszulSign j k), koszulSign_comm k i,
    mul_comm (koszulSign i j) (koszulSign i k), mul_comm (koszulSign j k) (koszulSign i j)]
  abel

/-- Every Novikov superalgebra is Lie-admissible. -/
theorem IsNovikovSuper.isLieAdmissibleSuper {mul : A →ₗ[K] A →ₗ[K] A}
    (hN : IsNovikovSuper 𝒜 mul) : IsLieAdmissibleSuper 𝒜 mul :=
  ((isNovikovSuper_iff 𝒜).mp hN).1.isLieAdmissibleSuper

/-- `Eq. \eqref{mul}` (left-symmetric part): an even product is left-symmetric iff
`L_{[u, v]} = [L_u, L_v]` for all homogeneous `u, v`. -/
theorem isLeftSymmSuper_iff_leftMul_superComm (mul : A →ₗ[K] A →ₗ[K] A) :
    IsLeftSymmSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j →
          leftMul mul (unnormSuperComm 𝒜 mul u v) =
            supercommutator i j (leftMul mul u) (leftMul mul v) := by
  rw [isLeftSymmSuper_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j u v hu hv ↦ LinearMap.ext fun w ↦ ?_,
      fun h i j u v hu hv w ↦ ?_⟩
  · have h' := h i j u v hu hv w
    simp only [LinearMap.mulAssociator_apply, smul_sub] at h'
    simp only [leftMul_apply, unnormSuperComm_apply_of_mem 𝒜 mul hu hv, map_sub, map_units_smul',
      LinearMap.sub_apply, units_smul_linearMap_apply', supercommutator_linearMap_apply]
    exact sub_eq_sub_iff_sub_eq_sub.mp h'
  · have h' := LinearMap.congr_fun (h i j u v hu hv) w
    simp only [leftMul_apply, unnormSuperComm_apply_of_mem 𝒜 mul hu hv, map_sub, map_units_smul',
      LinearMap.sub_apply, units_smul_linearMap_apply', supercommutator_linearMap_apply] at h'
    simp only [LinearMap.mulAssociator_apply, smul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr h'

/-- `Eq. \eqref{mul}` (right-symmetric part): an even product is right-symmetric iff
`R_{[u, v]} = -[R_u, R_v]` for all homogeneous `u, v`. -/
theorem isRightSymmSuper_iff_rightMul_superComm (mul : A →ₗ[K] A →ₗ[K] A) :
    IsRightSymmSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j →
          rightMul 𝒜 mul (unnormSuperComm 𝒜 mul u v) =
            -supercommutator i j (rightMul 𝒜 mul u) (rightMul 𝒜 mul v) := by
  have haux : ∀ (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) {i j k : ZMod 2} {u v w : A},
      u ∈ 𝒜 i → v ∈ 𝒜 j → w ∈ 𝒜 k →
      (rightMul 𝒜 mul (unnormSuperComm 𝒜 mul u v) w =
        (-supercommutator i j (rightMul 𝒜 mul u) (rightMul 𝒜 mul v)) w ↔
        LinearMap.mulAssociator mul w u v =
          koszulSign i j • LinearMap.mulAssociator mul w v u) := by
    intro hmul i j k u v w hu hv hw
    have huv : unnormSuperComm 𝒜 mul u v ∈ 𝒜 (i + j) := by
      simpa only [add_zero] using isHomogeneousBilinearMap_unnormSuperComm 𝒜 hmul hu hv
    rw [rightMul_apply_of_mem 𝒜 mul huv hw, unnormSuperComm_apply_of_mem 𝒜 mul hu hv, map_sub,
      map_units_smul', LinearMap.neg_apply, supercommutator_linearMap_apply,
      rightMul_rightMul_of_mem hmul hu hv hw, rightMul_rightMul_of_mem hmul hv hu hw, smul_smul,
      add_comm j i, koszulSign_comm j i, mul_left_comm, koszulSign_mul_self, mul_one, neg_sub,
      ← smul_smul (koszulSign (i + j) k), ← smul_sub]
    refine ⟨fun heq ↦ ?_, fun hass ↦ ?_⟩
    · have h' := congrArg (koszulSign (i + j) k • ·) heq
      simp only [smul_smul, koszulSign_mul_self, one_smul] at h'
      simp only [LinearMap.mulAssociator_apply, smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp h'.symm
    · simp only [LinearMap.mulAssociator_apply, smul_sub] at hass
      exact congrArg (koszulSign (i + j) k • ·) (sub_eq_sub_iff_sub_eq_sub.mpr hass).symm
  rw [isRightSymmSuper_iff]
  refine and_congr_right fun hmul ↦ ⟨fun h i j u v hu hv ↦
      linearMap_ext_of_mem 𝒜 fun _ _ hw ↦ (haux hmul hu hv hw).mpr (h i j u v hu hv _),
      fun h i j u v hu hv w ↦ ?_⟩
  have h0 := (haux hmul hu hv (proj_mem 𝒜 0 w)).mp (LinearMap.congr_fun (h i j u v hu hv) _)
  have h1 := (haux hmul hu hv (proj_mem 𝒜 1 w)).mp (LinearMap.congr_fun (h i j u v hu hv) _)
  rw [← proj_zero_add_proj_one 𝒜 w]
  simp only [LinearMap.mulAssociator_apply, map_add, LinearMap.add_apply] at h0 h1 ⊢
  rw [show mul (mul (proj 𝒜 0 w) u) v + mul (mul (proj 𝒜 1 w) u) v -
      (mul (proj 𝒜 0 w) (mul u v) + mul (proj 𝒜 1 w) (mul u v)) =
      (mul (mul (proj 𝒜 0 w) u) v - mul (proj 𝒜 0 w) (mul u v)) +
      (mul (mul (proj 𝒜 1 w) u) v - mul (proj 𝒜 1 w) (mul u v)) by abel, h0, h1, ← smul_add]
  congr 1; abel

variable (𝒜) in
/-- The opposite superalgebra product `u •_opp v := -(-1)^(|u||v|) v • u` (Section 2.2, L551). -/
def mulOp (mul : A →ₗ[K] A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  -rightMul 𝒜 mul

theorem mulOp_def (mul : A →ₗ[K] A →ₗ[K] A) : mulOp 𝒜 mul = -rightMul 𝒜 mul := by rfl

/-- Evaluation of `mulOp 𝒜 mul` on homogeneous elements `u ∈ 𝒜 i`, `v ∈ 𝒜 j`. -/
theorem mulOp_apply_of_mem (mul : A →ₗ[K] A →ₗ[K] A) {i j : ZMod 2} {u v : A}
    (hu : u ∈ 𝒜 i) (hv : v ∈ 𝒜 j) : mulOp 𝒜 mul u v = -(koszulSign i j • mul v u) := by
  rw [mulOp_def, LinearMap.neg_apply, LinearMap.neg_apply, rightMul_apply_of_mem 𝒜 mul hu hv]

/-- `mulOp` is an involution on bilinear products. -/
theorem mulOp_mulOp (mul : A →ₗ[K] A →ₗ[K] A) : mulOp 𝒜 (mulOp 𝒜 mul) = mul :=
  bilinearMap_ext_of_mem 𝒜 fun i j u hu v hv ↦ by
    rw [mulOp_apply_of_mem _ hu hv, mulOp_apply_of_mem _ hv hu, smul_neg, neg_neg, smul_smul,
      koszulSign_comm i j, koszulSign_mul_self, one_smul]

/-- `mulOp` preserves evenness of a superalgebra product. -/
theorem isHomogeneousBilinearMap_mulOp {mul : A →ₗ[K] A →ₗ[K] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) : IsHomogeneousBilinearMap 𝒜 0 (mulOp 𝒜 mul) := by
  intro i j u v hu hv
  rw [mulOp_apply_of_mem _ hu hv, add_zero, koszulSign_smul_eq_ite]
  have hvu : mul v u ∈ 𝒜 (i + j) := by simpa only [add_zero, add_comm j i] using hmul hv hu
  split_ifs
  · simpa only [neg_neg] using hvu
  · exact neg_mem hvu

/-- `mulOp` preserves the supercommutator: `[u, v]_{•_opp} = [u, v]_•`. -/
theorem unnormSuperComm_mulOp (mul : A →ₗ[K] A →ₗ[K] A) :
    unnormSuperComm 𝒜 (mulOp 𝒜 mul) = unnormSuperComm 𝒜 mul :=
  bilinearMap_ext_of_mem 𝒜 fun i j u hu v hv ↦ by
    rw [unnormSuperComm_apply_of_mem 𝒜 _ hu hv, unnormSuperComm_apply_of_mem 𝒜 _ hu hv,
      mulOp_apply_of_mem _ hu hv, mulOp_apply_of_mem _ hv hu, smul_neg, sub_neg_eq_add,
      smul_smul, koszulSign_comm i j, koszulSign_mul_self, one_smul, add_comm, sub_eq_add_neg]

/-- Dual form of L551: `(A, •)` is right-symmetric iff `(A, •_opp)` is left-symmetric. -/
theorem isRightSymmSuper_iff_isLeftSymmSuper_mulOp (mul : A →ₗ[K] A →ₗ[K] A) :
    IsRightSymmSuper 𝒜 mul ↔ IsLeftSymmSuper 𝒜 (mulOp 𝒜 mul) := by
  rw [isRightSymmSuper_iff_rightMul_superComm, isLeftSymmSuper_iff_leftMul_superComm,
    unnormSuperComm_mulOp]
  have heven : IsHomogeneousBilinearMap 𝒜 0 mul ↔ IsHomogeneousBilinearMap 𝒜 0 (mulOp 𝒜 mul) :=
    ⟨isHomogeneousBilinearMap_mulOp, fun h ↦ by
      simpa only [mulOp_mulOp] using isHomogeneousBilinearMap_mulOp h⟩
  have hleft : ∀ u : A, leftMul (mulOp 𝒜 mul) u = -rightMul 𝒜 mul u := fun u ↦
    LinearMap.ext fun v ↦ by rw [leftMul_apply, mulOp_def, LinearMap.neg_apply, LinearMap.neg_apply]
  refine and_congr heven (forall₅_congr fun i j u v _ ↦ forall_congr' fun _ ↦ ?_)
  rw [hleft, hleft, hleft, supercommutator_neg_left, supercommutator_neg_right, neg_neg,
    neg_eq_iff_eq_neg]

/-- Section 2.2 (L551): `(A, •)` is left-symmetric iff `(A, •_opp)` is right-symmetric. -/
theorem isLeftSymmSuper_iff_isRightSymmSuper_mulOp (mul : A →ₗ[K] A →ₗ[K] A) :
    IsLeftSymmSuper 𝒜 mul ↔ IsRightSymmSuper 𝒜 (mulOp 𝒜 mul) := by
  rw [isRightSymmSuper_iff_isLeftSymmSuper_mulOp, mulOp_mulOp]

omit [DirectSum.Decomposition 𝒜] in
/-- Operator characterization of `L`-superalgebras: `[L_u, L_v] = 0` for homogeneous `u, v`. -/
theorem isLSuper_iff_leftMul_supercommutator_eq_zero (mul : A →ₗ[K] A →ₗ[K] A) :
    IsLSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j →
          supercommutator i j (leftMul mul u) (leftMul mul v) = 0 := by
  rw [isLSuper_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j u v hu hv ↦ LinearMap.ext fun w ↦ by
      simp only [supercommutator_linearMap_apply, LinearMap.zero_apply, leftMul_apply, sub_eq_zero]
      exact h i j u v hu hv w,
    fun h i j u v hu hv w ↦ by
      simpa only [supercommutator_linearMap_apply, LinearMap.zero_apply, leftMul_apply,
        sub_eq_zero] using LinearMap.congr_fun (h i j u v hu hv) w⟩

/-- Operator characterization of `R`-superalgebras: `R_u ∘ R_v = (-1)^(|u||v|) R_v ∘ R_u`. -/
theorem isRSuper_iff_rightMul_comp_comm (mul : A →ₗ[K] A →ₗ[K] A) :
    IsRSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j →
          (rightMul 𝒜 mul u).comp (rightMul 𝒜 mul v) =
            koszulSign i j • (rightMul 𝒜 mul v).comp (rightMul 𝒜 mul u) := by
  have haux : ∀ (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) {i j k : ZMod 2} {u v w : A},
      u ∈ 𝒜 i → v ∈ 𝒜 j → w ∈ 𝒜 k →
      (rightMul 𝒜 mul u (rightMul 𝒜 mul v w) =
        koszulSign i j • rightMul 𝒜 mul v (rightMul 𝒜 mul u w) ↔
        mul (mul w u) v = koszulSign i j • mul (mul w v) u) := by
    intro hmul i j k u v w hu hv hw
    rw [rightMul_rightMul_of_mem hmul hu hv hw, rightMul_rightMul_of_mem hmul hv hu hw,
      smul_smul, add_comm j i, koszulSign_comm j i, mul_left_comm, koszulSign_mul_self, mul_one]
    exact ⟨fun heq ↦ by
      simpa only [smul_smul, ← mul_assoc, koszulSign_mul_self, one_mul, one_smul] using
        congrArg (koszulSign (i + j) k • ·) heq.symm,
      fun hR ↦ by rw [hR, smul_smul]⟩
  rw [isRSuper_iff]
  refine and_congr_right fun hmul ↦ ⟨fun h i j u v hu hv ↦
      linearMap_ext_of_mem 𝒜 fun _ _ hw ↦ by
        rw [LinearMap.comp_apply, units_smul_linearMap_apply', LinearMap.comp_apply]
        exact (haux hmul hu hv hw).mpr (h i j u v hu hv _),
      fun h i j u v hu hv w ↦ ?_⟩
  have h0 := (haux hmul hu hv (proj_mem 𝒜 0 w)).mp (by
    simpa only [LinearMap.comp_apply, units_smul_linearMap_apply'] using
      LinearMap.congr_fun (h i j u v hu hv) (proj 𝒜 0 w))
  have h1 := (haux hmul hu hv (proj_mem 𝒜 1 w)).mp (by
    simpa only [LinearMap.comp_apply, units_smul_linearMap_apply'] using
      LinearMap.congr_fun (h i j u v hu hv) (proj 𝒜 1 w))
  rw [← proj_zero_add_proj_one 𝒜 w]
  simp only [map_add, LinearMap.add_apply, smul_add, h0, h1]

/-- Operator characterization of `R`-superalgebras in supercommutator form: `[R_u, R_v] = 0`. -/
theorem isRSuper_iff_rightMul_supercommutator_eq_zero (mul : A →ₗ[K] A →ₗ[K] A) :
    IsRSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j →
          supercommutator i j (rightMul 𝒜 mul u) (rightMul 𝒜 mul v) = 0 := by
  rw [isRSuper_iff_rightMul_comp_comm]
  refine and_congr_right fun _ ↦
    ⟨fun h i j u v hu hv ↦ sub_eq_zero.mpr (h i j u v hu hv),
     fun h i j u v hu hv ↦ sub_eq_zero.mp (h i j u v hu hv)⟩

/-- `Eq. \eqref{Nvleft}` (L559): a superalgebra is Novikov iff `L_{[u, v]} = [L_u, L_v]` and
`R_u ∘ R_v = (-1)^(|u||v|) R_v ∘ R_u` for all homogeneous `u, v`. -/
theorem isNovikovSuper_iff_mul_ops (mul : A →ₗ[K] A →ₗ[K] A) :
    IsNovikovSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        (∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j →
          leftMul mul (unnormSuperComm 𝒜 mul u v) =
            supercommutator i j (leftMul mul u) (leftMul mul v)) ∧
        (∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j →
          (rightMul 𝒜 mul u).comp (rightMul 𝒜 mul v) =
            koszulSign i j • (rightMul 𝒜 mul v).comp (rightMul 𝒜 mul u)) := by
  rw [isNovikovSuper_iff, isLeftSymmSuper_iff_leftMul_superComm, isRSuper_iff_rightMul_comp_comm]
  exact ⟨fun ⟨⟨he, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨he, h1, h2⟩, fun ⟨he, h1, h2⟩ ↦ ⟨⟨he, h1⟩, ⟨he, h2⟩⟩⟩

omit [DirectSum.Decomposition 𝒜] in
/-- Operator characterization of left-Leibniz superalgebras (`Eq. \eqref{Leibniz}`):
`L_{u • v} = [L_u, L_v]` for all homogeneous `u, v`. -/
theorem isLeftLeibnizSuper_iff_leftMul_mul (mul : A →ₗ[K] A →ₗ[K] A) :
    IsLeftLeibnizSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j →
          leftMul mul (mul u v) = supercommutator i j (leftMul mul u) (leftMul mul v) := by
  rw [isLeftLeibnizSuper_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j u v hu hv ↦ LinearMap.ext fun w ↦ by
      simp only [leftMul_apply, supercommutator_linearMap_apply]; exact h i j u v hu hv w,
    fun h i j u v hu hv w ↦ by
      simpa only [leftMul_apply, supercommutator_linearMap_apply] using
        LinearMap.congr_fun (h i j u v hu hv) w⟩

end SuperalgebraOps

/-! ### Proposition `\ref{My LR}` (`LR`-superalgebras are Lie-admissible and `2`-step solvable) -/

section LRSuper

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]

/-- Proposition `\ref{My LR}` (part 1): every `LR`-superalgebra is Lie-admissible, so `A⁻` is a
Lie superalgebra. -/
theorem IsLRSuper.isLieAdmissibleSuper {mul : A →ₗ[K] A →ₗ[K] A} (hLR : IsLRSuper 𝒜 mul) :
    IsLieAdmissibleSuper 𝒜 mul := by
  obtain ⟨hL, hR⟩ := (isLRSuper_iff 𝒜).mp hLR
  obtain ⟨he, hL'⟩ := (isLSuper_iff 𝒜).mp hL
  obtain ⟨_, hR'⟩ := (isRSuper_iff 𝒜).mp hR
  refine ⟨he, fun i j k x y z hx hy hz ↦ ?_⟩
  rw [superJacobiatorHom_unnormSuperComm he hx hy hz]
  simp only [LinearMap.mulAssociator_apply, smul_sub]
  rw [hR' j k y z hy hz x, hR' k i z x hz hx y, hR' i j x y hx hy z,
    hL' i j x y hx hy z, hL' j k y z hy hz x, hL' k i z x hz hx y]
  simp only [smul_smul, koszulSign_comm k i, mul_comm (koszulSign j k) (koszulSign i k),
    mul_comm (koszulSign i j) (koszulSign i k), mul_comm (koszulSign j k) (koszulSign i j)]
  abel

omit [DirectSum.Decomposition 𝒜] in
/-- Intermediate supercommutativity of products in an `LR`-superalgebra (proof of
Proposition `\ref{My LR}`, L607–615). -/
theorem IsLRSuper.mul_mul_supercomm {mul : A →ₗ[K] A →ₗ[K] A} (hLR : IsLRSuper 𝒜 mul)
    {i j k l : ZMod 2} {u v w z : A} (hu : u ∈ 𝒜 i) (hv : v ∈ 𝒜 j) (hw : w ∈ 𝒜 k) (hz : z ∈ 𝒜 l) :
    mul (mul u v) (mul w z) = koszulSign (i + j) (k + l) • mul (mul w z) (mul u v) := by
  obtain ⟨hL, hR⟩ := (isLRSuper_iff 𝒜).mp hLR
  obtain ⟨he, hL'⟩ := (isLSuper_iff 𝒜).mp hL
  obtain ⟨_, hR'⟩ := (isRSuper_iff 𝒜).mp hR
  have hwz : mul w z ∈ 𝒜 (k + l) := by simpa only [add_zero] using he hw hz
  have huz : mul u z ∈ 𝒜 (i + l) := by simpa only [add_zero] using he hu hz
  have hwv : mul w v ∈ 𝒜 (k + j) := by simpa only [add_zero] using he hw hv
  rw [hR' j (k + l) v (mul w z) hv hwz u, hL' i k u w hu hw z, map_units_smul',
    units_smul_linearMap_apply', hR' (i + l) j (mul u z) v huz hv w,
    hL' (k + j) i (mul w v) u hwv hu z, hR' j l v z hv hz w, map_units_smul',
    hL' i (k + l) u (mul w z) hu hwz v]
  simp only [smul_smul]
  congr 1; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide

/-- In an `LR`-superalgebra, all products supercommute: `[x, y]_• = 0` for `x, y ∈ A • A`. -/
theorem IsLRSuper.unnormSuperComm_eq_zero_of_mem_prodSubmodule {mul : A →ₗ[K] A →ₗ[K] A}
    (hLR : IsLRSuper 𝒜 mul) {x y : A} (hx : x ∈ prodSubmodule mul) (hy : y ∈ prodSubmodule mul) :
    unnormSuperComm 𝒜 mul x y = 0 := by
  have he : IsHomogeneousBilinearMap 𝒜 0 mul := ((isLSuper_iff 𝒜).mp ((isLRSuper_iff 𝒜).mp hLR).1).1
  have hgen : ∀ u v w z : A, unnormSuperComm 𝒜 mul (mul u v) (mul w z) = 0 := by
    have hhom : ∀ {i j k l : ZMod 2} {u v w z : A},
        u ∈ 𝒜 i → v ∈ 𝒜 j → w ∈ 𝒜 k → z ∈ 𝒜 l →
        unnormSuperComm 𝒜 mul (mul u v) (mul w z) = 0 := fun {i j k l u v w z} hu hv hw hz ↦ by
      have huv : mul u v ∈ 𝒜 (i + j) := by simpa only [add_zero] using he hu hv
      have hwz : mul w z ∈ 𝒜 (k + l) := by simpa only [add_zero] using he hw hz
      rw [unnormSuperComm_apply_of_mem 𝒜 mul huv hwz, hLR.mul_mul_supercomm hu hv hw hz, sub_self]
    intro u v w z
    rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v,
      ← proj_zero_add_proj_one 𝒜 w, ← proj_zero_add_proj_one 𝒜 z]
    simp only [map_add, LinearMap.add_apply,
      hhom (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _), add_zero]
  have hker : prodSubmodule mul ≤ LinearMap.ker (unnormSuperComm 𝒜 mul x) := by
    rw [prodSubmodule_le_iff]
    intro w z
    change x ∈ LinearMap.ker ((unnormSuperComm 𝒜 mul).flip (mul w z))
    exact (prodSubmodule_le_iff.mpr fun u v ↦ hgen u v w z) hx
  exact hker hy

/-- Proposition `\ref{My LR}` (part 2): if `(A, •)` is an `LR`-superalgebra, then its sub-adjacent
Lie superalgebra `A⁻` is `2`-step solvable (`[[A, A], [A, A]] = 0`). -/
theorem IsLRSuper.isTwoStepSolvableLieSuper {mul : A →ₗ[K] A →ₗ[K] A} (hLR : IsLRSuper 𝒜 mul) :
    let _ := hLR.isLieAdmissibleSuper.toLieSuperalgebra
    IsTwoStepSolvableLieSuper 𝒜 := by
  let _ := hLR.isLieAdmissibleSuper.toLieSuperalgebra
  rw [isTwoStepSolvableLieSuper_iff]
  intro u v w z
  have hmem : ∀ a b : A, unnormSuperComm 𝒜 mul a b ∈ prodSubmodule mul := fun a b ↦ by
    rw [unnormSuperComm_apply]
    exact sub_mem (mul_mem_prodSubmodule mul a b)
      (add_mem (mul_mem_prodSubmodule mul b (proj 𝒜 0 a))
        (mul_mem_prodSubmodule mul (proj 𝒜 0 b - proj 𝒜 1 b) (proj 𝒜 1 a)))
  exact hLR.unnormSuperComm_eq_zero_of_mem_prodSubmodule (hmem u v) (hmem w z)

end LRSuper

/-! ### Section 2.3: The Levi-Civita product, curvature, flatness, and Approaches 1 & 2 -/

section LeviCivita

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable (𝒢 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒢]

/-- A bilinear product `mul` on a pseudo-Euclidean Lie superalgebra `(g, 𝒢, [·, ·], B)` is a
Levi-Civita product if it is even, torsion-free (`[u, v]_• = [u, v]`, `Eq. \eqref{torsion1}`),
and metric-compatible (`L^•` is `B`-antisymmetric, `Eq. \eqref{compatibl1}`). -/
def IsLeviCivitaProd [LieSuperalgebra K 𝒢] (B : LinearMap.BilinForm K A)
    (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  IsHomogeneousBilinearMap 𝒢 0 mul ∧
    unnormSuperComm 𝒢 mul = LieSuperalgebra.bracket 𝒢 ∧
    IsLeftMulSkew 𝒢 B mul

@[simp] theorem isLeviCivitaProd_iff [LieSuperalgebra K 𝒢] {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} :
    IsLeviCivitaProd 𝒢 B mul ↔
      IsHomogeneousBilinearMap 𝒢 0 mul ∧
        unnormSuperComm 𝒢 mul = LieSuperalgebra.bracket 𝒢 ∧
        IsLeftMulSkew 𝒢 B mul := Iff.rfl

section LeviCivitaDot
variable {𝒢}

/-- `Eq. \eqref{lv-lie}` (Koszul formula): every Levi-Civita product satisfies
`2 B(u • v, w) = B([u, v], w) - (-1)^{|u||v|+|u||w|} B([v, w], u)
  + (-1)^{|v||w|+|u||w|} B([w, u], v)`. -/
theorem IsLeviCivitaProd.koszul_formula [LieSuperalgebra K 𝒢] {B : LinearMap.BilinForm K A}
    (hS : IsSuperSymmForm 𝒢 B) {mul : A →ₗ[K] A →ₗ[K] A} (hLC : IsLeviCivitaProd 𝒢 B mul)
    {i j k : ZMod 2} {u v w : A} (hu : u ∈ 𝒢 i) (hv : v ∈ 𝒢 j) (hw : w ∈ 𝒢 k) :
    (2 : K) * B (mul u v) w =
      B (LieSuperalgebra.bracket 𝒢 u v) w -
        (koszulSign i j * koszulSign i k) • B (LieSuperalgebra.bracket 𝒢 v w) u +
        (koszulSign j k * koszulSign i k) • B (LieSuperalgebra.bracket 𝒢 w u) v := by
  have hS' := isSuperSymmForm_iff.mp hS
  have hSk := (isLeftMulSkew_iff 𝒢).mp hLC.2.2
  have hcyc : ∀ {a b c : ZMod 2} {x y z : A}, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      B (LieSuperalgebra.bracket 𝒢 x y) z =
        B (mul x y) z + (koszulSign a b * koszulSign a c) • B (mul y z) x :=
    fun {a b c x y z} hx hy hz ↦ by
      have hbr : LieSuperalgebra.bracket 𝒢 x y = mul x y - koszulSign a b • mul y x := by
        rw [← hLC.2.1, unnormSuperComm_apply_of_mem 𝒢 mul hx hy]
      have hyz : mul y z ∈ 𝒢 (b + c) := by simpa only [add_zero] using hLC.1 hy hz
      rw [hbr, map_sub, LinearMap.sub_apply, map_units_smul', units_smul_linearMap_apply',
        hSk b a y x hy hx z, smul_neg, sub_neg_eq_add, smul_smul, koszulSign_comm a b,
        koszulSign_mul_self, one_smul, hS' (b + c) a (mul y z) x hyz hx, koszulSign_add_left,
        koszulSign_comm b a, koszulSign_comm c a]
  rw [hcyc hu hv hw, hcyc hv hw hu, hcyc hw hu hv, smul_add, smul_add, smul_smul, smul_smul,
    show (koszulSign i j * koszulSign i k) * (koszulSign j k * koszulSign j i) =
      koszulSign j k * koszulSign i k by fin_cases i <;> fin_cases j <;> fin_cases k <;> decide,
    show (koszulSign j k * koszulSign i k) * (koszulSign k i * koszulSign k j) = 1 by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> decide, one_smul]
  ring

/-- Proposition `\ref{LVCT}` (uniqueness): a pseudo-Euclidean Lie superalgebra over a field of
characteristic zero has at most one Levi-Civita product. -/
theorem IsLeviCivitaProd.unique [CharZero K] [LieSuperalgebra K 𝒢] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒢 p B)
    {mul₁ mul₂ : A →ₗ[K] A →ₗ[K] A}
    (h₁ : IsLeviCivitaProd 𝒢 B mul₁) (h₂ : IsLeviCivitaProd 𝒢 B mul₂) : mul₁ = mul₂ := by
  obtain ⟨_, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  refine bilinearMap_ext_of_mem 𝒢 fun i j u hu v hv ↦ sub_eq_zero.mp (hnd.1 _ fun w ↦ ?_)
  rw [← proj_zero_add_proj_one 𝒢 w, map_add]
  have hcell : ∀ k : ZMod 2, B (mul₁ u v - mul₂ u v) (proj 𝒢 k w) = 0 := fun k ↦ by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact mul_left_cancel₀ two_ne_zero
      ((h₁.koszul_formula hS hu hv (proj_mem 𝒢 k w)).trans
        (h₂.koszul_formula hS hu hv (proj_mem 𝒢 k w)).symm)
  rw [hcell 0, hcell 1, add_zero]

/-- Relation `ad_u = L^•_u - R^•_u` for a Levi-Civita product (L659). -/
theorem IsLeviCivitaProd.bracket_eq_leftMul_sub_rightMul [LieSuperalgebra K 𝒢]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A} (hLC : IsLeviCivitaProd 𝒢 B mul)
    (u : A) : LieSuperalgebra.bracket 𝒢 u = leftMul mul u - rightMul 𝒢 mul u :=
  LinearMap.ext fun v ↦ by
    rw [← hLC.2.1, LinearMap.sub_apply, unnormSuperComm_eq_leftMul_sub_rightMul 𝒢 mul u v]

end LeviCivitaDot

/-- The curvature operator `R(u, v) = L^•_{[u, v]_•} - [L^•_u, L^•_v]` extended bilinearly via
homogeneous projections (Section 2.3, L665). -/
def superCurvature (mul : A →ₗ[K] A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] (A →ₗ[K] A) :=
  LinearMap.mk₂ K
    (fun u v ↦
      leftMul mul (unnormSuperComm 𝒢 mul u v) -
        ((leftMul mul u).comp (leftMul mul v) -
          ((leftMul mul v).comp (leftMul mul (proj 𝒢 0 u)) +
            (leftMul mul (proj 𝒢 0 v - proj 𝒢 1 v)).comp (leftMul mul (proj 𝒢 1 u)))))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        leftMul_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, leftMul_apply, smul_sub, smul_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        leftMul_apply, add_sub_add_comm]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, leftMul_apply, map_smul, smul_sub, smul_add, map_sub])

/-- On homogeneous elements `u ∈ 𝒢 i`, `v ∈ 𝒢 j`,
`superCurvature 𝒢 mul u v = L^•_{[u, v]_•} - [L^•_u, L^•_v]`. -/
theorem superCurvature_apply_of_mem (mul : A →ₗ[K] A →ₗ[K] A) {i j : ZMod 2} {u v : A}
    (hu : u ∈ 𝒢 i) (hv : v ∈ 𝒢 j) :
    superCurvature 𝒢 mul u v =
      leftMul mul (unnormSuperComm 𝒢 mul u v) -
        supercommutator i j (leftMul mul u) (leftMul mul v) := by
  refine LinearMap.ext fun w ↦ ?_
  simp only [superCurvature, LinearMap.mk₂_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, supercommutator_linearMap_apply, leftMul_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [proj_of_mem_same 𝒢 hu, proj_of_mem_ne (j := 1) 𝒢 hu (by decide)]; simp
  · rw [proj_of_mem_same 𝒢 hu, proj_of_mem_ne (j := 1) 𝒢 hu (by decide)]; simp
  · rw [proj_of_mem_ne (j := 0) 𝒢 hu (by decide), proj_of_mem_same 𝒢 hu,
      proj_of_mem_same 𝒢 hv, proj_of_mem_ne (j := 1) 𝒢 hv (by decide)]; simp
  · rw [proj_of_mem_ne (j := 0) 𝒢 hu (by decide), proj_of_mem_same 𝒢 hu,
      proj_of_mem_ne (j := 0) 𝒢 hv (by decide), proj_of_mem_same 𝒢 hv]; simp

section LeviCivitaFinDim

variable [FiniteDimensional K A] [CharZero K]

private def koszulCell [LieSuperalgebra K 𝒢] (B : LinearMap.BilinForm K A)
    (i j k : ZMod 2) (u v w : A) : K :=
  (2 : K)⁻¹ *
    (B (LieSuperalgebra.bracket 𝒢 (proj 𝒢 i u) (proj 𝒢 j v)) (proj 𝒢 k w) -
      ((koszulSign i j * koszulSign i k : ℤ) : K) *
        B (LieSuperalgebra.bracket 𝒢 (proj 𝒢 j v) (proj 𝒢 k w)) (proj 𝒢 i u) +
      ((koszulSign j k * koszulSign i k : ℤ) : K) *
        B (LieSuperalgebra.bracket 𝒢 (proj 𝒢 k w) (proj 𝒢 i u)) (proj 𝒢 j v))

/-- Canonical Levi-Civita product on a finite-dimensional pseudo-Euclidean Lie superalgebra over a
field of characteristic zero, defined via the Koszul formula `Eq. \eqref{lv-lie}`. -/
noncomputable def leviCivitaProd [LieSuperalgebra K 𝒢] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    (hPE : IsPseudoEuclideanSuperspace 𝒢 p B) : A →ₗ[K] A →ₗ[K] A :=
  let cell (i j k : ZMod 2) : A →ₗ[K] A →ₗ[K] Module.Dual K A :=
    LinearMap.mk₂ K
      (fun u v ↦
        { toFun := fun w ↦ koszulCell 𝒢 B i j k u v w
          map_add' := fun _ _ ↦ by simp only [koszulCell, map_add, LinearMap.add_apply]; ring
          map_smul' := fun _ _ ↦ by
            simp only [koszulCell, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
            ring })
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, koszulCell, map_add]; ring)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, koszulCell,
          map_smul]; ring)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, koszulCell, map_add]; ring)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, koszulCell,
          map_smul]; ring)
  (LinearMap.llcomp K A (Module.Dual K A) A hPE.toDualEquiv.symm.toLinearMap).comp
    (∑ i : ZMod 2, ∑ j : ZMod 2, ∑ k : ZMod 2, cell i j k)

/-- Homogeneous Koszul formula evaluation of `leviCivitaProd`. -/
theorem leviCivitaProd_apply_form [LieSuperalgebra K 𝒢] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    (hPE : IsPseudoEuclideanSuperspace 𝒢 p B) {i j k : ZMod 2} {u v w : A}
    (hu : u ∈ 𝒢 i) (hv : v ∈ 𝒢 j) (hw : w ∈ 𝒢 k) :
    (2 : K) * B (leviCivitaProd 𝒢 hPE u v) w =
      B (LieSuperalgebra.bracket 𝒢 u v) w -
        (koszulSign i j * koszulSign i k) • B (LieSuperalgebra.bracket 𝒢 v w) u +
        (koszulSign j k * koszulSign i k) • B (LieSuperalgebra.bracket 𝒢 w u) v := by
  have hval : B (leviCivitaProd 𝒢 hPE u v) w =
      ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2, koszulCell 𝒢 B a b c u v w := by
    change B (hPE.toDualEquiv.symm _) w = _
    rw [hPE.apply_toDualEquiv_symm]
    simp only [LinearMap.sum_apply, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hval,
    Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦
      by simp only [koszulCell, proj_of_mem_ne 𝒢 hu ha.symm]; simp) (by simp),
    Finset.sum_eq_single j (fun b _ hb ↦ Finset.sum_eq_zero fun c _ ↦
      by simp only [koszulCell, proj_of_mem_ne 𝒢 hv hb.symm]; simp) (by simp),
    Finset.sum_eq_single k (fun c _ hc ↦
      by simp only [koszulCell, proj_of_mem_ne 𝒢 hw hc.symm]; simp) (by simp),
    koszulCell, proj_of_mem_same 𝒢 hu, proj_of_mem_same 𝒢 hv, proj_of_mem_same 𝒢 hw,
    ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
    units_smul_eq_intCast_mul, units_smul_eq_intCast_mul]
  rfl

/-- Proposition `\ref{LVCT}` (existence): `leviCivitaProd 𝒢 hPE` is a Levi-Civita product. -/
theorem isLeviCivitaProd_leviCivitaProd [LieSuperalgebra K 𝒢] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒢 p B) :
    IsLeviCivitaProd 𝒢 B (leviCivitaProd 𝒢 hPE) := by
  obtain ⟨hH, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hH' := isHomogeneousForm_iff.mp hH
  have hS' := isSuperSymmForm_iff.mp hS
  have heven : IsHomogeneousBilinearMap 𝒢 0 (leviCivitaProd 𝒢 hPE) := by
    intro i j u v hu hv
    rw [add_zero, mem_iff_proj_eq_self 𝒢]
    apply sub_eq_zero.mp
    refine hnd.1 _ fun w ↦ ?_
    rw [← proj_zero_add_proj_one 𝒢 w, map_add]
    have hcell : ∀ k : ZMod 2,
        B (proj 𝒢 (i + j) (leviCivitaProd 𝒢 hPE u v) - leviCivitaProd 𝒢 hPE u v)
          (proj 𝒢 k w) = 0 := fun k ↦ by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      by_cases h : (i + j) + k = p
      · have heq : k + p = i + j := by
          rcases eq_zero_or_eq_one i with rfl | rfl <;>
            rcases eq_zero_or_eq_one j with rfl | rfl <;>
            rcases eq_zero_or_eq_one k with rfl | rfl <;>
            rcases eq_zero_or_eq_one p with rfl | rfl <;> first | rfl | exact absurd h (by decide)
        rw [hH.apply_left_eq_proj (leviCivitaProd 𝒢 hPE u v) (proj_mem 𝒢 k w), heq]
      · rw [hH' (i + j) k _ _ (proj_mem 𝒢 (i + j) _) (proj_mem 𝒢 k w) h]
        symm
        apply mul_left_cancel₀ (two_ne_zero (α := K))
        rw [mul_zero, leviCivitaProd_apply_form 𝒢 hPE hu hv (proj_mem 𝒢 k w),
          hH' _ _ _ _ (LieSuperalgebra.bracket_mem_grading hu hv) (proj_mem 𝒢 k w) h,
          hH' _ _ _ _ (LieSuperalgebra.bracket_mem_grading hv (proj_mem 𝒢 k w)) hu
            (fun h' ↦ h (by rw [← h']; abel)),
          hH' _ _ _ _ (LieSuperalgebra.bracket_mem_grading (proj_mem 𝒢 k w) hu) hv
            (fun h' ↦ h (by rw [← h']; abel)), smul_zero, smul_zero, sub_zero, add_zero]
    rw [hcell 0, hcell 1, add_zero]
  refine ⟨heven, ?_, ?_⟩
  · refine bilinearMap_ext_of_mem 𝒢 fun i j u hu v hv ↦ sub_eq_zero.mp (hnd.1 _ fun w ↦ ?_)
    rw [← proj_zero_add_proj_one 𝒢 w, map_add]
    have hcell : ∀ k : ZMod 2,
        B (unnormSuperComm 𝒢 (leviCivitaProd 𝒢 hPE) u v - LieSuperalgebra.bracket 𝒢 u v)
          (proj 𝒢 k w) = 0 := fun k ↦ by
      set z := proj 𝒢 k w
      have hz : z ∈ 𝒢 k := proj_mem 𝒢 k w
      apply mul_left_cancel₀ (two_ne_zero (α := K))
      rw [mul_zero, map_sub, LinearMap.sub_apply, unnormSuperComm_apply_of_mem 𝒢 _ hu hv,
        map_sub, LinearMap.sub_apply, map_units_smul', units_smul_linearMap_apply',
        mul_sub, mul_sub, mul_units_smul', leviCivitaProd_apply_form 𝒢 hPE hu hv hz,
        leviCivitaProd_apply_form 𝒢 hPE hv hu hz, LieSuperalgebra.bracket_skew hv hu,
        LieSuperalgebra.bracket_skew hu hz, LieSuperalgebra.bracket_skew hz hv]
      simp only [map_neg, LinearMap.neg_apply, map_units_smul', units_smul_linearMap_apply',
        smul_add, smul_sub, smul_neg, smul_smul]
      rw [show koszulSign i j * koszulSign j i = 1 by fin_cases i <;> fin_cases j <;> decide,
        show koszulSign i j * (koszulSign j i * koszulSign j k * koszulSign i k) =
          koszulSign j k * koszulSign i k by fin_cases i <;> fin_cases j <;> fin_cases k <;> decide,
        show koszulSign i j * (koszulSign i k * koszulSign j k * koszulSign k j) =
          koszulSign i j * koszulSign i k by fin_cases i <;> fin_cases j <;> fin_cases k <;> decide,
        one_smul]; ring
    rw [hcell 0, hcell 1, add_zero]
  · rw [isLeftMulSkew_iff]
    intro i j u v hu hv w
    rw [← proj_zero_add_proj_one 𝒢 w, map_add, map_add, map_add, smul_add, neg_add]
    have hcell : ∀ k : ZMod 2,
        B (leviCivitaProd 𝒢 hPE u v) (proj 𝒢 k w) =
          -(koszulSign i j • B v (leviCivitaProd 𝒢 hPE u (proj 𝒢 k w))) := fun k ↦ by
      set z := proj 𝒢 k w
      have hz : z ∈ 𝒢 k := proj_mem 𝒢 k w
      have huz : leviCivitaProd 𝒢 hPE u z ∈ 𝒢 (i + k) := by
        simpa only [add_zero] using heven hu hz
      apply mul_left_cancel₀ (two_ne_zero (α := K))
      rw [mul_neg, hS' (i + k) j _ v huz hv, smul_smul,
        show koszulSign i j * koszulSign (i + k) j = koszulSign j k by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> decide,
        mul_units_smul', leviCivitaProd_apply_form 𝒢 hPE hu hv hz,
        leviCivitaProd_apply_form 𝒢 hPE hu hz hv, LieSuperalgebra.bracket_skew hu hz,
        LieSuperalgebra.bracket_skew hz hv, LieSuperalgebra.bracket_skew hv hu]
      simp only [map_neg, LinearMap.neg_apply, map_units_smul', units_smul_linearMap_apply',
        smul_add, smul_sub, smul_neg, smul_smul]
      rw [show koszulSign j k * (koszulSign i k * koszulSign i j * koszulSign k j) =
          koszulSign i j * koszulSign i k by fin_cases i <;> fin_cases j <;> fin_cases k <;> decide,
        show koszulSign j k * (koszulSign k j * koszulSign i j * koszulSign j i) = 1 by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> decide, one_smul]; ring
    rw [hcell 0, hcell 1]

/-- Proposition `\ref{LVCT}`: existence and uniqueness of the Levi-Civita product on a
finite-dimensional pseudo-Euclidean Lie superalgebra over a field of characteristic zero. -/
theorem existsUnique_isLeviCivitaProd [LieSuperalgebra K 𝒢] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒢 p B) :
    ∃! mul : A →ₗ[K] A →ₗ[K] A, IsLeviCivitaProd 𝒢 B mul :=
  ⟨leviCivitaProd 𝒢 hPE, isLeviCivitaProd_leviCivitaProd 𝒢 hPE,
    fun _ hmul ↦ hmul.unique hPE (isLeviCivitaProd_leviCivitaProd 𝒢 hPE)⟩

/-- Characterization of `leviCivitaProd` by its defining properties. -/
theorem IsLeviCivitaProd.eq_leviCivitaProd [LieSuperalgebra K 𝒢] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒢 p B)
    {mul : A →ₗ[K] A →ₗ[K] A} (hLC : IsLeviCivitaProd 𝒢 B mul) : mul = leviCivitaProd 𝒢 hPE :=
  hLC.unique hPE (isLeviCivitaProd_leviCivitaProd 𝒢 hPE)

/-- The curvature operator `R(u, v)` of a pseudo-Euclidean Lie superalgebra (L665). -/
noncomputable def leviCivitaCurvature [LieSuperalgebra K 𝒢] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒢 p B) :
    A →ₗ[K] A →ₗ[K] (A →ₗ[K] A) :=
  superCurvature 𝒢 (leviCivitaProd 𝒢 hPE)

/-- On homogeneous elements `u ∈ 𝒢 i`, `v ∈ 𝒢 j`,
`leviCivitaCurvature 𝒢 hPE u v = L^•_{[u, v]} - [L^•_u, L^•_v]`. -/
theorem leviCivitaCurvature_apply_of_mem [LieSuperalgebra K 𝒢] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒢 p B)
    {i j : ZMod 2} {u v : A} (hu : u ∈ 𝒢 i) (hv : v ∈ 𝒢 j) :
    leviCivitaCurvature 𝒢 hPE u v =
      leftMul (leviCivitaProd 𝒢 hPE) (LieSuperalgebra.bracket 𝒢 u v) -
        supercommutator i j (leftMul (leviCivitaProd 𝒢 hPE) u)
          (leftMul (leviCivitaProd 𝒢 hPE) v) := by
  rw [leviCivitaCurvature, superCurvature_apply_of_mem 𝒢 _ hu hv,
    (isLeviCivitaProd_leviCivitaProd 𝒢 hPE).2.1]

/-- A pseudo-Euclidean Lie superalgebra is flat if its Levi-Civita curvature vanishes (L667). -/
def IsFlatPseudoEuclideanLieSuper [LieSuperalgebra K 𝒢] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒢 p B) : Prop :=
  leviCivitaCurvature 𝒢 hPE = 0

@[simp] theorem isFlatPseudoEuclideanLieSuper_iff [LieSuperalgebra K 𝒢] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒢 p B) :
    IsFlatPseudoEuclideanLieSuper 𝒢 hPE ↔ leviCivitaCurvature 𝒢 hPE = 0 := Iff.rfl

/-- Remark L675 (forward & characterization): a pseudo-Euclidean Lie superalgebra is flat iff its
Levi-Civita product is left-symmetric. -/
theorem isFlatPseudoEuclideanLieSuper_iff_isLeftSymmSuper [LieSuperalgebra K 𝒢] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒢 p B) :
    IsFlatPseudoEuclideanLieSuper 𝒢 hPE ↔ IsLeftSymmSuper 𝒢 (leviCivitaProd 𝒢 hPE) := by
  rw [isFlatPseudoEuclideanLieSuper_iff, isLeftSymmSuper_iff_leftMul_superComm]
  have hLC := isLeviCivitaProd_leviCivitaProd 𝒢 hPE
  refine ⟨fun hflat ↦ ⟨hLC.1, fun i j u v hu hv ↦ ?_⟩,
    fun ⟨_, hcomm⟩ ↦ linearMap_ext_of_mem 𝒢 fun i u hu ↦ linearMap_ext_of_mem 𝒢 fun j v hv ↦ ?_⟩
  · have h0 : leviCivitaCurvature 𝒢 hPE u v = 0 := by rw [hflat]; rfl
    rwa [leviCivitaCurvature, superCurvature_apply_of_mem 𝒢 _ hu hv, sub_eq_zero] at h0
  · rw [leviCivitaCurvature, superCurvature_apply_of_mem 𝒢 _ hu hv, hcomm i j u v hu hv, sub_self]
    rfl

/-- Remark L675 (converse, L695–709): a left-symmetric superalgebra with a pseudo-Euclidean form
making left multiplications skew induces a flat pseudo-Euclidean Lie superalgebra `A⁻` whose
Levi-Civita product is `mul`. -/
theorem isLeftSymmSuper_toFlatPseudoEuclideanLieSuper {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} (hPE : IsPseudoEuclideanSuperspace 𝒢 p B)
    (hLS : IsLeftSymmSuper 𝒢 mul) (hSkew : IsLeftMulSkew 𝒢 B mul) :
    let _ := hLS.isLieAdmissibleSuper.toLieSuperalgebra
    leviCivitaProd 𝒢 hPE = mul ∧ IsFlatPseudoEuclideanLieSuper 𝒢 hPE := by
  let _ := hLS.isLieAdmissibleSuper.toLieSuperalgebra
  have hLC : IsLeviCivitaProd 𝒢 B mul := ⟨((isLeftSymmSuper_iff 𝒢).mp hLS).1, rfl, hSkew⟩
  have heq : leviCivitaProd 𝒢 hPE = mul := (hLC.eq_leviCivitaProd 𝒢 hPE).symm
  refine ⟨heq, (isFlatPseudoEuclideanLieSuper_iff_isLeftSymmSuper 𝒢 hPE).mpr ?_⟩
  rwa [heq]

/-- Approach 1 & Remark L814–824: if `(g, 𝒢, [·, ·], B)` is a flat pseudo-Euclidean Lie
superalgebra whose Levi-Civita product satisfies `[R_u^•, R_v^•] = 0`, then `(g, •, B)` is a
pseudo-Euclidean Novikov superalgebra. -/
theorem approach1_isPseudoEuclideanNovikovSuper [LieSuperalgebra K 𝒢] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒢 p B)
    (hflat : IsFlatPseudoEuclideanLieSuper 𝒢 hPE)
    (hR : ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒢 i → v ∈ 𝒢 j →
      supercommutator i j (rightMul 𝒢 (leviCivitaProd 𝒢 hPE) u)
        (rightMul 𝒢 (leviCivitaProd 𝒢 hPE) v) = 0) :
    IsPseudoEuclideanNovikovSuper 𝒢 p B (leviCivitaProd 𝒢 hPE) := by
  have hLC := isLeviCivitaProd_leviCivitaProd 𝒢 hPE
  exact (isPseudoEuclideanNovikovSuper_iff 𝒢).mpr
    ⟨hPE, (isNovikovSuper_iff 𝒢).mpr
      ⟨(isFlatPseudoEuclideanLieSuper_iff_isLeftSymmSuper 𝒢 hPE).mp hflat,
       (isRSuper_iff_rightMul_supercommutator_eq_zero _).mpr ⟨hLC.1, hR⟩⟩,
     hLC.2.2⟩

/-- Approach 2 & Remark L782–812: for every pseudo-Euclidean Novikov superalgebra `(A, •, B)`,
its sub-adjacent Lie superalgebra `(A⁻, B)` is flat, its Levi-Civita product coincides with `•`,
and `[R_u^•, R_v^•] = 0` for all homogeneous `u, v`. -/
theorem approach2_of_isPseudoEuclideanNovikovSuper {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} (hPEN : IsPseudoEuclideanNovikovSuper 𝒢 p B mul) :
    let _ :=
      ((isPseudoEuclideanNovikovSuper_iff 𝒢).mp hPEN).2.1.isLieAdmissibleSuper.toLieSuperalgebra
    leviCivitaProd 𝒢 ((isPseudoEuclideanNovikovSuper_iff 𝒢).mp hPEN).1 = mul ∧
      IsFlatPseudoEuclideanLieSuper 𝒢 ((isPseudoEuclideanNovikovSuper_iff 𝒢).mp hPEN).1 ∧
      ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒢 i → v ∈ 𝒢 j →
        supercommutator i j (rightMul 𝒢 mul u) (rightMul 𝒢 mul v) = 0 := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒢).mp hPEN
  obtain ⟨hLS, hR⟩ := (isNovikovSuper_iff 𝒢).mp hNov
  let _ := hNov.isLieAdmissibleSuper.toLieSuperalgebra
  have ⟨heq, hflat⟩ := isLeftSymmSuper_toFlatPseudoEuclideanLieSuper 𝒢 hPE hLS hSkew
  exact ⟨heq, hflat, ((isRSuper_iff_rightMul_supercommutator_eq_zero mul).mp hR).2⟩

end LeviCivitaFinDim
end LeviCivita

end Papers.arxiv_2605_20775
