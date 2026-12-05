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

public import Papers.arxiv_2605_20775.Representations
public import Papers.arxiv_2605_20775.Background
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Dual Representations and Bimodule Characterization

Formalization of the dual representation and bimodule characterization portion of Section 3.2 of
Saïd Benayadi, Sofiane Bouarroudj, and Hamza El Ouali, *Pseudo-Euclidean Novikov Superalgebras:
Structure and Properties* (`arXiv:2605.20775`):

- Dual action `φ*` (`dualAction`), Proposition `\ref{rep1}` (`isLeftLeibnizLSuperRep_dual`), and
  Remark `\ref{Re-left}` (`isLeftSymmSuperRep_dual`).
- Super-bimodule morphisms/isomorphisms (`IsSuperBimoduleHom`, `IsSuperBimoduleIso`), Proposition
  `\ref{Prop7.8}`, repaired Theorem `\ref{Thm7.11}` (with parity-matched superdimension constraint),
  left-symmetric Remark, and repaired bimodule Corollary.

## Source correspondence & errata

- `Main-New.tex` (`arXiv:2605.20775`), Section 3.2 (Proposition
  `\ref{rep1}` through Corollary after Theorem `\ref{Thm7.11}`).
- Theorem `\ref{Thm7.11}` and its Corollary require `Even (finrank K A₁)` (for `p = 0`) or
  `finrank K A₀ = finrank K A₁` (for `p = 1`).
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Private algebraic helpers -/

private lemma map_units_smul_dr {F M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (u : ℤˣ) (x : M) :
    f (u • x) = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma units_smul_lm_apply_dr {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (u : ℤˣ) (f : M →ₗ[K] N) (x : M) : (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma mul_units_smul_dr {K : Type*} [CommRing K] (a : K) (u : ℤˣ) (b : K) :
    a * (u • b) = u • (a * b) := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma split_hom_dr {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜] {P : A → Prop}
    (hadd : ∀ a b, P a → P b → P (a + b)) (hhom : ∀ i a, a ∈ 𝒜 i → P a) : ∀ x, P x := fun x ↦ by
  rw [← proj_zero_add_proj_one 𝒜 x]
  exact hadd _ _ (hhom 0 _ (proj_mem 𝒜 0 x)) (hhom 1 _ (proj_mem 𝒜 1 x))
private lemma split_hom₂_dr {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜] {P : A → A → Prop}
    (haddL : ∀ a₁ a₂ b, P a₁ b → P a₂ b → P (a₁ + a₂) b)
    (haddR : ∀ a b₁ b₂, P a b₁ → P a b₂ → P a (b₁ + b₂))
    (hhom : ∀ i j a b, a ∈ 𝒜 i → b ∈ 𝒜 j → P a b) : ∀ x y, P x y :=
  split_hom_dr 𝒜 (fun _ _ h1 h2 y ↦ haddL _ _ y (h1 y) (h2 y))
    (fun i a ha ↦ split_hom_dr 𝒜 (haddR a) (fun j b hb ↦ hhom i j a b ha hb))
private lemma eq_zero_of_forall_dual_eq_zero_dr {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {x : V} (hx : ∀ f : Module.Dual K V, f x = 0) : x = 0 := by
  let b := Module.Basis.ofVectorSpace K V
  exact b.ext_elem fun i ↦ by simpa [Module.Basis.coord_apply] using hx (b.coord i)
private lemma mul_mul_eq_zero_dr {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {mul : A →ₗ[K] A →ₗ[K] A}
    (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul) (u v w : A) : mul (mul u v) w = 0 := by
  revert u v
  exact split_hom₂_dr 𝒜 (fun _ _ _ h1 h2 ↦ by simp [h1, h2])
    (fun _ _ _ h1 h2 ↦ by simp [h1, h2]) fun i j a b ha hb ↦ by
      rw [((isLeftLeibnizSuper_iff 𝒜).mp hL).2 _ _ _ _ ha hb w,
        ((isLSuper_iff 𝒜).mp hLs).2 _ _ _ _ ha hb w, sub_self]
private lemma isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov_dr {K A : Type*} [Field K]
    [CharZero K] [AddCommGroup A] [Module K A] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) :
    IsLeftLeibnizSuper 𝒜 mul ∧ IsLSuper 𝒜 mul := by
  obtain ⟨hLeib, hLrep⟩ := (isLeftLeibnizLSuperRep_iff_semidirect 𝒜 𝒜).mp
    (isLeftLeibnizLSuperRep_adjoint_of_isPseudoEuclideanNovikovSuper 𝒜 hPN)
  have hmul : IsHomogeneousBilinearMap 𝒜 0 mul := ((isLeftSymmSuper_iff 𝒜).mp
    ((isNovikovSuper_iff 𝒜).mp ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN).2.1).1).1
  refine ⟨(isLeftLeibnizSuper_iff 𝒜).mpr ⟨hmul, fun i j u v hu hv w ↦ ?_⟩,
    (isLSuper_iff 𝒜).mpr ⟨hmul, fun i j u v hu hv w ↦ ?_⟩⟩
  · simpa [semidirectMul_def, koszulSign_smul_eq_ite] using congrArg Prod.fst
      (((isLeftLeibnizSuper_iff _).mp hLeib).2 i j (u, 0) (v, 0)
        (mem_semidirectGrading_iff.mpr ⟨hu, zero_mem _⟩)
        (mem_semidirectGrading_iff.mpr ⟨hv, zero_mem _⟩) (w, 0))
  · simpa [semidirectMul_def, koszulSign_smul_eq_ite] using congrArg Prod.fst
      (((isLSuper_iff _).mp hLrep).2 i j (u, 0) (v, 0)
        (mem_semidirectGrading_iff.mpr ⟨hu, zero_mem _⟩)
        (mem_semidirectGrading_iff.mpr ⟨hv, zero_mem _⟩) (w, 0))
private lemma zmod2_eq_add_one_of_ne {k j : ZMod 2} (h : j ≠ k) : j = k + 1 := by
  revert k j h; decide
private lemma zmod2_dual_deg (i k d : ZMod 2) : i + (i + k + d + 1) + d = k + 1 := by
  revert i k d; decide
private lemma zmod2_add_add_one_ne (i p : ZMod 2) : i + (i + p + 1) ≠ p := by revert i p; decide
private lemma zmod2_eq_add_one_of_add_ne {i j p : ZMod 2} (h : i + j ≠ p) : j = i + p + 1 := by
  revert i j p h; decide
private lemma zmod2_eq_add_of_add_eq' {i j p : ZMod 2} (h : i + j = p) : i = j + p := by
  revert i j p h; decide
private lemma dual_eval_proj_of_mem_dr {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {𝒱 : ZMod 2 → Submodule K V} [DirectSum.Decomposition 𝒱] {k : ZMod 2} {f : Module.Dual K V}
    (hf : f ∈ dualGrading 𝒱 k) (x : V) : f (proj 𝒱 k x) = f x := by
  conv_rhs => rw [← proj_zero_add_proj_one 𝒱 x, map_add]
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [mem_dualGrading_iff.mp hf (proj 𝒱 1 x) (by simpa using proj_mem 𝒱 1 x), add_zero]
  · rw [mem_dualGrading_iff.mp hf (proj 𝒱 0 x)
      (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using proj_mem 𝒱 0 x), zero_add]
private lemma dual_eval_proj_ne_of_mem_dr {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {𝒱 : ZMod 2 → Submodule K V} [DirectSum.Decomposition 𝒱] {k j : ZMod 2} {f : Module.Dual K V}
    (hf : f ∈ dualGrading 𝒱 k) (hjk : j ≠ k) (x : V) : f (proj 𝒱 j x) = 0 :=
  mem_dualGrading_iff.mp hf _ (zmod2_eq_add_one_of_ne hjk ▸ proj_mem 𝒱 j x)
private lemma coe_projectionOnto_add_symm {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {W V : Submodule K A} (hWV : IsCompl W V) (x : A) :
    (W.projectionOnto V hWV x : A) + (V.projectionOnto W hWV.symm x : A) = x := by
  have h := Submodule.projection_add_projection_eq_self hWV x
  rwa [Submodule.projection_apply, Submodule.projection_apply] at h
private def bilinOfCoords {K A ι : Type*} [Field K] [AddCommGroup A] [Module K A] [Fintype ι]
    (f g : A →ₗ[K] (ι → K)) : LinearMap.BilinForm K A :=
  LinearMap.mk₂ K (fun x y ↦ ∑ i, f x i * g y i)
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum])
private lemma bilinOfCoords_symm {K A ι : Type*} [Field K] [AddCommGroup A] [Module K A]
    [Fintype ι] (f g : A →ₗ[K] (ι → K)) (x y : A) :
    bilinOfCoords f g x y = bilinOfCoords g f y x :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma bilinOfCoords_zero_left {K A ι : Type*} [Field K] [AddCommGroup A] [Module K A]
    [Fintype ι] (f g : A →ₗ[K] (ι → K)) {x : A} (hx : f x = 0) (y : A) :
    bilinOfCoords f g x y = 0 := by simp [bilinOfCoords, hx]
private lemma bilinOfCoords_zero_right {K A ι : Type*} [Field K] [AddCommGroup A] [Module K A]
    [Fintype ι] (f g : A →ₗ[K] (ι → K)) (x : A) {y : A} (hy : g y = 0) :
    bilinOfCoords f g x y = 0 := by simp [bilinOfCoords, hy]

private lemma ks_dual_comp (i j k : ZMod 2) :
    koszulSign (j + k) i * koszulSign k j = koszulSign k j * koszulSign k i * koszulSign i j := by
  revert i j k; decide
private lemma ks_dual_comm (i j k : ZMod 2) :
    koszulSign i j * (koszulSign k i * koszulSign k j * koszulSign j i) =
      koszulSign k i * koszulSign k j := by revert i j k; decide
private lemma ks_dual_eq (i j k : ZMod 2) :
    koszulSign k j * koszulSign k i * koszulSign i j =
      koszulSign k i * koszulSign k j * koszulSign i j := by revert i j k; decide
private lemma ks_dual_add (i j k : ZMod 2) :
    koszulSign k j * koszulSign k i * koszulSign i j =
      koszulSign k (i + j) * koszulSign i j := by revert i j k; decide
private lemma ks_dual_add' (i j k : ZMod 2) :
    koszulSign k (i + j) = koszulSign k i * koszulSign k j := by revert i j k; decide
private lemma ks_dual_add_mul (i j k : ZMod 2) :
    koszulSign k (i + j) * koszulSign i j =
      koszulSign k j * koszulSign k i * koszulSign i j := by revert i j k; decide
private lemma ks_prop78 (p i j : ZMod 2) :
    koszulSign p i * koszulSign (j + p) i = koszulSign i j := by revert p i j; decide
private lemma ks_thm711 (i j k : ZMod 2) :
    koszulSign j k * koszulSign i k = koszulSign (i + j) k := by revert i j k; decide

/-! ### Dual action `φ*`, Proposition `\ref{rep1}`, and Remark `\ref{Re-left}` -/

section DualAction

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
variable (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
variable (𝒱 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝒱]

/-- Dual action `φ* : A → End(V*)` of parity `d = |φ|`: for homogeneous `u ∈ 𝒜 i` and
`f ∈ (dualGrading 𝒱) k`, `φ*(u)(f)(x) = -(-1)^(k(d + i)) f(φ(u)(x))`. -/
def dualAction (d : ZMod 2) (φ : A →ₗ[K] V →ₗ[K] V) :
    A →ₗ[K] Module.Dual K V →ₗ[K] Module.Dual K V :=
  LinearMap.mk₂ K
    (fun u f ↦ -(f.comp ((proj 𝒱 0).comp (φ u))) -
      koszulSign 1 d • f.comp ((proj 𝒱 1).comp (φ (parityInvolution 𝒜 u))))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, units_smul_lm_apply_dr, smul_add]; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, smul_eq_mul]
      rcases Int.units_eq_one_or (koszulSign 1 d) with h | h <;> simp [h] <;> ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, units_smul_lm_apply_dr, smul_add]; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, smul_eq_mul]
      rcases Int.units_eq_one_or (koszulSign 1 d) with h | h <;> simp [h] <;> ring)

theorem dualAction_def (d : ZMod 2) (φ : A →ₗ[K] V →ₗ[K] V) (u : A) (f : Module.Dual K V) :
    dualAction 𝒜 𝒱 d φ u f =
      -(f.comp ((proj 𝒱 0).comp (φ u))) -
        koszulSign 1 d • f.comp ((proj 𝒱 1).comp (φ (parityInvolution 𝒜 u))) := by rfl

/-- Evaluation of `dualAction 𝒜 𝒱 d φ u f x` on homogeneous `u ∈ 𝒜 i` and
`f ∈ dualGrading 𝒱 k`. -/
theorem dualAction_apply_of_mem (d : ZMod 2) (φ : A →ₗ[K] V →ₗ[K] V) {i k : ZMod 2} {u : A}
    {f : Module.Dual K V} (hu : u ∈ 𝒜 i) (hf : f ∈ dualGrading 𝒱 k) (x : V) :
    dualAction 𝒜 𝒱 d φ u f x = -(koszulSign k (d + i) • f (φ u x)) := by
  rw [dualAction_def]
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    units_smul_lm_apply_dr]
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [dual_eval_proj_of_mem_dr hf, dual_eval_proj_ne_of_mem_dr hf (by decide)]; simp
  · rw [dual_eval_proj_ne_of_mem_dr hf (by decide), dual_eval_proj_of_mem_dr hf,
      neg_zero, zero_sub]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [parityInvolution_of_mem_zero 𝒜 hu, add_zero]
    · rw [parityInvolution_of_mem_one 𝒜 hu, map_neg, LinearMap.neg_apply, map_neg, smul_neg,
        neg_neg]
      rcases eq_zero_or_eq_one d with rfl | rfl <;>
        simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- `dualAction` preserves homogeneity of parity `d`. -/
theorem isHomogeneousAction_dualAction {d : ZMod 2} {φ : A →ₗ[K] V →ₗ[K] V}
    (hφ : IsHomogeneousAction 𝒜 𝒱 d φ) :
    IsHomogeneousAction 𝒜 (dualGrading 𝒱) d (dualAction 𝒜 𝒱 d φ) :=
  isHomogeneousAction_iff.mpr fun i k u f hu hf ↦ mem_dualGrading_iff.mpr fun x hx ↦ by
    rw [dualAction_apply_of_mem 𝒜 𝒱 d φ hu hf x]
    have hmem : φ u x ∈ 𝒱 (k + 1) := by
      have h := (isHomogeneousAction_iff.mp hφ) i (i + k + d + 1) u x hu hx
      rwa [zmod2_dual_deg] at h
    rw [mem_dualGrading_iff.mp hf _ hmem, smul_zero, neg_zero]

/-- Composition formula for two even dual actions on homogeneous elements. -/
theorem dualAction_comp_apply_of_mem {φ ψ : A →ₗ[K] V →ₗ[K] V}
    (hψ : IsHomogeneousAction 𝒜 𝒱 0 ψ) {i j k : ZMod 2} {u v : A} {f : Module.Dual K V}
    (hu : u ∈ 𝒜 i) (hv : v ∈ 𝒜 j) (hf : f ∈ dualGrading 𝒱 k) (x : V) :
    dualAction 𝒜 𝒱 0 φ u (dualAction 𝒜 𝒱 0 ψ v f) x =
      (koszulSign k j * koszulSign k i * koszulSign i j) • f (ψ v (φ u x)) := by
  have hvf : dualAction 𝒜 𝒱 0 ψ v f ∈ dualGrading 𝒱 (j + k) := by
    simpa using (isHomogeneousAction_iff.mp (isHomogeneousAction_dualAction 𝒜 𝒱 hψ)) j k v f hv hf
  rw [dualAction_apply_of_mem 𝒜 𝒱 0 φ hu hvf x, zero_add,
    dualAction_apply_of_mem 𝒜 𝒱 0 ψ hv hf (φ u x), zero_add, smul_neg, neg_neg, smul_smul,
    ks_dual_comp]

end DualAction

section DualRep

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]

/-- General form of Proposition `\ref{rep1}`: for a left-Leibniz `L`-superalgebra `(A, •)` and an
even bilinear map `⋆` satisfying identities (c), (d), and (e) of Proposition `\ref{Pr associe}`,
the pair `(-(L^⋆)*, (L^•)*)` is a representation of `A` on `A*`. -/
theorem isLeftLeibnizLSuperRep_dual_of_identities {mul star : A →ₗ[K] A →ₗ[K] A}
    (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul)
    (hstar : IsHomogeneousBilinearMap 𝒜 0 star)
    (hc : ∀ u v w : A, star u (star v w) = 0) (hd : ∀ u v w : A, mul u (star v w) = 0)
    (he : ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
      star (mul u v) w = -(koszulSign i j • star v (mul u w))) :
    let _ := decompositionDualGrading 𝒜
    IsLeftLeibnizLSuperRep 𝒜 (dualGrading 𝒜) mul
      (-(dualAction 𝒜 𝒜 0 star)) (dualAction 𝒜 𝒜 0 mul) := by
  let _ := decompositionDualGrading 𝒜
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  have hmulA : IsHomogeneousAction 𝒜 𝒜 0 mul := isHomogeneousAction_zero_mul hmul
  have hstarA : IsHomogeneousAction 𝒜 𝒜 0 star := isHomogeneousAction_zero_mul hstar
  have h0 := mul_mul_eq_zero_dr hL hLs
  rw [isLeftLeibnizLSuperRep_iff 𝒜 (dualGrading 𝒜) hL hLs
    (isHomogeneousAction_dualAction 𝒜 𝒜 hstarA).neg (isHomogeneousAction_dualAction 𝒜 𝒜 hmulA)]
  refine ⟨fun i j u v hu hv ↦ linearMap_ext_of_mem (dualGrading 𝒜) fun k f hf ↦
      LinearMap.ext fun x ↦ ?_,
    split_hom₂_dr 𝒜 (fun _ _ _ h1 h2 ↦ by
        rw [map_add, LinearMap.add_comp, h1, h2, map_add, LinearMap.add_apply, map_add])
      (fun _ _ _ h1 h2 ↦ by rw [map_add, LinearMap.comp_add, h1, h2, map_add, map_add])
      fun i j u v hu hv ↦ linearMap_ext_of_mem (dualGrading 𝒜) fun k f hf ↦
        LinearMap.ext fun x ↦ ?_,
    split_hom₂_dr 𝒜 (fun _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 h2 ↦ by simp [h1, h2])
      fun i j u v hu hv ↦ linearMap_ext_of_mem (dualGrading 𝒜) fun k f hf ↦
        LinearMap.ext fun x ↦ ?_,
    split_hom₂_dr 𝒜 (fun _ _ _ h1 h2 ↦ by rw [map_add, LinearMap.add_comp, h1, h2, add_zero])
      (fun _ _ _ h1 h2 ↦ by rw [map_add, LinearMap.comp_add, h1, h2, add_zero]) fun i j u v hu hv ↦
      linearMap_ext_of_mem (dualGrading 𝒜) fun k f hf ↦ LinearMap.ext fun x ↦ ?_,
    split_hom₂_dr 𝒜 (fun _ _ _ h1 h2 ↦ by rw [map_add, LinearMap.add_comp, h1, h2, add_zero])
      (fun _ _ _ h1 h2 ↦ by rw [map_add, LinearMap.comp_add, h1, h2, add_zero]) fun i j u v hu hv ↦
      linearMap_ext_of_mem (dualGrading 𝒜) fun k f hf ↦ LinearMap.ext fun x ↦ ?_⟩
  · simp only [supercommutator_linearMap_apply, LinearMap.zero_apply, LinearMap.sub_apply,
      units_smul_lm_apply_dr]
    rw [dualAction_comp_apply_of_mem 𝒜 𝒜 hmulA hu hv hf x,
      dualAction_comp_apply_of_mem 𝒜 𝒜 hmulA hv hu hf x,
      ((isLSuper_iff 𝒜).mp hLs).2 i j u v hu hv x, map_units_smul_dr, smul_smul, smul_smul,
      ks_dual_comm, ks_dual_eq, sub_self]
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg]
    rw [dualAction_comp_apply_of_mem 𝒜 𝒜 hstarA hu hv hf x,
      dualAction_apply_of_mem 𝒜 𝒜 0 star (by simpa using hmul hu hv) hf x, zero_add,
      he hu hv x, map_neg, map_units_smul_dr, smul_neg, neg_neg, smul_smul, ks_dual_add]
  · rw [dualAction_apply_of_mem 𝒜 𝒜 0 mul (by simpa using hmul hu hv) hf x, h0 u v x, map_zero,
      smul_zero, neg_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, neg_neg, LinearMap.zero_apply]
    rw [dualAction_comp_apply_of_mem 𝒜 𝒜 hstarA hu hv hf x, hc v u x, map_zero, smul_zero]
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply]
    rw [dualAction_comp_apply_of_mem 𝒜 𝒜 hmulA hu hv hf x, hd v u x, map_zero, smul_zero, neg_zero]

/-- **Proposition `\ref{rep1}`:** For a pseudo-Euclidean Novikov superalgebra `(A, •, B)` with
associated product `⋆`, the pair `(-(L^⋆)*, (L^•)*)` defines a representation of `A` on `A*`. -/
theorem isLeftLeibnizLSuperRep_dual [CharZero K] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul star : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hstar : IsAssociatedProd B mul star) :
    let _ := decompositionDualGrading 𝒜
    IsLeftLeibnizLSuperRep 𝒜 (dualGrading 𝒜) mul
      (-(dualAction 𝒜 𝒜 0 star)) (dualAction 𝒜 𝒜 0 mul) := by
  obtain ⟨hL, hLs⟩ := isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov_dr hPN
  have hPE := ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN).1
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  exact isLeftLeibnizLSuperRep_dual_of_identities 𝒜 hL hLs
    (hstar.isHomogeneousBilinearMap_zero hPE hmul) (hstar.star_star_eq_zero hPN)
    (hstar.mul_star_eq_zero hPN) (fun _ _ _ _ hu hv w ↦ hstar.mul_star_comm hPN hu hv w)

/-- **Remark `\ref{Re-left}`:** For a pseudo-Euclidean left-symmetric superalgebra `(A, •, B)` with
associated product `⋆`, the pair `(-(L^⋆)*, (L^•)*)` defines a representation of `A` on `A*`. -/
theorem isLeftSymmSuperRep_dual {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul star : A →ₗ[K] A →ₗ[K] A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    (hLS : IsLeftSymmSuper 𝒜 mul) (hskew : IsLeftMulSkew 𝒜 B mul)
    (hstar : IsAssociatedProd B mul star) :
    let _ := decompositionDualGrading 𝒜
    IsLeftSymmSuperRep 𝒜 (dualGrading 𝒜) mul
      (-(dualAction 𝒜 𝒜 0 star)) (dualAction 𝒜 𝒜 0 mul) := by
  let _ := decompositionDualGrading 𝒜
  have hmul := ((isLeftSymmSuper_iff 𝒜).mp hLS).1
  have hmulA : IsHomogeneousAction 𝒜 𝒜 0 mul := isHomogeneousAction_zero_mul hmul
  have hstarA : IsHomogeneousAction 𝒜 𝒜 0 star :=
    isHomogeneousAction_zero_mul (hstar.isHomogeneousBilinearMap_zero hPE hmul)
  rw [isLeftSymmSuperRep_iff 𝒜 (dualGrading 𝒜) hLS
    (isHomogeneousAction_dualAction 𝒜 𝒜 hstarA).neg (isHomogeneousAction_dualAction 𝒜 𝒜 hmulA)]
  intro i j u v hu hv
  have hLcomm := ((isLeftSymmSuper_iff_leftMul_superComm mul).mp hLS).2 i j u v hu hv
  refine ⟨linearMap_ext_of_mem (dualGrading 𝒜) fun k f hf ↦ LinearMap.ext fun x ↦ ?_,
    linearMap_ext_of_mem (dualGrading 𝒜) fun k f hf ↦ LinearMap.ext fun x ↦ ?_⟩
  · have huv : unnormSuperComm 𝒜 mul u v ∈ 𝒜 (i + j) := by
      simpa using isHomogeneousBilinearMap_unnormSuperComm 𝒜 hmul hu hv
    have hx := LinearMap.congr_fun hLcomm x
    simp only [leftMul_apply, supercommutator_linearMap_apply] at hx
    rw [dualAction_apply_of_mem 𝒜 𝒜 0 mul huv hf x, zero_add, hx, map_sub, map_units_smul_dr,
      supercommutator_linearMap_apply, LinearMap.sub_apply, units_smul_lm_apply_dr,
      dualAction_comp_apply_of_mem 𝒜 𝒜 hmulA hu hv hf x,
      dualAction_comp_apply_of_mem 𝒜 𝒜 hmulA hv hu hf x, smul_smul, ks_dual_comm,
      smul_sub, smul_smul, ks_dual_add_mul, ks_dual_add', neg_sub]
  · simp only [LinearMap.sub_apply, LinearMap.neg_apply, units_smul_lm_apply_dr,
      LinearMap.comp_apply, map_neg, neg_neg, supercommutator_linearMap_apply]
    rw [dualAction_apply_of_mem 𝒜 𝒜 0 star (by simpa using hmul hu hv) hf x, zero_add, neg_neg,
      dualAction_comp_apply_of_mem 𝒜 𝒜 hstarA hv hu hf x,
      dualAction_comp_apply_of_mem 𝒜 𝒜 hstarA hu hv hf x,
      dualAction_comp_apply_of_mem 𝒜 𝒜 hmulA hv hu hf x,
      smul_smul, smul_neg, sub_neg_eq_add, smul_smul, ks_dual_comm]
    have hid := congrArg (fun t ↦ koszulSign k (i + j) • f t)
      (hstar.leftSymm_identity hPE hLS hskew hu hv x)
    simp only [map_sub, map_units_smul_dr, smul_sub, smul_smul, ks_dual_add'] at hid
    rw [ks_dual_add', hid, sub_eq_add_neg, add_comm, ks_dual_eq]

end DualRep

/-! ### Super-bimodules, Proposition `\ref{Prop7.8}`, Theorem `\ref{Thm7.11}`, and Corollary -/

section BimoduleDefs

variable {K A V₁ V₂ : Type*} [Field K] [AddCommGroup A] [Module K A]
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

/-- **Definition (Section 3.2):** A homogeneous linear map `Φ : V₁ → V₂` of parity `p` is a
morphism of `A`-bimodules `(V₁, r₁, l₁) → (V₂, r₂, l₂)` if
`Φ(r₁(u)(x)) = (-1)^(p |u|) r₂(u)(Φ(x))` and `Φ(l₁(u)(x)) = (-1)^(p |u|) l₂(u)(Φ(x))`. -/
def IsSuperBimoduleHom (𝒜 : ZMod 2 → Submodule K A) (𝒱₁ : ZMod 2 → Submodule K V₁)
    (𝒱₂ : ZMod 2 → Submodule K V₂) (r₁ l₁ : A →ₗ[K] V₁ →ₗ[K] V₁)
    (r₂ l₂ : A →ₗ[K] V₂ →ₗ[K] V₂) (p : ZMod 2) (Φ : V₁ →ₗ[K] V₂) : Prop :=
  TauCeti.LinearMap.IsHomogeneous Φ 𝒱₁ 𝒱₂ p ∧
    (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ x : V₁, Φ (r₁ u x) = koszulSign p i • r₂ u (Φ x)) ∧
    (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ x : V₁, Φ (l₁ u x) = koszulSign p i • l₂ u (Φ x))

theorem isSuperBimoduleHom_def (𝒜 : ZMod 2 → Submodule K A) (𝒱₁ : ZMod 2 → Submodule K V₁)
    (𝒱₂ : ZMod 2 → Submodule K V₂) (r₁ l₁ : A →ₗ[K] V₁ →ₗ[K] V₁)
    (r₂ l₂ : A →ₗ[K] V₂ →ₗ[K] V₂) (p : ZMod 2) (Φ : V₁ →ₗ[K] V₂) :
    IsSuperBimoduleHom 𝒜 𝒱₁ 𝒱₂ r₁ l₁ r₂ l₂ p Φ =
      (TauCeti.LinearMap.IsHomogeneous Φ 𝒱₁ 𝒱₂ p ∧
        (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ x : V₁,
          Φ (r₁ u x) = koszulSign p i • r₂ u (Φ x)) ∧
        (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ x : V₁,
          Φ (l₁ u x) = koszulSign p i • l₂ u (Φ x))) :=
  by rfl

@[simp] theorem isSuperBimoduleHom_iff {𝒜 : ZMod 2 → Submodule K A}
    {𝒱₁ : ZMod 2 → Submodule K V₁} {𝒱₂ : ZMod 2 → Submodule K V₂}
    {r₁ l₁ : A →ₗ[K] V₁ →ₗ[K] V₁} {r₂ l₂ : A →ₗ[K] V₂ →ₗ[K] V₂}
    {p : ZMod 2} {Φ : V₁ →ₗ[K] V₂} :
    IsSuperBimoduleHom 𝒜 𝒱₁ 𝒱₂ r₁ l₁ r₂ l₂ p Φ ↔
      TauCeti.LinearMap.IsHomogeneous Φ 𝒱₁ 𝒱₂ p ∧
        (∀ (i : ZMod 2) (u : A), u ∈ 𝒜 i → ∀ x : V₁,
          Φ (r₁ u x) = koszulSign p i • r₂ u (Φ x)) ∧
        (∀ (i : ZMod 2) (u : A), u ∈ 𝒜 i → ∀ x : V₁,
          Φ (l₁ u x) = koszulSign p i • l₂ u (Φ x)) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun _ _ hu x ↦ h2 hu x, fun _ _ hu x ↦ h3 hu x⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun _ _ hu x ↦ h2 _ _ hu x, fun _ _ hu x ↦ h3 _ _ hu x⟩⟩

/-- **Definition (Section 3.2):** An isomorphism of `A`-bimodules of parity `p` is a bijective
morphism of `A`-bimodules. -/
def IsSuperBimoduleIso (𝒜 : ZMod 2 → Submodule K A) (𝒱₁ : ZMod 2 → Submodule K V₁)
    (𝒱₂ : ZMod 2 → Submodule K V₂) (r₁ l₁ : A →ₗ[K] V₁ →ₗ[K] V₁)
    (r₂ l₂ : A →ₗ[K] V₂ →ₗ[K] V₂) (p : ZMod 2) (Φ : V₁ →ₗ[K] V₂) : Prop :=
  IsSuperBimoduleHom 𝒜 𝒱₁ 𝒱₂ r₁ l₁ r₂ l₂ p Φ ∧ Function.Bijective Φ

theorem isSuperBimoduleIso_def (𝒜 : ZMod 2 → Submodule K A) (𝒱₁ : ZMod 2 → Submodule K V₁)
    (𝒱₂ : ZMod 2 → Submodule K V₂) (r₁ l₁ : A →ₗ[K] V₁ →ₗ[K] V₁)
    (r₂ l₂ : A →ₗ[K] V₂ →ₗ[K] V₂) (p : ZMod 2) (Φ : V₁ →ₗ[K] V₂) :
    IsSuperBimoduleIso 𝒜 𝒱₁ 𝒱₂ r₁ l₁ r₂ l₂ p Φ =
      (IsSuperBimoduleHom 𝒜 𝒱₁ 𝒱₂ r₁ l₁ r₂ l₂ p Φ ∧ Function.Bijective Φ) := by rfl

@[simp] theorem isSuperBimoduleIso_iff {𝒜 : ZMod 2 → Submodule K A}
    {𝒱₁ : ZMod 2 → Submodule K V₁} {𝒱₂ : ZMod 2 → Submodule K V₂}
    {r₁ l₁ : A →ₗ[K] V₁ →ₗ[K] V₁} {r₂ l₂ : A →ₗ[K] V₂ →ₗ[K] V₂}
    {p : ZMod 2} {Φ : V₁ →ₗ[K] V₂} :
    IsSuperBimoduleIso 𝒜 𝒱₁ 𝒱₂ r₁ l₁ r₂ l₂ p Φ ↔
      IsSuperBimoduleHom 𝒜 𝒱₁ 𝒱₂ r₁ l₁ r₂ l₂ p Φ ∧ Function.Bijective Φ := Iff.rfl

end BimoduleDefs

section Prop78AndThm711

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]

omit [DirectSum.Decomposition 𝒜] in
/-- For a finite-dimensional pseudo-Euclidean superspace `(A, 𝒜, B)` of parity `p`,
`hPE.toDualEquiv` is homogeneous of parity `p` from `𝒜` to `dualGrading 𝒜`. -/
theorem isHomogeneous_toDualEquiv [FiniteDimensional K A] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B) :
    TauCeti.LinearMap.IsHomogeneous hPE.toDualEquiv.toLinearMap 𝒜 (dualGrading 𝒜) p :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun i a ha ↦ mem_dualGrading_iff.mpr fun b hb ↦ by
    rw [LinearEquiv.coe_coe, hPE.toDualEquiv_apply]
    exact (isHomogeneousForm_iff.mp (isPseudoEuclideanSuperspace_iff.mp hPE).1) i (i + p + 1) a b
      ha hb (zmod2_add_add_one_ne i p)

/-- **Proposition `\ref{Prop7.8}` (general form):** On a finite-dimensional pseudo-Euclidean
superspace with `B`-antisymmetric left multiplication and associated product `⋆`, `Φ(a) = B(a, ·)`
is a parity-`p` isomorphism of `A`-bimodules `(A, R^•, L^•) ≃ (A*, -(L^⋆)*, (L^•)*)`. -/
theorem isSuperBimoduleIso_toDualEquiv [FiniteDimensional K A] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    {mul star : A →ₗ[K] A →ₗ[K] A} (hskew : IsLeftMulSkew 𝒜 B mul)
    (hstar : IsAssociatedProd B mul star) :
    IsSuperBimoduleIso 𝒜 𝒜 (dualGrading 𝒜) (rightMul 𝒜 mul) mul
      (-(dualAction 𝒜 𝒜 0 star)) (dualAction 𝒜 𝒜 0 mul) p hPE.toDualEquiv.toLinearMap := by
  have hhom := isHomogeneous_toDualEquiv hPE
  refine ⟨⟨hhom, fun i u hu ↦ split_hom_dr 𝒜
      (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2, map_add, map_add, smul_add])
      fun j a ha ↦ LinearMap.ext fun b ↦ ?_,
    fun i u hu ↦ split_hom_dr 𝒜
      (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2, map_add, map_add, smul_add])
      fun j a ha ↦ LinearMap.ext fun b ↦ ?_⟩, hPE.toDualEquiv.bijective⟩
  · have hΦa : hPE.toDualEquiv a ∈ dualGrading 𝒜 (j + p) := hhom.map_mem ha
    simp only [LinearEquiv.coe_coe, hPE.toDualEquiv_apply, units_smul_lm_apply_dr,
      LinearMap.neg_apply, smul_neg]
    rw [rightMul_apply_of_mem 𝒜 mul hu ha, map_units_smul_dr, units_smul_lm_apply_dr,
      isAssociatedProd_iff.mp hstar a u b,
      dualAction_apply_of_mem 𝒜 𝒜 0 star hu hΦa b, zero_add, hPE.toDualEquiv_apply,
      smul_neg, neg_neg, smul_smul, ks_prop78]
  · have hΦa : hPE.toDualEquiv a ∈ dualGrading 𝒜 (j + p) := hhom.map_mem ha
    simp only [LinearEquiv.coe_coe, hPE.toDualEquiv_apply, units_smul_lm_apply_dr]
    rw [((isLeftMulSkew_iff 𝒜).mp hskew) i j u a hu ha b,
      dualAction_apply_of_mem 𝒜 𝒜 0 mul hu hΦa b, zero_add, hPE.toDualEquiv_apply,
      smul_neg, smul_smul, ks_prop78]

/-- **Proposition `\ref{Prop7.8}`:** For a finite-dimensional pseudo-Euclidean Novikov superalgebra
`(A, •, B)` of parity `p` with associated product `⋆`, there exists a homogeneous isomorphism
`Φ : A ≃ₗ[K] A*` of parity `p` intertwining `(L^•, R^•)` with `((L^•)*, -(L^⋆)*)`. -/
theorem exists_dualIso_of_isPseudoEuclideanNovikovSuper [FiniteDimensional K A] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul star : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) (hstar : IsAssociatedProd B mul star) :
    ∃ Φ : A ≃ₗ[K] Module.Dual K A,
      TauCeti.LinearMap.IsHomogeneous Φ.toLinearMap 𝒜 (dualGrading 𝒜) p ∧
        (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ a : A,
          Φ (leftMul mul u a) = koszulSign p i • dualAction 𝒜 𝒜 0 mul u (Φ a)) ∧
        (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ a : A,
          Φ (rightMul 𝒜 mul u a) = -(koszulSign p i • dualAction 𝒜 𝒜 0 star u (Φ a))) := by
  obtain ⟨hPE, _, hskew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  have hiso := isSuperBimoduleIso_toDualEquiv hPE hskew hstar
  refine ⟨hPE.toDualEquiv, hiso.1.1, fun i u hu a ↦ ?_, fun i u hu a ↦ ?_⟩
  · simpa only [LinearEquiv.coe_coe, leftMul_apply] using hiso.1.2.2 hu a
  · simpa only [LinearEquiv.coe_coe, LinearMap.neg_apply, smul_neg] using hiso.1.2.1 hu a

/-- A finite-dimensional superspace `(V, 𝒱)` over a field of characteristic zero admits a
pseudo-Euclidean bilinear form of parity `p` if and only if `Even (finrank K (𝒱 1))` (for `p = 0`)
or `finrank K (𝒱 0) = finrank K (𝒱 1)` (for `p = 1`). -/
theorem exists_isPseudoEuclideanSuperspace_iff [FiniteDimensional K A] [CharZero K] (p : ZMod 2) :
    (∃ B : LinearMap.BilinForm K A, IsPseudoEuclideanSuperspace 𝒜 p B) ↔
      (p = 0 → Even (Module.finrank K ↥(𝒜 1))) ∧
        (p = 1 → Module.finrank K ↥(𝒜 0) = Module.finrank K ↥(𝒜 1)) := by
  constructor
  · rintro ⟨B, hPE⟩
    exact ⟨fun hp ↦ (hp ▸ hPE).even_finrank_odd_part,
      fun hp ↦ (hp ▸ hPE).finrank_even_eq_finrank_odd⟩
  · rintro ⟨h0, h1⟩
    let p₀ : A →ₗ[K] ↥(𝒜 0) := (proj 𝒜 0).codRestrict (𝒜 0) (proj_mem 𝒜 0)
    let p₁ : A →ₗ[K] ↥(𝒜 1) := (proj 𝒜 1).codRestrict (𝒜 1) (proj_mem 𝒜 1)
    have hp0_eq : ∀ x : ↥(𝒜 0), p₀ x.1 = x := fun x ↦ Subtype.ext (proj_of_mem_same 𝒜 x.2)
    have hp1_eq : ∀ x : ↥(𝒜 1), p₁ x.1 = x := fun x ↦ Subtype.ext (proj_of_mem_same 𝒜 x.2)
    have hp0_ne : ∀ {x : A}, x ∈ 𝒜 1 → p₀ x = 0 := fun hx ↦
      Subtype.ext (proj_of_mem_ne 𝒜 hx (by decide))
    have hp1_ne : ∀ {x : A}, x ∈ 𝒜 0 → p₁ x = 0 := fun hx ↦
      Subtype.ext (proj_of_mem_ne 𝒜 hx (by decide))
    rcases eq_zero_or_eq_one p with rfl | rfl
    · obtain ⟨m, hm⟩ := h0 rfl
      let b₀ := Module.finBasis K ↥(𝒜 0)
      let b₁ := (Module.finBasisOfFinrankEq K ↥(𝒜 1) hm).reindex finSumFinEquiv.symm
      let c₀ : A →ₗ[K] (Fin (Module.finrank K ↥(𝒜 0)) → K) :=
        (b₀.equivFun.toLinearMap).comp p₀
      let c₁L : A →ₗ[K] (Fin m → K) :=
        { toFun := fun x j ↦ b₁.repr (p₁ x) (Sum.inl j)
          map_add' := fun _ _ ↦ funext fun _ ↦ by simp
          map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
      let c₁R : A →ₗ[K] (Fin m → K) :=
        { toFun := fun x j ↦ b₁.repr (p₁ x) (Sum.inr j)
          map_add' := fun _ _ ↦ funext fun _ ↦ by simp
          map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
      have hc₀_zero : ∀ {x : A}, x ∈ 𝒜 1 → c₀ x = 0 := fun hx ↦ by
        simp [c₀, hp0_ne hx]
      have hc₁L_zero : ∀ {x : A}, x ∈ 𝒜 0 → c₁L x = 0 := fun hx ↦
        funext fun _ ↦ by simp [c₁L, hp1_ne hx]
      have hc₁R_zero : ∀ {x : A}, x ∈ 𝒜 0 → c₁R x = 0 := fun hx ↦
        funext fun _ ↦ by simp [c₁R, hp1_ne hx]
      let B : LinearMap.BilinForm K A :=
        bilinOfCoords c₀ c₀ + (bilinOfCoords c₁L c₁R - bilinOfCoords c₁R c₁L)
      have hHom : IsHomogeneousForm 𝒜 0 B := isHomogeneousForm_iff.mpr fun i j x y hx hy hij ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · exact absurd rfl hij
        · simp only [B, LinearMap.add_apply, LinearMap.sub_apply,
            bilinOfCoords_zero_right c₀ c₀ x (hc₀_zero hy),
            bilinOfCoords_zero_left c₁L c₁R (hc₁L_zero hx) y,
            bilinOfCoords_zero_left c₁R c₁L (hc₁R_zero hx) y, sub_self, add_zero]
        · simp only [B, LinearMap.add_apply, LinearMap.sub_apply,
            bilinOfCoords_zero_left c₀ c₀ (hc₀_zero hx) y,
            bilinOfCoords_zero_right c₁L c₁R x (hc₁R_zero hy),
            bilinOfCoords_zero_right c₁R c₁L x (hc₁L_zero hy), sub_self, add_zero]
        · exact absurd (by decide : (1 : ZMod 2) + 1 = 0) hij
      have hSy : IsSuperSymmForm 𝒜 B := isSuperSymmForm_iff.mpr fun i j x y hx hy ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · simp only [B, LinearMap.add_apply, LinearMap.sub_apply,
            bilinOfCoords_zero_left c₁L c₁R (hc₁L_zero hx) y,
            bilinOfCoords_zero_left c₁R c₁L (hc₁R_zero hx) y,
            bilinOfCoords_zero_left c₁L c₁R (hc₁L_zero hy) x,
            bilinOfCoords_zero_left c₁R c₁L (hc₁R_zero hy) x, sub_self, add_zero,
            koszulSign_zero_left, one_smul]
          exact bilinOfCoords_symm c₀ c₀ y x
        · rw [(isHomogeneousForm_iff.mp hHom) 1 0 y x hy hx (by decide),
            (isHomogeneousForm_iff.mp hHom) 0 1 x y hx hy (by decide), smul_zero]
        · rw [(isHomogeneousForm_iff.mp hHom) 0 1 y x hy hx (by decide),
            (isHomogeneousForm_iff.mp hHom) 1 0 x y hx hy (by decide), smul_zero]
        · simp only [B, LinearMap.add_apply, LinearMap.sub_apply,
            bilinOfCoords_zero_left c₀ c₀ (hc₀_zero hx) y,
            bilinOfCoords_zero_left c₀ c₀ (hc₀_zero hy) x, zero_add,
            koszulSign_one_one, Units.neg_smul, one_smul, neg_sub]
          rw [bilinOfCoords_symm c₁R c₁L y x, bilinOfCoords_symm c₁L c₁R y x]
      refine ⟨B, isPseudoEuclideanSuperspace_iff.mpr
        ⟨hHom, hSy, (nondegenerate_iff_separatingLeft hHom hSy).mpr fun x hx ↦ ?_⟩⟩
      have hpx0 : p₀ x = 0 := b₀.repr.injective (Finsupp.ext fun i ↦ by
        simpa [B, bilinOfCoords, c₀, c₁L, c₁R, hp0_eq (b₀ i), hp1_ne (b₀ i).2,
          Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply]
          using hx (b₀ i : A))
      have hpx1 : p₁ x = 0 := b₁.repr.injective (Finsupp.ext fun s ↦ by
        rcases s with j | j
        · simpa [B, bilinOfCoords, c₀, c₁L, c₁R, hp0_ne (b₁ (Sum.inr j)).2,
            hp1_eq (b₁ (Sum.inr j)), Module.Basis.repr_self, Finsupp.single_apply]
            using hx (b₁ (Sum.inr j) : A)
        · simpa [B, bilinOfCoords, c₀, c₁L, c₁R, hp0_ne (b₁ (Sum.inl j)).2,
            hp1_eq (b₁ (Sum.inl j)), Module.Basis.repr_self, Finsupp.single_apply]
            using hx (b₁ (Sum.inl j) : A))
      rw [← proj_zero_add_proj_one 𝒜 x, show proj 𝒜 0 x = 0 from congrArg Subtype.val hpx0,
        show proj 𝒜 1 x = 0 from congrArg Subtype.val hpx1, add_zero]
    · let b₀ := Module.finBasis K ↥(𝒜 0)
      let b₁ := Module.finBasisOfFinrankEq K ↥(𝒜 1) (h1 rfl).symm
      let c₀ : A →ₗ[K] (Fin (Module.finrank K ↥(𝒜 0)) → K) :=
        (b₀.equivFun.toLinearMap).comp p₀
      let c₁ : A →ₗ[K] (Fin (Module.finrank K ↥(𝒜 0)) → K) :=
        (b₁.equivFun.toLinearMap).comp p₁
      have hc₀_zero : ∀ {x : A}, x ∈ 𝒜 1 → c₀ x = 0 := fun hx ↦ by
        simp [c₀, hp0_ne hx]
      have hc₁_zero : ∀ {x : A}, x ∈ 𝒜 0 → c₁ x = 0 := fun hx ↦ by
        simp [c₁, hp1_ne hx]
      let B : LinearMap.BilinForm K A := bilinOfCoords c₀ c₁ + bilinOfCoords c₁ c₀
      have hHom : IsHomogeneousForm 𝒜 1 B := isHomogeneousForm_iff.mpr fun i j x y hx hy hij ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · simp only [B, LinearMap.add_apply, bilinOfCoords_zero_right c₀ c₁ x (hc₁_zero hy),
            bilinOfCoords_zero_left c₁ c₀ (hc₁_zero hx) y, add_zero]
        · exact absurd rfl hij
        · exact absurd (by decide : (1 : ZMod 2) + 0 = 1) hij
        · simp only [B, LinearMap.add_apply, bilinOfCoords_zero_left c₀ c₁ (hc₀_zero hx) y,
            bilinOfCoords_zero_right c₁ c₀ x (hc₀_zero hy), add_zero]
      have hSy : IsSuperSymmForm 𝒜 B := isSuperSymmForm_iff.mpr fun i j x y hx hy ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · rw [(isHomogeneousForm_iff.mp hHom) 0 0 y x hy hx (by decide),
            (isHomogeneousForm_iff.mp hHom) 0 0 x y hx hy (by decide), smul_zero]
        · simp only [B, LinearMap.add_apply, koszulSign_zero_left, one_smul]
          rw [bilinOfCoords_symm c₀ c₁ y x, bilinOfCoords_symm c₁ c₀ y x, add_comm]
        · simp only [B, LinearMap.add_apply, koszulSign_zero_right, one_smul]
          rw [bilinOfCoords_symm c₀ c₁ y x, bilinOfCoords_symm c₁ c₀ y x, add_comm]
        · rw [(isHomogeneousForm_iff.mp hHom) 1 1 y x hy hx (by decide),
            (isHomogeneousForm_iff.mp hHom) 1 1 x y hx hy (by decide), smul_zero]
      refine ⟨B, isPseudoEuclideanSuperspace_iff.mpr
        ⟨hHom, hSy, (nondegenerate_iff_separatingLeft hHom hSy).mpr fun x hx ↦ ?_⟩⟩
      have hpx0 : p₀ x = 0 := b₀.repr.injective (Finsupp.ext fun i ↦ by
        simpa [B, bilinOfCoords, c₀, c₁, hp0_ne (b₁ i).2, hp1_eq (b₁ i),
          Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply]
          using hx (b₁ i : A))
      have hpx1 : p₁ x = 0 := b₁.repr.injective (Finsupp.ext fun i ↦ by
        simpa [B, bilinOfCoords, c₀, c₁, hp0_eq (b₀ i), hp1_ne (b₀ i).2,
          Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply]
          using hx (b₀ i : A))
      rw [← proj_zero_add_proj_one 𝒜 x, show proj 𝒜 0 x = 0 from congrArg Subtype.val hpx0,
        show proj 𝒜 1 x = 0 from congrArg Subtype.val hpx1, add_zero]

private lemma exists_graded_compl_of_disjoint {W N : Submodule K A}
    (hW : IsGradedSubmodule 𝒜 W) (hN : IsGradedSubmodule 𝒜 N) (hdisj : Disjoint W N) :
    ∃ V : Submodule K A, IsGradedSubmodule 𝒜 V ∧ N ≤ V ∧ IsCompl W V := by
  have hpiece : ∀ i : ZMod 2, ∃ Vi : Submodule K A,
      Vi ≤ 𝒜 i ∧ N ⊓ 𝒜 i ≤ Vi ∧ Disjoint (W ⊓ 𝒜 i) Vi ∧ (W ⊓ 𝒜 i) ⊔ Vi = 𝒜 i := fun i ↦ by
    let Wi : Submodule K ↥(𝒜 i) := W.comap (𝒜 i).subtype
    let Ni : Submodule K ↥(𝒜 i) := N.comap (𝒜 i).subtype
    obtain ⟨Ui, hUi⟩ := Submodule.exists_isCompl (Wi ⊔ Ni)
    refine ⟨(Ni ⊔ Ui).map (𝒜 i).subtype, Submodule.map_subtype_le _ _,
      fun x ⟨hxN, hxi⟩ ↦ ⟨⟨x, hxi⟩, Submodule.mem_sup_left hxN, rfl⟩,
      Submodule.disjoint_def.mpr ?_,
      le_antisymm (sup_le inf_le_right (Submodule.map_subtype_le _ _)) fun x hxi ↦ ?_⟩
    · rintro x ⟨hxW, hxi⟩ ⟨⟨y, hyi⟩, hy, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨n, hn, u, hu, hnu⟩
      have hu' : u ∈ (Wi ⊔ Ni) ⊓ Ui := ⟨by
        rw [eq_sub_of_add_eq' hnu]
        exact sub_mem (Submodule.mem_sup_left hxW) (Submodule.mem_sup_right hn), hu⟩
      rw [hUi.inf_eq_bot, Submodule.mem_bot] at hu'
      rw [hu', add_zero] at hnu
      have hny : y = n.1 := (congrArg Subtype.val hnu).symm
      exact (Submodule.disjoint_def.mp hdisj) y hxW (hny ▸ hn)
    · have htop : (⟨x, hxi⟩ : ↥(𝒜 i)) ∈ (Wi ⊔ Ni) ⊔ Ui := by rw [hUi.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨a, ha, u, hu, hau⟩
      rcases Submodule.mem_sup.mp ha with ⟨w, hw, n, hn, hwn⟩
      have hEq : x = w.1 + (n + u).1 := by
        have h := congrArg Subtype.val (hwn ▸ hau)
        change w.1 + n.1 + u.1 = x at h
        simpa [add_assoc] using h.symm
      rw [hEq]; exact Submodule.add_mem_sup ⟨hw, w.2⟩ ⟨n + u, Submodule.add_mem_sup hn hu, rfl⟩
  obtain ⟨V₀, hV₀le, hN₀, hdisj₀, hsup₀⟩ := hpiece 0
  obtain ⟨V₁, hV₁le, hN₁, hdisj₁, hsup₁⟩ := hpiece 1
  refine ⟨V₀ ⊔ V₁, fun i x hx ↦ ?_, fun x hx ↦ ?_, Submodule.disjoint_def.mpr fun x hxW hxV ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · rcases Submodule.mem_sup.mp hx with ⟨v₀, hv₀, v₁, hv₁, rfl⟩
    rw [map_add]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_same 𝒜 (hV₀le hv₀), proj_of_mem_ne 𝒜 (hV₁le hv₁) (by decide), add_zero]
      exact Submodule.mem_sup_left hv₀
    · rw [proj_of_mem_ne 𝒜 (hV₀le hv₀) (by decide), proj_of_mem_same 𝒜 (hV₁le hv₁), zero_add]
      exact Submodule.mem_sup_right hv₁
  · rw [← proj_zero_add_proj_one 𝒜 x]
    exact Submodule.add_mem_sup (hN₀ ⟨hN 0 x hx, proj_mem 𝒜 0 x⟩)
      (hN₁ ⟨hN 1 x hx, proj_mem 𝒜 1 x⟩)
  · rcases Submodule.mem_sup.mp hxV with ⟨v₀, hv₀, v₁, hv₁, rfl⟩
    have hv0 : v₀ ∈ W ⊓ 𝒜 0 := ⟨by
      have hp := hW 0 (v₀ + v₁) hxW
      rwa [map_add, proj_of_mem_same 𝒜 (hV₀le hv₀), proj_of_mem_ne 𝒜 (hV₁le hv₁) (by decide),
        add_zero] at hp, hV₀le hv₀⟩
    have hv1 : v₁ ∈ W ⊓ 𝒜 1 := ⟨by
      have hp := hW 1 (v₀ + v₁) hxW
      rwa [map_add, proj_of_mem_ne 𝒜 (hV₀le hv₀) (by decide), proj_of_mem_same 𝒜 (hV₁le hv₁),
        zero_add] at hp, hV₁le hv₁⟩
    rw [Submodule.disjoint_def.mp hdisj₀ v₀ hv0 hv₀, Submodule.disjoint_def.mp hdisj₁ v₁ hv1 hv₁,
      add_zero]
  · have h0le : (W ⊓ 𝒜 0) ⊔ V₀ ≤ W ⊔ (V₀ ⊔ V₁) :=
      sup_le (inf_le_left.trans le_sup_left) (le_sup_left.trans le_sup_right)
    have h1le : (W ⊓ 𝒜 1) ⊔ V₁ ≤ W ⊔ (V₀ ⊔ V₁) :=
      sup_le (inf_le_left.trans le_sup_left) (le_sup_right.trans le_sup_right)
    rw [← proj_zero_add_proj_one 𝒜 x]
    exact add_mem (h0le (by rw [hsup₀]; exact proj_mem 𝒜 0 x))
      (h1le (by rw [hsup₁]; exact proj_mem 𝒜 1 x))

private lemma projectionOnto_mem_subGrading {W V : Submodule K A}
    (hW : IsGradedSubmodule 𝒜 W) (hV : IsGradedSubmodule 𝒜 V) (hWV : IsCompl W V)
    {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) :
    W.projectionOnto V hWV x ∈ subGrading 𝒜 W i := by
  set w := (W.projectionOnto V hWV x : A)
  set v := (V.projectionOnto W hWV.symm x : A)
  have hsum : w + v = x := coe_projectionOnto_add_symm hWV x
  have hp : proj 𝒜 i w + proj 𝒜 i v = x := by rw [← map_add, hsum, proj_of_mem_same 𝒜 hx]
  have hdiff : (w - proj 𝒜 i w) + (v - proj 𝒜 i v) = 0 := by
    rw [show (w - proj 𝒜 i w) + (v - proj 𝒜 i v) = (w + v) - (proj 𝒜 i w + proj 𝒜 i v) by abel,
      hsum, hp, sub_self]
  have hmemW : w - proj 𝒜 i w ∈ W :=
    sub_mem (W.projectionOnto V hWV x).2 (hW i _ (W.projectionOnto V hWV x).2)
  have hmemV : w - proj 𝒜 i w ∈ V := by
    rw [eq_neg_of_add_eq_zero_left hdiff]
    exact neg_mem (sub_mem (V.projectionOnto W hWV.symm x).2
      (hV i _ (V.projectionOnto W hWV.symm x).2))
  rw [mem_subGrading_iff]; change w ∈ 𝒜 i
  rw [sub_eq_zero.mp (Submodule.disjoint_def.mp hWV.disjoint _ hmemW hmemV)]
  exact proj_mem 𝒜 i w

private lemma finrank_subGrading_add_compl [FiniteDimensional K A] {W V : Submodule K A}
    (hW : IsGradedSubmodule 𝒜 W) (hV : IsGradedSubmodule 𝒜 V) (hWV : IsCompl W V) (i : ZMod 2) :
    Module.finrank K ↥(subGrading 𝒜 W i) + Module.finrank K ↥(subGrading 𝒜 V i) =
      Module.finrank K ↥(𝒜 i) := by
  let e : (↥(subGrading 𝒜 W i) × ↥(subGrading 𝒜 V i)) ≃ₗ[K] ↥(𝒜 i) :=
    { toFun := fun p ↦ ⟨p.1.1.1 + p.2.1.1, add_mem p.1.2 p.2.2⟩
      invFun := fun x ↦
        (⟨W.projectionOnto V hWV x.1, projectionOnto_mem_subGrading hW hV hWV x.2⟩,
         ⟨V.projectionOnto W hWV.symm x.1, projectionOnto_mem_subGrading hV hW hWV.symm x.2⟩)
      map_add' := fun _ _ ↦ Subtype.ext (by simp; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp)
      left_inv := fun ⟨⟨w, _⟩, ⟨v, _⟩⟩ ↦ Prod.ext
        (Subtype.ext (by simp [Submodule.projectionOnto_apply_left,
          Submodule.projectionOnto_apply_right]))
        (Subtype.ext (by simp [Submodule.projectionOnto_apply_left,
          Submodule.projectionOnto_apply_right]))
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (coe_projectionOnto_add_symm hWV x) }
  rw [← Module.finrank_prod, e.finrank_eq]

/-- Master equivalence for Theorem `\ref{Thm7.11}` and its left-symmetric Remark (repaired with the
parity-matched superdimension condition): valid for any even superalgebra product `mul`. -/
theorem exists_pseudoEuclidean_and_isLeftMulSkew_iff [FiniteDimensional K A] [CharZero K]
    {mul : A →ₗ[K] A →ₗ[K] A} (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) (p : ZMod 2) :
    (∃ B : LinearMap.BilinForm K A,
        IsPseudoEuclideanSuperspace 𝒜 p B ∧ IsLeftMulSkew 𝒜 B mul) ↔
      ((p = 0 → Even (Module.finrank K ↥(𝒜 1))) ∧
        (p = 1 → Module.finrank K ↥(𝒜 0) = Module.finrank K ↥(𝒜 1))) ∧
      ∃ (star : A →ₗ[K] A →ₗ[K] A) (Φ : A ≃ₗ[K] Module.Dual K A),
        IsSuperSkewBilin 𝒜 star ∧
          TauCeti.LinearMap.IsHomogeneous Φ.toLinearMap 𝒜 (dualGrading 𝒜) p ∧
          (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ a : A,
            Φ (leftMul mul u a) = koszulSign p i • dualAction 𝒜 𝒜 0 mul u (Φ a)) ∧
          (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ a : A,
            Φ (rightMul 𝒜 mul u a) = -(koszulSign p i • dualAction 𝒜 𝒜 0 star u (Φ a))) := by
  constructor
  · rintro ⟨B, hPE, hskew⟩
    have hdim := (exists_isPseudoEuclideanSuperspace_iff (𝒜 := 𝒜) p).mp ⟨B, hPE⟩
    have hstar := isAssociatedProd_associatedProd hPE mul
    have hiso := isSuperBimoduleIso_toDualEquiv hPE hskew hstar
    refine ⟨hdim, associatedProd hPE mul, hPE.toDualEquiv,
      hstar.isSuperSkewBilin hPE hmul hskew, hiso.1.1, fun i u hu a ↦ ?_, fun i u hu a ↦ ?_⟩
    · simpa only [LinearEquiv.coe_coe, leftMul_apply] using hiso.1.2.2 hu a
    · simpa only [LinearEquiv.coe_coe, LinearMap.neg_apply, smul_neg] using hiso.1.2.1 hu a
  · rintro ⟨⟨hdim0, hdim1⟩, star, Φ, hstarSkew, hΦhom, hΦL, hΦR⟩
    let T : LinearMap.BilinForm K A := Φ.toLinearMap
    have hΦmem : ∀ {j : ZMod 2} {v : A}, v ∈ 𝒜 j → Φ v ∈ dualGrading 𝒜 (j + p) := fun hv ↦ by
      simpa using hΦhom.map_mem hv
    have hThom : IsHomogeneousForm 𝒜 p T := isHomogeneousForm_iff.mpr fun i j u v hu hv hij ↦
      mem_dualGrading_iff.mp (hΦhom.map_mem hu) v (zmod2_eq_add_one_of_add_ne hij ▸ hv)
    have hTnd : T.Nondegenerate :=
      ⟨fun u hu ↦ Φ.injective (LinearMap.ext fun y ↦ by simpa [T] using hu y),
       fun v hv ↦ eq_zero_of_forall_dual_eq_zero_dr fun f ↦ by simpa [T] using hv (Φ.symm f)⟩
    have hTs1 : IsLeftMulSkew 𝒜 T mul := (isLeftMulSkew_iff 𝒜).mpr fun i j u v hu hv w ↦ by
      have h := LinearMap.congr_fun (hΦL hu v) w
      simp only [leftMul_apply, units_smul_lm_apply_dr] at h
      rw [dualAction_apply_of_mem 𝒜 𝒜 0 mul hu (hΦmem hv) w, zero_add, smul_neg, smul_smul,
        ks_prop78] at h
      exact h
    have hTstar : ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
        T (mul v u) w = T v (star u w) := fun i j u v hu hv w ↦ by
      have hR := LinearMap.congr_fun (hΦR hu v) w
      simp only [LinearMap.neg_apply, units_smul_lm_apply_dr] at hR
      rw [rightMul_apply_of_mem 𝒜 mul hu hv, map_units_smul_dr Φ, units_smul_lm_apply_dr,
        dualAction_apply_of_mem 𝒜 𝒜 0 star hu (hΦmem hv) w, zero_add, smul_neg, neg_neg,
        smul_smul, ks_prop78] at hR
      simpa only [T, LinearEquiv.coe_coe, smul_smul, koszulSign_mul_self, one_smul] using
        congrArg (fun t ↦ koszulSign i j • t) hR
    have hTs2 : ∀ ⦃i j k : ZMod 2⦄ ⦃u v w : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → w ∈ 𝒜 k →
        T (mul u v) w = koszulSign (i + j) k • T w (mul u v) := fun i j k u v w hu hv hw ↦ by
      rw [hTstar hv hu w, hstarSkew hv hw, map_neg, map_units_smul_dr, ← hTstar hw hu v,
        ((isLeftMulSkew_iff 𝒜).mp hTs1) i k u w hu hw v, smul_neg, neg_neg, smul_smul, ks_thm711]
    let flipT : LinearMap.BilinForm K A := LinearMap.mk₂ K
      (fun u v ↦ T (proj 𝒜 0 v) u + T (proj 𝒜 1 v) (parityInvolution 𝒜 u))
      (fun _ _ _ ↦ by simp only [map_add]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_add])
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_add])
    have hflipT : ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j →
        flipT u v = koszulSign i j • T v u := fun i j u v hu hv ↦ by
      simp only [flipT, LinearMap.mk₂_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [proj_of_mem_same 𝒜 hv, proj_of_mem_ne 𝒜 hv (by decide)]; simp
      · rw [proj_of_mem_ne 𝒜 hv (by decide), proj_of_mem_same 𝒜 hv,
          parityInvolution_of_mem_zero 𝒜 hu]; simp
      · rw [proj_of_mem_same 𝒜 hv, proj_of_mem_ne 𝒜 hv (by decide)]; simp
      · rw [proj_of_mem_ne 𝒜 hv (by decide), proj_of_mem_same 𝒜 hv,
          parityInvolution_of_mem_one 𝒜 hu]; simp
    let Ts : LinearMap.BilinForm K A := (2 : K)⁻¹ • (T + flipT)
    let Ta : LinearMap.BilinForm K A := (2 : K)⁻¹ • (T - flipT)
    have hTs_hom : IsHomogeneousForm 𝒜 p Ts := isHomogeneousForm_iff.mpr fun i j u v hu hv hij ↦ by
      simp only [Ts, LinearMap.smul_apply, LinearMap.add_apply, hflipT hu hv,
        (isHomogeneousForm_iff.mp hThom) i j u v hu hv hij,
        (isHomogeneousForm_iff.mp hThom) j i v u hv hu (by rwa [add_comm]), smul_zero, add_zero]
    have hTa_hom : IsHomogeneousForm 𝒜 p Ta := isHomogeneousForm_iff.mpr fun i j u v hu hv hij ↦ by
      simp only [Ta, LinearMap.smul_apply, LinearMap.sub_apply, hflipT hu hv,
        (isHomogeneousForm_iff.mp hThom) i j u v hu hv hij,
        (isHomogeneousForm_iff.mp hThom) j i v u hv hu (by rwa [add_comm]), smul_zero, sub_zero]
    have hTs_sy : IsSuperSymmForm 𝒜 Ts := isSuperSymmForm_iff.mpr fun i j u v hu hv ↦ by
      simp only [Ts, LinearMap.smul_apply, LinearMap.add_apply, hflipT hv hu, hflipT hu hv,
        smul_eq_mul, mul_units_smul_dr, smul_add, smul_smul, koszulSign_comm i j,
        koszulSign_mul_self, one_smul, add_comm]
    have hTs_add_Ta : ∀ u v, Ts u v + Ta u v = T u v := fun u v ↦ by
      simp only [Ts, Ta, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        smul_eq_mul]
      have h2 : (2 : K) ≠ 0 := two_ne_zero; field_simp [h2]; ring
    have hTa_mul : ∀ u v w : A, Ta (mul u v) w = 0 :=
      split_hom₂_dr 𝒜 (fun _ _ _ h1 h2 w ↦ by simp [h1 w, h2 w])
        (fun _ _ _ h1 h2 w ↦ by simp [h1 w, h2 w]) fun i j u v hu hv ↦
        split_hom_dr 𝒜 (fun _ _ h1 h2 ↦ by simp [h1, h2]) fun k w hw ↦ by
          have huv : mul u v ∈ 𝒜 (i + j) := by simpa using hmul hu hv
          simp only [Ta, LinearMap.smul_apply, LinearMap.sub_apply, hflipT huv hw, hTs2 hu hv hw,
            sub_self, smul_zero]
    have hTs_eq_T_left : ∀ u v w : A, Ts (mul u v) w = T (mul u v) w := fun u v w ↦ by
      have h := hTs_add_Ta (mul u v) w; rwa [hTa_mul u v w, add_zero] at h
    have hTs_eq_T_right : ∀ v u w : A, Ts v (mul u w) = T v (mul u w) :=
      split_hom_dr 𝒜 (fun _ _ h1 h2 u w ↦ by simp [h1 u w, h2 u w]) fun j v hv ↦
        split_hom₂_dr 𝒜 (fun _ _ _ h1 h2 ↦ by simp [h1, h2])
          (fun _ _ _ h1 h2 ↦ by simp [h1, h2]) fun i k u w hu hw ↦ by
            have huw : mul u w ∈ 𝒜 (i + k) := by simpa using hmul hu hw
            rw [(isSuperSymmForm_iff.mp hTs_sy) (i + k) j (mul u w) v huw hv,
              hTs_eq_T_left u w v, hTs2 hu hw hv, smul_smul, koszulSign_mul_self, one_smul]
    let N : Submodule K A := LinearMap.ker Ta
    let W : Submodule K A := LinearMap.ker Ts
    have hker_gr : ∀ {F : LinearMap.BilinForm K A}, IsHomogeneousForm 𝒜 p F →
        IsGradedSubmodule 𝒜 (LinearMap.ker F) := fun {F} hF i u hu ↦ by
      rw [LinearMap.mem_ker] at hu ⊢
      refine linearMap_ext_of_mem 𝒜 fun j v hv ↦ ?_
      rw [LinearMap.zero_apply]
      by_cases h : i + j = p
      · rw [zmod2_eq_add_of_add_eq' h, ← hF.apply_left_eq_proj u hv, hu, LinearMap.zero_apply]
      · exact (isHomogeneousForm_iff.mp hF) i j _ v (proj_mem 𝒜 i u) hv h
    have hN_gr : IsGradedSubmodule 𝒜 N := hker_gr hTa_hom
    have hW_gr : IsGradedSubmodule 𝒜 W := hker_gr hTs_hom
    have hprodN : prodSubmodule mul ≤ N := prodSubmodule_le_iff.mpr fun u v ↦
      LinearMap.mem_ker.mpr (LinearMap.ext (hTa_mul u v))
    have hdisjWN : Disjoint W N := Submodule.disjoint_def.mpr fun u huW huN ↦
      hTnd.1 u fun v ↦ by
        rw [← hTs_add_Ta u v, LinearMap.congr_fun (LinearMap.mem_ker.mp huW) v,
          LinearMap.congr_fun (LinearMap.mem_ker.mp huN) v, LinearMap.zero_apply, add_zero]
    obtain ⟨V, hV_gr, hNV, hWV⟩ := exists_graded_compl_of_disjoint hW_gr hN_gr hdisjWN
    have hTs_right_zero : ∀ u : A, ∀ w ∈ W, Ts u w = 0 :=
      split_hom_dr 𝒜 (fun _ _ h1 h2 w hw ↦ by simp [h1 w hw, h2 w hw]) fun i u hu w hw ↦ by
        rw [← proj_zero_add_proj_one 𝒜 w, map_add]
        have hcell : ∀ j : ZMod 2, Ts u (proj 𝒜 j w) = 0 := fun j ↦ by
          rw [(isSuperSymmForm_iff.mp hTs_sy) j i (proj 𝒜 j w) u (proj_mem 𝒜 j w) hu,
            LinearMap.congr_fun (LinearMap.mem_ker.mp (hW_gr j w hw)) u, LinearMap.zero_apply,
            smul_zero]
        rw [hcell 0, hcell 1, add_zero]
    let _ := decompositionSubGrading 𝒜 hV_gr
    let _ := decompositionSubGrading 𝒜 hW_gr
    have hTsV_PE : IsPseudoEuclideanSuperspace (subGrading 𝒜 V) p (Ts.restrict V) := by
      have hH' : IsHomogeneousForm (subGrading 𝒜 V) p (Ts.restrict V) :=
        isHomogeneousForm_iff.mpr fun i j x y hx hy hij ↦
          (isHomogeneousForm_iff.mp hTs_hom) i j x.1 y.1 hx hy hij
      have hS' : IsSuperSymmForm (subGrading 𝒜 V) (Ts.restrict V) :=
        isSuperSymmForm_iff.mpr fun i j x y hx hy ↦
          (isSuperSymmForm_iff.mp hTs_sy) i j x.1 y.1 hx hy
      refine isPseudoEuclideanSuperspace_iff.mpr
        ⟨hH', hS', (nondegenerate_iff_separatingLeft hH' hS').mpr fun v hv ↦ Subtype.ext ?_⟩
      have hvW : v.1 ∈ W := LinearMap.mem_ker.mpr (LinearMap.ext fun z ↦ by
        rw [← coe_projectionOnto_add_symm hWV z, map_add,
          hTs_right_zero v.1 _ (W.projectionOnto V hWV z).2, zero_add]
        exact hv (V.projectionOnto W hWV.symm z))
      exact Submodule.disjoint_def.mp hWV.disjoint v.1 hvW v.2
    have hW_dim : (p = 0 → Even (Module.finrank K ↥(subGrading 𝒜 W 1))) ∧
        (p = 1 → Module.finrank K ↥(subGrading 𝒜 W 0) =
          Module.finrank K ↥(subGrading 𝒜 W 1)) := by
      have h0sum := finrank_subGrading_add_compl hW_gr hV_gr hWV 0
      have h1sum := finrank_subGrading_add_compl hW_gr hV_gr hWV 1
      refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · have hA1 := hdim0 hp; rw [← h1sum, Nat.even_add] at hA1
        exact hA1.mpr (hp ▸ hTsV_PE).even_finrank_odd_part
      · have hAeq := hdim1 hp; have hVeq := (hp ▸ hTsV_PE).finrank_even_eq_finrank_odd; omega
    obtain ⟨H, hH_PE⟩ :=
      (exists_isPseudoEuclideanSuperspace_iff (𝒜 := subGrading 𝒜 W) p).mpr hW_dim
    let πW : A →ₗ[K] ↥W := W.projectionOnto V hWV
    let Htilde : LinearMap.BilinForm K A := H.comp πW πW
    have hHt_hom : IsHomogeneousForm 𝒜 p Htilde := isHomogeneousForm_iff.mpr fun i j x y hx hy hij ↦
      (isHomogeneousForm_iff.mp (isPseudoEuclideanSuperspace_iff.mp hH_PE).1) i j _ _
        (projectionOnto_mem_subGrading hW_gr hV_gr hWV hx)
        (projectionOnto_mem_subGrading hW_gr hV_gr hWV hy) hij
    have hHt_sy : IsSuperSymmForm 𝒜 Htilde := isSuperSymmForm_iff.mpr fun i j x y hx hy ↦
      (isSuperSymmForm_iff.mp (isPseudoEuclideanSuperspace_iff.mp hH_PE).2.1) i j _ _
        (projectionOnto_mem_subGrading hW_gr hV_gr hWV hx)
        (projectionOnto_mem_subGrading hW_gr hV_gr hWV hy)
    have hHt_V_left : ∀ v ∈ V, ∀ z : A, Htilde v z = 0 := fun v hv z ↦ by
      simp [Htilde, πW, Submodule.projectionOnto_apply_right hWV ⟨v, hv⟩]
    have hHt_V_right : ∀ z : A, ∀ v ∈ V, Htilde z v = 0 := fun z v hv ↦ by
      simp [Htilde, πW, Submodule.projectionOnto_apply_right hWV ⟨v, hv⟩]
    let B : LinearMap.BilinForm K A := Ts + Htilde
    have hB_hom : IsHomogeneousForm 𝒜 p B := isHomogeneousForm_iff.mpr fun i j x y hx hy hij ↦ by
      simp only [B, LinearMap.add_apply, (isHomogeneousForm_iff.mp hTs_hom) i j x y hx hy hij,
        (isHomogeneousForm_iff.mp hHt_hom) i j x y hx hy hij, add_zero]
    have hB_sy : IsSuperSymmForm 𝒜 B := isSuperSymmForm_iff.mpr fun i j x y hx hy ↦ by
      simp only [B, LinearMap.add_apply, (isSuperSymmForm_iff.mp hTs_sy) i j x y hx hy,
        (isSuperSymmForm_iff.mp hHt_sy) i j x y hx hy, smul_add]
    have hB_nd : B.Nondegenerate :=
      (nondegenerate_iff_separatingLeft hB_hom hB_sy).mpr fun u hu ↦ by
        set w := W.projectionOnto V hWV u
        set v := V.projectionOnto W hWV.symm u
        have hu_eq : w.1 + v.1 = u := coe_projectionOnto_add_symm hWV u
        have hw0 : w = 0 := (isPseudoEuclideanSuperspace_iff.mp hH_PE).2.2.1 w fun z ↦ by
          have h := hu z.1
          simp only [B, LinearMap.add_apply] at h
          rw [← hu_eq, hTs_right_zero _ z.1 z.2, zero_add] at h
          change H (πW (w.1 + v.1)) (πW z.1) = 0 at h
          rwa [map_add, Submodule.projectionOnto_apply_left hWV w,
            Submodule.projectionOnto_apply_right hWV v, add_zero,
            Submodule.projectionOnto_apply_left hWV z] at h
        have hv0 : v = 0 := (isPseudoEuclideanSuperspace_iff.mp hTsV_PE).2.2.1 v fun z ↦ by
          have h := hu z.1
          simp only [B, LinearMap.add_apply] at h
          rw [← hu_eq, hw0, Submodule.coe_zero, zero_add, hHt_V_left v.1 v.2 z.1, add_zero] at h
          exact h
        rw [← hu_eq, hw0, hv0]; simp
    refine ⟨B, isPseudoEuclideanSuperspace_iff.mpr ⟨hB_hom, hB_sy, hB_nd⟩,
      (isLeftMulSkew_iff 𝒜).mpr fun i j u v hu hv w ↦ ?_⟩
    have huvV : mul u v ∈ V := hNV (hprodN (mul_mem_prodSubmodule mul u v))
    have huwV : mul u w ∈ V := hNV (hprodN (mul_mem_prodSubmodule mul u w))
    simp only [B, LinearMap.add_apply, hHt_V_left _ huvV w, hHt_V_right v _ huwV, add_zero]
    rw [hTs_eq_T_left, hTs_eq_T_right, ((isLeftMulSkew_iff 𝒜).mp hTs1) i j u v hu hv w]

/-- **Theorem `\ref{Thm7.11}` (repaired with the parity-matched superdimension condition):**
A finite-dimensional Novikov superalgebra `(A, •)` over a characteristic-zero field admits a
pseudo-Euclidean form of parity `p` if and only if its superdimension matches parity `p` and there
exist a super-skew-symmetric product `⋆` and a homogeneous isomorphism `Φ : A ≃ₗ[K] A*` of parity
`p` intertwining `(L^•, R^•)` with `((L^•)*, -(L^⋆)*)`. -/
theorem exists_isPseudoEuclideanNovikovSuper_iff [FiniteDimensional K A] [CharZero K]
    {mul : A →ₗ[K] A →ₗ[K] A} (hNov : IsNovikovSuper 𝒜 mul) (p : ZMod 2) :
    (∃ B : LinearMap.BilinForm K A, IsPseudoEuclideanNovikovSuper 𝒜 p B mul) ↔
      ((p = 0 → Even (Module.finrank K ↥(𝒜 1))) ∧
        (p = 1 → Module.finrank K ↥(𝒜 0) = Module.finrank K ↥(𝒜 1))) ∧
      ∃ (star : A →ₗ[K] A →ₗ[K] A) (Φ : A ≃ₗ[K] Module.Dual K A),
        IsSuperSkewBilin 𝒜 star ∧
          TauCeti.LinearMap.IsHomogeneous Φ.toLinearMap 𝒜 (dualGrading 𝒜) p ∧
          (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ a : A,
            Φ (leftMul mul u a) = koszulSign p i • dualAction 𝒜 𝒜 0 mul u (Φ a)) ∧
          (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ a : A,
            Φ (rightMul 𝒜 mul u a) = -(koszulSign p i • dualAction 𝒜 𝒜 0 star u (Φ a))) := by
  have hmul := ((isLeftSymmSuper_iff 𝒜).mp ((isNovikovSuper_iff 𝒜).mp hNov).1).1
  rw [← exists_pseudoEuclidean_and_isLeftMulSkew_iff hmul p]
  exact ⟨fun ⟨B, h⟩ ↦ ⟨B, ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp h).1,
      ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp h).2.2⟩,
    fun ⟨B, hPE, hSk⟩ ↦ ⟨B, (isPseudoEuclideanNovikovSuper_iff 𝒜).mpr ⟨hPE, hNov, hSk⟩⟩⟩

/-- **Remark (after Theorem `\ref{Thm7.11}`):** The same characterization holds for a
finite-dimensional left-symmetric superalgebra `(A, •)`. -/
theorem exists_isPseudoEuclideanLeftSymmSuper_iff [FiniteDimensional K A] [CharZero K]
    {mul : A →ₗ[K] A →ₗ[K] A} (hLS : IsLeftSymmSuper 𝒜 mul) (p : ZMod 2) :
    (∃ B : LinearMap.BilinForm K A,
        IsPseudoEuclideanSuperspace 𝒜 p B ∧ IsLeftSymmSuper 𝒜 mul ∧ IsLeftMulSkew 𝒜 B mul) ↔
      ((p = 0 → Even (Module.finrank K ↥(𝒜 1))) ∧
        (p = 1 → Module.finrank K ↥(𝒜 0) = Module.finrank K ↥(𝒜 1))) ∧
      ∃ (star : A →ₗ[K] A →ₗ[K] A) (Φ : A ≃ₗ[K] Module.Dual K A),
        IsSuperSkewBilin 𝒜 star ∧
          TauCeti.LinearMap.IsHomogeneous Φ.toLinearMap 𝒜 (dualGrading 𝒜) p ∧
          (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ a : A,
            Φ (leftMul mul u a) = koszulSign p i • dualAction 𝒜 𝒜 0 mul u (Φ a)) ∧
          (∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ a : A,
            Φ (rightMul 𝒜 mul u a) = -(koszulSign p i • dualAction 𝒜 𝒜 0 star u (Φ a))) := by
  have hmul := ((isLeftSymmSuper_iff 𝒜).mp hLS).1
  rw [← exists_pseudoEuclidean_and_isLeftMulSkew_iff hmul p]
  exact ⟨fun ⟨B, hPE, _, hSk⟩ ↦ ⟨B, hPE, hSk⟩, fun ⟨B, hPE, hSk⟩ ↦ ⟨B, hPE, hLS, hSk⟩⟩

/-- **Corollary (repaired with superdimension condition):** A finite-dimensional Novikov
superalgebra `(A, •)` over a characteristic-zero field admits a pseudo-Euclidean structure of parity
`p` if and only if its superdimension matches parity `p` and the `A`-bimodules `(A, R^•, L^•)` and
`(A*, -(L^⋆)*, (L^•)*)` are isomorphic via a parity-`p` bimodule isomorphism for some
super-skew-symmetric product `⋆`. -/
theorem exists_isPseudoEuclideanNovikovSuper_iff_isSuperBimoduleIso [FiniteDimensional K A]
    [CharZero K] {mul : A →ₗ[K] A →ₗ[K] A} (hNov : IsNovikovSuper 𝒜 mul) (p : ZMod 2) :
    (∃ B : LinearMap.BilinForm K A, IsPseudoEuclideanNovikovSuper 𝒜 p B mul) ↔
      ((p = 0 → Even (Module.finrank K ↥(𝒜 1))) ∧
        (p = 1 → Module.finrank K ↥(𝒜 0) = Module.finrank K ↥(𝒜 1))) ∧
      ∃ (star : A →ₗ[K] A →ₗ[K] A) (Φ : A →ₗ[K] Module.Dual K A),
        IsSuperSkewBilin 𝒜 star ∧
          IsSuperBimoduleIso 𝒜 𝒜 (dualGrading 𝒜) (rightMul 𝒜 mul) mul
            (-(dualAction 𝒜 𝒜 0 star)) (dualAction 𝒜 𝒜 0 mul) p Φ := by
  rw [exists_isPseudoEuclideanNovikovSuper_iff hNov p]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨star, Φ, hskew, hhom, hL, hR⟩
    refine ⟨star, Φ.toLinearMap, hskew,
      ⟨⟨hhom, fun i u hu a ↦ ?_, fun i u hu a ↦ ?_⟩, Φ.bijective⟩⟩
    · simpa only [LinearEquiv.coe_coe, LinearMap.neg_apply, smul_neg] using hR hu a
    · simpa only [LinearEquiv.coe_coe, leftMul_apply] using hL hu a
  · rintro ⟨star, Φ, hskew, ⟨⟨hhom, hR, hL⟩, hbij⟩⟩
    refine ⟨star, LinearEquiv.ofBijective Φ hbij, hskew, hhom,
      fun i u hu a ↦ ?_, fun i u hu a ↦ ?_⟩
    · simpa only [LinearEquiv.ofBijective_apply, leftMul_apply] using hL hu a
    · simpa only [LinearEquiv.ofBijective_apply, LinearMap.neg_apply, smul_neg] using hR hu a

end Prop78AndThm711

end Papers.arxiv_2605_20775
