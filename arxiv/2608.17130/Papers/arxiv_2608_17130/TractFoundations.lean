module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Tract
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Papers.arxiv_2608_17130.TractAndGenFuns

/-!
# Strong Grassmann-Plücker Representations and Polymatroid Foundations

Formalizes Section 7.1 of Ari Pomeranz, *Caged Retractions of Polymatroids* (`arXiv:2608.17130`),
together with the Baker--Lorscheid polymatroid foundation quotient:

1. **Near-idempotent tracts & strong GP representations** (Definitions 7.1–7.2):
   `isNearIdempotent_iff_exists_unit`, `gpLeftVec`, `gpRightVec`, `IsStrongGPRelation`,
   `IsStrongGPRep`, `IsStrongGPGenFun`, and torus-rescaling invariance (`RescEquiv`).
2. **Krasner representation & quotient tracts**: `krasnerRep`, `isStrongGPGenFun_krasnerRep`,
   and the quotient tract `quotientTractOfIdeal` with `quotientTractHom`.
3. **Polymatroid foundations**: `CrossRatioAddGroup`, `foundationIdeal`, `PolymatroidFoundation`,
   `PolymatroidFoundation.foundationOfGroup`, and `PolymatroidFoundation.liftHom`.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`), Section 7.1 &
`\label{definition:strong_GP_representation}`: all declarations above.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130
public section
open Set Function
open scoped BigOperators
/-! ### 1. Near-Idempotent Tracts and Strong Grassmann-Plücker Representations -/
section StrongGPRep
/-- **Definition 7.1**: a tract $(F, N_F)$ is near-idempotent iff $1 = -1$ and $1 + 1 + x \in N_F$
for some $x \in F^\times$. -/
theorem isNearIdempotent_iff_exists_unit {F : Type*} [Hyperstructure.Tract F] :
    Hyperstructure.Tract.IsNearIdempotent F ↔ (1 : F) = -1 ∧ ∃ x : Fˣ,
      (1 : MonoidAlgebra ℕ Fˣ) + 1 + MonoidAlgebra.single x 1 ∈ Hyperstructure.Tract.nullIdeal :=
  Hyperstructure.Tract.isNearIdempotent_iff F
theorem krasner_isNearIdempotent :
    Hyperstructure.Tract.IsNearIdempotent Hyperstructure.KrasnerTract :=
  Hyperstructure.isNearIdempotent_krasner
theorem tropical_isNearIdempotent :
    Hyperstructure.Tract.IsNearIdempotent Hyperstructure.TropicalTract :=
  Hyperstructure.isNearIdempotent_tropical
theorem fieldTract_not_isNearIdempotent (K : Type*) [Field K] :
    ¬ Hyperstructure.Tract.IsNearIdempotent (Hyperstructure.FieldTract K) :=
  Hyperstructure.FieldTract.not_isNearIdempotent K
/-- Left exponent vector $\alpha + e_{i_0} + \dots + \widehat{e_{i_k}} + \dots + e_{i_s}$. -/
def gpLeftVec {n s : ℕ} (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n) (k : Fin (s + 1)) : Fin n → ℕ :=
  α + ∑ t ∈ Finset.univ.erase k, Pi.single (i t) 1
@[simp] theorem gpLeftVec_apply {n s : ℕ} (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n)
    (k : Fin (s + 1)) (r : Fin n) :
    gpLeftVec α i k r = α r + ∑ t ∈ Finset.univ.erase k, (Pi.single (i t) 1 : Fin n → ℕ) r := by
  unfold gpLeftVec; rw [Pi.add_apply, Finset.sum_apply]
/-- Right exponent vector $\alpha + e_{i_k} + e_{j_2} + \dots + e_{j_s}$. -/
def gpRightVec {n s : ℕ} (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n)
    (j : Fin (s - 1) → Fin n) (k : Fin (s + 1)) : Fin n → ℕ :=
  α + Pi.single (i k) 1 + ∑ m : Fin (s - 1), Pi.single (j m) 1
@[simp] theorem gpRightVec_apply {n s : ℕ} (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n)
    (j : Fin (s - 1) → Fin n) (k : Fin (s + 1)) (r : Fin n) :
    gpRightVec α i j k r = α r + (Pi.single (i k) 1 : Fin n → ℕ) r +
      ∑ m : Fin (s - 1), (Pi.single (j m) 1 : Fin n → ℕ) r := by
  unfold gpRightVec; rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply]
/-- The sum `gpLeftVec α i k + gpRightVec α i j k` is independent of `k`. -/
theorem gpLeftVec_add_gpRightVec {n s : ℕ} (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n)
    (j : Fin (s - 1) → Fin n) (k : Fin (s + 1)) :
    gpLeftVec α i k + gpRightVec α i j k =
      α + α + (∑ t : Fin (s + 1), Pi.single (i t) 1) + ∑ m : Fin (s - 1), Pi.single (j m) 1 := by
  ext r; simp only [Pi.add_apply, gpLeftVec_apply, gpRightVec_apply, Finset.sum_apply]
  have := Finset.add_sum_erase Finset.univ
    (fun t : Fin (s + 1) ↦ (Pi.single (i t) 1 : Fin n → ℕ) r) (Finset.mem_univ k)
  omega
theorem le_gpLeftVec {n s : ℕ} (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n) (k : Fin (s + 1)) :
    α ≤ gpLeftVec α i k := fun _ ↦ Nat.le_add_right _ _
theorem le_gpRightVec {n s : ℕ} (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n)
    (j : Fin (s - 1) → Fin n) (k : Fin (s + 1)) :
    α ≤ gpRightVec α i j k := fun _ ↦ le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
theorem gpLeftVec_le_total {n s : ℕ} (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n)
    (j : Fin (s - 1) → Fin n) (k : Fin (s + 1)) :
    gpLeftVec α i k ≤
      α + (∑ t : Fin (s + 1), Pi.single (i t) 1) + ∑ m : Fin (s - 1), Pi.single (j m) 1 :=
  fun r ↦ by
    have := congrFun (gpLeftVec_add_gpRightVec α i j k) r
    have := le_gpRightVec α i j k r; simp only [Pi.add_apply] at *; omega
theorem gpRightVec_le_total {n s : ℕ} (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n)
    (j : Fin (s - 1) → Fin n) (k : Fin (s + 1)) :
    gpRightVec α i j k ≤
      α + (∑ t : Fin (s + 1), Pi.single (i t) 1) + ∑ m : Fin (s - 1), Pi.single (j m) 1 :=
  fun r ↦ by
    have := congrFun (gpLeftVec_add_gpRightVec α i j k) r
    have := le_gpLeftVec α i k r; simp only [Pi.add_apply] at *; omega
lemma vecSize_sum_single {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Fin n) :
    vecSize (∑ t ∈ S, (Pi.single (f t) 1 : Fin n → ℕ)) = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [vecSize_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, vecSize_add, ih, Finset.card_insert_of_notMem ha]
    simp [vecSize_def, add_comm]
theorem vecSize_gpLeftVec {n r s : ℕ} {α : Fin n → ℕ} (hα : α ∈ simplex n (r - s))
    (hs : s ≤ r) (i : Fin (s + 1) → Fin n) (k : Fin (s + 1)) : vecSize (gpLeftVec α i k) = r := by
  have hcard : (Finset.univ.erase k).card = s := by simp
  unfold gpLeftVec; rw [vecSize_add, mem_simplex_iff.mp hα, vecSize_sum_single, hcard]; omega
theorem vecSize_gpRightVec {n r s : ℕ} {α : Fin n → ℕ} (hα : α ∈ simplex n (r - s))
    (hs2 : 2 ≤ s) (hs : s ≤ r) (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n)
    (k : Fin (s + 1)) : vecSize (gpRightVec α i j k) = r := by
  unfold gpRightVec; rw [vecSize_add, vecSize_add, mem_simplex_iff.mp hα, vecSize_sum_single]
  have h1 : vecSize (Pi.single (i k) (1 : ℕ)) = 1 := by simp [vecSize_def]
  rw [h1, Finset.card_univ, Fintype.card_fin]; omega
/-- **Definition 7.2 (2) (Strong Grassmann-Plücker Relations)**. -/
def IsStrongGPRelation {n r : ℕ} {F : Type*} [Hyperstructure.Tract F]
    (J : Set (Fin n → ℕ)) (ρ : (Fin n → ℕ) → F) : Prop :=
  ∀ (s : ℕ), 2 ≤ s → s ≤ r → ∀ (α : Fin n → ℕ), α ∈ simplex n (r - s) →
    ∀ (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n), minVec J ≤ α →
      α + (∑ t : Fin (s + 1), Pi.single (i t) 1) +
        (∑ m : Fin (s - 1), Pi.single (j m) 1) ≤ maxVec J →
      ∑ k : Fin (s + 1),
        Hyperstructure.toFormalSum (ρ (gpLeftVec α i k) * ρ (gpRightVec α i j k)) ∈
          Hyperstructure.Tract.nullIdeal
theorem isStrongGPRelation_def {n r : ℕ} {F : Type*} [Hyperstructure.Tract F]
    (J : Set (Fin n → ℕ)) (ρ : (Fin n → ℕ) → F) :
    IsStrongGPRelation (r := r) J ρ ↔
      ∀ (s : ℕ), 2 ≤ s → s ≤ r → ∀ (α : Fin n → ℕ), α ∈ simplex n (r - s) →
        ∀ (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n), minVec J ≤ α →
          α + (∑ t : Fin (s + 1), Pi.single (i t) 1) +
            (∑ m : Fin (s - 1), Pi.single (j m) 1) ≤ maxVec J →
          ∑ k : Fin (s + 1),
            Hyperstructure.toFormalSum (ρ (gpLeftVec α i k) * ρ (gpRightVec α i j k)) ∈
              Hyperstructure.Tract.nullIdeal := Iff.rfl
/-- **Definition 7.2**: strong Grassmann-Plücker representation $\rho \colon \Delta_n^r \to F$. -/
def IsStrongGPRep {n r : ℕ} {F : Type*} [Hyperstructure.Tract F]
    (J : Set (Fin n → ℕ)) (ρ : (Fin n → ℕ) → F) : Prop :=
  Hyperstructure.Tract.IsNearIdempotent F ∧ IsMConvexSet J ∧ J ⊆ simplex n r ∧
    (∀ α ∈ simplex n r, IsUnit (ρ α) ↔ α ∈ J) ∧ IsStrongGPRelation (r := r) J ρ
theorem isStrongGPRep_def {n r : ℕ} {F : Type*} [Hyperstructure.Tract F]
    (J : Set (Fin n → ℕ)) (ρ : (Fin n → ℕ) → F) :
    IsStrongGPRep (r := r) J ρ ↔
      Hyperstructure.Tract.IsNearIdempotent F ∧ IsMConvexSet J ∧ J ⊆ simplex n r ∧
        (∀ α ∈ simplex n r, IsUnit (ρ α) ↔ α ∈ J) ∧ IsStrongGPRelation (r := r) J ρ := Iff.rfl

/-- Strong Grassmann-Plücker representation encoded as a generating function
$f \in \mathcal{E}^{\mathrm{mc}}_F(w)$. -/
def IsStrongGPGenFun {n : ℕ} {F : Type*} [Hyperstructure.Tract F] (f : ExpGenFun n F) : Prop :=
  Hyperstructure.Tract.IsNearIdempotent F ∧ IsMConvexGenFun f ∧
    IsStrongGPRelation (r := mConvexRank f.supp) f.supp f.coeff
lemma isStrongGPGenFun_def {n : ℕ} {F : Type*} [Hyperstructure.Tract F] (f : ExpGenFun n F) :
    IsStrongGPGenFun f ↔ Hyperstructure.Tract.IsNearIdempotent F ∧ IsMConvexGenFun f ∧
      IsStrongGPRelation (r := mConvexRank f.supp) f.supp f.coeff := Iff.rfl
theorem IsStrongGPGenFun.isNearIdempotent {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) : Hyperstructure.Tract.IsNearIdempotent F :=
  ((isStrongGPGenFun_def f).mp hf).1
theorem IsStrongGPGenFun.isMConvexGenFun {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) : IsMConvexGenFun f :=
  ((isStrongGPGenFun_def f).mp hf).2.1
theorem IsStrongGPGenFun.isStrongGPRelation {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) :
    IsStrongGPRelation (r := mConvexRank f.supp) f.supp f.coeff :=
  ((isStrongGPGenFun_def f).mp hf).2.2
/-- Equivalence between `IsStrongGPGenFun f` and `IsStrongGPRep` on `f.supp`. -/
theorem isStrongGPGenFun_iff {n : ℕ} {F : Type*} [Hyperstructure.Tract F] (f : ExpGenFun n F) :
    IsStrongGPGenFun f ↔ IsStrongGPRep (r := mConvexRank f.supp) f.supp f.coeff := by
  unfold IsStrongGPGenFun IsStrongGPRep; rw [isMConvexGenFun_iff]
  exact ⟨fun ⟨hF, hJ, hrel⟩ ↦ ⟨hF, hJ, fun _ hα ↦ mem_simplex_iff.mpr
    (hJ.vecSize_eq_mConvexRank hα), fun α _ ↦ by rw [isUnit_iff_ne_zero, ExpGenFun.mem_supp_iff],
    hrel⟩, fun ⟨hF, hJ, _, _, hrel⟩ ↦ ⟨hF, hJ, hrel⟩⟩
/-- Every strong GP representation $\rho$ induces an `ExpGenFun` $f_\rho$ with
`IsStrongGPGenFun`. -/
theorem isStrongGPGenFun_ofSupportMap {n r : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {J : Set (Fin n → ℕ)} {ρ : (Fin n → ℕ) → F} (hJ : IsMConvexSet J)
    (hρ : IsStrongGPRep (r := r) J ρ) :
    let f := ExpGenFun.ofSupportMap J hJ.finite ρ
    f.supp = J ∧ IsStrongGPGenFun f := by
  intro f; obtain ⟨hF, _, hsub, hunit, hrel⟩ := hρ
  have hsupp : f.supp = J := ExpGenFun.supp_ofSupportMap_eq hJ.finite ρ fun α hα ↦
    isUnit_iff_ne_zero.mp ((hunit α (hsub hα)).mpr hα)
  obtain ⟨α₀, hα₀⟩ := hJ.nonempty
  have hrank : mConvexRank J = r :=
    (hJ.vecSize_eq_mConvexRank hα₀).symm.trans (mem_simplex_iff.mp (hsub hα₀))
  have hcoeff : ∀ γ, vecSize γ = r → f.coeff γ = ρ γ := fun γ hγ ↦ by
    by_cases hmem : γ ∈ J
    · exact ExpGenFun.coeff_ofSupportMap_of_mem hJ.finite ρ hmem
    · rw [ExpGenFun.coeff_ofSupportMap_of_notMem hJ.finite ρ hmem]
      exact (not_not.mp fun hne ↦ hmem <|
        (hunit γ (mem_simplex_iff.mpr hγ)).mp (isUnit_iff_ne_zero.mpr hne)).symm
  refine ⟨hsupp, hF, isMConvexGenFun_iff.mpr (hsupp ▸ hJ), ?_⟩
  rw [hsupp, hrank]; intro s hs2 hsr α hα i j hmin hmax
  have hsum : (∑ k : Fin (s + 1), Hyperstructure.toFormalSum
      (f.coeff (gpLeftVec α i k) * f.coeff (gpRightVec α i j k))) =
      ∑ k : Fin (s + 1), Hyperstructure.toFormalSum
        (ρ (gpLeftVec α i k) * ρ (gpRightVec α i j k)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hcoeff _ (vecSize_gpLeftVec hα hsr i k), hcoeff _ (vecSize_gpRightVec hα hs2 hsr i j k)]
  rw [hsum]; exact hrel s hs2 hsr α hα i j hmin hmax
/-- Torus-rescaling equivalence $f_\alpha = c (\prod_i t_i^{\alpha_i}) g_\alpha$. -/
def RescEquiv {n : ℕ} {F : Type*} [CommMonoidWithZero F] (f g : ExpGenFun n F) : Prop :=
  ∃ c : Fˣ, ∃ t : Fin n → Fˣ, ∀ α, f.coeff α = (c : F) * (∏ i, ((t i : F) ^ α i)) * g.coeff α
lemma rescEquiv_def {n : ℕ} {F : Type*} [CommMonoidWithZero F] (f g : ExpGenFun n F) :
    RescEquiv f g ↔ ∃ c : Fˣ, ∃ t : Fin n → Fˣ,
      ∀ α, f.coeff α = (c : F) * (∏ i, ((t i : F) ^ α i)) * g.coeff α := Iff.rfl
theorem RescEquiv.refl {n : ℕ} {F : Type*} [CommMonoidWithZero F] (f : ExpGenFun n F) :
    RescEquiv f f := ⟨1, fun _ ↦ 1, fun _ ↦ by simp⟩
theorem RescEquiv.symm {n : ℕ} {F : Type*} [CommMonoidWithZero F] {f g : ExpGenFun n F}
    (h : RescEquiv f g) : RescEquiv g f := by
  obtain ⟨c, t, hct⟩ := (rescEquiv_def f g).mp h; refine ⟨c⁻¹, fun i ↦ (t i)⁻¹, fun α ↦ ?_⟩
  have hprod : (∏ i : Fin n, (((t i)⁻¹ : Fˣ) : F) ^ α i) * (∏ i, ((t i : F) ^ α i)) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ ↦ by
      rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  rw [hct α, ← mul_assoc, ← mul_assoc, mul_right_comm ((c⁻¹ : Fˣ) : F),
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, hprod, one_mul]
theorem RescEquiv.trans {n : ℕ} {F : Type*} [CommMonoidWithZero F] {f g h : ExpGenFun n F}
    (hfg : RescEquiv f g) (hgh : RescEquiv g h) : RescEquiv f h := by
  obtain ⟨c₁, t₁, h₁⟩ := (rescEquiv_def f g).mp hfg
  obtain ⟨c₂, t₂, h₂⟩ := (rescEquiv_def g h).mp hgh
  refine ⟨c₁ * c₂, fun i ↦ t₁ i * t₂ i, fun α ↦ ?_⟩
  have hprod : (∏ i : Fin n, ((t₁ i : F) ^ α i)) * (∏ i : Fin n, ((t₂ i : F) ^ α i)) =
      ∏ i : Fin n, (((t₁ i * t₂ i : Fˣ) : F) ^ α i) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Units.val_mul, mul_pow]
  rw [h₁ α, h₂ α, Units.val_mul, ← hprod]; ac_rfl
theorem ProjEquiv.rescEquiv {n : ℕ} {F : Type*} [CommMonoidWithZero F] {f g : ExpGenFun n F}
    (h : ProjEquiv f g) : RescEquiv f g := by
  obtain ⟨c, hc⟩ := (projEquiv_def f g).mp h; exact ⟨c, fun _ ↦ 1, fun α ↦ by simpa using hc α⟩
theorem RescEquiv.supp_eq {n : ℕ} {F : Type*} [CommGroupWithZero F] {f g : ExpGenFun n F}
    (h : RescEquiv f g) : f.supp = g.supp := by
  obtain ⟨c, t, hct⟩ := (rescEquiv_def f g).mp h; ext α
  have ht : (∏ i : Fin n, ((t i : F) ^ α i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (t i).ne_zero
  simp [ExpGenFun.mem_supp_iff, hct α, c.ne_zero, ht]
/-- Torus-rescaling equivalence preserves `IsStrongGPGenFun`. -/
theorem RescEquiv.isStrongGPGenFun_iff {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f g : ExpGenFun n F} (h : RescEquiv f g) : IsStrongGPGenFun f ↔ IsStrongGPGenFun g := by
  have himp : ∀ {f₁ g₁ : ExpGenFun n F},
      RescEquiv f₁ g₁ → IsStrongGPGenFun g₁ → IsStrongGPGenFun f₁ := by
    rintro f₁ g₁ h₁ ⟨hF, hM, hrel⟩
    have hs := h₁.supp_eq; obtain ⟨c₀, t₀, h₀⟩ := (rescEquiv_def f₁ g₁).mp h₁
    refine ⟨hF, isMConvexGenFun_iff.mpr (hs ▸ hM.isMConvexSet), ?_⟩
    rw [hs]; intro s hs2 hsr α hα i j hmin hmax
    let W :=
      α + α + (∑ t : Fin (s + 1), Pi.single (i t) 1) + ∑ m : Fin (s - 1), Pi.single (j m) 1
    let U : F := (c₀ : F) * (c₀ : F) * ∏ r : Fin n, ((t₀ r : F) ^ W r)
    have hU : U ≠ 0 := mul_ne_zero (mul_ne_zero c₀.ne_zero c₀.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (t₀ r).ne_zero)
    have hsum : ∑ k : Fin (s + 1),
        Hyperstructure.toFormalSum (f₁.coeff (gpLeftVec α i k) * f₁.coeff (gpRightVec α i j k)) =
        Hyperstructure.toFormalSum U * ∑ k : Fin (s + 1),
          Hyperstructure.toFormalSum
            (g₁.coeff (gpLeftVec α i k) * g₁.coeff (gpRightVec α i j k)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Hyperstructure.toFormalSum_mul, h₀ (gpLeftVec α i k), h₀ (gpRightVec α i j k)]
      have hprod : (∏ r : Fin n, (t₀ r : F) ^ gpLeftVec α i k r) *
          (∏ r : Fin n, (t₀ r : F) ^ gpRightVec α i j k r) = ∏ r : Fin n, (t₀ r : F) ^ W r := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun r _ ↦ by
          rw [← pow_add, ← Pi.add_apply, gpLeftVec_add_gpRightVec]
      congr 1; dsimp only [U]
      calc _ = ((c₀ : F) * (c₀ : F)) * ((∏ r, (t₀ r : F) ^ gpLeftVec α i k r) *
            (∏ r, (t₀ r : F) ^ gpRightVec α i j k r)) *
            (g₁.coeff (gpLeftVec α i k) * g₁.coeff (gpRightVec α i j k)) := by ac_rfl
        _ = _ := by rw [hprod]
    rw [hsum, Hyperstructure.mul_mem_nullIdeal_iff_of_ne_zero hU]
    exact hrel s hs2 hsr α hα i j hmin hmax
  exact ⟨fun hf ↦ himp h.symm hf, fun hg ↦ himp h hg⟩
theorem IsStrongGPGenFun.units_smul {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) (u : Fˣ) : IsStrongGPGenFun (u • f) :=
  (ProjEquiv.rescEquiv (projEquiv_iff_exists_smul.mpr ⟨u, rfl⟩)).isStrongGPGenFun_iff.mpr hf
end StrongGPRep
/-! ### 2. Krasner Representation and Quotient Tracts -/
section KrasnerAndQuotient

private noncomputable def monoidAlgDeg {G : Type*} [Monoid G] : MonoidAlgebra ℕ G →+* ℕ :=
  MonoidAlgebra.liftNCRingHom (RingHom.id ℕ) 1 fun _ _ ↦ Commute.all _ _
private lemma monoidAlgDeg_single {G : Type*} [Monoid G] (g : G) (n : ℕ) :
    monoidAlgDeg (MonoidAlgebra.single g n) = n := by simp [monoidAlgDeg]
private lemma monoidAlgDeg_eq_sum {G : Type*} [Monoid G] (x : MonoidAlgebra ℕ G) :
    monoidAlgDeg x = x.coeff.sum fun _ n ↦ n := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  | single g n => simp [monoidAlgDeg_single]
private lemma monoidAlgDeg_mapDomain {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂] (f : G₁ →* G₂)
    (x : MonoidAlgebra ℕ G₁) :
    monoidAlgDeg (MonoidAlgebra.mapDomainRingHom ℕ f x) = monoidAlgDeg x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add (MonoidAlgebra.mapDomainRingHom ℕ f), map_add, hx, hy, map_add]
  | single g n => simp [monoidAlgDeg_single]

/-- Indicator generating function $\sum_{\alpha \in J} \frac{w^\alpha}{\alpha!}$ over
$\mathbb{K}$. -/
noncomputable def krasnerRep {n : ℕ} (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    ExpGenFun n Hyperstructure.KrasnerTract := ExpGenFun.ofSupportMap J hJ.finite (fun _ ↦ 1)
@[simp] theorem supp_krasnerRep {n : ℕ} (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    (krasnerRep J hJ).supp = J :=
  ExpGenFun.supp_ofSupportMap_eq hJ.finite _ fun _ _ ↦ one_ne_zero
theorem coeff_krasnerRep_of_mem {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {α : Fin n → ℕ} (hα : α ∈ J) : (krasnerRep J hJ).coeff α = 1 :=
  ExpGenFun.coeff_ofSupportMap_of_mem hJ.finite _ hα
theorem coeff_krasnerRep_of_notMem {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {α : Fin n → ℕ} (hα : α ∉ J) : (krasnerRep J hJ).coeff α = 0 :=
  ExpGenFun.coeff_ofSupportMap_of_notMem hJ.finite _ hα

/-- Symmetric exchange `(SA)` produces a second distinct Grassmann-Plücker index in `J × J`. -/
theorem exists_second_gp_index_of_isMConvexSet {n s : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n)
    (j : Fin (s - 1) → Fin n) (k₀ : Fin (s + 1))
    (hγ₀ : gpLeftVec α i k₀ ∈ J) (hη₀ : gpRightVec α i j k₀ ∈ J) :
    ∃ k₁ : Fin (s + 1), k₁ ≠ k₀ ∧ gpLeftVec α i k₁ ∈ J ∧ gpRightVec α i j k₁ ∈ J := by
  have hsum : ∀ (k : Fin (s + 1)) (r : Fin n),
      (Pi.single (i k) 1 : Fin n → ℕ) r +
        ∑ t ∈ Finset.univ.erase k, (Pi.single (i t) 1 : Fin n → ℕ) r =
        ∑ t : Fin (s + 1), (Pi.single (i t) 1 : Fin n → ℕ) r := fun k r ↦
    Finset.add_sum_erase Finset.univ
      (fun t : Fin (s + 1) ↦ (Pi.single (i t) 1 : Fin n → ℕ) r) (Finset.mem_univ k)
  by_cases hdup : ∃ k₁ ∈ Finset.univ.erase k₀, i k₁ = i k₀
  · obtain ⟨k₁, hk₁_mem, hik₁⟩ := hdup
    have hleft : gpLeftVec α i k₁ = gpLeftVec α i k₀ := by
      ext r; simp only [gpLeftVec_apply]
      have := hsum k₀ r; have := hsum k₁ r; simp only [Pi.single_apply, hik₁] at *; omega
    exact ⟨k₁, (Finset.mem_erase.mp hk₁_mem).1,
      hleft ▸ hγ₀, by simpa only [gpRightVec, hik₁] using hη₀⟩
  · push Not at hdup
    have hzero : (∑ t ∈ Finset.univ.erase k₀, (Pi.single (i t) 1 : Fin n → ℕ) (i k₀)) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ Pi.single_eq_of_ne (Ne.symm (hdup t ht)) 1
    have hlt : gpLeftVec α i k₀ (i k₀) < gpRightVec α i j k₀ (i k₀) := by
      rw [gpLeftVec_apply, hzero, add_zero, gpRightVec_apply, Pi.single_eq_same]; omega
    obtain ⟨d', hd'_lt, hγ', hη'⟩ := hJ.exchange hγ₀ hη₀ hlt
    have hex_k₁ : ∃ k₁ ∈ Finset.univ.erase k₀, i k₁ = d' := by
      by_contra hno; push Not at hno
      have hz : (∑ t ∈ Finset.univ.erase k₀, (Pi.single (i t) 1 : Fin n → ℕ) d') = 0 :=
        Finset.sum_eq_zero fun t ht ↦ Pi.single_eq_of_ne (Ne.symm (hno t ht)) 1
      rw [gpLeftVec_apply, hz, add_zero, gpRightVec_apply] at hd'_lt; omega
    obtain ⟨k₁, hk₁_mem, rfl⟩ := hex_k₁
    have hleft : elemExch (gpLeftVec α i k₀) (i k₀) (i k₁) = gpLeftVec α i k₁ := by
      ext r; rw [elemExch_apply, gpLeftVec_apply, gpLeftVec_apply]
      have := hsum k₀ r; have := hsum k₁ r; simp only [Pi.single_apply] at *; omega
    have hright : elemExch (gpRightVec α i j k₀) (i k₁) (i k₀) = gpRightVec α i j k₁ := by
      ext r; rw [elemExch_apply, gpRightVec_apply, gpRightVec_apply]
      simp only [Pi.single_apply]; omega
    exact ⟨k₁, (Finset.mem_erase.mp hk₁_mem).1, hleft ▸ hγ', hright ▸ hη'⟩

/-- Every M-convex set $J$ is strongly representable over $\mathbb{K}$ via `krasnerRep J hJ`. -/
theorem isStrongGPGenFun_krasnerRep {n : ℕ} (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    IsStrongGPGenFun (krasnerRep J hJ) := by
  classical
  refine ⟨krasner_isNearIdempotent, isMConvexGenFun_iff.mpr (by simp [hJ]), ?_⟩
  rw [supp_krasnerRep]; intro s _ _ α _ i j _ _
  change _ ∈ Hyperstructure.KrasnerTract.nullIdeal
  rw [Hyperstructure.KrasnerTract.mem_nullIdeal_iff]
  by_cases hex : ∃ k₀ : Fin (s + 1), gpLeftVec α i k₀ ∈ J ∧ gpRightVec α i j k₀ ∈ J
  · obtain ⟨k₀, hγ₀, hη₀⟩ := hex
    obtain ⟨k₁, hk₁_ne, hγ₁, hη₁⟩ := exists_second_gp_index_of_isMConvexSet hJ α i j k₀ hγ₀ hη₀
    right; rw [← monoidAlgDeg_eq_sum, map_sum]
    let g := fun k : Fin (s + 1) ↦ monoidAlgDeg (Hyperstructure.toFormalSum
      ((krasnerRep J hJ).coeff (gpLeftVec α i k) * (krasnerRep J hJ).coeff (gpRightVec α i j k)))
    have hterm : ∀ k, gpLeftVec α i k ∈ J → gpRightVec α i j k ∈ J → g k = 1 := fun k hγ hη ↦ by
      dsimp only [g]; rw [coeff_krasnerRep_of_mem hJ hγ, coeff_krasnerRep_of_mem hJ hη, mul_one,
        Hyperstructure.toFormalSum_one, map_one]
    have hle := Finset.sum_le_sum_of_subset (f := g) (Finset.subset_univ {k₀, k₁})
    rwa [Finset.sum_pair hk₁_ne.symm, hterm k₀ hγ₀ hη₀, hterm k₁ hγ₁ hη₁] at hle
  · left; push Not at hex; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hγ : gpLeftVec α i k ∈ J
    · rw [coeff_krasnerRep_of_notMem hJ (hex k hγ), mul_zero, Hyperstructure.toFormalSum_zero]
    · rw [coeff_krasnerRep_of_notMem hJ hγ, zero_mul, Hyperstructure.toFormalSum_zero]

/-- Subgroup $H_I = \langle g \in G \mid 1 + [g] \in I \rangle \le G$ associated to $I$. -/
def quotientSubgroup {G : Type*} [CommGroup G] (I : Ideal (MonoidAlgebra ℕ G)) : Subgroup G :=
  Subgroup.closure {g : G | (1 : MonoidAlgebra ℕ G) + MonoidAlgebra.single g 1 ∈ I}
theorem mem_quotientSubgroup_of_one_add_single_mem {G : Type*} [CommGroup G]
    {I : Ideal (MonoidAlgebra ℕ G)} {g : G}
    (hg : (1 : MonoidAlgebra ℕ G) + MonoidAlgebra.single g 1 ∈ I) :
    g ∈ quotientSubgroup I :=
  Subgroup.subset_closure hg
/-- Canonical homomorphism $G \to (G / H_I) \hookrightarrow (\mathrm{WithZero}(G / H_I))^\times$. -/
noncomputable def quotientUnitHom {G : Type*} [CommGroup G] (I : Ideal (MonoidAlgebra ℕ G)) :
    G →* (WithZero (G ⧸ quotientSubgroup I))ˣ :=
  WithZero.unitsWithZeroEquiv.symm.toMonoidHom.comp (QuotientGroup.mk' (quotientSubgroup I))
lemma quotientUnitHom_surjective {G : Type*} [CommGroup G] (I : Ideal (MonoidAlgebra ℕ G)) :
    Function.Surjective (quotientUnitHom I) :=
  WithZero.unitsWithZeroEquiv.symm.surjective.comp (QuotientGroup.mk'_surjective _)

private lemma mapDomainRingHom_surjective {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂]
    {f : G₁ →* G₂} (hf : Function.Surjective f) :
    Function.Surjective (MonoidAlgebra.mapDomainRingHom ℕ f) := by
  intro y; induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add y₁ y₂ h₁ h₂ =>
    obtain ⟨x₁, rfl⟩ := h₁; obtain ⟨x₂, rfl⟩ := h₂; exact ⟨x₁ + x₂, map_add _ _ _⟩
  | single u n => obtain ⟨g, rfl⟩ := hf u; exact ⟨MonoidAlgebra.single g n, by simp⟩
private lemma exists_mem_support_of_monoidAlgDeg_pos {G : Type*} [Monoid G]
    {x : MonoidAlgebra ℕ G} (h : 0 < monoidAlgDeg x) : ∃ g : G, 1 ≤ x.coeff g := by
  classical
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr fun hc ↦ hx0 (MonoidAlgebra.coeff_injective hc)
  exact ⟨g, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hg)⟩
private lemma exists_single_of_monoidAlgDeg_eq_one {G : Type*} [Monoid G]
    {x : MonoidAlgebra ℕ G} (h : monoidAlgDeg x = 1) : ∃ g : G, x = MonoidAlgebra.single g 1 := by
  classical
  obtain ⟨g, hgpos⟩ := exists_mem_support_of_monoidAlgDeg_pos (by omega : 0 < monoidAlgDeg x)
  have hsum : ∑ a ∈ x.coeff.support, x.coeff a = 1 := by
    simpa [monoidAlgDeg_eq_sum, Finsupp.sum] using h
  have hsplit := Finset.add_sum_erase x.coeff.support x.coeff
    (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hgpos))
  refine ⟨g, ?_⟩; ext a; rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hga
  · subst hga; omega
  · by_contra hane
    have hle := Finset.single_le_sum (f := x.coeff) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨Ne.symm hga, Finsupp.mem_support_iff.mpr hane⟩); omega
private lemma exists_add_single_of_monoidAlgDeg_eq_two {G : Type*} [Monoid G]
    {x : MonoidAlgebra ℕ G} (h : monoidAlgDeg x = 2) :
    ∃ g₁ g₂ : G, x = MonoidAlgebra.single g₁ 1 + MonoidAlgebra.single g₂ 1 := by
  classical
  obtain ⟨g₁, hg₁_pos⟩ := exists_mem_support_of_monoidAlgDeg_pos (by omega : 0 < monoidAlgDeg x)
  let x' : MonoidAlgebra ℕ G := ⟨x.coeff - Finsupp.single g₁ 1⟩
  have hx_eq : x = MonoidAlgebra.single g₁ 1 + x' := by
    apply MonoidAlgebra.coeff_injective; ext a
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single]
    change x.coeff a = Finsupp.single g₁ 1 a + (x.coeff a - Finsupp.single g₁ 1 a)
    simp only [Finsupp.single_apply]; split_ifs with hga <;> [subst hga; skip] <;> omega
  have hx'_deg : monoidAlgDeg x' = 1 := by
    have hd := congrArg monoidAlgDeg hx_eq; rw [h, map_add, monoidAlgDeg_single] at hd; omega
  obtain ⟨g₂, hg₂⟩ := exists_single_of_monoidAlgDeg_eq_one hx'_deg
  exact ⟨g₁, g₂, hx_eq.trans (by rw [hg₂])⟩

/-- Baker--Lorscheid quotient tract on `WithZero (G ⧸ quotientSubgroup I)`. -/
@[instance_reducible]
noncomputable def quotientTractOfIdeal {G : Type*} [CommGroup G]
    (I : Ideal (MonoidAlgebra ℕ G)) (h11 : (1 : MonoidAlgebra ℕ G) + 1 ∈ I)
    (h1 : (1 : MonoidAlgebra ℕ G) ∉ I) :
    Hyperstructure.Tract (WithZero (G ⧸ quotientSubgroup I)) where
  neg := id
  nullIdeal := Ideal.map (MonoidAlgebra.mapDomainRingHom ℕ (quotientUnitHom I)) I
  add_neg_mem_nullIdeal a := by
    change Hyperstructure.toFormalSum a + Hyperstructure.toFormalSum a ∈ _
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · obtain ⟨g, hg⟩ := quotientUnitHom_surjective I (Units.mk0 a ha)
      have himg := Ideal.mem_map_of_mem (MonoidAlgebra.mapDomainRingHom ℕ (quotientUnitHom I))
        (Ideal.mul_mem_left I (MonoidAlgebra.single g 1) h11)
      simp only [map_add, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single, hg, mul_add, mul_one] at himg
      simpa only [Hyperstructure.toFormalSum_of_ne_zero ha] using himg
  eq_neg_of_add_mem_nullIdeal {a b} hab := by
    classical
    change b = a
    obtain ⟨x, hxI, hx_eq⟩ := (Ideal.mem_map_iff_of_surjective _
      (mapDomainRingHom_surjective (quotientUnitHom_surjective I))).mp hab
    have hdeg := congrArg monoidAlgDeg hx_eq; rw [monoidAlgDeg_mapDomain] at hdeg
    have hnot1 : monoidAlgDeg x ≠ 1 := fun hd1 ↦ by
      obtain ⟨g, rfl⟩ := exists_single_of_monoidAlgDeg_eq_one hd1
      have hm := Ideal.mul_mem_left I (MonoidAlgebra.single g⁻¹ 1) hxI
      rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def] at hm
      exact h1 hm
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · rfl
    · exfalso; apply hnot1
      simpa [hb, Hyperstructure.toFormalSum_of_ne_zero hb, monoidAlgDeg_single] using hdeg
    · exfalso; apply hnot1
      simpa [ha, Hyperstructure.toFormalSum_of_ne_zero ha, monoidAlgDeg_single] using hdeg
    · let u := Units.mk0 a ha; let v := Units.mk0 b hb
      rw [Hyperstructure.toFormalSum_of_ne_zero ha, Hyperstructure.toFormalSum_of_ne_zero hb,
        map_add, monoidAlgDeg_single, monoidAlgDeg_single] at hdeg
      obtain ⟨g₁, g₂, rfl⟩ := exists_add_single_of_monoidAlgDeg_eq_two hdeg
      simp only [map_add, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        Hyperstructure.toFormalSum_of_ne_zero ha, Hyperstructure.toFormalSum_of_ne_zero hb] at hx_eq
      have hg12_mem : g₁⁻¹ * g₂ ∈ quotientSubgroup I := by
        apply Subgroup.subset_closure
        have hm := Ideal.mul_mem_left I (MonoidAlgebra.single g₁⁻¹ 1) hxI
        rwa [mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
          inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def] at hm
      have hq : quotientUnitHom I g₁ = quotientUnitHom I g₂ := by
        simp only [quotientUnitHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        exact congrArg _ (QuotientGroup.eq.mpr hg12_mem)
      rw [hq, ← two_nsmul] at hx_eq
      have hcu := congrArg (fun z : MonoidAlgebra ℕ _ ↦ z.coeff u) hx_eq
      have hcv := congrArg (fun z : MonoidAlgebra ℕ _ ↦ z.coeff v) hx_eq
      simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
        Finsupp.coe_smul, Finsupp.add_apply, Pi.smul_apply, smul_eq_mul] at hcu hcv
      have hu_eq : quotientUnitHom I g₂ = u := by
        by_contra h1
        rw [Finsupp.single_eq_of_ne (Ne.symm h1), Finsupp.single_eq_same] at hcu; omega
      have hv_eq : quotientUnitHom I g₂ = v := by
        by_contra h1
        rw [Finsupp.single_eq_of_ne (Ne.symm h1), Finsupp.single_eq_same] at hcv; omega
      exact (congrArg Units.val (hu_eq.symm.trans hv_eq)).symm

/-- Induced `MonoidWithZeroHom` from `WithZero (G ⧸ quotientSubgroup I)` into a tract `F`. -/
noncomputable def quotientMonoidHom {G : Type*} [CommGroup G]
    (I : Ideal (MonoidAlgebra ℕ G)) {F : Type*} [Hyperstructure.Tract F]
    (hF : (1 : F) = -1) (φ : G →* Fˣ)
    (hφ : ∀ x ∈ I, MonoidAlgebra.mapDomainRingHom ℕ φ x ∈ Hyperstructure.Tract.nullIdeal) :
    WithZero (G ⧸ quotientSubgroup I) →*₀ F :=
  let hker : quotientSubgroup I ≤ φ.ker := (Subgroup.closure_le _).mpr fun g hg ↦ by
    rw [SetLike.mem_coe, MonoidHom.mem_ker]; have himg := hφ _ hg
    simp only [map_add, map_one, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, ← Hyperstructure.toFormalSum_one,
      ← Hyperstructure.toFormalSum_coe_units] at himg
    exact Units.ext (Hyperstructure.Tract.eq_of_add_mem_nullIdeal_of_one_eq_neg_one hF himg).symm
  let ψ : (G ⧸ quotientSubgroup I) →* Fˣ := QuotientGroup.lift (quotientSubgroup I) φ hker
  { toFun := WithZero.recZeroCoe 0 (fun q ↦ (ψ q : F)), map_zero' := rfl
    map_one' := by change (ψ 1 : F) = 1; rw [map_one, Units.val_one]
    map_mul' := fun a b ↦ by
      induction a using WithZero.recZeroCoe with
      | zero => simp
      | coe a => induction b using WithZero.recZeroCoe with
        | zero => simp
        | coe b => change (ψ (a * b) : F) = (ψ a : F) * (ψ b : F); rw [map_mul, Units.val_mul] }

lemma quotientMonoidHom_maps_nullIdeal {G : Type*} [CommGroup G]
    (I : Ideal (MonoidAlgebra ℕ G)) {F : Type*} [Hyperstructure.Tract F]
    (hF : (1 : F) = -1) (φ : G →* Fˣ)
    (hφ : ∀ x ∈ I, MonoidAlgebra.mapDomainRingHom ℕ φ x ∈ Hyperstructure.Tract.nullIdeal)
    {y : MonoidAlgebra ℕ (WithZero (G ⧸ quotientSubgroup I))ˣ}
    (hy : y ∈ Ideal.map (MonoidAlgebra.mapDomainRingHom ℕ (quotientUnitHom I)) I) :
    Hyperstructure.mapFormalSum (quotientMonoidHom I hF φ hφ) y ∈
      Hyperstructure.Tract.nullIdeal := by
  obtain ⟨x, hxI, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (mapDomainRingHom_surjective (quotientUnitHom_surjective I))).mp hy
  have hcomp : Hyperstructure.mapFormalSum (quotientMonoidHom I hF φ hφ)
      (MonoidAlgebra.mapDomainRingHom ℕ (quotientUnitHom I) x) =
      MonoidAlgebra.mapDomainRingHom ℕ φ x := by
    rw [Hyperstructure.mapFormalSum_def, ← RingHom.comp_apply,
      ← MonoidAlgebra.mapDomainRingHom_comp]
    exact congrArg (fun h ↦ MonoidAlgebra.mapDomainRingHom ℕ h x)
      (MonoidHom.ext fun _ ↦ Units.ext rfl)
  rw [hcomp]; exact hφ x hxI

/-- Universal `TractHom` lifting property for `quotientTractOfIdeal`. -/
noncomputable def quotientTractHom {G : Type*} [CommGroup G]
    (I : Ideal (MonoidAlgebra ℕ G)) (h11 : (1 : MonoidAlgebra ℕ G) + 1 ∈ I)
    (h1 : (1 : MonoidAlgebra ℕ G) ∉ I) {F : Type*} [Hyperstructure.Tract F]
    (hF : (1 : F) = -1) (φ : G →* Fˣ)
    (hφ : ∀ x ∈ I, MonoidAlgebra.mapDomainRingHom ℕ φ x ∈ Hyperstructure.Tract.nullIdeal) :
    @Hyperstructure.TractHom (WithZero (G ⧸ quotientSubgroup I)) F
      (quotientTractOfIdeal I h11 h1) _ :=
  @Hyperstructure.TractHom.mk (WithZero (G ⧸ quotientSubgroup I)) F
    (quotientTractOfIdeal I h11 h1) _
    (quotientMonoidHom I hF φ hφ) (quotientMonoidHom_maps_nullIdeal I hF φ hφ)

end KrasnerAndQuotient

/-! ### 3. Polymatroid Foundations -/

section PolymatroidFoundationSection

/-- Degree-zero, weight-zero cross-ratio subgroup $G_J \le \mathbb{Z}^{(J)}$ of $J$. -/
def CrossRatioAddGroup {n : ℕ} (J : Set (Fin n → ℕ)) : AddSubgroup (J →₀ ℤ) where
  carrier := {m : J →₀ ℤ |
    m.sum (fun _ c ↦ c) = 0 ∧ ∀ i : Fin n, m.sum (fun α c ↦ c * (α.1 i : ℤ)) = 0}
  zero_mem' := ⟨by simp, fun _ ↦ by simp⟩
  add_mem' {a b} ha hb :=
    ⟨by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ha.1, hb.1, add_zero],
     fun i ↦ by rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
       ha.2 i, hb.2 i, add_zero]⟩
  neg_mem' {a} ha :=
    ⟨by rw [Finsupp.sum_neg_index (fun _ ↦ rfl), Finsupp.sum_neg, ha.1, neg_zero],
     fun i ↦ by rw [Finsupp.sum_neg_index (fun _ ↦ zero_mul _)]
                simp_rw [neg_mul]; rw [Finsupp.sum_neg, ha.2 i, neg_zero]⟩
theorem mem_crossRatioAddGroup_iff {n : ℕ} {J : Set (Fin n → ℕ)} {m : J →₀ ℤ} :
    m ∈ CrossRatioAddGroup J ↔
      m.sum (fun _ c ↦ c) = 0 ∧ ∀ i : Fin n, m.sum (fun α c ↦ c * (α.1 i : ℤ)) = 0 := Iff.rfl
/-- Cross-ratio vector $[\gamma_1] + [\eta_1] - [\gamma_0] - [\eta_0] \in G_J$. -/
noncomputable def crossRatioVec {n : ℕ} {J : Set (Fin n → ℕ)} (γ₁ η₁ γ₀ η₀ : Fin n → ℕ)
    (hγ₁ : γ₁ ∈ J) (hη₁ : η₁ ∈ J) (hγ₀ : γ₀ ∈ J) (hη₀ : η₀ ∈ J)
    (heq : γ₁ + η₁ = γ₀ + η₀) : CrossRatioAddGroup J :=
  ⟨Finsupp.single ⟨γ₁, hγ₁⟩ 1 + Finsupp.single ⟨η₁, hη₁⟩ 1 +
      (-Finsupp.single ⟨γ₀, hγ₀⟩ 1) + (-Finsupp.single ⟨η₀, hη₀⟩ 1),
    ⟨by repeat rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        repeat rw [Finsupp.sum_neg_index (fun _ ↦ rfl), Finsupp.sum_neg]
        simp only [Finsupp.sum_single_index]; omega,
     fun i ↦ by
        repeat rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
        repeat rw [Finsupp.sum_neg_index (fun _ ↦ zero_mul _)]
        simp_rw [neg_mul]; repeat rw [Finsupp.sum_neg]
        repeat rw [Finsupp.sum_single_index (zero_mul _)]
        dsimp only; have hi := congrFun heq i; simp only [Pi.add_apply] at hi; omega⟩⟩
@[simp] theorem crossRatioVec_val {n : ℕ} {J : Set (Fin n → ℕ)} (γ₁ η₁ γ₀ η₀ : Fin n → ℕ)
    (hγ₁ : γ₁ ∈ J) (hη₁ : η₁ ∈ J) (hγ₀ : γ₀ ∈ J) (hη₀ : η₀ ∈ J)
    (heq : γ₁ + η₁ = γ₀ + η₀) :
    (crossRatioVec γ₁ η₁ γ₀ η₀ hγ₁ hη₁ hγ₀ hη₀ heq).1 =
      Finsupp.single ⟨γ₁, hγ₁⟩ 1 + Finsupp.single ⟨η₁, hη₁⟩ 1 +
        (-Finsupp.single ⟨γ₀, hγ₀⟩ 1) + (-Finsupp.single ⟨η₀, hη₀⟩ 1) := by rfl
/-- Multiplicative cross-ratio unit in $\mathrm{Multiplicative}(G_J)$. -/
noncomputable def crossRatioUnit {n : ℕ} {J : Set (Fin n → ℕ)} (γ₁ η₁ γ₀ η₀ : Fin n → ℕ)
    (hγ₁ : γ₁ ∈ J) (hη₁ : η₁ ∈ J) (hγ₀ : γ₀ ∈ J) (hη₀ : η₀ ∈ J)
    (heq : γ₁ + η₁ = γ₀ + η₀) : Multiplicative (CrossRatioAddGroup J) :=
  Multiplicative.ofAdd (crossRatioVec γ₁ η₁ γ₀ η₀ hγ₁ hη₁ hγ₀ hη₀ heq)
@[simp] theorem crossRatioUnit_toAdd {n : ℕ} {J : Set (Fin n → ℕ)} (γ₁ η₁ γ₀ η₀ : Fin n → ℕ)
    (hγ₁ : γ₁ ∈ J) (hη₁ : η₁ ∈ J) (hγ₀ : γ₀ ∈ J) (hη₀ : η₀ ∈ J)
    (heq : γ₁ + η₁ = γ₀ + η₀) :
    Multiplicative.toAdd (crossRatioUnit γ₁ η₁ γ₀ η₀ hγ₁ hη₁ hγ₀ hη₀ heq) =
      crossRatioVec γ₁ η₁ γ₀ η₀ hγ₁ hη₁ hγ₀ hη₀ heq := by rfl
lemma crossRatioUnit_self {n : ℕ} {J : Set (Fin n → ℕ)} (γ₀ η₀ : Fin n → ℕ)
    (hγ₀ : γ₀ ∈ J) (hη₀ : η₀ ∈ J) : crossRatioUnit γ₀ η₀ γ₀ η₀ hγ₀ hη₀ hγ₀ hη₀ rfl = 1 := by
  have hz : crossRatioVec γ₀ η₀ γ₀ η₀ hγ₀ hη₀ hγ₀ hη₀ rfl = 0 := by ext x; simp [crossRatioVec]
  simp [crossRatioUnit, hz]

/-- Valid strong Grassmann-Plücker parameter tuple `(s, α, i, j)` for `J`. -/
def IsValidGPParams {n : ℕ} (J : Set (Fin n → ℕ)) (s : ℕ) (α : Fin n → ℕ)
    (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n) : Prop :=
  2 ≤ s ∧ s ≤ mConvexRank J ∧ α ∈ simplex n (mConvexRank J - s) ∧ minVec J ≤ α ∧
    α + (∑ t : Fin (s + 1), Pi.single (i t) 1) + (∑ m : Fin (s - 1), Pi.single (j m) 1) ≤ maxVec J
theorem isValidGPParams_def {n : ℕ} (J : Set (Fin n → ℕ)) (s : ℕ) (α : Fin n → ℕ)
    (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n) :
    IsValidGPParams J s α i j ↔
      2 ≤ s ∧ s ≤ mConvexRank J ∧ α ∈ simplex n (mConvexRank J - s) ∧ minVec J ≤ α ∧
        α + (∑ t : Fin (s + 1), Pi.single (i t) 1) +
          (∑ m : Fin (s - 1), Pi.single (j m) 1) ≤ maxVec J := Iff.rfl
/-- Normalized Grassmann-Plücker relation in $\mathbb{N}[G_J]$ anchored at index $k_0$. -/
noncomputable def normalizedGPRel {n : ℕ} (J : Set (Fin n → ℕ)) (s : ℕ) (α : Fin n → ℕ)
    (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n) (k₀ : Fin (s + 1))
    (hγ₀ : gpLeftVec α i k₀ ∈ J) (hη₀ : gpRightVec α i j k₀ ∈ J) :
    MonoidAlgebra ℕ (Multiplicative (CrossRatioAddGroup J)) := by
  classical
  exact ∑ k : Fin (s + 1), if h : gpLeftVec α i k ∈ J ∧ gpRightVec α i j k ∈ J then
    MonoidAlgebra.single (crossRatioUnit (gpLeftVec α i k) (gpRightVec α i j k)
      (gpLeftVec α i k₀) (gpRightVec α i j k₀) h.1 h.2 hγ₀ hη₀
      ((gpLeftVec_add_gpRightVec α i j k).trans (gpLeftVec_add_gpRightVec α i j k₀).symm)) 1
    else 0
theorem normalizedGPRel_eq_sum {n : ℕ} (J : Set (Fin n → ℕ)) (s : ℕ) (α : Fin n → ℕ)
    (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n) (k₀ : Fin (s + 1))
    (hγ₀ : gpLeftVec α i k₀ ∈ J) (hη₀ : gpRightVec α i j k₀ ∈ J)
    [DecidablePred fun k : Fin (s + 1) ↦ gpLeftVec α i k ∈ J ∧ gpRightVec α i j k ∈ J] :
    normalizedGPRel J s α i j k₀ hγ₀ hη₀ =
      ∑ k : Fin (s + 1), if h : gpLeftVec α i k ∈ J ∧ gpRightVec α i j k ∈ J then
        MonoidAlgebra.single (crossRatioUnit (gpLeftVec α i k) (gpRightVec α i j k)
          (gpLeftVec α i k₀) (gpRightVec α i j k₀) h.1 h.2 hγ₀ hη₀
          ((gpLeftVec_add_gpRightVec α i j k).trans (gpLeftVec_add_gpRightVec α i j k₀).symm)) 1
      else 0 := by
  unfold normalizedGPRel; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : gpLeftVec α i k ∈ J ∧ gpRightVec α i j k ∈ J <;> simp [hk]
/-- Defining ideal $I_J \trianglelefteq \mathbb{N}[G_J]$ of the polymatroid foundation. -/
noncomputable def foundationIdeal {n : ℕ} (J : Set (Fin n → ℕ)) :
    Ideal (MonoidAlgebra ℕ (Multiplicative (CrossRatioAddGroup J))) :=
  Ideal.span ({(1 : MonoidAlgebra ℕ (Multiplicative (CrossRatioAddGroup J))) + 1} ∪
    {r | ∃ (s : ℕ) (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n)
      (k₀ : Fin (s + 1)) (_ : IsValidGPParams J s α i j)
      (hγ₀ : gpLeftVec α i k₀ ∈ J) (hη₀ : gpRightVec α i j k₀ ∈ J),
      r = normalizedGPRel J s α i j k₀ hγ₀ hη₀})
lemma foundationIdeal_le_iff {n : ℕ} {J : Set (Fin n → ℕ)}
    {I : Ideal (MonoidAlgebra ℕ (Multiplicative (CrossRatioAddGroup J)))} :
    foundationIdeal J ≤ I ↔
      (1 : MonoidAlgebra ℕ (Multiplicative (CrossRatioAddGroup J))) + 1 ∈ I ∧
        ∀ (s : ℕ) (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n)
          (k₀ : Fin (s + 1)), IsValidGPParams J s α i j →
          ∀ (hγ₀ : gpLeftVec α i k₀ ∈ J) (hη₀ : gpRightVec α i j k₀ ∈ J),
            normalizedGPRel J s α i j k₀ hγ₀ hη₀ ∈ I := by
  unfold foundationIdeal; rw [Ideal.span_le]
  exact ⟨fun h ↦ ⟨h (Or.inl rfl), fun s α i j k₀ hval hγ₀ hη₀ ↦
      h (Or.inr ⟨s, α, i, j, k₀, hval, hγ₀, hη₀, rfl⟩)⟩,
    fun ⟨h11, hgp⟩ x hx ↦ hx.elim (fun h ↦ h ▸ h11)
      (fun ⟨s, α, i, j, k₀, hval, hγ₀, hη₀, h⟩ ↦ h ▸ hgp s α i j k₀ hval hγ₀ hη₀)⟩
theorem one_add_one_mem_foundationIdeal {n : ℕ} (J : Set (Fin n → ℕ)) :
    (1 : MonoidAlgebra ℕ (Multiplicative (CrossRatioAddGroup J))) + 1 ∈ foundationIdeal J :=
  (foundationIdeal_le_iff.mp le_rfl).1
theorem normalizedGPRel_mem_foundationIdeal {n : ℕ} (J : Set (Fin n → ℕ)) {s : ℕ}
    {α : Fin n → ℕ} {i : Fin (s + 1) → Fin n} {j : Fin (s - 1) → Fin n} {k₀ : Fin (s + 1)}
    (hval : IsValidGPParams J s α i j) (hγ₀ : gpLeftVec α i k₀ ∈ J)
    (hη₀ : gpRightVec α i j k₀ ∈ J) :
    normalizedGPRel J s α i j k₀ hγ₀ hη₀ ∈ foundationIdeal J :=
  (foundationIdeal_le_iff.mp le_rfl).2 s α i j k₀ hval hγ₀ hη₀
/-- Consistency of `foundationIdeal J`: $1 \notin I_J$ for every M-convex set $J$. -/
theorem one_notMem_foundationIdeal {n : ℕ} (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    (1 : MonoidAlgebra ℕ (Multiplicative (CrossRatioAddGroup J))) ∉ foundationIdeal J := by
  classical
  let triv : Multiplicative (CrossRatioAddGroup J) →* Hyperstructure.KrasnerTractˣ := 1
  have hle : foundationIdeal J ≤ Ideal.comap (MonoidAlgebra.mapDomainRingHom ℕ triv)
      Hyperstructure.KrasnerTract.nullIdeal := by
    rw [foundationIdeal_le_iff]; refine ⟨?_, fun s α i j k₀ _ hγ₀ hη₀ ↦ ?_⟩
    · change MonoidAlgebra.mapDomainRingHom ℕ triv (1 + 1) ∈ Hyperstructure.KrasnerTract.nullIdeal
      rw [Hyperstructure.KrasnerTract.mem_nullIdeal_iff, ← monoidAlgDeg_eq_sum,
        monoidAlgDeg_mapDomain, map_add monoidAlgDeg, map_one]; exact Or.inr (by omega)
    · change MonoidAlgebra.mapDomainRingHom ℕ triv _ ∈ Hyperstructure.KrasnerTract.nullIdeal
      rw [Hyperstructure.KrasnerTract.mem_nullIdeal_iff, ← monoidAlgDeg_eq_sum,
        monoidAlgDeg_mapDomain]; right
      obtain ⟨k₁, hk₁_ne, hγ₁, hη₁⟩ := exists_second_gp_index_of_isMConvexSet hJ α i j k₀ hγ₀ hη₀
      unfold normalizedGPRel; rw [map_sum]
      have hsub := Finset.sum_le_sum_of_subset
        (f := fun k : Fin (s + 1) ↦ monoidAlgDeg
          (if h : gpLeftVec α i k ∈ J ∧ gpRightVec α i j k ∈ J then
            MonoidAlgebra.single (crossRatioUnit (gpLeftVec α i k) (gpRightVec α i j k)
              (gpLeftVec α i k₀) (gpRightVec α i j k₀) h.1 h.2 hγ₀ hη₀
              ((gpLeftVec_add_gpRightVec α i j k).trans
                (gpLeftVec_add_gpRightVec α i j k₀).symm)) 1 else 0))
        (Finset.subset_univ {k₀, k₁})
      rw [Finset.sum_pair hk₁_ne.symm, dite_eq_left_of_eq_true (eq_true ⟨hγ₀, hη₀⟩),
        dite_eq_left_of_eq_true (eq_true ⟨hγ₁, hη₁⟩), monoidAlgDeg_single,
        monoidAlgDeg_single] at hsub; omega
  intro h1; have h1' := hle h1; rw [Ideal.mem_comap, map_one] at h1'
  exact Hyperstructure.one_notMem_nullIdeal (F := Hyperstructure.KrasnerTract) h1'
/-- The Baker--Lorscheid polymatroid foundation $F_J$ of an M-convex set $J$. -/
@[ext]
structure PolymatroidFoundation {n : ℕ} (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) : Type where
  /-- Underlying element of $\mathrm{WithZero}(G_J / H_{I_J})$. -/
  val : WithZero (Multiplicative (CrossRatioAddGroup J) ⧸ quotientSubgroup (foundationIdeal J))
/-- Underlying quotient tract on $\mathrm{WithZero}(G_J / H_{I_J})$. -/
@[instance_reducible]
noncomputable def foundationQuotTract {n : ℕ} (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    Hyperstructure.Tract
      (WithZero (Multiplicative (CrossRatioAddGroup J) ⧸ quotientSubgroup (foundationIdeal J))) :=
  quotientTractOfIdeal (foundationIdeal J)
    (one_add_one_mem_foundationIdeal J) (one_notMem_foundationIdeal J hJ)
namespace PolymatroidFoundation
variable {n : ℕ} {J : Set (Fin n → ℕ)} {hJ : IsMConvexSet J}
noncomputable instance instZero : Zero (PolymatroidFoundation J hJ) := ⟨⟨0⟩⟩
noncomputable instance instOne : One (PolymatroidFoundation J hJ) := ⟨⟨1⟩⟩
noncomputable instance instNeg : Neg (PolymatroidFoundation J hJ) := ⟨id⟩
noncomputable instance instMul : Mul (PolymatroidFoundation J hJ) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
noncomputable instance instInv : Inv (PolymatroidFoundation J hJ) := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩
noncomputable instance instDiv : Div (PolymatroidFoundation J hJ) := ⟨fun x y ↦ ⟨x.val / y.val⟩⟩
@[simp] theorem val_zero : (0 : PolymatroidFoundation J hJ).val = 0 := by rfl
@[simp] theorem val_one : (1 : PolymatroidFoundation J hJ).val = 1 := by rfl
@[simp] theorem neg_eq_self (x : PolymatroidFoundation J hJ) : -x = x := by rfl
@[simp] theorem val_mul (x y : PolymatroidFoundation J hJ) : (x * y).val = x.val * y.val := by rfl
noncomputable instance instCommGroupWithZero : CommGroupWithZero (PolymatroidFoundation J hJ) where
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  one_mul _ := by ext; exact one_mul _
  mul_one _ := by ext; exact mul_one _
  mul_comm _ _ := by ext; exact mul_comm _ _
  zero_mul _ := by ext; exact zero_mul _
  mul_zero _ := by ext; exact mul_zero _
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg val h)⟩
  inv_zero := by ext; exact inv_zero
  mul_inv_cancel _ ha := by ext; exact mul_inv_cancel₀ fun h ↦ ha (PolymatroidFoundation.ext h)
  div_eq_mul_inv _ _ := by ext; exact div_eq_mul_inv _ _
/-- Projection `PolymatroidFoundation J hJ →*₀ WithZero (G_J / H_{I_J})`. -/
def valHom (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    PolymatroidFoundation J hJ →*₀
      WithZero (Multiplicative (CrossRatioAddGroup J) ⧸ quotientSubgroup (foundationIdeal J)) where
  toFun := val; map_zero' := rfl; map_one' := rfl; map_mul' _ _ := rfl
@[simp] theorem valHom_apply (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J)
    (x : PolymatroidFoundation J hJ) : valHom J hJ x = x.val := by rfl
/-- Null ideal of `PolymatroidFoundation J hJ` pulled back along `valHom J hJ`. -/
noncomputable def foundationNullIdeal (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    Ideal (MonoidAlgebra ℕ (PolymatroidFoundation J hJ)ˣ) :=
  Ideal.comap (Hyperstructure.mapFormalSum (valHom J hJ))
    (@Hyperstructure.Tract.nullIdeal _ (foundationQuotTract J hJ))
noncomputable instance instTract : Hyperstructure.Tract (PolymatroidFoundation J hJ) where
  toCommGroupWithZero := instCommGroupWithZero
  nullIdeal := foundationNullIdeal J hJ
  add_neg_mem_nullIdeal a := by
    change Hyperstructure.mapFormalSum (valHom J hJ)
      (Hyperstructure.toFormalSum a + Hyperstructure.toFormalSum (-a)) ∈
      @Hyperstructure.Tract.nullIdeal _ (foundationQuotTract J hJ)
    simp only [map_add, Hyperstructure.mapFormalSum_toFormalSum, neg_eq_self]
    exact @Hyperstructure.Tract.add_neg_mem_nullIdeal _ (foundationQuotTract J hJ) a.val
  eq_neg_of_add_mem_nullIdeal {a b} hab := by
    change Hyperstructure.mapFormalSum (valHom J hJ)
      (Hyperstructure.toFormalSum a + Hyperstructure.toFormalSum b) ∈
      @Hyperstructure.Tract.nullIdeal _ (foundationQuotTract J hJ) at hab
    simp only [map_add, Hyperstructure.mapFormalSum_toFormalSum] at hab
    exact PolymatroidFoundation.ext
      (@Hyperstructure.Tract.eq_neg_of_add_mem_nullIdeal _ (foundationQuotTract J hJ) _ _ hab)
@[simp] theorem mem_nullIdeal_iff {y : MonoidAlgebra ℕ (PolymatroidFoundation J hJ)ˣ} :
    y ∈ Hyperstructure.Tract.nullIdeal ↔
      Hyperstructure.mapFormalSum (valHom J hJ) y ∈
        Ideal.map (MonoidAlgebra.mapDomainRingHom ℕ (quotientUnitHom (foundationIdeal J)))
          (foundationIdeal J) := by rfl

/-- Canonical group homomorphism $G_J \to F_J^\times$. -/
noncomputable def foundationOfGroup (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    Multiplicative (CrossRatioAddGroup J) →* (PolymatroidFoundation J hJ)ˣ where
  toFun g := let u := quotientUnitHom (foundationIdeal J) g
    { val := ⟨u.val⟩, inv := ⟨u.inv⟩,
      val_inv := PolymatroidFoundation.ext u.val_inv,
      inv_val := PolymatroidFoundation.ext u.inv_val }
  map_one' := by ext; exact Units.val_eq_one.mpr (map_one _)
  map_mul' _ _ := by ext; exact congrArg Units.val (map_mul _ _ _)
@[simp] theorem val_foundationOfGroup (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J)
    (g : Multiplicative (CrossRatioAddGroup J)) :
    ((foundationOfGroup J hJ g : PolymatroidFoundation J hJ)).val =
      (quotientUnitHom (foundationIdeal J) g :
        (WithZero (Multiplicative (CrossRatioAddGroup J) ⧸
          quotientSubgroup (foundationIdeal J)))ˣ).val := by rfl
theorem foundationOfGroup_eq_one_iff (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J)
    (g : Multiplicative (CrossRatioAddGroup J)) :
    foundationOfGroup J hJ g = 1 ↔ g ∈ quotientSubgroup (foundationIdeal J) := by
  rw [Units.ext_iff, PolymatroidFoundation.ext_iff, val_foundationOfGroup, Units.val_one, val_one,
    Units.val_eq_one, quotientUnitHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_eq, map_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

/-- Two `TractHom`s out of `PolymatroidFoundation J hJ` agree iff they agree on
`foundationOfGroup`. -/
theorem tractHom_ext {F : Type*} [Hyperstructure.Tract F]
    {φ ψ : Hyperstructure.TractHom (PolymatroidFoundation J hJ) F}
    (h : ∀ g : Multiplicative (CrossRatioAddGroup J),
      φ (foundationOfGroup J hJ g) = ψ (foundationOfGroup J hJ g)) : φ = ψ := by
  ext a; rcases eq_or_ne a 0 with rfl | ha
  · simp
  · obtain ⟨g, hg⟩ := quotientUnitHom_surjective (foundationIdeal J)
      (Units.mk0 a.val fun hv ↦ ha (PolymatroidFoundation.ext hv))
    have ha_eq : a = (foundationOfGroup J hJ g : PolymatroidFoundation J hJ) :=
      PolymatroidFoundation.ext
        ((congrArg Units.val hg).symm.trans (val_foundationOfGroup J hJ g).symm)
    rw [ha_eq]; exact h g
/-- Universal lifting property of `PolymatroidFoundation J hJ`. -/
noncomputable def liftHom (hJ : IsMConvexSet J) {F : Type*} [Hyperstructure.Tract F]
    (hF : (1 : F) = -1) (φ : Multiplicative (CrossRatioAddGroup J) →* Fˣ)
    (hφ : ∀ x ∈ foundationIdeal J,
      MonoidAlgebra.mapDomainRingHom ℕ φ x ∈ Hyperstructure.Tract.nullIdeal) :
    Hyperstructure.TractHom (PolymatroidFoundation J hJ) F where
  toMonoidWithZeroHom := (quotientMonoidHom (foundationIdeal J) hF φ hφ).comp (valHom J hJ)
  map_nullIdeal' := fun {y} hy ↦ by
    rw [mem_nullIdeal_iff] at hy; rw [Hyperstructure.mapFormalSum_comp_apply]
    exact quotientMonoidHom_maps_nullIdeal (foundationIdeal J) hF φ hφ hy
@[simp] theorem liftHom_foundationOfGroup (hJ : IsMConvexSet J) {F : Type*} [Hyperstructure.Tract F]
    (hF : (1 : F) = -1) (φ : Multiplicative (CrossRatioAddGroup J) →* Fˣ)
    (hφ : ∀ x ∈ foundationIdeal J,
      MonoidAlgebra.mapDomainRingHom ℕ φ x ∈ Hyperstructure.Tract.nullIdeal)
    (g : Multiplicative (CrossRatioAddGroup J)) :
    liftHom hJ hF φ hφ (foundationOfGroup J hJ g) = (φ g : F) := by rfl
end PolymatroidFoundation
end PolymatroidFoundationSection
end
end Papers.arxiv_2608_17130
