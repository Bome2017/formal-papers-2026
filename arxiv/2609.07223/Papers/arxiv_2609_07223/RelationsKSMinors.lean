module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peigen Li, Siyong Tao, "On the relations
   among algebraic models for the MinRank problem", arXiv:2609.07223,
   https://arxiv.org/abs/2609.07223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07223.Models
public import Papers.arxiv_2609_07223.Preliminaries
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Relations Between Kipnis–Shamir and Minors Ideals

This module formalizes Section 3.1 of Peigen Li and Siyong Tao, *"On the relations among algebraic
models for the MinRank problem"* (`arXiv:2609.07223`), under standard Lean axioms.

## Main declarations

* **Containment in `R_KS`**: `mxMatrix_map_ksIncl_eq_fromCols_mul`, `minorsIdeal_le_comap_ksIdeal`,
  `map_minorsIdeal_le_ksIdeal`, `map_localizationAway_minorsIdeal_le_comap_ksIdeal`.
* **Localized polynomial isomorphism and elimination**: `ksLocalizationRingEquiv`,
  `ksLocalizationRingEquiv_C`, `ksLocalizationRingEquiv_X`,
  `ksLocalizationRingEquiv_symm_algebraMap_ksIncl`,
  `ksLocalizationRingEquiv_symm_algebraMap_X_inr`, `ksLocalizationRingEquiv_symm_awayMap`,
  `awayMap_ksIncl_injective`.
* **Bordered minor identity and localized equality**:
  `submatrix_det_mul_sub_sum_adjugate_eq_bordered`, `det_cons_submatrix_eq_ite_submatrixMinor`,
  `det_submatrix_mem_minorsIdeal`, `map_localizationAway_minorsIdeal_eq_comap_ksIdeal`.
* **Necessity of the terminal column block hypothesis**: `exM₁`, `exM₂`, `exM₃`, `exM`,
  `mxMatrix_exM`, `exMinorsIdeal`, `exKSIdeal`, `exΔ₁_eq_submatrixMinor`,
  `exMinorsIdeal_localization_topBlock_eq_comap`,
  `exMinorsIdeal_localization_topBlock_eq_span`, `exKSIdeal_localization_nonTopBlock_eq_top`,
  `exMinorsIdeal_localization_nonTopBlock_ne_top`, `exMinorsIdeal_localization_nonTopBlock_lt`.

## Source correspondence

* `Reg.tex`, Section 3.1:
  - Proposition 3.1(1) (`I_minors ⊆ I_KS ∩ R`):
    `mxMatrix_map_ksIncl_eq_fromCols_mul`, `minorsIdeal_le_comap_ksIdeal`.
  - Proposition 3.1(2) (`(I_minors)_Δ = (I_KS)_Δ ∩ R_Δ` for a terminal-column `r`-minor `Δ`):
    `ksLocalizationRingEquiv`, `submatrix_det_mul_sub_sum_adjugate_eq_bordered`,
    `det_cons_submatrix_eq_ite_submatrixMinor`, `map_localizationAway_minorsIdeal_eq_comap_ksIdeal`.
  - Counterexample showing the terminal-column hypothesis `{n - r + 1, ..., n}` cannot be omitted:
    `exM₁`, `exM₂`, `exM₃`, `exM`, `exMinorsIdeal`, `exKSIdeal`,
    `exMinorsIdeal_localization_topBlock_eq_comap`,
    `exMinorsIdeal_localization_topBlock_eq_span`,
    `exMinorsIdeal_localization_nonTopBlock_lt`.

## Formalization Notes

* `Reg.tex`, proof of Proposition 3.1(2), line 361 omits the row-permutation sign
  `(-1) ^ sgn(i, T₁)` in the bordered determinant display (leaving the ideal conclusion
  unchanged). Disproved by `erratum_line361_counterexample` and proved in exact form by
  `det_cons_submatrix_eq_ite_submatrixMinor`.
-/

@[expose] public section

namespace Papers.arxiv_2609_07223

open Finset
open scoped Matrix

/-! ### 1. Global inclusion `I_minors ⊆ I_KS ∩ R` -/

section GlobalInclusion

private lemma ksEquiv_inl {n r : ℕ} (hrn : r ≤ n) (a : Fin (n - r)) :
    (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hrn))) (Sum.inl a) =
      Fin.castLE (Nat.sub_le n r) a := by
  ext; simp

private lemma ksEquiv_inr {n r : ℕ} (hrn : r ≤ n) (l : Fin r) :
    (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hrn))) (Sum.inr l) =
      ⟨n - r + l.val, by omega⟩ := by
  ext; simp

/-- Column-block factorization of `M_x` over `R_KS`:
`M_x = (F | M_{x,2}) * [[I_{n-r}, 0], [-Var(y), I_r]]`. -/
theorem mxMatrix_map_ksIncl_eq_fromCols_mul {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) :
    let e : Fin (n - r) ⊕ Fin r ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hrn))
    (mxMatrix M).map (ksIncl Fq k n r) =
      ((Matrix.fromCols (ksPolyMatrix M hrn)
          (((mxMatrix M).map (ksIncl Fq k n r)).submatrix id (e ∘ Sum.inr))) *
        (Matrix.fromBlocks (1 : Matrix (Fin (n - r)) (Fin (n - r)) _)
          (0 : Matrix (Fin (n - r)) (Fin r) _)
          (-ksVarMatrix fun p => MvPolynomial.X (Sum.inr p))
          (1 : Matrix (Fin r) (Fin r) _))).submatrix id e.symm := by
  intro e
  ext i j
  obtain ⟨s, rfl⟩ := e.surjective j
  simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, Matrix.mul_apply,
    Fintype.sum_sum_type]
  cases s with
  | inl a =>
    have hsum_inl :
        (∑ b : Fin (n - r),
          (Matrix.fromCols (ksPolyMatrix M hrn)
            (((mxMatrix M).map (ksIncl Fq k n r)).submatrix id (e ∘ Sum.inr))) i (Sum.inl b) *
          (Matrix.fromBlocks (1 : Matrix (Fin (n - r)) (Fin (n - r)) _)
            (0 : Matrix (Fin (n - r)) (Fin r) _)
            (-ksVarMatrix fun p => MvPolynomial.X (Sum.inr p))
            (1 : Matrix (Fin r) (Fin r) _)) (Sum.inl b) (Sum.inl a)) =
        ksPoly M hrn i a := by
      simp only [Matrix.fromCols_apply_inl, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, mul_one, ksPolyMatrix_apply]
      · intro b _ hb; simp [hb]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hsum_inr :
        (∑ l : Fin r,
          (Matrix.fromCols (ksPolyMatrix M hrn)
            (((mxMatrix M).map (ksIncl Fq k n r)).submatrix id (e ∘ Sum.inr))) i (Sum.inr l) *
          (Matrix.fromBlocks (1 : Matrix (Fin (n - r)) (Fin (n - r)) _)
            (0 : Matrix (Fin (n - r)) (Fin r) _)
            (-ksVarMatrix fun p => MvPolynomial.X (Sum.inr p))
            (1 : Matrix (Fin r) (Fin r) _)) (Sum.inr l) (Sum.inl a)) =
        -∑ l : Fin r, ksIncl Fq k n r (mxMatrix M i ⟨n - r + l.val, by omega⟩) *
          MvPolynomial.X (Sum.inr (l, a)) := by
      simp only [Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq, Function.comp_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, ksVarMatrix_apply, mul_neg,
        Finset.sum_neg_distrib]
      congr 1
    rw [hsum_inl, hsum_inr, ksPoly_eq, ksEquiv_inl hrn a]
    simp
  | inr l =>
    have hsum_inl :
        (∑ b : Fin (n - r),
          (Matrix.fromCols (ksPolyMatrix M hrn)
            (((mxMatrix M).map (ksIncl Fq k n r)).submatrix id (e ∘ Sum.inr))) i (Sum.inl b) *
          (Matrix.fromBlocks (1 : Matrix (Fin (n - r)) (Fin (n - r)) _)
            (0 : Matrix (Fin (n - r)) (Fin r) _)
            (-ksVarMatrix fun p => MvPolynomial.X (Sum.inr p))
            (1 : Matrix (Fin r) (Fin r) _)) (Sum.inl b) (Sum.inr l)) = 0 := by
      simp
    have hsum_inr :
        (∑ c : Fin r,
          (Matrix.fromCols (ksPolyMatrix M hrn)
            (((mxMatrix M).map (ksIncl Fq k n r)).submatrix id (e ∘ Sum.inr))) i (Sum.inr c) *
          (Matrix.fromBlocks (1 : Matrix (Fin (n - r)) (Fin (n - r)) _)
            (0 : Matrix (Fin (n - r)) (Fin r) _)
            (-ksVarMatrix fun p => MvPolynomial.X (Sum.inr p))
            (1 : Matrix (Fin r) (Fin r) _)) (Sum.inr c) (Sum.inr l)) =
        ((mxMatrix M).map (ksIncl Fq k n r)) i (e (Sum.inr l)) := by
      simp only [Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq, Function.comp_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      rw [Finset.sum_eq_single l]
      · simp
      · intro c _ hc; simp [hc]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hsum_inl, zero_add, hsum_inr]

private lemma det_submatrix_map_ksIncl_mem_ksIdeal {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n)
    (ρ : Fin (r + 1) → Fin m) (γ : Fin (r + 1) → Fin n) :
    (((mxMatrix M).map (ksIncl Fq k n r)).submatrix ρ γ).det ∈ ksIdeal M hrn := by
  let RKS := MvPolynomial (KSVar k n r) Fq
  let Mks := (mxMatrix M).map (ksIncl Fq k n r)
  let b : Fin r → (Fin (r + 1) → RKS) := fun l a => Mks (ρ a) ⟨n - r + l.val, by omega⟩
  let u : Fin (r + 1) → Fin r → RKS := fun c l =>
    if hc : (γ c).val < n - r then -MvPolynomial.X (Sum.inr (l, ⟨(γ c).val, hc⟩))
    else if l.val = (γ c).val - (n - r) then 1 else 0
  let cPert : Fin (r + 1) → (Fin (r + 1) → RKS) := fun c a =>
    if hc : (γ c).val < n - r then ksPoly M hrn (ρ a) ⟨(γ c).val, hc⟩ else 0
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) RKS :=
    Matrix.of fun a c => ∑ l : Fin r, u c l * b l a
  let A₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) RKS := Mks.submatrix ρ γ
  have hA : ∀ c : Fin (r + 1), Aᵀ c = ∑ l : Fin r, u c l • b l := fun c => by
    ext a
    simp [A]
  have hA₁ : ∀ a c : Fin (r + 1), A₁ a c = A a c + cPert c a := by
    intro a c
    by_cases hc : (γ c).val < n - r
    · have hcast : Fin.castLE (Nat.sub_le n r) ⟨(γ c).val, hc⟩ = γ c := Fin.ext rfl
      have hks := ksPoly_eq M hrn (ρ a) ⟨(γ c).val, hc⟩
      have hMks_eq : Mks (ρ a) (γ c) =
          ksIncl Fq k n r (mxMatrix M (ρ a) (Fin.castLE (Nat.sub_le n r) ⟨(γ c).val, hc⟩)) := by
        rw [hcast]; rfl
      simp only [A₁, A, Matrix.submatrix_apply, Matrix.of_apply, cPert, u, b,
        dite_eq_left hc]
      rw [hks, hMks_eq]
      simp only [Mks, Matrix.map_apply, neg_mul, Finset.sum_neg_distrib]
      simp_rw [mul_comm (MvPolynomial.X _)]
      ring
    · simp only [A₁, A, Matrix.submatrix_apply, Matrix.of_apply, cPert, u, b,
        dite_eq_right hc, add_zero]
      let l₀ : Fin r := ⟨(γ c).val - (n - r), by omega⟩
      have hl₀ : (⟨n - r + l₀.val, by omega⟩ : Fin n) = γ c := by
        ext; simp [l₀]; omega
      rw [Finset.sum_eq_single l₀]
      · simp [l₀, hl₀]
      · intro l _ hl
        have hne : l.val ≠ (γ c).val - (n - r) := fun h => hl (Fin.ext h)
        simp [hne]
      · intro hl; exact absurd (Finset.mem_univ l₀) hl
  have hmem := det_add_cols_mem_iSup_vecEntryIdeal (Nat.lt_succ_self r) A A₁ b u hA cPert hA₁
  have hle : (⨆ c, vecEntryIdeal (cPert c)) ≤ ksIdeal M hrn := by
    refine iSup_le fun c => vecEntryIdeal_le_iff.mpr fun a => ?_
    dsimp only [cPert]
    split_ifs with hc
    · exact Ideal.subset_span ⟨(ρ a, ⟨(γ c).val, hc⟩), rfl⟩
    · exact Ideal.zero_mem _
  exact hle hmem

/-- The minors ideal `I_minors` is contained in `I_KS ∩ R`. -/
theorem minorsIdeal_le_comap_ksIdeal {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) :
    minorsIdeal M r ≤ (ksIdeal M hrn).comap (ksIncl Fq k n r).toRingHom := by
  change minorsIdealOfRank (mxMatrix M) (r + 1) ≤ _
  rw [minorsIdealOfRank_def, Ideal.span_le]
  rintro _ ⟨⟨T₁, T₂⟩, rfl⟩
  change submatrixMinor (mxMatrix M) T₁ T₂ ∈ (ksIdeal M hrn).comap (ksIncl Fq k n r).toRingHom
  rw [Ideal.mem_comap, map_submatrixMinor (ksIncl Fq k n r).toRingHom, submatrixMinor_def]
  exact det_submatrix_map_ksIncl_mem_ksIdeal M hrn _ _

/-- Mapped-ideal form of `minorsIdeal_le_comap_ksIdeal`: `ksIncl` maps `I_minors` into `I_KS`. -/
theorem map_minorsIdeal_le_ksIdeal {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) :
    (minorsIdeal M r).map (ksIncl Fq k n r).toRingHom ≤ ksIdeal M hrn :=
  Ideal.map_le_iff_le_comap.mpr (minorsIdeal_le_comap_ksIdeal M hrn)

private lemma awayMap_ksIncl_algebraMap {Fq : Type*} [CommRing Fq] (k n r : ℕ)
    (Δ p : MvPolynomial (Fin k) Fq) :
    Localization.awayMap (ksIncl Fq k n r).toRingHom Δ
        (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ) p) =
      algebraMap (MvPolynomial (KSVar k n r) Fq) (Localization.Away (ksIncl Fq k n r Δ))
        (ksIncl Fq k n r p) :=
  IsLocalization.map_eq _ p

/-- Localization form of the forward inclusion `(I_minors)_Δ ≤ (I_KS)_Δ ∩ R_Δ`, valid for any
element `Δ : MvPolynomial (Fin k) Fq`. -/
theorem map_localizationAway_minorsIdeal_le_comap_ksIdeal {Fq : Type*} [CommRing Fq]
    {k m n : ℕ} (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n)
    (Δ : MvPolynomial (Fin k) Fq) :
    (minorsIdeal M r).map (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ)) ≤
      ((ksIdeal M hrn).map
        (algebraMap (MvPolynomial (KSVar k n r) Fq)
          (Localization.Away (ksIncl Fq k n r Δ)))).comap
        (Localization.awayMap (ksIncl Fq k n r).toRingHom Δ) := by
  have hcomm :
      (Localization.awayMap (ksIncl Fq k n r).toRingHom Δ).comp
          (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ)) =
        (algebraMap (MvPolynomial (KSVar k n r) Fq)
          (Localization.Away (ksIncl Fq k n r Δ))).comp (ksIncl Fq k n r).toRingHom :=
    RingHom.ext fun p => awayMap_ksIncl_algebraMap k n r Δ p
  rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, hcomm, ← Ideal.comap_comap]
  exact (minorsIdeal_le_comap_ksIdeal M hrn).trans (Ideal.comap_mono Ideal.le_comap_map)

end GlobalInclusion

/-! ### 2. Localization polynomial isomorphism `(R_Δ)[y] ≃+* (R_KS)_Δ` -/

section LocalizationPolynomialIso

private lemma ksLocInvBase_ksIncl (Fq : Type*) [CommRing Fq] (k n r : ℕ)
    (Δ g : MvPolynomial (Fin k) Fq) :
    MvPolynomial.eval₂Hom
        (MvPolynomial.C.comp ((algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ)).comp
          (MvPolynomial.C : Fq →+* MvPolynomial (Fin k) Fq)))
        (Sum.elim
          (fun s => MvPolynomial.C
            (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ) (MvPolynomial.X s)))
          (MvPolynomial.X :
            Fin r × Fin (n - r) → MvPolynomial (Fin r × Fin (n - r)) (Localization.Away Δ)))
        (ksIncl Fq k n r g) =
      MvPolynomial.C (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ) g) := by
  let ψ₀ : MvPolynomial (KSVar k n r) Fq →+*
      MvPolynomial (Fin r × Fin (n - r)) (Localization.Away Δ) :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp ((algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ)).comp
        (MvPolynomial.C : Fq →+* MvPolynomial (Fin k) Fq)))
      (Sum.elim
        (fun s => MvPolynomial.C
          (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ) (MvPolynomial.X s)))
        MvPolynomial.X)
  have hcomp : ψ₀.comp (ksIncl Fq k n r).toRingHom =
      MvPolynomial.C.comp (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun s => ?_)
    · simp [ψ₀]
    · simp [ψ₀, ksIncl_X]
  exact DFunLike.congr_fun hcomp g

/-- The canonical ring isomorphism `(R_Δ)[y] ≃+* (R_KS)_Δ` intertwining `MvPolynomial.C` with
`Localization.awayMap (ksIncl Fq k n r).toRingHom Δ`. -/
noncomputable def ksLocalizationRingEquiv (Fq : Type*) [CommRing Fq] (k n r : ℕ)
    (Δ : MvPolynomial (Fin k) Fq) :
    MvPolynomial (Fin r × Fin (n - r)) (Localization.Away Δ) ≃+*
      Localization.Away (ksIncl Fq k n r Δ) :=
  let φ : MvPolynomial (Fin r × Fin (n - r)) (Localization.Away Δ) →+*
      Localization.Away (ksIncl Fq k n r Δ) :=
    MvPolynomial.eval₂Hom (Localization.awayMap (ksIncl Fq k n r).toRingHom Δ)
      fun p => algebraMap (MvPolynomial (KSVar k n r) Fq) _ (MvPolynomial.X (Sum.inr p))
  let ψ₀ : MvPolynomial (KSVar k n r) Fq →+*
      MvPolynomial (Fin r × Fin (n - r)) (Localization.Away Δ) :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp ((algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ)).comp
        (MvPolynomial.C : Fq →+* MvPolynomial (Fin k) Fq)))
      (Sum.elim
        (fun s => MvPolynomial.C
          (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ) (MvPolynomial.X s)))
        MvPolynomial.X)
  let ψ : Localization.Away (ksIncl Fq k n r Δ) →+*
      MvPolynomial (Fin r × Fin (n - r)) (Localization.Away Δ) :=
    IsLocalization.Away.lift (g := ψ₀) (ksIncl Fq k n r Δ) (by
      dsimp only [ψ₀]
      rw [ksLocInvBase_ksIncl]
      exact (IsLocalization.Away.algebraMap_isUnit Δ).map MvPolynomial.C)
  { toFun := φ
    invFun := ψ
    left_inv := fun x => by
      have hcomp : ψ.comp φ = RingHom.id _ := by
        refine MvPolynomial.ringHom_ext (fun c => ?_) (fun p => ?_)
        · have hC : (ψ.comp φ).comp MvPolynomial.C = MvPolynomial.C := by
            refine IsLocalization.ringHom_ext (Submonoid.powers Δ) ?_
            refine RingHom.ext fun g => ?_
            simp only [RingHom.coe_comp, Function.comp_apply, φ, MvPolynomial.eval₂Hom_C]
            rw [awayMap_ksIncl_algebraMap]
            dsimp only [ψ]
            rw [IsLocalization.Away.lift_eq]
            exact ksLocInvBase_ksIncl Fq k n r Δ g
          exact DFunLike.congr_fun hC c
        · simp only [RingHom.coe_comp, Function.comp_apply, φ, MvPolynomial.eval₂Hom_X',
            RingHom.id_apply]
          dsimp only [ψ]
          rw [IsLocalization.Away.lift_eq]
          simp [ψ₀]
      exact DFunLike.congr_fun hcomp x
    right_inv := fun y => by
      have hcomp : φ.comp ψ = RingHom.id _ := by
        refine IsLocalization.ringHom_ext (Submonoid.powers (ksIncl Fq k n r Δ)) ?_
        have hlift : ψ.comp (algebraMap _ _) = ψ₀ := IsLocalization.Away.lift_comp _ _
        rw [RingHom.id_comp, RingHom.comp_assoc, hlift]
        refine MvPolynomial.ringHom_ext (fun c => ?_) ?_
        · simp only [RingHom.coe_comp, Function.comp_apply, ψ₀, MvPolynomial.eval₂Hom_C, φ]
          rw [awayMap_ksIncl_algebraMap, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
            MvPolynomial.algebraMap_eq]
        · rintro (s | p)
          · simp only [RingHom.coe_comp, Function.comp_apply, ψ₀, MvPolynomial.eval₂Hom_X',
              Sum.elim_inl, φ, MvPolynomial.eval₂Hom_C]
            rw [awayMap_ksIncl_algebraMap, ksIncl_X]
          · simp only [RingHom.coe_comp, Function.comp_apply]
            dsimp only [φ, ψ₀]
            rw [MvPolynomial.eval₂Hom_X', Sum.elim_inr, MvPolynomial.eval₂Hom_X']
      exact DFunLike.congr_fun hcomp y
    map_mul' := φ.map_mul
    map_add' := φ.map_add }

@[simp]
theorem ksLocalizationRingEquiv_C (Fq : Type*) [CommRing Fq] (k n r : ℕ)
    (Δ : MvPolynomial (Fin k) Fq) (a : Localization.Away Δ) :
    ksLocalizationRingEquiv Fq k n r Δ (MvPolynomial.C a) =
      Localization.awayMap (ksIncl Fq k n r).toRingHom Δ a :=
  MvPolynomial.eval₂Hom_C _ _ a

@[simp]
theorem ksLocalizationRingEquiv_X (Fq : Type*) [CommRing Fq] (k n r : ℕ)
    (Δ : MvPolynomial (Fin k) Fq) (p : Fin r × Fin (n - r)) :
    ksLocalizationRingEquiv Fq k n r Δ (MvPolynomial.X p) =
      algebraMap (MvPolynomial (KSVar k n r) Fq) _ (MvPolynomial.X (Sum.inr p)) :=
  MvPolynomial.eval₂Hom_X' _ _ p

@[simp]
theorem ksLocalizationRingEquiv_symm_algebraMap_ksIncl (Fq : Type*) [CommRing Fq] (k n r : ℕ)
    (Δ g : MvPolynomial (Fin k) Fq) :
    (ksLocalizationRingEquiv Fq k n r Δ).symm
        (algebraMap (MvPolynomial (KSVar k n r) Fq) _ (ksIncl Fq k n r g)) =
      MvPolynomial.C (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ) g) := by
  rw [(ksLocalizationRingEquiv Fq k n r Δ).symm_apply_eq, ksLocalizationRingEquiv_C,
    awayMap_ksIncl_algebraMap]

@[simp]
theorem ksLocalizationRingEquiv_symm_algebraMap_X_inr (Fq : Type*) [CommRing Fq] (k n r : ℕ)
    (Δ : MvPolynomial (Fin k) Fq) (p : Fin r × Fin (n - r)) :
    (ksLocalizationRingEquiv Fq k n r Δ).symm
        (algebraMap (MvPolynomial (KSVar k n r) Fq) _ (MvPolynomial.X (Sum.inr p))) =
      MvPolynomial.X p :=
  (ksLocalizationRingEquiv Fq k n r Δ).symm_apply_eq.mpr
    (ksLocalizationRingEquiv_X Fq k n r Δ p).symm

theorem ksLocalizationRingEquiv_symm_awayMap (Fq : Type*) [CommRing Fq] (k n r : ℕ)
    (Δ : MvPolynomial (Fin k) Fq) (a : Localization.Away Δ) :
    (ksLocalizationRingEquiv Fq k n r Δ).symm
        (Localization.awayMap (ksIncl Fq k n r).toRingHom Δ a) =
      MvPolynomial.C a := by
  rw [← ksLocalizationRingEquiv_C]
  exact (ksLocalizationRingEquiv Fq k n r Δ).symm_apply_apply _

/-- The localization map `R_Δ →+* (R_KS)_Δ` is always injective. -/
theorem awayMap_ksIncl_injective (Fq : Type*) [CommRing Fq] (k n r : ℕ)
    (Δ : MvPolynomial (Fin k) Fq) :
    Function.Injective (Localization.awayMap (ksIncl Fq k n r).toRingHom Δ) := by
  have hcomp :
      Localization.awayMap (ksIncl Fq k n r).toRingHom Δ =
        (ksLocalizationRingEquiv Fq k n r Δ).toRingHom.comp MvPolynomial.C := by
    ext a; simp
  rw [hcomp]
  exact (ksLocalizationRingEquiv Fq k n r Δ).injective.comp
    (MvPolynomial.C_injective (Fin r × Fin (n - r)) (Localization.Away Δ))

private lemma comap_awayMap_eq_comap_C_map_symm (Fq : Type*) [CommRing Fq] (k n r : ℕ)
    (Δ : MvPolynomial (Fin k) Fq)
    (J : Ideal (Localization.Away (ksIncl Fq k n r Δ))) :
    J.comap (Localization.awayMap (ksIncl Fq k n r).toRingHom Δ) =
      (J.map (ksLocalizationRingEquiv Fq k n r Δ).symm.toRingHom).comap MvPolynomial.C := by
  ext a
  simp only [Ideal.mem_comap]
  constructor
  · intro h
    rw [← ksLocalizationRingEquiv_symm_awayMap Fq k n r Δ a]
    exact Ideal.mem_map_of_mem _ h
  · intro h
    have h2 := Ideal.mem_map_of_mem (ksLocalizationRingEquiv Fq k n r Δ).toRingHom h
    rw [Ideal.map_map] at h2
    simpa using h2

end LocalizationPolynomialIso

/-! ### 3. Bordered-minor identity and localized equality `(I_minors)_Δ = (I_KS)_Δ ∩ R_Δ` -/

section LocalizedEquality

/-- Bordered minor identity via `adjugate_dotProduct_eq_neg_one_pow_det`:
for `A_mat : Matrix (Fin m) (Fin n) S`, `r ≤ n`, `T₁ : Set.powersetCard (Fin m) r`, row `i`,
and column `j : Fin (n - r)`, with `A := (A_mat)_{T₁, T₀}` and `B := (A_mat)_{T₁, [n - r]}`,
`A_mat i j * A.det - ∑ l, A_mat i (n - r + l) * (A.adjugate * B) l j` equals the determinant of
`[[A_mat i j, A_mat i T₀], [A_mat T₁ j, A]]`. -/
theorem submatrix_det_mul_sub_sum_adjugate_eq_bordered {S : Type*} [CommRing S] {m n r : ℕ}
    (hrn : r ≤ n) (A_mat : Matrix (Fin m) (Fin n) S) (T₁ : Set.powersetCard (Fin m) r)
    (i : Fin m) (j : Fin (n - r)) :
    let ρ := Set.powersetCard.ofFinEmbEquiv.symm T₁
    let γ₀ := Set.powersetCard.ofFinEmbEquiv.symm (topBlockT₀ n r hrn)
    let A := A_mat.submatrix ρ γ₀
    let B : Matrix (Fin r) (Fin (n - r)) S :=
      A_mat.submatrix ρ (Fin.castLE (Nat.sub_le n r))
    let j₀ := Fin.castLE (Nat.sub_le n r) j
    A_mat i j₀ * A.det - ∑ l : Fin r, A_mat i (γ₀ l) * (A.adjugate * B) l j =
      (A_mat.submatrix (Fin.cons i ρ) (Fin.cons j₀ γ₀)).det := by
  intro ρ γ₀ A B j₀
  rcases r with _ | r'
  · simp [A, Fin.cons]
  · conv_rhs => rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, Fin.cons_zero,
      Fin.cons_succ, Fin.succAbove_zero]
    have h0 :
        ((A_mat.submatrix (Fin.cons i ρ) (Fin.cons j₀ γ₀)).submatrix Fin.succ Fin.succ) = A := by
      ext a b
      simp [A]
    rw [h0]
    have hrest :
        (∑ l : Fin (r' + 1),
          (-1 : S) ^ (l.succ : ℕ) * A_mat i (γ₀ l) *
            ((A_mat.submatrix (Fin.cons i ⇑ρ) (Fin.cons j₀ ⇑γ₀)).submatrix
              Fin.succ l.succ.succAbove).det) =
          -∑ l : Fin (r' + 1), A_mat i (γ₀ l) * (A.adjugate * B) l j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hsub :
          (A_mat.submatrix (Fin.cons i ρ) (Fin.cons j₀ γ₀)).submatrix Fin.succ l.succ.succAbove =
            prependRemoveCol A (fun a => B a j) l := by
        ext a c
        cases c using Fin.cases with
        | zero => simp [prependRemoveCol_apply_zero, B, j₀]
        | succ k =>
          have hsc : l.succ.succAbove k.succ = (l.succAbove k).succ :=
            Fin.succ_succAbove_succ l k
          simp [prependRemoveCol_apply_succ, A, hsc]
      rw [hsub]
      have hclm := adjugate_dotProduct_eq_neg_one_pow_det A (fun a => B a j) l
      have hmul : (A.adjugate * B) l j = ∑ a : Fin (r' + 1), A.adjugate l a * B a j :=
        Matrix.mul_apply
      rw [← hmul] at hclm
      rw [Fin.val_succ, pow_succ', mul_assoc (-1 : S) ((-1 : S) ^ l.val), hclm]
      ring
    rw [hrest, sub_eq_add_neg]

private lemma insert_ofFinEmbEquiv_symm_eq {m r : ℕ} (T₁ : Set.powersetCard (Fin m) r)
    {i : Fin m} (hi : i ∉ T₁.val) :
    let ρ := Set.powersetCard.ofFinEmbEquiv.symm T₁
    let hcard : (insert i T₁.val).card = r + 1 := by
      rw [Finset.card_insert_of_notMem hi, T₁.prop]
    let p : Fin (r + 1) := ⟨sgnFinset i T₁.val,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq T₁.prop)⟩
    p.insertNth i ρ =
      Set.powersetCard.ofFinEmbEquiv.symm
        ⟨insert i T₁.val, Set.powersetCard.mem_iff.mpr hcard⟩ := by
  intro ρ hcard p
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  refine Finset.orderEmbOfFin_unique hcard (fun a => ?_) ?_
  · refine Fin.succAboveCases p ?_ (fun k => ?_) a
    · simp [Finset.mem_insert]
    · rw [Fin.insertNth_apply_succAbove]
      exact Finset.mem_insert_of_mem (by
        simpa [ρ, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
          Finset.orderEmbOfFin_mem T₁.val T₁.prop k)
  · have hp_eq : p.val = (T₁.val.filter (· < i)).card := rfl
    have hρ_ne (k : Fin r) : ρ k ≠ i := fun heq => hi (heq ▸ by
      simpa [ρ, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
        Finset.orderEmbOfFin_mem T₁.val T₁.prop k)
    have hρ_lt (k : Fin r) : k.val < p.val → ρ k < i := by
      intro hlt
      by_contra hge
      have hilt : i < ρ k := lt_of_le_of_ne (le_of_not_gt hge) (hρ_ne k).symm
      have hsub : T₁.val.filter (· < i) ⊆ T₁.val.filter (· < ρ k) := fun x hx =>
        Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hilt⟩
      have hle := Finset.card_le_card hsub
      have hsgn : (T₁.val.filter (· < ρ k)).card = k.val := by
        simpa [ρ, sgnFinset_def] using sgnFinset_ofFinEmbEquiv_symm T₁ k
      rw [hp_eq] at hlt
      omega
    have hρ_gt (k : Fin r) : p.val ≤ k.val → i < ρ k := by
      intro hle
      by_contra hge
      have hlt : ρ k < i := lt_of_le_of_ne (le_of_not_gt hge) (hρ_ne k)
      have hsub : insert (ρ k) (T₁.val.filter (· < ρ k)) ⊆ T₁.val.filter (· < i) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨by
            simpa [ρ, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
              Finset.orderEmbOfFin_mem T₁.val T₁.prop k, hlt⟩
        · exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx').1, lt_trans (Finset.mem_filter.mp hx').2 hlt⟩
      have hnot : ρ k ∉ T₁.val.filter (· < ρ k) := fun h =>
        lt_irrefl _ (Finset.mem_filter.mp h).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      have hsgn : (T₁.val.filter (· < ρ k)).card = k.val := by
        simpa [ρ, sgnFinset_def] using sgnFinset_ofFinEmbEquiv_symm T₁ k
      rw [hp_eq] at hle
      omega
    intro a b
    revert a b
    intro a
    refine Fin.succAboveCases p ?_ (fun k₁ => ?_) a <;>
      intro b <;>
      refine Fin.succAboveCases p ?_ (fun k₂ => ?_) b
    · intro hlt; exact absurd hlt (lt_irrefl _)
    · intro hlt
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hle : p ≤ k₂.castSucc := by
        by_contra hlt2
        have hlt' : k₂.castSucc < p := lt_of_not_ge hlt2
        rw [Fin.succAbove_of_castSucc_lt p k₂ hlt'] at hlt
        exact absurd (lt_trans hlt hlt') (lt_irrefl _)
      exact hρ_gt k₂ (by simpa [Fin.le_iff_val_le_val] using hle)
    · intro hlt
      simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      have hlt' : k₁.castSucc < p := by
        by_contra hge
        have hge' : p ≤ k₁.castSucc := le_of_not_gt hge
        rw [Fin.succAbove_of_le_castSucc p k₁ hge'] at hlt
        exact absurd (lt_trans hlt (lt_of_le_of_lt hge' (@Fin.castSucc_lt_succ _ k₁))) (lt_irrefl _)
      exact hρ_lt k₁ (by simpa [Fin.lt_def] using hlt')
    · intro hlt
      simp only [Fin.insertNth_apply_succAbove]
      exact (Set.powersetCard.ofFinEmbEquiv.symm T₁).strictMono
        ((Fin.strictMono_succAbove p).lt_iff_lt.mp hlt)

/-- Exact evaluation of the bordered determinant `det [[u_{i,j}, A_{i,T₀}], [A_{T₁,j}, A_{T₁,T₀}]]`:
it is `0` when `i ∈ T₁` and `(-1) ^ sgn(i, T₁) * submatrixMinor A_mat (insert i T₁) (insert j T₀)`
when `i ∉ T₁`. -/
theorem det_cons_submatrix_eq_ite_submatrixMinor {S : Type*} [CommRing S] {m n r : ℕ}
    (hrn : r ≤ n) (A_mat : Matrix (Fin m) (Fin n) S) (T₁ : Set.powersetCard (Fin m) r)
    (i : Fin m) (j : Fin (n - r)) :
    let ρ := Set.powersetCard.ofFinEmbEquiv.symm T₁
    let γ₀ := Set.powersetCard.ofFinEmbEquiv.symm (topBlockT₀ n r hrn)
    let j₀ := Fin.castLE (Nat.sub_le n r) j
    let hrlt : r < n := by have := j.isLt; omega
    (A_mat.submatrix (Fin.cons i ρ) (Fin.cons j₀ γ₀)).det =
      if hi : i ∈ T₁.val then 0
      else (-1 : S) ^ sgnFinset i T₁.val *
        submatrixMinor A_mat
          ⟨insert i T₁.val, Set.powersetCard.mem_iff.mpr
            (by rw [Finset.card_insert_of_notMem hi, T₁.prop])⟩
          (singleSupportS n r hrlt j) := by
  intro ρ γ₀ j₀ hrlt
  split_ifs with hi
  · have hmem : i ∈ Set.range ρ := by
      dsimp only [ρ]
      rwa [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    obtain ⟨a, ha⟩ := hmem
    refine Matrix.det_zero_of_row_eq (i := 0) (j := a.succ) (Fin.succ_ne_zero a).symm ?_
    ext c
    simp [ha]
  · let hcard : (insert i T₁.val).card = r + 1 := by
      rw [Finset.card_insert_of_notMem hi, T₁.prop]
    let p : Fin (r + 1) := ⟨sgnFinset i T₁.val,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq T₁.prop)⟩
    have hins : p.insertNth i ρ =
        Set.powersetCard.ofFinEmbEquiv.symm
          ⟨insert i T₁.val, Set.powersetCard.mem_iff.mpr hcard⟩ :=
      insert_ofFinEmbEquiv_symm_eq T₁ hi
    have hrow : Fin.cons i ρ =
        Set.powersetCard.ofFinEmbEquiv.symm
            ⟨insert i T₁.val, Set.powersetCard.mem_iff.mpr hcard⟩ ∘ p.cycleRange.symm := by
      rw [← hins, Fin.insertNth_comp_cycleRange_symm]
    have hcol : Fin.cons j₀ γ₀ =
        Set.powersetCard.ofFinEmbEquiv.symm (singleSupportS n r hrlt j) :=
      (ofFinEmbEquiv_symm_singleSupportS hrlt j).symm
    have hmat :
        A_mat.submatrix (Fin.cons i ρ) (Fin.cons j₀ γ₀) =
          (A_mat.submatrix
            (Set.powersetCard.ofFinEmbEquiv.symm
              ⟨insert i T₁.val, Set.powersetCard.mem_iff.mpr hcard⟩)
            (Set.powersetCard.ofFinEmbEquiv.symm (singleSupportS n r hrlt j))).submatrix
            p.cycleRange.symm id := by
      ext a b
      simp [hrow, hcol]
    rw [hmat, Matrix.det_permute, submatrixMinor_def]
    simp [p]

/-- Counterexample showing the omitted row-permutation sign is essential: over `ZMod 3` with
`m = 2`, `n = 2`, `r = 1`, `A_mat = 1`, `T₁ = {0}`, `i = 1`, and `j = 0`, `sgn(1, {0}) = 1`
gives bordered determinant `-1` while `submatrixMinor 1 {0, 1} {0, 1} = 1` (`-1 ≠ 1` in
`ZMod 3`). -/
theorem erratum_line361_counterexample :
    let A_mat : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1
    let T₁ : Set.powersetCard (Fin 2) 1 :=
      ⟨{0}, Set.powersetCard.mem_iff.mpr (Finset.card_singleton 0)⟩
    let ρ := Set.powersetCard.ofFinEmbEquiv.symm T₁
    let γ₀ := Set.powersetCard.ofFinEmbEquiv.symm (topBlockT₀ 2 1 (Nat.le_succ 1))
    let j₀ := Fin.castLE (Nat.sub_le 2 1) (0 : Fin (2 - 1))
    (A_mat.submatrix (Fin.cons (1 : Fin 2) ρ) (Fin.cons j₀ γ₀)).det ≠
      submatrixMinor A_mat
        ⟨insert (1 : Fin 2) T₁.val, Set.powersetCard.mem_iff.mpr (by simp [T₁])⟩
        (singleSupportS 2 1 (Nat.lt_succ_self 1) 0) := by
  intro A_mat T₁ ρ γ₀ j₀
  have h1 : (1 : Fin 2) ∉ T₁.val := by simp [T₁]
  have hrw := det_cons_submatrix_eq_ite_submatrixMinor (Nat.le_succ 1) A_mat T₁ 1 0
  change (A_mat.submatrix (Fin.cons 1 ρ) (Fin.cons j₀ γ₀)).det = _ at hrw
  rw [dite_eq_right h1] at hrw
  have hsgn : sgnFinset (1 : Fin 2) T₁.val = 1 :=
    sgnFinset_singleton_of_lt (by decide : (0 : Fin 2) < 1)
  have hmin :
      submatrixMinor A_mat
          ⟨insert (1 : Fin 2) T₁.val, Set.powersetCard.mem_iff.mpr (by simp [T₁])⟩
          (singleSupportS 2 1 (Nat.lt_succ_self 1) 0) =
        (1 : ZMod 3) := by
    have hs1 : (⟨insert (1 : Fin 2) T₁.val, Set.powersetCard.mem_iff.mpr (by simp [T₁])⟩ :
        Set.powersetCard (Fin 2) 2) = topBlockT₀ 2 2 le_rfl := by
      ext x
      rw [Set.powersetCard.mem_coe_iff, Set.powersetCard.mem_coe_iff, mem_topBlockT₀_iff le_rfl]
      change x ∈ insert (1 : Fin 2) ({0} : Finset (Fin 2)) ↔ 2 - 2 ≤ x.val
      fin_cases x <;> simp
    have hs2 : singleSupportS 2 1 (Nat.lt_succ_self 1) 0 = topBlockT₀ 2 2 le_rfl := by
      ext x
      rw [Set.powersetCard.mem_coe_iff, Set.powersetCard.mem_coe_iff,
        mem_singleSupportS_iff, mem_topBlockT₀_iff le_rfl]
      fin_cases x <;> simp
    rw [hs1, hs2, submatrixMinor_def, ofFinEmbEquiv_symm_topBlockT₀_self]
    simp [A_mat]
  rw [hrw, hsgn, pow_one, neg_one_mul, hmin]
  decide

/-- Any `(r + 1) × (r + 1)` submatrix determinant of `mxMatrix M` lies in `minorsIdeal M r`. -/
theorem det_submatrix_mem_minorsIdeal {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) (r : ℕ)
    (ρ : Fin (r + 1) → Fin m) (γ : Fin (r + 1) → Fin n) :
    ((mxMatrix M).submatrix ρ γ).det ∈ minorsIdeal M r := by
  change ((mxMatrix M).submatrix ρ γ).det ∈ minorsIdealOfRank (mxMatrix M) (r + 1)
  rw [minorsIdealOfRank_eq_minorsIdeal, Matrix.minorsIdeal_range_eq_span_det_submatrix]
  exact Ideal.subset_span ⟨(ρ, γ), rfl⟩

/-- Localized equality `(I_minors)_Δ = (I_KS)_Δ ∩ R_Δ` when `Δ = |(M_x)_{T₁, T₀}|` is an `r`-minor
of `M_x` with columns indexed by the terminal block `T₀ = {n - r, ..., n - 1}`. -/
theorem map_localizationAway_minorsIdeal_eq_comap_ksIdeal {Fq : Type*} [CommRing Fq]
    {k m n : ℕ} (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n)
    (T₁ : Set.powersetCard (Fin m) r) :
    let Δ : MvPolynomial (Fin k) Fq := submatrixMinor (mxMatrix M) T₁ (topBlockT₀ n r hrn)
    (minorsIdeal M r).map (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ)) =
      ((ksIdeal M hrn).map
        (algebraMap (MvPolynomial (KSVar k n r) Fq)
          (Localization.Away (ksIncl Fq k n r Δ)))).comap
        (Localization.awayMap (ksIncl Fq k n r).toRingHom Δ) := by
  intro Δ
  refine le_antisymm (map_localizationAway_minorsIdeal_le_comap_ksIdeal M hrn Δ) ?_
  let R_Δ := Localization.Away Δ
  let e := ksLocalizationRingEquiv Fq k n r Δ
  let locR : MvPolynomial (Fin k) Fq →+* R_Δ := algebraMap _ R_Δ
  let M_Δ : Matrix (Fin m) (Fin n) R_Δ := (mxMatrix M).map locR
  let ρ : Fin r → Fin m := Set.powersetCard.ofFinEmbEquiv.symm T₁
  let γ₀ : Fin r → Fin n := Set.powersetCard.ofFinEmbEquiv.symm (topBlockT₀ n r hrn)
  let A : Matrix (Fin r) (Fin r) R_Δ := M_Δ.submatrix ρ γ₀
  let B : Matrix (Fin r) (Fin (n - r)) R_Δ :=
    M_Δ.submatrix ρ (Fin.castLE (Nat.sub_le n r))
  let invΔ : R_Δ := IsLocalization.Away.invSelf Δ
  have hAdet : A.det = locR Δ := by
    have hmap : locR Δ = submatrixMinor M_Δ T₁ (topBlockT₀ n r hrn) :=
      map_submatrixMinor locR (mxMatrix M) T₁ (topBlockT₀ n r hrn)
    rw [hmap, submatrixMinor_def]
  have hinv : invΔ * A.det = 1 := by
    rw [hAdet, mul_comm]
    exact IsLocalization.Away.mul_invSelf Δ
  let S_ext : Set (MvPolynomial (Fin r × Fin (n - r)) R_Δ) :=
    Set.range fun p : Fin m × Fin (n - r) =>
      e.symm (algebraMap (MvPolynomial (KSVar k n r) Fq) _ (ksPoly M hrn p.1 p.2))
  have hmap_ext :
      ((ksIdeal M hrn).map
        (algebraMap (MvPolynomial (KSVar k n r) Fq)
          (Localization.Away (ksIncl Fq k n r Δ)))).map e.symm.toRingHom =
      Ideal.span S_ext := by
    change Ideal.map e.symm.toRingHom
        (Ideal.map (algebraMap _ _) (Ideal.span (Set.range fun p : Fin m × Fin (n - r) =>
          ksPoly M hrn p.1 p.2))) = _
    rw [Ideal.map_map, Ideal.map_span]
    congr 1
    ext x
    simp [S_ext]
  have hf_eq (i : Fin m) (j : Fin (n - r)) :
      e.symm (algebraMap (MvPolynomial (KSVar k n r) Fq) _ (ksPoly M hrn i j)) =
        MvPolynomial.C (M_Δ i (Fin.castLE (Nat.sub_le n r) j)) +
          ∑ l : Fin r, MvPolynomial.C (M_Δ i (γ₀ l)) * MvPolynomial.X (l, j) := by
    rw [ksPoly_eq, map_add, map_add, map_sum, map_sum,
      ksLocalizationRingEquiv_symm_algebraMap_ksIncl]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, ksLocalizationRingEquiv_symm_algebraMap_ksIncl,
      ksLocalizationRingEquiv_symm_algebraMap_X_inr]
    have hγl : γ₀ l = ⟨n - r + l.val, by omega⟩ := ofFinEmbEquiv_symm_topBlockT₀ hrn l
    simp [M_Δ, γ₀, hγl, locR, R_Δ]
  let u : Fin r × Fin (n - r) → R_Δ := fun p => -(invΔ * (A.adjugate * B) p.1 p.2)
  have hu : ∀ t : Fin r × Fin (n - r),
      MvPolynomial.X t - MvPolynomial.C (u t) ∈ Ideal.span S_ext := by
    rintro ⟨i, j⟩
    have hsum_mem :
        (∑ a : Fin r, MvPolynomial.C (invΔ * A.adjugate i a) *
          e.symm (algebraMap (MvPolynomial (KSVar k n r) Fq) _
            (ksPoly M hrn (ρ a) j))) ∈ Ideal.span S_ext :=
      Ideal.sum_mem _ fun a _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(ρ a, j), rfl⟩)
    have hsum_eq :
        (∑ a : Fin r, MvPolynomial.C (invΔ * A.adjugate i a) *
          e.symm (algebraMap (MvPolynomial (KSVar k n r) Fq) _
            (ksPoly M hrn (ρ a) j))) =
          MvPolynomial.X (i, j) - MvPolynomial.C (u (i, j)) := by
      simp_rw [hf_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← MvPolynomial.C_mul]
      rw [Finset.sum_comm]
      have hX :
          (∑ l : Fin r, ∑ a : Fin r,
            MvPolynomial.C (invΔ * A.adjugate i a * M_Δ (ρ a) (γ₀ l)) *
              MvPolynomial.X (l, j)) = MvPolynomial.X (i, j) := by
        have hterm (l : Fin r) :
            (∑ a : Fin r,
              MvPolynomial.C (invΔ * A.adjugate i a * M_Δ (ρ a) (γ₀ l)) *
                MvPolynomial.X (l, j)) =
              (if i = l then 1 else 0) * MvPolynomial.X (l, j) := by
          rw [← Finset.sum_mul, ← map_sum]
          congr 1
          have hmulA : (∑ a : Fin r, invΔ * A.adjugate i a * M_Δ (ρ a) (γ₀ l)) =
              invΔ * (A.adjugate * A) i l := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [A, mul_assoc]
          rw [hmulA, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs
          · simp [mul_one, hinv]
          · simp
        simp_rw [hterm]
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [hl.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hC :
          (∑ a : Fin r,
            MvPolynomial.C (σ := Fin r × Fin (n - r)) (invΔ * A.adjugate i a * B a j)) =
            -MvPolynomial.C (u (i, j)) := by
        rw [← map_sum, ← map_neg]
        congr 1
        simp only [u, neg_neg, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
      have hC' :
          (∑ a : Fin r,
            MvPolynomial.C (invΔ * A.adjugate i a * M_Δ (ρ a) (Fin.castLE (Nat.sub_le n r) j))) =
            -MvPolynomial.C (u (i, j)) := hC
      simp_rw [← mul_assoc, ← MvPolynomial.C_mul]
      rw [hC', hX, add_comm, ← sub_eq_add_neg]
    rwa [← hsum_eq]
  rw [comap_awayMap_eq_comap_C_map_symm, hmap_ext,
    comap_C_eq_span_eval_of_X_sub_C_mem S_ext u hu, Ideal.span_le]
  rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
  have hev :
      MvPolynomial.eval u
          (e.symm (algebraMap (MvPolynomial (KSVar k n r) Fq) _ (ksPoly M hrn i j))) =
        invΔ * (A.det * (M_Δ i (Fin.castLE (Nat.sub_le n r) j) -
          ∑ l : Fin r, M_Δ i (γ₀ l) * (invΔ * (A.adjugate * B) l j))) := by
    rw [hf_eq]
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, u]
    have hterm :
        (M_Δ i (Fin.castLE (Nat.sub_le n r) j) +
          ∑ l : Fin r, M_Δ i (γ₀ l) * -(invΔ * (A.adjugate * B) l j)) =
          M_Δ i (Fin.castLE (Nat.sub_le n r) j) -
            ∑ l : Fin r, M_Δ i (γ₀ l) * (invΔ * (A.adjugate * B) l j) := by
      simp [mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [hterm, ← mul_assoc, hinv, one_mul]
  have hclear :
      A.det * (M_Δ i (Fin.castLE (Nat.sub_le n r) j) -
        ∑ l : Fin r, M_Δ i (γ₀ l) * (invΔ * (A.adjugate * B) l j)) =
      (M_Δ.submatrix (Fin.cons i ρ) (Fin.cons (Fin.castLE (Nat.sub_le n r) j) γ₀)).det := by
    have hmul_sum :
        A.det * ∑ l : Fin r, M_Δ i (γ₀ l) * (invΔ * (A.adjugate * B) l j) =
          ∑ l : Fin r, M_Δ i (γ₀ l) * (A.adjugate * B) l j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      calc A.det * (M_Δ i (γ₀ l) * (invΔ * (A.adjugate * B) l j))
          = M_Δ i (γ₀ l) * ((invΔ * A.det) * (A.adjugate * B) l j) := by ring
        _ = M_Δ i (γ₀ l) * (A.adjugate * B) l j := by rw [hinv, one_mul]
    rw [mul_sub, hmul_sum, mul_comm A.det]
    exact submatrix_det_mul_sub_sum_adjugate_eq_bordered hrn M_Δ T₁ i j
  rw [hev, hclear]
  have hminor :
      (M_Δ.submatrix (Fin.cons i ρ) (Fin.cons (Fin.castLE (Nat.sub_le n r) j) γ₀)).det =
        locR (((mxMatrix M).submatrix (Fin.cons i ρ)
          (Fin.cons (Fin.castLE (Nat.sub_le n r) j) γ₀)).det) := by
    rw [RingHom.map_det]
    congr 1
  rw [hminor]
  exact Ideal.mul_mem_left _ _
    (Ideal.mem_map_of_mem locR (det_submatrix_mem_minorsIdeal M r _ _))

end LocalizedEquality

/-! ### 4. Counterexample when `Δ` does not have terminal column block `T₀` -/

section NonTerminalCounterexample

/-- First matrix `M₁` in the counterexample (`m = 2, n = 4, r = 1`). -/
def exM₁ {Fq : Type*} [Zero Fq] [One Fq] : Matrix (Fin 2) (Fin 4) Fq :=
  Matrix.of ![![1, 0, 1, 0], ![0, 0, 0, 0]]

/-- Second matrix `M₂` in the counterexample (`m = 2, n = 4, r = 1`). -/
def exM₂ {Fq : Type*} [Zero Fq] [One Fq] : Matrix (Fin 2) (Fin 4) Fq :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, 0]]

/-- Third matrix `M₃` in the counterexample (`m = 2, n = 4, r = 1`). -/
def exM₃ {Fq : Type*} [Zero Fq] [One Fq] : Matrix (Fin 2) (Fin 4) Fq :=
  Matrix.of ![![0, 0, 0, 0], ![1, 0, 0, 1]]

/-- Matrix triple `exM = ![exM₁, exM₂, exM₃]` for the counterexample (`m = 2, n = 4, r = 1`). -/
def exM {Fq : Type*} [Zero Fq] [One Fq] : Fin 3 → Matrix (Fin 2) (Fin 4) Fq :=
  ![exM₁, exM₂, exM₃]

theorem mxMatrix_exM {Fq : Type*} [CommRing Fq] :
    mxMatrix (exM (Fq := Fq)) =
      Matrix.of
        ![![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0, 0],
          ![MvPolynomial.X 2, 0, 0, MvPolynomial.X 2]] := by
  ext i j
  rw [mxMatrix_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [exM, exM₁, exM₂, exM₃]

private lemma exM_row0_mul_row1_mem {Fq : Type*} [CommRing Fq] (c₀ c₁ : Fin 4) :
    mxMatrix (exM (Fq := Fq)) 0 c₀ * mxMatrix (exM (Fq := Fq)) 1 c₁ ∈
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 2} := by
  have h0 : mxMatrix (exM (Fq := Fq)) 0 c₀ = 0 ∨
      mxMatrix (exM (Fq := Fq)) 0 c₀ = MvPolynomial.X 0 ∨
      mxMatrix (exM (Fq := Fq)) 0 c₀ = MvPolynomial.X 1 := by
    rw [mxMatrix_exM]
    fin_cases c₀ <;> simp
  have h1 : mxMatrix (exM (Fq := Fq)) 1 c₁ = 0 ∨
      mxMatrix (exM (Fq := Fq)) 1 c₁ = MvPolynomial.X 2 := by
    rw [mxMatrix_exM]
    fin_cases c₁ <;> simp
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1]
  · simp
  · simp
  · simp
  · exact Ideal.subset_span (by simp)
  · simp
  · exact Ideal.subset_span (by simp)

private lemma exM_det_fin_two_mem {Fq : Type*} [CommRing Fq] (r₀ r₁ : Fin 2) (c₀ c₁ : Fin 4) :
    mxMatrix (exM (Fq := Fq)) r₀ c₀ * mxMatrix (exM (Fq := Fq)) r₁ c₁ -
        mxMatrix (exM (Fq := Fq)) r₀ c₁ * mxMatrix (exM (Fq := Fq)) r₁ c₀ ∈
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 2} := by
  have h10 : mxMatrix (exM (Fq := Fq)) 1 c₀ * mxMatrix (exM (Fq := Fq)) 0 c₁ -
      mxMatrix (exM (Fq := Fq)) 1 c₁ * mxMatrix (exM (Fq := Fq)) 0 c₀ ∈
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 2} := by
    rw [mul_comm (mxMatrix _ 1 c₀), mul_comm (mxMatrix _ 1 c₁)]
    exact Ideal.sub_mem _ (exM_row0_mul_row1_mem c₁ c₀) (exM_row0_mul_row1_mem c₀ c₁)
  fin_cases r₀ <;> fin_cases r₁
  · simp [mul_comm]
  · exact Ideal.sub_mem _ (exM_row0_mul_row1_mem c₀ c₁) (exM_row0_mul_row1_mem c₁ c₀)
  · exact h10
  · simp [mul_comm]

/-- For the counterexample instance `exM`, `I_minors = ⟨x₁ x₃, x₂ x₃⟩`. -/
theorem exMinorsIdeal {Fq : Type*} [CommRing Fq] :
    minorsIdeal (exM (Fq := Fq)) 1 =
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 2} := by
  change minorsIdealOfRank (mxMatrix (exM (Fq := Fq))) 2 = _
  rw [minorsIdealOfRank_def]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨⟨T₁, T₂⟩, rfl⟩
    change submatrixMinor (mxMatrix (exM (Fq := Fq))) T₁ T₂ ∈
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 2}
    rw [submatrixMinor_def, Matrix.det_fin_two]
    exact exM_det_fin_two_mem _ _ _ _
  · rintro p (rfl | rfl)
    · have h03 :
          ((mxMatrix (exM (Fq := Fq))).submatrix id ![0, 3]).det =
            MvPolynomial.X 0 * MvPolynomial.X 2 := by
        rw [Matrix.det_fin_two, mxMatrix_exM]
        simp
      rw [← h03]
      exact det_submatrix_mem_minorsIdeal (exM (Fq := Fq)) 1 id ![0, 3]
    · have h13 :
          ((mxMatrix (exM (Fq := Fq))).submatrix id ![1, 3]).det =
            MvPolynomial.X 1 * MvPolynomial.X 2 := by
        rw [Matrix.det_fin_two, mxMatrix_exM]
        simp
      rw [← h13]
      exact det_submatrix_mem_minorsIdeal (exM (Fq := Fq)) 1 id ![1, 3]

/-- For the counterexample instance `exM`,
`I_KS = ⟨x₁, x₂, x₃ + x₃ y_{1,1}, x₃ y_{1,2}, x₃ y_{1,3}⟩`. -/
theorem exKSIdeal {Fq : Type*} [CommRing Fq] :
    ksIdeal (exM (Fq := Fq)) (by decide : 1 ≤ 4) =
      Ideal.span {MvPolynomial.X (Sum.inl 0), MvPolynomial.X (Sum.inl 1),
        MvPolynomial.X (Sum.inl 2) +
          MvPolynomial.X (Sum.inl 2) * MvPolynomial.X (Sum.inr (0, 0)),
        MvPolynomial.X (Sum.inl 2) * MvPolynomial.X (Sum.inr (0, 1)),
        MvPolynomial.X (Sum.inl 2) * MvPolynomial.X (Sum.inr (0, 2))} := by
  change Ideal.span _ = _
  congr 1
  ext p
  simp only [Set.mem_range, Prod.exists, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, rfl⟩
    rw [ksPoly_eq, mxMatrix_exM]
    fin_cases i <;> fin_cases j <;> simp [ksIncl_X]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨0, 0, ?_⟩; rw [ksPoly_eq, mxMatrix_exM]; simp [ksIncl_X]
    · refine ⟨0, 1, ?_⟩; rw [ksPoly_eq, mxMatrix_exM]; simp [ksIncl_X]
    · refine ⟨1, 0, ?_⟩; rw [ksPoly_eq, mxMatrix_exM]; simp [ksIncl_X]
    · refine ⟨1, 1, ?_⟩; rw [ksPoly_eq, mxMatrix_exM]; simp [ksIncl_X]
    · refine ⟨1, 2, ?_⟩; rw [ksPoly_eq, mxMatrix_exM]; simp [ksIncl_X]

/-- The `(2, 4)` entry `x₃` of `M_x` in `exM` is the `1`-minor with row `{1}` and terminal column
block `T₀ = {3}`. -/
theorem exΔ₁_eq_submatrixMinor {Fq : Type*} [CommRing Fq] :
    (MvPolynomial.X 2 : MvPolynomial (Fin 3) Fq) =
      submatrixMinor (mxMatrix (exM (Fq := Fq)))
        ⟨{1}, Set.powersetCard.mem_iff.mpr (by decide)⟩ (topBlockT₀ 4 1 (by decide)) ∧
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) Fq) = mxMatrix (exM (Fq := Fq)) 1 3 := by
  have hrow : Set.powersetCard.ofFinEmbEquiv.symm
      (⟨{1}, Set.powersetCard.mem_iff.mpr (by decide)⟩ : Set.powersetCard (Fin 2) 1) 0 = 1 := by
    have hmem : Set.powersetCard.ofFinEmbEquiv.symm
        (⟨{1}, Set.powersetCard.mem_iff.mpr (by decide)⟩ : Set.powersetCard (Fin 2) 1) 0 ∈
        ({1} : Finset (Fin 2)) := by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      exact Finset.orderEmbOfFin_mem {1} (by decide) 0
    simpa using hmem
  constructor
  · rw [submatrixMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply, hrow,
      ofFinEmbEquiv_symm_topBlockT₀, mxMatrix_exM]
    simp
  · rw [mxMatrix_exM]
    simp

/-- Localizing `exM` at `Δ₁ = x₃` (column `3 ∈ T₀`) gives
`(I_minors)_{x₃} = (I_KS)_{x₃} ∩ R_{x₃}`. -/
theorem exMinorsIdeal_localization_topBlock_eq_comap {Fq : Type*} [CommRing Fq] :
    let Δ₁ : MvPolynomial (Fin 3) Fq := MvPolynomial.X 2
    (minorsIdeal (exM (Fq := Fq)) 1).map
        (algebraMap (MvPolynomial (Fin 3) Fq) (Localization.Away Δ₁)) =
      ((ksIdeal (exM (Fq := Fq)) (by decide : 1 ≤ 4)).map
        (algebraMap (MvPolynomial (KSVar 3 4 1) Fq)
          (Localization.Away (ksIncl Fq 3 4 1 Δ₁)))).comap
        (Localization.awayMap (ksIncl Fq 3 4 1).toRingHom Δ₁) := by
  intro Δ₁
  have hΔ : Δ₁ = submatrixMinor (mxMatrix (exM (Fq := Fq)))
      ⟨{1}, Set.powersetCard.mem_iff.mpr (by decide)⟩ (topBlockT₀ 4 1 (by decide)) :=
    exΔ₁_eq_submatrixMinor.1
  rw [hΔ]
  exact map_localizationAway_minorsIdeal_eq_comap_ksIdeal (exM (Fq := Fq)) (by decide : 1 ≤ 4)
    ⟨{1}, Set.powersetCard.mem_iff.mpr (by decide)⟩

/-- Localizing `exM` at `Δ₁ = x₃` yields `(I_minors)_{x₃} = ⟨x₁, x₂⟩_{x₃}`. -/
theorem exMinorsIdeal_localization_topBlock_eq_span {Fq : Type*} [CommRing Fq] :
    let Δ₁ : MvPolynomial (Fin 3) Fq := MvPolynomial.X 2
    (minorsIdeal (exM (Fq := Fq)) 1).map
        (algebraMap (MvPolynomial (Fin 3) Fq) (Localization.Away Δ₁)) =
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}).map
        (algebraMap (MvPolynomial (Fin 3) Fq) (Localization.Away Δ₁)) := by
  intro Δ₁
  let locR := algebraMap (MvPolynomial (Fin 3) Fq) (Localization.Away Δ₁)
  rw [exMinorsIdeal, Ideal.map_span, Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨p, rfl | rfl, rfl⟩
    · rw [map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨MvPolynomial.X 0, by simp, rfl⟩)
    · rw [map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨MvPolynomial.X 1, by simp, rfl⟩)
  · rintro _ ⟨p, rfl | rfl, rfl⟩
    · have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Δ₁) Δ₁
      have hmem : locR (MvPolynomial.X 0 * Δ₁) ∈
          Ideal.span (locR '' {MvPolynomial.X 0 * Δ₁, MvPolynomial.X 1 * Δ₁}) :=
        Ideal.subset_span ⟨MvPolynomial.X 0 * Δ₁, by simp, rfl⟩
      rw [map_mul] at hmem
      exact (Ideal.mul_unit_mem_iff_mem _ hu).mp hmem
    · have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Δ₁) Δ₁
      have hmem : locR (MvPolynomial.X 1 * Δ₁) ∈
          Ideal.span (locR '' {MvPolynomial.X 0 * Δ₁, MvPolynomial.X 1 * Δ₁}) :=
        Ideal.subset_span ⟨MvPolynomial.X 1 * Δ₁, by simp, rfl⟩
      rw [map_mul] at hmem
      exact (Ideal.mul_unit_mem_iff_mem _ hu).mp hmem

/-- Localizing `exM` at `Δ₂ = (M_x)_{0,2} = x₁` (column `2 ∉ T₀`) makes
`(I_KS)_{x₁} ∩ R_{x₁} = R_{x₁}`. -/
theorem exKSIdeal_localization_nonTopBlock_eq_top {Fq : Type*} [CommRing Fq] :
    let Δ₂ : MvPolynomial (Fin 3) Fq := MvPolynomial.X 0
    ((ksIdeal (exM (Fq := Fq)) (by decide : 1 ≤ 4)).map
      (algebraMap (MvPolynomial (KSVar 3 4 1) Fq)
        (Localization.Away (ksIncl Fq 3 4 1 Δ₂)))).comap
      (Localization.awayMap (ksIncl Fq 3 4 1).toRingHom Δ₂) = ⊤ := by
  intro Δ₂
  have hmemKS : ksIncl Fq 3 4 1 Δ₂ ∈ ksIdeal (exM (Fq := Fq)) (by decide : 1 ≤ 4) := by
    rw [exKSIdeal]
    exact Ideal.subset_span (by simp [Δ₂, ksIncl_X])
  have htop :
      (ksIdeal (exM (Fq := Fq)) (by decide : 1 ≤ 4)).map
        (algebraMap (MvPolynomial (KSVar 3 4 1) Fq)
          (Localization.Away (ksIncl Fq 3 4 1 Δ₂))) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmemKS)
      (IsLocalization.Away.algebraMap_isUnit (ksIncl Fq 3 4 1 Δ₂))
  rw [htop, Ideal.comap_top]

/-- Localizing `exM` at `Δ₂ = x₁` leaves `(I_minors)_{x₁}` a proper ideal when `Fq` is
nontrivial. -/
theorem exMinorsIdeal_localization_nonTopBlock_ne_top {Fq : Type*} [CommRing Fq] [Nontrivial Fq] :
    let Δ₂ : MvPolynomial (Fin 3) Fq := MvPolynomial.X 0
    (minorsIdeal (exM (Fq := Fq)) 1).map
      (algebraMap (MvPolynomial (Fin 3) Fq) (Localization.Away Δ₂)) ≠ ⊤ := by
  intro Δ₂ htop
  let ev : MvPolynomial (Fin 3) Fq →+* Fq := MvPolynomial.eval ![1, 0, 0]
  have hev_unit : IsUnit (ev Δ₂) := by
    simp [ev, Δ₂]
  let φ : Localization.Away Δ₂ →+* Fq := IsLocalization.Away.lift Δ₂ hev_unit
  have h1 : (1 : Fq) ∈ Ideal.map φ
      ((minorsIdeal (exM (Fq := Fq)) 1).map
        (algebraMap (MvPolynomial (Fin 3) Fq) (Localization.Away Δ₂))) := by
    rw [htop, Ideal.map_top]
    trivial
  have hcomp : φ.comp (algebraMap (MvPolynomial (Fin 3) Fq) (Localization.Away Δ₂)) = ev :=
    IsLocalization.Away.lift_comp _ _
  rw [Ideal.map_map, hcomp, exMinorsIdeal, Ideal.map_span] at h1
  have hbot :
      Ideal.span (ev '' {MvPolynomial.X 0 * MvPolynomial.X 2,
        MvPolynomial.X 1 * MvPolynomial.X 2}) = ⊥ := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨p, rfl | rfl, rfl⟩ <;> simp [ev]
  rw [hbot, Ideal.mem_bot] at h1
  exact one_ne_zero h1

/-- Strict inclusion `(I_minors)_{x₁} < (I_KS)_{x₁} ∩ R_{x₁} = R_{x₁}` when localizing `exM` at
`Δ₂ = (M_x)_{0,2} = x₁` (whose column index `2` is not in `T₀ = {3}`). -/
theorem exMinorsIdeal_localization_nonTopBlock_lt {Fq : Type*} [CommRing Fq] [Nontrivial Fq] :
    let Δ₂ : MvPolynomial (Fin 3) Fq := MvPolynomial.X 0
    Δ₂ = mxMatrix (exM (Fq := Fq)) 0 2 ∧
      Δ₂ ≠ 0 ∧
      (minorsIdeal (exM (Fq := Fq)) 1).map
          (algebraMap (MvPolynomial (Fin 3) Fq) (Localization.Away Δ₂)) <
        ((ksIdeal (exM (Fq := Fq)) (by decide : 1 ≤ 4)).map
          (algebraMap (MvPolynomial (KSVar 3 4 1) Fq)
            (Localization.Away (ksIncl Fq 3 4 1 Δ₂)))).comap
          (Localization.awayMap (ksIncl Fq 3 4 1).toRingHom Δ₂) := by
  intro Δ₂
  refine ⟨by rw [mxMatrix_exM]; simp [Δ₂], MvPolynomial.X_ne_zero 0, ?_⟩
  rw [exKSIdeal_localization_nonTopBlock_eq_top]
  exact lt_top_iff_ne_top.mpr exMinorsIdeal_localization_nonTopBlock_ne_top

end NonTerminalCounterexample

end Papers.arxiv_2609_07223
