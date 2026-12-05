module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Guodong Zhou, "A Symmetric
   Counterexample to the Snashall--Solberg Conjecture", arXiv:2608.17706,
   https://arxiv.org/abs/2608.17706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17706.BarDualOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Dualized Koszul-to-Bar Comparison Map and Hochschild-to-Koszul Projection

This module constructs the dualized right-linear map `psiDual` from `(n + 1)`-cochains of
`XuSnashallAlgebra K` to right-linear maps `KoszulChain K n →ₗ[K] XuSnashallAlgebra K`, proves
that `psiDual` intertwines left precomposition, left post-multiplication, and
`dBarDual`/`koszulDiff`, and defines the cochain projection `hochschildToKoszul`.

## Main definitions

* `Papers.arxiv_2608_17706.psiDual`: dualized right-linear Koszul-to-bar evaluation map.
* `Papers.arxiv_2608_17706.hochschildToKoszul`: cochain projection from `HochschildCochain`
  to `KoszulCochain`.

## Main results

* `Papers.arxiv_2608_17706.psiDual_smul_right`,
  `Papers.arxiv_2608_17706.psiDual_leftPrecomp`,
  `Papers.arxiv_2608_17706.psiDual_postMulLeft`,
  `Papers.arxiv_2608_17706.psiDual_dBarDual`: compatibility of `psiDual` with bimodule actions
  and differentials.
* `Papers.arxiv_2608_17706.koszulCochainEval_hochschildToKoszul`: identification of
  `koszulCochainEval` on `hochschildToKoszul K n f` with `psiDual K n (bimodToRight K n f)`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Supports `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
by constructing the cochain projection inverse up to homotopy to `koszulToHochschild`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open MulOpposite RingTheory

/-! ### 1. Right-`A`-linear Koszul-to-bar dual map `psiDual` -/

private theorem koszulChain_zero_rightHom_ext {K : Type*} [CommRing K]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (XuSnashallAlgebra K)ᵐᵒᵖ M]
    {φ ψ : KoszulChain K 0 →ₗ[K] M}
    (hφR : ∀ (y : XuSnashallAlgebra K) z, φ (op y • z) = op y • φ z)
    (hψR : ∀ (y : XuSnashallAlgebra K) z, ψ (op y • z) = op y • ψ z)
    (h1 : ∀ idx : KoszulLeftBasis .one,
      φ (leftBasisVal K .one idx • koszulGen0₁ K) =
        ψ (leftBasisVal K .one idx • koszulGen0₁ K))
    (h2 : ∀ idx : KoszulLeftBasis .two,
      φ (leftBasisVal K .two idx • koszulGen0₂ K) =
        ψ (leftBasisVal K .two idx • koszulGen0₂ K)) : φ = ψ := by
  ext z
  rw [koszulChain_zero_eq_sum z]
  simp only [map_add, map_sum, ← op_smul_left_smul, hφR, hψR, h1, h2]

private theorem koszulChain_succ_rightHom_ext {K : Type*} [CommRing K]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (XuSnashallAlgebra K)ᵐᵒᵖ M]
    {n : ℕ} {φ ψ : KoszulChain K (n + 1) →ₗ[K] M}
    (hφR : ∀ (y : XuSnashallAlgebra K) z, φ (op y • z) = op y • φ z)
    (hψR : ∀ (y : XuSnashallAlgebra K) z, ψ (op y • z) = op y • ψ z)
    (hG : ∀ (q : Fin (n + 2)) (idx : KoszulLeftBasis .one),
      φ (leftBasisVal K .one idx • koszulGenG K (n + 1) q) =
        ψ (leftBasisVal K .one idx • koszulGenG K (n + 1) q))
    (hK : ∀ idx : KoszulLeftBasis .one,
      φ (leftBasisVal K .one idx • koszulGenK K (n + 1)) =
        ψ (leftBasisVal K .one idx • koszulGenK K (n + 1))) : φ = ψ := by
  ext z
  rw [koszulChain_succ_eq_sum n z]
  simp only [map_add, map_sum, ← op_smul_left_smul, hφR, hψR, hG, hK]

private noncomputable def psiDualLinear (K : Type*) [CommRing K] :
    (n : ℕ) → HochschildCochain K (XuSnashallAlgebra K) (n + 1) →
      (KoszulChain K n →ₗ[K] XuSnashallAlgebra K)
  | 0, α =>
    { toFun := fun x ↦
        liftRight K .one .one
          (fun idx ↦ α (fun _ ↦ leftBasisVal K .one idx) * XuSnashallAlgebra.e₁) x.rep.1 +
        liftRight K .two .two
          (fun idx ↦ α (fun _ ↦ leftBasisVal K .two idx) * XuSnashallAlgebra.e₂) x.rep.2
      map_add' := fun x y ↦ by
        simp only [KoszulChain.rep_zero_add, Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun c x ↦ by
        simp only [KoszulChain.rep_zero_smul_K, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add,
          RingHom.id_apply] }
  | n + 1, α =>
    { toFun := fun x ↦
        (∑ q : Fin (n + 2), liftRight K .one .one
          (fun idx ↦ psiDualLinear K n (curryHead K n (leftBasisVal K .one idx) α)
            (koszulDiff K n (koszulGenG K (n + 1) q))) (x.rep.1 q)) +
        liftRight K .one .two
          (fun idx ↦ psiDualLinear K n (curryHead K n (leftBasisVal K .one idx) α)
            (koszulDiff K n (koszulGenK K (n + 1)))) x.rep.2
      map_add' := fun x y ↦ by
        simp only [KoszulChain.rep_succ_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun c x ↦ by
        simp only [KoszulChain.rep_succ_smul_K, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          map_smul, Finset.smul_sum, smul_add, RingHom.id_apply] }

private theorem psiDualLinear_add {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (α β : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
      (x : KoszulChain K n),
      psiDualLinear K n (α + β) x = psiDualLinear K n α x + psiDualLinear K n β x
  | 0, α, β, x => by
    simp only [psiDualLinear, LinearMap.coe_mk, AddHom.coe_mk, liftRight_apply,
      HochschildCochain.add_apply, add_mul, op_smul_eq_mul, Finset.sum_add_distrib]
    abel
  | n + 1, α, β, x => by
    simp only [psiDualLinear, LinearMap.coe_mk, AddHom.coe_mk, liftRight_apply, map_add,
      psiDualLinear_add n, op_smul_eq_mul, add_mul, Finset.sum_add_distrib]
    abel

private theorem psiDualLinear_smul {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (c : K) (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
      (x : KoszulChain K n),
      psiDualLinear K n (c • α) x = c • psiDualLinear K n α x
  | 0, c, α, x => by
    simp only [psiDualLinear, LinearMap.coe_mk, AddHom.coe_mk, liftRight_apply,
      HochschildCochain.smul_apply, smul_mul_assoc, op_smul_eq_mul, Finset.smul_sum, smul_add]
  | n + 1, c, α, x => by
    simp only [psiDualLinear, LinearMap.coe_mk, AddHom.coe_mk, liftRight_apply, map_smul,
      psiDualLinear_smul n, smul_mul_assoc, op_smul_eq_mul, Finset.smul_sum, smul_add]

/-- Dualized evaluation of `(n + 1)`-cochains along the bar comparison map `Pₙ → Bₙ`. -/
noncomputable def psiDual (K : Type*) [CommRing K] (n : ℕ) :
    HochschildCochain K (XuSnashallAlgebra K) (n + 1) →ₗ[K]
      (KoszulChain K n →ₗ[K] XuSnashallAlgebra K) where
  toFun := psiDualLinear K n
  map_add' α β := LinearMap.ext (psiDualLinear_add n α β)
  map_smul' c α := LinearMap.ext (psiDualLinear_smul n c α)

private theorem psiDual_zero_apply {K : Type*} [CommRing K]
    (α : HochschildCochain K (XuSnashallAlgebra K) 1) (x : KoszulChain K 0) :
    psiDual K 0 α x =
      liftRight K .one .one
        (fun idx ↦ α (fun _ ↦ leftBasisVal K .one idx) * XuSnashallAlgebra.e₁) x.rep.1 +
      liftRight K .two .two
        (fun idx ↦ α (fun _ ↦ leftBasisVal K .two idx) * XuSnashallAlgebra.e₂) x.rep.2 := by
  rfl

private theorem psiDual_succ_apply {K : Type*} [CommRing K] {n : ℕ}
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2)) (x : KoszulChain K (n + 1)) :
    psiDual K (n + 1) α x =
      (∑ q : Fin (n + 2), liftRight K .one .one
        (fun idx ↦ psiDual K n (curryHead K n (leftBasisVal K .one idx) α)
          (koszulDiff K n (koszulGenG K (n + 1) q))) (x.rep.1 q)) +
      liftRight K .one .two
        (fun idx ↦ psiDual K n (curryHead K n (leftBasisVal K .one idx) α)
          (koszulDiff K n (koszulGenK K (n + 1)))) x.rep.2 := by
  rfl

/-- Right `XuSnashallAlgebra K`-linearity of `psiDual`. -/
theorem psiDual_smul_right {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
      (y : XuSnashallAlgebra K) (x : KoszulChain K n),
      psiDual K n α (op y • x) = psiDual K n α x * y
  | 0, α, y, x => by
    simp only [psiDual_zero_apply, KoszulChain.rep_zero_op_smul, Prod.smul_fst, Prod.smul_snd,
      liftRight_smul_right, op_smul_eq_mul, add_mul]
  | n + 1, α, y, x => by
    simp only [psiDual_succ_apply, KoszulChain.rep_succ_op_smul, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, liftRight_smul_right, op_smul_eq_mul, add_mul, Finset.sum_mul]

private theorem psiDual_zero_leftBasis_gen0₁ {K : Type*} [CommRing K]
    (α : HochschildCochain K (XuSnashallAlgebra K) 1) (idx : KoszulLeftBasis .one) :
    psiDual K 0 α (leftBasisVal K .one idx • koszulGen0₁ K) =
      α (fun _ ↦ leftBasisVal K .one idx) * XuSnashallAlgebra.e₁ := by
  rw [psiDual_zero_apply, KoszulChain.rep_zero_smul, koszulGen0₁_rep, Prod.smul_fst, Prod.smul_snd,
    smul_zero, map_zero, add_zero]
  exact liftRight_leftBasisVal_smul_bimodGen K .one .one _ idx (by simp [mul_assoc])

private theorem psiDual_zero_leftBasis_gen0₂ {K : Type*} [CommRing K]
    (α : HochschildCochain K (XuSnashallAlgebra K) 1) (idx : KoszulLeftBasis .two) :
    psiDual K 0 α (leftBasisVal K .two idx • koszulGen0₂ K) =
      α (fun _ ↦ leftBasisVal K .two idx) * XuSnashallAlgebra.e₂ := by
  rw [psiDual_zero_apply, KoszulChain.rep_zero_smul, koszulGen0₂_rep, Prod.smul_fst, Prod.smul_snd,
    smul_zero, map_zero, zero_add]
  exact liftRight_leftBasisVal_smul_bimodGen K .two .two _ idx (by simp [mul_assoc])

private theorem psiDual_succ_leftBasis_genG {K : Type*} [CommRing K] (n : ℕ)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2)) (q : Fin (n + 2))
    (idx : KoszulLeftBasis .one) :
    psiDual K (n + 1) α (leftBasisVal K .one idx • koszulGenG K (n + 1) q) =
      psiDual K n (curryHead K n (leftBasisVal K .one idx) α)
        (koszulDiff K n (koszulGenG K (n + 1) q)) := by
  rw [psiDual_succ_apply, Finset.sum_eq_single q]
  · simp only [KoszulChain.rep_succ_smul, koszulGenG_succ_rep, Prod.smul_fst, Pi.smul_apply,
      ↓reduceIte, Prod.smul_snd, smul_zero, map_zero, add_zero]
    refine liftRight_leftBasisVal_smul_bimodGen K .one .one _ idx ?_
    rw [op_smul_eq_mul, ← psiDual_smul_right, ← koszulDiff_smul_right, vertexIdemp_one,
      op_e₁_smul_koszulGenG]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem psiDual_succ_leftBasis_genK {K : Type*} [CommRing K] (n : ℕ)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2)) (idx : KoszulLeftBasis .one) :
    psiDual K (n + 1) α (leftBasisVal K .one idx • koszulGenK K (n + 1)) =
      psiDual K n (curryHead K n (leftBasisVal K .one idx) α)
        (koszulDiff K n (koszulGenK K (n + 1))) := by
  rw [psiDual_succ_apply]
  simp only [KoszulChain.rep_succ_smul, koszulGenK_succ_rep, Prod.smul_fst, Pi.zero_apply,
    smul_zero, map_zero, Finset.sum_const_zero, zero_add, Prod.smul_snd]
  refine liftRight_leftBasisVal_smul_bimodGen K .one .two _ idx ?_
  rw [op_smul_eq_mul, ← psiDual_smul_right, ← koszulDiff_smul_right, vertexIdemp_two,
    op_e₂_smul_koszulGenK]

private theorem smul_eq_sum_leftBasis {K : Type*} [CommRing K] {n : ℕ}
    (v : XuSnashallVertex) {x : KoszulChain K n} (hx : vertexIdemp K v • x = x)
    (l : XuSnashallAlgebra K) :
    l • x = ∑ idx : KoszulLeftBasis v,
      leftBasisCoord K v idx l • (leftBasisVal K v idx • x) := by
  conv_lhs => rw [← hx, ← mul_smul, mul_vertexIdemp_eq_sum_leftBasis, Finset.sum_smul]
  refine Finset.sum_congr rfl fun idx _ ↦ smul_assoc _ _ _

/-- Left `A`-action evaluation of `psiDual K 0` on `koszulGen0₁ K`. -/
theorem psiDual_zero_smul_left_gen0₁ {K : Type*} [CommRing K]
    (α : HochschildCochain K (XuSnashallAlgebra K) 1) (l : XuSnashallAlgebra K) :
    psiDual K 0 α (l • koszulGen0₁ K) =
      α (fun _ ↦ l * XuSnashallAlgebra.e₁) * XuSnashallAlgebra.e₁ := by
  have h := smul_eq_sum_leftBasis .one (by rw [vertexIdemp_one]; exact e₁_smul_koszulGen0₁ K) l
  rw [h, map_sum]
  simp only [map_smul, psiDual_zero_leftBasis_gen0₁]
  let g : XuSnashallAlgebra K →ₗ[K] XuSnashallAlgebra K :=
    (HochschildCochain.ofSubsingleton K (XuSnashallAlgebra K)).symm α
  have hsmul : ∀ (c : K) (x : XuSnashallAlgebra K),
      c • (α (fun _ ↦ x) * XuSnashallAlgebra.e₁) =
        α (fun _ ↦ c • x) * XuSnashallAlgebra.e₁ := fun c x ↦ by
    rw [← smul_mul_assoc, ← HochschildCochain.ofSubsingleton_symm_apply K _ α x,
      ← g.map_smul, HochschildCochain.ofSubsingleton_symm_apply]
  have hsum_eval :
      (∑ idx : KoszulLeftBasis .one,
          α (fun _ ↦ leftBasisCoord K .one idx l • leftBasisVal K .one idx)) =
        α (fun _ ↦ ∑ idx : KoszulLeftBasis .one,
          leftBasisCoord K .one idx l • leftBasisVal K .one idx) := by
    simp_rw [← HochschildCochain.ofSubsingleton_symm_apply K (XuSnashallAlgebra K) α]
    exact (map_sum g _ _).symm
  simp_rw [hsmul]
  rw [← Finset.sum_mul, hsum_eval, ← mul_vertexIdemp_eq_sum_leftBasis K .one l, vertexIdemp_one]

/-- Left `A`-action evaluation of `psiDual K 0` on `koszulGen0₂ K`. -/
theorem psiDual_zero_smul_left_gen0₂ {K : Type*} [CommRing K]
    (α : HochschildCochain K (XuSnashallAlgebra K) 1) (l : XuSnashallAlgebra K) :
    psiDual K 0 α (l • koszulGen0₂ K) =
      α (fun _ ↦ l * XuSnashallAlgebra.e₂) * XuSnashallAlgebra.e₂ := by
  have h := smul_eq_sum_leftBasis .two (by rw [vertexIdemp_two]; exact e₂_smul_koszulGen0₂ K) l
  rw [h, map_sum]
  simp only [map_smul, psiDual_zero_leftBasis_gen0₂]
  let g : XuSnashallAlgebra K →ₗ[K] XuSnashallAlgebra K :=
    (HochschildCochain.ofSubsingleton K (XuSnashallAlgebra K)).symm α
  have hsmul : ∀ (c : K) (x : XuSnashallAlgebra K),
      c • (α (fun _ ↦ x) * XuSnashallAlgebra.e₂) =
        α (fun _ ↦ c • x) * XuSnashallAlgebra.e₂ := fun c x ↦ by
    rw [← smul_mul_assoc, ← HochschildCochain.ofSubsingleton_symm_apply K _ α x,
      ← g.map_smul, HochschildCochain.ofSubsingleton_symm_apply]
  have hsum_eval :
      (∑ idx : KoszulLeftBasis .two,
          α (fun _ ↦ leftBasisCoord K .two idx l • leftBasisVal K .two idx)) =
        α (fun _ ↦ ∑ idx : KoszulLeftBasis .two,
          leftBasisCoord K .two idx l • leftBasisVal K .two idx) := by
    simp_rw [← HochschildCochain.ofSubsingleton_symm_apply K (XuSnashallAlgebra K) α]
    exact (map_sum g _ _).symm
  simp_rw [hsmul]
  rw [← Finset.sum_mul, hsum_eval, ← mul_vertexIdemp_eq_sum_leftBasis K .two l, vertexIdemp_two]

private theorem psiDual_succ_smul_left_genG {K : Type*} [CommRing K] (n : ℕ)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2)) (l : XuSnashallAlgebra K)
    (q : Fin (n + 2)) :
    psiDual K (n + 1) α (l • koszulGenG K (n + 1) q) =
      psiDual K n (curryHead K n (l * XuSnashallAlgebra.e₁) α)
        (koszulDiff K n (koszulGenG K (n + 1) q)) := by
  have h := smul_eq_sum_leftBasis .one
    (by rw [vertexIdemp_one]; exact e₁_smul_koszulGenG K (n + 1) q) l
  rw [h, map_sum]
  simp only [map_smul, psiDual_succ_leftBasis_genG]
  have hlin : (∑ idx : KoszulLeftBasis .one,
      leftBasisCoord K .one idx l • curryHead K n (leftBasisVal K .one idx) α) =
      curryHead K n (l * XuSnashallAlgebra.e₁) α := by
    rw [← vertexIdemp_one K, mul_vertexIdemp_eq_sum_leftBasis, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
  rw [← hlin, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply]

private theorem psiDual_succ_smul_left_genK {K : Type*} [CommRing K] (n : ℕ)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2)) (l : XuSnashallAlgebra K) :
    psiDual K (n + 1) α (l • koszulGenK K (n + 1)) =
      psiDual K n (curryHead K n (l * XuSnashallAlgebra.e₁) α)
        (koszulDiff K n (koszulGenK K (n + 1))) := by
  have h := smul_eq_sum_leftBasis .one
    (by rw [vertexIdemp_one]; exact e₁_smul_koszulGenK K (n + 1)) l
  rw [h, map_sum]
  simp only [map_smul, psiDual_succ_leftBasis_genK]
  have hlin : (∑ idx : KoszulLeftBasis .one,
      leftBasisCoord K .one idx l • curryHead K n (leftBasisVal K .one idx) α) =
      curryHead K n (l * XuSnashallAlgebra.e₁) α := by
    rw [← vertexIdemp_one K, mul_vertexIdemp_eq_sum_leftBasis, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
  rw [← hlin, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply]

/-- `psiDual` intertwines `leftPrecomp` with left multiplication on `KoszulChain`. -/
theorem psiDual_leftPrecomp {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (l : XuSnashallAlgebra K)
      (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1)) (x : KoszulChain K n),
      psiDual K n (leftPrecomp K n l α) x = psiDual K n α (l • x)
  | 0, l, α, x => by
    let φ₁ : KoszulChain K 0 →ₗ[K] XuSnashallAlgebra K := psiDual K 0 (leftPrecomp K 0 l α)
    let φ₂ : KoszulChain K 0 →ₗ[K] XuSnashallAlgebra K :=
      { toFun := fun z ↦ psiDual K 0 α (l • z)
        map_add' := fun z₁ z₂ ↦ by simp [smul_add, map_add]
        map_smul' := fun c z ↦ by simp [smul_K_comm_left_chain] }
    suffices h : φ₁ = φ₂ from LinearMap.congr_fun h x
    refine koszulChain_zero_rightHom_ext
      (fun y z ↦ by dsimp [φ₁]; rw [psiDual_smul_right])
      (fun y z ↦ by dsimp [φ₂]; rw [← op_smul_left_smul, psiDual_smul_right])
      (fun idx ↦ by
        dsimp [φ₁, φ₂]
        rw [psiDual_zero_leftBasis_gen0₁, leftPrecomp_apply, ← mul_smul,
          psiDual_zero_smul_left_gen0₁]
        have hup : Function.update (fun _ : Fin 1 ↦ leftBasisVal K .one idx) 0
            (l * leftBasisVal K .one idx) = fun _ ↦ l * leftBasisVal K .one idx := by
          funext k; rw [Fin.eq_zero k, Function.update_self]
        have hr : leftBasisVal K .one idx * XuSnashallAlgebra.e₁ = leftBasisVal K .one idx := by
          simpa [vertexIdemp_one] using leftBasisVal_mul_vertexIdemp K .one idx
        rw [hup, mul_assoc, hr])
      (fun idx ↦ by
        dsimp [φ₁, φ₂]
        rw [psiDual_zero_leftBasis_gen0₂, leftPrecomp_apply, ← mul_smul,
          psiDual_zero_smul_left_gen0₂]
        have hup : Function.update (fun _ : Fin 1 ↦ leftBasisVal K .two idx) 0
            (l * leftBasisVal K .two idx) = fun _ ↦ l * leftBasisVal K .two idx := by
          funext k; rw [Fin.eq_zero k, Function.update_self]
        have hr : leftBasisVal K .two idx * XuSnashallAlgebra.e₂ = leftBasisVal K .two idx := by
          simpa [vertexIdemp_two] using leftBasisVal_mul_vertexIdemp K .two idx
        rw [hup, mul_assoc, hr])
  | n + 1, l, α, x => by
    let φ₁ : KoszulChain K (n + 1) →ₗ[K] XuSnashallAlgebra K :=
      psiDual K (n + 1) (leftPrecomp K (n + 1) l α)
    let φ₂ : KoszulChain K (n + 1) →ₗ[K] XuSnashallAlgebra K :=
      { toFun := fun z ↦ psiDual K (n + 1) α (l • z)
        map_add' := fun z₁ z₂ ↦ by simp [smul_add, map_add]
        map_smul' := fun c z ↦ by simp [smul_K_comm_left_chain] }
    suffices h : φ₁ = φ₂ from LinearMap.congr_fun h x
    refine koszulChain_succ_rightHom_ext
      (fun y z ↦ by dsimp [φ₁]; rw [psiDual_smul_right])
      (fun y z ↦ by dsimp [φ₂]; rw [← op_smul_left_smul, psiDual_smul_right])
      (fun q idx ↦ by
        dsimp [φ₁, φ₂]
        rw [psiDual_succ_leftBasis_genG, curryHead_leftPrecomp, ← mul_smul,
          psiDual_succ_smul_left_genG, mul_assoc]
        have hr : leftBasisVal K .one idx * XuSnashallAlgebra.e₁ = leftBasisVal K .one idx := by
          simpa [vertexIdemp_one] using leftBasisVal_mul_vertexIdemp K .one idx
        rw [hr])
      (fun idx ↦ by
        dsimp [φ₁, φ₂]
        rw [psiDual_succ_leftBasis_genK, curryHead_leftPrecomp, ← mul_smul,
          psiDual_succ_smul_left_genK, mul_assoc]
        have hr : leftBasisVal K .one idx * XuSnashallAlgebra.e₁ = leftBasisVal K .one idx := by
          simpa [vertexIdemp_one] using leftBasisVal_mul_vertexIdemp K .one idx
        rw [hr])

/-- `psiDual` commutes with `postMulLeft`. -/
theorem psiDual_postMulLeft {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (l : XuSnashallAlgebra K)
      (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1)) (x : KoszulChain K n),
      psiDual K n (postMulLeft K (n + 1) l α) x = l * psiDual K n α x
  | 0, l, α, x => by
    let φ₁ : KoszulChain K 0 →ₗ[K] XuSnashallAlgebra K := psiDual K 0 (postMulLeft K 1 l α)
    let φ₂ : KoszulChain K 0 →ₗ[K] XuSnashallAlgebra K :=
      { toFun := fun z ↦ l * psiDual K 0 α z
        map_add' := fun z₁ z₂ ↦ by simp [mul_add]
        map_smul' := fun c z ↦ by simp }
    suffices h : φ₁ = φ₂ from LinearMap.congr_fun h x
    refine koszulChain_zero_rightHom_ext
      (fun y z ↦ by dsimp [φ₁]; rw [psiDual_smul_right])
      (fun y z ↦ by dsimp [φ₂]; rw [psiDual_smul_right, mul_assoc])
      (fun idx ↦ by
        dsimp [φ₁, φ₂]
        rw [psiDual_zero_leftBasis_gen0₁, psiDual_zero_leftBasis_gen0₁, postMulLeft_apply,
          mul_assoc])
      (fun idx ↦ by
        dsimp [φ₁, φ₂]
        rw [psiDual_zero_leftBasis_gen0₂, psiDual_zero_leftBasis_gen0₂, postMulLeft_apply,
          mul_assoc])
  | n + 1, l, α, x => by
    let φ₁ : KoszulChain K (n + 1) →ₗ[K] XuSnashallAlgebra K :=
      psiDual K (n + 1) (postMulLeft K (n + 2) l α)
    let φ₂ : KoszulChain K (n + 1) →ₗ[K] XuSnashallAlgebra K :=
      { toFun := fun z ↦ l * psiDual K (n + 1) α z
        map_add' := fun z₁ z₂ ↦ by simp [mul_add]
        map_smul' := fun c z ↦ by simp }
    suffices h : φ₁ = φ₂ from LinearMap.congr_fun h x
    refine koszulChain_succ_rightHom_ext
      (fun y z ↦ by dsimp [φ₁]; rw [psiDual_smul_right])
      (fun y z ↦ by dsimp [φ₂]; rw [psiDual_smul_right, mul_assoc])
      (fun q idx ↦ by
        dsimp [φ₁, φ₂]
        rw [psiDual_succ_leftBasis_genG, psiDual_succ_leftBasis_genG, curryHead_postMulLeft,
          psiDual_postMulLeft n])
      (fun idx ↦ by
        dsimp [φ₁, φ₂]
        rw [psiDual_succ_leftBasis_genK, psiDual_succ_leftBasis_genK, curryHead_postMulLeft,
          psiDual_postMulLeft n])

private theorem dBarDual_zero_pair {K : Type*} [CommRing K]
    (α : HochschildCochain K (XuSnashallAlgebra K) 1) (x y : XuSnashallAlgebra K) :
    dBarDual K 0 α (Fin.cons x (fun _ ↦ y)) =
      α (fun _ ↦ x * y) - α (fun _ ↦ x) * y := by
  rw [dBarDual_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul, pow_one,
    neg_one_zsmul, ← sub_eq_add_neg]
  have hc : Fin.contractNth (0 : Fin 1).castSucc (· * ·)
      (Fin.cons x (fun _ : Fin 1 ↦ y)) = fun _ ↦ x * y := by
    rw [show (0 : Fin 1).castSucc = 0 from rfl, Fin.contractNth_zero_cons]
    funext k; rw [Fin.eq_zero k]; rfl
  have hi : Fin.init (Fin.cons x (fun _ : Fin 1 ↦ y) : Fin 2 → XuSnashallAlgebra K) =
      fun _ ↦ x := by
    funext k; rw [Fin.eq_zero k]; rfl
  have hl : (Fin.cons x (fun _ : Fin 1 ↦ y) : Fin 2 → XuSnashallAlgebra K) (Fin.last 1) = y := rfl
  rw [hc, hi, hl]

private theorem psiDual_zero_koszulGen0₁ {K : Type*} [CommRing K]
    (α : HochschildCochain K (XuSnashallAlgebra K) 1) :
    psiDual K 0 α (koszulGen0₁ K) = α (fun _ ↦ XuSnashallAlgebra.e₁) * XuSnashallAlgebra.e₁ := by
  rw [← one_smul (XuSnashallAlgebra K) (koszulGen0₁ K), psiDual_zero_smul_left_gen0₁, one_mul]

private theorem psiDual_dBarDual_zero_step {K : Type*} [CommRing K]
    (α : HochschildCochain K (XuSnashallAlgebra K) 1) (idx : KoszulLeftBasis .one)
    (q : Fin 2) :
    psiDual K 1 (dBarDual K 0 α) (leftBasisVal K .one idx • koszulGenG K 1 q) =
      psiDual K 0 α (koszulDiff K 0 (leftBasisVal K .one idx • koszulGenG K 1 q)) := by
  rw [psiDual_succ_leftBasis_genG, koszulDiff_smul_left]
  obtain rfl | rfl : q = 0 ∨ q = 1 := by
    simp only [Fin.ext_iff]; have := q.isLt; omega
  · have hdiff : koszulDiff K 0 (koszulGenG K 1 0) =
        XuSnashallAlgebra.a (K := K) • koszulGen0₁ K -
          op (XuSnashallAlgebra.a (K := K)) • koszulGen0₁ K := by
      simp [sub_eq_add_neg]
    rw [hdiff, map_sub, smul_sub, map_sub, psiDual_zero_smul_left_gen0₁,
      ← op_smul_left_smul, psiDual_smul_right, psiDual_smul_right,
      psiDual_zero_koszulGen0₁, ← mul_smul, psiDual_zero_smul_left_gen0₁,
      psiDual_zero_smul_left_gen0₁, curryHead_apply, curryHead_apply, dBarDual_zero_pair,
      dBarDual_zero_pair]
    simp only [sub_mul, mul_assoc, XuSnashallAlgebra.e₁_mul_e₁, XuSnashallAlgebra.e₁_mul_a,
      XuSnashallAlgebra.a_mul_e₁]
    abel
  · have hdiff : koszulDiff K 0 (koszulGenG K 1 1) =
        XuSnashallAlgebra.b (K := K) • koszulGen0₁ K -
          op (XuSnashallAlgebra.b (K := K)) • koszulGen0₁ K := by
      simp [sub_eq_add_neg]
    rw [hdiff, map_sub, smul_sub, map_sub, psiDual_zero_smul_left_gen0₁,
      ← op_smul_left_smul, psiDual_smul_right, psiDual_smul_right,
      psiDual_zero_koszulGen0₁, ← mul_smul, psiDual_zero_smul_left_gen0₁,
      psiDual_zero_smul_left_gen0₁, curryHead_apply, curryHead_apply, dBarDual_zero_pair,
      dBarDual_zero_pair]
    simp only [sub_mul, mul_assoc, XuSnashallAlgebra.e₁_mul_e₁, XuSnashallAlgebra.e₁_mul_b,
      XuSnashallAlgebra.b_mul_e₁]
    abel

private theorem psiDual_dBarDual_zero_genK {K : Type*} [CommRing K]
    (α : HochschildCochain K (XuSnashallAlgebra K) 1) (idx : KoszulLeftBasis .one) :
    psiDual K 1 (dBarDual K 0 α) (leftBasisVal K .one idx • koszulGenK K 1) =
      psiDual K 0 α (koszulDiff K 0 (leftBasisVal K .one idx • koszulGenK K 1)) := by
  rw [psiDual_succ_leftBasis_genK, koszulDiff_smul_left, koszulDiff_koszulGenK_zero, smul_sub,
    ← mul_smul, ← op_smul_left_smul, map_sub, map_sub, psiDual_zero_smul_left_gen0₂,
    psiDual_smul_right, psiDual_smul_right, psiDual_zero_koszulGen0₁,
    psiDual_zero_smul_left_gen0₂, psiDual_zero_smul_left_gen0₁, curryHead_apply,
    curryHead_apply, dBarDual_zero_pair, dBarDual_zero_pair]
  simp only [sub_mul, mul_assoc, XuSnashallAlgebra.e₁_mul_e₁, XuSnashallAlgebra.e₁_mul_c,
    XuSnashallAlgebra.c_mul_e₂]
  abel

/-- Chain-map identity intertwining `dBarDual` and `koszulDiff` under `psiDual`. -/
theorem psiDual_dBarDual {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
      (x : KoszulChain K (n + 1)),
      psiDual K (n + 1) (dBarDual K n α) x = psiDual K n α (koszulDiff K n x)
  | 0, α, x => by
    let φ₁ : KoszulChain K 1 →ₗ[K] XuSnashallAlgebra K := psiDual K 1 (dBarDual K 0 α)
    let φ₂ : KoszulChain K 1 →ₗ[K] XuSnashallAlgebra K := psiDual K 0 α ∘ₗ koszulDiff K 0
    suffices h : φ₁ = φ₂ from LinearMap.congr_fun h x
    refine koszulChain_succ_rightHom_ext
      (fun y z ↦ by dsimp [φ₁]; rw [psiDual_smul_right])
      (fun y z ↦ by dsimp [φ₂]; rw [koszulDiff_smul_right, psiDual_smul_right])
      (fun q idx ↦ psiDual_dBarDual_zero_step α idx q)
      (fun idx ↦ psiDual_dBarDual_zero_genK α idx)
  | m + 1, α, x => by
    let φ₁ : KoszulChain K (m + 2) →ₗ[K] XuSnashallAlgebra K :=
      psiDual K (m + 2) (dBarDual K (m + 1) α)
    let φ₂ : KoszulChain K (m + 2) →ₗ[K] XuSnashallAlgebra K :=
      psiDual K (m + 1) α ∘ₗ koszulDiff K (m + 1)
    suffices h : φ₁ = φ₂ from LinearMap.congr_fun h x
    refine koszulChain_succ_rightHom_ext
      (fun y z ↦ by dsimp [φ₁]; rw [psiDual_smul_right])
      (fun y z ↦ by dsimp [φ₂]; rw [koszulDiff_smul_right, psiDual_smul_right])
      (fun q idx ↦ by
        dsimp [φ₁, φ₂]
        rw [psiDual_succ_leftBasis_genG, curryHead_dBarDual, map_sub, LinearMap.sub_apply,
          psiDual_leftPrecomp, psiDual_dBarDual m,
          show koszulDiff K m (koszulDiff K (m + 1) (koszulGenG K (m + 2) q)) = 0 from
            LinearMap.congr_fun (koszulDiff_comp_koszulDiff K m) _,
          map_zero, sub_zero, koszulDiff_smul_left])
      (fun idx ↦ by
        dsimp [φ₁, φ₂]
        rw [psiDual_succ_leftBasis_genK, curryHead_dBarDual, map_sub, LinearMap.sub_apply,
          psiDual_leftPrecomp, psiDual_dBarDual m,
          show koszulDiff K m (koszulDiff K (m + 1) (koszulGenK K (m + 2))) = 0 from
            LinearMap.congr_fun (koszulDiff_comp_koszulDiff K m) _,
          map_zero, sub_zero, koszulDiff_smul_left])

/-- Left `A`-linearity of `psiDual K n (bimodToRight K n f)`. -/
theorem psiDual_bimodToRight_smul_left {K : Type*} [CommRing K] (n : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) (l : XuSnashallAlgebra K)
    (x : KoszulChain K n) :
    psiDual K n (bimodToRight K n f) (l • x) = l * psiDual K n (bimodToRight K n f) x := by
  rw [← psiDual_leftPrecomp, leftPrecomp_bimodToRight, psiDual_postMulLeft]

private theorem psiDual_bimodToRight_mem_corner {K : Type*} [CommRing K] {n : ℕ}
    (f : HochschildCochain K (XuSnashallAlgebra K) n) {i j : XuSnashallVertex}
    {g : KoszulChain K n} (hgL : vertexIdemp K i • g = g)
    (hgR : op (vertexIdemp K j) • g = g) :
    psiDual K n (bimodToRight K n f) g ∈ IdempCorner K i j := by
  rw [mem_idempCorner]
  constructor
  · rw [← psiDual_bimodToRight_smul_left, hgL]
  · rw [← psiDual_smul_right, hgR]

/-! ### 2. Hochschild-to-Koszul cochain projection `hochschildToKoszul` -/

/-- Cochain projection from Hochschild `n`-cochains of `XuSnashallAlgebra K` to Koszul
`n`-cochains. -/
noncomputable def hochschildToKoszul (K : Type*) [CommRing K] :
    (n : ℕ) → HochschildCochain K (XuSnashallAlgebra K) n →ₗ[K] KoszulCochain K n
  | 0 =>
    { toFun := fun f ↦
        ⟨(⟨psiDual K 0 (bimodToRight K 0 f) (koszulGen0₁ K),
            psiDual_bimodToRight_mem_corner f
              (by rw [vertexIdemp_one, e₁_smul_koszulGen0₁])
              (by rw [vertexIdemp_one, op_e₁_smul_koszulGen0₁])⟩,
          ⟨psiDual K 0 (bimodToRight K 0 f) (koszulGen0₂ K),
            psiDual_bimodToRight_mem_corner f
              (by rw [vertexIdemp_two, e₂_smul_koszulGen0₂])
              (by rw [vertexIdemp_two, op_e₂_smul_koszulGen0₂])⟩)⟩
      map_add' := fun f g ↦ KoszulCochain.ext (Prod.ext
        (Subtype.ext (by simp [map_add])) (Subtype.ext (by simp [map_add])))
      map_smul' := fun c f ↦ KoszulCochain.ext (Prod.ext
        (Subtype.ext (by simp [map_smul])) (Subtype.ext (by simp [map_smul]))) }
  | n + 1 =>
    { toFun := fun f ↦
        ⟨(fun q ↦ ⟨psiDual K (n + 1) (bimodToRight K (n + 1) f) (koszulGenG K (n + 1) q),
            psiDual_bimodToRight_mem_corner f
              (by rw [vertexIdemp_one, e₁_smul_koszulGenG])
              (by rw [vertexIdemp_one, op_e₁_smul_koszulGenG])⟩,
          ⟨psiDual K (n + 1) (bimodToRight K (n + 1) f) (koszulGenK K (n + 1)),
            psiDual_bimodToRight_mem_corner f
              (by rw [vertexIdemp_one, e₁_smul_koszulGenK])
              (by rw [vertexIdemp_two, op_e₂_smul_koszulGenK])⟩)⟩
      map_add' := fun f g ↦ KoszulCochain.ext (Prod.ext
        (funext fun q ↦ Subtype.ext (by simp [map_add])) (Subtype.ext (by simp [map_add])))
      map_smul' := fun c f ↦ KoszulCochain.ext (Prod.ext
        (funext fun q ↦ Subtype.ext (by simp [map_smul])) (Subtype.ext (by simp [map_smul]))) }

/-- Evaluation of `hochschildToKoszul K n f` agrees with `psiDual K n (bimodToRight K n f)`. -/
theorem koszulCochainEval_hochschildToKoszul {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (f : HochschildCochain K (XuSnashallAlgebra K) n) (x : KoszulChain K n),
      koszulCochainEval K n (hochschildToKoszul K n f) x =
        psiDual K n (bimodToRight K n f) x
  | 0, f, x => by
    refine LinearMap.congr_fun ?_ x
    refine koszulChain_zero_bimodHom_ext
      (fun a z ↦ by rw [koszulCochainEval_smul_left]; rfl)
      (fun b z ↦ by rw [koszulCochainEval_smul_right]; rfl)
      (fun a z ↦ by rw [psiDual_bimodToRight_smul_left]; rfl)
      (fun b z ↦ by rw [psiDual_smul_right]; rfl)
      (by rw [koszulCochainEval_koszulGen0₁]; rfl)
      (by rw [koszulCochainEval_koszulGen0₂]; rfl)
  | n + 1, f, x => by
    refine LinearMap.congr_fun ?_ x
    refine koszulChain_succ_bimodHom_ext
      (fun a z ↦ by rw [koszulCochainEval_smul_left]; rfl)
      (fun b z ↦ by rw [koszulCochainEval_smul_right]; rfl)
      (fun a z ↦ by rw [psiDual_bimodToRight_smul_left]; rfl)
      (fun b z ↦ by rw [psiDual_smul_right]; rfl)
      (fun q ↦ by rw [koszulCochainEval_koszulGenG]; rfl)
      (by rw [koszulCochainEval_koszulGenK]; rfl)

end Papers.arxiv_2608_17706
