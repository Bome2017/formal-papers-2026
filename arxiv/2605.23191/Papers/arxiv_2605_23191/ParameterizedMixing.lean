module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoming Li, Shangyu Zhang, Junwei Pan,
   Wentao Ning, Jin Chen, Gengsheng Xue, Chao Zhou, Shudong Huang, Haijie Gu, Menglin Yang,
   "Expand More, Shrink Less: Shaping Effective-Rank Dynamics for Dense Scaling in
   Recommendation", arXiv:2605.23191 (v1), https://arxiv.org/abs/2605.23191, DOI:
   https://doi.org/10.1145/3770855.3818049. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23191.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Parameterized Block Mixing, Expressivity, and Complexity (`arXiv:2605.23191v1`)

This module formalizes the expressivity theory of parameterized block mixing (`Phi_{d*}`), the
fine-grained full-mixing case (`d* = 1`), and parameter complexity comparisons from Sections
`sec:method:full-mixing`, `sec:method:complexity`, and `app:thm:parameterized-block-mixing` of
*Expand More, Shrink Less: Shaping Effective-Rank Dynamics for Dense Scaling in Recommendation*
(`arXiv:2605.23191v1`), under standard Lean axioms.

## Main declarations

* `realizableLinearMaps_subset_full`, `realizableLinearMaps_full_eq_univ`,
  `realizableLinearMaps_ssubset_full`: formalization of `thm:parameterized-block-mixing` showing
  that linear maps realizable at block size `d*` are contained in those at `d* = 1`, that `d* = 1`
  realizes every `ℝ`-linear endomorphism of `Matrix (Fin T) (Fin D) ℝ`, and that the inclusion is
  strict whenever `0 < T`, `0 < D`, and `1 < d*`.
* `reachableSet_subset_full`, `reachableSet_full_eq_univ`, `vecBlock_sub_mem_blockSpan`,
  `mem_reachableSet_iff_forall_vecBlock_sub_mem`, `finrank_blockSpan_le`,
  `blockSpan_ne_top_of_lt`: formalization of Parts (i) and (iii) of `thm:expressivity` and exact
  block-span characterization of `reachableSet`.
* `thm_expressivity_part_ii_counterexample`, `not_forall_reachableSet_ssubset_full`,
  `reachableSet_ssubset_full_of_blockSpan_ne_top`, `reachableSet_ssubset_full_of_lt`: refutation
  and sharp repair of `thm:expressivity` Part (ii).
* `rankMixerTokenMixParams_lt_fullMixParams`, `rankMixerFfnParams_le_gluFfnParams`,
  `gluFfnParams_le_two_mul_rankMixerFfnParams`: parameter complexity comparisons
  (`sec:method:complexity`).
* `nonvacuity_expressivity_ssubset_witness`, `nonvacuity_linearMaps_ssubset_witness`: concrete
  non-vacuity witnesses on `2 × 2` matrices.

## Source correspondence

* `thm:parameterized-block-mixing` (`sections/method.tex:45-48`):
  `realizableLinearMaps_subset_full`, `realizableLinearMaps_full_eq_univ`,
  `realizableLinearMaps_ssubset_full`.
* `thm:expressivity` (`sections/appendix.tex:379-406`): `reachableSet_full_eq_univ`,
  `vecBlock_sub_mem_blockSpan`, `finrank_blockSpan_le`, `blockSpan_ne_top_of_lt`,
  `thm_expressivity_part_ii_counterexample`, `reachableSet_ssubset_full_of_blockSpan_ne_top`,
  `reachableSet_ssubset_full_of_lt`.
* `sec:method:complexity` (`sections/method.tex:110-122`):
  `rankMixerTokenMixParams_lt_fullMixParams`, `rankMixerFfnParams_le_gluFfnParams`,
  `gluFfnParams_le_two_mul_rankMixerFfnParams`.

## Statement analysis and repairs

* `thm:expressivity` Part (ii) (`sections/appendix.tex:390`) claims unconditionally that for every
  `X ≠ 0` and every `d* > 1`, `R_{d*}(X) ⊊ R_1(X)`. This fails when `K ≥ d*` and the input blocks
  span `ℝ^{d*}`: at `T = 2, D = 2, K = 2, d* = 2` with `X = 1` (the `2 × 2` identity matrix), we
  have `X ≠ 0`, `1 < 2`, `blockSpan hN X = ⊤`, and `R_2(1) = Set.univ = R_1(1)`
  (`thm_expressivity_part_ii_counterexample`). The sharp sufficient condition proved in the
  appendix prose is `blockSpan hN X ≠ ⊤` (`reachableSet_ssubset_full_of_blockSpan_ne_top`), which
  holds automatically whenever `K < d*` (`reachableSet_ssubset_full_of_lt`).
-/

public section

namespace Papers.arxiv_2605_23191

open scoped Matrix

/-! ### Helper Equivalences and Vectorization Identities -/

section Helpers

private def prodFinOneEquiv (N : ℕ) : Fin N ≃ Fin N × Fin 1 where
  toFun i := (i, 0)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (Fin.eq_zero p.2).symm

private def fullCoordEquiv (T D : ℕ) : Fin (T * D) ≃ Fin D × Fin T :=
  (prodFinOneEquiv (T * D)).trans (blockPackEquiv (mul_one (T * D)))

private theorem fullCoordEquiv_apply (T D : ℕ) (i : Fin (T * D)) :
    fullCoordEquiv T D i = blockPackEquiv (mul_one (T * D)) (i, 0) := by
  rfl

private theorem vec_injective {T D : ℕ} :
    Function.Injective (Matrix.vec : Matrix (Fin T) (Fin D) ℝ → Fin D × Fin T → ℝ) := by
  intro A B hAB
  have h : Matrix.vecLinearEquiv ℝ (Fin T) (Fin D) A =
      Matrix.vecLinearEquiv ℝ (Fin T) (Fin D) B := by
    simpa [Matrix.coe_vecLinearEquiv] using hAB
  exact (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).injective h

private theorem vecBlock_injective {T D K dStar : ℕ} (hN : K * dStar = T * D) :
    Function.Injective (vecBlock hN : Matrix (Fin T) (Fin D) ℝ → Fin K → Fin dStar → ℝ) := by
  intro A B hAB
  apply vec_injective
  ext dt
  have h := congrFun (congrFun hAB ((blockPackEquiv hN).symm dt).1)
    ((blockPackEquiv hN).symm dt).2
  simpa [vecBlock_apply] using h

private theorem vecBlock_add_self_sub_cancel {T D K dStar : ℕ} (hN : K * dStar = T * D)
    (A B : Matrix (Fin T) (Fin D) ℝ) :
    (∀ k : Fin K, vecBlock hN A k = vecBlock hN B k) → A = B := by
  intro h
  exact vecBlock_injective hN (funext h)

end Helpers

/-! ### 1. Expressivity of Parameterized Full Mixing (`thm:parameterized-block-mixing`) -/

section LinearMaps

/-- Every linear map on `Matrix (Fin T) (Fin D) ℝ` realizable by `paramBlockMixLin` at block
granularity `dStar` is also realizable at finest granularity `d* = 1`
(`thm:parameterized-block-mixing`). -/
theorem realizableLinearMaps_subset_full {T D K dStar : ℕ} (hN : K * dStar = T * D) :
    realizableLinearMaps T D K dStar hN ⊆
      realizableLinearMaps T D (T * D) 1 (mul_one (T * D)) := by
  intro L hL
  rw [mem_realizableLinearMaps_iff] at hL ⊢
  rcases hL with ⟨W, rfl⟩
  let eN : Fin K × Fin dStar ≃ Fin D × Fin T := blockPackEquiv hN
  let e1 : Fin (T * D) × Fin 1 ≃ Fin D × Fin T := blockPackEquiv (mul_one (T * D))
  let φ : Fin (T * D) ≃ Fin K × Fin dStar := (fullCoordEquiv T D).trans eN.symm
  let Wfull : Matrix (Fin (T * D)) (Fin (T * D)) ℝ :=
    Matrix.of fun i j ↦ blockMixOperator dStar W (φ i) (φ j)
  refine ⟨Wfull, LinearMap.ext fun X ↦ ?_⟩
  simp only [paramBlockMixLin_apply, paramBlockMix_def]
  congr 2
  funext dt
  simp only [Function.comp_apply]
  let a : Fin (T * D) × Fin 1 := e1.symm dt
  have ha2 : a.2 = 0 := Subsingleton.elim _ _
  have hdt1 : dt = e1 (a.1, 0) := by
    have h1 : a = (a.1, 0) := Prod.ext rfl ha2
    calc
      dt = e1 (e1.symm dt) := (e1.apply_symm_apply dt).symm
      _ = e1 a := rfl
      _ = e1 (a.1, 0) := by rw [h1]
  have hphi_a : φ a.1 = eN.symm dt := by
    change eN.symm (fullCoordEquiv T D a.1) = eN.symm dt
    rw [fullCoordEquiv_apply]
    exact congrArg eN.symm hdt1.symm
  have hres :
      (blockMixOperator 1 Wfull *ᵥ (X.vec ∘ blockPackEquiv (mul_one (T * D))))
          ((blockPackEquiv (mul_one (T * D))).symm dt) =
        (blockMixOperator dStar W *ᵥ (X.vec ∘ blockPackEquiv hN))
          ((blockPackEquiv hN).symm dt) := by
    calc
      (blockMixOperator 1 Wfull *ᵥ (X.vec ∘ blockPackEquiv (mul_one (T * D))))
          ((blockPackEquiv (mul_one (T * D))).symm dt)
        = ∑ i : Fin (T * D), ∑ u : Fin 1,
            blockMixOperator 1 Wfull (e1.symm dt) (i, u) * X.vec (e1 (i, u)) := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
            rfl
      _ = ∑ i : Fin (T * D), blockMixOperator dStar W (φ a.1) (φ i) * X.vec (eN (φ i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single (0 : Fin 1) (fun u _ hu ↦ absurd (Fin.eq_zero u) hu)
              (fun h ↦ absurd (Finset.mem_univ 0) h)]
            have hfirst : (e1.symm dt).2 = (0 : Fin 1) := ha2
            have he1s : (e1.symm dt).1 = a.1 := rfl
            have heN_phi : eN (φ i) = e1 (i, 0) := by
              change eN (eN.symm (fullCoordEquiv T D i)) = e1 (i, 0)
              rw [eN.apply_symm_apply, fullCoordEquiv_apply]
            simp only [blockMixOperator_apply, hfirst, ↓reduceIte, he1s, Wfull,
              Matrix.of_apply, heN_phi]
      _ = ∑ q : Fin K × Fin dStar, blockMixOperator dStar W (φ a.1) q * X.vec (eN q) :=
            Equiv.sum_comp φ (fun q ↦ blockMixOperator dStar W (φ a.1) q * X.vec (eN q))
      _ = (blockMixOperator dStar W *ᵥ (X.vec ∘ blockPackEquiv hN))
            ((blockPackEquiv hN).symm dt) := by
            rw [hphi_a, Matrix.mulVec, dotProduct]
            rfl
  exact hres

/-- At finest granularity `d* = 1`, `paramBlockMixLin` realizes every `ℝ`-linear endomorphism of
`Matrix (Fin T) (Fin D) ℝ` (`thm:parameterized-block-mixing`). -/
theorem realizableLinearMaps_full_eq_univ (T D : ℕ) :
    realizableLinearMaps T D (T * D) 1 (mul_one (T * D)) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun L ↦ ?_
  rw [mem_realizableLinearMaps_iff]
  let e1 : Fin (T * D) × Fin 1 ≃ Fin D × Fin T := blockPackEquiv (mul_one (T * D))
  let ψ : Fin (T * D) ≃ Fin D × Fin T := fullCoordEquiv T D
  let B : Fin (T * D) → Matrix (Fin T) (Fin D) ℝ :=
    fun j ↦ (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).symm (Pi.single (ψ j) 1)
  let W : Matrix (Fin (T * D)) (Fin (T * D)) ℝ :=
    Matrix.of fun i j ↦ (L (B j) - B j).vec (ψ i)
  refine ⟨W, LinearMap.ext fun X ↦ ?_⟩
  have hX_expand : X = ∑ j : Fin (T * D), X.vec (ψ j) • B j := by
    have hvec : X.vec = ∑ j : Fin (T * D), X.vec (ψ j) • Pi.single (ψ j) (1 : ℝ) := by
      ext dt
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single (ψ.symm dt)]
      · simp
      · intro j _ hj
        have hne : dt ≠ ψ j := fun h ↦ hj (by simp [h])
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hsymm := congrArg (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).symm hvec
    rw [Matrix.vecLinearEquiv_symm_vec, map_sum] at hsymm
    simpa [B, map_smul] using hsymm
  have hL_vec :
      ((blockMixOperator 1 W *ᵥ (X.vec ∘ e1)) ∘ e1.symm) = (L X - X).vec := by
    funext dt
    let i : Fin (T * D) := ψ.symm dt
    have hdt : dt = ψ i := (ψ.apply_symm_apply dt).symm
    have he1_dt : e1.symm dt = (i, 0) := by
      rw [hdt, fullCoordEquiv_apply, e1.symm_apply_apply]
    simp only [Function.comp_apply, he1_dt]
    have hsum :
        (blockMixOperator 1 W *ᵥ (X.vec ∘ e1)) (i, 0) =
          ∑ j : Fin (T * D), X.vec (ψ j) * (L (B j) - B j).vec (ψ i) := by
      calc
        (blockMixOperator 1 W *ᵥ (X.vec ∘ e1)) (i, 0)
          = ∑ j : Fin (T * D), ∑ u : Fin 1,
              blockMixOperator 1 W (i, 0) (j, u) * X.vec (e1 (j, u)) := by
              rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
              rfl
        _ = ∑ j : Fin (T * D), X.vec (ψ j) * (L (B j) - B j).vec (ψ i) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_eq_single (0 : Fin 1) (fun u _ hu ↦ absurd (Fin.eq_zero u) hu)
                (fun h ↦ absurd (Finset.mem_univ 0) h)]
              have he1_j : e1 (j, 0) = ψ j := rfl
              simp only [blockMixOperator_apply, ↓reduceIte, W, Matrix.of_apply, he1_j]
              ring
    rw [hsum]
    have hLX : L X - X = ∑ j : Fin (T * D), X.vec (ψ j) • (L (B j) - B j) := by
      conv_lhs => rw [hX_expand]
      simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
    have hLX_vec := congrArg (fun M : Matrix (Fin T) (Fin D) ℝ ↦ M.vec (ψ i)) hLX
    have hsum_vec :
        (∑ j : Fin (T * D), X.vec (ψ j) • (L (B j) - B j)).vec (ψ i) =
          ∑ j : Fin (T * D), X.vec (ψ j) * (L (B j) - B j).vec (ψ i) := by
      simp only [← Matrix.coe_vecLinearEquiv, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hsum_vec] at hLX_vec
    rw [← hLX_vec, ← hdt]
  rw [paramBlockMixLin_apply, paramBlockMix_def, hL_vec, Matrix.vecLinearEquiv_symm_vec,
    add_sub_cancel]

/-- Strict expressivity gap for linear maps (`thm:parameterized-block-mixing`): whenever `0 < T`,
`0 < D`, and `1 < dStar`, the set of linear maps realizable by `paramBlockMixLin` at block size
`dStar` is strictly contained in the set of all linear maps realizable at `d* = 1`. -/
theorem realizableLinearMaps_ssubset_full {T D K dStar : ℕ}
    (hT : 0 < T) (hD : 0 < D) (hd : 1 < dStar) (hN : K * dStar = T * D) :
    realizableLinearMaps T D K dStar hN ⊂
      realizableLinearMaps T D (T * D) 1 (mul_one (T * D)) := by
  refine ⟨realizableLinearMaps_subset_full hN, fun hsup ↦ ?_⟩
  have hTD : 0 < T * D := Nat.mul_pos hT hD
  have hK : 0 < K := by
    by_contra hK0
    have hKeq : K = 0 := Nat.eq_zero_of_not_pos hK0
    rw [hKeq, zero_mul] at hN
    omega
  let k0 : Fin K := ⟨0, hK⟩
  let s0 : Fin dStar := ⟨0, lt_trans Nat.zero_lt_one hd⟩
  let s1 : Fin dStar := ⟨1, hd⟩
  have hs_ne : s1 ≠ s0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [s0, s1] at hv
  let p0 : Fin D × Fin T := blockPackEquiv hN (k0, s0)
  let p1 : Fin D × Fin T := blockPackEquiv hN (k0, s1)
  let E0 : Matrix (Fin T) (Fin D) ℝ :=
    (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).symm (Pi.single p0 1)
  let E1 : Matrix (Fin T) (Fin D) ℝ :=
    (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).symm (Pi.single p1 1)
  let L : Matrix (Fin T) (Fin D) ℝ →ₗ[ℝ] Matrix (Fin T) (Fin D) ℝ :=
    (LinearMap.proj p0 ∘ₗ (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).toLinearMap).smulRight E1
  have hL_full : L ∈ realizableLinearMaps T D (T * D) 1 (mul_one (T * D)) := by
    rw [realizableLinearMaps_full_eq_univ]
    exact Set.mem_univ L
  have hL_coarse : L ∈ realizableLinearMaps T D K dStar hN := hsup hL_full
  rw [mem_realizableLinearMaps_iff] at hL_coarse
  rcases hL_coarse with ⟨W, hW⟩
  have hLE0 : L E0 = E1 := by
    have hE0_p0 : E0.vec p0 = 1 := by
      have h1 := congrArg (fun v : Fin D × Fin T → ℝ ↦ v p0)
        ((Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).apply_symm_apply (Pi.single p0 1))
      simp only [Matrix.coe_vecLinearEquiv, Pi.single_eq_same] at h1
      exact h1
    simp only [L, LinearMap.smulRight_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.proj_apply, Matrix.coe_vecLinearEquiv, hE0_p0,
      one_smul]
  have hmixE0 : paramBlockMix hN W E0 = E1 := by
    rw [← paramBlockMixLin_apply, hW, hLE0]
  have hzero : vecBlock hN (paramBlockMix hN W E0 - E0) k0 s1 = 0 := by
    rw [vecBlock_paramBlockMix_sub, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne_pair : (j, s1) ≠ (k0, s0) := fun h ↦ hs_ne (congrArg Prod.snd h)
    have hne_p0 : blockPackEquiv hN (j, s1) ≠ p0 :=
      fun h ↦ hne_pair ((blockPackEquiv hN).injective h)
    have hE0_val : E0.vec (blockPackEquiv hN (j, s1)) = 0 := by
      have h1 := congrArg (fun v : Fin D × Fin T → ℝ ↦ v (blockPackEquiv hN (j, s1)))
        ((Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).apply_symm_apply (Pi.single p0 1))
      simp only [Matrix.coe_vecLinearEquiv, Pi.single_apply, hne_p0, ↓reduceIte] at h1
      exact h1
    simp only [Pi.smul_apply, smul_eq_mul, vecBlock_apply, hE0_val, mul_zero]
  have hone : vecBlock hN (paramBlockMix hN W E0 - E0) k0 s1 = 1 := by
    rw [hmixE0, vecBlock_sub, Pi.sub_apply]
    have hE1_p1 : E1.vec p1 = 1 := by
      have h1 := congrArg (fun v : Fin D × Fin T → ℝ ↦ v p1)
        ((Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).apply_symm_apply (Pi.single p1 1))
      simp only [Matrix.coe_vecLinearEquiv, Pi.single_eq_same] at h1
      exact h1
    have hne_p10 : p1 ≠ p0 := fun h ↦ hs_ne (congrArg Prod.snd ((blockPackEquiv hN).injective h))
    have hE0_p1 : E0.vec p1 = 0 := by
      have h1 := congrArg (fun v : Fin D × Fin T → ℝ ↦ v p1)
        ((Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).apply_symm_apply (Pi.single p0 1))
      simp only [Matrix.coe_vecLinearEquiv, Pi.single_apply, hne_p10, ↓reduceIte] at h1
      exact h1
    simp only [vecBlock_apply]
    change E1.vec p1 - E0.vec p1 = 1
    rw [hE1_p1, hE0_p1, sub_zero]
  linarith [hzero, hone]

end LinearMaps

/-! ### 2. Reachable Sets and Expressivity Gap (`thm:expressivity`) -/

section Reachability

/-- Every output matrix reachable at block granularity `dStar` is reachable at `d* = 1`. -/
theorem reachableSet_subset_full {T D K dStar : ℕ} (hN : K * dStar = T * D)
    (X : Matrix (Fin T) (Fin D) ℝ) :
    reachableSet hN X ⊆ reachableSet (mul_one (T * D)) X := by
  intro C hC
  rw [mem_reachableSet_iff] at hC ⊢
  rcases hC with ⟨W, rfl⟩
  have hlin : paramBlockMixLin hN W ∈ realizableLinearMaps T D (T * D) 1 (mul_one (T * D)) :=
    realizableLinearMaps_subset_full hN
      ((mem_realizableLinearMaps_iff T D K dStar hN _).mpr ⟨W, rfl⟩)
  rw [mem_realizableLinearMaps_iff] at hlin
  rcases hlin with ⟨Wfull, hWfull⟩
  refine ⟨Wfull, ?_⟩
  have happ := LinearMap.congr_fun hWfull X
  simpa [paramBlockMixLin_apply] using happ

/-- Part (i) of `thm:expressivity` (`sections/appendix.tex:389`): for any nonzero input `X ≠ 0`,
parameterized full mixing (`d* = 1`) can reach every target matrix `C : Matrix (Fin T) (Fin D) ℝ`,
via the explicit rank-one outer-product construction `W_{ij} = ((z_i - x_i) x_j) / ‖x‖_2^2`. -/
theorem reachableSet_full_eq_univ {T D : ℕ} {X : Matrix (Fin T) (Fin D) ℝ} (hX : X ≠ 0) :
    reachableSet (mul_one (T * D)) X = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun C ↦ ?_
  rw [mem_reachableSet_iff]
  let ψ : Fin (T * D) ≃ Fin D × Fin T := fullCoordEquiv T D
  let denom : ℝ := ∑ j : Fin (T * D), (X.vec (ψ j)) ^ 2
  have hX_entry : ∃ t : Fin T, ∃ d : Fin D, X t d ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hX
    ext t d
    exact hzero t d
  rcases hX_entry with ⟨t0, d0, ht0d0⟩
  have hdenom_pos : 0 < denom := by
    let j0 : Fin (T * D) := ψ.symm (d0, t0)
    have hj0_pos : 0 < (X.vec (ψ j0)) ^ 2 := by
      have hne : X.vec (ψ j0) ≠ 0 := by
        simpa [j0, Matrix.vec] using ht0d0
      exact sq_pos_of_ne_zero hne
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (T * D))), 0 ≤ (X.vec (ψ j)) ^ 2 :=
      fun j _ ↦ sq_nonneg _
    exact Finset.sum_pos' hnonneg ⟨j0, Finset.mem_univ j0, hj0_pos⟩
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
  let W : Matrix (Fin (T * D)) (Fin (T * D)) ℝ :=
    Matrix.of fun i j ↦ (C.vec (ψ i) - X.vec (ψ i)) * X.vec (ψ j) / denom
  refine ⟨W, ?_⟩
  suffices hdiff : paramBlockMix (mul_one (T * D)) W X - X = C - X by
    calc
      paramBlockMix (mul_one (T * D)) W X =
          (paramBlockMix (mul_one (T * D)) W X - X) + X := (sub_add_cancel _ _).symm
      _ = (C - X) + X := by rw [hdiff]
      _ = C := sub_add_cancel _ _
  apply vecBlock_add_self_sub_cancel (mul_one (T * D))
  intro i
  ext s
  have hs : s = 0 := Subsingleton.elim s 0
  subst hs
  rw [vecBlock_paramBlockMix_sub, Finset.sum_apply]
  have hsum :
      (∑ j : Fin (T * D), (W i j • vecBlock (mul_one (T * D)) X j) 0) =
        C.vec (ψ i) - X.vec (ψ i) := by
    have h1 :
        (∑ j : Fin (T * D), (W i j • vecBlock (mul_one (T * D)) X j) 0) =
          (C.vec (ψ i) - X.vec (ψ i)) * (∑ j : Fin (T * D), (X.vec (ψ j)) ^ 2) / denom := by
      have hterm :
          ∀ j : Fin (T * D),
            (W i j • vecBlock (mul_one (T * D)) X j) 0 =
              ((C.vec (ψ i) - X.vec (ψ i)) / denom) * (X.vec (ψ j)) ^ 2 := by
        intro j
        simp only [Pi.smul_apply, smul_eq_mul, vecBlock_apply, W, Matrix.of_apply,
          ← fullCoordEquiv_apply]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    rw [h1]
    change (C.vec (ψ i) - X.vec (ψ i)) * denom / denom = C.vec (ψ i) - X.vec (ψ i)
    field_simp [hdenom_ne]
  rw [hsum, vecBlock_sub, Pi.sub_apply, vecBlock_apply, vecBlock_apply, ← fullCoordEquiv_apply]

/-- Part (iii) structural invariance of `thm:expressivity` (`sections/appendix.tex:391,401`):
every perturbation block `vecBlock hN (C - X) k` of a reachable output `C ∈ reachableSet hN X`
lies inside `blockSpan hN X`. -/
theorem vecBlock_sub_mem_blockSpan {T D K dStar : ℕ} (hN : K * dStar = T * D)
    {X C : Matrix (Fin T) (Fin D) ℝ} (hC : C ∈ reachableSet hN X) (k : Fin K) :
    vecBlock hN (C - X) k ∈ blockSpan hN X := by
  rw [mem_reachableSet_iff] at hC
  rcases hC with ⟨W, rfl⟩
  rw [vecBlock_paramBlockMix_sub]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  exact Submodule.smul_mem _ _ (vecBlock_mem_blockSpan hN X j)

/-- Exact characterization of `reachableSet hN X`: `C` is reachable from `X` via `paramBlockMix`
if and only if every block of `C - X` belongs to `blockSpan hN X`. -/
theorem mem_reachableSet_iff_forall_vecBlock_sub_mem {T D K dStar : ℕ}
    (hN : K * dStar = T * D) (X C : Matrix (Fin T) (Fin D) ℝ) :
    C ∈ reachableSet hN X ↔ ∀ k : Fin K, vecBlock hN (C - X) k ∈ blockSpan hN X := by
  refine ⟨fun hC ↦ vecBlock_sub_mem_blockSpan hN hC, fun hmem ↦ ?_⟩
  rw [mem_reachableSet_iff]
  have hcoeff : ∀ k : Fin K, ∃ w : Fin K → ℝ,
      ∑ j : Fin K, w j • vecBlock hN X j = vecBlock hN (C - X) k := by
    intro k
    have hk := hmem k
    rw [blockSpan_def, Submodule.mem_span_range_iff_exists_fun] at hk
    exact hk
  choose W hW using hcoeff
  refine ⟨Matrix.of W, ?_⟩
  suffices hdiff : paramBlockMix hN (Matrix.of W) X - X = C - X by
    calc
      paramBlockMix hN (Matrix.of W) X =
          (paramBlockMix hN (Matrix.of W) X - X) + X := (sub_add_cancel _ _).symm
      _ = (C - X) + X := by rw [hdiff]
      _ = C := sub_add_cancel _ _
  apply vecBlock_add_self_sub_cancel hN
  intro k
  rw [vecBlock_paramBlockMix_sub]
  simpa [Matrix.of_apply] using hW k

/-- Any nonzero vector orthogonal to all blocks `vecBlock hN X k` lies outside `blockSpan hN X`
(`thm:expressivity` Part (iii)). -/
theorem not_mem_blockSpan_of_orthogonal {T D K dStar : ℕ} (hN : K * dStar = T * D)
    {X : Matrix (Fin T) (Fin D) ℝ} {v : Fin dStar → ℝ} (hv : v ≠ 0)
    (horth : ∀ k : Fin K, dotProduct v (vecBlock hN X k) = 0) :
    v ∉ blockSpan hN X := by
  intro hvmem
  rw [blockSpan_def, Submodule.mem_span_range_iff_exists_fun] at hvmem
  rcases hvmem with ⟨c, hc⟩
  have hdot : dotProduct v v = 0 := by
    calc
      dotProduct v v = dotProduct v (∑ k : Fin K, c k • vecBlock hN X k) := by rw [hc]
      _ = ∑ s : Fin dStar, ∑ k : Fin K, v s * (c k * vecBlock hN X k s) := by
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      _ = ∑ k : Fin K, c k * dotProduct v (vecBlock hN X k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = 0 := by simp [horth]
  apply hv
  ext s
  have hsq : ∑ i : Fin dStar, v i ^ 2 = 0 := by
    simpa [dotProduct, sq] using hdot
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin dStar)), v i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (v i)).mp hsq
  exact sq_eq_zero_iff.mp (hzero s (Finset.mem_univ s))

/-- Every perturbation block of a reachable output is orthogonal to any direction orthogonal to
all input blocks (`thm:expressivity` Part (iii)). -/
theorem dotProduct_vecBlock_sub_eq_zero_of_mem_reachableSet {T D K dStar : ℕ}
    (hN : K * dStar = T * D) {X C : Matrix (Fin T) (Fin D) ℝ} (hC : C ∈ reachableSet hN X)
    {v : Fin dStar → ℝ} (horth : ∀ k : Fin K, dotProduct v (vecBlock hN X k) = 0)
    (k : Fin K) :
    dotProduct v (vecBlock hN (C - X) k) = 0 := by
  have hk := vecBlock_sub_mem_blockSpan hN hC k
  rw [blockSpan_def, Submodule.mem_span_range_iff_exists_fun] at hk
  rcases hk with ⟨c, hc⟩
  calc
    dotProduct v (vecBlock hN (C - X) k) =
        dotProduct v (∑ j : Fin K, c j • vecBlock hN X j) := by rw [hc]
    _ = ∑ s : Fin dStar, ∑ j : Fin K, v s * (c j * vecBlock hN X j s) := by
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    _ = ∑ j : Fin K, c j * dotProduct v (vecBlock hN X j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = 0 := by simp [horth]

/-- The block subspace `blockSpan hN X` is spanned by `K` vectors, so its dimension is at most
`K`. -/
theorem finrank_blockSpan_le {T D K dStar : ℕ} (hN : K * dStar = T * D)
    (X : Matrix (Fin T) (Fin D) ℝ) :
    Module.finrank ℝ (blockSpan hN X) ≤ K := by
  rw [blockSpan_def]
  calc
    Module.finrank ℝ (Submodule.span ℝ (Set.range (vecBlock hN X))) ≤
        (Set.range (vecBlock hN X)).toFinset.card := finrank_span_le_card (R := ℝ) _
    _ = (Finset.univ.image (vecBlock hN X)).card := by rw [Set.toFinset_range]
    _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
    _ = K := Finset.card_fin K

/-- Whenever `K < dStar`, the block subspace `blockSpan hN X` is a proper subspace of
`Fin dStar → ℝ`. -/
theorem blockSpan_ne_top_of_lt {T D K dStar : ℕ} (hN : K * dStar = T * D)
    (X : Matrix (Fin T) (Fin D) ℝ) (hKd : K < dStar) :
    blockSpan hN X ≠ ⊤ := by
  intro htop
  have hdim : Module.finrank ℝ (blockSpan hN X) = dStar := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hle := finrank_blockSpan_le hN X
  omega

/-- **Counterexample for `thm:expressivity` Part (ii)** (`sections/appendix.tex:390`): the
unconditional claim that `R_{d*}(X) ⊊ R_1(X)` for every `X ≠ 0` and `d* > 1` is false when
`K ≥ d*` and `blockSpan hN X = ⊤`. At `T = 2, D = 2, K = 2, d* = 2` with `X = 1`, we have
`X ≠ 0` and `1 < 2`, yet `blockSpan hN X = ⊤` and `R_2(1) = Set.univ = R_1(1)`. -/
theorem thm_expressivity_part_ii_counterexample (hN : 2 * 2 = 2 * 2) :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    X ≠ 0 ∧ (1 : ℕ) < 2 ∧ blockSpan hN X = ⊤ ∧
      reachableSet hN X = Set.univ ∧
      reachableSet hN X = reachableSet (mul_one (2 * 2)) X := by
  intro X
  have hX : X ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [X] at h00
  have hvec : ∀ k s : Fin 2, vecBlock hN X k s = if k = s then 1 else 0 := by
    intro k s
    fin_cases k <;> fin_cases s <;>
      simp [X, vecBlock_apply, blockPackEquiv_apply, Matrix.vec, Matrix.one_apply]
  have hspan : blockSpan hN X = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • vecBlock hN X 0 + v 1 • vecBlock hN X 1 := by
      ext s
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hvec, hvec]
      fin_cases s <;> simp
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (vecBlock_mem_blockSpan hN X 0))
      (Submodule.smul_mem _ _ (vecBlock_mem_blockSpan hN X 1))
  have huniv : reachableSet hN X = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro C
    rw [mem_reachableSet_iff_forall_vecBlock_sub_mem]
    intro k
    rw [hspan]
    trivial
  have hfull : reachableSet (mul_one (2 * 2)) X = Set.univ := reachableSet_full_eq_univ hX
  exact ⟨hX, by decide, hspan, huniv, huniv.trans hfull.symm⟩

/-- Explicit refutation of the universally quantified statement of `thm:expressivity` Part
(ii). -/
theorem not_forall_reachableSet_ssubset_full :
    ¬ ∀ (T D K dStar : ℕ) (hN : K * dStar = T * D) (X : Matrix (Fin T) (Fin D) ℝ),
        X ≠ 0 → 1 < dStar → reachableSet hN X ⊂ reachableSet (mul_one (T * D)) X := by
  intro hall
  rcases thm_expressivity_part_ii_counterexample (rfl : 2 * 2 = 2 * 2) with
    ⟨hX, hd, _, _, heq⟩
  have hss := hall 2 2 2 2 rfl 1 hX hd
  rw [heq] at hss
  exact ssubset_irrefl _ hss

/-- **Sharp repair of `thm:expressivity` Part (ii)**: if `X ≠ 0` and `blockSpan hN X ≠ ⊤`, then
`reachableSet hN X` is strictly contained in `reachableSet (mul_one (T * D)) X`. -/
theorem reachableSet_ssubset_full_of_blockSpan_ne_top {T D K dStar : ℕ}
    (hN : K * dStar = T * D) {X : Matrix (Fin T) (Fin D) ℝ} (hX : X ≠ 0)
    (hSpan : blockSpan hN X ≠ ⊤) :
    reachableSet hN X ⊂ reachableSet (mul_one (T * D)) X := by
  refine ⟨reachableSet_subset_full hN X, fun hsup ↦ ?_⟩
  have hTD : 0 < T * D := by
    by_contra h0
    have hTDeq : T * D = 0 := Nat.eq_zero_of_not_pos h0
    rcases Nat.mul_eq_zero.mp hTDeq with rfl | rfl
    · exact hX (Subsingleton.elim X 0)
    · exact hX (Subsingleton.elim X 0)
  have hK : 0 < K := by
    by_contra hK0
    have hKeq : K = 0 := Nat.eq_zero_of_not_pos hK0
    rw [hKeq, zero_mul] at hN
    omega
  have hv_ex : ∃ v : Fin dStar → ℝ, v ∉ blockSpan hN X := by
    by_contra hall
    push Not at hall
    apply hSpan
    rw [eq_top_iff]
    intro v _
    exact hall v
  rcases hv_ex with ⟨v, hv⟩
  let k0 : Fin K := ⟨0, hK⟩
  let targetVec : Fin D × Fin T → ℝ := fun dt ↦
    let q := (blockPackEquiv hN).symm dt
    if q.1 = k0 then v q.2 else 0
  let C : Matrix (Fin T) (Fin D) ℝ :=
    X + (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).symm targetVec
  have hC_full : C ∈ reachableSet (mul_one (T * D)) X := by
    rw [reachableSet_full_eq_univ hX]
    exact Set.mem_univ C
  have hC_coarse : C ∈ reachableSet hN X := hsup hC_full
  have hmem := vecBlock_sub_mem_blockSpan hN hC_coarse k0
  have hblock : vecBlock hN (C - X) k0 = v := by
    ext s
    rw [vecBlock_apply]
    have hsub : C - X = (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).symm targetVec := by
      simp [C]
    rw [hsub]
    have hvec_eq := congrArg (fun f : Fin D × Fin T → ℝ ↦ f (blockPackEquiv hN (k0, s)))
      ((Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).apply_symm_apply targetVec)
    simp only [Matrix.coe_vecLinearEquiv] at hvec_eq
    rw [hvec_eq]
    simp [targetVec]
  rw [hblock] at hmem
  exact hv hmem

/-- Corollary of `reachableSet_ssubset_full_of_blockSpan_ne_top`: whenever `X ≠ 0` and
`K < dStar`, `reachableSet hN X ⊂ reachableSet (mul_one (T * D)) X`. -/
theorem reachableSet_ssubset_full_of_lt {T D K dStar : ℕ} (hN : K * dStar = T * D)
    {X : Matrix (Fin T) (Fin D) ℝ} (hX : X ≠ 0) (hKd : K < dStar) :
    reachableSet hN X ⊂ reachableSet (mul_one (T * D)) X :=
  reachableSet_ssubset_full_of_blockSpan_ne_top hN hX (blockSpan_ne_top_of_lt hN X hKd)

end Reachability

/-! ### 3. Parameter Complexity Comparisons (`sec:method:complexity`) -/

section Complexity

/-- Parameterized full mixing introduces strictly more parameters than RankMixer's non-parametric
block-transpose token mixing whenever `0 < T` and `0 < D` (`sec:method:complexity`). -/
theorem rankMixerTokenMixParams_lt_fullMixParams {T D : ℕ} (hT : 0 < T) (hD : 0 < D) :
    rankMixerTokenMixParams < fullMixParams T D := by
  rw [rankMixerTokenMixParams_def, fullMixParams_def]
  positivity

/-- The GLU-improved P-FFN uses at least as many parameters as RankMixer's GELU P-FFN
(`sec:method:complexity`). -/
theorem rankMixerFfnParams_le_gluFfnParams (r D : ℕ) :
    rankMixerFfnParams r D ≤ gluFfnParams r D := by
  rw [rankMixerFfnParams_def, gluFfnParams_def]
  nlinarith

/-- For expansion ratio `1 ≤ r`, the GLU-improved P-FFN parameter count is bounded by a
constant factor `2` times RankMixer's P-FFN parameter count (`sec:method:complexity`). -/
theorem gluFfnParams_le_two_mul_rankMixerFfnParams {r : ℕ} (hr : 1 ≤ r) (D : ℕ) :
    gluFfnParams r D ≤ 2 * rankMixerFfnParams r D := by
  rw [gluFfnParams_def, rankMixerFfnParams_def]
  have h1 : 3 * r + 1 ≤ 4 * r := by omega
  calc
    (3 * r + 1) * D ^ 2 ≤ (4 * r) * D ^ 2 := Nat.mul_le_mul_right (D ^ 2) h1
    _ = 2 * (2 * r * D ^ 2) := by ring

end Complexity

/-! ### 4. Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness for `reachableSet_ssubset_full_of_blockSpan_ne_top` at
`T = 2, D = 2, K = 2, d* = 2` with `X = !![1, 0; 0, 0]`: `X ≠ 0`, `blockSpan hN X ≠ ⊤`, and
strict containment `reachableSet hN X ⊂ reachableSet (mul_one 4) X` holds. -/
theorem nonvacuity_expressivity_ssubset_witness (hN : 2 * 2 = 2 * 2) :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    X ≠ 0 ∧ blockSpan hN X ≠ ⊤ ∧ reachableSet hN X ⊂ reachableSet (mul_one 4) X := by
  intro X
  have hX : X ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [X] at h00
  have hvec1 : ∀ k : Fin 2, vecBlock hN X k 1 = 0 := by
    intro k
    fin_cases k <;> simp [X, vecBlock_apply, blockPackEquiv_apply, Matrix.vec]
  have hspan : blockSpan hN X ≠ ⊤ := by
    intro htop
    let v : Fin 2 → ℝ := ![0, 1]
    have hv : v ∈ blockSpan hN X := by
      rw [htop]
      trivial
    rw [blockSpan_def, Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, hc⟩
    have hc1 := congrFun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvec1, mul_zero,
      Finset.sum_const_zero] at hc1
    simp [v] at hc1
  exact ⟨hX, hspan, reachableSet_ssubset_full_of_blockSpan_ne_top hN hX hspan⟩

/-- Concrete non-vacuity witness for `realizableLinearMaps_ssubset_full` at
`T = 2, D = 2, K = 2, d* = 2`. -/
theorem nonvacuity_linearMaps_ssubset_witness :
    realizableLinearMaps 2 2 2 2 (rfl : 2 * 2 = 2 * 2) ⊂
      realizableLinearMaps 2 2 4 1 (mul_one 4) :=
  realizableLinearMaps_ssubset_full (by decide) (by decide) (by decide) rfl

end NonVacuity

end Papers.arxiv_2605_23191
