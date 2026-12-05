module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidefumi Ohsugi, "Quadratic Gröbner bases
   for cut ideals of cycles and ring graphs", arXiv:2609.11512,
   https://arxiv.org/abs/2609.11512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11512.RegularTriangulation

import Mathlib.LinearAlgebra.Projection

/-!
# Flag Property of the Regular Triangulation of $P_n^{\mathrm{even}}$

This module proves that `evenSortRegularTriangulation n` is a flag triangulation of
`evenParityPolytope n`, under standard Lean axioms:

1. **Pairwise even-sorted sets are regular faces (`isRegularLowerFace_of_pairwiseEvenSorted`,
   `mem_faces_of_pairwiseEvenSorted`)**:
   Every nonempty pairwise even-sorted subset $F \subseteq \mathcal{E}_n$ minimizes the
   $H$-weight over rational (and by density, real) convex combinations representing its
   barycenter, yielding a supporting lower-hull face via `exists_supporting_functional_of_isMinOn`
   and `down_closed_isRegularLowerFace`.
2. **Vertex set (`vertices_evenSortRegularTriangulation`)**:
   Every parity vertex $\chi_A$ ($A \in \mathcal{E}_n$) is a vertex of
   `evenSortRegularTriangulation n`.
3. **Flagness (`isFlag_evenSortRegularTriangulation`, `card_minimal_nonface_eq_two`)**:
   Every clique in the 1-skeleton of `evenSortRegularTriangulation n` spans a face, so every
   minimal non-face has cardinality $2$.

## Main declarations

* `Papers.arxiv_2609_11512.isRegularLowerFace_of_pairwiseEvenSorted`,
  `Papers.arxiv_2609_11512.mem_faces_of_pairwiseEvenSorted`.
* `Papers.arxiv_2609_11512.vertices_evenSortRegularTriangulation`.
* `Papers.arxiv_2609_11512.isFlag_evenSortRegularTriangulation`,
  `Papers.arxiv_2609_11512.card_minimal_nonface_eq_two`.

## Source correspondence

* `arXiv:2609.11512v1`, Section 1 (`cor:triangulation`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11512

private theorem exists_isMultisetPairwiseEvenSorted_weight_le {n : ℕ}
    (u : EvenSubset n →₀ ℕ) :
    ∃ u₀ : EvenSubset n →₀ ℕ,
      IsMultisetPairwiseEvenSorted u₀ ∧
      rho u₀ = rho u ∧
      u₀.sum (fun _ k ↦ k) = u.sum (fun _ k ↦ k) ∧
      Finsupp.weight (subsetWeightH n) u₀ ≤ Finsupp.weight (subsetWeightH n) u := by
  classical
  induction hW : Finsupp.weight (subsetWeightH n) u
      using Nat.strong_induction_on generalizing u with
  | ind W ih =>
    by_cases hsorted : IsMultisetPairwiseEvenSorted u
    · exact ⟨u, hsorted, rfl, rfl, hW.le⟩
    · rw [isMultisetPairwiseEvenSorted_iff] at hsorted
      push Not at hsorted
      obtain ⟨A, hAu, B, hBu, hAB⟩ := hsorted
      have hne : A ≠ B := fun h ↦ hAB (h ▸ isEvenSorted_self A)
      have hle_u : Finsupp.single A 1 + Finsupp.single B 1 ≤ u := by
        intro X
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hXA : A = X
        · subst hXA
          simp [Ne.symm hne, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hAu)]
        · by_cases hXB : B = X
          · subst hXB
            simp [hXA, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hBu)]
          · simp [hXA, hXB]
      let r : EvenSubset n →₀ ℕ := u - (Finsupp.single A 1 + Finsupp.single B 1)
      have hu_eq : u = r + (Finsupp.single A 1 + Finsupp.single B 1) :=
        (tsub_add_cancel_of_le hle_u).symm
      let u' : EvenSubset n →₀ ℕ :=
        r + (Finsupp.single (evenSortPair A B).1 1 + Finsupp.single (evenSortPair A B).2 1)
      have hwt_lt : Finsupp.weight (subsetWeightH n) u' < W := by
        rw [← hW, hu_eq]
        simp only [u', map_add, Finsupp.weight_single, one_smul]
        have hmin := evenSort_unique_minimizer_H hAB
        omega
      obtain ⟨u₀, hs₀, hrho₀, hdeg₀, hle₀⟩ := ih _ hwt_lt u' rfl
      refine ⟨u₀, hs₀, ?_, ?_, hle₀.trans (by omega)⟩
      · refine hrho₀.trans ?_
        rw [hu_eq]
        simp only [u', rho_def, map_add, Finsupp.linearCombination_single, one_smul]
        rw [charVec_evenSortPair_add A B]
      · refine hdeg₀.trans ?_
        rw [hu_eq]
        dsimp only [u']
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        simp [Finsupp.sum_single_index]

private theorem barycenter_isMinOn_evalH {n : ℕ} {F : Finset (EvenSubset n)}
    (hFne : F.Nonempty) (hF : IsPairwiseEvenSortedSubset (F : Set (EvenSubset n)))
    (w : EvenSubset n → ℝ) (hw_nonneg : ∀ A : EvenSubset n, 0 ≤ w A)
    (hw_sum : ∑ A : EvenSubset n, w A = 1)
    (hw_eval : ∑ A : EvenSubset n, w A • evenParityVertex n A =
      ∑ A : EvenSubset n, (if A ∈ F then (F.card : ℝ)⁻¹ else 0) • evenParityVertex n A) :
    ∑ A : EvenSubset n, (if A ∈ F then (F.card : ℝ)⁻¹ else 0) * (subsetWeightH n A : ℝ) ≤
      ∑ A : EvenSubset n, w A * (subsetWeightH n A : ℝ) := by
  classical
  let w₀ : EvenSubset n → ℝ := fun A ↦ if A ∈ F then (F.card : ℝ)⁻¹ else 0
  let S : Finset (EvenSubset n) := Finset.univ.filter fun A : EvenSubset n ↦ 0 < w A
  have hS_ne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hw0 : ∀ A : EvenSubset n, w A = 0 := by
      intro A
      have hnot : A ∉ S := hS ▸ Finset.notMem_empty A
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hw_nonneg A)
    have h1 := hw_sum
    simp [hw0] at h1
  have hw_zero_of_notMem : ∀ A : EvenSubset n, A ∉ S → w A = 0 := by
    intro A hA
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hA
    exact le_antisymm hA (hw_nonneg A)
  have hw_S_sum : ∑ A : S, w A.1 = 1 := by
    rw [Finset.sum_coe_sort S w,
      Finset.sum_subset (Finset.subset_univ S) fun A _ hA ↦ hw_zero_of_notMem A hA]
    exact hw_sum
  have hw_S_eval : ∀ i : Fin n,
      ∑ A : S, w A.1 * (charVec A.1.1 i : ℝ) =
        (∑ A ∈ F, (charVec A.1 i : ℝ)) / (F.card : ℝ) := by
    intro i
    have hL : ∑ A : S, w A.1 * (charVec A.1.1 i : ℝ) =
        (∑ A : EvenSubset n, w A • evenParityVertex n A) i := by
      rw [Finset.sum_coe_sort S fun A ↦ w A * (charVec A.1 i : ℝ), Finset.sum_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S)
        (fun A _ hA ↦ by simp [hw_zero_of_notMem A hA])]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      simp [charVec_apply, evenParityVertex_apply, smul_eq_mul]
    have hR : (∑ A : EvenSubset n, w₀ A • evenParityVertex n A) i =
        (∑ A ∈ F, (charVec A.1 i : ℝ)) / (F.card : ℝ) := by
      rw [Finset.sum_apply, ← Finset.sum_subset (Finset.subset_univ F)
        (fun A _ hA ↦ by simp [w₀, hA])]
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      simp [w₀, hA, charVec_apply, evenParityVertex_apply, smul_eq_mul, mul_comm]
    rw [hL, show (∑ A : EvenSubset n, w A • evenParityVertex n A) =
      ∑ A : EvenSubset n, w₀ A • evenParityVertex n A from hw_eval, hR]
  let L : (S → ℚ) →ₗ[ℚ] ((Fin n → ℚ) × ℚ) :=
    { toFun := fun q ↦ (fun i ↦ ∑ A : S, q A * (charVec A.1.1 i : ℚ), ∑ A : S, q A)
      map_add' := fun u v ↦ Prod.ext
        (funext fun i ↦ by simp only [Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
        (by simp only [Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib])
      map_smul' := fun c u ↦ Prod.ext
        (funext fun i ↦ by
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun A _ ↦ by ring)
        (by
          simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]) }
  let b₀ : (Fin n → ℚ) × ℚ := (fun i ↦ (∑ A ∈ F, (charVec A.1 i : ℚ)) / (F.card : ℚ), 1)
  have hb₀_mem : b₀ ∈ LinearMap.range L := by
    by_contra hb₀
    let M := LinearMap.range L
    have hmk_ne : M.mkQ b₀ ≠ 0 := fun h ↦ hb₀ ((Submodule.Quotient.mk_eq_zero M).mp h)
    let f : ℚ →ₗ[ℚ] ((Fin n → ℚ) × ℚ) ⧸ M := LinearMap.toSpanSingleton ℚ _ (M.mkQ b₀)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h0 : (a - b) • M.mkQ b₀ = 0 := by
        have hsub := congrArg (· - f b) hab
        rw [sub_self, ← map_sub] at hsub
        simpa [f, LinearMap.toSpanSingleton_apply] using hsub
      rcases smul_eq_zero.mp h0 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hmk_ne
    obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf_inj)
    let ℓ : ((Fin n → ℚ) × ℚ) →ₗ[ℚ] ℚ := φ.comp M.mkQ
    have hℓ_b₀ : ℓ b₀ = 1 := by
      have h1 := LinearMap.congr_fun hφ (1 : ℚ)
      simpa [ℓ, f] using h1
    have hℓ_L : ∀ q : S → ℚ, ℓ (L q) = 0 := fun q ↦ by
      have hmem : L q ∈ LinearMap.ker M.mkQ := by
        rw [Submodule.ker_mkQ]; exact ⟨q, rfl⟩
      simp [ℓ, LinearMap.mem_ker.mp hmem]
    let α : Fin n → ℚ := fun i ↦ ℓ (Pi.single i 1, 0)
    let β : ℚ := ℓ (0, 1)
    have hℓ_eval : ∀ (y : Fin n → ℚ) (t : ℚ),
        ℓ (y, t) = (∑ i : Fin n, α i * y i) + β * t := by
      intro y t
      have hdecomp : (y, t) =
          (∑ i : Fin n, y i • (Pi.single i (1 : ℚ), (0 : ℚ))) + t • ((0 : Fin n → ℚ), (1 : ℚ)) := by
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · simp only [Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst,
            Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Pi.zero_apply, add_zero]
          rw [Finset.sum_eq_single i
              (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj)
              (fun hi ↦ absurd (Finset.mem_univ i) hi),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
            Finset.sum_const_zero, zero_add, mul_one]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_smul, smul_eq_mul, mul_comm t β]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm (y i)]
    have hzero_S : ∀ B : S, (∑ i : Fin n, α i * (charVec B.1.1 i : ℚ)) + β = 0 := by
      intro B
      have hLB : L (Pi.single B (1 : ℚ)) = (fun i ↦ (charVec B.1.1 i : ℚ), (1 : ℚ)) := by
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_mul, one_mul,
            zero_mul]
          rw [Finset.sum_eq_single B
              (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx)
              (fun hB ↦ absurd (Finset.mem_univ B) hB),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
      have h0 := hℓ_L (Pi.single B 1)
      rw [hLB, hℓ_eval, mul_one] at h0
      exact h0
    have hsum_zero : (∑ i : Fin n, (α i : ℝ) * (b₀.1 i : ℝ)) + (β : ℝ) = 0 := by
      have hB_real : ∀ B : S,
          w B.1 * ((∑ i : Fin n, (α i : ℝ) * (charVec B.1.1 i : ℝ)) + (β : ℝ)) = 0 := by
        intro B
        have hcast := congrArg (Rat.cast : ℚ → ℝ) (hzero_S B)
        push_cast at hcast
        rw [hcast, mul_zero]
      have hsum := Finset.sum_eq_zero fun B (_ : B ∈ Finset.univ) ↦ hB_real B
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_S_sum, one_mul] at hsum
      have hswap : (∑ B : S, w B.1 * ∑ i : Fin n, (α i : ℝ) * (charVec B.1.1 i : ℝ)) =
          ∑ i : Fin n, (α i : ℝ) * (b₀.1 i : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hterm : (∑ B : S, w B.1 * ((α i : ℝ) * (charVec B.1.1 i : ℝ))) =
            (α i : ℝ) * ∑ B : S, w B.1 * (charVec B.1.1 i : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun B _ ↦ by ring
        rw [hterm, hw_S_eval i]
        dsimp only [b₀]
        push_cast
        rfl
      rwa [hswap] at hsum
    have hsum_one : (∑ i : Fin n, (α i : ℝ) * (b₀.1 i : ℝ)) + (β : ℝ) = 1 := by
      have hcast := congrArg (Rat.cast : ℚ → ℝ) hℓ_b₀
      rw [hℓ_eval, mul_one] at hcast
      dsimp only [b₀] at hcast ⊢
      push_cast at hcast ⊢
      exact hcast
    linarith
  obtain ⟨q₀, hq₀⟩ := hb₀_mem
  let K : Submodule ℚ (S → ℚ) := LinearMap.ker L
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  let P₀ : (S → ℚ) →ₗ[ℚ] K :=
    LinearMap.linearProjOfIsCompl C K.subtype K.injective_subtype
      (by simpa [Submodule.range_subtype] using hKC)
  let P : (S → ℚ) →ₗ[ℚ] (S → ℚ) := K.subtype.comp P₀
  have hLP : ∀ u : S → ℚ, L (P u) = 0 := fun u ↦ (P₀ u).2
  have hsubC : ∀ u : S → ℚ, u - P u ∈ C := by
    intro u
    rw [← LinearMap.ker_linearProjOfIsCompl C K.subtype K.injective_subtype
      (by simpa [Submodule.range_subtype] using hKC)]
    change P₀ (u - K.subtype (P₀ u)) = 0
    rw [map_sub, LinearMap.linearProjOfIsCompl_apply_left, sub_self]
  have hLC_inj : LinearMap.ker (L.domRestrict C) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨c, hcC⟩ hcL
    rw [LinearMap.mem_ker] at hcL
    have hcK : c ∈ K := hcL
    have hcKC : c ∈ K ⊓ C := ⟨hcK, hcC⟩
    rw [hKC.inf_eq_bot] at hcKC
    exact Subtype.ext hcKC
  obtain ⟨Q₀, hQ₀⟩ := LinearMap.exists_leftInverse_of_injective (L.domRestrict C) hLC_inj
  let Q : ((Fin n → ℚ) × ℚ) →ₗ[ℚ] (S → ℚ) := C.subtype.comp Q₀
  have hQL : ∀ u : S → ℚ, Q (L u) = u - P u := by
    intro u
    have hsplit : L u = L (P u) + L (u - P u) := by
      rw [← map_add, add_sub_cancel]
    rw [hsplit, hLP u, zero_add]
    have hres : L (u - P u) = (L.domRestrict C) ⟨u - P u, hsubC u⟩ := rfl
    rw [hres]
    exact congrArg Subtype.val (LinearMap.congr_fun hQ₀ ⟨u - P u, hsubC u⟩)
  let pMat : S → S → ℚ := fun A B ↦ P (Pi.single B 1) A
  let qCoord : S → Fin n → ℚ := fun A i ↦ Q (Pi.single i 1, 0) A
  let qConst : S → ℚ := fun A ↦ Q (0, 1) A
  have hpMat_vec : ∀ (B : S) (i : Fin n), ∑ A : S, pMat A B * (charVec A.1.1 i : ℚ) = 0 := by
    intro B i
    exact congrFun (congrArg Prod.fst (hLP (Pi.single B 1))) i
  have hpMat_sum : ∀ B : S, ∑ A : S, pMat A B = 0 := fun B ↦
    congrArg Prod.snd (hLP (Pi.single B 1))
  have hPQ_id : ∀ A B : S,
      (∑ i : Fin n, qCoord A i * (charVec B.1.1 i : ℚ)) + qConst A =
        (if A = B then 1 else 0) - pMat A B := by
    intro A B
    have hLB : L (Pi.single B (1 : ℚ)) =
        (∑ i : Fin n, (charVec B.1.1 i : ℚ) • (Pi.single i (1 : ℚ), (0 : ℚ))) +
          ((0 : Fin n → ℚ), (1 : ℚ)) := by
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Pi.add_apply,
          Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Pi.zero_apply, add_zero]
        rw [Finset.sum_eq_single B
            (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx)
            (fun hB ↦ absurd (Finset.mem_univ B) hB),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          Finset.sum_eq_single i
            (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj)
            (fun hi ↦ absurd (Finset.mem_univ i) hi),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.snd_sum,
          Prod.smul_snd, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add,
          Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hQ := congrFun (hQL (Pi.single B 1)) A
    rw [hLB, map_add, map_sum, Pi.add_apply, Finset.sum_apply, Pi.sub_apply,
      Pi.single_apply] at hQ
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at hQ
    have hsum_comm :
        (∑ i : Fin n, (charVec B.1.1 i : ℚ) * qCoord A i) =
          ∑ i : Fin n, qCoord A i * (charVec B.1.1 i : ℚ) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    dsimp only [qCoord, qConst, pMat]
    rw [← hsum_comm]
    exact hQ
  let v : S → ℝ := fun B ↦ w B.1 - (q₀ B : ℝ)
  have hv_vec : ∀ i : Fin n, ∑ B : S, v B * (charVec B.1.1 i : ℝ) = 0 := by
    intro i
    have hq_i : (∑ B : S, q₀ B * (charVec B.1.1 i : ℚ)) = b₀.1 i :=
      congrFun (congrArg Prod.fst hq₀) i
    have hq_i_real : ∑ B : S, (q₀ B : ℝ) * (charVec B.1.1 i : ℝ) = (b₀.1 i : ℝ) := by
      have hcast := congrArg (Rat.cast : ℚ → ℝ) hq_i
      push_cast at hcast
      exact hcast
    have hw_i : ∑ B : S, w B.1 * (charVec B.1.1 i : ℝ) = (b₀.1 i : ℝ) := by
      rw [hw_S_eval i]
      dsimp only [b₀]
      push_cast
      rfl
    simp_rw [v, sub_mul, Finset.sum_sub_distrib, hw_i, hq_i_real, sub_self]
  have hv_sum : ∑ B : S, v B = 0 := by
    have hq_s : ∑ B : S, q₀ B = 1 := congrArg Prod.snd hq₀
    have hq_s_real : ∑ B : S, (q₀ B : ℝ) = 1 := by exact_mod_cast hq_s
    simp_rw [v, Finset.sum_sub_distrib, hw_S_sum, hq_s_real, sub_self]
  have hv_fix : ∀ A : S, v A = ∑ B : S, (pMat A B : ℝ) * v B := by
    intro A
    have h0 : ∑ B : S, v B *
        ((∑ i : Fin n, (qCoord A i : ℝ) * (charVec B.1.1 i : ℝ)) + (qConst A : ℝ)) = 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hv_sum, zero_mul, add_zero,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmul : (∑ B : S, v B * ((qCoord A i : ℝ) * (charVec B.1.1 i : ℝ))) =
          (qCoord A i : ℝ) * ∑ B : S, v B * (charVec B.1.1 i : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ ↦ by ring
      rw [hmul, hv_vec i, mul_zero]
    have h1 : ∑ B : S, v B *
        ((∑ i : Fin n, (qCoord A i : ℝ) * (charVec B.1.1 i : ℝ)) + (qConst A : ℝ)) =
        v A - ∑ B : S, (pMat A B : ℝ) * v B := by
      have hid_real : ∀ B : S,
          (∑ i : Fin n, (qCoord A i : ℝ) * (charVec B.1.1 i : ℝ)) + (qConst A : ℝ) =
            (if A = B then 1 else 0) - (pMat A B : ℝ) := by
        intro B
        have hcast := congrArg (Rat.cast : ℚ → ℝ) (hPQ_id A B)
        push_cast at hcast
        simpa [apply_ite (Rat.cast : ℚ → ℝ)] using hcast
      simp_rw [hid_real, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single A (fun B _ hBA ↦ by simp [Ne.symm hBA])
          (fun hA ↦ absurd (Finset.mem_univ A) hA)]
        simp
      · refine Finset.sum_congr rfl fun B _ ↦ mul_comm _ _
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hSne_coe : (Finset.univ : Finset S).Nonempty := by
    obtain ⟨A₀, hA₀⟩ := hS_ne
    exact ⟨⟨A₀, hA₀⟩, Finset.mem_univ _⟩
  let m_w : ℝ := (Finset.univ : Finset S).inf' hSne_coe fun A ↦ w A.1
  have hm_w_pos : 0 < m_w := by
    rw [Finset.lt_inf'_iff]
    intro A _
    exact (Finset.mem_filter.mp A.2).2
  let M_P : ℝ := ∑ A : S, ∑ B : S, (|(pMat A B : ℝ)| + 1)
  have hM_P_pos : 0 < M_P := by
    obtain ⟨A₀, _⟩ := hSne_coe
    have hterm : 1 ≤ ∑ B : S, (|(pMat A₀ B : ℝ)| + 1) := by
      have h1 : |(pMat A₀ A₀ : ℝ)| + 1 ≤ ∑ B : S, (|(pMat A₀ B : ℝ)| + 1) :=
        Finset.single_le_sum (f := fun B : S ↦ |(pMat A₀ B : ℝ)| + 1)
          (fun B _ ↦ add_nonneg (abs_nonneg _) zero_le_one) (Finset.mem_univ A₀)
      linarith [abs_nonneg (pMat A₀ A₀ : ℝ)]
    have h2 : ∑ B : S, (|(pMat A₀ B : ℝ)| + 1) ≤ M_P := by
      dsimp only [M_P]
      exact Finset.single_le_sum
        (f := fun A : S ↦ ∑ B : S, (|(pMat A B : ℝ)| + 1))
        (fun A _ ↦ Finset.sum_nonneg fun B _ ↦ add_nonneg (abs_nonneg _) zero_le_one)
        (Finset.mem_univ A₀)
    linarith
  let M_H : ℝ := ∑ A : S, ((subsetWeightH n A.1 : ℝ) + 1)
  have hM_H_pos : 0 < M_H := by
    obtain ⟨A₀, _⟩ := hSne_coe
    have h1 : (subsetWeightH n A₀.1 : ℝ) + 1 ≤ M_H := by
      dsimp only [M_H]
      exact Finset.single_le_sum (f := fun A : S ↦ (subsetWeightH n A.1 : ℝ) + 1)
        (fun A _ ↦ add_nonneg (Nat.cast_nonneg _) zero_le_one) (Finset.mem_univ A₀)
    have h2 : (0 : ℝ) ≤ (subsetWeightH n A₀.1 : ℝ) := Nat.cast_nonneg _
    linarith
  let δ : ℝ := min (m_w / M_P) (ε / (M_P * M_H))
  have hδ_pos : 0 < δ := lt_min (div_pos hm_w_pos hM_P_pos) (div_pos hε (mul_pos hM_P_pos hM_H_pos))
  have hr_ex : ∀ B : S, ∃ r : ℚ, v B - δ < (r : ℝ) ∧ (r : ℝ) < v B + δ := fun B ↦
    exists_rat_btwn (by linarith)
  let r : S → ℚ := fun B ↦ (hr_ex B).choose
  have hr_bound : ∀ B : S, |(r B : ℝ) - v B| ≤ δ := fun B ↦ by
    have hrB := (hr_ex B).choose_spec
    rw [abs_le]
    constructor <;> linarith
  let q : S → ℚ := fun A ↦ q₀ A + ∑ B : S, pMat A B * r B
  have hq_vec : ∀ i : Fin n, ∑ A : S, q A * (charVec A.1.1 i : ℚ) = b₀.1 i := by
    intro i
    have h0 : ∑ A : S, q₀ A * (charVec A.1.1 i : ℚ) = b₀.1 i :=
      congrFun (congrArg Prod.fst hq₀) i
    simp_rw [q, add_mul, Finset.sum_add_distrib, h0]
    have hsum0 : ∑ A : S, (∑ B : S, pMat A B * r B) * (charVec A.1.1 i : ℚ) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      have hfac : ∑ A : S, pMat A B * r B * (charVec A.1.1 i : ℚ) =
          r B * ∑ A : S, pMat A B * (charVec A.1.1 i : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ ↦ by ring
      rw [hfac, hpMat_vec B i, mul_zero]
    rw [hsum0, add_zero]
  have hq_sum : ∑ A : S, q A = 1 := by
    have h0 : ∑ A : S, q₀ A = 1 := congrArg Prod.snd hq₀
    simp_rw [q, Finset.sum_add_distrib, h0]
    have hsum0 : ∑ A : S, ∑ B : S, pMat A B * r B = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      rw [← Finset.sum_mul, hpMat_sum B, zero_mul]
    rw [hsum0, add_zero]
  have hq_err : ∀ A : S, |(q A : ℝ) - w A.1| ≤ M_P * δ := by
    intro A
    have hdiff : (q A : ℝ) - w A.1 = ∑ B : S, (pMat A B : ℝ) * ((r B : ℝ) - v B) := by
      have hqA_real : (q A : ℝ) = (q₀ A : ℝ) + ∑ B : S, (pMat A B : ℝ) * (r B : ℝ) := by
        dsimp only [q]; push_cast; rfl
      rw [hqA_real, show w A.1 = (q₀ A : ℝ) + v A by dsimp only [v]; ring, hv_fix A]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    calc |∑ B : S, (pMat A B : ℝ) * ((r B : ℝ) - v B)|
        ≤ ∑ B : S, |(pMat A B : ℝ) * ((r B : ℝ) - v B)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ B : S, |(pMat A B : ℝ)| * |(r B : ℝ) - v B| := by
          refine Finset.sum_congr rfl fun B _ ↦ abs_mul _ _
      _ ≤ ∑ B : S, (|(pMat A B : ℝ)| + 1) * δ := by
          refine Finset.sum_le_sum fun B _ ↦ ?_
          exact mul_le_mul (by linarith) (hr_bound B) (abs_nonneg _)
            (add_nonneg (abs_nonneg _) zero_le_one)
      _ = (∑ B : S, (|(pMat A B : ℝ)| + 1)) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ M_P * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
          dsimp only [M_P]
          exact Finset.single_le_sum
            (f := fun A' : S ↦ ∑ B : S, (|(pMat A' B : ℝ)| + 1))
            (fun A' _ ↦ Finset.sum_nonneg fun B _ ↦ add_nonneg (abs_nonneg _) zero_le_one)
            (Finset.mem_univ A)
  have hq_nonneg : ∀ A : S, 0 ≤ q A := by
    intro A
    have h1 := hq_err A
    have hδ_le : M_P * δ ≤ m_w := by
      calc M_P * δ ≤ M_P * (m_w / M_P) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hM_P_pos.le
        _ = m_w := mul_div_cancel₀ m_w hM_P_pos.ne'
    have hmw_le : m_w ≤ w A.1 := Finset.inf'_le _ (Finset.mem_univ A)
    have hpos : (0 : ℝ) ≤ (q A : ℝ) := by
      have := (abs_le.mp h1).1
      linarith
    exact Rat.cast_nonneg.mp hpos
  let denProd : ℕ := ∏ B : S, (q B).den
  have hdenProd_pos : 0 < denProd := Finset.prod_pos fun B _ ↦ (q B).den_pos
  have hFcard_pos : 0 < F.card := hFne.card_pos
  let D : ℕ := F.card * denProd
  have hD_pos : 0 < D := Nat.mul_pos hFcard_pos hdenProd_pos
  let c_nat : S → ℕ := fun A ↦ (q A).num.toNat * (D / (q A).den)
  have hc_cast : ∀ A : S, (c_nat A : ℚ) = (D : ℚ) * q A := by
    intro A
    have hnum_nonneg : 0 ≤ (q A).num := Rat.num_nonneg.mpr (hq_nonneg A)
    have hden_dvd : (q A).den ∣ D := dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ A)) F.card
    have hd_ne : ((q A).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q A).den_ne_zero
    have hdiv : ((D / (q A).den : ℕ) : ℚ) = (D : ℚ) / ((q A).den : ℚ) := by
      obtain ⟨k, hk⟩ := hden_dvd
      rw [hk, Nat.mul_div_cancel_left k (q A).den_pos]
      push_cast
      field_simp [hd_ne]
    have hnt : ((q A).num.toNat : ℚ) = ((q A).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    dsimp only [c_nat]
    rw [Nat.cast_mul, hnt, hdiv]
    calc ((q A).num : ℚ) * ((D : ℚ) / ((q A).den : ℚ))
        = (D : ℚ) * (((q A).num : ℚ) / ((q A).den : ℚ)) := by ring
      _ = (D : ℚ) * q A := by rw [Rat.num_div_den]
  let u : EvenSubset n →₀ ℕ := ∑ A : S, Finsupp.single A.1 (c_nat A)
  let vF : EvenSubset n →₀ ℕ := ∑ A ∈ F, Finsupp.single A denProd
  have hF_sorted : IsMultisetPairwiseEvenSorted vF := by
    rw [isMultisetPairwiseEvenSorted_iff]
    intro X hX Y hY
    have hmem (Z : EvenSubset n) (hZ : Z ∈ vF.support) : Z ∈ F := by
      rw [Finsupp.mem_support_iff] at hZ
      by_contra hZF
      have hvZ : vF Z = 0 := by
        dsimp only [vF]
        have hsum_apply : ∀ s : Finset (EvenSubset n),
            (∑ A ∈ s, Finsupp.single A denProd) Z = ∑ A ∈ s, (Finsupp.single A denProd) Z := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha _ => simp [Finset.sum_insert ha]
        rw [hsum_apply]
        exact Finset.sum_eq_zero fun A hAF ↦ by
          rw [Finsupp.single_apply, ite_eq_right_iff]
          intro h
          exact absurd (h ▸ hAF) hZF
      exact hZ hvZ
    exact (isPairwiseEvenSortedSubset_iff _).mp hF X (hmem X hX) Y (hmem Y hY)
  have hrho_uv : rho u = rho vF := by
    ext i
    have hfin_apply : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin n →₀ ℕ)) (j : Fin n),
        (∑ x ∈ s, f x) j = ∑ x ∈ s, f x j := by
      intro ι s f j; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    have hu_i : (rho u i : ℚ) = ∑ A : S, (c_nat A : ℚ) * (charVec A.1.1 i : ℚ) := by
      simp only [u, rho_def, map_sum, Finsupp.linearCombination_single]
      rw [hfin_apply Finset.univ (fun A : S ↦ c_nat A • charVec A.1.1) i]
      simp [Nat.cast_sum, smul_eq_mul]
    have hv_i : (rho vF i : ℚ) = ∑ A ∈ F, (denProd : ℚ) * (charVec A.1 i : ℚ) := by
      simp only [vF, rho_def, map_sum, Finsupp.linearCombination_single]
      rw [hfin_apply F (fun A : EvenSubset n ↦ denProd • charVec A.1) i]
      simp [Nat.cast_sum, smul_eq_mul]
    have hq_i_D : (D : ℚ) * b₀.1 i = ∑ A ∈ F, (denProd : ℚ) * (charVec A.1 i : ℚ) := by
      dsimp only [b₀, D]
      have hFc_ne : (F.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hFcard_pos.ne'
      push_cast
      rw [mul_comm (F.card : ℚ) (denProd : ℚ), mul_assoc, mul_div_cancel₀ _ hFc_ne,
        Finset.mul_sum]
    have hu_eq_D : (rho u i : ℚ) = (rho vF i : ℚ) := by
      rw [hu_i, hv_i, ← hq_i_D, ← hq_vec i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [hc_cast A, mul_assoc]
    exact Nat.cast_injective hu_eq_D
  have hdeg_uv : u.sum (fun _ k ↦ k) = vF.sum (fun _ k ↦ k) := by
    have hsum_deg : ∀ {ι : Type} (s : Finset ι) (f : ι → EvenSubset n →₀ ℕ),
        (∑ A ∈ s, f A).sum (fun _ k ↦ k) = ∑ A ∈ s, (f A).sum (fun _ k ↦ k) := by
      intro ι s f; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finset.sum_insert ha, ih]
    have hu_d : ((u.sum (fun _ k ↦ k) : ℕ) : ℚ) = (D : ℚ) := by
      have h1 : u.sum (fun _ k ↦ k) = ∑ A : S, c_nat A := by
        dsimp only [u]
        rw [hsum_deg Finset.univ (fun A : S ↦ Finsupp.single A.1 (c_nat A))]
        exact Finset.sum_congr rfl fun A _ ↦ by simp [Finsupp.sum_single_index]
      rw [h1, Nat.cast_sum]
      simp_rw [hc_cast]
      rw [← Finset.mul_sum, hq_sum, mul_one]
    have hv_d : ((vF.sum (fun _ k ↦ k) : ℕ) : ℚ) = (D : ℚ) := by
      have h1 : vF.sum (fun _ k ↦ k) = ∑ _ ∈ F, denProd := by
        dsimp only [vF]
        rw [hsum_deg F (fun A : EvenSubset n ↦ Finsupp.single A denProd)]
        exact Finset.sum_congr rfl fun A _ ↦ by simp [Finsupp.sum_single_index]
      rw [h1, Finset.sum_const, smul_eq_mul]
    exact Nat.cast_injective (R := ℚ) (hu_d.trans hv_d.symm)
  obtain ⟨u₀, hs₀, hrho₀, hdeg₀, hwt₀⟩ := exists_isMultisetPairwiseEvenSorted_weight_le u
  have hu₀_eq : u₀ = vF :=
    eq_of_isMultisetPairwiseEvenSorted_of_rho_eq hs₀ hF_sorted
      (hrho₀.trans hrho_uv) (hdeg₀.trans hdeg_uv)
  have hwt_le : Finsupp.weight (subsetWeightH n) vF ≤ Finsupp.weight (subsetWeightH n) u :=
    hu₀_eq ▸ hwt₀
  have hwt_vF : (Finsupp.weight (subsetWeightH n) vF : ℝ) =
      (D : ℝ) * ∑ A : EvenSubset n, w₀ A * (subsetWeightH n A : ℝ) := by
    have hw_vF : Finsupp.weight (subsetWeightH n) vF =
        ∑ A ∈ F, denProd * subsetWeightH n A := by
      simp only [vF, map_sum, Finsupp.weight_single, smul_eq_mul]
    rw [hw_vF, Nat.cast_sum]
    have hFc_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFcard_pos.ne'
    have hw0_sum : ∑ A : EvenSubset n, w₀ A * (subsetWeightH n A : ℝ) =
        (∑ A ∈ F, (subsetWeightH n A : ℝ)) / (F.card : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ F) fun A _ hA ↦ by simp [w₀, hA],
        div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      simp [w₀, hA, mul_comm]
    rw [hw0_sum, show (D : ℝ) = (denProd : ℝ) * (F.card : ℝ) by
      dsimp only [D]; push_cast; ring, mul_assoc, mul_div_cancel₀ _ hFc_ne, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by push_cast; ring
  have hwt_u : (Finsupp.weight (subsetWeightH n) u : ℝ) =
      (D : ℝ) * ∑ A : S, (q A : ℝ) * (subsetWeightH n A.1 : ℝ) := by
    have hw_u : Finsupp.weight (subsetWeightH n) u =
        ∑ A : S, c_nat A * subsetWeightH n A.1 := by
      simp only [u, map_sum, Finsupp.weight_single, smul_eq_mul]
    rw [hw_u, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hc_real : (c_nat A : ℝ) = (D : ℝ) * (q A : ℝ) := by
      have hcast := congrArg (Rat.cast : ℚ → ℝ) (hc_cast A)
      push_cast at hcast
      exact hcast
    rw [Nat.cast_mul, hc_real, mul_assoc]
  have hwt_real : ∑ A : EvenSubset n, w₀ A * (subsetWeightH n A : ℝ) ≤
      ∑ A : S, (q A : ℝ) * (subsetWeightH n A.1 : ℝ) := by
    have hD_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hle_D : (D : ℝ) * ∑ A : EvenSubset n, w₀ A * (subsetWeightH n A : ℝ) ≤
        (D : ℝ) * ∑ A : S, (q A : ℝ) * (subsetWeightH n A.1 : ℝ) := by
      rw [← hwt_vF, ← hwt_u]
      exact_mod_cast hwt_le
    exact le_of_mul_le_mul_left hle_D hD_real
  have hdiff_H : ∑ A : S, (q A : ℝ) * (subsetWeightH n A.1 : ℝ) -
      ∑ A : EvenSubset n, w A * (subsetWeightH n A : ℝ) ≤ ε := by
    have hw_S_H : ∑ A : EvenSubset n, w A * (subsetWeightH n A : ℝ) =
        ∑ A : S, w A.1 * (subsetWeightH n A.1 : ℝ) := by
      rw [Finset.sum_coe_sort S fun A ↦ w A * (subsetWeightH n A : ℝ)]
      exact (Finset.sum_subset (Finset.subset_univ S)
        (fun A _ hA ↦ by simp [hw_zero_of_notMem A hA])).symm
    rw [hw_S_H, ← Finset.sum_sub_distrib]
    calc ∑ A : S, ((q A : ℝ) * (subsetWeightH n A.1 : ℝ) -
            w A.1 * (subsetWeightH n A.1 : ℝ))
        ≤ ∑ A : S, |(q A : ℝ) - w A.1| * (subsetWeightH n A.1 : ℝ) := by
          refine Finset.sum_le_sum fun A _ ↦ ?_
          rw [← sub_mul]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ ∑ A : S, (M_P * δ) * ((subsetWeightH n A.1 : ℝ) + 1) := by
          refine Finset.sum_le_sum fun A _ ↦ ?_
          exact mul_le_mul (hq_err A) (by linarith) (Nat.cast_nonneg _)
            (mul_nonneg hM_P_pos.le hδ_pos.le)
      _ = (M_P * δ) * M_H := (Finset.mul_sum _ _ _).symm
      _ ≤ ε := by
          calc (M_P * δ) * M_H = (M_P * M_H) * δ := by ring
            _ ≤ (M_P * M_H) * (ε / (M_P * M_H)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _)
                  (mul_nonneg hM_P_pos.le hM_H_pos.le)
            _ = ε := mul_div_cancel₀ ε (mul_pos hM_P_pos hM_H_pos).ne'
  linarith

/-- Every nonempty pairwise even-sorted finite subset $F \subseteq \mathcal{E}_n$ defines a
regular lower-hull face `F.image (evenParityVertex n)` of $H$. -/
theorem isRegularLowerFace_of_pairwiseEvenSorted {n : ℕ} {F : Finset (EvenSubset n)}
    (hFne : F.Nonempty) (hF : IsPairwiseEvenSortedSubset (F : Set (EvenSubset n))) :
    IsRegularLowerFace n (F.image (evenParityVertex n)) := by
  classical
  let w₀ : EvenSubset n → ℝ := fun A ↦ if A ∈ F then (F.card : ℝ)⁻¹ else 0
  let x₀ : Fin n → ℝ := ∑ A : EvenSubset n, w₀ A • evenParityVertex n A
  have hw₀_nonneg : ∀ A : EvenSubset n, 0 ≤ w₀ A := fun A ↦ by
    dsimp only [w₀]; split_ifs <;> positivity
  have hw₀_sum : ∑ A : EvenSubset n, w₀ A = 1 := by
    dsimp only [w₀]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hFne.card_pos.ne')
  obtain ⟨ψ, c, hle_all, hsupp_eq⟩ :=
    exists_supporting_functional_of_isMinOn x₀ w₀ hw₀_nonneg hw₀_sum rfl
      (barycenter_isMinOn_evalH hFne hF)
  let sFace : Finset (Fin n → ℝ) :=
    (Finset.univ.filter fun A : EvenSubset n ↦
      ψ (evenParityVertex n A) + c = (subsetWeightH n A : ℝ)).image (evenParityVertex n)
  have hsFace_reg : IsRegularLowerFace n sFace := by
    refine (isRegularLowerFace_iff _).mpr ⟨?_, ψ, c, hle_all, fun A ↦ ?_⟩
    · intro y hy
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rw [evenParityVertexSet_def]; exact ⟨A, rfl⟩
    · simp only [sFace, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨B, hB, hBA⟩ ↦ (evenParityVertex_injective n hBA) ▸ hB,
        fun hA ↦ ⟨A, hA, rfl⟩⟩
  have hsub : F.image (evenParityVertex n) ⊆ sFace := by
    intro y hy
    obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, ?_⟩, rfl⟩
    refine hsupp_eq A ?_
    simp [w₀, hAF, hFne.card_pos.ne']
  exact down_closed_isRegularLowerFace n hsub hsFace_reg

/-- Every nonempty pairwise even-sorted subset of $\mathcal{E}_n$ defines a face of
`evenSortRegularTriangulation n`. -/
theorem mem_faces_of_pairwiseEvenSorted {n : ℕ} {F : Finset (EvenSubset n)}
    (hFne : F.Nonempty) (hF : IsPairwiseEvenSortedSubset (F : Set (EvenSubset n))) :
    F.image (evenParityVertex n) ∈ (evenSortRegularTriangulation n).faces :=
  (mem_faces_evenSortRegularTriangulation_iff n).mpr
    ⟨isRegularLowerFace_of_pairwiseEvenSorted hFne hF, hFne.image _⟩

/-- The vertex set of `evenSortRegularTriangulation n` is precisely `evenParityVertexSet n`. -/
theorem vertices_evenSortRegularTriangulation (n : ℕ) :
    (evenSortRegularTriangulation n).vertices = evenParityVertexSet n := by
  ext x
  rw [Geometry.SimplicialComplex.mem_vertices, mem_faces_evenSortRegularTriangulation_iff]
  constructor
  · rintro ⟨hs, _⟩
    exact hs.subset (Finset.mem_singleton_self x)
  · intro hx
    rw [evenParityVertexSet_def] at hx
    rcases hx with ⟨A, rfl⟩
    have hpair :
        IsPairwiseEvenSortedSubset (({A} : Finset (EvenSubset n)) : Set (EvenSubset n)) := by
      rw [isPairwiseEvenSortedSubset_iff]
      intro U hU V hV
      rw [Finset.mem_coe, Finset.mem_singleton] at hU hV
      rw [hU, hV]
      exact isEvenSorted_self A
    exact ⟨by simpa [Finset.image_singleton] using
      isRegularLowerFace_of_pairwiseEvenSorted (Finset.singleton_nonempty A) hpair,
      Finset.singleton_nonempty _⟩

/-- `evenSortRegularTriangulation n` is a **flag triangulation**: any nonempty subset of its
vertices whose every $2$-element subset is a face is itself a face. -/
theorem isFlag_evenSortRegularTriangulation (n : ℕ) {s : Finset (Fin n → ℝ)}
    (hs_ne : s.Nonempty)
    (hs_sub : (s : Set (Fin n → ℝ)) ⊆ (evenSortRegularTriangulation n).vertices)
    (hpairs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      ({x, y} : Finset (Fin n → ℝ)) ∈ (evenSortRegularTriangulation n).faces) :
    s ∈ (evenSortRegularTriangulation n).faces := by
  classical
  rw [vertices_evenSortRegularTriangulation, evenParityVertexSet_def] at hs_sub
  let F : Finset (EvenSubset n) :=
    Finset.univ.filter fun A : EvenSubset n ↦ evenParityVertex n A ∈ s
  have hF_img : F.image (evenParityVertex n) = s := by
    ext x
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, hA, rfl⟩; exact hA
    · intro hx
      obtain ⟨A, rfl⟩ := hs_sub hx
      exact ⟨A, hx, rfl⟩
  have hF_ne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hs_ne
    obtain ⟨A, rfl⟩ := hs_sub hx
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hx⟩⟩
  have hF_pair : IsPairwiseEvenSortedSubset (F : Set (EvenSubset n)) := by
    rw [isPairwiseEvenSortedSubset_iff]
    intro A hA B hB
    by_cases hAB : A = B
    · rw [hAB]; exact isEvenSorted_self B
    · have hxA : evenParityVertex n A ∈ s := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      have hxB : evenParityVertex n B ∈ s := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
      have hne : evenParityVertex n A ≠ evenParityVertex n B :=
        fun h ↦ hAB (evenParityVertex_injective n h)
      have hface := pairwiseEvenSorted_of_mem_evenSortRegularTriangulation n
        (hpairs _ hxA _ hxB hne)
      rw [isPairwiseEvenSortedSubset_iff] at hface
      exact hface A (by simp) B (by simp)
  rw [← hF_img]
  exact mem_faces_of_pairwiseEvenSorted hF_ne hF_pair

/-- Every minimal non-face of `evenSortRegularTriangulation n` on `evenParityVertexSet n` has
cardinality $2$. -/
theorem card_minimal_nonface_eq_two (n : ℕ) {s : Finset (Fin n → ℝ)}
    (hs_ne : s.Nonempty)
    (hs_sub : (s : Set (Fin n → ℝ)) ⊆ (evenSortRegularTriangulation n).vertices)
    (hs_not : s ∉ (evenSortRegularTriangulation n).faces)
    (hs_min : ∀ t : Finset (Fin n → ℝ), t ⊂ s → t.Nonempty →
      t ∈ (evenSortRegularTriangulation n).faces) :
    s.card = 2 := by
  by_contra hne2
  have hpos : 0 < s.card := hs_ne.card_pos
  have hne1 : s.card ≠ 1 := by
    intro hc1
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    exact hs_not
      ((Geometry.SimplicialComplex.mem_vertices).mp (hs_sub (Finset.mem_singleton_self x)))
  have hge3 : 3 ≤ s.card := by omega
  apply hs_not
  refine isFlag_evenSortRegularTriangulation n hs_ne hs_sub fun x hx y hy hxy ↦ ?_
  have hsub : ({x, y} : Finset (Fin n → ℝ)) ⊂ s := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩, fun heq ↦ ?_⟩
    have hc : ({x, y} : Finset (Fin n → ℝ)).card = 2 := Finset.card_pair hxy
    rw [heq] at hc
    omega
  exact hs_min {x, y} hsub (Finset.insert_nonempty x {y})

end Papers.arxiv_2609_11512
