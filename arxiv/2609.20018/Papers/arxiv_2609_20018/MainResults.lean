module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Cao, Bin Zhou, Guang-Ren Duan,
   "Determination of the output injection of invertible linear systems for guaranteeing a
   regular relative degree", arXiv:2609.20018, https://arxiv.org/abs/2609.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MimoRelativeDegree
public import PaperLib.Optimization.Control.MimoInvertibility
public import PaperLib.Optimization.Control.MimoOutputTransform
public import Papers.arxiv_2609_20018.BlockSlice
public import Papers.arxiv_2609_20018.Operators
public import Papers.arxiv_2609_20018.CaseLowIndex
public import Papers.arxiv_2609_20018.Preparation

/-!
# Main Results for Minimal Invertibility Index `n_i^* ≥ 3`

This module formalizes the main theorems of Section 3.2 (with proofs from Sections 5.2 and 5.3)
of Cao, Zhou, and Duan (*Determination of the output injection of invertible linear systems for
guaranteeing a regular relative degree*, `arXiv:2609.20018`):

1. **Markov block upper-triangularization (`markov_row_eq_hBlock_of_luenbergerCondition`)**:
   Under `LuenbergerCondition`, the closed-loop Markov parameters
   `R₁ * C * (A + L * C) ^ j * B` vanish on all block rows `r > j` and equal `H j` on row `j`.
2. **Theorem 2 (`hasRegularRelativeDegree_add_mul_right_iff_luenbergerCondition`)**:
   When `3 ≤ nSharp A B C`, an invertible output transformation `Ty` making
   `(A + L * C, B, Ty * C)` have regular relative degree exists if and only if `L` satisfies the
   linear matrix equations `LuenbergerCondition`. We also provide the existential instantiation
   `exists_luenbergerCondition_of_isInvertibleMimoSystem` over any infinite field.
3. **Theorem 3 (`hasRegularRelativeDegree_add_mul_right_mul_left_iff`)**:
   Whenever `L` satisfies `LuenbergerCondition` (in particular for `3 ≤ nSharp A B C`), an
   invertible `Ty` makes `(A + L * C, B, Ty * C)` have regular relative degree if and only if
   `Ty = P_σ * U * R₁` for a permutation matrix `P_σ` and an invertible block upper-triangular
   matrix `U` with block sizes `ψ`.
4. **Proposition 5 (`hasRegularRelativeDegree_add_mul_right_iff_of_luenbergerCondition`)**:
   For any two Luenberger gains `L₁, L₂` satisfying `LuenbergerCondition`, the regularity property
   for `(A + L * C, B, Ty * C)` is independent of the choice of gain `L`.
5. **Proposition 6 (`relativeDegree_card_filter_eq_psi`,
   `relativeDegree_card_filter_eq_psi_of_eq`)**:
   For any `L` satisfying `LuenbergerCondition` and valid `Ty = P_σ * U * R₁`, the system
   `(A + L * C, B, Ty * C)` has a unique vector relative degree `r`, taking values in
   `{1, ..., nSharp A B C}` with exact multiplicities `ψ j` at `j + 1`.

## Source correspondence

- `\label{thm: theorem}` (`LAA-submission.tex:1094-1108`, Sections 5.2–5.3):
  `markov_row_eq_hBlock_of_luenbergerCondition`,
  `hasRegularRelativeDegree_add_mul_right_iff_luenbergerCondition`,
  `exists_luenbergerCondition_of_isInvertibleMimoSystem`.
- `\label{thm: theorem solve Ty}` (`LAA-submission.tex:1114-1134`, Section 5.2):
  `hasRegularRelativeDegree_add_mul_right_mul_left_iff`.
- `\label{thm: nsharp=3 Ty L no}` (`LAA-submission.tex:1141-1150`):
  `hasRegularRelativeDegree_add_mul_right_iff_of_luenbergerCondition`.
- `\label{thm: relative degree of (A+LC,B,TyC)}` (`LAA-submission.tex:1164-1176`, Section 5.2):
  `relativeDegree_card_filter_eq_psi`, `relativeDegree_card_filter_eq_psi_of_eq`.

All declarations live in `namespace Papers.arxiv_2609_20018` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2609_20018

open scoped Matrix BigOperators

public section

/-! ### 1. Private Helpers for Block Extraction, Cancellation, and Permutation Matrices -/

private theorem phiSingleExtract_mul_apply_any {k m : ℕ} {α : Type*} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p : Fin k)
    (X : Matrix (Fin m) α K) (a : Fin (ψ p)) (c : α) :
    (phiSingleExtract K ψ hψ p * X) a c =
      X ⟨psiPrefixSum ψ p.1 + a.1, psiSingleOffsetLt hψ p a⟩ c := by
  rw [Matrix.mul_apply,
    Finset.sum_eq_single ⟨psiPrefixSum ψ p.1 + a.1, psiSingleOffsetLt hψ p a⟩]
  · simp
  · intro b _ hb
    have hne : psiPrefixSum ψ p.1 + a.1 ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private theorem mul_ocm_apply {n m i : ℕ} {K : Type*} [Semiring K]
    (A₀ : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (T : Matrix (Fin m) (Fin m) K)
    (r : Fin m) (q : Fin i) (c : Fin m) :
    (T * Matrix.outputControllabilityMatrix A₀ B C i) r (q, c) =
      (T * C * A₀ ^ q.1 * B) r c := by
  rw [Matrix.mul_apply,
    show T * C * A₀ ^ q.1 * B = T * (C * A₀ ^ q.1 * B) by simp only [Matrix.mul_assoc],
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.outputControllabilityMatrix_apply]

private theorem phiSingleExtract_mul_ocm {n m k i : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p : Fin k)
    (T : Matrix (Fin m) (Fin m) K) (A₀ : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (C : Matrix (Fin m) (Fin n) K)
    (a : Fin (ψ p)) (q : Fin i) (c : Fin m) :
    (phiSingleExtract K ψ hψ p * (T * Matrix.outputControllabilityMatrix A₀ B C i)) a (q, c) =
      (phiSingleExtract K ψ hψ p * (T * C * A₀ ^ q.1 * B)) a c := by
  rw [phiSingleExtract_mul_apply_any, phiSingleExtract_mul_apply, mul_ocm_apply]

private theorem luenberger_cancel_right_stackBlocks {k m d : ℕ} {K : Type*} [CommRing K]
    {ψ : Fin k → ℕ} {hψ : ∑ r, ψ r = m}
    {H : ∀ r : Fin k, Matrix (Fin (ψ r)) (Fin m) K}
    (hH_det : IsUnit (stackBlocks ψ hψ H).det)
    (M : ∀ r : Fin k, Matrix (Fin d) (Fin (ψ r)) K)
    (hsum : ∑ r : Fin k, M r * H r = 0) :
    ∀ r : Fin k, M r = 0 := by
  let S := stackBlocks ψ hψ H
  have hfac : (∑ r : Fin k, M r * phiSingleExtract K ψ hψ r) * S = 0 := by
    calc
      (∑ r : Fin k, M r * phiSingleExtract K ψ hψ r) * S
          = ∑ r : Fin k, M r * (phiSingleExtract K ψ hψ r * S) := by
            simp only [Matrix.sum_mul, Matrix.mul_assoc]
      _ = ∑ r : Fin k, M r * H r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [phiSingleExtract_mul_stackBlocks]
      _ = 0 := hsum
  have hzero : ∑ r : Fin k, M r * phiSingleExtract K ψ hψ r = 0 := by
    calc
      ∑ r : Fin k, M r * phiSingleExtract K ψ hψ r
          = (∑ r : Fin k, M r * phiSingleExtract K ψ hψ r) * (S * S⁻¹) := by
            rw [Matrix.mul_nonsing_inv S hH_det, Matrix.mul_one]
      _ = ((∑ r : Fin k, M r * phiSingleExtract K ψ hψ r) * S) * S⁻¹ := by
            rw [Matrix.mul_assoc]
      _ = 0 := by rw [hfac, Matrix.zero_mul]
  intro r₀
  have hmul_psi :
      (∑ r : Fin k, M r * phiSingleExtract K ψ hψ r) * psiExtract K ψ hψ r₀ = 0 := by
    rw [hzero, Matrix.zero_mul]
  rw [Matrix.sum_mul, Finset.sum_eq_single r₀] at hmul_psi
  · rw [Matrix.mul_assoc, phiSingleExtract_mul_psiExtract_self, Matrix.mul_one] at hmul_psi
    exact hmul_psi
  · intro r _ hr
    rw [Matrix.mul_assoc, phiSingleExtract_mul_psiExtract_of_ne K ψ hψ hr, Matrix.mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ r₀))

private theorem isUnit_det_permMat {m : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin m)) :
    IsUnit ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id).det := by
  have hmul : ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) *
      ((1 : Matrix (Fin m) (Fin m) K).submatrix σ.symm id) = 1 := by
    ext a c
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
    · simp [Matrix.one_apply]
    · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
    · intro hm; exact False.elim (hm (Finset.mem_univ (σ a)))
  exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hmul, Matrix.det_one])

private theorem permMat_mul_apply {m : ℕ} {α : Type*} {K : Type*} [Semiring K]
    (σ : Equiv.Perm (Fin m)) (X : Matrix (Fin m) α K) (r : Fin m) (c : α) :
    (((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) * X) r c = X (σ r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
  · simp [Matrix.one_apply]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact False.elim (hm (Finset.mem_univ (σ r)))

private theorem sum_fin_prefix_eq_psiPrefixSum {k : ℕ} (ψ : Fin k → ℕ)
    {q : ℕ} (hq : q ≤ k) :
    ∑ j : Fin q, ψ ⟨j.1, lt_of_lt_of_le j.2 hq⟩ = psiPrefixSum ψ q := by
  rw [psiPrefixSum_def]
  refine Finset.sum_nbij (fun j : Fin q ↦ ⟨j.1, lt_of_lt_of_le j.2 hq⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  exact ⟨⟨r.1, hr⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-! ### 2. Sufficiency: Closed-Loop Markov Block Upper-Triangularization -/

/-- Under the Luenberger linear matrix equations `LuenbergerCondition`, each closed-loop Markov
block row `Φ_j R₁ C (A + L C)^j B` equals `H_j` and every strictly lower block row
`Φ_r R₁ C (A + L C)^j B` (`j < r`) vanishes. -/
theorem markov_row_eq_hBlock_of_luenbergerCondition {n m k : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {ψ : Fin k → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) (hinv : IsUnit R₁.det)
    {L : Matrix (Fin n) (Fin m) K} (hL : LuenbergerCondition ψ hψ RBlocks R₁ A C L)
    (j : Fin k) :
    phiSingleExtract K ψ hψ j * (R₁ * C * (A + L * C) ^ j.1 * B) =
        hBlock ψ hψ (fun t ↦ sMatBlock RBlocks R₁ A C L t) F j ∧
      ∀ r : Fin k, j < r →
        phiSingleExtract K ψ hψ r * (R₁ * C * (A + L * C) ^ j.1 * B) = 0 := by
  let A₀ := A + L * C
  let S := fun t ↦ sMatBlock RBlocks R₁ A C L t
  let H := hBlock ψ hψ S F
  have hL_single := (luenbergerCondition_single_iff ψ hψ RBlocks R₁ A C L).mp hL
  have hrec : ∀ (q : ℕ) (hq : q < k),
      phiSingleExtract K ψ hψ ⟨q, hq⟩ * (R₁ * C * A₀ ^ q * B) = H ⟨q, hq⟩ ∧
        ∀ r : Fin k, ⟨q, hq⟩ < r →
          phiSingleExtract K ψ hψ r * (R₁ * C * A₀ ^ q * B) = 0 := by
    intro q
    induction q using Nat.strongRecOn with
    | ind q ih =>
      intro hq
      let i : Fin k := ⟨q, hq⟩
      rcases q with _ | q'
      · simpa only [pow_zero, Matrix.mul_one] using
          outputInjection_base_single hψ hmult hR₁ hinv L hq
      · have hmarkov := outputInjection_markov_single hψ hmult hR₁ hinv L i
        have hexp_p : ∀ (p : Fin k) (j : ℕ) (hj : j ∈ Finset.Icc 2 (i.1 + 1)),
            phiSingleExtract K ψ hψ p * (S j * (R₁ * C * A₀ ^ (i.1 + 1 - j) * B)) =
              ∑ r : Fin k,
                (phiSingleExtract K ψ hψ p * S j * psiExtract K ψ hψ r) *
                  (phiSingleExtract K ψ hψ r * (R₁ * C * A₀ ^ (i.1 + 1 - j) * B)) := by
          intro p j _
          calc
            phiSingleExtract K ψ hψ p * (S j * (R₁ * C * A₀ ^ (i.1 + 1 - j) * B))
                = (phiSingleExtract K ψ hψ p * S j) *
                    ((1 : Matrix (Fin m) (Fin m) K) * (R₁ * C * A₀ ^ (i.1 + 1 - j) * B)) := by
                  simp only [Matrix.one_mul, Matrix.mul_assoc]
            _ = (phiSingleExtract K ψ hψ p * S j) *
                  ((∑ r : Fin k, psiExtract K ψ hψ r * phiSingleExtract K ψ hψ r) *
                    (R₁ * C * A₀ ^ (i.1 + 1 - j) * B)) := by
                  rw [sum_psiExtract_mul_phiSingleExtract]
            _ = ∑ r : Fin k,
                  (phiSingleExtract K ψ hψ p * S j * psiExtract K ψ hψ r) *
                    (phiSingleExtract K ψ hψ r * (R₁ * C * A₀ ^ (i.1 + 1 - j) * B)) := by
                  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
        have hdiag_i : phiSingleExtract K ψ hψ i * (R₁ * C * A₀ ^ i.1 * B) = H i := by
          have h1 := hmarkov.1
          rw [Matrix.mul_add, Matrix.mul_sum] at h1
          have hsum_i :
              (∑ j ∈ Finset.Icc 2 (i.1 + 1),
                phiSingleExtract K ψ hψ i * (S j * (R₁ * C * A₀ ^ (i.1 + 1 - j) * B))) =
                ∑ j ∈ Finset.Icc 2 (i.1 + 1),
                  if hj : i.1 + 1 - j < k then
                    (phiSingleExtract K ψ hψ i * S j *
                      psiExtract K ψ hψ ⟨i.1 + 1 - j, hj⟩) * H ⟨i.1 + 1 - j, hj⟩
                  else 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj' := Finset.mem_Icc.mp hj
            have hq'_lt : i.1 + 1 - j < i.1 := by dsimp [i]; omega
            have hlt : i.1 + 1 - j < k := lt_trans hq'_lt i.2
            let q₀ : Fin k := ⟨i.1 + 1 - j, hlt⟩
            have ih_q₀ := ih q₀.1 hq'_lt q₀.2
            rw [hexp_p i j hj, dite_eq_left hlt, Finset.sum_eq_single q₀]
            · rw [ih_q₀.1]
            · intro r _ hr
              rcases lt_or_gt_of_ne hr with hrq | hqr
              · have hcond : j + (r.1 + 1) ≤ i.1 + 1 := by
                  change r.1 < i.1 + 1 - j at hrq
                  omega
                have hzero := hL_single i j (r.1 + 1) hj'.1 (by omega) hcond
                have hr_eq : (⟨r.1 + 1 - 1, by have := r.2; omega⟩ : Fin k) = r :=
                  Fin.ext (Nat.add_sub_cancel r.1 1)
                rw [hr_eq] at hzero
                rw [hzero, Matrix.zero_mul]
              · rw [ih_q₀.2 r hqr, Matrix.mul_zero]
            · intro hm; exact False.elim (hm (Finset.mem_univ q₀))
          rw [hsum_i] at h1
          dsimp only [H]
          rw [hBlock_eq ψ hψ S F i]
          exact eq_sub_of_add_eq h1
        refine ⟨hdiag_i, fun r hir ↦ ?_⟩
        have h2 := hmarkov.2 r hir
        rw [Matrix.mul_add, Matrix.mul_sum] at h2
        have hsum_r :
            (∑ j ∈ Finset.Icc 2 (i.1 + 1),
              phiSingleExtract K ψ hψ r * (S j * (R₁ * C * A₀ ^ (i.1 + 1 - j) * B))) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj' := Finset.mem_Icc.mp hj
          have hq'_lt : i.1 + 1 - j < i.1 := by dsimp [i]; omega
          let q₀ : Fin k := ⟨i.1 + 1 - j, lt_trans hq'_lt i.2⟩
          have ih_q₀ := ih q₀.1 hq'_lt q₀.2
          rw [hexp_p r j hj]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          rcases lt_or_ge q₀ t with hqt | htq
          · rw [ih_q₀.2 t hqt, Matrix.mul_zero]
          · have hcond : j + (t.1 + 1) ≤ r.1 + 1 := by
              change t.1 ≤ i.1 + 1 - j at htq
              change i.1 < r.1 at hir
              omega
            have hzero := hL_single r j (t.1 + 1) hj'.1 (by omega) hcond
            have ht_eq : (⟨t.1 + 1 - 1, by have := t.2; omega⟩ : Fin k) = t :=
              Fin.ext (Nat.add_sub_cancel t.1 1)
            rw [ht_eq] at hzero
            rw [hzero, Matrix.zero_mul]
        rw [hsum_r, add_zero] at h2
        exact h2
  exact hrec j.1 j.2

private theorem lemma9_of_luenbergerCondition {n m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    {ψ : Fin (nSharp A B C) → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin (nSharp A B C), Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hF : IsAdmissibleHankelBlocks A B C ψ F)
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) {L : Matrix (Fin n) (Fin m) K}
    (hL : LuenbergerCondition ψ hψ RBlocks R₁ A C L) :
    (∃ Ty : Matrix (Fin m) (Fin m) K,
        IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree (A + L * C) B (Ty * C)) ∧
      (∀ {Ty : Matrix (Fin m) (Fin m) K}, IsUnit Ty.det →
        (Matrix.HasRegularRelativeDegree (A + L * C) B (Ty * C) ↔
          ∃ (σ : Equiv.Perm (Fin m)) (U : Matrix (Fin m) (Fin m) K),
            Matrix.IsInvertibleBlockUpperTriangular hψ U ∧
              Ty = ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) * U * R₁)) ∧
      (∀ {Ty : Matrix (Fin m) (Fin m) K} {r : Fin m → ℕ}, IsUnit Ty.det →
        Matrix.HasRegularRelativeDegreeWith (A + L * C) B (Ty * C) r →
        (∀ a : Fin m, 1 ≤ r a ∧ r a ≤ nSharp A B C) ∧
          (∀ j : Fin (nSharp A B C),
            (Finset.univ.filter fun a : Fin m ↦ r a = j.1 + 1).card = ψ j)) := by
  have hinv : IsUnit R₁.det := hR₁ ▸ isUnit_RBlocks_one_of_isAdmissible hψ hF hmult
  have hF_det : IsUnit (stackBlocks ψ hψ F).det := isUnit_stackBlocks_of_isAdmissible hψ hF
  let H := hBlock ψ hψ (fun t ↦ sMatBlock RBlocks R₁ A C L t) F
  have hH_det : IsUnit (stackBlocks ψ hψ H).det :=
    (isUnit_det_stackBlocks_hBlock_iff ψ hψ _ F).mpr hF_det
  have hmarkov := markov_row_eq_hBlock_of_luenbergerCondition hψ hmult hR₁ hinv hL
  refine lemma9_outputTransform_iff_of_phiSingleExtract
    (nSharp_le_self A B C) hinv hψ H hH_det ?_ ?_
  · intro j j' hlt s c
    rw [phiSingleExtract_mul_ocm, (hmarkov j').2 j hlt, Matrix.zero_apply]
  · intro j s c
    rw [phiSingleExtract_mul_ocm, (hmarkov j).1]

/-! ### 3. Necessity: Disjointness Induction and Cancellation -/

private theorem luenbergerCondition_of_exists_regularRelativeDegree {n m : ℕ} {K : Type*}
    [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hk3 : 3 ≤ nSharp A B C)
    {ψ : Fin (nSharp A B C) → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin (nSharp A B C), Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hF : IsAdmissibleHankelBlocks A B C ψ F)
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) {L : Matrix (Fin n) (Fin m) K}
    (hreg : ∃ Ty : Matrix (Fin m) (Fin m) K,
      IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree (A + L * C) B (Ty * C)) :
    LuenbergerCondition ψ hψ RBlocks R₁ A C L := by
  let k := nSharp A B C
  have hk3' : 3 ≤ k := hk3
  let A₀ := A + L * C
  let S := fun t ↦ sMatBlock RBlocks R₁ A C L t
  let H := hBlock ψ hψ S F
  have hinv : IsUnit R₁.det := hR₁ ▸ isUnit_RBlocks_one_of_isAdmissible hψ hF hmult
  have hF_det : IsUnit (stackBlocks ψ hψ F).det := isUnit_stackBlocks_of_isAdmissible hψ hF
  have hH_det : IsUnit (stackBlocks ψ hψ H).det :=
    (isUnit_det_stackBlocks_hBlock_iff ψ hψ S F).mpr hF_det
  have hkn : k ≤ n := nSharp_le_self A B C
  let P : ℕ → Prop := fun c ↦
    (∀ r : Fin k, r.1 ≤ c →
      phiSingleExtract K ψ hψ r * (R₁ * C * A₀ ^ r.1 * B) = H r ∧
      ∀ r' : Fin k, r < r' → phiSingleExtract K ψ hψ r' * (R₁ * C * A₀ ^ r.1 * B) = 0) ∧
    (∀ (p : Fin k) (j' k' : ℕ) (_hj' : 2 ≤ j') (_hk' : 1 ≤ k')
        (_hsum : j' + k' ≤ c + 2) (_hp : j' + k' ≤ p.1 + 1),
      phiSingleExtract K ψ hψ p * S j' * psiExtract K ψ hψ ⟨k' - 1, by have := p.2; omega⟩ = 0)
  have hP : ∀ c : ℕ, c ≤ k - 2 → P c := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨fun r hr ↦ ?_, fun p j' k' hj' hk' hsum _ ↦ by omega⟩
      obtain ⟨r_val, hr_lt⟩ := r
      change r_val ≤ 0 at hr
      obtain rfl : r_val = 0 := by omega
      simpa only [pow_zero, Matrix.mul_one] using
        outputInjection_base_single hψ hmult hR₁ hinv L (by omega)
    | succ c ih =>
      intro hc1
      have ihc := ih (by omega)
      let q : Fin k := ⟨c + 1, by omega⟩
      have hq_succ_lt : q.1 + 1 < k := by dsimp [q]; omega
      let qSub : ℕ → Fin k := fun j ↦ ⟨q.1 + 1 - j, by have := hq_succ_lt; omega⟩
      have hmarkov := outputInjection_markov_single hψ hmult hR₁ hinv L q
      have hstep_p : ∀ p : Fin k, q ≤ p →
          phiSingleExtract K ψ hψ p * (R₁ * C * A₀ ^ q.1 * B) +
            ∑ j ∈ Finset.Icc 2 (q.1 + 1),
              (phiSingleExtract K ψ hψ p * S j * psiExtract K ψ hψ (qSub j)) *
                H (qSub j) =
            phiSingleExtract K ψ hψ p *
              (R₁ * C * A₀ ^ q.1 * B +
                ∑ j ∈ Finset.Icc 2 (q.1 + 1), S j * (R₁ * C * A₀ ^ (q.1 + 1 - j) * B)) := by
        intro p hqp
        rw [Matrix.mul_add, Matrix.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        let q' : Fin k := qSub j
        have hq'_le : q'.1 ≤ c := by dsimp [q', qSub, q]; omega
        have ih_q' := ihc.1 q' hq'_le
        calc
          (phiSingleExtract K ψ hψ p * S j * psiExtract K ψ hψ q') * H q'
              = ∑ r : Fin k,
                  (phiSingleExtract K ψ hψ p * S j * psiExtract K ψ hψ r) *
                    (phiSingleExtract K ψ hψ r * (R₁ * C * A₀ ^ q'.1 * B)) := by
                symm
                rw [Finset.sum_eq_single q']
                · rw [ih_q'.1]
                · intro r _ hr
                  rcases lt_or_gt_of_ne hr with hrq | hqr
                  · have hr_le : r.1 + 1 ≤ q'.1 := hrq
                    have hqp' : c + 1 ≤ p.1 := by
                      change q.1 ≤ p.1 at hqp; dsimp [q] at hqp; exact hqp
                    have hsum1 : j + (r.1 + 1) ≤ c + 2 := by
                      dsimp [q', qSub, q] at hr_le; omega
                    have hsum2 : j + (r.1 + 1) ≤ p.1 + 1 := by
                      dsimp [q', qSub, q] at hr_le; omega
                    have hzero := ihc.2 p j (r.1 + 1) hj.1 (by omega) hsum1 hsum2
                    have hr_eq : (⟨r.1 + 1 - 1, by have := r.2; omega⟩ : Fin k) = r :=
                      Fin.ext (Nat.add_sub_cancel r.1 1)
                    rw [hr_eq] at hzero
                    rw [hzero, Matrix.zero_mul]
                  · rw [ih_q'.2 r hqr, Matrix.mul_zero]
                · intro hm; exact False.elim (hm (Finset.mem_univ q'))
          _ = (phiSingleExtract K ψ hψ p * S j) *
                ((∑ r : Fin k, psiExtract K ψ hψ r * phiSingleExtract K ψ hψ r) *
                  (R₁ * C * A₀ ^ q'.1 * B)) := by
                simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
          _ = phiSingleExtract K ψ hψ p * (S j * (R₁ * C * A₀ ^ (q.1 + 1 - j) * B)) := by
                rw [sum_psiExtract_mul_phiSingleExtract, Matrix.one_mul, Matrix.mul_assoc]
      have hq_diag : phiSingleExtract K ψ hψ q * (R₁ * C * A₀ ^ q.1 * B) = H q := by
        have h1 := (hstep_p q le_rfl).trans hmarkov.1
        have hsum_q :
            (∑ j ∈ Finset.Icc 2 (q.1 + 1),
              (phiSingleExtract K ψ hψ q * S j * psiExtract K ψ hψ (qSub j)) *
                H (qSub j)) =
              ∑ j ∈ Finset.Icc 2 (q.1 + 1),
                if hj : q.1 + 1 - j < k then
                  (phiSingleExtract K ψ hψ q * S j *
                    psiExtract K ψ hψ ⟨q.1 + 1 - j, hj⟩) * H ⟨q.1 + 1 - j, hj⟩
                else 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [dite_eq_left (by have := hq_succ_lt; omega)]
        rw [hsum_q] at h1
        dsimp only [H]
        rw [hBlock_eq ψ hψ S F q]
        exact eq_sub_of_add_eq h1
      have hp_eq : ∀ p : Fin k, q < p →
          phiSingleExtract K ψ hψ p * (R₁ * C * A₀ ^ q.1 * B) =
            - ∑ j ∈ Finset.Icc 2 (q.1 + 1),
                (phiSingleExtract K ψ hψ p * S j * psiExtract K ψ hψ (qSub j)) *
                  H (qSub j) := by
        intro p hpq
        exact eq_neg_of_add_eq_zero_left ((hstep_p p (le_of_lt hpq)).trans (hmarkov.2 p hpq))
      have hv_zero : ∀ (p : Fin k) (hpq : q < p) (a : Fin (ψ p)),
          (phiSingleExtract K ψ hψ p * (R₁ * C * A₀ ^ q.1 * B)).row a = 0 := by
        intro p hpq a
        let v : Fin m → K := (phiSingleExtract K ψ hψ p * (R₁ * C * A₀ ^ q.1 * B)).row a
        let g : Fin (q.1 + 1) → ℕ := fun j ↦
          if j.1 < q.1 then ψ ⟨j.1, lt_trans j.2 hq_succ_lt⟩ else 1
        have hq_lt_m : psiPrefixSum ψ q.1 < m := by
          have hpa := psiSingleOffsetLt hψ p a
          have hmono := psiPrefixSum_mono ψ (le_of_lt hpq)
          omega
        have hg : ∑ j : Fin (q.1 + 1), g j ≤ m := by
          rw [Fin.sum_univ_castSucc]
          have hcast : (∑ j : Fin q.1, g j.castSucc) = psiPrefixSum ψ q.1 := by
            have h1 : (∑ j : Fin q.1, g j.castSucc) =
                ∑ j : Fin q.1, ψ ⟨j.1, lt_of_lt_of_le j.2 (le_of_lt q.2)⟩ :=
              Finset.sum_congr rfl fun j _ ↦ by
                dsimp [g]; simp only [j.2, ↓reduceIte]
            rw [h1, sum_fin_prefix_eq_psiPrefixSum ψ (le_of_lt q.2)]
          have hlast : g (Fin.last q.1) = 1 := by simp [g]
          rw [hcast, hlast]
          omega
        let idx_q : Fin m := ⟨psiPrefixSum ψ q.1, hq_lt_m⟩
        let idx_pa : Fin m := ⟨psiPrefixSum ψ p.1 + a.1, psiSingleOffsetLt hψ p a⟩
        let σ : Equiv.Perm (Fin m) := Equiv.swap idx_q idx_pa
        let T : Matrix (Fin m) (Fin m) K :=
          ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) * R₁
        have hT : IsUnit T.det := by
          rw [Matrix.det_mul]
          exact (isUnit_det_permMat σ).mul hinv
        let Ghat : ∀ j : Fin (q.1 + 1), Matrix (Fin (g j)) (Fin m) K := fun j ↦
          Matrix.of fun (s : Fin (g j)) (col : Fin m) ↦
            if hj : j.1 < q.1 then
              H ⟨j.1, lt_trans hj q.2⟩
                (s.cast (by dsimp [g]; simp only [hj, ↓reduceIte])) col
            else v col
        have hidx_val : ∀ (j : Fin (q.1 + 1)) (s : Fin (g j)),
            (finSigmaFinEquiv ⟨j, s⟩ : ℕ) = psiPrefixSum ψ j.1 + s.1 := by
          intro j s
          rw [finSigmaFinEquiv_apply]
          congr 1
          have h1 : (∑ r : Fin j.1, g (Fin.castLE (Nat.le_of_lt j.2) r)) =
              ∑ r : Fin j.1, ψ ⟨r.1, lt_of_lt_of_le r.2 (by have := j.2; omega)⟩ :=
            Finset.sum_congr rfl fun r _ ↦ by
              have hr_lt : r.1 < q.1 := by have := r.2; have := j.2; omega
              dsimp [g]; simp only [hr_lt, ↓reduceIte]
          rw [h1, sum_fin_prefix_eq_psiPrefixSum ψ (by have := j.2; omega)]
        have hTM_entry : ∀ (j : Fin (q.1 + 1)) (s : Fin (g j)) (j' : Fin (q.1 + 1))
            (col : Fin m),
            (T * Matrix.outputControllabilityMatrix A₀ B C (q.1 + 1))
              (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)) (j', col) =
              (R₁ * C * A₀ ^ j'.1 * B) (σ (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩))) col := by
          intro j s j' col
          rw [Matrix.mul_assoc, permMat_mul_apply, mul_ocm_apply]
        have hdisj := lemma10_disjoint_span_range (n := n) (m := m) (i := q.1 + 1)
          (A := A₀) (B := B) (C := C) hreg (Nat.zero_lt_succ q.1) (by omega) hT hg Ghat
          (fun j j' hlt s col ↦ by
            rw [hTM_entry]
            by_cases hj : j.1 < q.1
            · let j₀ : Fin k := ⟨j.1, lt_trans hj q.2⟩
              let s₀ : Fin (ψ j₀) :=
                s.cast (by dsimp [g, j₀]; simp only [hj, ↓reduceIte])
              have hlt_q : (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩) : Fin m).1 <
                  psiPrefixSum ψ q.1 := by
                rw [Fin.val_castLE, hidx_val]
                have hs_lt : s.1 < ψ j₀ := s₀.2
                have hsucc : psiPrefixSum ψ j.1 + ψ j₀ = psiPrefixSum ψ (j.1 + 1) :=
                  (psiPrefixSum_succ ψ j₀).symm
                have hmono : psiPrefixSum ψ (j.1 + 1) ≤ psiPrefixSum ψ q.1 :=
                  psiPrefixSum_mono ψ (by omega)
                omega
              have hne1 : Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩) ≠ idx_q :=
                Fin.ne_of_lt hlt_q
              have hne2 : Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩) ≠ idx_pa :=
                Fin.ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le hlt_q
                  (le_trans (psiPrefixSum_mono ψ (le_of_lt hpq)) (Nat.le_add_right _ _))))
              have hσ : σ (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)) =
                  ⟨psiPrefixSum ψ j₀.1 + s₀.1, psiSingleOffsetLt hψ j₀ s₀⟩ := by
                dsimp [σ]
                rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                exact Fin.ext (hidx_val j s)
              rw [hσ, ← phiSingleExtract_mul_apply ψ hψ j₀ (R₁ * C * A₀ ^ j'.1 * B) s₀ col]
              have hj'_lt_q : j'.1 < q.1 := lt_trans hlt hj
              let j'₀ : Fin k := ⟨j'.1, lt_trans hj'_lt_q q.2⟩
              have hj'₀_le : j'₀.1 ≤ c := by dsimp [j'₀, q] at *; omega
              rw [(ihc.1 j'₀ hj'₀_le).2 j₀ hlt, Matrix.zero_apply]
            · have hj_eq : j.1 = q.1 := by have := j.2; omega
              have hs0 : s.1 = 0 := by
                have hs := s.2; dsimp [g] at hs; simp only [hj, ↓reduceIte] at hs; omega
              have hidx_eq : Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩) = idx_q :=
                Fin.ext (by rw [Fin.val_castLE, hidx_val, hj_eq, hs0, add_zero])
              rw [hidx_eq, Equiv.swap_apply_left,
                ← phiSingleExtract_mul_apply ψ hψ p (R₁ * C * A₀ ^ j'.1 * B) a col]
              let j'₀ : Fin k := ⟨j'.1, lt_trans j'.2 hq_succ_lt⟩
              have hj'₀_le : j'₀.1 ≤ c := by
                have hlt' : j'.1 < j.1 := hlt
                dsimp [j'₀, q] at *; omega
              have hj'₀_lt_p : j'₀ < p := lt_trans (by
                have hlt' : j'.1 < j.1 := hlt
                change j'.1 < q.1; omega) hpq
              rw [(ihc.1 j'₀ hj'₀_le).2 p hj'₀_lt_p, Matrix.zero_apply])
          (fun j s col ↦ by
            rw [hTM_entry]
            by_cases hj : j.1 < q.1
            · let j₀ : Fin k := ⟨j.1, lt_trans hj q.2⟩
              let s₀ : Fin (ψ j₀) :=
                s.cast (by dsimp [g, j₀]; simp only [hj, ↓reduceIte])
              have hlt_q : (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩) : Fin m).1 <
                  psiPrefixSum ψ q.1 := by
                rw [Fin.val_castLE, hidx_val]
                have hs_lt : s.1 < ψ j₀ := s₀.2
                have hsucc : psiPrefixSum ψ j.1 + ψ j₀ = psiPrefixSum ψ (j.1 + 1) :=
                  (psiPrefixSum_succ ψ j₀).symm
                have hmono : psiPrefixSum ψ (j.1 + 1) ≤ psiPrefixSum ψ q.1 :=
                  psiPrefixSum_mono ψ (by omega)
                omega
              have hne1 : Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩) ≠ idx_q :=
                Fin.ne_of_lt hlt_q
              have hne2 : Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩) ≠ idx_pa :=
                Fin.ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le hlt_q
                  (le_trans (psiPrefixSum_mono ψ (le_of_lt hpq)) (Nat.le_add_right _ _))))
              have hσ : σ (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)) =
                  ⟨psiPrefixSum ψ j₀.1 + s₀.1, psiSingleOffsetLt hψ j₀ s₀⟩ := by
                dsimp [σ]
                rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                exact Fin.ext (hidx_val j s)
              have hj₀_le : j₀.1 ≤ c := by
                have hq_val : q.1 = c + 1 := rfl
                have hj' : j.1 < q.1 := hj
                change j.1 ≤ c
                omega
              rw [hσ, ← phiSingleExtract_mul_apply ψ hψ j₀ (R₁ * C * A₀ ^ j.1 * B) s₀ col,
                (ihc.1 j₀ hj₀_le).1]
              dsimp only [Ghat]
              rw [Matrix.of_apply, dite_eq_left hj]
            · have hj_eq : j.1 = q.1 := by have := j.2; omega
              have hs0 : s.1 = 0 := by
                have hs := s.2; dsimp [g] at hs; simp only [hj, ↓reduceIte] at hs; omega
              have hidx_eq : Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩) = idx_q :=
                Fin.ext (by rw [Fin.val_castLE, hidx_val, hj_eq, hs0, add_zero])
              rw [hidx_eq, Equiv.swap_apply_left,
                ← phiSingleExtract_mul_apply ψ hψ p (R₁ * C * A₀ ^ j.1 * B) a col, hj_eq]
              dsimp only [Ghat]
              rw [Matrix.of_apply, dite_eq_right hj]
              rfl)
        have hv_head :
            v ∈ Submodule.span K (Set.range (Ghat ⟨q.1 + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ q.1)
              Nat.zero_lt_one⟩)) := by
          let jLast : Fin (q.1 + 1) := ⟨q.1 + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ q.1)
            Nat.zero_lt_one⟩
          have hnot : ¬ jLast.1 < q.1 := by simp [jLast]
          let s₀ : Fin (g jLast) :=
            ⟨0, by dsimp [g]; simp only [hnot, ↓reduceIte]; exact Nat.zero_lt_one⟩
          have hrow : Ghat jLast s₀ = v := by
            ext col
            dsimp only [Ghat]
            rw [Matrix.of_apply, dite_eq_right hnot]
          rw [← hrow]
          exact Submodule.subset_span ⟨s₀, rfl⟩
        have hv_tail :
            v ∈ ⨆ (j : Fin (q.1 + 1)) (_ : j.1 < q.1), Submodule.span K (Set.range (Ghat j)) := by
          have hv_neg :
              v = - ∑ j ∈ Finset.Icc 2 (q.1 + 1),
                ((phiSingleExtract K ψ hψ p * S j * psiExtract K ψ hψ (qSub j)) *
                  H (qSub j)).row a := by
            ext col
            dsimp only [v]
            rw [Matrix.row_apply, hp_eq p hpq, Matrix.neg_apply, Matrix.sum_apply,
              Pi.neg_apply, Finset.sum_apply]
            rfl
          rw [hv_neg]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
          rw [Finset.mem_Icc] at hj
          let q' : Fin k := qSub j
          have hq'_lt : q'.1 < q.1 := by dsimp [q', qSub]; omega
          let j₀ : Fin (q.1 + 1) := ⟨q'.1, by omega⟩
          have hmem_span :
              ((phiSingleExtract K ψ hψ p * S j * psiExtract K ψ hψ q') * H q').row a ∈
                Submodule.span K (Set.range (Ghat j₀)) := by
            have hrow_eq :
                ((phiSingleExtract K ψ hψ p * S j * psiExtract K ψ hψ q') * H q').row a =
                  ∑ b : Fin (ψ q'),
                    (phiSingleExtract K ψ hψ p * S j * psiExtract K ψ hψ q') a b •
                      Ghat j₀ (b.cast (by
                        have hj0 : j₀.1 < q.1 := hq'_lt
                        dsimp [g]; simp only [hj0, ↓reduceIte]; rfl)) := by
              ext col
              simp only [Matrix.row_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              dsimp only [Ghat]
              rw [Matrix.of_apply, dite_eq_left hq'_lt]
              rfl
            rw [hrow_eq]
            exact Submodule.sum_mem _ fun b _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
          exact Submodule.mem_iSup_of_mem j₀ (Submodule.mem_iSup_of_mem hq'_lt hmem_span)
        exact Submodule.disjoint_def.mp hdisj v hv_head hv_tail
      have hp_zero : ∀ p : Fin k, q < p →
          phiSingleExtract K ψ hψ p * (R₁ * C * A₀ ^ q.1 * B) = 0 := by
        intro p hpq
        ext a col
        exact congr_fun (hv_zero p hpq a) col
      have hP1_succ :
          ∀ r : Fin k, r.1 ≤ c + 1 →
            phiSingleExtract K ψ hψ r * (R₁ * C * A₀ ^ r.1 * B) = H r ∧
            ∀ r' : Fin k, r < r' → phiSingleExtract K ψ hψ r' * (R₁ * C * A₀ ^ r.1 * B) = 0 := by
        intro r hr
        rcases Nat.lt_or_eq_of_le hr with hlt | heq
        · exact ihc.1 r (Nat.lt_succ_iff.mp hlt)
        · have hrq : r = q := Fin.ext (by dsimp [q]; exact heq)
          subst hrq
          exact ⟨hq_diag, hp_zero⟩
      have hM_zero : ∀ (p : Fin k) (hpq : q < p) (r : Fin k), r.1 < q.1 →
          phiSingleExtract K ψ hψ p * S (q.1 + 1 - r.1) * psiExtract K ψ hψ r = 0 := by
        intro p hpq
        have hsum_zero :
            ∑ j ∈ Finset.Icc 2 (q.1 + 1),
              (phiSingleExtract K ψ hψ p * S j * psiExtract K ψ hψ (qSub j)) *
                H (qSub j) = 0 := by
          have h1 := hp_eq p hpq
          rw [hp_zero p hpq, eq_comm, neg_eq_zero] at h1
          exact h1
        let M_coeff : ∀ r : Fin k, Matrix (Fin (ψ p)) (Fin (ψ r)) K := fun r ↦
          if hr : r.1 < q.1 then
            phiSingleExtract K ψ hψ p * S (q.1 + 1 - r.1) * psiExtract K ψ hψ r
          else 0
        have hM_sum : ∑ r : Fin k, M_coeff r * H r = 0 := by
          have hfilt :
              (∑ r : Fin k, M_coeff r * H r) =
                ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < q.1),
                  (phiSingleExtract K ψ hψ p * S (q.1 + 1 - r.1) * psiExtract K ψ hψ r) *
                    H r := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp only [M_coeff]
            split_ifs with hr
            · rfl
            · rw [Matrix.zero_mul]
          rw [hfilt, ← hsum_zero]
          refine Finset.sum_bij (fun (r : Fin k) _ ↦ q.1 + 1 - r.1)
            (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun j hj ↦ ?_) (fun r hr ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
            exact Fin.ext (by omega)
          · rw [Finset.mem_Icc] at hj
            refine ⟨qSub j, ?_, by dsimp [qSub]; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, qSub]
            omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hidx_eq : qSub (q.1 + 1 - r.1) = r := Fin.ext (by dsimp [qSub]; omega)
            rw [hidx_eq]
        have hcancel := luenberger_cancel_right_stackBlocks hH_det M_coeff hM_sum
        intro r hr
        have hc := hcancel r
        dsimp only [M_coeff] at hc
        rw [dite_eq_left hr] at hc
        exact hc
      refine ⟨hP1_succ, fun p j' k' hj' hk' hsum hp ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hsum with hlt | heq
      · exact ihc.2 p j' k' hj' hk' (Nat.lt_succ_iff.mp hlt) hp
      · have hpq : q < p := by change q.1 < p.1; dsimp [q]; omega
        let r : Fin k := ⟨k' - 1, by have := p.2; omega⟩
        have hr_lt : r.1 < q.1 := by dsimp [r, q]; omega
        have hj'_eq : q.1 + 1 - r.1 = j' := by dsimp [r, q]; omega
        have h0 := hM_zero p hpq r hr_lt
        rwa [hj'_eq] at h0
  have hfinal := (hP (k - 2) le_rfl).2
  rw [luenbergerCondition_single_iff]
  intro p i j hi2 hj1 hijp
  exact hfinal p i j hi2 hj1 (by have := p.2; omega) hijp

/-! ### 4. Main Theorems (Theorem 2, Theorem 3, Proposition 5, and Proposition 6) -/

/-- **Theorem 2** (Characterization of admissible Luenberger gains for `3 ≤ nSharp A B C`):
there exists an invertible output transformation `Ty` such that `(A + L * C, B, Ty * C)` has
regular relative degree if and only if `L` satisfies `LuenbergerCondition`. -/
theorem hasRegularRelativeDegree_add_mul_right_iff_luenbergerCondition {n m : ℕ} {K : Type*}
    [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hk3 : 3 ≤ nSharp A B C)
    {ψ : Fin (nSharp A B C) → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin (nSharp A B C), Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hF : IsAdmissibleHankelBlocks A B C ψ F)
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) (L : Matrix (Fin n) (Fin m) K) :
    (∃ Ty : Matrix (Fin m) (Fin m) K,
        IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree (A + L * C) B (Ty * C)) ↔
      LuenbergerCondition ψ hψ RBlocks R₁ A C L :=
  ⟨luenbergerCondition_of_exists_regularRelativeDegree hk3 hψ hF hmult hR₁,
   fun hL ↦ (lemma9_of_luenbergerCondition hψ hF hmult hR₁ hL).1⟩

/-- Existential instantiation of Theorem 2 over an arbitrary infinite field: for any invertible
system `(A, B, C)` with `3 ≤ nSharp A B C`, there exist admissible `(F, RBlocks, R₁)` with
`ψ = psiOfInvertibility A B C (nSharp A B C)` such that `LuenbergerCondition` characterizes all
output injections `L` regularizable by an invertible output transformation. -/
theorem exists_luenbergerCondition_of_isInvertibleMimoSystem {n m : ℕ} {K : Type*}
    [Field K] [Infinite K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    (hsys : Matrix.IsInvertibleMimoSystem A B C) (hk3 : 3 ≤ nSharp A B C) :
    ∃ (hψ : ∑ r, psiOfInvertibility A B C (nSharp A B C) r = m)
      (F : ∀ j : Fin (nSharp A B C),
        Matrix (Fin (psiOfInvertibility A B C (nSharp A B C) j)) (Fin m) K)
      (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K),
      IsAdmissibleHankelBlocks A B C (psiOfInvertibility A B C (nSharp A B C)) F ∧
        IsAdmissibleRMultiplier A B C (psiOfInvertibility A B C (nSharp A B C)) hψ F RBlocks ∧
        RBlocks 1 = R₁ ∧ IsUnit R₁.det ∧
        ∀ L : Matrix (Fin n) (Fin m) K,
          (∃ Ty : Matrix (Fin m) (Fin m) K,
            IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree (A + L * C) B (Ty * C)) ↔
            LuenbergerCondition (psiOfInvertibility A B C (nSharp A B C))
              hψ RBlocks R₁ A C L := by
  have hidx : Matrix.invertibilityIndex A B C n = m :=
    (Matrix.isInvertibleMimoSystem_iff_invertibilityIndex_eq A B C).mp hsys
  have hidx_k : Matrix.invertibilityIndex A B C (nSharp A B C) = m :=
    invertibilityIndex_nSharp_eq hidx
  have hψ : ∑ r, psiOfInvertibility A B C (nSharp A B C) r = m :=
    sum_psiOfInvertibility A B C (nSharp A B C) hidx_k
  obtain ⟨F, hF⟩ := exists_admissible_hankel_blocks A B C (k := nSharp A B C)
  obtain ⟨RBlocks, hmult, hinv⟩ := exists_admissibleRMultiplier hψ hF
  refine ⟨hψ, F, RBlocks, RBlocks 1, hF, hmult, rfl, hinv, fun L ↦ ?_⟩
  exact hasRegularRelativeDegree_add_mul_right_iff_luenbergerCondition
    hk3 hψ hF hmult rfl L

/-- **Theorem 3** (Parametrization of valid output transformations `Ty = P * U * R₁`):
whenever `L` satisfies `LuenbergerCondition` (in particular when `3 ≤ nSharp A B C`), an
invertible output transformation `Ty` yields regular relative degree for `(A + L * C, B, Ty * C)`
if and only if `Ty = P_σ * U * R₁` for some permutation matrix `P_σ` and invertible block
upper-triangular matrix `U` with block sizes `ψ`. -/
theorem hasRegularRelativeDegree_add_mul_right_mul_left_iff {n m : ℕ} {K : Type*}
    [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    {ψ : Fin (nSharp A B C) → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin (nSharp A B C), Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hF : IsAdmissibleHankelBlocks A B C ψ F)
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) {L : Matrix (Fin n) (Fin m) K}
    (hL : LuenbergerCondition ψ hψ RBlocks R₁ A C L)
    {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det) :
    Matrix.HasRegularRelativeDegree (A + L * C) B (Ty * C) ↔
      ∃ (σ : Equiv.Perm (Fin m)) (U : Matrix (Fin m) (Fin m) K),
        Matrix.IsInvertibleBlockUpperTriangular hψ U ∧
          Ty = ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) * U * R₁ :=
  (lemma9_of_luenbergerCondition hψ hF hmult hR₁ hL).2.1 hTy

/-- **Proposition 5** (Decoupling of `Ty` and `L`):
for any two Luenberger gains `L₁, L₂` satisfying `LuenbergerCondition` and any invertible output
transformation `Ty`, `(A + L₁ * C, B, Ty * C)` has regular relative degree if and only if
`(A + L₂ * C, B, Ty * C)` has regular relative degree. -/
theorem hasRegularRelativeDegree_add_mul_right_iff_of_luenbergerCondition {n m : ℕ} {K : Type*}
    [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    {ψ : Fin (nSharp A B C) → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin (nSharp A B C), Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hF : IsAdmissibleHankelBlocks A B C ψ F)
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) {L₁ L₂ : Matrix (Fin n) (Fin m) K}
    (hL₁ : LuenbergerCondition ψ hψ RBlocks R₁ A C L₁)
    (hL₂ : LuenbergerCondition ψ hψ RBlocks R₁ A C L₂)
    {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det) :
    Matrix.HasRegularRelativeDegree (A + L₁ * C) B (Ty * C) ↔
      Matrix.HasRegularRelativeDegree (A + L₂ * C) B (Ty * C) :=
  (hasRegularRelativeDegree_add_mul_right_mul_left_iff hψ hF hmult hR₁ hL₁ hTy).trans
    (hasRegularRelativeDegree_add_mul_right_mul_left_iff hψ hF hmult hR₁ hL₂ hTy).symm

/-- **Proposition 6** (Relative-degree multiset under `LuenbergerCondition`):
whenever `L` satisfies `LuenbergerCondition`, `Ty` is invertible, and `(A + L * C, B, Ty * C)`
has regular relative degree `r`, every entry satisfies `1 ≤ r k ≤ nSharp A B C` and `j.1 + 1`
appears with exact multiplicity `ψ j`. -/
theorem relativeDegree_card_filter_eq_psi {n m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    {ψ : Fin (nSharp A B C) → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin (nSharp A B C), Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hF : IsAdmissibleHankelBlocks A B C ψ F)
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) {L : Matrix (Fin n) (Fin m) K}
    (hL : LuenbergerCondition ψ hψ RBlocks R₁ A C L)
    {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det)
    {r : Fin m → ℕ} (hr : Matrix.HasRegularRelativeDegreeWith (A + L * C) B (Ty * C) r) :
    (∀ a : Fin m, 1 ≤ r a ∧ r a ≤ nSharp A B C) ∧
      ∀ j : Fin (nSharp A B C),
        (Finset.univ.filter fun a : Fin m ↦ r a = j.1 + 1).card = ψ j :=
  (lemma9_of_luenbergerCondition hψ hF hmult hR₁ hL).2.2 hTy hr

/-- **Proposition 6** (Existence and uniqueness of the relative-degree vector from
`Ty = P * U * R₁`): whenever `L` satisfies `LuenbergerCondition` and `Ty = P_σ * U * R₁` for a
permutation `σ` and an invertible block upper-triangular matrix `U`, there exists a unique vector
relative degree `r` for `(A + L * C, B, Ty * C)`, and it takes values in `{1, ..., nSharp A B C}`
with exact multiplicities `ψ j` at `j + 1`. -/
theorem relativeDegree_card_filter_eq_psi_of_eq {n m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    {ψ : Fin (nSharp A B C) → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin (nSharp A B C), Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hF : IsAdmissibleHankelBlocks A B C ψ F)
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) {L : Matrix (Fin n) (Fin m) K}
    (hL : LuenbergerCondition ψ hψ RBlocks R₁ A C L)
    {Ty : Matrix (Fin m) (Fin m) K} (σ : Equiv.Perm (Fin m)) {U : Matrix (Fin m) (Fin m) K}
    (hU : Matrix.IsInvertibleBlockUpperTriangular hψ U)
    (hTy_eq : Ty = ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) * U * R₁) :
    ∃! r : Fin m → ℕ,
      Matrix.HasRegularRelativeDegreeWith (A + L * C) B (Ty * C) r ∧
        (∀ a : Fin m, 1 ≤ r a ∧ r a ≤ nSharp A B C) ∧
        ∀ j : Fin (nSharp A B C),
          (Finset.univ.filter fun a : Fin m ↦ r a = j.1 + 1).card = ψ j := by
  have hinv : IsUnit R₁.det := hR₁ ▸ isUnit_RBlocks_one_of_isAdmissible hψ hF hmult
  have hTy : IsUnit Ty.det := by
    rw [hTy_eq, Matrix.det_mul, Matrix.det_mul]
    exact ((isUnit_det_permMat σ).mul hU.isUnit_det).mul hinv
  have hreg : Matrix.HasRegularRelativeDegree (A + L * C) B (Ty * C) :=
    (hasRegularRelativeDegree_add_mul_right_mul_left_iff hψ hF hmult hR₁ hL hTy).mpr
      ⟨σ, U, hU, hTy_eq⟩
  obtain ⟨r, hr⟩ := (Matrix.hasRegularRelativeDegree_iff _ _ _).mp hreg
  have hinfo := relativeDegree_card_filter_eq_psi hψ hF hmult hR₁ hL hTy hr
  refine ⟨r, ⟨hr, hinfo⟩, fun r' hr' ↦ ?_⟩
  exact (((Matrix.hasRegularRelativeDegreeWith_iff _ _ _ _).mp hr'.1).1.unique
    ((Matrix.hasRegularRelativeDegreeWith_iff _ _ _ _).mp hr).1)

end

end Papers.arxiv_2609_20018
