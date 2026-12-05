module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00844.ConstructionTools
public import Papers.arxiv_2607_00844.NoisyUEDOpen
public import Papers.arxiv_2607_00844.QMITools

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Source Discrepancy Counterexamples (`arXiv:2607.00844v1`)

This module formalizes standard-Lean-axioms disproofs for all repairable mathematical
discrepancies identified in `arXiv:2607.00844`:

1. **`preliminaries.tex:63, 68, 70` (intrinsic Chebyshev center/radius)**:
   - `erratum_intrinsicChebCenters_empty`: on the nonempty bounded set
     `{X : Matrix (Fin 1) (Fin 1) ℝ | -1 < X 0 0 ∧ X 0 0 < 1 ∧ X 0 0 ≠ 0}`,
     `intrinsicChebRadius X = 1` yet `intrinsicChebCenters X = ∅`.
   - `erratum_intrinsicChebRadius_not_mono`: `{-1, 1} ⊆ [-1, 1]` has
     `intrinsicChebRadius {-(1), 1} = 2 > 1 = intrinsicChebRadius [-1, 1]`.
2. **`appendix.tex:182` (`lem:contruction`)**:
   - `erratum_lem_construction`: refutes `∃ x ∈ B_T(A, B), rank H_1(x_{[0,T-1]}) < n` under all
     hypotheses of `lem:contruction` (`Fin 1` state, `Fin 2` input, `T = 4`, `(A, ζ) = (1, 1)`).
3. **`appendix.tex:390` (`lem:noisy_rad_lower(a)` proof step)**:
   - `erratum_noisy_rad_lower_qmi_empty`: on a consistent dataset `(u, x)` (`n = m = 1, T = 2,
     ε = 1`) with `σ_D = 0` and unbounded `Σ_D`, the inner QMI set `Z_{n+m}(literalNIn)` is
     empty (hence vacuously bounded), refuting the proof step claiming `Z_{n+m}(N_in)` is
     unbounded whenever `σ_D = 0`.
4. **`UED_noisy.tex:143` (`ex:help`)**:
   - `erratum_exHelp_threshold`: for `ρ = 1, T = 3, |u(1)| = 8.86 ε`, `u = [0, 8.86 ε, 0]` fails
     `\eqref{eq:th:open_design_noisy_main}` at `(A, B) = (1, 1) ∈ Σ'_pk`.
5. **`UED_noisy.tex:252, 285, 312` (`ex:UED_noisy_unique` and revisited)**:
   - `erratum_exUEDNoisyUnique_sigma3`: `15.24 ≤ σ_3(H) ≠ 15.2387` for the stacked data matrix.
   - `erratum_exUEDNoisyUnique_revisited`: at `(a_{21}, a_{22}) = (5, -5)`, `(f_1, f_2) = (1, -10)`,
     `ε = 0.01`, the RHS upper bound `< 3.1` (`UED_noisy.tex:312`) and
     `\eqref{eq:th:GM_noisy_generalized-1}` both fail (`4 < RHS`).
6. **`examples.tex:107-112` (`eq:ex1_nonzero`)**:
   - `erratum_ex1_nonzero`: at `τ = m = θ = 1, f_1 = 1, f_2 = g = 0`, the `(3, 1)` and `(4, 1)`
     entries of `[F  G] M_{A,B} D_A H_5(u)` are `1` and `0`, not `0` and `1` as written in
     `\eqref{eq:ex1_nonzero}`.
7. **`UED_noisy.tex:191-194` (`prop:impossible_noisy` without boundedness)**:
   - `erratum_propImpossibleNoisy_unbounded`: on the nonempty unbounded set
     `Σ_pk = {(1, 10^{k+1})} ∪ {(1 + 1/(k+1), 10^{k+1}) : k ∈ ℕ}`, `ε = 1 > 0` enables universal
     experiment design for exact identification (`T = 2`, `u = [1, 0]`), yet `Σ_pk` is not
     uniformly discrete (`δ_pk = 0`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2607_00844

section SharedScalarHelpers

private lemma spectralNorm_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix.spectralNorm M = |M 0 0| := by
  refine le_antisymm ?_ ?_
  · rw [spectralNorm_le_iff_euclidNorm (abs_nonneg _)]
    intro v
    have hm : euclidNorm (M *ᵥ v) = |M 0 0 * v 0| := by
      rw [euclidNorm_def, dotProduct, Fin.sum_univ_one]
      simp [Matrix.mulVec, dotProduct, Real.sqrt_mul_self_eq_abs]
    have hv : euclidNorm v = |v 0| := by
      rw [euclidNorm_def, dotProduct, Fin.sum_univ_one, Real.sqrt_mul_self_eq_abs]
    rw [hm, hv, abs_mul]
  · let v : Fin 1 → ℝ := fun _ ↦ 1
    have hv : euclidNorm v = 1 := by simp [euclidNorm_def, v, dotProduct]
    have hm : euclidNorm (M *ᵥ v) = |M 0 0| := by
      rw [euclidNorm_def, dotProduct, Fin.sum_univ_one]
      simp [Matrix.mulVec, dotProduct, v, Real.sqrt_mul_self_eq_abs]
    have hle := euclidNorm_mulVec_le M v
    rwa [hm, hv, mul_one] at hle

end SharedScalarHelpers

/-! ### 1. Intrinsic Chebyshev Centers & Non-Monotonicity (`preliminaries.tex:63, 68, 70`) -/

section ChebyshevErrata

private lemma chebOpen_sup_eq (c : ℝ) (hc0 : c ≠ 0) :
    let X : Set (Matrix (Fin 1) (Fin 1) ℝ) := {M | -1 < M 0 0 ∧ M 0 0 < 1 ∧ M 0 0 ≠ 0}
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
    sSup ((fun Y ↦ Matrix.spectralNorm (C - Y)) '' X) = 1 + |c| := by
  intro X C
  have hbdd : BddAbove ((fun Y ↦ Matrix.spectralNorm (C - Y)) '' X) := by
    refine ⟨1 + |c|, ?_⟩
    rintro _ ⟨Y, ⟨hy1, hy2, _⟩, rfl⟩
    dsimp only; rw [spectralNorm_fin1, Matrix.sub_apply]
    dsimp only [C]; rw [Matrix.of_apply]
    have hy_abs : |Y 0 0| ≤ 1 := (abs_lt.mpr ⟨hy1, hy2⟩).le
    calc |c - Y 0 0| ≤ |c| + |Y 0 0| := abs_sub c (Y 0 0)
      _ ≤ 1 + |c| := by linarith
  have hmem0 : (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) ∈ X := by simp [X]; norm_num
  refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨_, hmem0⟩) ?_) ?_
  · rintro _ ⟨Y, ⟨hy1, hy2, _⟩, rfl⟩
    dsimp only; rw [spectralNorm_fin1, Matrix.sub_apply]
    dsimp only [C]; rw [Matrix.of_apply]
    have hy_abs : |Y 0 0| ≤ 1 := (abs_lt.mpr ⟨hy1, hy2⟩).le
    calc |c - Y 0 0| ≤ |c| + |Y 0 0| := abs_sub c (Y 0 0)
      _ ≤ 1 + |c| := by linarith
  · refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    let δ : ℝ := min ((1 + |c| - t) / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    let y : ℝ := if 0 < c then -1 + δ else 1 - δ
    let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ y
    have hY : Y ∈ X := by
      simp only [X, Set.mem_ofPred_eq]
      dsimp only [Y]; rw [Matrix.of_apply]; dsimp only [y]
      split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
    have hdist : t ≤ Matrix.spectralNorm (C - Y) := by
      rw [spectralNorm_fin1, Matrix.sub_apply]
      dsimp only [C, Y]; rw [Matrix.of_apply, Matrix.of_apply]
      have hδ1 : δ ≤ (1 + |c| - t) / 2 := min_le_left _ _
      rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
      · have hy_eq : y = 1 - δ := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hc_neg.le)
        have hc_abs : |c| = -c := abs_of_neg hc_neg
        rw [hy_eq, abs_of_neg (by linarith)]; linarith
      · have hy_eq : y = -1 + δ := ite_eq_left_iff.mpr fun h ↦ absurd hc_pos h
        have hc_abs : |c| = c := abs_of_pos hc_pos
        rw [hy_eq, abs_of_pos (by linarith)]; linarith
    exact hdist.trans (le_csSup hbdd (Set.mem_image_of_mem _ hY))

/-- **Erratum 1a (`preliminaries.tex:70`, `arXiv:2607.00844v1`)**:
the intrinsic Chebyshev center set `\cent X` can be empty even for nonempty bounded `X`. -/
theorem erratum_intrinsicChebCenters_empty :
    let X : Set (Matrix (Fin 1) (Fin 1) ℝ) := {M | -1 < M 0 0 ∧ M 0 0 < 1 ∧ M 0 0 ≠ 0}
    X.Nonempty ∧ Bornology.IsBounded X ∧
      intrinsicChebRadius X = 1 ∧ intrinsicChebCenters X = ∅ := by
  intro X
  have hne : X.Nonempty := ⟨Matrix.of fun _ _ ↦ 1 / 2, by simp [X]; norm_num⟩
  have hbdd : Bornology.IsBounded X := by
    rw [isBounded_matrix_iff_spectralNorm]
    exact ⟨1, fun M ⟨hm1, hm2, _⟩ ↦ by rw [spectralNorm_fin1]; exact (abs_lt.mpr ⟨hm1, hm2⟩).le⟩
  have hrad : intrinsicChebRadius X = 1 := by
    rw [intrinsicChebRadius_def]
    let C₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    have hC₀ : C₀ ∈ X := by simp [X, C₀]; norm_num
    have hsne : {r : ℝ | ∃ C ∈ X, r = sSup ((fun Y ↦ Matrix.spectralNorm (C - Y)) '' X)}.Nonempty :=
      ⟨_, C₀, hC₀, rfl⟩
    refine le_antisymm ?_ (le_csInf hsne ?_)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let c₁ : ℝ := min (ε / 2) (1 / 2)
      let C₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c₁
      have hc₁_pos : 0 < c₁ := lt_min (half_pos hε) (by norm_num)
      have hc₁_lt : c₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hC₁ : C₁ ∈ X := by
        simp only [X, Set.mem_ofPred_eq]; dsimp only [C₁]; rw [Matrix.of_apply]
        exact ⟨by linarith, hc₁_lt, hc₁_pos.ne'⟩
      have hsup := chebOpen_sup_eq c₁ hc₁_pos.ne'
      have hC₁_eq : (Matrix.of fun _ _ ↦ c₁ : Matrix (Fin 1) (Fin 1) ℝ) = C₁ := rfl
      rw [hC₁_eq] at hsup
      have hle : sInf {r : ℝ | ∃ C ∈ X, r = sSup ((fun Y ↦ Matrix.spectralNorm (C - Y)) '' X)} ≤
          1 + |c₁| := by
        refine csInf_le ⟨0, ?_⟩ ⟨C₁, hC₁, hsup.symm⟩
        rintro r ⟨C, hC, rfl⟩
        have hC_eq : C = Matrix.of fun _ _ ↦ C 0 0 := by ext i j; fin_cases i; fin_cases j; rfl
        rw [hC_eq, chebOpen_sup_eq (C 0 0) hC.2.2]
        positivity
      rw [abs_of_pos hc₁_pos] at hle
      linarith [min_le_left (ε / 2) (1 / 2)]
    · rintro r ⟨C, hC, rfl⟩
      have hC_eq : C = Matrix.of fun _ _ ↦ C 0 0 := by ext i j; fin_cases i; fin_cases j; rfl
      rw [hC_eq, chebOpen_sup_eq (C 0 0) hC.2.2]
      linarith [abs_nonneg (C 0 0)]
  refine ⟨hne, hbdd, hrad, Set.eq_empty_iff_forall_notMem.mpr fun C hmem ↦ ?_⟩
  rw [mem_intrinsicChebCenters_iff, hrad] at hmem
  rcases hmem with ⟨hC, hball⟩
  have hC_eq : C = Matrix.of fun _ _ ↦ C 0 0 := by ext i j; fin_cases i; fin_cases j; rfl
  have hsup := chebOpen_sup_eq (C 0 0) hC.2.2
  rw [← hC_eq] at hsup
  have hlt : 1 < sSup ((fun Y ↦ Matrix.spectralNorm (C - Y)) '' X) := by
    rw [hsup]; linarith [abs_pos.mpr hC.2.2]
  have hle : sSup ((fun Y ↦ Matrix.spectralNorm (C - Y)) '' X) ≤ 1 := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact hball Y hY
  linarith

/-- **Erratum 1b (`preliminaries.tex:63`, `arXiv:2607.00844v1`)**:
the intrinsic Chebyshev radius `inf_{C ∈ X} sup_{Y ∈ X} ‖C - Y‖` violates set monotonicity:
`{-1, 1} ⊆ [-1, 1]` has `intrinsicChebRadius {-1, 1} = 2 > 1 = intrinsicChebRadius [-1, 1]`. -/
theorem erratum_intrinsicChebRadius_not_mono :
    let X : Set (Matrix (Fin 1) (Fin 1) ℝ) := {-(1 : Matrix (Fin 1) (Fin 1) ℝ), 1}
    let Y : Set (Matrix (Fin 1) (Fin 1) ℝ) := {M | -1 ≤ M 0 0 ∧ M 0 0 ≤ 1}
    X ⊆ Y ∧ X.Nonempty ∧ Bornology.IsBounded Y ∧
      intrinsicChebRadius X = 2 ∧ intrinsicChebRadius Y = 1 ∧
      intrinsicChebRadius Y < intrinsicChebRadius X := by
  intro X Y
  have hsub : X ⊆ Y := by
    rintro M (rfl | rfl) <;> simp only [Y, Set.mem_ofPred_eq, Matrix.neg_apply,
      Matrix.one_apply_eq] <;> norm_num
  have hXne : X.Nonempty := ⟨1, Or.inr rfl⟩
  have hYbdd : Bornology.IsBounded Y := by
    rw [isBounded_matrix_iff_spectralNorm]
    exact ⟨1, fun M ⟨h1, h2⟩ ↦ by rw [spectralNorm_fin1]; exact abs_le.mpr ⟨h1, h2⟩⟩
  have hXrad : intrinsicChebRadius X = 2 := by
    rw [intrinsicChebRadius_def]
    have hsupX : ∀ C ∈ X, sSup ((fun Z ↦ Matrix.spectralNorm (C - Z)) '' X) = 2 := by
      rintro C (rfl | rfl)
      · refine le_antisymm (csSup_le (hXne.image _) ?_) (le_csSup ?_ ⟨1, Or.inr rfl, ?_⟩)
        · rintro _ ⟨Z, rfl | rfl, rfl⟩ <;> dsimp only <;> rw [spectralNorm_fin1] <;> norm_num
        · exact ⟨2, by rintro _ ⟨Z, rfl | rfl, rfl⟩ <;> dsimp only <;> rw [spectralNorm_fin1] <;>
            norm_num⟩
        · dsimp only; rw [spectralNorm_fin1]; norm_num
      · refine le_antisymm (csSup_le (hXne.image _) ?_) (le_csSup ?_ ⟨-1, Or.inl rfl, ?_⟩)
        · rintro _ ⟨Z, rfl | rfl, rfl⟩ <;> dsimp only <;> rw [spectralNorm_fin1] <;> norm_num
        · exact ⟨2, by rintro _ ⟨Z, rfl | rfl, rfl⟩ <;> dsimp only <;> rw [spectralNorm_fin1] <;>
            norm_num⟩
        · dsimp only; rw [spectralNorm_fin1]; norm_num
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨1, Or.inr rfl, (hsupX 1 (Or.inr rfl)).symm⟩)
      (le_csInf ⟨2, 1, Or.inr rfl, (hsupX 1 (Or.inr rfl)).symm⟩ ?_)
    · rintro r ⟨C, hC, rfl⟩; rw [hsupX C hC]; norm_num
    · rintro r ⟨C, hC, rfl⟩; rw [hsupX C hC]
  have hYrad : intrinsicChebRadius Y = 1 := by
    rw [intrinsicChebRadius_def]
    have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Y := by simp [Y]
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Y := by simp [Y]
    have hm1 : -(1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Y := by
      simp only [Y, Set.mem_ofPred_eq, Matrix.neg_apply, Matrix.one_apply_eq]; norm_num
    have hsup0 : sSup ((fun Z ↦ Matrix.spectralNorm ((0 : Matrix (Fin 1) (Fin 1) ℝ) - Z)) '' Y) =
        1 := by
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) ?_) (le_csSup ?_ ⟨1, h1, ?_⟩)
      · rintro _ ⟨Z, ⟨hz1, hz2⟩, rfl⟩
        dsimp only; rw [zero_sub, Matrix.spectralNorm_neg, spectralNorm_fin1]
        exact abs_le.mpr ⟨hz1, hz2⟩
      · exact ⟨1, by rintro _ ⟨Z, ⟨hz1, hz2⟩, rfl⟩; dsimp only; rw [zero_sub,
          Matrix.spectralNorm_neg, spectralNorm_fin1]; exact abs_le.mpr ⟨hz1, hz2⟩⟩
      · dsimp only; rw [zero_sub, Matrix.spectralNorm_neg, spectralNorm_fin1]; simp
    have hge1 : ∀ C ∈ Y, 1 ≤ sSup ((fun Z ↦ Matrix.spectralNorm (C - Z)) '' Y) := by
      intro C _
      have hbddC : BddAbove ((fun Z ↦ Matrix.spectralNorm (C - Z)) '' Y) := by
        refine ⟨|C 0 0| + 1, ?_⟩
        rintro _ ⟨Z, ⟨hz1, hz2⟩, rfl⟩
        dsimp only; rw [spectralNorm_fin1]
        have hz : |Z 0 0| ≤ 1 := abs_le.mpr ⟨hz1, hz2⟩
        exact (abs_sub _ _).trans (by linarith)
      have hpos := le_csSup hbddC (Set.mem_image_of_mem _ h1)
      have hneg := le_csSup hbddC (Set.mem_image_of_mem _ hm1)
      have hpos' : 1 - C 0 0 ≤ Matrix.spectralNorm (C - 1) := by
        rw [spectralNorm_fin1]; simp only [Matrix.sub_apply, Matrix.one_apply_eq]
        exact (le_abs_self _).trans_eq (abs_sub_comm _ _)
      have hneg' : C 0 0 + 1 ≤ Matrix.spectralNorm (C - -1) := by
        rw [spectralNorm_fin1]; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq]
        exact (le_abs_self _).trans_eq (by ring_nf)
      linarith
    refine le_antisymm (csInf_le ⟨1, ?_⟩ ⟨0, h0, hsup0.symm⟩)
      (le_csInf ⟨1, 0, h0, hsup0.symm⟩ ?_)
    · rintro r ⟨C, hC, rfl⟩; exact hge1 C hC
    · rintro r ⟨C, hC, rfl⟩; exact hge1 C hC
  exact ⟨hsub, hXne, hYbdd, hXrad, hYrad, by linarith⟩

end ChebyshevErrata

/-! ### 2. Multi-Input Construction Lemma (`appendix.tex:182`) -/

section ConstructionErratum

/-- **Erratum 2 (`lem:contruction`, `appendix.tex:173-183`, `arXiv:2607.00844v1`)**:
under all hypotheses of `lem:contruction`, the literal conclusion
`∃ x ∈ B_T(A, B), rank H_1(x_{[0,T-1]}) < n` fails for `n = 1, m = 2, T = 4`, `(A, ζ) = (1, 1)`,
`η₀ = [1, 0]ᵀ`, `η₁ = [0, -1]ᵀ`, and `u = [[1,0], [0,1], [1,0], [0,1]]` (where `rank H_1(x) = 1`
for every trajectory). -/
theorem erratum_lem_construction :
    let u : Fin 4 → Fin 2 → ℝ := fun t ↦ if (t : ℕ) % 2 = 0 then ![1, 0] else ![0, 1]
    let η : Fin (Fintype.card (Fin 1) + 1) → Fin 2 → ℝ :=
      fun i ↦ if (i : ℕ) = 0 then ![1, 0] else ![0, -1]
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ζ : Fin 1 → ℝ := ![1]
    let B : Matrix (Fin 1) (Fin 2) ℝ :=
      ∑ i : Fin (Fintype.card (Fin 1) + 1), Matrix.of fun r a ↦ (A ^ (i : ℕ) *ᵥ ζ) r * η i a
    ¬ IsPE u (Fintype.card (Fin 1) + 1) ∧
      η ≠ 0 ∧
      (fun c : Fin (Fintype.card (Fin 1) + 1) × Fin 2 ↦ η c.1 c.2) ᵥ*
        hankelH u (Fintype.card (Fin 1) + 1) = 0 ∧
      Matrix.IsControllable A (Matrix.of fun i (_ : Fin 1) ↦ ζ i) ∧
      (∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
        (fun a : Fin 2 ↦
          ∑ i : Fin (Fintype.card (Fin 1) + 1), z ^ (i : ℕ) * (η i a : ℂ)) ≠ 0) ∧
      Matrix.IsControllable A B ∧
      ¬ ∃ x : Fin 5 → Fin 1 → ℝ,
        (u, x) ∈ restrictedBehavior A B 0 4 ∧
        (hankel1 (statePrefix x)).rank < Fintype.card (Fin 1) := by
  intro u η A ζ B
  have hnotPE : ¬ IsPE u (Fintype.card (Fin 1) + 1) := by
    rw [isPE_iff]
    rintro ⟨_, hrank⟩
    change (hankelH u 2).rank = Fintype.card (Fin 2 × Fin 2) at hrank
    have hle := Matrix.rank_le_card_width (hankelH u 2)
    rw [Fintype.card_prod, Fintype.card_fin] at hrank
    rw [Fintype.card_fin] at hle
    omega
  have hη0 : η ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [η] at h00
  have hker : (fun c : Fin (Fintype.card (Fin 1) + 1) × Fin 2 ↦ η c.1 c.2) ᵥ*
      hankelH u (Fintype.card (Fin 1) + 1) = 0 := by
    have hsum1 : ∀ f : Fin (Fintype.card (Fin 1)) → ℝ, ∑ x, f x = f 0 := fun f ↦
      Finset.sum_eq_single 0
        (fun x _ hx ↦ absurd (Fin.ext (by have := x.isLt; simp at this; omega)) hx)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    ext c
    rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Pi.zero_apply]
    fin_cases c <;> simp [hankelH_apply, η, u, Fin.sum_univ_succ, hsum1]
  have hctrlζ : Matrix.IsControllable A (Matrix.of fun i (_ : Fin 1) ↦ ζ i) := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro y
    have hy : y = (Matrix.of fun i (_ : Fin 1) ↦ ζ i) *ᵥ y := by
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, ζ]
    rw [hy]
    exact Matrix.mulVec_mem_reachableSubmodule _ _ _
  have hspec : ∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
      (fun a : Fin 2 ↦
        ∑ i : Fin (Fintype.card (Fin 1) + 1), z ^ (i : ℕ) * (η i a : ℂ)) ≠ 0 := by
    intro z _ h0
    have h00 := congr_fun h0 0
    simp [η, Fin.sum_univ_succ] at h00
  have hB_eq : B = Matrix.of ![![1, -1]] := by
    ext i j; fin_cases i; fin_cases j <;> simp [B, A, ζ, η, Fin.sum_univ_succ]
  have hB0 : B *ᵥ ![1, 0] = ![1] := by
    rw [hB_eq]; ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
  have hctrlB : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro y
    have hy : y = B *ᵥ ![y 0, 0] := by
      rw [hB_eq]; ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    rw [hy]
    exact Matrix.mulVec_mem_reachableSubmodule _ _ _
  refine ⟨hnotPE, hη0, hker, hctrlζ, hspec, hctrlB, ?_⟩
  rintro ⟨x, hx_beh, hrank_lt⟩
  rw [mem_restrictedBehavior_iff le_rfl] at hx_beh
  obtain ⟨w, hw, hstep⟩ := hx_beh
  have hw0 : w 0 = 0 := (euclidNorm_eq_zero_iff _).mp (le_antisymm (hw 0) (euclidNorm_nonneg _))
  have hx1 : x 1 0 = x 0 0 + 1 := by
    have h0 := congr_fun (hstep 0) 0
    have hu0 : u 0 = ![1, 0] := by simp [u]
    have hB00 : (B *ᵥ u 0) 0 = 1 := by rw [hu0, hB0]; simp
    have hA00 : (A *ᵥ x 0) 0 = x 0 0 := by simp [A]
    simpa [hw0, hA00, hB00] using h0
  rw [Fintype.card_fin, Nat.lt_one_iff] at hrank_lt
  have hmat0 : hankel1 (statePrefix x) = 0 := by
    by_contra hne
    obtain ⟨r, c, hrc⟩ : ∃ r c, hankel1 (statePrefix x) r c ≠ 0 := by
      by_contra hall
      apply hne; ext r c; push Not at hall; exact hall r c
    have hr0 : r = 0 := Subsingleton.elim r 0
    subst hr0
    have hinj : Function.Injective (hankel1 (statePrefix x)).vecMul := by
      intro v₁ v₂ hv
      ext i; fin_cases i
      have hc := congr_fun hv c
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one] at hc
      exact mul_right_cancel₀ hrc hc
    have h1 := (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinj
    rw [Fintype.card_fin] at h1
    omega
  have hx00 : x 0 0 = 0 := by simpa [hankel1_apply] using congr_fun (congr_fun hmat0 0) 0
  have hx10 : x 1 0 = 0 := by simpa [hankel1_apply] using congr_fun (congr_fun hmat0 0) 1
  linarith

end ConstructionErratum

/-! ### 3. Inner QMI Empty Set Under `σ_D = 0` (`appendix.tex:390`) -/

section QMIEmptyErratum

/-- Literal inner QMI matrix `N_in` from `appendix.tex:262-274`. Matches `QMITools.NIn` verbatim
(provided explicitly since `QMITools.NIn` is non-`@[expose]` without an unfolding lemma). -/
def literalNIn {n m : Type*} [DecidableEq n] (ε : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
  Matrix.fromBlocks (ε ^ 2 • (1 : Matrix n n ℝ)) 0 0 0 -
    Matrix.fromRows (hankel1 (stateSuffix x)) (-dataMatrix u x) *
      (Matrix.fromRows (hankel1 (stateSuffix x)) (-dataMatrix u x))ᵀ

theorem literalNIn_def {n m : Type*} [DecidableEq n] (ε : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    literalNIn ε T u x = Matrix.fromBlocks (ε ^ 2 • (1 : Matrix n n ℝ)) 0 0 0 -
      Matrix.fromRows (hankel1 (stateSuffix x)) (-dataMatrix u x) *
        (Matrix.fromRows (hankel1 (stateSuffix x)) (-dataMatrix u x))ᵀ := by rfl

/-- Sum-of-outer-products form of `literalNIn` matching `appendix.tex:262-274`. -/
theorem literalNIn_eq_sum {n m : Type*} [DecidableEq n] (ε : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    let col : Fin T → Matrix (n ⊕ (n ⊕ m)) (Fin 1) ℝ := fun t ↦ Matrix.of fun r _ ↦
      match r with
      | Sum.inl i => x t.succ i
      | Sum.inr (Sum.inl i) => -x t.castSucc i
      | Sum.inr (Sum.inr a) => -u t a
    literalNIn ε T u x =
      Matrix.fromBlocks (ε ^ 2 • (1 : Matrix n n ℝ)) 0 0 0 - ∑ t : Fin T, col t * (col t)ᵀ := by
  intro col
  rw [literalNIn_def]
  congr 1
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hent : ∀ p : n ⊕ (n ⊕ m),
      Matrix.fromRows (hankel1 (stateSuffix x)) (-dataMatrix u x) p t = col t p 0 := by
    rintro (i | (i | a)) <;> simp [col, dataMatrix_def, hankel1_apply, statePrefix_apply,
      stateSuffix_apply]
  rw [hent r, hent s]

/-- **Erratum 3 (`lem:noisy_rad_lower(a)` proof, `appendix.tex:390`, `arXiv:2607.00844v1`)**:
on the consistent dataset `u = 0`, `x = [1, 1, -1]` (`n = m = 1, T = 2, ε = 1`), we have `σ_D = 0`
and `Σ_D` is unbounded, yet `Z_{n+m}(N_in) = ∅` (hence vacuously bounded), refuting the proof
step claiming `σ_D = 0 → Z_{n+m}(N_in)` is unbounded. -/
theorem erratum_noisy_rad_lower_qmi_empty :
    let u : Fin 2 → Fin 1 → ℝ := 0
    let x : Fin 3 → Fin 1 → ℝ := fun t _ ↦ ![1, 1, -1] t
    (0, 0) ∈ consistentSystems 1 2 u x ∧
      sigmaD u x = 0 ∧
      ¬ Bornology.IsBounded (consistentSystems 1 2 u x) ∧
      qmiSet (literalNIn 1 2 u x) = ∅ ∧
      Bornology.IsBounded (qmiSet (literalNIn 1 2 u x)) := by
  intro u x
  have hcons : ∀ b : Matrix (Fin 1) (Fin 1) ℝ, (0, b) ∈ consistentSystems 1 2 u x := by
    intro b
    rw [mem_consistentSystems_iff, mem_restrictedBehavior_iff zero_le_one]
    refine ⟨fun t _ ↦ if t = 0 then 1 else -1, fun t ↦ ?_, fun t ↦ ?_⟩
    · fin_cases t <;> simp [euclidNorm_def, dotProduct]
    · ext i; fin_cases i; fin_cases t <;> simp [u, x]
  have hsig : sigmaD u x = 0 := by
    rw [sigmaD_def, Fintype.card_fin]
    refine Matrix.singularValue_eq_zero_of_rank_le ?_
    have hnot : ¬ Function.Injective (dataMatrix u x).vecMul := by
      intro hinj
      have h0 : (Pi.single (Sum.inr 0) (1 : ℝ)) ᵥ* dataMatrix u x = 0 := by
        ext t; simp [Matrix.vecMul, dotProduct, dataMatrix_def, u, hankel1_apply]
      have h1 := congr_fun (hinj (h0.trans (Matrix.zero_vecMul _).symm)) (Sum.inr 0)
      simp at h1
    have hle := Matrix.rank_le_card_height (dataMatrix u x)
    have hne : (dataMatrix u x).rank ≠ Fintype.card (Fin 1 ⊕ Fin 1) := fun h ↦
      hnot ((Matrix.rank_eq_card_iff_vecMul_injective _).mp h)
    rw [Fintype.card_sum, Fintype.card_fin] at hle hne
    omega
  have hunb : ¬ Bornology.IsBounded (consistentSystems 1 2 u x) := by
    rw [isBounded_pair_iff_pairSpectralNorm]
    rintro ⟨R, hR⟩
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ max R 0 + 1
    have hle := hR (0, B) (hcons B)
    have hge : max R 0 + 1 ≤ pairSpectralNorm ((0 : Matrix (Fin 1) (Fin 1) ℝ), B) := by
      calc max R 0 + 1 ≤ Matrix.spectralNorm B := by
            rw [spectralNorm_fin1]; simp only [B, Matrix.of_apply]; exact le_abs_self _
        _ ≤ pairSpectralNorm ((0 : Matrix (Fin 1) (Fin 1) ℝ), B) :=
            spectralNorm_snd_le_pairSpectralNorm (0, B)
    linarith [le_max_left R 0]
  have hempty : qmiSet (literalNIn 1 2 u x) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun Z hZ ↦ ?_
    rw [mem_qmiSet_iff] at hZ
    have hpsd := hZ.dotProduct_mulVec_nonneg ![1]
    simp only [star_trivial, Matrix.quadMatForm_def, literalNIn_def] at hpsd
    have hquad : (![1] : Fin 1 → ℝ) ⬝ᵥ
        ((Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) Z)ᵀ *
          (Matrix.fromBlocks ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 0 -
            Matrix.fromRows (hankel1 (stateSuffix x)) (-dataMatrix u x) *
              (Matrix.fromRows (hankel1 (stateSuffix x)) (-dataMatrix u x))ᵀ) *
          Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) Z) *ᵥ ![1] =
        -1 - 2 * Z (Sum.inl 0) 0 ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
        dataMatrix_def, hankel1_apply, statePrefix_apply, stateSuffix_apply, u, x]
      ring
    rw [hquad] at hpsd
    nlinarith [sq_nonneg (Z (Sum.inl 0) 0)]
  exact ⟨hcons 0, hsig, hunb, hempty, by rw [hempty]; exact Bornology.isBounded_empty⟩

end QMIEmptyErratum

/-! ### 4. `ex:help` Threshold Counterexample (`UED_noisy.tex:143`) -/

section ExHelpErratum

private lemma annihilatingCoeffs_one_fin1 :
    annihilatingCoeffs (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = ![-1, 1] := by
  have hdeg : (minpoly ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)).natDegree ≤ 1 := by
    have hdiv := Polynomial.natDegree_le_of_dvd
      (Matrix.minpoly_dvd_charpoly (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (Matrix.charpoly_monic _).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
  have hd1 : annihilatingCoeffs (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 1 :=
    annihilatingCoeffs_last hdeg
  have haev := annihilatingCoeffs_aeval hdeg
  rw [Fin.sum_univ_two] at haev
  have h00 := congr_fun (congr_fun haev 0) 0
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply, hd1] at h00
  have hd0 : annihilatingCoeffs (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 = -1 := by linarith
  ext i; fin_cases i <;> simp [hd0, hd1]

/-- **Erratum 4 (`ex:help`, `UED_noisy.tex:143`, `arXiv:2607.00844v1`)**:
for `ρ = 1, T = 3`, `u = [0, 8.86 ε, 0]` fails `\eqref{eq:th:open_design_noisy_main}` at
`(A, B) = (1, 1) ∈ Σ'_pk` for every `ε > 0`. -/
theorem erratum_exHelp_threshold {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ p ∈ help0SigmaPkPrime 1,
      ε * Real.sqrt (((3 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1)) *
          l1Norm (annihilatingCoeffs p.1 1) * Matrix.spectralNorm (MA p.1 1) +
          (ε / 1) * Real.sqrt ((3 : ℕ) : ℝ) * l1Norm (annihilatingCoeffs p.1 1) ≤
        (MAB p.1 p.2 1 * DA p.1 (Fin 1) 1 *
          hankelH (exHelpU ((886 / 100) * ε)) (1 + 1)).singularValue
          (Fintype.card (Fin 1) + Fintype.card (Fin 1) - 1) := by
  intro hall
  let p₁ : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := (1, 1)
  have hp₁ : p₁ ∈ help0SigmaPkPrime 1 := by
    rw [mem_help0SigmaPkPrime_iff, mem_help0SigmaPk_iff]
    refine ⟨⟨le_rfl, by simp [p₁]⟩, ?_⟩
    simp only [p₁, Matrix.one_apply_eq, abs_one, mul_one]
    have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hs := hall p₁ hp₁
  let u₁ : ℝ := (886 / 100) * ε
  let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ :=
    MAB p₁.1 p₁.2 1 * DA p₁.1 (Fin 1) 1 * hankelH (exHelpU u₁) (1 + 1)
  have hP_entry : P = Matrix.of fun r c ↦ match r with
      | Sum.inl _ => if (c : ℕ) = 0 then 0 else u₁
      | Sum.inr _ => if (c : ℕ) = 0 then u₁ else -u₁ := by
    ext (i | i) c <;> fin_cases i <;> fin_cases c <;>
      simp [P, p₁, Matrix.mul_apply, Fintype.sum_prod_type, DA_def, annihilatingCoeffs_one_fin1,
        hankelH_apply]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3 / 5]
  have hmin := Matrix.minSingularValue_mul_norm_le P v
  rw [Matrix.minSingularValue_def, ← Matrix.singularValue_def, Fintype.card_fin] at hmin
  have hv_sq : ‖v‖ ^ 2 = 34 / 25 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_two]; norm_num
  have hPv_sq : ‖P.toEuclideanLin v‖ ^ 2 = u₁ ^ 2 * (13 / 25) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hmul0 : (P.toEuclideanLin v) (Sum.inl 0) = u₁ * (3 / 5) := by
      change (P *ᵥ v.ofLp) (Sum.inl 0) = _
      rw [hP_entry, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [v]
    have hmul1 : (P.toEuclideanLin v) (Sum.inr 0) = u₁ * (2 / 5) := by
      change (P *ᵥ v.ofLp) (Sum.inr 0) = _
      rw [hP_entry, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [v]; ring
    simp only [Fin.sum_univ_one, hmul0, hmul1, Real.norm_eq_abs, sq_abs]
    ring
  have hsv_sq : P.singularValue 1 ^ 2 * (34 / 25) ≤ u₁ ^ 2 * (13 / 25) := by
    have hle := pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg _ _) (norm_nonneg _))
      hmin 2
    rw [mul_pow, hv_sq, hPv_sq] at hle
    exact hle
  have hsv_lt : P.singularValue 1 < 6 * ε := by
    have hsq_lt : P.singularValue 1 ^ 2 < (6 * ε) ^ 2 := by
      have hu₁_sq : u₁ ^ 2 * (13 / 25) < (6 * ε) ^ 2 * (34 / 25) := by
        dsimp [u₁]; nlinarith [sq_pos_of_pos hε]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hd_l1 : l1Norm (annihilatingCoeffs p₁.1 1) = 2 := by
    rw [l1Norm_def, Fin.sum_univ_two]; simp [p₁, annihilatingCoeffs_one_fin1]; norm_num
  have hma : 1 ≤ Matrix.spectralNorm (MA p₁.1 1) := one_le_spectralNorm_MA p₁.1 1
  have h6 : 24 / 10 < Real.sqrt 6 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h3 : 17 / 10 < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hrhs_gt : 6 * ε <
      ε * Real.sqrt (((3 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1)) *
          l1Norm (annihilatingCoeffs p₁.1 1) * Matrix.spectralNorm (MA p₁.1 1) +
        (ε / 1) * Real.sqrt ((3 : ℕ) : ℝ) * l1Norm (annihilatingCoeffs p₁.1 1) := by
    rw [hd_l1]; norm_num only
    have hma_mul :
        ε * Real.sqrt 6 * 2 * 1 ≤ ε * Real.sqrt 6 * 2 * Matrix.spectralNorm (MA p₁.1 1) :=
      mul_le_mul_of_nonneg_left hma (by positivity)
    nlinarith
  change _ ≤ P.singularValue (Fintype.card (Fin 1) + Fintype.card (Fin 1) - 1) at hs
  rw [show Fintype.card (Fin 1) + Fintype.card (Fin 1) - 1 = 1 from rfl] at hs
  linarith

end ExHelpErratum

/-! ### 5. `ex:UED_noisy_unique` & Revisited Errata (`UED_noisy.tex:252, 285, 312`) -/

section ExUEDNoisyUniqueErrata

/-- Parameterized system matrix `A(a₂₁, a₂₂)` in `ex:UED_noisy_unique` (`UED_noisy.tex:219`). -/
def ex5A (a21 a22 : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![(a21 : ℝ), (a22 : ℝ)]]

/-- Input matrix `B = [0; 1]` in `ex:UED_noisy_unique` (`UED_noisy.tex:223`). -/
def ex5B : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1]]

/-- Prior knowledge set `Σ_pk` in `ex:UED_noisy_unique` (`UED_noisy.tex:219-224`). -/
def ex5SigmaPk : Set (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ) :=
  {p | ∃ a21 a22 : ℤ, -5 ≤ a21 ∧ a21 ≤ 5 ∧ -5 ≤ a22 ∧ a22 ≤ 5 ∧ p = (ex5A a21 a22, ex5B)}

/-- Input signal `u_[0,2] = [44, 4, 0]` in `ex:UED_noisy_unique` (`UED_noisy.tex:231-232`). -/
def ex5U : Fin 3 → Fin 1 → ℝ := fun t _ ↦ ![44, 4, 0] t

/-- State trajectory `x_[0,3]` in `ex:UED_noisy_unique` (`UED_noisy.tex:235-238`). -/
def ex5X : Fin 4 → Fin 2 → ℝ := fun t ↦ ![ ![0, 10], ![10, 14], ![14, -18], ![-18, 82] ] t

/-- **Erratum 5a (`ex:UED_noisy_unique`, `UED_noisy.tex:252`, `arXiv:2607.00844v1`)**:
the smallest singular value `σ_3(H)` of the stacked data matrix is strictly larger than
`15.24` (and hence `≠ 15.2387` as printed in `UED_noisy.tex:252`). -/
theorem erratum_exUEDNoisyUnique_sigma3 :
    1524 / 100 ≤ (dataMatrix ex5U ex5X).singularValue 2 ∧
      1524 / 100 ≤ sigmaD ex5U ex5X ∧
      (dataMatrix ex5U ex5X).singularValue 2 ≠ 152387 / 10000 := by
  let H := dataMatrix ex5U ex5X
  have hH_sos : ∀ v : Fin 3 → ℝ,
      (1524 / 100 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ (H *ᵥ v) ⬝ᵥ (H *ᵥ v) := by
    intro v
    have h0 : (H *ᵥ v) (Sum.inl 0) = 10 * v 1 + 14 * v 2 := by
      simp [H, dataMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex5X, hankel1_apply,
        statePrefix_apply]
    have h1 : (H *ᵥ v) (Sum.inl 1) = 10 * v 0 + 14 * v 1 - 18 * v 2 := by
      simp [H, dataMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex5X, hankel1_apply,
        statePrefix_apply]; ring
    have h2 : (H *ᵥ v) (Sum.inr 0) = 44 * v 0 + 4 * v 1 := by
      simp [H, dataMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex5U, hankel1_apply]
    have hdot : (H *ᵥ v) ⬝ᵥ (H *ᵥ v) =
        (10 * v 1 + 14 * v 2) ^ 2 + (10 * v 0 + 14 * v 1 - 18 * v 2) ^ 2 +
          (44 * v 0 + 4 * v 1) ^ 2 := by
      rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, h0, h1, h2]
      ring
    have hid : (H *ᵥ v) ⬝ᵥ (H *ᵥ v) - (1524 / 100 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) =
        1800 * (v 0 + (7 / 40) * v 1 - (1 / 10) * v 2) ^ 2 + 3 * (v 0 + (1 / 3) * v 1) ^ 2 +
          24 * (v 1 - (10 / 3) * v 2) ^ 2 + (v 1 / 2 - v 2) ^ 2 +
          (464 / 625) * v 0 ^ 2 + (511 / 15000) * v 1 ^ 2 + (3892 / 1875) * v 2 ^ 2 := by
      rw [hdot]; ring
    have hnn : 0 ≤ (H *ᵥ v) ⬝ᵥ (H *ᵥ v) - (1524 / 100 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
      rw [hid]; positivity
    linarith
  have hlt : 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace]; decide
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨2, hlt⟩
  let w : EuclideanSpace ℝ (Fin 3) := H.toEuclideanLin.rightSingularBasis i₀
  have hw_norm : ‖w‖ = 1 := H.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one i₀
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have hnsq := EuclideanSpace.norm_sq_eq w
    rw [hw_norm, one_pow, Fin.sum_univ_three] at hnsq
    simpa [Real.norm_eq_abs, sq_abs] using hnsq.symm
  have hw_apply : ‖H.toEuclideanLin w‖ = H.singularValue 2 := by
    rw [Matrix.singularValue_def]; exact H.toEuclideanLin.norm_apply_rightSingularBasis i₀
  have hnorm_sq : ‖H.toEuclideanLin w‖ ^ 2 = (H *ᵥ w.ofLp) ⬝ᵥ (H *ᵥ w.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp [Matrix.toEuclideanLin, Real.norm_eq_abs, sq]
  have hsos := hH_sos w.ofLp
  change (1524 / 100 : ℝ) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) ≤ _ at hsos
  rw [hw_sq, mul_one, ← hnorm_sq, hw_apply] at hsos
  have hge : 1524 / 100 ≤ H.singularValue 2 := by
    nlinarith [Matrix.singularValue_nonneg H 2]
  have hsig : sigmaD ex5U ex5X = H.singularValue 2 := by
    rw [sigmaD_def, Fintype.card_fin]; rfl
  refine ⟨hge, hsig ▸ hge, fun heq ↦ by linarith⟩

private lemma annihilatingCoeffs_ex5 :
    annihilatingCoeffs (ex5A 5 (-5)) 2 = ![-5, 5, 1] := by
  let A := ex5A 5 (-5)
  have hdeg : (minpoly ℝ A).natDegree ≤ 2 := by
    have hdiv := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
      (Matrix.charpoly_monic A).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
  have hd2 : annihilatingCoeffs A 2 2 = 1 := annihilatingCoeffs_last hdeg
  have haev := annihilatingCoeffs_aeval hdeg
  have hA2 : A ^ 2 = (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (5 : ℝ) • A := by
    ext i j
    simp only [pow_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, A, ex5A]
    fin_cases i <;> fin_cases j <;> simp
  rw [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, hd2,
    one_smul, hA2] at haev
  have h01 := congr_fun (congr_fun haev 0) 1
  have h00 := congr_fun (congr_fun haev 0) 0
  have hA00 : A 0 0 = 0 := by simp [A, ex5A]
  have hA01 : A 0 1 = 1 := by simp [A, ex5A]
  have h100 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by simp
  have h101 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, hA00, hA01, h100, h101,
    smul_eq_mul, Matrix.zero_apply] at h01 h00
  have hd1 : annihilatingCoeffs A 2 1 = 5 := by linarith
  have hd0 : annihilatingCoeffs A 2 0 = -5 := by linarith
  ext i; fin_cases i <;> simp [A, hd0, hd1, hd2]

/-- **Erratum 5b (`ex:UED_noisy_unique` revisited, `UED_noisy.tex:285, 312`,
`arXiv:2607.00844v1`)**: at `(a_{21}, a_{22}) = (5, -5) ∈ Σ_pk` and
`(f_1, f_2) = (1, -10) ∈ Σ_pk - Σ_pk`, `ε = 0.01`, the claimed upper bound `< 3.1` in
`UED_noisy.tex:312` fails, and `\eqref{eq:th:GM_noisy_generalized-1}` fails for `u = [44, 4, 0]`
(`LHS = 4 < RHS`). -/
theorem erratum_exUEDNoisyUnique_revisited :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ex5A 5 (-5)
    let B : Matrix (Fin 2) (Fin 1) ℝ := ex5B
    let A' : Matrix (Fin 2) (Fin 2) ℝ := ex5A 4 5
    let F : Matrix (Fin 2) (Fin 2) ℝ := A - A'
    let G : Matrix (Fin 2) (Fin 1) ℝ := 0
    (A, B) ∈ ex5SigmaPk ∧ (A', B) ∈ ex5SigmaPk ∧
      (F, G) ∈ ex5SigmaPk - ex5SigmaPk ∧ (F, G) ≠ 0 ∧
      annihilatingCoeffs A 2 = ![-5, 5, 1] ∧
      (31 / 10 : ℝ) < (1 / 100) * Real.sqrt 2 * l1Norm (annihilatingCoeffs A 2) *
        (2 + Real.sqrt 3 * Matrix.spectralNorm (MA A 2) * Matrix.spectralNorm F) ∧
      Matrix.spectralNorm (Matrix.fromCols F G * MAB A B 2 * DA A (Fin 1) 2 *
        hankelH ex5U (2 + 1)) = 4 ∧
      Matrix.spectralNorm (Matrix.fromCols F G * MAB A B 2 * DA A (Fin 1) 2 *
        hankelH ex5U (2 + 1)) <
        (1 / 100) * Real.sqrt 3 * l1Norm (annihilatingCoeffs A 2) *
          (2 + Matrix.spectralNorm (MA A 2) * Matrix.spectralNorm F *
            Real.sqrt ((Fintype.card (Fin 2) : ℝ) + 1)) := by
  intro A B A' F G
  have hp : (A, B) ∈ ex5SigmaPk := ⟨5, -5, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  have hq : (A', B) ∈ ex5SigmaPk := ⟨4, 5, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  have hFG_mem : (F, G) ∈ ex5SigmaPk - ex5SigmaPk := by
    have heq : (F, G) = (A, B) - (A', B) := by ext i j <;> simp [F, G]
    rw [heq]; exact Set.sub_mem_sub hp hq
  have hFG_ne : (F, G) ≠ 0 := by
    intro h0
    have h10 := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ ↦ p.1 1 0) h0
    simp [F, A, A', ex5A] at h10; norm_num at h10
  have hl1 : l1Norm (annihilatingCoeffs A 2) = 11 := by
    rw [l1Norm_def, Fin.sum_univ_three, annihilatingCoeffs_ex5]
    simp; norm_num
  have hMA : 5 ≤ Matrix.spectralNorm (MA A 2) := by
    let w : Fin 3 × Fin 2 → ℝ := fun c ↦ if c = (2, 1) then 1 else 0
    have hw : euclidNorm w = 1 := by simp [euclidNorm_def, w, dotProduct]
    have hmul : (MA A 2 *ᵥ w) (Sum.inl 0) = 1 ∧ (MA A 2 *ᵥ w) (Sum.inl 1) = -5 := by
      constructor <;> simp [Matrix.mulVec, dotProduct, w, A, ex5A]
    have h5 : 5 ≤ euclidNorm (MA A 2 *ᵥ w) := by
      rw [euclidNorm_def, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hmul.1, hmul.2]
      have hsum_nn : 0 ≤ ∑ a : Fin 2,
          (MA A 2 *ᵥ w) (Sum.inr a) * (MA A 2 *ᵥ w) (Sum.inr a) :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      calc (5 : ℝ) = Real.sqrt (5 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 * 1 + -5 * -5 +
              ∑ a : Fin 2, (MA A 2 *ᵥ w) (Sum.inr a) * (MA A 2 *ᵥ w) (Sum.inr a)) :=
            Real.sqrt_le_sqrt (by linarith)
    have hle := euclidNorm_mulVec_le (MA A 2) w
    rw [hw, mul_one] at hle
    exact h5.trans hle
  have hF : 10 ≤ Matrix.spectralNorm F := by
    let v : Fin 2 → ℝ := ![0, 1]
    have hv : euclidNorm v = 1 := by simp [euclidNorm_def, v, dotProduct]
    have hmul : euclidNorm (F *ᵥ v) = 10 := by
      have hv0 : (F *ᵥ v) 0 = 0 := by simp [Matrix.mulVec, dotProduct, F, A, A', ex5A, v]
      have hv1 : (F *ᵥ v) 1 = -10 := by
        simp [Matrix.mulVec, dotProduct, F, A, A', ex5A, v]; norm_num
      rw [euclidNorm_def, dotProduct, Fin.sum_univ_two, hv0, hv1, zero_mul, zero_add,
        show (-10 : ℝ) * -10 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hle := euclidNorm_mulVec_le F v
    rwa [hmul, hv, mul_one] at hle
  have hlhs_eq : Matrix.fromCols F G * MAB A B 2 * DA A (Fin 1) 2 * hankelH ex5U (2 + 1) =
      Matrix.of ![![0], ![4]] := by
    have hdA : annihilatingCoeffs A 2 = ![-5, 5, 1] := annihilatingCoeffs_ex5
    rw [DA_def, hdA]
    ext i c; fin_cases c
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
    fin_cases i <;>
      simp [F, G, A, A', B, ex5A, ex5B, ex5U, hankelH_apply,
        Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
  have hlhs_norm : Matrix.spectralNorm (Matrix.of ![![(0 : ℝ)], ![4]]) = 4 := by
    refine le_antisymm ?_ ?_
    · rw [spectralNorm_le_iff_euclidNorm (by norm_num)]
      intro v
      have hm : euclidNorm (Matrix.of ![![(0 : ℝ)], ![4]] *ᵥ v) = 4 * |v 0| := by
        have h0 : (Matrix.of ![![(0 : ℝ)], ![4]] *ᵥ v) 0 = 0 := by
          simp [Matrix.mulVec, dotProduct]
        have h1 : (Matrix.of ![![(0 : ℝ)], ![4]] *ᵥ v) 1 = 4 * v 0 := by
          simp [Matrix.mulVec, dotProduct]
        rw [euclidNorm_def, dotProduct, Fin.sum_univ_two, h0, h1, zero_mul, zero_add,
          show (4 * v 0) * (4 * v 0) = (4 * v 0) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_mul,
          abs_of_pos (by norm_num)]
      have hv : euclidNorm v = |v 0| := by
        rw [euclidNorm_def, dotProduct, Fin.sum_univ_one, Real.sqrt_mul_self_eq_abs]
      rw [hm, hv]
    · let v : Fin 1 → ℝ := ![1]
      have hv : euclidNorm v = 1 := by simp [euclidNorm_def, v, dotProduct]
      have hm : euclidNorm (Matrix.of ![![(0 : ℝ)], ![4]] *ᵥ v) = 4 := by
        rw [euclidNorm_def, dotProduct, Fin.sum_univ_two]
        simp [Matrix.mulVec, dotProduct, v]
      have hle := euclidNorm_mulVec_le (Matrix.of ![![(0 : ℝ)], ![4]]) v
      rwa [hm, hv, mul_one] at hle
  have h2 : 14 / 10 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h3 : 17 / 10 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hprod : 50 ≤ Matrix.spectralNorm (MA A 2) * Matrix.spectralNorm F := by nlinarith
  have hrhs1 : (31 / 10 : ℝ) < (1 / 100) * Real.sqrt 2 * l1Norm (annihilatingCoeffs A 2) *
      (2 + Real.sqrt 3 * Matrix.spectralNorm (MA A 2) * Matrix.spectralNorm F) := by
    rw [hl1]
    have hlow : (2 + Real.sqrt 3 * 50) ≤
        2 + Real.sqrt 3 * Matrix.spectralNorm (MA A 2) * Matrix.spectralNorm F := by nlinarith
    nlinarith
  have hrhs2 : 4 < (1 / 100) * Real.sqrt 3 * l1Norm (annihilatingCoeffs A 2) *
      (2 + Matrix.spectralNorm (MA A 2) * Matrix.spectralNorm F *
        Real.sqrt ((Fintype.card (Fin 2) : ℝ) + 1)) := by
    rw [hl1, Fintype.card_fin]; norm_num only
    have hlow : (2 + 50 * Real.sqrt 3) ≤
        2 + Matrix.spectralNorm (MA A 2) * Matrix.spectralNorm F * Real.sqrt 3 := by nlinarith
    nlinarith
  refine ⟨hp, hq, hFG_mem, hFG_ne, annihilatingCoeffs_ex5, hrhs1, ?_, ?_⟩
  · rw [hlhs_eq, hlhs_norm]
  · rwa [hlhs_eq, hlhs_norm]

end ExUEDNoisyUniqueErrata

/-! ### 6. Example 1 Orbital Motion Matrix Identity (`examples.tex:107-112`) -/

section Ex1Erratum

private lemma annihilatingCoeffs_ex1 :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![2, -2, 2, 2], ![2, -1, -2, 2]]
    annihilatingCoeffs A 4 = ![2, -6, 7, -4, 1] := by
  intro A
  have hdeg : (minpoly ℝ A).natDegree ≤ 4 := by
    have hdiv := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
      (Matrix.charpoly_monic A).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
  have hd4 : annihilatingCoeffs A 4 4 = 1 := annihilatingCoeffs_last hdeg
  have haev := annihilatingCoeffs_aeval hdeg
  let e0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hmv : (∑ i : Fin 5, annihilatingCoeffs A 4 i • A ^ (i : ℕ)) *ᵥ e0 = 0 := by
    rw [haev, Matrix.zero_mulVec]
  have hA1 : A *ᵥ e0 = ![0, 0, 2, 2] := by
    ext i; fin_cases i <;> simp [A, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hA2 : (A ^ 2) *ᵥ e0 = ![2, 2, 8, 0] := by
    rw [pow_two, ← Matrix.mulVec_mulVec, hA1]
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
  have hA3 : (A ^ 3) *ᵥ e0 = ![8, 0, 16, -14] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hA2]
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hA4 : (A ^ 4) *ᵥ e0 = ![16, -14, 20, -44] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hA3]
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  rw [Matrix.sum_mulVec, Fin.sum_univ_five] at hmv
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 by rfl,
    show ((4 : Fin 5) : ℕ) = 4 by rfl, pow_zero, pow_one, Matrix.one_mulVec, Matrix.smul_mulVec,
    hA1, hA2, hA3, hA4, hd4, one_smul] at hmv
  have c0 := congr_fun hmv 0; have c1 := congr_fun hmv 1
  have c2 := congr_fun hmv 2; have c3 := congr_fun hmv 3
  simp [e0] at c0 c1 c2 c3
  have hd2 : annihilatingCoeffs A 4 2 = 7 := by linarith
  have hd3 : annihilatingCoeffs A 4 3 = -4 := by linarith
  have hd1 : annihilatingCoeffs A 4 1 = -6 := by linarith
  have hd0 : annihilatingCoeffs A 4 0 = 2 := by linarith
  ext i; fin_cases i <;> simp [hd0, hd1, hd2, hd3, hd4]

/-- **Erratum 6 (`eq:ex1_nonzero`, `examples.tex:107-112`, `arXiv:2607.00844v1`)**:
at `τ = m = θ = 1, f₁ = 1, f₂ = 0, g = 0` and `u = [e₀, 0, 0, 0, 0, e₀]`, the `(3, 1)` and
`(4, 1)` entries (0-indexed rows `2` and `3`, column `0`) of `[F  G] M_{A,B} D_A H_5(u)` are `1`
and `0`, refuting `examples.tex:110-111` (which printed `0` and `1` respectively). -/
theorem erratum_ex1_nonzero :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![2, -2, 2, 2], ![2, -1, -2, 2]]
    let B : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![0, 0], ![0, 0], ![1, 0], ![0, 1]]
    let F : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]]
    let G : Matrix (Fin 4) (Fin 2) ℝ := 0
    let u : Fin 6 → Fin 2 → ℝ := fun t ↦ if t = 0 ∨ t = 5 then ![1, 0] else 0
    let M : Matrix (Fin 4) (Fin (6 + 1 - (4 + 1))) ℝ :=
      Matrix.fromCols F G * MAB A B 4 * DA A (Fin 2) 4 * hankelH u 5
    annihilatingCoeffs A 4 = ![2, -6, 7, -4, 1] ∧
      M 2 0 = 1 ∧ M 3 0 = 0 ∧ M 2 1 = 0 ∧ M 3 1 = 0 ∧
      M ≠ Matrix.of ![![0, 0], ![0, 0], ![0, 0], ![1, 0]] := by
  intro A B F G u M
  have hdeg : (minpoly ℝ A).natDegree ≤ 4 := by
    have hdiv := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
      (Matrix.charpoly_monic A).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
  let xNat : ℕ → Fin 4 → ℝ := fun t ↦ Nat.rec 0 (fun s prev ↦ A *ᵥ prev + B *ᵥ extendFin u s) t
  let x : Fin 7 → Fin 4 → ℝ := fun t ↦ xNat t
  have hx_step : ∀ t : Fin 6, x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t + (0 : Fin 6 → Fin 4 → ℝ) t :=
    fun t ↦ by simp [x, xNat, Fin.val_succ, Fin.val_castSucc]
  have hid := traj_shiftSelectorQ_identity hdeg hx_step F G
  dsimp only at hid
  have hw0 : hankelH (0 : Fin 6 → Fin 4 → ℝ) 5 = 0 := by
    ext r c; rw [hankelH_apply _ 5 r c (by decide)]; rfl
  rw [hw0, Matrix.mul_zero, add_zero] at hid
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = ![0, 0, 1, 0] := by
    have h := hx_step 0
    change x 1 = A *ᵥ x 0 + B *ᵥ u 0 + (0 : Fin 6 → Fin 4 → ℝ) 0 at h
    rw [h, hx0, Matrix.mulVec_zero, zero_add, Pi.zero_apply, add_zero]
    ext i; fin_cases i <;> simp [B, u, Matrix.mulVec, dotProduct]
  have hx2 : x 2 = ![1, 0, 2, -2] := by
    have h := hx_step 1
    change x 2 = A *ᵥ x 1 + B *ᵥ u 1 + (0 : Fin 6 → Fin 4 → ℝ) 1 at h
    rw [h, hx1, Pi.zero_apply, add_zero]
    ext i; fin_cases i <;> simp [A, B, u]
  have hx3 : x 3 = ![2, -2, 2, -6] := by
    have h := hx_step 2
    change x 3 = A *ᵥ x 2 + B *ᵥ u 2 + (0 : Fin 6 → Fin 4 → ℝ) 2 at h
    rw [h, hx2, Pi.zero_apply, add_zero]
    ext i; fin_cases i <;> simp [A, B, u]; norm_num
  have hx4 : x 4 = ![2, -6, 0, -10] := by
    have h := hx_step 3
    change x 4 = A *ᵥ x 3 + B *ᵥ u 3 + (0 : Fin 6 → Fin 4 → ℝ) 3 at h
    rw [h, hx3, Pi.zero_apply, add_zero]
    ext i; fin_cases i <;> simp [A, B, u] <;> norm_num
  have hx5 : x 5 = ![0, -10, -4, -10] := by
    have h := hx_step 4
    change x 5 = A *ᵥ x 4 + B *ᵥ u 4 + (0 : Fin 6 → Fin 4 → ℝ) 4 at h
    rw [h, hx4, Pi.zero_apply, add_zero]
    ext i; fin_cases i <;> simp [A, B, u] <;> norm_num
  have hM_entry : ∀ (r : Fin 4) (c : Fin 2), M r c =
      ∑ i : Fin 5, annihilatingCoeffs A 4 i * (F *ᵥ x ⟨(c : ℕ) + (i : ℕ), by omega⟩) r := by
    intro r c
    change (Matrix.fromCols F G * MAB A B 4 * DA A (Fin 2) 4 * hankelH u 5) r c = _
    rw [← hid, Matrix.mul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, hankel1_apply,
      shiftSelectorQ_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let t₀ : Fin 6 := ⟨(c : ℕ) + (i : ℕ), by omega⟩
    rw [Finset.sum_eq_single t₀]
    · have ht : (c : ℕ) + (i : ℕ) = (i : ℕ) + (c : ℕ) := Nat.add_comm _ _
      simp [t₀, ht, G, mul_comm]
    · intro t _ hne
      have hne' : (t : ℕ) ≠ (i : ℕ) + (c : ℕ) := fun h ↦ hne (Fin.ext (by dsimp [t₀]; omega))
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hF0 : (F *ᵥ x 0) = ![0, 0, 0, 0] := by
    rw [hx0]; ext i; fin_cases i <;> simp [F]
  have hF1 : (F *ᵥ x 1) = ![0, 0, 0, 0] := by
    rw [hx1]; ext i; fin_cases i <;> simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hF2 : (F *ᵥ x 2) = ![0, 0, 1, 0] := by
    rw [hx2]; ext i; fin_cases i <;> simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hF3 : (F *ᵥ x 3) = ![0, 0, 2, 0] := by
    rw [hx3]; ext i; fin_cases i <;> simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hF4 : (F *ᵥ x 4) = ![0, 0, 2, 0] := by
    rw [hx4]; ext i; fin_cases i <;> simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hF5 : (F *ᵥ x 5) = ![0, 0, 0, 0] := by
    rw [hx5]; ext i; fin_cases i <;> simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hM20 : M 2 0 = 1 := by
    rw [hM_entry, Fin.sum_univ_five, annihilatingCoeffs_ex1]
    simp [hF0, hF1, hF2, hF3, hF4]; norm_num
  have hM30 : M 3 0 = 0 := by
    rw [hM_entry, Fin.sum_univ_five, annihilatingCoeffs_ex1]
    simp [hF0, hF1, hF2, hF3, hF4]
  have hM21 : M 2 1 = 0 := by
    rw [hM_entry, Fin.sum_univ_five, annihilatingCoeffs_ex1]
    simp [hF1, hF2, hF3, hF4, hF5]; norm_num
  have hM31 : M 3 1 = 0 := by
    rw [hM_entry, Fin.sum_univ_five, annihilatingCoeffs_ex1]
    simp [hF1, hF2, hF3, hF4, hF5]
  refine ⟨annihilatingCoeffs_ex1, hM20, hM30, hM21, hM31, fun h ↦ ?_⟩
  have h20 := congr_fun (congr_fun h 2) 0
  rw [hM20] at h20
  simp at h20

end Ex1Erratum

/-! ### 7. Exact-Identification Impossibility Without Boundedness (`UED_noisy.tex:191-194`) -/

section ImpossibleNoisyErratum

/-- Unbounded prior knowledge set
`Σ_pk = {(1, 10^{k+1})} ∪ {(1 + 1/(k+1), 10^{k+1}) : k ∈ ℕ}` refuting `prop:impossible_noisy`
when boundedness is omitted (`UED_noisy.tex:191-194`). -/
def erratumProp7SigmaPk : Set (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) :=
  {p | ∃ k : ℕ,
    p = (1, Matrix.of fun _ _ ↦ (10 : ℝ) ^ (k + 1)) ∨
    p = (Matrix.of fun _ _ ↦ 1 + 1 / ((k : ℝ) + 1),
      Matrix.of fun _ _ ↦ (10 : ℝ) ^ (k + 1))}

private lemma six_mul_succ_lt_ten_pow (k : ℕ) : 6 * ((k : ℝ) + 1) < (10 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      calc 6 * ((k + 1 : ℕ) + 1 : ℝ)
          = 6 * ((k : ℝ) + 1) + 6 := by push_cast; ring
        _ ≤ 10 * (6 * ((k : ℝ) + 1)) := by nlinarith
        _ < 10 * (10 : ℝ) ^ (k + 1) := by nlinarith
        _ = (10 : ℝ) ^ ((k + 1) + 1) := by ring

private lemma ten_pow_le_of_lt {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    10 * (10 : ℝ) ^ (k₁ + 1) ≤ (10 : ℝ) ^ (k₂ + 1) := by
  have hpow : (10 : ℝ) ^ (k₁ + 2) ≤ (10 : ℝ) ^ (k₂ + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc 10 * (10 : ℝ) ^ (k₁ + 1) = (10 : ℝ) ^ (k₁ + 2) := by ring
    _ ≤ (10 : ℝ) ^ (k₂ + 1) := hpow

/-- **Erratum 7 (`prop:impossible_noisy`, `UED_noisy.tex:191-194`, `arXiv:2607.00844v1`)**:
without boundedness of `Σ_pk`, the literal implication of Proposition 6 fails at `ε = 1 > 0`:
`erratumProp7SigmaPk` enables universal experiment design for exact identification (`T = 2`,
`u = [1, 0]`), yet is not uniformly discrete (`δ_pk = 0`). -/
theorem erratum_propImpossibleNoisy_unbounded :
    erratumProp7SigmaPk.Nonempty ∧
      EnablesUniversalDesign erratumProp7SigmaPk 1 0 ∧
      ¬ IsUniformlyDiscrete erratumProp7SigmaPk := by
  have hne : erratumProp7SigmaPk.Nonempty :=
    ⟨(1, Matrix.of fun _ _ ↦ (10 : ℝ) ^ (0 + 1)), 0, Or.inl rfl⟩
  let u : Fin 2 → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 1 else 0
  have huniv : IsUniversalInput erratumProp7SigmaPk 1 0 2 u := by
    rw [isUniversalInput_iff]
    intro _ _ x _
    rw [isInformativeFor_zero_iff]
    rintro p₁ ⟨hp₁_cons, hp₁_pk⟩ p₂ ⟨hp₂_cons, hp₂_pk⟩
    rw [mem_consistentSystems_iff, mem_restrictedBehavior_iff zero_le_one] at hp₁_cons hp₂_cons
    obtain ⟨w₁, hw₁, hx₁⟩ := hp₁_cons
    obtain ⟨w₂, hw₂, hx₂⟩ := hp₂_cons
    obtain ⟨k₁, h₁⟩ := hp₁_pk
    obtain ⟨k₂, h₂⟩ := hp₂_pk
    have hw_le : ∀ (w : Fin 2 → Fin 1 → ℝ), (∀ t, euclidNorm (w t) ≤ 1) →
        ∀ t, |w t 0| ≤ 1 := fun w hw t ↦ by
      have h := hw t
      rw [euclidNorm_def, dotProduct, Fin.sum_univ_one, Real.sqrt_mul_self_eq_abs] at h
      exact h
    have hw₁_le := hw_le w₁ hw₁
    have hw₂_le := hw_le w₂ hw₂
    let a₁ : ℝ := p₁.1 0 0; let b₁ : ℝ := p₁.2 0 0
    let a₂ : ℝ := p₂.1 0 0; let b₂ : ℝ := p₂.2 0 0
    have hstep_eq : ∀ (p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ)
        (w : Fin 2 → Fin 1 → ℝ),
        (∀ t : Fin 2, x t.succ = p.1 *ᵥ x t.castSucc + p.2 *ᵥ u t + w t) →
        x 1 0 - p.1 0 0 * x 0 0 - p.2 0 0 = w 0 0 ∧
          x 2 0 - p.1 0 0 * x 1 0 = w 1 0 := fun p w hx ↦ by
      have h0 := congrFun (hx 0) 0
      have h1 := congrFun (hx 1) 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply, u,
        Fin.succ_zero_eq_one, Fin.castSucc_zero, ↓reduceIte, mul_one,
        Fin.succ_one_eq_two, Fin.castSucc_one, Fin.isValue, Fin.reduceEq, mul_zero,
        add_zero] at h0 h1
      constructor <;> linarith
    obtain ⟨he0₁, he1₁⟩ := hstep_eq p₁ w₁ hx₁
    obtain ⟨he0₂, he1₂⟩ := hstep_eq p₂ w₂ hx₂
    have ha_bounds : ∀ {k : ℕ} {p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ},
        (p = (1, Matrix.of fun _ _ ↦ (10 : ℝ) ^ (k + 1)) ∨
          p = (Matrix.of fun _ _ ↦ 1 + 1 / ((k : ℝ) + 1),
            Matrix.of fun _ _ ↦ (10 : ℝ) ^ (k + 1))) →
        1 ≤ p.1 0 0 ∧ p.1 0 0 ≤ 2 ∧ p.2 0 0 = (10 : ℝ) ^ (k + 1) := by
      intro k p hp
      rcases hp with rfl | rfl
      · exact ⟨le_rfl, by norm_num, rfl⟩
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
        have hpos : 0 < 1 / ((k : ℝ) + 1) := div_pos one_pos (by linarith)
        have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk1 (by linarith)
        exact ⟨by simp only [Matrix.of_apply]; linarith,
          by simp only [Matrix.of_apply]; linarith, rfl⟩
    obtain ⟨ha₁_ge, ha₁_le, hb₁_eq⟩ := ha_bounds h₁
    obtain ⟨ha₂_ge, ha₂_le, hb₂_eq⟩ := ha_bounds h₂
    have hdet_le : |a₂ * b₁ - a₁ * b₂| ≤ 6 := by
      have hid : a₂ * b₁ - a₁ * b₂ =
          (a₂ - a₁) * x 1 0 - a₂ * (x 1 0 - a₁ * x 0 0 - b₁) +
            a₁ * (x 1 0 - a₂ * x 0 0 - b₂) := by ring
      rw [hid, he0₁, he0₂]
      have hmid : (a₂ - a₁) * x 1 0 = w₁ 1 0 - w₂ 1 0 := by linarith [he1₁, he1₂]
      rw [hmid]
      have h12 : |w₁ 1 0 - w₂ 1 0| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hw₁_le 1, hw₂_le 1])
      have h1 : |a₂ * w₁ 0 0| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        nlinarith [hw₁_le 0]
      have h2 : |a₁ * w₂ 0 0| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        nlinarith [hw₂_le 0]
      calc |w₁ 1 0 - w₂ 1 0 - a₂ * w₁ 0 0 + a₁ * w₂ 0 0|
          ≤ |w₁ 1 0 - w₂ 1 0 - a₂ * w₁ 0 0| + |a₁ * w₂ 0 0| := abs_add_le _ _
        _ ≤ |w₁ 1 0 - w₂ 1 0| + |a₂ * w₁ 0 0| + |a₁ * w₂ 0 0| := by
            linarith [abs_sub (w₁ 1 0 - w₂ 1 0) (a₂ * w₁ 0 0)]
        _ ≤ 6 := by linarith
    rcases lt_trichotomy k₁ k₂ with hk_lt | hk_eq | hk_gt
    · exfalso
      have hb_big : 10 * b₁ ≤ b₂ := by
        change 10 * p₁.2 0 0 ≤ p₂.2 0 0
        rw [hb₁_eq, hb₂_eq]; exact ten_pow_le_of_lt hk_lt
      have hb₁_pos : 10 ≤ b₁ := by
        change 10 ≤ p₁.2 0 0
        rw [hb₁_eq]
        calc (10 : ℝ) = (10 : ℝ) ^ 1 := by norm_num
          _ ≤ (10 : ℝ) ^ (k₁ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiff_ge : 8 * b₁ ≤ a₁ * b₂ - a₂ * b₁ := by nlinarith
      have habs : a₁ * b₂ - a₂ * b₁ ≤ |a₂ * b₁ - a₁ * b₂| := by
        rw [← neg_sub (a₂ * b₁) (a₁ * b₂)]; exact neg_le_abs _
      linarith
    · subst hk_eq
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · rfl
      · exfalso
        have hdiff : |a₂ * b₁ - a₁ * b₂| = (10 : ℝ) ^ (k₁ + 1) / ((k₁ : ℝ) + 1) := by
          simp only [a₁, a₂, b₁, b₂, Matrix.one_apply_eq, Matrix.of_apply, one_mul]
          rw [show (1 + 1 / ((k₁ : ℝ) + 1)) * (10 : ℝ) ^ (k₁ + 1) - (10 : ℝ) ^ (k₁ + 1) =
              (10 : ℝ) ^ (k₁ + 1) / ((k₁ : ℝ) + 1) by ring, abs_of_nonneg (by positivity)]
        rw [hdiff, div_le_iff₀ (by positivity)] at hdet_le
        linarith [six_mul_succ_lt_ten_pow k₁]
      · exfalso
        have hdiff : |a₂ * b₁ - a₁ * b₂| = (10 : ℝ) ^ (k₁ + 1) / ((k₁ : ℝ) + 1) := by
          simp only [a₁, a₂, b₁, b₂, Matrix.one_apply_eq, Matrix.of_apply, one_mul]
          rw [show (10 : ℝ) ^ (k₁ + 1) - (1 + 1 / ((k₁ : ℝ) + 1)) * (10 : ℝ) ^ (k₁ + 1) =
              -((10 : ℝ) ^ (k₁ + 1) / ((k₁ : ℝ) + 1)) by ring, abs_neg,
              abs_of_nonneg (by positivity)]
        rw [hdiff, div_le_iff₀ (by positivity)] at hdet_le
        linarith [six_mul_succ_lt_ten_pow k₁]
      · rfl
    · exfalso
      have hb_big : 10 * b₂ ≤ b₁ := by
        change 10 * p₂.2 0 0 ≤ p₁.2 0 0
        rw [hb₁_eq, hb₂_eq]; exact ten_pow_le_of_lt hk_gt
      have hb₂_pos : 10 ≤ b₂ := by
        change 10 ≤ p₂.2 0 0
        rw [hb₂_eq]
        calc (10 : ℝ) = (10 : ℝ) ^ 1 := by norm_num
          _ ≤ (10 : ℝ) ^ (k₂ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiff_ge : 8 * b₂ ≤ a₂ * b₁ - a₁ * b₂ := by nlinarith
      have habs : a₂ * b₁ - a₁ * b₂ ≤ |a₂ * b₁ - a₁ * b₂| := le_abs_self _
      linarith
  have hnot_disc : ¬ IsUniformlyDiscrete erratumProp7SigmaPk := by
    rw [isUniformlyDiscrete_iff]
    push Not
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    let p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ :=
      (1, Matrix.of fun _ _ ↦ (10 : ℝ) ^ (k + 1))
    let q : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ :=
      (Matrix.of fun _ _ ↦ 1 + 1 / ((k : ℝ) + 1), Matrix.of fun _ _ ↦ (10 : ℝ) ^ (k + 1))
    have hp : p ∈ erratumProp7SigmaPk := ⟨k, Or.inl rfl⟩
    have hq : q ∈ erratumProp7SigmaPk := ⟨k, Or.inr rfl⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hinv_lt : 1 / ((k : ℝ) + 1) < δ := by
      have hk' : 1 / δ < (k : ℝ) + 1 := lt_trans hk (by linarith)
      rw [div_lt_iff₀ hk_pos]
      rw [div_lt_iff₀ hδ] at hk'
      linarith
    have hne : p ≠ q := by
      intro heq
      have h0 :=
        congrArg (fun x : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦ x.1 0 0) heq
      simp only [p, q, Matrix.one_apply_eq, Matrix.of_apply] at h0
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := div_pos one_pos hk_pos
      linarith
    have hnorm_le : pairSpectralNorm (p - q) ≤ 1 / ((k : ℝ) + 1) := by
      rw [pairSpectralNorm_def, spectralNorm_le_iff_euclidNorm (by positivity)]
      intro v
      have hv0 : (Matrix.fromCols (p - q).1 (p - q).2 *ᵥ v) 0 =
          -(1 / ((k : ℝ) + 1)) * v (Sum.inl 0) := by
        simp [p, q, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      have hl : euclidNorm (Matrix.fromCols (p - q).1 (p - q).2 *ᵥ v) =
          (1 / ((k : ℝ) + 1)) * |v (Sum.inl 0)| := by
        rw [euclidNorm_def, dotProduct, Fin.sum_univ_one, hv0, Real.sqrt_mul_self_eq_abs, abs_mul,
          abs_neg, abs_of_pos (div_pos one_pos hk_pos)]
      have hvr : |v (Sum.inl 0)| ≤ euclidNorm v := by
        refine (sq_le_sq₀ (abs_nonneg _) (euclidNorm_nonneg _)).mp ?_
        rw [sq_abs, euclidNorm_sq, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
          Fin.sum_univ_one]
        nlinarith [mul_self_nonneg (v (Sum.inr 0))]
      rw [hl]
      exact mul_le_mul_of_nonneg_left hvr (by positivity)
    exact ⟨p, hp, q, hq, hne, hnorm_le.trans_lt hinv_lt⟩
  exact ⟨hne, (enablesUniversalDesign_iff _ _ _).mpr ⟨2, by decide, u, huniv⟩, hnot_disc⟩

end ImpossibleNoisyErratum

end Papers.arxiv_2607_00844
