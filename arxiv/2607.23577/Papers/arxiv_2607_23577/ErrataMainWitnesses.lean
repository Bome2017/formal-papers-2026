module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import Papers.arxiv_2607_23577.Carriers
public import Papers.arxiv_2607_23577.BiConvexity
public import Papers.arxiv_2607_23577.TailBounds
public import Papers.arxiv_2607_23577.StrictConvexity
public import Papers.arxiv_2607_23577.NeumannGlasso
public import Papers.arxiv_2607_23577.LocalMinimizer
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Real-Carrier Counterexamples for Assumption 6.2 and Theorem 2 Item 2 (`arXiv:2607.23577v1`)

Constructive, `sorry`-free counterexamples on genuine positive-definite precision matrices and
independent sub-Gaussian probability spaces witnessing compiled-source discrepancies in Assumption
6.2 and Theorem 2 item 2 (`main2.tex`), proved under standard Lean axioms.

## Main declarations

- `assumption_6_2_unbounded_c_counterexample`: witnesses that `HasBoundedHeterogeneity` with
  unbounded `c` (`c = 100`) holds with all standing and threshold assumptions while `(77)` fails on
  the Brouwer radius `r_max` and `(63)` fails on `supNormSupportPosDefBall`.
- `theorem_2_item2_zero_edge_counterexample`: witnesses on a genuine independent sub-Gaussian
  population (`K₁ = 4`, `p = 2`, `gamma = 4`, `n = 10^38`) satisfying all hypotheses of Theorem 2
  (with `c = 1`, `r_max < 1 / 256`, repaired `(84)`) that the unique local Mglasso minimizer
  zeros out an above-threshold true edge `(0, 1)` with strictly positive probability.

## Source correspondence (`main2.tex`)

- `\label{Assumption 6}`, `\label{(77)}`:
  `assumption_6_2_unbounded_c_counterexample`.
- `\label{Theorem 2}` item 2, `\label{(84)}`:
  `theorem_2_item2_zero_edge_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2607_23577

/-! ### 1. Private Finite-Matrix Spectral, Norm, and Hessian Helpers -/

section MatrixHelpers

private lemma finTwo_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ l, P l :=
  fun l ↦ by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> assumption

private lemma sup'_univ_finTwo (g : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty g = max (g 0) (g 1) := by
  simp [Fin.univ_succ, Finset.sup'_insert]

private lemma inf'_univ_finTwo (g : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty g = min (g 0) (g 1) := by
  simp [Fin.univ_succ, Finset.inf'_insert]

private def swapOffDiagMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

private lemma add_smul_swapOffDiag_00 (a b : ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat) 0 0 = a := by
  simp [swapOffDiagMat]

private lemma add_smul_swapOffDiag_01 (a b : ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat) 0 1 = b := by
  simp [swapOffDiagMat]

private lemma isHermitian_add_smul_swapOffDiag (a b : ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapOffDiagMat]

private lemma eq_diag_add_off_swapOffDiag {a b : ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : M = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat) :
    M = (M 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (M 0 1) • swapOffDiagMat := by
  subst h; ext i j; fin_cases i <;> fin_cases j <;> simp [swapOffDiagMat]

private lemma posDef_add_smul_swapOffDiag {a b : ℝ} (hb : |b| < a) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_add_smul_swapOffDiag a b) fun x hx ↦ by
    have hxy : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases not_and_or.mp fun ⟨h0, h1⟩ ↦ hx (funext (finTwo_forall h0 h1)) with h | h
      · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr h)
    rw [show star x ⬝ᵥ (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat) *ᵥ x =
        a * (x 0 ^ 2 + x 1 ^ 2) + 2 * b * x 0 * x 1 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, swapOffDiagMat]; ring]
    rcases le_total 0 b with hb0 | hb0
    · nlinarith [sq_nonneg (x 0 + x 1), mul_pos (sub_pos.mpr (abs_lt.mp hb).2) hxy]
    · nlinarith [sq_nonneg (x 0 - x 1), mul_pos (by linarith [(abs_lt.mp hb).1] : 0 < a + b) hxy]

private lemma entryMaxNorm_add_smul_swapOffDiag (a b : ℝ) :
    Matrix.entryMaxNorm (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat) =
      max |a| |b| :=
  le_antisymm ((Matrix.entryMaxNorm_le_iff _).mpr ⟨le_max_of_le_left (abs_nonneg _),
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [swapOffDiagMat]⟩) (max_le
      ((le_of_eq (by simp [swapOffDiagMat])).trans (Matrix.abs_entry_le_entryMaxNorm _ 0 0))
      ((le_of_eq (by simp [swapOffDiagMat])).trans (Matrix.abs_entry_le_entryMaxNorm _ 0 1)))

private lemma inv_add_smul_swapOffDiag {a b : ℝ} (h : a ^ 2 - b ^ 2 ≠ 0) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat)⁻¹ =
      (a / (a ^ 2 - b ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (-b / (a ^ 2 - b ^ 2)) • swapOffDiagMat :=
  Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, swapOffDiagMat] <;> field_simp [h] <;> ring

private lemma inv_smul_one {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma kappaSigma_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (c : ℝ) :
    kappaSigma (c • (1 : Matrix n n ℝ)) = |c| := by
  rw [kappaSigma_def, lInfOpNorm_smul, lInfOpNorm_one, mul_one]

private lemma kappaEta_diag_smul_one {c : ℝ} (hc : c ≠ 0) :
    kappaEta (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) {(0, 0), (1, 1)} = (c ^ 2)⁻¹ := by
  let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  have hmul : edgeHessianBlock (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) E E *
      ((c ^ 2)⁻¹ • (1 : Matrix E E ℝ)) = 1 := by
    ext ⟨⟨p1, p2⟩, hp⟩ ⟨⟨q1, q2⟩, hq⟩
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, edgeHessianBlock_apply]
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [E] at hp hq ⊢ <;> field_simp [hc]
  let _ : Nonempty E := ⟨⟨(0, 0), by simp [E]⟩⟩
  rw [kappaEta_def, Matrix.inv_eq_right_inv hmul, lInfOpNorm_smul, lInfOpNorm_one, mul_one,
    abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hc))]

private lemma maxRowCard_diag_finTwo :
    maxRowCard ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) = 1 := by decide

private lemma maxRowCard_univ_finTwo :
    maxRowCard (Finset.univ : Finset (Fin 2 × Fin 2)) = 2 := by decide

private lemma isIrrepresentable_diag_finTwo {ι : Type*} (S : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hdiag : ∀ l i j, i ≠ j → S l i j = 0) : IsIrrepresentable S {(0, 0), (1, 1)} 1 :=
  (isIrrepresentable_iff S {(0, 0), (1, 1)} 1).mpr ⟨zero_lt_one, le_rfl, fun l ↦ by
    have hzero : edgeHessianBlock (S l) ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2))ᶜ
        {(0, 0), (1, 1)} = 0 := by
      ext ⟨⟨p1, p2⟩, hp⟩ ⟨⟨q1, q2⟩, hq⟩
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
      fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> simp at hp hq ⊢ <;>
        simp [hdiag l _ _ (by decide : (0 : Fin 2) ≠ 1),
          hdiag l _ _ (by decide : (1 : Fin 2) ≠ 0)]
    rw [hzero, Matrix.zero_mul, lInfOpNorm_zero, sub_self]⟩

private lemma isIrrepresentable_univ_finTwo {ι : Type*} (S : ι → Matrix (Fin 2) (Fin 2) ℝ) :
    IsIrrepresentable S (Finset.univ : Finset (Fin 2 × Fin 2)) 1 :=
  (isIrrepresentable_iff S Finset.univ 1).mpr ⟨zero_lt_one, le_rfl, fun _ ↦ by
    rw [sub_self, lInfOpNorm_le_iff]; exact ⟨le_rfl, fun p ↦ False.elim (by simpa using p.2)⟩⟩

private lemma hasEigenvalueBounds_add_smul_swapOffDiag {ι : Type*} {a b : ι → ℝ} {L₁ : ℝ}
    (hL₁ : 0 < L₁) (hab : ∀ l, L₁ < a l - |b l| ∧ a l + |b l| < L₁⁻¹) :
    HasEigenvalueBounds (fun l ↦ a l • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      b l • swapOffDiagMat) L₁ :=
  (hasEigenvalueBounds_iff _ _).mpr ⟨hL₁, fun l ↦ by
    have hH := isHermitian_add_smul_swapOffDiag (a l) (b l)
    have heig : ∀ k : Fin 2, hH.eigenvalues k = a l + b l ∨ hH.eigenvalues k = a l - b l :=
      fun k ↦ by
        let v : Fin 2 → ℝ := (hH.eigenvectorBasis k).ofLp
        have hv_ne : v ≠ 0 := fun h0 ↦ zero_ne_one <| by
          have hn := hH.eigenvectorBasis.norm_eq_one k
          rwa [show hH.eigenvectorBasis k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
        have hv := hH.mulVec_eigenvectorBasis k
        have h0 : a l * v 0 + b l * v 1 = hH.eigenvalues k * v 0 := by
          simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, swapOffDiagMat]
            using congrFun hv 0
        have h1 : b l * v 0 + a l * v 1 = hH.eigenvalues k * v 1 := by
          simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, swapOffDiagMat]
            using congrFun hv 1
        by_cases hs : v 0 + v 1 = 0
        · by_cases hd : v 0 - v 1 = 0
          · exact False.elim (hv_ne (by ext i; fin_cases i <;> simp <;> linarith))
          · exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
              (hH.eigenvalues k - (a l - b l)) * (v 0 - v 1) = 0)).resolve_right hd))
        · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
            (hH.eigenvalues k - (a l + b l)) * (v 0 + v 1) = 0)).resolve_right hs))
    obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨j, hj⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    obtain ⟨hlo, hhi⟩ := hab l
    have hb : ∀ k, L₁ < hH.eigenvalues k ∧ hH.eigenvalues k < L₁⁻¹ := fun k ↦
      (heig k).elim
        (fun h ↦ h ▸ ⟨by linarith [neg_le_abs (b l)], by linarith [le_abs_self (b l)]⟩)
        (fun h ↦ h ▸ ⟨by linarith [le_abs_self (b l)], by linarith [neg_le_abs (b l)]⟩)
    exact ⟨hH, hi ▸ (hb i).1, hj ▸ (hb j).2⟩⟩

private lemma kappaSigma_inv_add_smul_swapOffDiag {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    kappaSigma (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat)⁻¹ = 1 / (a - b) := by
  have hden : a ^ 2 - b ^ 2 ≠ 0 := by nlinarith
  have ha_pos : 0 < a := hb.trans_lt hba; have hden_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    (a / (a ^ 2 - b ^ 2)) • 1 + (-b / (a ^ 2 - b ^ 2)) • swapOffDiagMat
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, |M i j| = 1 / (a - b) := fun i ↦ by
    have hsum : a / (a ^ 2 - b ^ 2) + b / (a ^ 2 - b ^ 2) = 1 / (a - b) := by
      field_simp [hden]; ring
    fin_cases i <;> simp [M, Fin.sum_univ_two, swapOffDiagMat,
      abs_of_pos (div_pos ha_pos hden_pos), neg_div,
      abs_of_nonneg (div_nonneg hb hden_pos.le)] <;> linarith [one_div (a - b), hsum]
  rw [kappaSigma_def, inv_add_smul_swapOffDiag hden]; change lInfOpNorm M = 1 / (a - b)
  exact le_antisymm ((lInfOpNorm_le_iff M).mpr ⟨by positivity [sub_pos.mpr hba],
    fun i ↦ (hrow i).le⟩) (by linarith [((lInfOpNorm_le_iff M).mp le_rfl).2 0, hrow 0])

private lemma kappaEta_univ_inv_add_smul_swapOffDiag {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    kappaEta (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • swapOffDiagMat)⁻¹ Finset.univ =
      (a + b) ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := a • 1 + b • swapOffDiagMat
  let E : Finset (Fin 2 × Fin 2) := Finset.univ
  have hM_pd : M.PosDef :=
    posDef_add_smul_swapOffDiag (by rwa [abs_of_nonneg hb])
  have hmul : edgeHessianBlock M⁻¹ E E * edgeHessianBlock M E E = 1 := by
    ext p q; rw [Matrix.mul_apply]
    let f : Fin 2 × Fin 2 → ℝ := fun k ↦
      M⁻¹ p.1.1 k.1 * M⁻¹ p.1.2 k.2 * (M k.1 q.1.1 * M k.2 q.1.2)
    calc ∑ k : E, edgeHessianBlock M⁻¹ E E p k * edgeHessianBlock M E E k q
        = ∑ k ∈ E, f k := by simpa [f, edgeHessianBlock_apply] using Finset.sum_coe_sort E f
      _ = (M⁻¹ * M) p.1.1 q.1.1 * (M⁻¹ * M) p.1.2 q.1.2 := by
          change ∑ k : Fin 2 × Fin 2, f k = _
          simp only [f, Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (1 : Matrix E E ℝ) p q := by
          rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_pd.det_pos.ne'),
            Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
          by_cases h : p = q
          · subst h; simp
          · rcases not_and_or.mp (mt (fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2)) h) with
              h1 | h2 <;> [simp [h, h1]; simp [h, h2]]
  have hrow_hess : ∀ p : E, ∑ q : E, |edgeHessianBlock M E E p q| = (a + b) ^ 2 := fun p ↦ by
    have hrow_M : ∀ r : Fin 2, ∑ c : Fin 2, |M r c| = a + b := fun r ↦ by
      fin_cases r
      · simp [M, Fin.sum_univ_two, swapOffDiagMat,
          abs_of_pos (hb.trans_lt hba), abs_of_nonneg hb]
      · simp [M, Fin.sum_univ_two, swapOffDiagMat,
          abs_of_pos (hb.trans_lt hba), abs_of_nonneg hb]; ring
    calc ∑ q : E, |edgeHessianBlock M E E p q|
        = ∑ q ∈ E, |M p.1.1 q.1 * M p.1.2 q.2| := by
          simpa [edgeHessianBlock_apply] using
            Finset.sum_coe_sort E fun q ↦ |M p.1.1 q.1 * M p.1.2 q.2|
      _ = (∑ q₁ : Fin 2, |M p.1.1 q₁|) * (∑ q₂ : Fin 2, |M p.1.2 q₂|) := by
          rw [Fintype.sum_prod_type]; simp_rw [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (a + b) ^ 2 := by rw [hrow_M p.1.1, hrow_M p.1.2, sq]
  rw [kappaEta_def, Matrix.inv_eq_right_inv hmul]
  let p₀ : E := ⟨(0, 0), Finset.mem_univ _⟩
  exact le_antisymm ((lInfOpNorm_le_iff _).mpr ⟨sq_nonneg _, fun p ↦ (hrow_hess p).le⟩)
    (by linarith [((lInfOpNorm_le_iff (edgeHessianBlock M E E)).mp le_rfl).2 p₀, hrow_hess p₀])

end MatrixHelpers

/-! ### 2. Note 4c: Assumption 6.2 Fails Without Bounding `c` Relative to `κsup * (1 + 8/α)` -/

section Note4c

/-- **Note 4c witness**: On diagonal `2 × 2` precision matrices `Ω₀ = ![(18/5) • 1, (2/5) • 1]`
with `c = 100` and `δ = C₁ / (2 d (1 + 8/α)² κsup) = 5 / 78732`, `HasBoundedHeterogeneity` and
all standing assumptions hold, yet `(77)` fails on the Brouwer radius `r_max = 2 / 135` (`< 4/5`)
and `(63)` fails inside `supNormSupportPosDefBall Ω₀ E (C₁ / d)`. -/
theorem assumption_6_2_unbounded_c_counterexample :
    let Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![(18 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
        (2 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let α : ℝ := 1
    let C₁ : ℝ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
    let d : ℝ := (maxRowCard E : ℝ)
    let κsup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E
    let δ : ℝ := C₁ / (2 * d * (1 + 8 / α) ^ 2 * κsup)
    let c : ℝ := 100
    let r_max : ℝ := 2 * κsup * (1 + 8 / α) * δ
    let Ωtilde : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦ Ω₀ l + (-r_max) • 1
    HasCommonSupport Ω₀ E ∧ HasEigenvalueBounds Ω₀ (1 / 5) ∧
      IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α ∧ HasMinSignalStrength Ω₀ E ∧
      HasBoundedHeterogeneity Ω₀ E δ c ∧ 0 < δ ∧
      δ ≤ C₁ / (2 * d * (1 + 8 / α) ^ 2 * κsup) ∧
      r_max = 2 / 135 ∧ r_max ≤ C₁ / d ∧
      (-1 + Real.sqrt (1 + 2 * r_max ^ ((1 : ℝ) / 4))) / 2 < (4 / 5 : ℝ) ∧
      (∀ l : Fin 2, ∀ p ∈ E,
        |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2| = 4 / 5) ∧
      Ωtilde ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) ∧
      (∀ l : Fin 2, Matrix.entryMaxNorm (Ωtilde l - Ω₀ l) ≤ r_max) ∧
      1 < |hetPenaltyGrad Ωtilde 1 0 0| := by
  intro Ω₀ E α C₁ d κsup δ c r_max Ωtilde
  have hS0 : (Ω₀ 0)⁻¹ = (5 / 18 : ℝ) • 1 := by
    simpa [Ω₀] using inv_smul_one (n := Fin 2) (c := (18 / 5 : ℝ)) (by norm_num)
  have hS1 : (Ω₀ 1)⁻¹ = (5 / 2 : ℝ) • 1 := by
    simpa [Ω₀] using inv_smul_one (n := Fin 2) (c := (2 / 5 : ℝ)) (by norm_num)
  have hkS0 : kappaSigma (Ω₀ 0)⁻¹ = 5 / 18 := by rw [hS0, kappaSigma_smul_one]; norm_num
  have hkS1 : kappaSigma (Ω₀ 1)⁻¹ = 5 / 2 := by rw [hS1, kappaSigma_smul_one]; norm_num
  have hkE0 : kappaEta (Ω₀ 0)⁻¹ E = 324 / 25 := by
    rw [hS0, kappaEta_diag_smul_one (by norm_num)]; norm_num
  have hkE1 : kappaEta (Ω₀ 1)⁻¹ E = 4 / 25 := by
    rw [hS1, kappaEta_diag_smul_one (by norm_num)]; norm_num
  have hκsup : κsup = 324 / 25 := by
    dsimp only [κsup]; rw [sup'_univ_finTwo, hkE0, hkE1]; norm_num
  have hC₁ : C₁ = 2 / 15 := by
    dsimp only [C₁]; rw [constC1_def, inf'_univ_finTwo, hkS0, hkS1, hkE0, hkE1]; norm_num
  have hd : d = 1 := by simp [d, E, maxRowCard_diag_finTwo]
  have hδ_eq : δ = 5 / 78732 := by dsimp only [δ]; rw [hC₁, hd, hκsup]; norm_num [α]
  have hr_eq : r_max = 2 / 135 := by dsimp only [r_max]; rw [hκsup, hδ_eq]; norm_num [α]
  have hmean : meanMat Ω₀ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; rw [meanMat_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Ω₀] <;> norm_num
  have hm_two : ∀ p ∈ E, meanMat Ω₀ p.1 p.2 = 2 := fun ⟨i, j⟩ hp ↦ by
    rw [hmean]; fin_cases i <;> fin_cases j <;> simp [E] at hp ⊢
  have h18_lt : (18 / 625 : ℝ) < δ ^ ((1 : ℝ) / 4) := lt_of_pow_lt_pow_left₀ 4
    (Real.rpow_nonneg (by norm_num [hδ_eq]) _) (by
      rw [← Real.rpow_natCast (δ ^ ((1 : ℝ) / 4)), ← Real.rpow_mul (by norm_num [hδ_eq])]
      norm_num [hδ_eq])
  have hhet_ratio : ∀ l : Fin 2, ∀ p ∈ E,
      |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2| = 4 / 5 :=
    fun l ⟨i, j⟩ hp ↦ by
      rw [hmean]; fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [E] at hp ⊢ <;>
        simp [Ω₀] <;> norm_num
  have hr4_lt : r_max ^ ((1 : ℝ) / 4) < 1 :=
    Real.rpow_lt_one (by norm_num [hr_eq]) (by norm_num [hr_eq]) (by norm_num)
  have hsqrt_lt : Real.sqrt (1 + 2 * r_max ^ ((1 : ℝ) / 4)) < 13 / 5 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
  have hsqrt_ge : (13 / 5 : ℝ) ≤ Real.sqrt (1 + 2 * c * δ ^ ((1 : ℝ) / 4)) :=
    Real.le_sqrt_of_sq_le (by dsimp only [c]; linarith)
  have hΩt0 : Ωtilde 0 = (484 / 135 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ωtilde, Ω₀, hr_eq] <;> norm_num
  have hΩt1 : Ωtilde 1 = (52 / 135 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ωtilde, Ω₀, hr_eq] <;> norm_num
  have hnorm_diff : ∀ l : Fin 2, Matrix.entryMaxNorm (Ωtilde l - Ω₀ l) = r_max := fun l ↦ by
    rw [show Ωtilde l - Ω₀ l = (-r_max) • 1 + (0 : ℝ) • swapOffDiagMat by simp [Ωtilde],
      entryMaxNorm_add_smul_swapOffDiag]
    norm_num [hr_eq]
  refine ⟨fun l i j ↦ by fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [Ω₀, E],
    by
      have heig := hasEigenvalueBounds_add_smul_swapOffDiag (a := ![((18 / 5 : ℝ)), (2 / 5 : ℝ)])
        (b := fun _ : Fin 2 ↦ (0 : ℝ)) (L₁ := 1 / 5) (by norm_num)
        (finTwo_forall ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
      simpa only [show (fun l : Fin 2 ↦ (![(18 / 5 : ℝ), (2 / 5 : ℝ)] l) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) + (0 : ℝ) • swapOffDiagMat) = Ω₀ from
        funext (finTwo_forall (by simp [Ω₀]) (by simp [Ω₀]))] using heig,
    isIrrepresentable_diag_finTwo (fun l ↦ (Ω₀ l)⁻¹) (finTwo_forall
      (fun i j hij ↦ by rw [hS0]; simp [hij]) (fun i j hij ↦ by rw [hS1]; simp [hij])),
    (hasMinSignalStrength_iff Ω₀ E).mpr ⟨by simp [E, maxRowCard_diag_finTwo], fun p hp ↦ by
      have hC4 : (2 / 15 : ℝ) ^ ((1 : ℝ) / 4) < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
      change C₁ / d + (C₁ / d) ^ ((1 : ℝ) / 4) < |meanMat Ω₀ p.1 p.2|
      rw [hm_two p hp, hC₁, hd]; norm_num; linarith⟩,
    (hasBoundedHeterogeneity_iff Ω₀ E δ c).mpr ⟨by norm_num [c], by norm_num [hδ_eq],
      fun l p hp ↦ ⟨by rw [hm_two p hp]; norm_num, by rw [hhet_ratio l p hp]; linarith⟩⟩,
    by norm_num [hδ_eq], le_rfl, hr_eq, by rw [hr_eq, hC₁, hd]; norm_num,
    by linarith, hhet_ratio, ?_, fun l ↦ (hnorm_diff l).le, ?_⟩
  · rw [mem_supNormSupportPosDefBall_iff]
    refine ⟨finTwo_forall (hΩt0 ▸ Matrix.PosDef.one.smul (by norm_num))
        (hΩt1 ▸ Matrix.PosDef.one.smul (by norm_num)),
      fun l i j hij ↦ by
        fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [E] at hij ⊢ <;> simp [hΩt0, hΩt1],
      mem_supNormBall_iff.mpr fun l ↦ by rw [hnorm_diff l, hr_eq, hC₁, hd]; norm_num⟩
  · have hmt : meanMat Ωtilde 0 0 = 268 / 135 := by
      rw [meanMat_apply, Fin.sum_univ_two, hΩt0, hΩt1]; simp; norm_num
    rw [hetPenaltyGrad_apply, Fin.sum_univ_two, hmt, hΩt0, hΩt1]; simp; norm_num

end Note4c

/-! ### 3. Finite-Sample Distribution and Sub-Gaussian Moment Helpers -/

section ProbabilityHelpers

private def mkSampleAtom (a b a' b' : ℝ) (u : Fin 8) : Fin 2 → ℝ :=
  let aa := if u.val < 4 then a else a'
  let bb := if u.val < 4 then b else b'
  let s₁ : ℝ := if u.val % 2 = 0 then 1 else -1
  let s₂ : ℝ := if (u.val / 2) % 2 = 0 then 1 else -1
  ![(Real.sqrt (aa + bb) * s₁ + Real.sqrt (aa - bb) * s₂) / Real.sqrt 2,
    (Real.sqrt (aa + bb) * s₁ - Real.sqrt (aa - bb) * s₂) / Real.sqrt 2]

private lemma sum_finFour (f : Fin 4 → ℝ) : ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma sum_finEight (f : Fin 8 → ℝ) :
    ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma mkSampleAtom_sum_zero (a b a' b' : ℝ) (i : Fin 2) :
    ∑ u : Fin 8, mkSampleAtom a b a' b' u i = 0 := by
  rw [sum_finEight]; fin_cases i <;> simp [mkSampleAtom] <;> ring

private lemma mkSampleAtom_sum_eight_mul {a b a' b' : ℝ}
    (hab_p : 0 ≤ a + b) (hab_m : 0 ≤ a - b) (hab'_p : 0 ≤ a' + b') (hab'_m : 0 ≤ a' - b')
    (i j : Fin 2) :
    (1 / 8 : ℝ) * ∑ u : Fin 8, mkSampleAtom a b a' b' u i * mkSampleAtom a b a' b' u j =
      if i = j then (a + a') / 2 else (b + b') / 2 := by
  have h1 := Real.sq_sqrt hab_p; have h2 := Real.sq_sqrt hab_m
  have h3 := Real.sq_sqrt hab'_p; have h4 := Real.sq_sqrt hab'_m
  have h5 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    [rw [sum_finEight, ite_eq_left_iff.mpr fun h ↦ absurd rfl h];
     rw [sum_finEight, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)];
     rw [sum_finEight, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)];
     rw [sum_finEight, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]] <;>
    simp [mkSampleAtom] <;> ring_nf <;> simp only [inv_pow, h1, h2, h3, h4, h5] <;> ring

private lemma mkSampleAtom_sum_four_mul {a b a' b' : ℝ}
    (hab_p : 0 ≤ a + b) (hab_m : 0 ≤ a - b) (i j : Fin 2) :
    (∑ r : Fin 4,
      mkSampleAtom a b a' b' ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩ i *
        mkSampleAtom a b a' b' ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩ j) =
      if i = j then 4 * a else 4 * b := by
  have h1 := Real.sq_sqrt hab_p; have h2 := Real.sq_sqrt hab_m
  have h5 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    [rw [sum_finFour, ite_eq_left_iff.mpr fun h ↦ absurd rfl h];
     rw [sum_finFour, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)];
     rw [sum_finFour, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)];
     rw [sum_finFour, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]] <;>
    simp [mkSampleAtom] <;> ring_nf <;> simp only [inv_pow, h1, h2, h5] <;> ring

private lemma mkSampleAtom_sq_le {a b a' b' : ℝ}
    (hab_p : 0 ≤ a + b) (hab_m : 0 ≤ a - b) (hab'_p : 0 ≤ a' + b') (hab'_m : 0 ≤ a' - b')
    (u : Fin 8) (i : Fin 2) :
    mkSampleAtom a b a' b' u i ^ 2 ≤ 2 * max a a' := by
  let aa := if u.val < 4 then a else a'; let bb := if u.val < 4 then b else b'
  have haa_p : 0 ≤ aa + bb := by dsimp only [aa, bb]; split_ifs <;> assumption
  have haa_m : 0 ≤ aa - bb := by dsimp only [aa, bb]; split_ifs <;> assumption
  have haa_le : aa ≤ max a a' := by
    dsimp only [aa]; split_ifs <;> [exact le_max_left a a'; exact le_max_right a a']
  have hs₁ : (if u.val % 2 = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  have hs₂ : (if (u.val / 2) % 2 = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  let x := Real.sqrt (aa + bb) * if u.val % 2 = 0 then (1 : ℝ) else -1
  let y := Real.sqrt (aa - bb) * if (u.val / 2) % 2 = 0 then (1 : ℝ) else -1
  have hxy : x ^ 2 + y ^ 2 = 2 * aa := by
    dsimp only [x, y]; rw [mul_pow, mul_pow, hs₁, hs₂, Real.sq_sqrt haa_p, Real.sq_sqrt haa_m]
    ring
  fin_cases i <;> [change ((x + y) / Real.sqrt 2) ^ 2 ≤ _;
    change ((x - y) / Real.sqrt 2) ^ 2 ≤ _] <;>
    rw [div_pow, Real.sq_sqrt (by norm_num)] <;>
    linarith [sq_nonneg (x - y), sq_nonneg (x + y)]

private lemma sum_fin38_mod4 (g : ℕ → ℝ) :
    ∑ k : Fin (10 ^ 38), g (k.val % 4) = (25 * 10 ^ 36 : ℝ) * ∑ r : Fin 4, g r.val := by
  let e : Fin (25 * 10 ^ 36) × Fin 4 ≃ Fin (10 ^ 38) :=
    finProdFinEquiv.trans (finCongr (by norm_num : (25 * 10 ^ 36) * 4 = 10 ^ 38))
  rw [← Equiv.sum_comp e fun k ↦ g (k.val % 4), Fintype.sum_prod_type]
  have hmod : ∀ (q : Fin (25 * 10 ^ 36)) (r : Fin 4), (e (q, r)).val % 4 = r.val := fun q r ↦ by
    dsimp only [e, Equiv.trans_apply, finCongr_apply_coe]
    change (r.val + 4 * q.val) % 4 = r.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  simp_rw [hmod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]; norm_num

private lemma isSubGaussianRV_of_sq_le_three {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {Y : Ω → ℝ}
    (hmeas : AEStronglyMeasurable Y ℙ) (hmean : ∫ ω, Y ω ∂ℙ = 0) (hsq : ∀ ω, Y ω ^ 2 ≤ 3) :
    IsSubGaussianRV ℙ Y 4 := by
  have hexp_le : ∀ ω, Real.exp (Y ω ^ 2 / (4 : ℝ) ^ 2) ≤ 2 := fun ω ↦
    (Real.exp_le_exp.mpr (by linarith [hsq ω])).trans (lt_of_pow_lt_pow_left₀ 4 (by positivity)
      (by rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9] :
        (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) < (2 : ℝ) ^ (4 : ℕ))).le
  have hint : Integrable (fun ω ↦ Real.exp (Y ω ^ 2 / (4 : ℝ) ^ 2)) ℙ :=
    (integrable_const (2 : ℝ)).mono'
      ((Real.continuous_exp.comp_aestronglyMeasurable
        ((hmeas.pow 2).mul_const ((4 : ℝ) ^ 2)⁻¹)).congr
        (Eventually.of_forall fun ω ↦ by simp [div_eq_mul_inv]))
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexp_le ω)
  exact (isSubGaussianRV_iff ℙ Y 4).mpr ⟨by norm_num, hmeas, hmean, hint,
    (integral_mono hint (integrable_const (2 : ℝ)) hexp_le).trans_eq (by simp [probReal_univ])⟩

end ProbabilityHelpers

/-! ### 4. Note 5b: Theorem 2 Item 2 Counterexample on `E = Finset.univ` -/

section Note5b

private def ex2D : ℝ := 200_000_000_000
private def ex2B0 : ℝ := 20_054_482_100
private def ex2B1 : ℝ := 20_054_479_800

private def ex2Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![ex2D • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ex2B0 • swapOffDiagMat,
    ex2D • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ex2B1 • swapOffDiagMat]

private lemma ex2_inv0 :
    (ex2Ω₀ 0)⁻¹ = (ex2D / (ex2D ^ 2 - ex2B0 ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (-ex2B0 / (ex2D ^ 2 - ex2B0 ^ 2)) • swapOffDiagMat :=
  inv_add_smul_swapOffDiag (by norm_num [ex2D, ex2B0])

private lemma ex2_inv1 :
    (ex2Ω₀ 1)⁻¹ = (ex2D / (ex2D ^ 2 - ex2B1 ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (-ex2B1 / (ex2D ^ 2 - ex2B1 ^ 2)) • swapOffDiagMat :=
  inv_add_smul_swapOffDiag (by norm_num [ex2D, ex2B1])

private lemma ex2_kappaSigma0 : kappaSigma (ex2Ω₀ 0)⁻¹ = 1 / (ex2D - ex2B0) := by
  simpa [ex2Ω₀] using
    kappaSigma_inv_add_smul_swapOffDiag (by norm_num [ex2B0]) (by norm_num [ex2D, ex2B0])

private lemma ex2_kappaSigma1 : kappaSigma (ex2Ω₀ 1)⁻¹ = 1 / (ex2D - ex2B1) := by
  simpa [ex2Ω₀] using
    kappaSigma_inv_add_smul_swapOffDiag (by norm_num [ex2B1]) (by norm_num [ex2D, ex2B1])

private lemma ex2_kappaEta0 : kappaEta (ex2Ω₀ 0)⁻¹ Finset.univ = (ex2D + ex2B0) ^ 2 := by
  simpa [ex2Ω₀] using
    kappaEta_univ_inv_add_smul_swapOffDiag (by norm_num [ex2B0]) (by norm_num [ex2D, ex2B0])

private lemma ex2_kappaEta1 : kappaEta (ex2Ω₀ 1)⁻¹ Finset.univ = (ex2D + ex2B1) ^ 2 := by
  simpa [ex2Ω₀] using
    kappaEta_univ_inv_add_smul_swapOffDiag (by norm_num [ex2B1]) (by norm_num [ex2D, ex2B1])

private lemma ex2_constC1 :
    constC1 (fun l ↦ (ex2Ω₀ l)⁻¹) Finset.univ =
      (ex2D - ex2B0) ^ 3 / (3 * (ex2D + ex2B0) ^ 2) := by
  rw [constC1_def, inf'_univ_finTwo, ex2_kappaSigma0, ex2_kappaSigma1,
    ex2_kappaEta0, ex2_kappaEta1]; norm_num [ex2D, ex2B0, ex2B1]

private def ex2M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun r : Fin 2 ↦ (ex2Ω₀ 0)⁻¹ r r
private def ex2Ksup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun l ↦
  kappaEta (ex2Ω₀ l)⁻¹ Finset.univ
private def ex2Delta : ℝ := subGaussianDeltaFormula 4 ex2M₀ (10 ^ 38) ((2 : ℝ) ^ 4)
private def ex2V₀ : Fin 2 → ℝ := fun l₁ ↦
  (8 * (1 + 12 * (4 : ℝ) ^ 2) *
    Finset.univ.sup' Finset.univ_nonempty (fun r ↦ (ex2Ω₀ l₁)⁻¹ r r))⁻¹
private def ex2C₁rep : ℝ :=
  (48 * Real.sqrt 2 * ex2Ksup * (1 + 12 * (4 : ℝ) ^ 2) * ex2M₀ *
    Finset.univ.sup' Finset.univ_nonempty fun l₁ ↦
      max (kappaSigma (ex2Ω₀ l₁)⁻¹)
        (kappaSigma (ex2Ω₀ l₁)⁻¹ ^ 3 * kappaEta (ex2Ω₀ l₁)⁻¹ Finset.univ)) ^ 2

private lemma ex2_Mmax :
    (Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦
      Finset.univ.sup' Finset.univ_nonempty fun r : Fin 2 ↦ (ex2Ω₀ l)⁻¹ r r) = ex2M₀ := by
  change _ = Finset.univ.sup' Finset.univ_nonempty fun r : Fin 2 ↦ (ex2Ω₀ 0)⁻¹ r r
  rw [sup'_univ_finTwo, sup'_univ_finTwo, sup'_univ_finTwo, ex2_inv0, ex2_inv1]
  simp [swapOffDiagMat]; norm_num [ex2D, ex2B0, ex2B1]

private lemma ex2_standing_assumptions :
    HasCommonSupport ex2Ω₀ Finset.univ ∧ IsSymmSupport (Finset.univ : Finset (Fin 2 × Fin 2)) ∧
      HasEigenvalueBounds ex2Ω₀ (1 / 300_000_000_000) ∧
      IsIrrepresentable (fun l ↦ (ex2Ω₀ l)⁻¹) Finset.univ 1 ∧
      HasMinSignalStrength ex2Ω₀ Finset.univ := by
  have heig : HasEigenvalueBounds ex2Ω₀ (1 / 300_000_000_000) := by
    have h := hasEigenvalueBounds_add_smul_swapOffDiag (a := fun _ : Fin 2 ↦ ex2D)
      (b := ![ex2B0, ex2B1]) (L₁ := 1 / 300_000_000_000) (by norm_num)
      (finTwo_forall (by norm_num [ex2D, ex2B0]) (by norm_num [ex2D, ex2B1]))
    simpa only [show (fun l : Fin 2 ↦ ex2D • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (![ex2B0, ex2B1] l) • swapOffDiagMat) = ex2Ω₀ from
      funext (finTwo_forall rfl rfl)] using h
  have hsig : HasMinSignalStrength ex2Ω₀ Finset.univ := by
    rw [hasMinSignalStrength_iff, maxRowCard_univ_finTwo, ex2_constC1]
    refine ⟨by norm_num, fun ⟨i, j⟩ _ ↦ ?_⟩
    set eps : ℝ := (ex2D - ex2B0) ^ 3 / (3 * (ex2D + ex2B0) ^ 2) / 2
    have hr4 : eps ^ ((1 : ℝ) / 4) < 380 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by
      rw [← Real.rpow_natCast (eps ^ _),
        ← Real.rpow_mul (by dsimp only [eps]; norm_num [ex2D, ex2B0])]
      dsimp only [eps]; norm_num [ex2D, ex2B0])
    have hmean_ge : 20_054_480_950 ≤ |meanMat ex2Ω₀ i j| := by
      rw [meanMat_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [ex2Ω₀, swapOffDiagMat] <;> norm_num [ex2D, ex2B0, ex2B1]
    have heps_lt : eps < 20_054_480_353 := by dsimp only [eps]; norm_num [ex2D, ex2B0]
    change eps + eps ^ ((1 : ℝ) / 4) < |meanMat ex2Ω₀ i j|; linarith
  exact ⟨fun l i j ↦ by
      fin_cases l <;> fin_cases i <;> fin_cases j <;>
        simp [ex2Ω₀, swapOffDiagMat] <;> norm_num [ex2D, ex2B0, ex2B1],
    fun _ _ ↦ by simp, heig, isIrrepresentable_univ_finTwo _, hsig⟩

private lemma ex2_delta_and_thresholds :
    let E : Finset (Fin 2 × Fin 2) := Finset.univ
    let d : ℝ := (maxRowCard E : ℝ)
    let C₁ : ℝ := constC1 (fun l ↦ (ex2Ω₀ l)⁻¹) E
    let r_max : ℝ := 2 * ex2Ksup * (1 + 8 / (1 : ℝ)) * ex2Delta
    21616 / (10 ^ 31 : ℝ) < ex2Delta ∧ ex2Delta < 4 / (10 ^ 27 : ℝ) ∧
      HasBoundedHeterogeneity ex2Ω₀ E ex2Delta 1 ∧
      (1 : ℝ) ^ 4 ≤ ex2Ksup * (1 + 8 / (1 : ℝ)) / 8 ∧ r_max < 1 / 256 ∧ r_max ≤ C₁ / d ∧
      sampleThresholdN (subGaussianTailFun 4 ex2M₀) (glassoSampleThreshold ex2Ω₀ E ex2V₀ 1)
        ((Fintype.card (Fin 2) : ℝ) ^ (4 : ℝ)) < 10 ^ 38 ∧
      ex2C₁rep * d ^ 2 * (1 + 8 / (1 : ℝ)) ^ 2 * Real.log (4 * (2 : ℝ) ^ (4 : ℝ)) <
        (10 ^ 38 : ℝ) ∧
      (∀ l i j, (i, j) ∈ E →
        2 * kappaEta (ex2Ω₀ l)⁻¹ E * (1 + 8 / (1 : ℝ)) * ex2Delta < |ex2Ω₀ l i j|) := by
  intro E d C₁ r_max
  have hM₀_eq : ex2M₀ = ex2D / (ex2D ^ 2 - ex2B0 ^ 2) := by
    dsimp only [ex2M₀]; rw [sup'_univ_finTwo, ex2_inv0]; simp [swapOffDiagMat]
  have hM₀_lo : 5 / (10 ^ 12 : ℝ) < ex2M₀ := by rw [hM₀_eq]; norm_num [ex2D, ex2B0]
  have hM₀_hi : ex2M₀ < 51 / (10 ^ 13 : ℝ) := by rw [hM₀_eq]; norm_num [ex2D, ex2B0]
  have hM₀_pos : 0 < ex2M₀ := lt_trans (by positivity) hM₀_lo
  have hκsup : ex2Ksup = (ex2D + ex2B0) ^ 2 := by
    dsimp only [ex2Ksup]; rw [sup'_univ_finTwo, ex2_kappaEta0, ex2_kappaEta1]
    norm_num [ex2D, ex2B0, ex2B1]
  have hd : d = 2 := by simp [d, E, maxRowCard_univ_finTwo]
  have hC₁ : C₁ = (ex2D - ex2B0) ^ 3 / (3 * (ex2D + ex2B0) ^ 2) := ex2_constC1
  have hlog_eq : Real.log (4 * (2 : ℝ) ^ 4) = 6 * Real.log 2 := by
    rw [show (4 : ℝ) * (2 : ℝ) ^ 4 = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog_eq_r : Real.log (4 * (2 : ℝ) ^ (4 : ℝ)) = Real.log (4 * (2 : ℝ) ^ 4) := by
    rw [show (2 : ℝ) ^ (4 : ℝ) = (2 : ℝ) ^ (4 : ℕ) from Real.rpow_natCast 2 4]
  have hlog_lo : 4 < Real.log (4 * (2 : ℝ) ^ 4) := by rw [hlog_eq]; linarith [Real.log_two_gt_d9]
  have hlog_hi : Real.log (4 * (2 : ℝ) ^ 4) < 5 := by rw [hlog_eq]; linarith [Real.log_two_lt_d9]
  have hsqrt2_lo : 7 / 5 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_hi : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrtlog_lo : 2 / (10 ^ 19 : ℝ) <
      Real.sqrt (Real.log (4 * (2 : ℝ) ^ 4) / ((10 ^ 38 : ℕ) : ℝ)) :=
    Real.lt_sqrt_of_sq_lt <| by
      rw [show (2 / (10 ^ 19 : ℝ)) ^ 2 = 4 / ((10 : ℝ) ^ 38) by norm_num,
        Nat.cast_pow, Nat.cast_ofNat]
      exact div_lt_div_of_pos_right hlog_lo (by positivity)
  have hsqrtlog_hi :
      Real.sqrt (Real.log (4 * (2 : ℝ) ^ 4) / ((10 ^ 38 : ℕ) : ℝ)) < 3 / (10 ^ 19 : ℝ) :=
    (Real.sqrt_lt' (by positivity)).mpr <| by
      rw [show (3 / (10 ^ 19 : ℝ)) ^ 2 = 9 / ((10 : ℝ) ^ 38) by norm_num,
        Nat.cast_pow, Nat.cast_ofNat]
      exact div_lt_div_of_pos_right (by linarith [hlog_hi]) (by positivity)
  have hδ_eq : ex2Delta = 1544 * Real.sqrt 2 * ex2M₀ *
      Real.sqrt (Real.log (4 * (2 : ℝ) ^ 4) / ((10 ^ 38 : ℕ) : ℝ)) := by
    dsimp only [ex2Delta]; rw [subGaussianDeltaFormula_def]; ring
  have hδ_lo : 21616 / (10 ^ 31 : ℝ) < ex2Delta := by
    rw [hδ_eq]; calc 21616 / (10 ^ 31 : ℝ) =
        1544 * (7 / 5) * (5 / (10 ^ 12 : ℝ)) * (2 / (10 ^ 19 : ℝ)) := by norm_num
      _ < _ := by gcongr
  have hδ_hi : ex2Delta < 4 / (10 ^ 27 : ℝ) := by
    rw [hδ_eq]; calc 1544 * Real.sqrt 2 * ex2M₀ * _ <
        1544 * (3 / 2) * (51 / (10 ^ 13 : ℝ)) * (3 / (10 ^ 19 : ℝ)) := by gcongr
      _ < 4 / (10 ^ 27 : ℝ) := by norm_num
  have hδ_pos : 0 < ex2Delta := lt_trans (by positivity) hδ_lo
  have hhet : HasBoundedHeterogeneity ex2Ω₀ E ex2Delta 1 := by
    have h13_lt : 13 / (10 ^ 8 : ℝ) < ex2Delta ^ ((1 : ℝ) / 4) := lt_of_pow_lt_pow_left₀ 4
      (Real.rpow_nonneg hδ_pos.le _) (by
        rw [← Real.rpow_natCast (ex2Delta ^ _), ← Real.rpow_mul hδ_pos.le]; norm_num; linarith)
    have hsqrt_het : 1 + 12 / (10 ^ 8 : ℝ) ≤ Real.sqrt (1 + 2 * 1 * ex2Delta ^ ((1 : ℝ) / 4)) :=
      Real.le_sqrt_of_sq_le (by norm_num; linarith)
    refine (hasBoundedHeterogeneity_iff _ _ _ _).mpr ⟨one_pos, hδ_pos.le, fun l ⟨i, j⟩ _ ↦ ?_⟩
    have hm_ne : meanMat ex2Ω₀ i j ≠ 0 := by
      rw [meanMat_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [ex2Ω₀, swapOffDiagMat] <;> norm_num [ex2D, ex2B0, ex2B1]
    have hratio : |ex2Ω₀ l i j - meanMat ex2Ω₀ i j| / |meanMat ex2Ω₀ i j| ≤ 6 / (10 ^ 8 : ℝ) := by
      fin_cases l <;> fin_cases i <;> fin_cases j <;>
        simp [meanMat_apply, Fin.sum_univ_two, ex2Ω₀, swapOffDiagMat] <;>
        norm_num [ex2D, ex2B0, ex2B1]
    exact ⟨hm_ne, hratio.trans (by linarith)⟩
  have hr_max_lt : r_max < 1 / 256 := by
    dsimp only [r_max]; rw [hκsup]
    have hκ_hi : (ex2D + ex2B0) ^ 2 < 5 * (10 ^ 22 : ℝ) := by norm_num [ex2D, ex2B0]
    calc 2 * (ex2D + ex2B0) ^ 2 * (1 + 8 / (1 : ℝ)) * ex2Delta <
        2 * (5 * (10 ^ 22 : ℝ)) * (1 + 8 / (1 : ℝ)) * (4 / (10 ^ 27 : ℝ)) := by gcongr
      _ < 1 / 256 := by norm_num
  have hthresh_gt : 2 / (10 ^ 15 : ℝ) < glassoSampleThreshold ex2Ω₀ E ex2V₀ 1 := by
    rw [glassoSampleThreshold_def, ex2_constC1, maxRowCard_univ_finTwo,
      show (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (ex2Ω₀ l)⁻¹ E) = ex2Ksup
        from rfl, hκsup]
    refine lt_min (by norm_num [ex2D, ex2B0]) ((Finset.lt_inf'_iff _).mpr fun l _ ↦ ?_)
    have hlo : 4 / (10 ^ 12 : ℝ) <
        Finset.univ.sup' Finset.univ_nonempty (fun r : Fin 2 ↦ (ex2Ω₀ l)⁻¹ r r) := by
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;>
        [rw [sup'_univ_finTwo, ex2_inv0]; rw [sup'_univ_finTwo, ex2_inv1]] <;>
        simp [swapOffDiagMat] <;> norm_num [ex2D, ex2B0, ex2B1]
    dsimp only [ex2V₀]; rw [inv_inv]; linarith
  have hN_lt : sampleThresholdN (subGaussianTailFun 4 ex2M₀)
      (glassoSampleThreshold ex2Ω₀ E ex2V₀ 1)
      ((Fintype.card (Fin 2) : ℝ) ^ (4 : ℝ)) < 10 ^ 38 := by
    have hle := coe_sampleThresholdN_subGaussianTailFun_le (K₁ := 4) hM₀_pos
      (lt_trans (by positivity) hthresh_gt)
      (by simp; norm_num : (1 / 4 : ℝ) ≤ (Fintype.card (Fin 2) : ℝ) ^ (4 : ℝ))
    have hlog_card : Real.log (4 * (Fintype.card (Fin 2) : ℝ) ^ (4 : ℝ)) < 5 := by
      simpa [Fintype.card_fin, Real.rpow_natCast] using hlog_hi
    have hlog_nn : 0 ≤ Real.log (4 * (Fintype.card (Fin 2) : ℝ) ^ (4 : ℝ)) := by
      simpa [Fintype.card_fin, Real.rpow_natCast] using
        (by linarith [hlog_lo] : 0 ≤ Real.log (4 * (2 : ℝ) ^ 4))
    have hsq_t : (2 / (10 ^ 15 : ℝ)) ^ 2 < (glassoSampleThreshold ex2Ω₀ E ex2V₀ 1) ^ 2 := by
      gcongr
    refine Nat.cast_lt.mp (hle.trans_lt ?_); rw [subGaussianNFormula_def]
    calc 128 * (1 + 12 * (4 : ℝ) ^ 2) ^ 2 * ex2M₀ ^ 2 *
          (Real.log (4 * (Fintype.card (Fin 2) : ℝ) ^ (4 : ℝ)) /
            (glassoSampleThreshold ex2Ω₀ E ex2V₀ 1) ^ 2)
        < 128 * (1 + 12 * (4 : ℝ) ^ 2) ^ 2 * (51 / (10 ^ 13 : ℝ)) ^ 2 *
            (5 / (2 / (10 ^ 15 : ℝ)) ^ 2) := by gcongr
      _ < ((10 ^ 38 : ℕ) : ℝ) := by norm_num
  have h84_lt : ex2C₁rep * d ^ 2 * (1 + 8 / (1 : ℝ)) ^ 2 * Real.log (4 * (2 : ℝ) ^ (4 : ℝ)) <
      (10 ^ 38 : ℝ) := by
    let g : Fin 2 → ℝ := fun l₁ ↦
      max (kappaSigma (ex2Ω₀ l₁)⁻¹) (kappaSigma (ex2Ω₀ l₁)⁻¹ ^ 3 * kappaEta (ex2Ω₀ l₁)⁻¹ E)
    have hsup3 : Finset.univ.sup' Finset.univ_nonempty g < 1 / (10 ^ 10 : ℝ) := by
      dsimp only [g]; rw [sup'_univ_finTwo, ex2_kappaSigma0, ex2_kappaSigma1,
        ex2_kappaEta0, ex2_kappaEta1]; norm_num [ex2D, ex2B0, ex2B1]
    have hsup3_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty g :=
      (le_max_of_le_left (kappaSigma_nonneg _)).trans
        (Finset.le_sup' g (Finset.mem_univ (0 : Fin 2)))
    have hκ_hi : ex2Ksup < 5 * (10 ^ 22 : ℝ) := by rw [hκsup]; norm_num [ex2D, ex2B0]
    have hκ_nn : 0 ≤ ex2Ksup := by rw [hκsup]; positivity
    have hbase_lt : 48 * Real.sqrt 2 * ex2Ksup * (1 + 12 * (4 : ℝ) ^ 2) * ex2M₀ *
        Finset.univ.sup' Finset.univ_nonempty g < 10 ^ 6 :=
      calc _ < 48 * (3 / 2) * (5 * (10 ^ 22 : ℝ)) * (1 + 12 * (4 : ℝ) ^ 2) *
            (51 / (10 ^ 13 : ℝ)) * (1 / (10 ^ 10 : ℝ)) := by gcongr
        _ < 10 ^ 6 := by norm_num
    have hC₁_rep_lt : ex2C₁rep < 10 ^ 12 := (pow_lt_pow_left₀ hbase_lt (by positivity)
      (by norm_num : 2 ≠ 0)).trans_eq (by norm_num)
    have hC₁_rep_nn : 0 ≤ ex2C₁rep := sq_nonneg _
    have hlog_hi_r : Real.log (4 * (2 : ℝ) ^ (4 : ℝ)) < 5 := hlog_eq_r ▸ hlog_hi
    have hlog_nn_r : 0 ≤ Real.log (4 * (2 : ℝ) ^ (4 : ℝ)) := hlog_eq_r ▸ by linarith [hlog_lo]
    calc ex2C₁rep * d ^ 2 * (1 + 8 / (1 : ℝ)) ^ 2 * Real.log (4 * (2 : ℝ) ^ (4 : ℝ))
        < 10 ^ 12 * 2 ^ 2 * (1 + 8 / (1 : ℝ)) ^ 2 * 5 := by rw [hd]; gcongr
      _ < (10 ^ 38 : ℝ) := by norm_num
  have hsig_edges : ∀ l i j, (i, j) ∈ E →
      2 * kappaEta (ex2Ω₀ l)⁻¹ E * (1 + 8 / (1 : ℝ)) * ex2Delta < |ex2Ω₀ l i j| := by
    intro l i j _
    have hk_le : kappaEta (ex2Ω₀ l)⁻¹ E ≤ ex2Ksup :=
      Finset.le_sup' (fun l₁ ↦ kappaEta (ex2Ω₀ l₁)⁻¹ E) (Finset.mem_univ l)
    have hlhs : 2 * kappaEta (ex2Ω₀ l)⁻¹ E * (1 + 8 / (1 : ℝ)) * ex2Delta ≤ r_max := by
      dsimp only [r_max]; gcongr
    have hgt : (1 / 256 : ℝ) < |ex2Ω₀ l i j| := by
      fin_cases l <;> fin_cases i <;> fin_cases j <;>
        simp [ex2Ω₀, swapOffDiagMat] <;> norm_num [ex2D, ex2B0, ex2B1]
    linarith
  exact ⟨hδ_lo, hδ_hi, hhet, by rw [hκsup]; norm_num [ex2D, ex2B0], hr_max_lt,
    by rw [hC₁, hd]; exact hr_max_lt.le.trans (by norm_num [ex2D, ex2B0]),
    hN_lt, h84_lt, hsig_edges⟩

private lemma ex2_penalties_and_sbad {delta lam mu : ℝ}
    (hδ_hi : delta < 4 / (10 ^ 27 : ℝ)) (hlam_nn : 0 ≤ lam) (hmu_nn : 0 ≤ mu)
    (hlam_hi : lam ≤ 16 * delta) (hmu_hi : mu ≤ 8 * delta) :
    let Ωhat_bad : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![ex2Ω₀ 0, ex2D • (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    let S_bad : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦
      (Ωhat_bad l)⁻¹ - (lam / 2) • meanSignSubgrad Ωhat_bad -
        mu • Matrix.of fun i j ↦ hetPenaltyGrad Ωhat_bad l i j
    let E : Finset (Fin 2 × Fin 2) := Finset.univ
    let C₁ : ℝ := constC1 (fun l ↦ (ex2Ω₀ l)⁻¹) E
    let d : ℝ := (maxRowCard E : ℝ)
    Ωhat_bad ∈ supNormSupportPosDefBall ex2Ω₀ E (C₁ / d) ∧
      (∀ l : Fin 2, ∀ p ∈ E,
        (-(Ωhat_bad l)⁻¹ + S_bad l) p.1 p.2 +
          (lam / (Fintype.card (Fin 2) : ℝ)) * meanSignSubgrad Ωhat_bad p.1 p.2 +
          mu * hetPenaltyGrad Ωhat_bad l p.1 p.2 = 0) ∧
      (∀ l : Fin 2,
        S_bad l = (S_bad l 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (S_bad l 0 1) • swapOffDiagMat ∧
        (ex2Ω₀ l)⁻¹ = ((ex2Ω₀ l)⁻¹ 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ((ex2Ω₀ l)⁻¹ 0 1) • swapOffDiagMat ∧
        0 < S_bad l 0 0 ∧ |S_bad l 0 1| < S_bad l 0 0 ∧
        0 < 2 * (ex2Ω₀ l)⁻¹ 0 0 - S_bad l 0 0 ∧
        |2 * (ex2Ω₀ l)⁻¹ 0 1 - S_bad l 0 1| < 2 * (ex2Ω₀ l)⁻¹ 0 0 - S_bad l 0 0 ∧
        S_bad l 0 0 ≤ (3 / 2) * (ex2Ω₀ l)⁻¹ 0 0 ∧
        2 * (ex2Ω₀ l)⁻¹ 0 0 - S_bad l 0 0 ≤ (3 / 2) * (ex2Ω₀ l)⁻¹ 0 0) := by
  intro Ωhat_bad S_bad E C₁ d
  have hC₁d : 20_054_480_352 < C₁ / d := by
    rw [show C₁ = (ex2D - ex2B0) ^ 3 / (3 * (ex2D + ex2B0) ^ 2) from ex2_constC1,
      show d = 2 by simp [d, E, maxRowCard_univ_finTwo]]; norm_num [ex2D, ex2B0]
  have hpd_bad : ArePosDef Ωhat_bad := (arePosDef_iff _).mpr <| finTwo_forall
    (by simpa [Ωhat_bad, ex2Ω₀] using
      posDef_add_smul_swapOffDiag (by norm_num [ex2D, ex2B0]))
    (by simpa [Ωhat_bad] using Matrix.PosDef.one.smul (by norm_num [ex2D] : 0 < ex2D))
  have hΩhat_mem : Ωhat_bad ∈ supNormSupportPosDefBall ex2Ω₀ E (C₁ / d) := by
    rw [mem_supNormSupportPosDefBall_iff]
    refine ⟨hpd_bad, fun _ _ _ hij ↦ False.elim (hij (Finset.mem_univ _)),
      mem_supNormBall_iff.mpr (finTwo_forall
        (by simpa [Ωhat_bad] using (by linarith : (0 : ℝ) ≤ C₁ / d)) (by
          rw [show Ωhat_bad 1 - ex2Ω₀ 1 = (0 : ℝ) • 1 + (-ex2B1) • swapOffDiagMat by
            ext i j; fin_cases i <;> fin_cases j <;> simp [Ωhat_bad, ex2Ω₀, swapOffDiagMat],
            entryMaxNorm_add_smul_swapOffDiag, abs_zero, abs_neg,
            abs_of_pos (by norm_num [ex2B1] : 0 < ex2B1)]
          exact max_le (by linarith)
            ((by norm_num [ex2B1] : ex2B1 < 20_054_480_352).trans hC₁d).le))⟩
  have hKKT : ∀ l : Fin 2, ∀ p ∈ E, (-(Ωhat_bad l)⁻¹ + S_bad l) p.1 p.2 +
      (lam / (Fintype.card (Fin 2) : ℝ)) * meanSignSubgrad Ωhat_bad p.1 p.2 +
      mu * hetPenaltyGrad Ωhat_bad l p.1 p.2 = 0 := fun l p _ ↦ by
    dsimp only [S_bad]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Fintype.card_fin, Nat.cast_ofNat]; ring
  have hmean_bad : meanMat Ωhat_bad =
      ex2D • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (ex2B0 / 2) • swapOffDiagMat := by
    ext i j; rw [meanMat_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Ωhat_bad, ex2Ω₀, swapOffDiagMat] <;> ring
  have hsign_bad : meanSignSubgrad Ωhat_bad = swapOffDiagMat := by
    ext i j; rw [meanSignSubgrad_apply, hmean_bad]
    fin_cases i <;> fin_cases j <;> simp [swapOffDiagMat] <;> norm_num [ex2B0]
  have hhet0 : (Matrix.of fun i j ↦ hetPenaltyGrad Ωhat_bad 0 i j) = 0 := by
    ext i j; rw [Matrix.of_apply, hetPenaltyGrad_apply, Fin.sum_univ_two, hmean_bad]
    fin_cases i <;> fin_cases j <;> simp [Ωhat_bad, ex2Ω₀, swapOffDiagMat] <;>
      field_simp [show ex2B0 ≠ 0 by norm_num [ex2B0]] <;> ring
  have hhet1 : (Matrix.of fun i j ↦ hetPenaltyGrad Ωhat_bad 1 i j) =
      (-8 / ex2B0) • swapOffDiagMat := by
    ext i j; rw [Matrix.of_apply, hetPenaltyGrad_apply, Fin.sum_univ_two, hmean_bad]
    fin_cases i <;> fin_cases j <;> simp [Ωhat_bad, ex2Ω₀, swapOffDiagMat] <;>
      field_simp [show ex2B0 ≠ 0 by norm_num [ex2B0]] <;> ring
  have hSbad0 : S_bad 0 = (ex2D / (ex2D ^ 2 - ex2B0 ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (-ex2B0 / (ex2D ^ 2 - ex2B0 ^ 2) - lam / 2) • swapOffDiagMat := by
    dsimp only [S_bad]
    rw [show Ωhat_bad 0 = ex2Ω₀ 0 from rfl, ex2_inv0, hsign_bad, hhet0, smul_zero, sub_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapOffDiagMat]
  have hSbad1 : S_bad 1 = (1 / ex2D) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (-lam / 2 + mu * 8 / ex2B0) • swapOffDiagMat := by
    dsimp only [S_bad]
    rw [show (Ωhat_bad 1)⁻¹ = (1 / ex2D) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      simpa [Ωhat_bad, one_div] using inv_smul_one (n := Fin 2) (c := ex2D) (by norm_num [ex2D]),
      hsign_bad, hhet1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapOffDiagMat] <;> ring
  have hSig_form : ∀ l : Fin 2, (ex2Ω₀ l)⁻¹ = ((ex2Ω₀ l)⁻¹ 0 0) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((ex2Ω₀ l)⁻¹ 0 1) • swapOffDiagMat :=
    finTwo_forall (eq_diag_add_off_swapOffDiag ex2_inv0) (eq_diag_add_off_swapOffDiag ex2_inv1)
  have hS_form : ∀ l : Fin 2, S_bad l = (S_bad l 0 0) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + (S_bad l 0 1) • swapOffDiagMat :=
    finTwo_forall (eq_diag_add_off_swapOffDiag hSbad0) (eq_diag_add_off_swapOffDiag hSbad1)
  have hlam2_nn : 0 ≤ lam / 2 := by linarith
  have hlam2_le : lam / 2 ≤ 32 / (10 ^ 27 : ℝ) := by linarith
  have hmu8_nn : 0 ≤ mu * 8 / ex2B0 :=
    div_nonneg (mul_nonneg hmu_nn (by norm_num)) (by norm_num [ex2B0])
  have hmu8_le : mu * 8 / ex2B0 ≤ 2 / (10 ^ 35 : ℝ) :=
    (div_le_div_of_nonneg_right (by linarith : mu * 8 ≤ 8 * (8 * (4 / (10 ^ 27 : ℝ))))
      (by norm_num [ex2B0])).trans (by norm_num [ex2B0])
  refine ⟨hΩhat_mem, hKKT, finTwo_forall ⟨hS_form 0, hSig_form 0, ?_⟩ ⟨hS_form 1, hSig_form 1, ?_⟩⟩
  · rw [hSbad0, ex2_inv0]; simp only [add_smul_swapOffDiag_00, add_smul_swapOffDiag_01]
    exact ⟨by norm_num [ex2D, ex2B0],
      abs_lt.mpr ⟨by norm_num [ex2D, ex2B0]; linarith, by norm_num [ex2D, ex2B0]; linarith⟩,
      by norm_num [ex2D, ex2B0],
      abs_lt.mpr ⟨by norm_num [ex2D, ex2B0]; linarith, by norm_num [ex2D, ex2B0]; linarith⟩,
      by norm_num [ex2D, ex2B0], by norm_num [ex2D, ex2B0]⟩
  · rw [hSbad1, ex2_inv1]; simp only [add_smul_swapOffDiag_00, add_smul_swapOffDiag_01]
    exact ⟨by norm_num [ex2D],
      abs_lt.mpr ⟨by norm_num [ex2D]; linarith, by norm_num [ex2D]; linarith⟩,
      by norm_num [ex2D, ex2B1],
      abs_lt.mpr ⟨by norm_num [ex2D, ex2B1]; linarith, by norm_num [ex2D, ex2B1]; linarith⟩,
      by norm_num [ex2D, ex2B1], by norm_num [ex2D, ex2B1]⟩

private lemma ex2_probability_witness {S_bad Sigma₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hstruct : ∀ l : Fin 2,
      S_bad l = (S_bad l 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (S_bad l 0 1) • swapOffDiagMat ∧
      Sigma₀ l = (Sigma₀ l 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Sigma₀ l 0 1) • swapOffDiagMat ∧
      0 < S_bad l 0 0 ∧ |S_bad l 0 1| < S_bad l 0 0 ∧
      0 < 2 * Sigma₀ l 0 0 - S_bad l 0 0 ∧
      |2 * Sigma₀ l 0 1 - S_bad l 0 1| < 2 * Sigma₀ l 0 0 - S_bad l 0 0 ∧
      S_bad l 0 0 ≤ (3 / 2) * Sigma₀ l 0 0 ∧
      2 * Sigma₀ l 0 0 - S_bad l 0 0 ≤ (3 / 2) * Sigma₀ l 0 0) :
    let ℙ₀ : Measure (Fin 8 × Fin 8) :=
      Measure.uniformOfFinset (Finset.univ : Finset (Fin 8 × Fin 8))
    let Ω := Fin (10 ^ 38) → Fin 8 × Fin 8
    let ℙ : Measure Ω := Measure.pi (fun _ ↦ ℙ₀)
    let X : Fin 2 → Fin (10 ^ 38) → Ω → Fin 2 → ℝ := fun l k ω ↦
      if l = 0 then
        mkSampleAtom (S_bad 0 0 0) (S_bad 0 0 1)
          (2 * Sigma₀ 0 0 0 - S_bad 0 0 0) (2 * Sigma₀ 0 0 1 - S_bad 0 0 1) (ω k).1
      else
        mkSampleAtom (S_bad 1 0 0) (S_bad 1 0 1)
          (2 * Sigma₀ 1 0 0 - S_bad 1 0 0) (2 * Sigma₀ 1 0 1 - S_bad 1 0 1) (ω k).2
    let ω₀ : Ω := fun k ↦
      let r : Fin 8 := ⟨k.val % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
      (r, r)
    IsProbabilityMeasure ℙ ∧
      (∀ l : Fin 2, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ) ∧
      IsSubGaussianPop ℙ (fun _ ↦ 10 ^ 38) X Sigma₀ 4 ∧
      (∀ l : Fin 2, sampleCovMat (10 ^ 38) (X l) ω₀ = S_bad l) ∧ 0 < ℙ.real {ω₀} := by
  intro ℙ₀ Ω ℙ X ω₀
  let atom : Fin 2 → Fin 8 → Fin 2 → ℝ := fun l u ↦ mkSampleAtom (S_bad l 0 0) (S_bad l 0 1)
    (2 * Sigma₀ l 0 0 - S_bad l 0 0) (2 * Sigma₀ l 0 1 - S_bad l 0 1) u
  have hX_eq : ∀ l k ω, X l k ω = atom l (if l = 0 then (ω k).1 else (ω k).2) :=
    fun l k ω ↦ by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> rfl
  let _ : IsProbabilityMeasure ℙ₀ :=
    ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩
  have hint_eval : ∀ (k : Fin (10 ^ 38)) (g : Fin 8 × Fin 8 → ℝ),
      ∫ ω, g (ω k) ∂ℙ = ∑ u : Fin 8 × Fin 8, (1 / 64 : ℝ) * g u := fun k g ↦ by
    have heq : ∫ ω, g (ω k) ∂ℙ = ∫ u, g u ∂ℙ₀ := by
      conv_rhs => rw [← (MeasureTheory.measurePreserving_eval (fun _ ↦ ℙ₀) k).map_eq]
      exact (MeasureTheory.integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable).symm
    rw [heq, integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_eq_mul, measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem
      (Finset.mem_univ u)]
    simp [ENNReal.toReal_inv]
  have hint_coord : ∀ (l : Fin 2) (k : Fin (10 ^ 38)) (f : Fin 8 → ℝ),
      ∫ ω, f (if l = 0 then (ω k).1 else (ω k).2) ∂ℙ = (1 / 8 : ℝ) * ∑ r : Fin 8, f r := by
    intro l k f; rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
    · change ∫ ω, f (ω k).1 ∂ℙ = _; rw [hint_eval k (fun u ↦ f u.1), Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]; ring
    · change ∫ ω, f (ω k).2 ∂ℙ = _
      rw [hint_eval k (fun u ↦ f u.2), Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]; ring
  have hquad : ∀ l : Fin 2, 0 ≤ S_bad l 0 0 + S_bad l 0 1 ∧ 0 ≤ S_bad l 0 0 - S_bad l 0 1 ∧
      0 ≤ (2 * Sigma₀ l 0 0 - S_bad l 0 0) + (2 * Sigma₀ l 0 1 - S_bad l 0 1) ∧
      0 ≤ (2 * Sigma₀ l 0 0 - S_bad l 0 0) - (2 * Sigma₀ l 0 1 - S_bad l 0 1) := fun l ↦ by
    obtain ⟨_, _, _, hb, _, hb', _⟩ := hstruct l
    exact ⟨by linarith [(abs_lt.mp hb).1], by linarith [(abs_lt.mp hb).2],
      by linarith [(abs_lt.mp hb').1], by linarith [(abs_lt.mp hb').2]⟩
  have hindep : ∀ l : Fin 2, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ := fun l ↦ by
    rw [show (fun k ω ↦ X l k ω) = (fun k ω ↦ atom l (if l = 0 then (ω k).1 else (ω k).2))
      from funext fun k ↦ funext fun ω ↦ hX_eq l k ω]
    exact ProbabilityTheory.iIndepFun_pi
      (X := fun _ (u : Fin 8 × Fin 8) ↦ atom l (if l = 0 then u.1 else u.2))
      fun _ ↦ (measurable_of_finite _).aemeasurable
  have hSig_diag : ∀ (l i : Fin 2), 0 < Sigma₀ l i i := fun l i ↦ by
    obtain ⟨_, hSig_f, ha, _, ha', _, _⟩ := hstruct l
    have h00 : 0 < Sigma₀ l 0 0 := by linarith
    rw [hSig_f]; fin_cases i <;> simp [swapOffDiagMat, h00]
  have hcov : ∀ l k i j, ∫ ω, X l k ω i * X l k ω j ∂ℙ = Sigma₀ l i j := fun l k i j ↦ by
    obtain ⟨_, hSig_f, _⟩ := hstruct l; obtain ⟨hp1, hm1, hp2, hm2⟩ := hquad l
    have hev : (∫ ω, X l k ω i * X l k ω j ∂ℙ) =
        if i = j then Sigma₀ l 0 0 else Sigma₀ l 0 1 := by
      simp_rw [hX_eq]
      rw [hint_coord l k (fun u ↦ atom l u i * atom l u j),
        mkSampleAtom_sum_eight_mul hp1 hm1 hp2 hm2]; split_ifs <;> ring
    rw [hev, hSig_f]; fin_cases i <;> fin_cases j <;> simp [swapOffDiagMat]
  have hsg : ∀ l k i,
      IsSubGaussianRV ℙ (fun ω ↦ X l k ω i / Real.sqrt (Sigma₀ l i i)) 4 := fun l k i ↦ by
    obtain ⟨_, hSig_f, _, _, _, _, hmax1, hmax2⟩ := hstruct l
    obtain ⟨hp1, hm1, hp2, hm2⟩ := hquad l
    have hdiag_eq : Sigma₀ l i i = Sigma₀ l 0 0 := by
      rw [hSig_f]; fin_cases i <;> simp [swapOffDiagMat]
    have hmeas : AEStronglyMeasurable (fun ω ↦ X l k ω i / Real.sqrt (Sigma₀ l i i)) ℙ := by
      simp_rw [hX_eq]
      exact ((measurable_of_finite (fun u : Fin 8 ↦
        atom l u i / Real.sqrt (Sigma₀ l i i))).comp ((measurable_of_finite
        (fun u : Fin 8 × Fin 8 ↦ if l = 0 then u.1 else u.2)).comp
        (measurable_pi_apply k))).aestronglyMeasurable
    have hmean : ∫ ω, X l k ω i / Real.sqrt (Sigma₀ l i i) ∂ℙ = 0 := by
      rw [integral_div]; simp_rw [hX_eq, hint_coord l k (fun u ↦ atom l u i)]
      dsimp only [atom]; rw [mkSampleAtom_sum_zero]; simp
    have hsq : ∀ ω, (X l k ω i / Real.sqrt (Sigma₀ l i i)) ^ 2 ≤ 3 := fun ω ↦ by
      rw [hX_eq, div_pow, Real.sq_sqrt (hSig_diag l i).le]
      exact (div_le_iff₀ (hSig_diag l i)).mpr
        ((mkSampleAtom_sq_le hp1 hm1 hp2 hm2 _ i).trans
          (by rw [hdiag_eq]; linarith [max_le hmax1 hmax2]))
    exact isSubGaussianRV_of_sq_le_three hmeas hmean hsq
  have hscov : ∀ l : Fin 2, sampleCovMat (10 ^ 38) (X l) ω₀ = S_bad l := fun l ↦ by
    obtain ⟨hS_f, _⟩ := hstruct l; obtain ⟨hp1, hm1, _⟩ := hquad l
    ext i j; rw [sampleCovMat_apply]
    let f : ℕ → ℝ := fun r ↦ atom l ⟨r % 8, Nat.mod_lt r (by decide)⟩ i *
      atom l ⟨r % 8, Nat.mod_lt r (by decide)⟩ j
    have hterm : ∀ k : Fin (10 ^ 38), X l k ω₀ i * X l k ω₀ j = f (k.val % 4) := fun k ↦ by
      have hk : (k.val % 4) % 8 = k.val % 4 :=
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      rw [hX_eq]; dsimp only [f, ω₀]; simp only [ite_self]; congr 2 <;> exact Fin.ext hk.symm
    have hr_eq : (∑ r : Fin 4, f r.val) = ∑ r : Fin 4,
        mkSampleAtom (S_bad l 0 0) (S_bad l 0 1) (2 * Sigma₀ l 0 0 - S_bad l 0 0)
          (2 * Sigma₀ l 0 1 - S_bad l 0 1) ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩ i *
        mkSampleAtom (S_bad l 0 0) (S_bad l 0 1) (2 * Sigma₀ l 0 0 - S_bad l 0 0)
          (2 * Sigma₀ l 0 1 - S_bad l 0 1) ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩ j :=
      Finset.sum_congr rfl fun r _ ↦ by
        have hfin8 : (⟨r.val % 8, Nat.mod_lt r.val (by decide)⟩ : Fin 8) =
            ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (Nat.lt_trans r.isLt (by decide)))
        dsimp only [f, atom]; rw [hfin8]
    simp_rw [hterm, sum_fin38_mod4, hr_eq, mkSampleAtom_sum_four_mul hp1 hm1]
    rw [Nat.cast_pow, Nat.cast_ofNat,
      show ((10 : ℝ) ^ 38)⁻¹ * ((25 * 10 ^ 36 : ℝ) *
        (if i = j then 4 * S_bad l 0 0 else 4 * S_bad l 0 1)) =
        if i = j then S_bad l 0 0 else S_bad l 0 1 by split_ifs <;> ring, hS_f]
    fin_cases i <;> fin_cases j <;> simp [swapOffDiagMat]
  have hsing : 0 < ℙ.real {ω₀} := by
    have hk : ∀ k, ℙ₀ {ω₀ k} = (64 : ℝ≥0∞)⁻¹ := fun k ↦ by
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ (ω₀ k))]; simp
    rw [measureReal_def, Measure.pi_singleton, Finset.prod_congr rfl fun k _ ↦ hk k,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]; simp
  exact ⟨inferInstance, hindep, (isSubGaussianPop_iff ℙ (fun _ ↦ 10 ^ 38) X Sigma₀ 4).mpr
    ⟨by norm_num, hSig_diag, hcov, hsg⟩, hscov, hsing⟩

/-- **Note 5b witness**: On a genuine independent `n = 10^38` sub-Gaussian population
(`K₁ = 4`, `p = 2`, `gamma = 4`, `E = Finset.univ`) satisfying all hypotheses of Theorem 2
(including `HasMinSignalStrength`, `HasBoundedHeterogeneity` with `c = 1`, `r_max < 1 / 256`,
`sampleThresholdN < 10^38`, repaired `(84)`, and `0 < mu < mglassoMuBound`), the unique local
Mglasso minimizer `Ωhat` on `supNormSupportPosDefBall Ω₀ E (C₁ / d)` sets the strictly
above-threshold true edge `(0, 1)` of population `1` to zero with strictly positive probability.
-/
theorem theorem_2_item2_zero_edge_counterexample :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![(200_000_000_000 : ℝ) • 1 + (20_054_482_100 : ℝ) • J,
        (200_000_000_000 : ℝ) • 1 + (20_054_479_800 : ℝ) • J]
    let E : Finset (Fin 2 × Fin 2) := Finset.univ
    let K₁ : ℝ := 4
    let gamma : ℝ := 4
    let α : ℝ := 1
    let L₁ : ℝ := 1 / 300_000_000_000
    let n : Fin 2 → ℕ := fun _ ↦ 10 ^ 38
    let C₁ : ℝ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
    let d : ℝ := (maxRowCard E : ℝ)
    let κsup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E
    let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun l ↦
      Finset.univ.sup' Finset.univ_nonempty fun r ↦ (Ω₀ l)⁻¹ r r
    let v₀ : Fin 2 → ℝ := fun l₁ ↦
      (8 * (1 + 12 * K₁ ^ 2) *
        Finset.univ.sup' Finset.univ_nonempty (fun r ↦ (Ω₀ l₁)⁻¹ r r))⁻¹
    let delta : ℝ := subGaussianDeltaFormula K₁
      (Finset.univ.sup' Finset.univ_nonempty fun r ↦ (Ω₀ 0)⁻¹ r r) (10 ^ 38) ((2 : ℝ) ^ 4)
    let r_max : ℝ := 2 * κsup * (1 + 8 / α) * delta
    let Msup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
      (Finset.univ.sup' Finset.univ_nonempty (fun l : Fin 2 ↦ |Ω₀ l p.1 p.2|) + C₁ / d) ^ 2
    let B₂ : ℝ := ((L₁⁻¹ + C₁)⁻¹ ^ 2 * (C₁ / d)) / (16 * Msup)
    let mu : ℝ := (1 / 2) * min (4 * delta) B₂
    let lam : ℝ := 2 * ((8 / α) * delta - mu)
    let Ωhat_bad : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Ω₀ 0, (200_000_000_000 : ℝ) • 1]
    let S_bad : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦
      (Ωhat_bad l)⁻¹ - (lam / 2) • meanSignSubgrad Ωhat_bad -
        mu • Matrix.of fun i j ↦ hetPenaltyGrad Ωhat_bad l i j
    let sampleAtom (a b a' b' : ℝ) (u : Fin 8) : Fin 2 → ℝ :=
      let aa := if u.val < 4 then a else a'
      let bb := if u.val < 4 then b else b'
      let s₁ : ℝ := if u.val % 2 = 0 then 1 else -1
      let s₂ : ℝ := if (u.val / 2) % 2 = 0 then 1 else -1
      ![(Real.sqrt (aa + bb) * s₁ + Real.sqrt (aa - bb) * s₂) / Real.sqrt 2,
        (Real.sqrt (aa + bb) * s₁ - Real.sqrt (aa - bb) * s₂) / Real.sqrt 2]
    let ℙ₀ : Measure (Fin 8 × Fin 8) :=
      Measure.uniformOfFinset (Finset.univ : Finset (Fin 8 × Fin 8))
    let Ω := Fin (10 ^ 38) → Fin 8 × Fin 8
    let ℙ : Measure Ω := Measure.pi (fun _ ↦ ℙ₀)
    let X : Fin 2 → Fin (10 ^ 38) → Ω → Fin 2 → ℝ := fun l k ω ↦
      if l = 0 then
        sampleAtom (S_bad 0 0 0) (S_bad 0 0 1)
          (2 * (Ω₀ 0)⁻¹ 0 0 - S_bad 0 0 0) (2 * (Ω₀ 0)⁻¹ 0 1 - S_bad 0 0 1) (ω k).1
      else
        sampleAtom (S_bad 1 0 0) (S_bad 1 0 1)
          (2 * (Ω₀ 1)⁻¹ 0 0 - S_bad 1 0 0) (2 * (Ω₀ 1)⁻¹ 0 1 - S_bad 1 0 1) (ω k).2
    let C₁_rep : ℝ :=
      (48 * Real.sqrt 2 * κsup * (1 + 12 * K₁ ^ 2) * Mmax *
        Finset.univ.sup' Finset.univ_nonempty fun l₁ ↦
          max (kappaSigma (Ω₀ l₁)⁻¹) (kappaSigma (Ω₀ l₁)⁻¹ ^ 3 * kappaEta (Ω₀ l₁)⁻¹ E)) ^ 2
    IsProbabilityMeasure ℙ ∧
      (∀ l : Fin 2, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ) ∧
      IsSubGaussianPop ℙ n X (fun l ↦ (Ω₀ l)⁻¹) K₁ ∧
      HasCommonSupport Ω₀ E ∧ IsSymmSupport E ∧ HasEigenvalueBounds Ω₀ L₁ ∧
      IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α ∧
      HasMinSignalStrength Ω₀ E ∧ HasBoundedHeterogeneity Ω₀ E delta 1 ∧
      (1 : ℝ) ^ 4 ≤ κsup * (1 + 8 / α) / 8 ∧ r_max < 1 / 256 ∧ r_max ≤ C₁ / d ∧
      sampleThresholdN (subGaussianTailFun K₁ Mmax) (glassoSampleThreshold Ω₀ E v₀ α)
        ((Fintype.card (Fin 2) : ℝ) ^ gamma) < 10 ^ 38 ∧
      C₁_rep * d ^ 2 * (1 + 8 / α) ^ 2 * Real.log (4 * (2 : ℝ) ^ gamma) < (10 ^ 38 : ℝ) ∧
      0 < lam ∧ 0 < mu ∧ mu < mglassoMuBound Ω₀ E L₁ α lam ∧
      mu + lam / (Fintype.card (Fin 2) : ℝ) = (8 / α) * delta ∧
      (∀ l : Fin 2, (S_bad l).PosDef ∧ (2 • (Ω₀ l)⁻¹ - S_bad l).PosDef) ∧
      (∀ ω : Ω, ∃! Ωhat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
        Ωhat ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) ∧
          IsMinOn (mglassoObj (fun l ↦ sampleCovMat (10 ^ 38) (X l) ω) lam mu)
            (supNormSupportPosDefBall Ω₀ E (C₁ / d)) Ωhat) ∧
      (∀ l i j, (i, j) ∈ E → 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l i j|) ∧
      (∀ Ωhat : Ω → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ ω, Ωhat ω ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) ∧
          IsMinOn (mglassoObj (fun l ↦ sampleCovMat (10 ^ 38) (X l) ω) lam mu)
            (supNormSupportPosDefBall Ω₀ E (C₁ / d)) (Ωhat ω)) →
        0 < ℙ.real {ω | ∃ l i j,
          2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l i j| ∧ Ωhat ω l i j = 0}) := by
  intro J Ω₀ E K₁ gamma α L₁ n C₁ d κsup Mmax v₀ delta r_max Msup B₂ mu lam Ωhat_bad
    S_bad sampleAtom ℙ₀ Ω ℙ X C₁_rep
  have hΩ₀_eq : Ω₀ = ex2Ω₀ := rfl
  obtain ⟨hsupp, hsymm, heig, hirrep, hsig⟩ := ex2_standing_assumptions
  obtain ⟨hδ_lo, hδ_hi, hhet, hc_bound, hr_lt, hr_le_C1, hN_lt, h84_lt, hsig_edges⟩ :=
    ex2_delta_and_thresholds
  have hδ_pos : 0 < delta := lt_trans (by positivity) hδ_lo
  have hC₁d_pos : 0 < C₁ / d := by
    dsimp only [C₁, d]; rw [hΩ₀_eq, ex2_constC1, maxRowCard_univ_finTwo]; norm_num [ex2D, ex2B0]
  have hB₂_pos : 0 < B₂ := by
    have hMsup_pos : 0 < Msup := (sq_pos_of_pos hC₁d_pos).trans_le <|
      (pow_le_pow_left₀ hC₁d_pos.le (le_add_of_nonneg_left
        (le_trans (abs_nonneg _) (Finset.le_sup' (fun l : Fin 2 ↦ |Ω₀ l 0 0|)
          (Finset.mem_univ 0)))) 2).trans
        (Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦
          (Finset.univ.sup' Finset.univ_nonempty (fun l : Fin 2 ↦ |Ω₀ l p.1 p.2|) +
            C₁ / d) ^ 2) (Finset.mem_univ (0, 0)))
    have hC₁_pos : 0 < C₁ := by
      have hd2 : d = 2 := by simp [d, E, maxRowCard_univ_finTwo]
      rw [hd2] at hC₁d_pos; linarith
    have hL₁C₁ : 0 < L₁⁻¹ + C₁ := by norm_num [L₁]; linarith
    positivity
  have hmu_pos : 0 < mu := mul_pos (by norm_num) (lt_min (by positivity) hB₂_pos)
  have hmu_lt_B₂ : mu < B₂ := by dsimp only [mu]; linarith [min_le_right (4 * delta) B₂]
  have hlam_pos : 0 < lam := by
    dsimp only [lam, mu, α]; linarith [min_le_left (4 * delta) B₂, hδ_pos]
  have hlam_le : lam ≤ 16 * delta := by dsimp only [lam, α]; linarith [hmu_pos]
  have hmu_hi2 : mu ≤ 2 * delta := by dsimp only [mu]; linarith [min_le_left (4 * delta) B₂]
  have hmu_hi : mu ≤ 8 * delta := by linarith
  have hpen_eq : mu + lam / (Fintype.card (Fin 2) : ℝ) = (8 / α) * delta := by
    dsimp only [lam]; simp [Fintype.card_fin]
  have hmu_lt_bound : mu < mglassoMuBound Ω₀ E L₁ α lam := by
    rw [mglassoMuBound_def]; refine lt_min ?_ hmu_lt_B₂
    rw [lt_div_iff₀ (by simp [α])]; simp only [Fintype.card_fin, Nat.cast_ofNat, α]
    have hlam_eq : 1 * lam = 2 * (8 * delta - 1 * mu) := by dsimp only [lam]; ring
    linarith
  obtain ⟨hΩhat_mem, hKKT, hstruct⟩ :=
    ex2_penalties_and_sbad hδ_hi hlam_pos.le hmu_pos.le hlam_le hmu_hi
  obtain ⟨hℙ_prob, hindep, hpop, hscov, hsing_pos⟩ := ex2_probability_witness hstruct
  have hS_pd : ∀ l : Fin 2, (S_bad l).PosDef ∧ (2 • (Ω₀ l)⁻¹ - S_bad l).PosDef := fun l ↦ by
    obtain ⟨hS_f, hSig_f, _, hb, _, hb', _⟩ := hstruct l
    have hS_eq : S_bad l = (S_bad l 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (S_bad l 0 1) • swapOffDiagMat := hS_f
    have hSig_eq : (Ω₀ l)⁻¹ = ((Ω₀ l)⁻¹ 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ((Ω₀ l)⁻¹ 0 1) • swapOffDiagMat := hSig_f
    refine ⟨hS_eq ▸ posDef_add_smul_swapOffDiag hb, ?_⟩
    have hT_f : 2 • (Ω₀ l)⁻¹ - S_bad l =
        (2 * (Ω₀ l)⁻¹ 0 0 - S_bad l 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (2 * (Ω₀ l)⁻¹ 0 1 - S_bad l 0 1) • swapOffDiagMat := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2, hSig_eq, hS_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [swapOffDiagMat]
    exact hT_f ▸ posDef_add_smul_swapOffDiag hb'
  have hmu_lt_sc := hmu_lt_bound.trans
    (mglassoMuBound_lt_localStrictConvexConst α lam hsupp heig hsig)
  have huniq : ∀ ω : Ω, ∃! Ωhat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      Ωhat ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) ∧
        IsMinOn (mglassoObj (fun l ↦ sampleCovMat (10 ^ 38) (X l) ω) lam mu)
          (supNormSupportPosDefBall Ω₀ E (C₁ / d)) Ωhat := fun ω ↦
    existsUnique_isMinOn_mglassoObj_supNormSupportPosDefBall
      (fun l ↦ sampleCovMat (10 ^ 38) (X l) ω) hsupp heig hsig hlam_pos.le hmu_pos.le hmu_lt_sc
  have hMmax_eq : Mmax = ex2M₀ := by dsimp only [Mmax]; rw [hΩ₀_eq, ex2_Mmax]
  have hC₁rep_eq : C₁_rep = ex2C₁rep := by dsimp only [C₁_rep]; rw [hMmax_eq]; rfl
  have hzero_witness : ∀ Ωhat : Ω → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ ω, Ωhat ω ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) ∧
        IsMinOn (mglassoObj (fun l ↦ sampleCovMat (10 ^ 38) (X l) ω) lam mu)
          (supNormSupportPosDefBall Ω₀ E (C₁ / d)) (Ωhat ω)) →
      0 < ℙ.real {ω | ∃ l i j,
        2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l i j| ∧ Ωhat ω l i j = 0} := by
    intro Ωhat hΩhat
    let ω₀ : Ω := fun k ↦
      let r : Fin 8 := ⟨k.val % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
      (r, r)
    have hmin_sep : ∀ p ∈ E, C₁ / d < |meanMat Ω₀ p.1 p.2| := fun p hp ↦ by
      linarith [((hasMinSignalStrength_iff Ω₀ E).mp hsig).2 p hp,
        Real.rpow_pos_of_pos hC₁d_pos ((1 : ℝ) / 4)]
    have hKKT_ω₀ : ∀ l : Fin 2, ∀ p ∈ E,
        (-(Ωhat_bad l)⁻¹ + sampleCovMat (10 ^ 38) (X l) ω₀) p.1 p.2 +
          (lam / (Fintype.card (Fin 2) : ℝ)) * meanSignSubgrad Ωhat_bad p.1 p.2 +
          mu * hetPenaltyGrad Ωhat_bad l p.1 p.2 = 0 := fun l p hp ↦ by
      have hscov_l : sampleCovMat (10 ^ 38) (X l) ω₀ = S_bad l := hscov l
      rw [hscov_l]; exact hKKT l p hp
    have hmin_bad : IsMinOn (mglassoObj (fun l ↦ sampleCovMat (10 ^ 38) (X l) ω₀) lam mu)
        (supNormSupportPosDefBall Ω₀ E (C₁ / d)) Ωhat_bad :=
      isMinOn_mglassoObj_of_kkt_on_support (fun l ↦ sampleCovMat (10 ^ 38) (X l) ω₀)
        hsupp heig hmin_sep hlam_pos.le hmu_pos.le hmu_lt_sc hΩhat_mem hKKT_ω₀
    have hΩhat_eq : Ωhat ω₀ = Ωhat_bad :=
      eq_of_isMinOn_mglassoObj_supNormSupportPosDefBall
        (fun l ↦ sampleCovMat (10 ^ 38) (X l) ω₀) hsupp heig hmin_sep hlam_pos.le
        hmu_pos.le hmu_lt_sc (hΩhat ω₀).1 hΩhat_mem (hΩhat ω₀).2 hmin_bad
    exact hsing_pos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr
      ⟨1, 0, 1, hsig_edges 1 0 1 (Finset.mem_univ _), by rw [hΩhat_eq]; simp [Ωhat_bad]⟩))
  exact ⟨hℙ_prob, hindep, hpop, hsupp, hsymm, heig, hirrep, hsig, hhet, hc_bound, hr_lt,
    hr_le_C1, by rwa [hMmax_eq], by rwa [hC₁rep_eq], hlam_pos, hmu_pos, hmu_lt_bound, hpen_eq,
    hS_pd, huniq, hsig_edges, hzero_witness⟩

end Note5b

end Papers.arxiv_2607_23577
