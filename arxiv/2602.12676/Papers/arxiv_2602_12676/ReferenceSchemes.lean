module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "Semi-implicit Structure
   Preserving Method for The Landau-Lifshitz Equation", arXiv:2602.12676 (v1),
   https://arxiv.org/abs/2602.12676v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12676.CayleyPrecession
public import Papers.arxiv_2602_12676.NeumannOperators

/-!
# Reference Structure-Preserving Crank--Nicolson Schemes (Schemes I--III)

In Lean with standard Lean axioms, this module formalizes the three Crank--Nicolson-type
structure-preserving schemes constructed in Section 3 of Changjian Xie, *"Semi-implicit Structure
Preserving Method for The Landau-Lifshitz Equation"* (`arXiv:2602.12676v1`,
`draft1_simulation_v1.tex`) for the undamped exchange LLG equation:
* **Scheme I**: explicit-Laplacian Crank--Nicolson gyromagnetic step,
  unconditional unique solvability, and pointwise/$L^2$ norm preservation;
* **Scheme II**: implicit-Laplacian Crank--Nicolson gyromagnetic step,
  pointwise/$L^2$ norm preservation, discrete Dirichlet energy balance/dissipation, and a
  non-constant, non-stationary exact step witness;
* **Scheme III**: semi-implicit Helmholtz-predictor Crank--Nicolson scheme
  ($s = n$ and $s = n + 1$), $3 \times 3$ matrix equivalence, predictor stability, unique
  solvability ($s = n$), and norm preservation.

## Main declarations

* `Papers.arxiv_2602_12676.IsSchemeIStep`, `Papers.arxiv_2602_12676.schemeIUpdate`,
  `Papers.arxiv_2602_12676.existsUnique_isSchemeIStep`,
  `Papers.arxiv_2602_12676.norm_eq_of_isSchemeIStep`,
  `Papers.arxiv_2602_12676.gridNormSq_eq_of_isSchemeIStep`: Scheme I and its unique
  norm-preserving update.
* `Papers.arxiv_2602_12676.IsSchemeIIStep`,
  `Papers.arxiv_2602_12676.norm_eq_of_isSchemeIIStep`,
  `Papers.arxiv_2602_12676.gridNormSq_eq_of_isSchemeIIStep`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_identity_of_isSchemeIIStep`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_le_of_isSchemeIIStep`,
  `Papers.arxiv_2602_12676.exists_nontrivial_isSchemeIIStep`: Scheme II, norm preservation,
  Dirichlet energy dissipation, and nontrivial non-stationary witness.
* `Papers.arxiv_2602_12676.schemeIIIPredictor`,
  `Papers.arxiv_2602_12676.IsSchemeIIIStepExplicit`,
  `Papers.arxiv_2602_12676.IsSchemeIIIStepImplicit`,
  `Papers.arxiv_2602_12676.isSchemeIIIStepExplicit_iff_matrix_mulVec`,
  `Papers.arxiv_2602_12676.isSchemeIIIStepImplicit_iff_matrix_mulVec`,
  `Papers.arxiv_2602_12676.existsUnique_isSchemeIIIStepExplicit`,
  `Papers.arxiv_2602_12676.norm_eq_of_isSchemeIIIStepExplicit`,
  `Papers.arxiv_2602_12676.norm_eq_of_isSchemeIIIStepImplicit`: Scheme III ($s = n, n+1$),
  $3 \times 3$ matrix representation, unique solvability, and norm conservation.

## Source correspondence

* Scheme I `\label{eq-CN_2}` (`draft1_simulation_v1.tex`, Section 3, lines 258--262):
  `IsSchemeIStep`, `schemeIUpdate`, `existsUnique_isSchemeIStep`, `norm_eq_of_isSchemeIStep`.
* Scheme II `\label{eq-CN_3}` (Section 3, lines 263--267): `IsSchemeIIStep`,
  `norm_eq_of_isSchemeIIStep`, `gridDirichletEnergy_le_of_isSchemeIIStep`,
  `exists_nontrivial_isSchemeIIStep`.
* Scheme III `\label{eq-CN_4}` (Section 3, lines 268--304): `schemeIIIPredictor`,
  `IsSchemeIIIStepExplicit`, `IsSchemeIIIStepImplicit`,
  `isSchemeIIIStepExplicit_iff_matrix_mulVec`, `isSchemeIIIStepImplicit_iff_matrix_mulVec`,
  `existsUnique_isSchemeIIIStepExplicit`, `norm_eq_of_isSchemeIIIStepExplicit`,
  `norm_eq_of_isSchemeIIIStepImplicit`.
-/

public section

open Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2602_12676

private lemma gridNormSq_eq_of_forall_norm_eq_ref {d N : ℕ} (h : ℝ)
    {u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hnorm : ∀ idx : Fin d → Fin N, ‖u idx‖ = ‖v idx‖) :
    gridNormSq d N h u = gridNormSq d N h v := by
  rw [gridNormSq_def, gridNormSq_def]
  congr 1
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [hnorm idx]

/-! ### 1. Scheme I: Explicit-Laplacian Crank--Nicolson Precession (`eq-CN_2`) -/

section SchemeI

/-- One time step of Scheme I:
$(\Delta t)^{-1} (m_{\mathrm{next}} - m_{\mathrm{prev}}) =
-\frac{1}{2}(m_{\mathrm{next}} + m_{\mathrm{prev}}) \times \Delta_h m_{\mathrm{prev}}$. -/
def IsSchemeIStep (d N : ℕ) (dt h : ℝ)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ idx : Fin d → Fin N,
    dt⁻¹ • (mNext idx - mPrev idx) =
      -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx)) (neumannFDLaplacian d N h mPrev idx)

/-- Definitional unfolding of `IsSchemeIStep`. -/
theorem isSchemeIStep_def (d N : ℕ) (dt h : ℝ)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIStep d N dt h mPrev mNext =
      (∀ idx : Fin d → Fin N,
        dt⁻¹ • (mNext idx - mPrev idx) =
          -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
            (neumannFDLaplacian d N h mPrev idx)) := by
  rfl

/-- Characterization of `IsSchemeIStep`. -/
@[simp, grind =]
theorem isSchemeIStep_iff (d N : ℕ) (dt h : ℝ)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIStep d N dt h mPrev mNext ↔
      ∀ idx : Fin d → Fin N,
        dt⁻¹ • (mNext idx - mPrev idx) =
          -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
            (neumannFDLaplacian d N h mPrev idx) := by
  exact Iff.rfl

/-- Pointwise equivalence between Scheme I and cellwise Crank--Nicolson linear precession with
local field $\Delta_h m_{\mathrm{prev}}$. -/
theorem isSchemeIStep_iff_forall_crankNicolsonPrecession (d N : ℕ) (dt h : ℝ)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIStep d N dt h mPrev mNext ↔
      ∀ idx : Fin d → Fin N,
        IsCrankNicolsonPrecessionStep dt (neumannFDLaplacian d N h mPrev idx)
          (mPrev idx) (mNext idx) := by
  simp only [isSchemeIStep_iff, isCrankNicolsonPrecessionStep_iff]

/-- Closed-form Cayley update map for Scheme I. -/
noncomputable def schemeIUpdate (d N : ℕ) (dt h : ℝ)
    (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3))
    (idx : Fin d → Fin N) : EuclideanSpace ℝ (Fin 3) :=
  cnPrecessionUpdate dt (neumannFDLaplacian d N h mPrev idx) (mPrev idx)

/-- Definitional unfolding of `schemeIUpdate`. -/
theorem schemeIUpdate_def (d N : ℕ) (dt h : ℝ)
    (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    schemeIUpdate d N dt h mPrev = fun idx ↦
      cnPrecessionUpdate dt (neumannFDLaplacian d N h mPrev idx) (mPrev idx) := by
  rfl

/-- Pointwise evaluation of `schemeIUpdate`. -/
@[simp, grind =]
theorem schemeIUpdate_apply (d N : ℕ) (dt h : ℝ)
    (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) (idx : Fin d → Fin N) :
    schemeIUpdate d N dt h mPrev idx =
      cnPrecessionUpdate dt (neumannFDLaplacian d N h mPrev idx) (mPrev idx) := by
  rfl

/-- For $\Delta t \neq 0$, `schemeIUpdate` satisfies `IsSchemeIStep`. -/
theorem isSchemeIStep_schemeIUpdate {d N : ℕ} {dt h : ℝ} (hdt : dt ≠ 0)
    (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIStep d N dt h mPrev (schemeIUpdate d N dt h mPrev) := by
  rw [isSchemeIStep_iff_forall_crankNicolsonPrecession]
  intro idx
  rw [schemeIUpdate_apply]
  exact isCrankNicolsonPrecessionStep_cnPrecessionUpdate hdt
    (neumannFDLaplacian d N h mPrev idx) (mPrev idx)

/-- Characterization of Scheme I solutions for $\Delta t \neq 0$: `mNext` satisfies `IsSchemeIStep`
if and only if `mNext = schemeIUpdate d N dt h mPrev`. -/
theorem isSchemeIStep_iff_eq_schemeIUpdate {d N : ℕ} {dt h : ℝ} (hdt : dt ≠ 0)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIStep d N dt h mPrev mNext ↔ mNext = schemeIUpdate d N dt h mPrev := by
  rw [isSchemeIStep_iff_forall_crankNicolsonPrecession, funext_iff]
  refine forall_congr' fun idx ↦ ?_
  rw [schemeIUpdate_apply]
  exact isCrankNicolsonPrecessionStep_iff_eq_cnPrecessionUpdate hdt
    (neumannFDLaplacian d N h mPrev idx) (mPrev idx) (mNext idx)

/-- **Unconditional unique solvability of Scheme I**: for every nonzero time step $\Delta t \neq 0$,
`IsSchemeIStep` admits a unique next-step grid field. -/
theorem existsUnique_isSchemeIStep {d N : ℕ} {dt h : ℝ} (hdt : dt ≠ 0)
    (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    ∃! mNext, IsSchemeIStep d N dt h mPrev mNext :=
  ⟨schemeIUpdate d N dt h mPrev, isSchemeIStep_schemeIUpdate hdt mPrev, fun _ hstep ↦
    (isSchemeIStep_iff_eq_schemeIUpdate hdt mPrev _).mp hstep⟩

/-- **Pointwise Euclidean norm preservation of Scheme I**: $\|m_{\mathrm{next}}(\mathrm{idx})\|_2
= \|m_{\mathrm{prev}}(\mathrm{idx})\|_2$ for every cell `idx` when $\Delta t \neq 0$. -/
theorem norm_eq_of_isSchemeIStep {d N : ℕ} {dt h : ℝ} (hdt : dt ≠ 0)
    {mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsSchemeIStep d N dt h mPrev mNext) (idx : Fin d → Fin N) :
    ‖mNext idx‖ = ‖mPrev idx‖ :=
  norm_eq_of_isCrankNicolsonPrecessionStep hdt
    ((isSchemeIStep_iff_forall_crankNicolsonPrecession d N dt h mPrev mNext).mp hstep idx)

/-- Discrete $L^2$ norm preservation along any Scheme I step with $\Delta t \neq 0$. -/
theorem gridNormSq_eq_of_isSchemeIStep {d N : ℕ} {dt h : ℝ} (hdt : dt ≠ 0)
    {mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsSchemeIStep d N dt h mPrev mNext) :
    gridNormSq d N h mNext = gridNormSq d N h mPrev :=
  gridNormSq_eq_of_forall_norm_eq_ref h (norm_eq_of_isSchemeIStep hdt hstep)

end SchemeI

/-! ### 2. Scheme II: Implicit-Laplacian Crank--Nicolson Precession (`eq-CN_3`) -/

section SchemeII

/-- One time step of Scheme II:
$(\Delta t)^{-1} (m_{\mathrm{next}} - m_{\mathrm{prev}}) =
-\frac{1}{2}(m_{\mathrm{next}} + m_{\mathrm{prev}}) \times \Delta_h m_{\mathrm{next}}$. -/
def IsSchemeIIStep (d N : ℕ) (dt h : ℝ)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ idx : Fin d → Fin N,
    dt⁻¹ • (mNext idx - mPrev idx) =
      -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx)) (neumannFDLaplacian d N h mNext idx)

/-- Definitional unfolding of `IsSchemeIIStep`. -/
theorem isSchemeIIStep_def (d N : ℕ) (dt h : ℝ)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIIStep d N dt h mPrev mNext =
      (∀ idx : Fin d → Fin N,
        dt⁻¹ • (mNext idx - mPrev idx) =
          -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
            (neumannFDLaplacian d N h mNext idx)) := by
  rfl

/-- Characterization of `IsSchemeIIStep`. -/
@[simp, grind =]
theorem isSchemeIIStep_iff (d N : ℕ) (dt h : ℝ)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIIStep d N dt h mPrev mNext ↔
      ∀ idx : Fin d → Fin N,
        dt⁻¹ • (mNext idx - mPrev idx) =
          -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
            (neumannFDLaplacian d N h mNext idx) := by
  exact Iff.rfl

/-- Cellwise characterization of Scheme II via Crank--Nicolson precession around
$\Delta_h m_{\mathrm{next}}$. -/
theorem isSchemeIIStep_iff_forall_crankNicolsonPrecession (d N : ℕ) (dt h : ℝ)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIIStep d N dt h mPrev mNext ↔
      ∀ idx : Fin d → Fin N,
        IsCrankNicolsonPrecessionStep dt (neumannFDLaplacian d N h mNext idx)
          (mPrev idx) (mNext idx) := by
  simp only [isSchemeIIStep_iff, isCrankNicolsonPrecessionStep_iff]

/-- **Pointwise Euclidean norm preservation of Scheme II**: $\|m_{\mathrm{next}}(\mathrm{idx})\|_2
= \|m_{\mathrm{prev}}(\mathrm{idx})\|_2$ for every cell `idx` when $\Delta t \neq 0$. -/
theorem norm_eq_of_isSchemeIIStep {d N : ℕ} {dt h : ℝ} (hdt : dt ≠ 0)
    {mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsSchemeIIStep d N dt h mPrev mNext) (idx : Fin d → Fin N) :
    ‖mNext idx‖ = ‖mPrev idx‖ :=
  norm_eq_of_isCrankNicolsonPrecessionStep hdt
    ((isSchemeIIStep_iff_forall_crankNicolsonPrecession d N dt h mPrev mNext).mp hstep idx)

/-- Discrete $L^2$ norm preservation along any Scheme II step with $\Delta t \neq 0$. -/
theorem gridNormSq_eq_of_isSchemeIIStep {d N : ℕ} {dt h : ℝ} (hdt : dt ≠ 0)
    {mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsSchemeIIStep d N dt h mPrev mNext) :
    gridNormSq d N h mNext = gridNormSq d N h mPrev :=
  gridNormSq_eq_of_forall_norm_eq_ref h (norm_eq_of_isSchemeIIStep hdt hstep)

/-- Exact discrete Dirichlet energy balance for Scheme II when $\Delta t \neq 0$:
$E_h(m_{\mathrm{next}}) - E_h(m_{\mathrm{prev}}) + E_h(m_{\mathrm{next}} - m_{\mathrm{prev}}) = 0$.
-/
theorem gridDirichletEnergy_identity_of_isSchemeIIStep {d N : ℕ} {dt h : ℝ} (hdt : dt ≠ 0)
    {mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsSchemeIIStep d N dt h mPrev mNext) :
    gridDirichletEnergy d N h mNext - gridDirichletEnergy d N h mPrev +
      gridDirichletEnergy d N h (mNext - mPrev) = 0 := by
  have hinner : gridInner d N h (mNext - mPrev) (-neumannFDLaplacian d N h mNext) = 0 := by
    rw [gridInner_def]
    refine mul_eq_zero_of_right (h ^ d) (Finset.sum_eq_zero fun idx _ ↦ ?_)
    have heq := (isSchemeIIStep_iff d N dt h mPrev mNext).mp hstep idx
    have hdiff : mNext idx - mPrev idx =
        -dt • euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
          (neumannFDLaplacian d N h mNext idx) := by
      calc mNext idx - mPrev idx
          = dt • (dt⁻¹ • (mNext idx - mPrev idx)) := by
            rw [smul_smul, mul_inv_cancel₀ hdt, one_smul]
        _ = -dt • euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
              (neumannFDLaplacian d N h mNext idx) := by
          rw [heq, smul_neg, neg_smul]
    rw [Pi.sub_apply, hdiff, Pi.neg_apply, real_inner_smul_left, inner_neg_right,
      inner_self_euclidCross_right, neg_zero, mul_zero]
  have hpol := gridInner_sub_neg_neumannFDLaplacian d N h mNext mPrev
  linarith

/-- Discrete Dirichlet energy monotonicity along any Scheme II step with $\Delta t \neq 0$ and
$h \ge 0$: $E_h(m_{\mathrm{next}}) \le E_h(m_{\mathrm{prev}})$. -/
theorem gridDirichletEnergy_le_of_isSchemeIIStep {d N : ℕ} {dt h : ℝ} (hdt : dt ≠ 0) (hh : 0 ≤ h)
    {mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsSchemeIIStep d N dt h mPrev mNext) :
    gridDirichletEnergy d N h mNext ≤ gridDirichletEnergy d N h mPrev := by
  have hid := gridDirichletEnergy_identity_of_isSchemeIIStep hdt hstep
  have hnn : 0 ≤ gridDirichletEnergy d N h (mNext - mPrev) :=
    gridDirichletEnergy_nonneg hh (mNext - mPrev)
  linarith

private lemma isCrankNicolsonPrecessionStep_neg_symm (dt : ℝ)
    (a u v : EuclideanSpace ℝ (Fin 3)) :
    IsCrankNicolsonPrecessionStep (-dt) a v u ↔ IsCrankNicolsonPrecessionStep dt a u v := by
  rw [isCrankNicolsonPrecessionStep_iff, isCrankNicolsonPrecessionStep_iff, inv_neg, neg_smul,
    ← smul_neg, neg_sub, add_comm v u]

/-- Non-trivial intended-domain witness for Scheme II: on the $1$-D two-cell
grid with $h = 1/2$ and $\Delta t = 1$, there exist non-constant unit-sphere fields
$m_{\mathrm{prev}} \neq m_{\mathrm{next}}$ satisfying `IsSchemeIIStep 1 2 1 (1/2) mPrev mNext`. -/
theorem exists_nontrivial_isSchemeIIStep :
    ∃ mPrev mNext : (Fin 1 → Fin 2) → EuclideanSpace ℝ (Fin 3),
      IsSchemeIIStep 1 2 1 (1 / 2) mPrev mNext ∧
        (∀ idx, ‖mPrev idx‖ = 1) ∧ (∀ idx, ‖mNext idx‖ = 1) ∧
        mNext ≠ mPrev ∧ mNext (fun _ ↦ 0) ≠ mNext (fun _ ↦ 1) := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let mNext : (Fin 1 → Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun idx ↦ if idx 0 = 0 then e0 else e1
  let a : (Fin 1 → Fin 2) → EuclideanSpace ℝ (Fin 3) := neumannFDLaplacian 1 2 (1 / 2) mNext
  let mPrev : (Fin 1 → Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun idx ↦ cnPrecessionUpdate (-1) (a idx) (mNext idx)
  have hstep : IsSchemeIIStep 1 2 1 (1 / 2) mPrev mNext := by
    rw [isSchemeIIStep_iff_forall_crankNicolsonPrecession]
    intro idx
    rw [← isCrankNicolsonPrecessionStep_neg_symm 1 (a idx) (mPrev idx) (mNext idx)]
    exact isCrankNicolsonPrecessionStep_cnPrecessionUpdate (by norm_num) (a idx) (mNext idx)
  have hmNext_norm : ∀ idx, ‖mNext idx‖ = 1 := fun idx ↦ by
    dsimp [mNext]
    split_ifs <;> simp [e0, e1]
  have hmPrev_norm : ∀ idx, ‖mPrev idx‖ = 1 := fun idx ↦ by
    dsimp [mPrev]
    rw [norm_cnPrecessionUpdate]
    exact hmNext_norm idx
  let idx0 : Fin 1 → Fin 2 := fun _ ↦ 0
  let idx1 : Fin 1 → Fin 2 := fun _ ↦ 1
  have hne_time : mNext ≠ mPrev := by
    intro heq
    have hcn := (isSchemeIIStep_iff_forall_crankNicolsonPrecession 1 2 1 (1 / 2) mPrev mNext).mp
      hstep idx0
    rw [isCrankNicolsonPrecessionStep_iff, ← heq, sub_self, smul_zero, ← two_smul ℝ (mNext idx0),
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hcn
    have hcross0 : euclidCross (mNext idx0) (a idx0) = 0 := neg_eq_zero.mp hcn.symm
    have ha0 : a idx0 = (4 : ℝ) • (e1 - e0) := by
      dsimp [a]
      rw [neumannFDLaplacian_eq_sum_coordSecondDiff, Fin.sum_univ_one, neumannCoordSecondDiff_apply]
      have hupd1 : (Function.update idx0 0 ⟨1, by norm_num⟩ : Fin 1 → Fin 2) = idx1 := by
        ext r; fin_cases r; rfl
      have h0eq : (idx0 0).1 = 0 := rfl
      simp only [h0eq, lt_self_iff_false, ↓reduceDIte, hupd1]
      norm_num
      have hm0 : mNext idx0 = e0 := rfl
      have hm1 : mNext idx1 = e1 := by simp [mNext, idx1]
      rw [hm0, hm1]
      module
    have hm0 : mNext idx0 = e0 := rfl
    rw [hm0, ha0, euclidCross_smul_right, euclidCross_sub_right, euclidCross_self, sub_zero]
      at hcross0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hcross0
    simp only [PiLp.smul_apply, smul_eq_mul, euclidCross_apply_two, e0, e1, PiLp.single_apply,
      PiLp.zero_apply] at hcoord
    norm_num at hcoord
  have hne_space : mNext idx0 ≠ mNext idx1 := by
    intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp [mNext, idx0, idx1, e0, e1] at hc
  exact ⟨mPrev, mNext, hstep, hmPrev_norm, hmNext_norm, hne_time, hne_space⟩

end SchemeII

/-! ### 3. Scheme III: Semi-Implicit Helmholtz-Predictor Crank--Nicolson (`eq-CN_4`) -/

section SchemeIII

/-- Discrete Helmholtz predictor $\mathbf{g}_h^s = (I - \Delta t \Delta_h)^{-1} \mathbf{m}_h^s$
from Scheme III for $\Delta t \ge 0$ and $h > 0$. -/
noncomputable def schemeIIIPredictor (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (m : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3) :=
  (helmholtzEquiv d N dt h hdt hh).symm m

/-- Definitional unfolding of `schemeIIIPredictor`. -/
theorem schemeIIIPredictor_def (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (m : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    schemeIIIPredictor d N dt h hdt hh m = (helmholtzEquiv d N dt h hdt hh).symm m := by
  rfl

/-- Defining Helmholtz equation satisfied by `schemeIIIPredictor`:
$g - \Delta t \Delta_h g = m$. -/
@[simp]
theorem helmholtz_schemeIIIPredictor (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (m : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    schemeIIIPredictor d N dt h hdt hh m -
      dt • neumannFDLaplacian d N h (schemeIIIPredictor d N dt h hdt hh m) = m :=
  helmholtzEquiv_symm_sub_smul_neumannFDLaplacian d N dt h hdt hh m

/-- Discrete $L^2$ stability of `schemeIIIPredictor`: $\|g\|_h^2 \le \|m\|_h^2$. -/
theorem gridNormSq_schemeIIIPredictor_le (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (m : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridNormSq d N h (schemeIIIPredictor d N dt h hdt hh m) ≤ gridNormSq d N h m :=
  gridNormSq_helmholtzEquiv_symm_le d N dt h hdt hh m

/-- Discrete Dirichlet energy contractivity of `schemeIIIPredictor`:
$E_h(g) \le E_h(m)$. -/
theorem gridDirichletEnergy_schemeIIIPredictor_le (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt)
    (hh : 0 < h) (m : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridDirichletEnergy d N h (schemeIIIPredictor d N dt h hdt hh m) ≤
      gridDirichletEnergy d N h m :=
  gridDirichletEnergy_helmholtzEquiv_symm_le d N dt h hdt hh m

/-- Explicit ($s = n$) variant of Scheme III:
$(\Delta t)^{-1}(m^{n+1} - m^n) = -\frac{1}{2}(m^{n+1} + m^n) \times \Delta_h g^n$ where
$g^n = (I - \Delta t \Delta_h)^{-1} m^n$. -/
def IsSchemeIIIStepExplicit (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ idx : Fin d → Fin N,
    dt⁻¹ • (mNext idx - mPrev idx) =
      -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
        (neumannFDLaplacian d N h (schemeIIIPredictor d N dt h hdt hh mPrev) idx)

/-- Definitional unfolding of `IsSchemeIIIStepExplicit`. -/
theorem isSchemeIIIStepExplicit_def (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIIIStepExplicit d N dt h hdt hh mPrev mNext =
      (∀ idx : Fin d → Fin N,
        dt⁻¹ • (mNext idx - mPrev idx) =
          -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
            (neumannFDLaplacian d N h (schemeIIIPredictor d N dt h hdt hh mPrev) idx)) := by
  rfl

/-- Characterization of `IsSchemeIIIStepExplicit`. -/
@[simp, grind =]
theorem isSchemeIIIStepExplicit_iff (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIIIStepExplicit d N dt h hdt hh mPrev mNext ↔
      ∀ idx : Fin d → Fin N,
        dt⁻¹ • (mNext idx - mPrev idx) =
          -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
            (neumannFDLaplacian d N h (schemeIIIPredictor d N dt h hdt hh mPrev) idx) := by
  exact Iff.rfl

/-- Implicit ($s = n + 1$) variant of Scheme III:
$(\Delta t)^{-1}(m^{n+1} - m^n) = -\frac{1}{2}(m^{n+1} + m^n) \times \Delta_h g^{n+1}$ where
$g^{n+1} = (I - \Delta t \Delta_h)^{-1} m^{n+1}$. -/
def IsSchemeIIIStepImplicit (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ idx : Fin d → Fin N,
    dt⁻¹ • (mNext idx - mPrev idx) =
      -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
        (neumannFDLaplacian d N h (schemeIIIPredictor d N dt h hdt hh mNext) idx)

/-- Definitional unfolding of `IsSchemeIIIStepImplicit`. -/
theorem isSchemeIIIStepImplicit_def (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIIIStepImplicit d N dt h hdt hh mPrev mNext =
      (∀ idx : Fin d → Fin N,
        dt⁻¹ • (mNext idx - mPrev idx) =
          -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
            (neumannFDLaplacian d N h (schemeIIIPredictor d N dt h hdt hh mNext) idx)) := by
  rfl

/-- Characterization of `IsSchemeIIIStepImplicit`. -/
@[simp, grind =]
theorem isSchemeIIIStepImplicit_iff (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIIIStepImplicit d N dt h hdt hh mPrev mNext ↔
      ∀ idx : Fin d → Fin N,
        dt⁻¹ • (mNext idx - mPrev idx) =
          -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
            (neumannFDLaplacian d N h (schemeIIIPredictor d N dt h hdt hh mNext) idx) := by
  exact Iff.rfl

/-- Equivalence for $\Delta t > 0$ between explicit ($s = n$) Scheme III and the $3 \times 3$
linear system driven by $\Delta_h g^n$. -/
theorem isSchemeIIIStepExplicit_iff_matrix_mulVec {d N : ℕ} {dt h : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIIIStepExplicit d N dt h hdt.le hh mPrev mNext ↔
      ∀ idx : Fin d → Fin N,
        let a := WithLp.ofLp
          (neumannFDLaplacian d N h (schemeIIIPredictor d N dt h hdt.le hh mPrev) idx)
        cnLhsMatrix dt a *ᵥ WithLp.ofLp (mNext idx) =
          cnRhsMatrix dt a *ᵥ WithLp.ofLp (mPrev idx) := by
  refine forall_congr' fun idx ↦ ?_
  rw [← isCrankNicolsonPrecessionStep_iff_cnLhsMatrix_mulVec hdt.ne',
    isCrankNicolsonPrecessionStep_iff]

/-- Equivalence for $\Delta t > 0$ between implicit ($s = n + 1$) Scheme III and the $3 \times 3$
system driven by $\Delta_h g^{n+1}$. -/
theorem isSchemeIIIStepImplicit_iff_matrix_mulVec {d N : ℕ} {dt h : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    (mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsSchemeIIIStepImplicit d N dt h hdt.le hh mPrev mNext ↔
      ∀ idx : Fin d → Fin N,
        let a := WithLp.ofLp
          (neumannFDLaplacian d N h (schemeIIIPredictor d N dt h hdt.le hh mNext) idx)
        cnLhsMatrix dt a *ᵥ WithLp.ofLp (mNext idx) =
          cnRhsMatrix dt a *ᵥ WithLp.ofLp (mPrev idx) := by
  refine forall_congr' fun idx ↦ ?_
  rw [← isCrankNicolsonPrecessionStep_iff_cnLhsMatrix_mulVec hdt.ne',
    isCrankNicolsonPrecessionStep_iff]

/-- Closed-form Cayley update map for explicit ($s = n$) Scheme III. -/
noncomputable def schemeIIIExplicitUpdate (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3))
    (idx : Fin d → Fin N) : EuclideanSpace ℝ (Fin 3) :=
  cnPrecessionUpdate dt
    (neumannFDLaplacian d N h (schemeIIIPredictor d N dt h hdt hh mPrev) idx) (mPrev idx)

/-- Definitional unfolding of `schemeIIIExplicitUpdate`. -/
theorem schemeIIIExplicitUpdate_def (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    schemeIIIExplicitUpdate d N dt h hdt hh mPrev = fun idx ↦
      cnPrecessionUpdate dt
        (neumannFDLaplacian d N h (schemeIIIPredictor d N dt h hdt hh mPrev) idx) (mPrev idx) := by
  rfl

/-- **Unconditional unique solvability of explicit ($s = n$) Scheme III** for $\Delta t > 0$ and
$h > 0$. -/
theorem existsUnique_isSchemeIIIStepExplicit {d N : ℕ} {dt h : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    ∃! mNext, IsSchemeIIIStepExplicit d N dt h hdt.le hh mPrev mNext := by
  refine ⟨schemeIIIExplicitUpdate d N dt h hdt.le hh mPrev, fun idx ↦ ?_, fun mNext hm ↦ ?_⟩
  · exact (isCrankNicolsonPrecessionStep_iff _ _ _ _).mp
      (isCrankNicolsonPrecessionStep_cnPrecessionUpdate hdt.ne' _ _)
  · funext idx
    exact (isCrankNicolsonPrecessionStep_iff_eq_cnPrecessionUpdate hdt.ne' _ _ _).mp
      ((isCrankNicolsonPrecessionStep_iff _ _ _ _).mpr (hm idx))

/-- **Pointwise norm preservation of explicit Scheme III** for $\Delta t > 0$ and $h > 0$. -/
theorem norm_eq_of_isSchemeIIIStepExplicit {d N : ℕ} {dt h : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    {mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsSchemeIIIStepExplicit d N dt h hdt.le hh mPrev mNext) (idx : Fin d → Fin N) :
    ‖mNext idx‖ = ‖mPrev idx‖ :=
  norm_eq_of_isCrankNicolsonPrecessionStep hdt.ne'
    ((isCrankNicolsonPrecessionStep_iff _ _ _ _).mpr (hstep idx))

/-- Discrete $L^2$ norm preservation of explicit Scheme III for $\Delta t > 0$ and $h > 0$. -/
theorem gridNormSq_eq_of_isSchemeIIIStepExplicit {d N : ℕ} {dt h : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    {mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsSchemeIIIStepExplicit d N dt h hdt.le hh mPrev mNext) :
    gridNormSq d N h mNext = gridNormSq d N h mPrev :=
  gridNormSq_eq_of_forall_norm_eq_ref h (norm_eq_of_isSchemeIIIStepExplicit hdt hh hstep)

/-- **Pointwise norm preservation of implicit Scheme III** for $\Delta t > 0$ and $h > 0$. -/
theorem norm_eq_of_isSchemeIIIStepImplicit {d N : ℕ} {dt h : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    {mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsSchemeIIIStepImplicit d N dt h hdt.le hh mPrev mNext) (idx : Fin d → Fin N) :
    ‖mNext idx‖ = ‖mPrev idx‖ :=
  norm_eq_of_isCrankNicolsonPrecessionStep hdt.ne'
    ((isCrankNicolsonPrecessionStep_iff _ _ _ _).mpr (hstep idx))

/-- Discrete $L^2$ norm preservation of implicit Scheme III for $\Delta t > 0$ and $h > 0$. -/
theorem gridNormSq_eq_of_isSchemeIIIStepImplicit {d N : ℕ} {dt h : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    {mPrev mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsSchemeIIIStepImplicit d N dt h hdt.le hh mPrev mNext) :
    gridNormSq d N h mNext = gridNormSq d N h mPrev :=
  gridNormSq_eq_of_forall_norm_eq_ref h (norm_eq_of_isSchemeIIIStepImplicit hdt hh hstep)

end SchemeIII

end Papers.arxiv_2602_12676
