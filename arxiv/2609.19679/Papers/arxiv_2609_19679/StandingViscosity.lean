module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19679.ActionViscosity
public import Papers.arxiv_2609_19679.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2609_19679.PathMeasureAction
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Degenerate Constant-Rank Viscosity HJ Solutions under Standing Assumptions

Formalization of Theorem `\label{thm:contact-ldp}`(i) (`\label{eq:hj-two-point}`) under the full
constant-rank positive-semidefinite standing assumptions (`\label{ass:standing}`,
`StandingAssumptions ι`) without requiring positive definiteness of `A`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Constant-rank pseudoinverse continuity**: `continuous_hermitianPseudoInverse_of_const_rank`.
- **Extended-real Crandall–Lions viscosity predicates**: `IsTimeDepHJERealSubsolutionOn`,
  `IsTimeDepHJERealSupersolutionOn`, `IsTimeDepHJERealSolutionOn`,
  `isTimeDepHJERealSubsolutionOn_iff`, `isTimeDepHJERealSupersolutionOn_iff`,
  `isTimeDepHJERealSolutionOn_iff`, `isTimeDepHJERealSolutionOn_coe_iff`.
- **Degenerate two-point action HJ solution**: `piecewiseTwoPointAction_zero`,
  `isTimeDepHJERealSolutionOn_piecewiseTwoPointAction`,
  `isTimeDepHJERealSolutionOn_piecewiseTwoPointAction_of_standing`.
- **Real-valued control value function under `StandingAssumptions`**:
  `piecewiseControlValueFunction`, `piecewiseControlValueFunction_def`,
  `isTimeDepHJSolutionOn_piecewiseControlValueFunction_of_standing`.
- **Non-vacuous degenerate rank-1 bounded-`ρ` witness**: `boundedDegenerateRank1Witness`,
  `boundedDegenerateRank1Witness_properties`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace Metric
open scoped ENNReal NNReal Matrix Interval Polynomial

/-! ### Section 1: Continuity of the Hermitian Pseudoinverse at Constant Rank -/

section ConstantRankPseudoinverse

private lemma continuous_sum' {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℝ))
  | @insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))).congr fun _ ↦ by
        simp [Finset.sum_insert ha]

private lemma continuous_poly_coeff_prod {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ[X]} (hf : ∀ a ∈ s, ∀ k, Continuous (fun x ↦ (f a x).coeff k)) (k : ℕ) :
    Continuous (fun x ↦ (∏ a ∈ s, f a x).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ (∏ b ∈ insert a s, f b x).coeff k) =
        fun x ↦ ∑ ij ∈ Finset.antidiagonal k,
          (f a x).coeff ij.1 * (∏ b ∈ s, f b x).coeff ij.2 :=
      funext fun x ↦ by rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [heq]
    exact continuous_sum' _ fun ij _ ↦ (hf a (Finset.mem_insert_self a s) ij.1).mul
      (ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) ij.2)

private lemma continuous_charpoly_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Continuous (fun M : Matrix ι ι ℝ ↦ M.charpoly.coeff k) := by
  have hdet : ∀ M : Matrix ι ι ℝ,
      M.charpoly.coeff k = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∏ i : ι, (Matrix.charmatrix M) (σ i) i).coeff k := fun M ↦ by
    rw [Matrix.charpoly, Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  simp_rw [hdet]
  refine continuous_sum' _ fun σ _ ↦ continuous_const.mul
    (continuous_poly_coeff_prod Finset.univ (fun i _ j ↦ ?_) k)
  have hC : Continuous (fun M : Matrix ι ι ℝ ↦ (Polynomial.C (M (σ i) i)).coeff j) := by
    by_cases hj : j = 0
    · subst hj
      exact ((continuous_apply i).comp (continuous_apply (σ i))).congr fun _ ↦
        Polynomial.coeff_C_zero.symm
    · simp only [Polynomial.coeff_C_of_ne_zero hj]; exact continuous_const
  by_cases h : σ i = i
  · exact ((continuous_const : Continuous fun _ : Matrix ι ι ℝ ↦
      (Polynomial.X : ℝ[X]).coeff j).sub hC).congr fun M ↦ by simp [Matrix.charmatrix, h]
  · exact hC.neg.congr fun M ↦ by simp [Matrix.charmatrix, h]

private lemma isHermitian_rank_eq_card_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M.rank = (Finset.univ.filter fun i ↦ hM.eigenvalues i ≠ 0).card := by
  have hspec : M = (hM.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hM.eigenvalues *
      (star (hM.eigenvectorUnitary : Matrix ι ι ℝ)) := by
    simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hM.spectral_theorem
  have hU := Unitary.mem_iff.mp hM.eigenvectorUnitary.2
  have hu : IsUnit (hM.eigenvectorUnitary : Matrix ι ι ℝ).det :=
    IsUnit.of_mul_eq_one (star (hM.eigenvectorUnitary : Matrix ι ι ℝ)).det
      (by rw [← Matrix.det_mul, hU.2, Matrix.det_one])
  have hus : IsUnit (star (hM.eigenvectorUnitary : Matrix ι ι ℝ)).det :=
    IsUnit.of_mul_eq_one (hM.eigenvectorUnitary : Matrix ι ι ℝ).det
      (by rw [← Matrix.det_mul, hU.1, Matrix.det_one])
  conv_lhs => rw [hspec]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hus,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu, Matrix.rank_diagonal, Fintype.card_subtype]

private lemma signed_charpoly_coeff_eq_prod_nonzero_eigenvalues
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    let S := Finset.univ.filter fun i : ι ↦ hM.eigenvalues i ≠ 0
    (-1 : ℝ) ^ S.card * M.charpoly.coeff (Fintype.card ι - S.card) =
      ∏ i ∈ S, hM.eigenvalues i := by
  intro S
  have hsplit : M.charpoly =
      Polynomial.X ^ Sᶜ.card * ∏ i ∈ S, (Polynomial.X - Polynomial.C (hM.eigenvalues i)) := by
    rw [hM.charpoly_eq, ← Finset.prod_compl_mul_prod S, ← Finset.prod_const Polynomial.X]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i hi ↦ by simp [show hM.eigenvalues i = 0
      by simpa [S] using hi])
  rw [hsplit, ← Finset.card_compl S, Polynomial.coeff_X_pow_mul']
  simp only [le_rfl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  rw [← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

private lemma prod_le_pow_card_nonneg {α : Type*} (s : Finset α) {f : α → ℝ} {c : ℝ}
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hfc : ∀ a ∈ s, f a ≤ c) : ∏ a ∈ s, f a ≤ c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hca := hfc a (Finset.mem_insert_self a s)
    exact mul_le_mul hca (ih (fun b hb ↦ hf0 b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hfc b (Finset.mem_insert_of_mem hb)))
      (Finset.prod_nonneg fun b hb ↦ hf0 b (Finset.mem_insert_of_mem hb))
      ((hf0 a (Finset.mem_insert_self a s)).trans hca)

private lemma continuous_piecewise_inv {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ if t ≤ 0 then 0 else if t ≤ c then t / c ^ 2 else t⁻¹) := by
  let g₁ : ℝ → ℝ := fun t ↦ if t ≤ c then t / c ^ 2 else t⁻¹
  have hg₁ : ContinuousOn g₁ (Ici 0) := by
    rw [(Set.Icc_union_Ici_eq_Ici hc.le).symm]
    refine ContinuousOn.union_of_isClosed
      ((continuousOn_id.div_const (c ^ 2)).congr fun t ht ↦ by simp [g₁, ht.2])
      ((continuousOn_inv₀.mono fun t ht ↦ (lt_of_lt_of_le hc ht).ne').congr fun t ht ↦ ?_)
      isClosed_Icc isClosed_Ici
    by_cases htc : t = c
    · subst htc; simp only [g₁, le_rfl, ↓reduceIte]; field_simp [hc.ne']
    · simp [g₁, not_le.mpr (lt_of_le_of_ne ht (Ne.symm htc))]
  refine continuousOn_univ.mp ?_
  rw [(Set.Iic_union_Ici (a := (0 : ℝ))).symm]
  refine ContinuousOn.union_of_isClosed
    ((continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iic.mp ht) h)
    (hg₁.congr fun t ht ↦ ?_) isClosed_Iic isClosed_Ici
  by_cases ht0 : t = 0
  · subst ht0; simp [g₁, hc.le]
  · simp [g₁, not_le.mpr (lt_of_le_of_ne ht (Ne.symm ht0))]

/-- Continuity of the Moore–Penrose Hermitian pseudoinverse along a continuous family of
positive-semidefinite matrices of constant rank `r`. -/
theorem continuous_hermitianPseudoInverse_of_const_rank {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι ℝ} {r : ℕ}
    (hA : Continuous A) (hA_psd : ∀ x, (A x).PosSemidef) (hA_rank : ∀ x, (A x).rank = r) :
    Continuous (fun x ↦ (A x).hermitianPseudoInverse) := by
  by_cases hr : r = 0
  · have hzero : ∀ x, A x = 0 := fun x ↦ by
      have hH := (hA_psd x).isHermitian
      have hcard : (Finset.univ.filter fun i ↦ hH.eigenvalues i ≠ 0).card = 0 := by
        rw [← isHermitian_rank_eq_card_ne_zero hH, hA_rank x, hr]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      exact hH.eigenvalues_eq_zero_iff.mp (funext fun i ↦ not_not.mp (hcard (Finset.mem_univ i)))
    have heq : (fun x ↦ (A x).hermitianPseudoInverse) = fun _ ↦ 0 :=
      funext fun x ↦ by rw [hzero x, Matrix.hermitianPseudoInverse_zero]
    rw [heq]; exact continuous_const
  · refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    let n := Fintype.card ι
    let P : X → ℝ := fun x ↦ (-1 : ℝ) ^ r * (A x).charpoly.coeff (n - r)
    let T : X → ℝ := fun x ↦ max 1 (A x).trace
    let lb : X → ℝ := fun x ↦ P x / (T x) ^ (r - 1)
    have hT_pos : ∀ x, 0 < T x := fun x ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hlb_cont : Continuous lb :=
      (continuous_const.mul ((continuous_charpoly_coeff (ι := ι) (n - r)).comp hA)).div
        ((continuous_const.max (continuous_sum' Finset.univ fun i _ ↦
          (continuous_apply i).comp ((continuous_apply i).comp hA))).pow (r - 1))
        fun x ↦ (pow_pos (hT_pos x) _).ne'
    have hP_eq : ∀ x, P x =
        ∏ i ∈ Finset.univ.filter (fun i ↦ (hA_psd x).isHermitian.eigenvalues i ≠ 0),
          (hA_psd x).isHermitian.eigenvalues i := fun x ↦ by
      have hH := (hA_psd x).isHermitian
      have hcard : (Finset.univ.filter fun i ↦ hH.eigenvalues i ≠ 0).card = r := by
        rw [← isHermitian_rank_eq_card_ne_zero hH, hA_rank x]
      simpa [P, n, hcard] using signed_charpoly_coeff_eq_prod_nonzero_eigenvalues hH
    have hlb_pos : ∀ x, 0 < lb x := fun x ↦ div_pos (by
      rw [hP_eq x]
      exact Finset.prod_pos fun i hi ↦
        lt_of_le_of_ne ((hA_psd x).eigenvalues_nonneg i) (Ne.symm (Finset.mem_filter.mp hi).2))
      (pow_pos (hT_pos x) _)
    have heig_ge : ∀ x i, (hA_psd x).isHermitian.eigenvalues i ≠ 0 →
        lb x ≤ (hA_psd x).isHermitian.eigenvalues i := fun x i hi ↦ by
      have hH := (hA_psd x).isHermitian
      set S := Finset.univ.filter fun j : ι ↦ hH.eigenvalues j ≠ 0
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hcard : S.card = r := by rw [← isHermitian_rank_eq_card_ne_zero hH, hA_rank x]
      have htr : (A x).trace = ∑ j : ι, hH.eigenvalues j := by
        simpa [RCLike.ofReal_real_eq_id] using hH.trace_eq_sum_eigenvalues
      have hprod_erase : ∏ j ∈ S.erase i, hH.eigenvalues j ≤ (T x) ^ (r - 1) := by
        have h1 := prod_le_pow_card_nonneg (S.erase i) (fun j _ ↦ (hA_psd x).eigenvalues_nonneg j)
          (fun j _ ↦ (Finset.single_le_sum (fun k _ ↦ (hA_psd x).eigenvalues_nonneg k)
            (Finset.mem_univ j)).trans (htr.symm.trans_le (le_max_right 1 (A x).trace)))
        rwa [Finset.card_erase_of_mem hiS, hcard] at h1
      rw [show lb x = P x / (T x) ^ (r - 1) from rfl, div_le_iff₀ (pow_pos (hT_pos x) _),
        hP_eq x, ← Finset.mul_prod_erase S _ hiS]
      exact mul_le_mul_of_nonneg_left hprod_erase ((hA_psd x).eigenvalues_nonneg i)
    let c : ℝ := lb x₀ / 2; have hc_pos : 0 < c := half_pos (hlb_pos x₀)
    let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else if t ≤ c then t / c ^ 2 else t⁻¹
    have hcfc_cont : Continuous (fun x ↦ cfc g (A x)) :=
      (TauCeti.continuousOn_matrix_cfc (continuous_piecewise_inv hc_pos)).comp_continuous hA
        (fun x ↦ (hA_psd x).isHermitian)
    refine hcfc_cont.continuousAt.congr (Filter.EventuallyEq.symm ?_)
    filter_upwards [hlb_cont.continuousAt.eventually
      (Ioi_mem_nhds (half_lt_self (hlb_pos x₀)))] with x hx
    rw [Matrix.hermitianPseudoInverse_def]; refine cfc_congr fun t ht ↦ ?_
    have hH := (hA_psd x).isHermitian
    rw [hH.spectrum_real_eq_range_eigenvalues] at ht; rcases ht with ⟨i, rfl⟩
    by_cases hi : hH.eigenvalues i = 0
    · simp [g, hi]
    · have hgt : c < hH.eigenvalues i := lt_of_lt_of_le hx (heig_ge x i hi)
      simp [g, not_le.mpr (lt_trans hc_pos hgt), not_le.mpr hgt]

end ConstantRankPseudoinverse

/-! ### Section 2: Extended-Real (`EReal`) Crandall–Lions Viscosity Solution Predicates -/

section ERealViscosity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Extended-real Crandall–Lions viscosity **subsolution** of
$\partial_t u + H(t, x, \nabla_x u) = 0$ on $I \times \Omega$, allowing $u$ to take value
`⊤` (`+∞`) outside the reachable set. -/
def IsTimeDepHJERealSubsolutionOn (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → EReal) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ), t₀ ∈ I → x₀ ∈ Ω →
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) → u t₀ x₀ = (φ t₀ x₀ : EReal) →
    (∀ᶠ p : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), u p.1 p.2 ≤ (φ p.1 p.2 : EReal)) →
    deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0

/-- Extended-real Crandall–Lions viscosity **supersolution** of
$\partial_t u + H(t, x, \nabla_x u) = 0$ on $I \times \Omega$. -/
def IsTimeDepHJERealSupersolutionOn (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → EReal) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ), t₀ ∈ I → x₀ ∈ Ω →
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) → u t₀ x₀ = (φ t₀ x₀ : EReal) →
    (∀ᶠ p : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), (φ p.1 p.2 : EReal) ≤ u p.1 p.2) →
    0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀)

/-- Extended-real Crandall–Lions viscosity **solution** of
$\partial_t u + H(t, x, \nabla_x u) = 0$ on $I \times \Omega$. -/
def IsTimeDepHJERealSolutionOn (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → EReal) : Prop :=
  IsTimeDepHJERealSubsolutionOn H I Ω u ∧ IsTimeDepHJERealSupersolutionOn H I Ω u

@[simp]
theorem isTimeDepHJERealSubsolutionOn_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → EReal} :
    IsTimeDepHJERealSubsolutionOn H I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ), t₀ ∈ I → x₀ ∈ Ω →
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) → u t₀ x₀ = (φ t₀ x₀ : EReal) →
        (∀ᶠ p : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), u p.1 p.2 ≤ (φ p.1 p.2 : EReal)) →
        deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0 := by rfl

@[simp]
theorem isTimeDepHJERealSupersolutionOn_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → EReal} :
    IsTimeDepHJERealSupersolutionOn H I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ), t₀ ∈ I → x₀ ∈ Ω →
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) → u t₀ x₀ = (φ t₀ x₀ : EReal) →
        (∀ᶠ p : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), (φ p.1 p.2 : EReal) ≤ u p.1 p.2) →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) := by rfl

@[simp]
theorem isTimeDepHJERealSolutionOn_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → EReal} :
    IsTimeDepHJERealSolutionOn H I Ω u ↔
      IsTimeDepHJERealSubsolutionOn H I Ω u ∧ IsTimeDepHJERealSupersolutionOn H I Ω u := by rfl

/-- For real-valued functions coerced to `EReal`, `IsTimeDepHJERealSolutionOn` coincides with
`IsTimeDepHJSolutionOn`. -/
theorem isTimeDepHJERealSolutionOn_coe_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {f : ℝ → E → ℝ} :
    IsTimeDepHJERealSolutionOn H I Ω (fun t x ↦ (f t x : EReal)) ↔
      IsTimeDepHJSolutionOn H I Ω f := by
  simp only [isTimeDepHJERealSolutionOn_iff, isTimeDepHJERealSubsolutionOn_iff,
    isTimeDepHJERealSupersolutionOn_iff, isTimeDepHJSolutionOn_iff, isTimeDepHJSubsolutionOn_iff,
    isTimeDepHJSupersolutionOn_iff, TauCeti.PDE.touchesEvoFromAboveOn_iff,
    TauCeti.PDE.touchesEvoFromBelowOn_iff, EReal.coe_eq_coe_iff, EReal.coe_le_coe_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun t₀ x₀ φ hφ ⟨ht, hx, he, hl⟩ ↦ h1 t₀ x₀ φ ht hx hφ he hl,
      fun t₀ x₀ φ hφ ⟨ht, hx, he, hl⟩ ↦ h2 t₀ x₀ φ ht hx hφ he hl⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun t₀ x₀ φ ht hx hφ he hl ↦ h1 t₀ x₀ φ hφ ⟨ht, hx, he, hl⟩,
      fun t₀ x₀ φ ht hx hφ he hl ↦ h2 t₀ x₀ φ hφ ⟨ht, hx, he, hl⟩⟩⟩

end ERealViscosity

/-! ### Section 3: Piecewise `C¹` Path Calculus and Shared Viscosity Core -/

section PiecewiseHelpers

private lemma integral_eq_sub_of_piecewise {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {K : ℕ} {τ : Fin (K + 2) → ℝ} (hτ0 : τ 0 = a) (hτL : τ (Fin.last (K + 1)) = b)
    (hτm : Monotone τ) {f : ℝ → F} (hint : IntervalIntegrable f volume a b) {g : ℝ → F}
    (hseg : ∀ k : Fin (K + 1), τ k.castSucc < τ k.succ →
      ∫ s in (τ k.castSucc)..(τ k.succ), f s = g (τ k.succ) - g (τ k.castSucc)) :
    ∫ s in a..b, f s = g b - g a := by
  have hind : ∀ m : ℕ, (hm : m ≤ K + 1) →
      ∫ s in a..(τ ⟨m, Nat.lt_succ_of_le hm⟩), f s = g (τ ⟨m, Nat.lt_succ_of_le hm⟩) - g a := by
    intro m; induction m with
    | zero => intro _; change ∫ s in a..(τ 0), f s = g (τ 0) - g a; simp [hτ0]
    | succ n ih =>
      intro hn; let kn : Fin (K + 1) := ⟨n, hn⟩
      have hs : ∫ s in (τ kn.castSucc)..(τ kn.succ), f s = g (τ kn.succ) - g (τ kn.castSucc) :=
        if hlt : τ kn.castSucc < τ kn.succ then hseg kn hlt
        else by simp [le_antisymm (hτm (Fin.castSucc_le_succ kn)) (not_lt.mp hlt)]
      have h1 : IntervalIntegrable f volume a (τ kn.castSucc) := hint.mono_set (by
        rw [uIcc_of_le (hτ0 ▸ hτm (Fin.zero_le _)), uIcc_of_le (hτ0 ▸ hτL ▸ hτm (Fin.zero_le _))]
        exact Set.Icc_subset_Icc_right (hτL ▸ hτm (Fin.le_last _)))
      have h2 : IntervalIntegrable f volume (τ kn.castSucc) (τ kn.succ) := hint.mono_set (by
        rw [uIcc_of_le (hτm (Fin.castSucc_le_succ kn)),
          uIcc_of_le (hτ0 ▸ hτL ▸ hτm (Fin.zero_le _))]
        exact Set.Icc_subset_Icc (hτ0 ▸ hτm (Fin.zero_le _)) (hτL ▸ hτm (Fin.le_last _)))
      have hih : ∫ s in a..(τ kn.castSucc), f s = g (τ kn.castSucc) - g a :=
        ih (Nat.le_of_succ_le hn)
      change ∫ s in a..(τ kn.succ), f s = g (τ kn.succ) - g a
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hih, hs]; abel
  have hres : ∫ s in a..(τ (Fin.last (K + 1))), f s = g (τ (Fin.last (K + 1))) - g a :=
    hind (K + 1) le_rfl
  rwa [hτL] at hres

private lemma intervalIntegrable_of_piecewise_continuousOn
    {ι F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ ι}
    {K : ℕ} {τ : Fin (K + 2) → ℝ} (hτ0 : τ 0 = a) (hτL : τ (Fin.last (K + 1)) = b)
    (hτm : Monotone τ) {G : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}
    (hG : ∀ k : Fin (K + 1), τ k.castSucc < τ k.succ →
      ContinuousOn (fun s ↦ G s (γ s) (fderivWithin ℝ γ (Icc (τ k.castSucc) (τ k.succ)) s 1))
        (Icc (τ k.castSucc) (τ k.succ))) :
    IntervalIntegrable (fun s ↦ G s (γ s) (deriv γ s)) volume a b := by
  have hind : ∀ m : ℕ, (hm : m ≤ K + 1) →
      IntervalIntegrable (fun s ↦ G s (γ s) (deriv γ s))
        volume a (τ ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m; induction m with
    | zero => intro _; change IntervalIntegrable _ volume a (τ 0); rw [hτ0]
    | succ n ih =>
      intro hn; let kn : Fin (K + 1) := ⟨n, hn⟩
      refine IntervalIntegrable.trans (ih (Nat.le_of_succ_le hn)) ?_
      change IntervalIntegrable _ volume (τ kn.castSucc) (τ kn.succ)
      by_cases hlt : τ kn.castSucc < τ kn.succ
      · refine ((hG kn hlt).intervalIntegrable_of_Icc hlt.le).congr_ae ?_
        rw [uIoc_of_le hlt.le]
        have hnull : ({τ kn.succ} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact measure_singleton _
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hnull] with s hs hne
        have hIoo : s ∈ Ioo (τ kn.castSucc) (τ kn.succ) :=
          ⟨hs.1, lt_of_le_of_ne hs.2 (by simpa using hne)⟩
        have hdeq : fderivWithin ℝ γ (Icc (τ kn.castSucc) (τ kn.succ)) s 1 = deriv γ s := by
          rw [deriv, fderivWithin_of_mem_nhds (Icc_mem_nhds hIoo.1 hIoo.2)]
        rw [hdeq]
      · rw [le_antisymm (hτm (Fin.castSucc_le_succ kn)) (not_lt.mp hlt)]
  have hres : IntervalIntegrable (fun s ↦ G s (γ s) (deriv γ s)) volume a (τ (Fin.last (K + 1))) :=
    hind (K + 1) le_rfl
  rwa [hτL] at hres

private lemma piece_fderivWithin_contOn {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ ι} (hcd : ContDiffOn ℝ 1 γ (Icc a b)) :
    ContinuousOn (fun s ↦ fderivWithin ℝ γ (Icc a b) s 1) (Icc a b) :=
  (hcd.continuousOn_fderivWithin (uniqueDiffOn_Icc hab) le_rfl).clm_apply
    (continuousOn_const (c := (1 : ℝ)))

private lemma piece_hasDerivAt {ι : Type*} [Fintype ι] {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ ι}
    (hcd : ContDiffOn ℝ 1 γ (Icc a b)) {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt γ (fderivWithin ℝ γ (Icc a b) s 1) s := by
  have hnhds : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hda := ((hcd s ⟨hs.1.le, hs.2.le⟩).differentiableWithinAt one_ne_zero).differentiableAt hnhds
  exact (by rw [deriv, fderivWithin_of_mem_nhds hnhds] : fderivWithin ℝ γ (Icc a b) s 1 =
    deriv γ s) ▸ hda.hasDerivAt

private lemma piecewise_integral_deriv_eq_sub {ι : Type*} [Fintype ι]
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ ι} {K : ℕ} {τ : Fin (K + 2) → ℝ}
    (hτ0 : τ 0 = a) (hτL : τ (Fin.last (K + 1)) = b) (hτm : Monotone τ)
    (hcd : ∀ k : Fin (K + 1), τ k.castSucc < τ k.succ →
      ContDiffOn ℝ 1 γ (Icc (τ k.castSucc) (τ k.succ))) :
    IntervalIntegrable (deriv γ) volume a b ∧ ∫ s in a..b, deriv γ s = γ b - γ a := by
  have hint : IntervalIntegrable (deriv γ) volume a b :=
    intervalIntegrable_of_piecewise_continuousOn hτ0 hτL hτm (G := fun _ _ w ↦ w)
      fun k hk ↦ piece_fderivWithin_contOn hk (hcd k hk)
  refine ⟨hint, integral_eq_sub_of_piecewise hτ0 hτL hτm hint fun k hlt ↦ ?_⟩
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le (hcd k hlt).continuousOn
    (fun s hs ↦ piece_hasDerivAt (hcd k hlt) hs)
    ((piece_fderivWithin_contOn hlt (hcd k hlt)).intervalIntegrable_of_Icc hlt.le)]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hlt.le]
  have hnull : ({τ k.succ} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton _
  filter_upwards [hnull] with s hne hs
  exact (piece_hasDerivAt (hcd k hlt) ⟨hs.1, lt_of_le_of_ne hs.2 (by simpa using hne)⟩).deriv

private lemma piecewise_ae_mem_open_piece
    {a b : ℝ} {K : ℕ} {τ : Fin (K + 2) → ℝ} (hτ0 : τ 0 = a) (hτL : τ (Fin.last (K + 1)) = b) :
    ∀ᵐ s ∂volume.restrict (Icc a b),
      ∃ k : Fin (K + 1), τ k.castSucc < τ k.succ ∧ s ∈ Ioo (τ k.castSucc) (τ k.succ) := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hnull : (Set.range τ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact (Set.finite_range τ).measure_zero volume
  filter_upwards [hnull] with s hs_nrange hs_icc
  have hs_ne : ∀ i : Fin (K + 2), τ i ≠ s := fun i hi ↦ hs_nrange ⟨i, hi⟩
  have h0_lt : τ 0 < s := lt_of_le_of_ne (hτ0.symm ▸ hs_icc.1) (hs_ne 0)
  have hs_lt_L : s < τ (Fin.last (K + 1)) := lt_of_le_of_ne (hτL.symm ▸ hs_icc.2) (hs_ne _).symm
  let S : Finset (Fin (K + 2)) := Finset.univ.filter fun i ↦ τ i < s
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0_lt⟩⟩
  let i₀ : Fin (K + 2) := S.max' hS_ne
  have hi₀_lt : τ i₀ < s := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hi₀_ne_last : i₀ ≠ Fin.last (K + 1) := fun h ↦ by rw [h] at hi₀_lt; linarith
  let k : Fin (K + 1) := ⟨i₀, lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.2)
    (fun h ↦ hi₀_ne_last (Fin.ext h))⟩
  have hk_cast : k.castSucc = i₀ := Fin.ext rfl
  have hk_succ_gt : s < τ k.succ := by
    by_contra hle
    have hle_max : (i₀ : ℕ) + 1 ≤ (i₀ : ℕ) := Finset.le_max' S k.succ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hle) (hs_ne k.succ)⟩)
    omega
  exact ⟨k, hk_cast ▸ hi₀_lt.trans hk_succ_gt, hk_cast ▸ hi₀_lt, hk_succ_gt⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isPiecewiseAdmissiblePathOn_of_single_piece
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {y₀ y : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hcd : ContDiffOn ℝ 1 γ (Icc t₁ t₂)) (hy₀ : γ t₁ = y₀) (hy : γ t₂ = y)
    (hadm : ∀ s ∈ Ioo t₁ t₂, deriv γ s - v s (γ s) ∈ LinearMap.range (A s (γ s)).toEuclideanLin) :
    IsPiecewiseAdmissiblePathOn v A t₁ t₂ y₀ y γ := by
  rw [isPiecewiseAdmissiblePathOn_iff]
  refine ⟨ht, hcd.continuousOn, hy₀, hy, 0, ![t₁, t₂], rfl, rfl, ?_, fun k hk ↦ ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases k; exact ⟨hcd, hadm⟩

private lemma isPiecewiseAdmissiblePathOn_restrict
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {t₁ t₂ a b : ℝ} (ha : t₁ ≤ a) (hab : a ≤ b) (hb : b ≤ t₂)
    {y₀ y : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ : IsPiecewiseAdmissiblePathOn v A t₁ t₂ y₀ y γ) :
    IsPiecewiseAdmissiblePathOn v A a b (γ a) (γ b) γ := by
  rw [isPiecewiseAdmissiblePathOn_iff] at hγ ⊢
  rcases hγ with ⟨_, hcont, _, _, K, τ, hτ0, hτL, hτm, hp⟩
  let τ' : Fin (K + 2) → ℝ := fun i ↦ min (max (τ i) a) b
  refine ⟨hab, hcont.mono (Set.Icc_subset_Icc ha hb), rfl, rfl, K, τ',
    by simp [τ', hτ0, max_eq_right ha, min_eq_left hab],
    by simp [τ', hτL, max_eq_left (hab.trans hb), min_eq_right hb],
    fun i j hij ↦ min_le_min (max_le_max (hτm hij) le_rfl) le_rfl, fun k hk ↦ ?_⟩
  have hlt1 : τ k.castSucc < b := by
    by_contra hge
    have hge2 : b ≤ τ k.succ := (not_lt.mp hge).trans (hτm (Fin.castSucc_le_succ k))
    have h1 : τ' k.castSucc = b := by
      simp [τ', max_eq_left (hab.trans (not_lt.mp hge)), min_eq_right (not_lt.mp hge)]
    have h2 : τ' k.succ = b := by simp [τ', max_eq_left (hab.trans hge2), min_eq_right hge2]
    linarith
  have hlt2 : a < τ k.succ := by
    by_contra hge
    have hge2 : τ k.castSucc ≤ a := (hτm (Fin.castSucc_le_succ k)).trans (not_lt.mp hge)
    have h1 : τ' k.succ = a := by simp [τ', max_eq_right (not_lt.mp hge), min_eq_left hab]
    have h2 : τ' k.castSucc = a := by simp [τ', max_eq_right hge2, min_eq_left hab]
    linarith
  have hleft : τ k.castSucc ≤ τ' k.castSucc := le_min (le_max_left _ _) hlt1.le
  have hright : τ' k.succ ≤ τ k.succ := (min_le_left _ _).trans (max_le le_rfl hlt2.le)
  have hlt : τ k.castSucc < τ k.succ := lt_of_le_of_lt hleft (lt_of_lt_of_le hk hright)
  exact ⟨(hp k hlt).1.mono (Set.Icc_subset_Icc hleft hright),
    fun s hs ↦ (hp k hlt).2 s (Set.Ioo_subset_Ioo hleft hright hs)⟩

private lemma intervalIntegrable_vc_piecewise
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    {a b : ℝ} {y₀ y : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ : IsPiecewiseAdmissiblePathOn v A a b y₀ y γ) :
    IntervalIntegrable (fun s ↦ velocityConstraintDensity H₀ v A s (γ s) (deriv γ s))
      volume a b := by
  rcases isPiecewiseAdmissiblePathOn_iff.mp hγ with ⟨_, hcont, _, _, K, τ, hτ0, hτL, hτm, hp⟩
  exact intervalIntegrable_of_piecewise_continuousOn hτ0 hτL hτm
    (G := fun s z w ↦ velocityConstraintDensity H₀ v A s z w) fun k hk ↦
      (velocityConstraintDensity_continuous hH₀ hv hAinv).comp_continuousOn
        ((continuousOn_id.prodMk (hcont.mono (Set.Icc_subset_Icc
          (hτ0 ▸ hτm (Fin.zero_le _)) (hτL ▸ hτm (Fin.le_last _))))).prodMk
          (piece_fderivWithin_contOn hk (hp k hk).1))

private lemma piecewise_pathAction_split
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    {t₁ t₂ t₃ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃)
    {y₀ y : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ : IsPiecewiseAdmissiblePathOn v A t₁ t₃ y₀ y γ) :
    pathAction H₀ v A t₁ t₃ γ = pathAction H₀ v A t₁ t₂ γ + pathAction H₀ v A t₂ t₃ γ := by
  have hint := intervalIntegrable_vc_piecewise hH₀ hv hAinv hγ
  rw [pathAction_def, pathAction_def, pathAction_def]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by rw [uIcc_of_le ht₁₂, uIcc_of_le (ht₁₂.trans ht₂₃)]
                       exact Set.Icc_subset_Icc_right ht₂₃))
    (hint.mono_set (by rw [uIcc_of_le ht₂₃, uIcc_of_le (ht₁₂.trans ht₂₃)]
                       exact Set.Icc_subset_Icc_left ht₁₂))).symm

private lemma exists_local_char_ode
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hA : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ ι ↦ A p.1 p.2 i j))
    (t₀ : ℝ) (x₀ p₀ : EuclideanSpace ℝ ι) :
    ∃ (δ : ℝ) (γ : ℝ → EuclideanSpace ℝ ι),
      0 < δ ∧ γ t₀ = x₀ ∧ ContDiffOn ℝ 1 γ (Icc (t₀ - δ) (t₀ + δ)) ∧
      ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt γ (charVelocity v A s (γ s) p₀) s := by
  let F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun s z ↦ charVelocity v A s z p₀
  have hF_cd : ContDiff ℝ 1 (Function.uncurry F) := by
    have hA_p : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ ι ↦ (A q.1 q.2).toEuclideanLin p₀) := by
      have hcoord : ∀ i : ι, ContDiff ℝ 1
          (fun q : ℝ × EuclideanSpace ℝ ι ↦ ((A q.1 q.2).toEuclideanLin p₀) i) := fun i ↦ by
        have heq : (fun q : ℝ × EuclideanSpace ℝ ι ↦ ((A q.1 q.2).toEuclideanLin p₀) i) =
            fun q ↦ ∑ j : ι, A q.1 q.2 i j * p₀ j := funext fun q ↦ by
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [heq]; exact ContDiff.sum fun j _ ↦ (hA i j).mul contDiff_const
      have heq : (fun q : ℝ × EuclideanSpace ℝ ι ↦ (A q.1 q.2).toEuclideanLin p₀) =
          (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearEquiv ∘
            fun q i ↦ ((A q.1 q.2).toEuclideanLin p₀) i := by ext q i; simp
      rw [heq]
      exact (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr hcoord)
    have heqF : Function.uncurry F =
        fun q ↦ Function.uncurry v q + (A q.1 q.2).toEuclideanLin p₀ :=
      funext fun q ↦ by simp [F, charVelocity_apply, Function.uncurry]
    rw [heqF]; exact hv.add hA_p
  have hK_compact : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ closedBall x₀ 1) :=
    isCompact_Icc.prod (isCompact_closedBall x₀ 1)
  obtain ⟨L0, hL0⟩ := hK_compact.exists_bound_of_continuousOn hF_cd.continuous.continuousOn
  obtain ⟨M0, hM0⟩ := hK_compact.exists_bound_of_continuousOn
    (hF_cd.continuous_fderiv one_ne_zero).continuousOn
  let L : ℝ≥0 := ⟨max L0 0, le_max_right _ _⟩
  let M : ℝ≥0 := ⟨max M0 0, le_max_right _ _⟩
  let δ : ℝ := min 1 (1 / (2 * ((L : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hLδ : (L : ℝ) * max (t₀ + δ - t₀) (t₀ - (t₀ - δ)) ≤
      ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by
    rw [show max (t₀ + δ - t₀) (t₀ - (t₀ - δ)) = δ by simp]
    have h2 : (L : ℝ) * δ ≤ (L : ℝ) / (2 * ((L : ℝ) + 1)) := by
      rw [show (L : ℝ) / (2 * ((L : ℝ) + 1)) = (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) by ring]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) L.coe_nonneg
    have h3 : (L : ℝ) / (2 * ((L : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [L.coe_nonneg]
    simpa using h2.trans h3
  have ht₀_mem : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof F (tmin := t₀ - δ) (tmax := t₀ + δ) ⟨t₀, ht₀_mem⟩ x₀ 1 0 L M := by
    refine ⟨?_, fun _ _ ↦ (hF_cd.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn,
      fun t ht x hx ↦ (hL0 (t, x) ⟨⟨by linarith [ht.1, hδ_le1], by linarith [ht.2, hδ_le1]⟩,
        hx⟩).trans (le_max_left L0 0), hLδ⟩
    intro t ht
    have ht1 : t ∈ Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith [ht.1, hδ_le1], by linarith [ht.2, hδ_le1]⟩
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun z _ ↦
      (hF_cd.differentiable one_ne_zero).differentiableAt.comp z
        ((differentiableAt_const t).prodMk differentiableAt_id)) (fun z hz ↦ ?_)
      (convex_closedBall x₀ 1)
    have hd : HasFDerivAt (F t) ((fderiv ℝ (Function.uncurry F) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι))) z :=
      ((hF_cd.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp z
        ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z))).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl)
    rw [hd.fderiv]
    change ‖(fderiv ℝ (Function.uncurry F) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι))‖ ≤ (M : ℝ)
    calc _ ≤ ‖fderiv ℝ (Function.uncurry F) (t, z)‖ *
            ‖ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (Function.uncurry F) (t, z)‖ * 1 := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp) (norm_nonneg _)
      _ = ‖fderiv ℝ (Function.uncurry F) (t, z)‖ := mul_one _
      _ ≤ (M : ℝ) := (hM0 (t, z) ⟨ht1, hz⟩).trans (le_max_left M0 0)
  obtain ⟨α, hfix⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
  let γ : ℝ → EuclideanSpace ℝ ι := α.compProj
  have hγ_t₀ : γ t₀ = x₀ := by
    change α.compProj t₀ = x₀; rw [ODE.FunSpace.compProj_of_mem ht₀_mem]; exact α.apply_of_zero
  have hγ_ball : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ), γ s ∈ closedBall x₀ (1 : ℝ) := fun s _ ↦ by
    simpa only [NNReal.coe_one] using α.compProj_mem_closedBall (a := (1 : ℝ≥0)) hLδ (t := s)
  have hγ_pic : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ), γ s = ODE.picard F t₀ x₀ γ s := fun s hs ↦ by
    have hf := (ODE.FunSpace.isFixedPt_next_iff hPL (mem_closedBall_self le_rfl)).mp hfix ⟨s, hs⟩
    change α.compProj s = ODE.picard F t₀ x₀ α.compProj s
    rwa [ODE.FunSpace.compProj_of_mem hs]
  have hγ_hdw : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivWithinAt γ (F s (γ s)) (Icc (t₀ - δ) (t₀ + δ)) s := fun s hs ↦
    (ODE.hasDerivWithinAt_picard_Icc ht₀_mem hF_cd.continuous.continuousOn
      α.continuous_compProj.continuousOn hγ_ball x₀ hs).congr hγ_pic (hγ_pic s hs)
  exact ⟨δ, γ, hδ_pos, hγ_t₀,
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := 1) hF_cd.contDiffOn hγ_hdw hγ_ball,
    fun s hs ↦ (hγ_hdw s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

private lemma stay_in_closedBall_of_near_inf_piecewise
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    (hA_psd : ∀ s z, (A s z).PosSemidef) {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H)
    {t₀ r₀ B_v c_max h : ℝ} (hr₀_pos : 0 < r₀) (hBv_nn : 0 ≤ B_v) (hc_max_pos : 0 < c_max)
    (hh_pos : 0 < h) (hh_le1 : h ≤ 1) (hth_pos : 0 < t₀ - h) (hh_le_Bv : h * B_v ≤ r₀ / 2)
    {y₀ x₀ : EuclideanSpace ℝ ι}
    (hBv : ∀ p ∈ Icc (t₀ - h) t₀ ×ˢ closedBall x₀ r₀, ‖v p.1 p.2‖ ≤ B_v)
    (hAc : ∀ p ∈ Icc (t₀ - h) t₀ ×ˢ closedBall x₀ r₀, ∀ w : EuclideanSpace ℝ ι,
      ⟪w, (A p.1 p.2).toEuclideanLin w⟫_ℝ ≤ c_max * ‖w‖ ^ 2)
    {γ : ℝ → EuclideanSpace ℝ ι} (hγ : IsPiecewiseAdmissiblePathOn v A 0 t₀ y₀ x₀ γ)
    (hact_bound : pathAction H₀ v A 0 t₀ γ < r₀ ^ 2 / (8 * c_max * h) - (t₀ + 1) * max B_H 0) :
    ∀ s ∈ Icc (t₀ - h) t₀, γ s ∈ closedBall x₀ r₀ := by
  rcases isPiecewiseAdmissiblePathOn_iff.mp hγ with ⟨_, hcont, hy₀, hy_end, _, _, _, _, _, _⟩
  by_contra hnot; push Not at hnot
  obtain ⟨s₁, hs₁, hs₁_out⟩ := hnot
  rw [mem_closedBall, dist_eq_norm, not_le] at hs₁_out
  let S_exit : Set ℝ := {s ∈ Icc (t₀ - h) t₀ | r₀ ≤ ‖γ s - x₀‖}
  have hS_closed : IsClosed S_exit :=
    ((hcont.mono (Set.Icc_subset_Icc_left hth_pos.le)).sub continuousOn_const).norm
      |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddAbove S_exit := ⟨t₀, fun s hs ↦ hs.1.2⟩
  let sStar : ℝ := sSup S_exit
  have hsStar_mem : sStar ∈ S_exit := hS_closed.csSup_mem ⟨s₁, hs₁, hs₁_out.le⟩ hS_bdd
  have hsStar_lt : sStar < t₀ := lt_of_le_of_ne hsStar_mem.1.2 fun heq_t ↦ by
    have h0 := hsStar_mem.2; rw [heq_t, hy_end, sub_self, norm_zero] at h0; linarith
  have hsStar_ge0 : 0 ≤ sStar := hth_pos.le.trans hsStar_mem.1.1
  have hsStar_in : ∀ s ∈ Icc sStar t₀, γ s ∈ closedBall x₀ r₀ := fun s hs ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have hgt_in : ∀ r ∈ Ioc sStar t₀, ‖γ r - x₀‖ ≤ r₀ := fun r hr ↦ by
      by_contra hgt; push Not at hgt
      exact not_le_of_gt hr.1 (le_csSup hS_bdd ⟨⟨hsStar_mem.1.1.trans hr.1.le, hr.2⟩, hgt.le⟩)
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · have hsub : ContinuousOn (fun r ↦ ‖γ r - x₀‖) (Icc sStar t₀) :=
        ((hcont.mono (Set.Icc_subset_Icc_left hsStar_ge0)).sub continuousOn_const).norm
      have := left_nhdsWithin_Ioo_neBot hsStar_lt
      have hlim : Tendsto (fun r ↦ ‖γ r - x₀‖) (𝓝[Ioo sStar t₀] sStar) (𝓝 ‖γ sStar - x₀‖) :=
        (hsub sStar ⟨le_rfl, hsStar_lt.le⟩).mono_left
          (nhdsWithin_mono sStar fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
      exact le_of_tendsto hlim
        (by filter_upwards [self_mem_nhdsWithin] with r hr; exact hgt_in r ⟨hr.1, hr.2.le⟩)
    · exact hgt_in s ⟨hlt, hs.2⟩
  have hγ_seg := isPiecewiseAdmissiblePathOn_restrict hsStar_ge0 hsStar_lt.le le_rfl hγ
  rcases isPiecewiseAdmissiblePathOn_iff.mp hγ_seg with
    ⟨_, hcont_s, _, _, Ks, τs, hτs0, hτsL, hτsm, hps⟩
  have hcd_s : ∀ k : Fin (Ks + 1), τs k.castSucc < τs k.succ →
      ContDiffOn ℝ 1 γ (Icc (τs k.castSucc) (τs k.succ)) := fun k hk ↦ (hps k hk).1
  obtain ⟨hd_int, hftc⟩ := piecewise_integral_deriv_eq_sub hτs0 hτsL hτsm hcd_s
  have hr_norm : r₀ ≤ ‖∫ s in sStar..t₀, deriv γ s‖ := by
    rw [hftc, hy_end, norm_sub_rev]; exact hsStar_mem.2
  have hK_seg : ∀ s ∈ Icc sStar t₀, (s, γ s) ∈ Icc (t₀ - h) t₀ ×ˢ closedBall x₀ r₀ :=
    fun s hs ↦ ⟨⟨hsStar_mem.1.1.trans hs.1, hs.2⟩, hsStar_in s hs⟩
  have hv_int : IntervalIntegrable (fun s ↦ v s (γ s)) volume sStar t₀ :=
    (hv.comp_continuousOn (continuousOn_id.prodMk hcont_s)).intervalIntegrable_of_Icc hsStar_lt.le
  have hnm_int : IntervalIntegrable (fun s ↦ ‖deriv γ s - v s (γ s)‖) volume sStar t₀ :=
    (hd_int.sub hv_int).norm
  have hnm2_int : IntervalIntegrable (fun s ↦ ‖deriv γ s - v s (γ s)‖ ^ 2) volume sStar t₀ :=
    intervalIntegrable_of_piecewise_continuousOn hτs0 hτsL hτsm
      (G := fun s z w ↦ ‖w - v s z‖ ^ 2) fun k hk ↦
        (((piece_fderivWithin_contOn hk (hcd_s k hk)).sub
          (hv.comp_continuousOn (continuousOn_id.prodMk (hcont_s.mono
            (Set.Icc_subset_Icc (hτs0 ▸ hτsm (Fin.zero_le _))
              (hτsL ▸ hτsm (Fin.le_last _))))))).norm).pow 2
  have htri : r₀ ≤ (∫ s in sStar..t₀, ‖deriv γ s - v s (γ s)‖) + (t₀ - sStar) * B_v := by
    have h1 : ‖∫ s in sStar..t₀, deriv γ s‖ ≤ ∫ s in sStar..t₀, ‖deriv γ s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hsStar_lt.le
    have h2 : ∫ s in sStar..t₀, ‖deriv γ s‖ ≤
        ∫ s in sStar..t₀, (‖deriv γ s - v s (γ s)‖ + ‖v s (γ s)‖) :=
      intervalIntegral.integral_mono_on hsStar_lt.le hd_int.norm (hnm_int.add hv_int.norm)
        fun s _ ↦ (by congr 1; abel : ‖deriv γ s‖ = _).trans_le (norm_add_le _ _)
    have h3 : ∫ s in sStar..t₀, ‖v s (γ s)‖ ≤ (t₀ - sStar) * B_v := by
      have hc : (t₀ - sStar) * B_v = ∫ _ in sStar..t₀, B_v := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hc]
      exact intervalIntegral.integral_mono_on hsStar_lt.le hv_int.norm intervalIntegrable_const
        fun s hs ↦ hBv (s, γ s) (hK_seg s hs)
    rw [intervalIntegral.integral_add hnm_int hv_int.norm] at h2; linarith [hr_norm, h1, h2, h3]
  have hdt_le : t₀ - sStar ≤ h := by linarith [hsStar_mem.1.1]
  have hhalf : r₀ / 2 ≤ ∫ s in sStar..t₀, ‖deriv γ s - v s (γ s)‖ := by
    linarith [htri, mul_le_mul_of_nonneg_right hdt_le hBv_nn, hh_le_Bv]
  have hcs := sq_integral_le_mul_integral_sq hsStar_lt.le hnm_int hnm2_int
  have hint_vc_seg := intervalIntegrable_vc_piecewise hH₀ hv hAinv hγ_seg
  have hquad_le : ∫ s in sStar..t₀, ‖deriv γ s - v s (γ s)‖ ^ 2 ≤
      2 * c_max * (pathAction H₀ v A sStar t₀ γ + h * max B_H 0) := by
    have hae_le : ∀ᵐ s ∂volume.restrict (Icc sStar t₀), ‖deriv γ s - v s (γ s)‖ ^ 2 ≤
        2 * c_max * (velocityConstraintDensity H₀ v A s (γ s) (deriv γ s) + max B_H 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        piecewise_ae_mem_open_piece hτs0 hτsL] with s hs ⟨k, hlk, hsoo⟩
      have hig := inner_hermitianPseudoInverse_range_ge (hA_psd s (γ s))
        (hAc (s, γ s) (hK_seg s hs)) ((hps k hlk).2 s hsoo)
      have hmul : ‖deriv γ s - v s (γ s)‖ ^ 2 ≤
          c_max * ⟪deriv γ s - v s (γ s),
            (A s (γ s)).hermitianPseudoInverse.toEuclideanLin (deriv γ s - v s (γ s))⟫_ℝ := by
        have := mul_le_mul_of_nonneg_left hig hc_max_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc_max_pos.ne', one_mul] at this
      nlinarith [hc_max_pos, velocityConstraintDensity_apply H₀ v A s (γ s) (deriv γ s),
        (hH₀_ub s (γ s)).trans (le_max_left B_H 0), hmul]
    rw [pathAction_def]
    calc ∫ s in sStar..t₀, ‖deriv γ s - v s (γ s)‖ ^ 2
        ≤ ∫ s in sStar..t₀, 2 * c_max *
            (velocityConstraintDensity H₀ v A s (γ s) (deriv γ s) + max B_H 0) :=
          intervalIntegral.integral_mono_ae_restrict hsStar_lt.le hnm2_int
            ((hint_vc_seg.add intervalIntegrable_const).const_mul _) hae_le
      _ = 2 * c_max * ((∫ s in sStar..t₀, velocityConstraintDensity H₀ v A s (γ s) (deriv γ s)) +
            (t₀ - sStar) * max B_H 0) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_vc_seg
            intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 * c_max * ((∫ s in sStar..t₀, velocityConstraintDensity H₀ v A s (γ s) (deriv γ s)) +
            h * max B_H 0) := by
          nlinarith [hc_max_pos, mul_le_mul_of_nonneg_right hdt_le (le_max_right B_H 0)]
  have hsq : (r₀ / 2) ^ 2 ≤ 2 * c_max * h * (pathAction H₀ v A sStar t₀ γ + h * max B_H 0) := by
    nlinarith [pow_le_pow_left₀ (by positivity) hhalf 2, hcs, mul_le_mul hdt_le hquad_le
      (intervalIntegral.integral_nonneg hsStar_lt.le fun _ _ ↦ sq_nonneg _) hh_pos.le]
  have hact_seg : r₀ ^ 2 / (8 * c_max * h) - h * max B_H 0 ≤ pathAction H₀ v A sStar t₀ γ := by
    have hdiv : r₀ ^ 2 / (8 * c_max * h) ≤ pathAction H₀ v A sStar t₀ γ + h * max B_H 0 := by
      rw [div_le_iff₀ (by positivity)]
      calc r₀ ^ 2 = 4 * (r₀ / 2) ^ 2 := by ring
        _ ≤ 4 * (2 * c_max * h * (pathAction H₀ v A sStar t₀ γ + h * max B_H 0)) :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (pathAction H₀ v A sStar t₀ γ + h * max B_H 0) * (8 * c_max * h) := by ring
    linarith
  have hact_left : -t₀ * max B_H 0 ≤ pathAction H₀ v A 0 sStar γ := by
    have hge := intervalPiecewiseTwoPointAction_ge_of_upper_bound hH₀ hv hAinv hA_psd
      hH₀_ub hsStar_ge0 y₀ (γ sStar)
    have hle_s : intervalPiecewiseTwoPointAction H₀ v A 0 sStar y₀ (γ sStar) ≤
        (pathAction H₀ v A 0 sStar γ : EReal) := by
      rw [intervalPiecewiseTwoPointAction_def]
      exact sInf_le ⟨γ,
        hy₀ ▸ isPiecewiseAdmissiblePathOn_restrict le_rfl hsStar_ge0 hsStar_lt.le hγ,
        rfl⟩
    nlinarith [hsStar_lt.le, le_max_right B_H 0, EReal.coe_le_coe_iff.mp (hge.trans hle_s)]
  have hadd_act := piecewise_pathAction_split hH₀ hv hAinv hsStar_ge0 hsStar_lt.le hγ
  have h1 : (t₀ + h) * max B_H 0 ≤ (t₀ + 1) * max B_H 0 :=
    mul_le_mul_of_nonneg_right (by linarith) (le_max_right B_H 0)
  linarith [hact_bound, hadd_act, hact_left, hact_seg, h1]

private lemma supersolution_segment_bound
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    (hA_psd : ∀ s z, (A s z).PosSemidef)
    {φ : ℝ → EuclideanSpace ℝ ι → ℝ} {t₀ h C : ℝ} (hh_pos : 0 < h)
    {y₁ x₀ : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ_seg : IsPiecewiseAdmissiblePathOn v A (t₀ - h) t₀ y₁ x₀ γ)
    (hball_seg : ∀ s ∈ Icc (t₀ - h) t₀,
      ContDiffAt ℝ 1 (Function.uncurry φ) (s, γ s) ∧
      (∀ w, fderiv ℝ (Function.uncurry φ) (s, γ s) (1, w) =
        deriv (fun τ ↦ φ τ (γ s)) s + ⟪w, gradient (φ s) (γ s)⟫_ℝ) ∧
      deriv (fun τ ↦ φ τ (γ s)) s +
        quadContactPotential H₀ v A s (γ s) (gradient (φ s) (γ s)) < C) :
    φ t₀ x₀ - φ (t₀ - h) y₁ ≤ h * C + pathAction H₀ v A (t₀ - h) t₀ γ := by
  have hint_vc := intervalIntegrable_vc_piecewise hH₀ hv hAinv hγ_seg
  rcases isPiecewiseAdmissiblePathOn_iff.mp hγ_seg with
    ⟨_, hcont, hy1, hy2, K, τ, hτ0, hτL, hτm, hp⟩
  let gφ : ℝ → ℝ := fun s ↦ fderiv ℝ (Function.uncurry φ) (s, γ s) (1, deriv γ s)
  have hsub_k : ∀ k : Fin (K + 1), Icc (τ k.castSucc) (τ k.succ) ⊆ Icc (t₀ - h) t₀ := fun k ↦
    Set.Icc_subset_Icc (hτ0 ▸ hτm (Fin.zero_le _)) (hτL ▸ hτm (Fin.le_last _))
  have hfd_k : ∀ k : Fin (K + 1), ContinuousOn (fun s ↦ fderiv ℝ (Function.uncurry φ) (s, γ s))
      (Icc (τ k.castSucc) (τ k.succ)) := fun k s hs ↦
    ((hball_seg s (hsub_k k hs)).1.continuousAt_fderiv one_ne_zero).comp_continuousWithinAt
      (f := fun s ↦ (s, γ s)) ((continuousOn_id.prodMk (hcont.mono (hsub_k k))) s hs)
  have hgφ_int : IntervalIntegrable gφ volume (t₀ - h) t₀ :=
    intervalIntegrable_of_piecewise_continuousOn hτ0 hτL hτm
      (G := fun s z w ↦ fderiv ℝ (Function.uncurry φ) (s, z) (1, w)) fun k hk ↦
        (hfd_k k).clm_apply (continuousOn_const.prodMk (piece_fderivWithin_contOn hk (hp k hk).1))
  have hftc : ∫ s in (t₀ - h)..t₀, gφ s = φ t₀ x₀ - φ (t₀ - h) y₁ := by
    have hres := integral_eq_sub_of_piecewise hτ0 hτL hτm hgφ_int (g := fun s ↦ φ s (γ s))
      fun k hlt ↦ by
        have hφγ_cont : ContinuousOn (fun s ↦ φ s (γ s)) (Icc (τ k.castSucc) (τ k.succ)) :=
          fun s hs ↦ ((hball_seg s (hsub_k k hs)).1.continuousAt).comp_continuousWithinAt
            (f := fun s ↦ (s, γ s)) ((continuousOn_id.prodMk (hcont.mono (hsub_k k))) s hs)
        have hφγ_der : ∀ s ∈ Ioo (τ k.castSucc) (τ k.succ),
            HasDerivAt (fun r ↦ φ r (γ r))
              (fderiv ℝ (Function.uncurry φ) (s, γ s)
                (1, fderivWithin ℝ γ (Icc (τ k.castSucc) (τ k.succ)) s 1)) s := fun s hs ↦ by
          have hf : HasFDerivAt (Function.uncurry φ)
              (fderiv ℝ (Function.uncurry φ) (id s, γ s)) (id s, γ s) :=
            ((hball_seg s (hsub_k k ⟨hs.1.le, hs.2.le⟩)).1.differentiableAt one_ne_zero).hasFDerivAt
          simpa [Function.comp_def] using
            hf.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (piece_hasDerivAt (hp k hlt).1 hs))
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hφγ_cont hφγ_der
          (((hfd_k k).clm_apply (continuousOn_const.prodMk
            (piece_fderivWithin_contOn hlt (hp k hlt).1))).intervalIntegrable_of_Icc hlt.le)]
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hlt.le]
        have hnull : ({τ k.succ} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact measure_singleton _
        filter_upwards [hnull] with s hne hs
        dsimp only [gφ]
        rw [(piece_hasDerivAt (hp k hlt).1 ⟨hs.1, lt_of_le_of_ne hs.2 (by simpa using hne)⟩).deriv]
    simpa only [hy1, hy2] using hres
  have hae_le : ∀ᵐ s ∂volume.restrict (Icc (t₀ - h) t₀),
      gφ s ≤ C + velocityConstraintDensity H₀ v A s (γ s) (deriv γ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      piecewise_ae_mem_open_piece hτ0 hτL] with s hs ⟨k, hlk, hsoo⟩
    have hb := hball_seg s hs
    have hleg := velocityConstraintDensity_legendre_le (H₀ := H₀) (v := v) (A := A)
      (hA_psd s (γ s)) ((hp k hlk).2 s hsoo) (p := gradient (φ s) (γ s))
    linarith [hb.2.1 (deriv γ s), hleg, hb.2.2]
  have hmono := intervalIntegral.integral_mono_ae_restrict (by linarith : t₀ - h ≤ t₀)
    hgφ_int (intervalIntegrable_const.add hint_vc) hae_le
  rw [hftc, intervalIntegral.integral_add intervalIntegrable_const hint_vc,
    intervalIntegral.integral_const, smul_eq_mul, ← pathAction_def] at hmono
  simpa [sub_sub_cancel] using hmono

private lemma subsolution_limit_of_dp
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hA : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ ι ↦ A p.1 p.2 i j))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    (hA_psd : ∀ s z, (A s z).PosSemidef)
    {t₀ : ℝ} (ht₀_pos : 0 < t₀) {x₀ : EuclideanSpace ℝ ι} {φ : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁)
    (hdp_pt : ∀ (h : ℝ) (γ : ℝ → EuclideanSpace ℝ ι), 0 < h → h < t₀ →
      (t₀ - h, γ (t₀ - h)) ∈ Metric.ball (t₀, x₀) δ₁ →
      IsPiecewiseAdmissiblePathOn v A (t₀ - h) t₀ (γ (t₀ - h)) x₀ γ →
      φ t₀ x₀ - φ (t₀ - h) (γ (t₀ - h)) ≤ pathAction H₀ v A (t₀ - h) t₀ γ) :
    deriv (fun t ↦ φ t x₀) t₀ + quadContactPotential H₀ v A t₀ x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  let p₀ := gradient (φ t₀) x₀
  let w₀ := charVelocity v A t₀ x₀ p₀
  obtain ⟨δ, γ, hδ_pos, hγ_t₀, hγ_cd, hγ_ode⟩ := exists_local_char_ode hv hA t₀ x₀ p₀
  have hγ_t₀_mem : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hγ_der_t₀ : HasDerivAt γ w₀ t₀ := by simpa [w₀, hγ_t₀] using hγ_ode t₀ hγ_t₀_mem
  have hA_cont : Continuous (Function.uncurry A) :=
    continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ (hA i j).continuous
  have hchar_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ ι ↦ charVelocity v A q.1 q.2 p₀) := by
    have hclm : Continuous (fun q : ℝ × EuclideanSpace ℝ ι ↦ (A q.1 q.2).toEuclideanLin p₀) :=
      ((Matrix.continuous_toEuclideanCLM.comp hA_cont).clm_apply
        (continuous_const (y := p₀))).congr fun q ↦ by
          simp [Matrix.toEuclideanCLM_apply, Function.uncurry]
    exact (hv.continuous.add hclm).congr fun q ↦ by simp [charVelocity_apply, Function.uncurry]
  let g : ℝ → ℝ := fun s ↦ velocityConstraintDensity H₀ v A s (γ s) (charVelocity v A s (γ s) p₀)
  have hg_cont : ContinuousOn g (Icc (t₀ - δ) (t₀ + δ)) :=
    (velocityConstraintDensity_continuous hH₀ hv.continuous hAinv).comp_continuousOn
      ((continuousOn_id.prodMk hγ_cd.continuousOn).prodMk
        (hchar_cont.comp_continuousOn (continuousOn_id.prodMk hγ_cd.continuousOn)))
  let gExt : ℝ → ℝ := fun s ↦ g (Set.projIcc (t₀ - δ) (t₀ + δ) (by linarith) s)
  have hgExt_cont : Continuous gExt :=
    hg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc (t₀ - δ) (t₀ + δ) (by linarith) s).2
  have hgExt_eq : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ), gExt s = g s := fun s hs ↦ by
    simp [gExt, Set.projIcc_of_mem (by linarith : t₀ - δ ≤ t₀ + δ) hs]
  have h_ineq : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (φ t₀ x₀ - φ (t₀ - h) (γ (t₀ - h))) / h ≤ h⁻¹ * ∫ s in (t₀ - h)..t₀, gExt s := by
    have hpt_ball : ∀ᶠ h in 𝓝[>] (0 : ℝ), (t₀ - h, γ (t₀ - h)) ∈ Metric.ball (t₀, x₀) δ₁ := by
      have hγ_at : ContinuousAt γ (t₀ - 0) := by
        simpa using hγ_cd.continuousOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      have hsub_at : ContinuousAt (fun h : ℝ ↦ t₀ - h) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      exact ((hsub_at.prodMk (hγ_at.comp hsub_at)).tendsto.mono_left nhdsWithin_le_nhds).eventually
        ((by simp [hγ_t₀] : (t₀ - (0 : ℝ), γ (t₀ - 0)) = (t₀, x₀)) ▸
          Metric.ball_mem_nhds (t₀, x₀) hδ₁_pos)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ_pos ht₀_pos)), hpt_ball] with h hh hlt_m hb
    have hlt_δ : h < δ := lt_of_lt_of_le hlt_m (min_le_left _ _)
    have hγ_adm : IsPiecewiseAdmissiblePathOn v A (t₀ - h) t₀ (γ (t₀ - h)) x₀ γ := by
      refine isPiecewiseAdmissiblePathOn_of_single_piece (by linarith [hh.out])
        (hγ_cd.mono (Set.Icc_subset_Icc (by linarith) (by linarith))) rfl hγ_t₀ fun s hs ↦ ?_
      rw [(hγ_ode s ⟨by linarith [hs.1], by linarith [hs.2]⟩).deriv, charVelocity_apply,
        add_sub_cancel_left]
      exact ⟨p₀, rfl⟩
    have hsub := hdp_pt h γ hh (lt_of_lt_of_le hlt_m (min_le_right _ _)) hb hγ_adm
    have hact_eq : pathAction H₀ v A (t₀ - h) t₀ γ = ∫ s in (t₀ - h)..t₀, gExt s := by
      rw [pathAction_def]; refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le (by linarith [hh.out] : t₀ - h ≤ t₀)]
      have hnull : ({t₀} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton t₀
      filter_upwards [hnull] with s hne hs
      have hsoo : s ∈ Ioo (t₀ - δ) (t₀ + δ) :=
        ⟨by linarith [hs.1, hlt_δ], by linarith [hs.2, hδ_pos]⟩
      rw [hgExt_eq s ⟨hsoo.1.le, hsoo.2.le⟩]; dsimp only [g]; rw [(hγ_ode s hsoo).deriv]
    rw [hact_eq] at hsub; rw [div_eq_mul_inv, mul_comm _ h⁻¹]
    exact mul_le_mul_of_nonneg_left hsub (inv_pos.mpr hh).le
  have hsub0 : HasDerivAt (fun h : ℝ ↦ t₀ - h) (-1) 0 := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id (0 : ℝ)).neg.const_add t₀
  have hlim_lhs : Tendsto (fun h : ℝ ↦ (φ t₀ x₀ - φ (t₀ - h) (γ (t₀ - h))) / h)
      (𝓝[>] 0) (𝓝 (deriv (fun s ↦ φ s x₀) t₀ + ⟪w₀, p₀⟫_ℝ)) := by
    have hd_split := (deriv_time_and_gradient_of_contDiffAt hφ).2.2.self_of_nhds
    have hcurve : HasDerivAt (fun h : ℝ ↦ φ (t₀ - h) (γ (t₀ - h)))
        (-(deriv (fun s ↦ φ s x₀) t₀ + ⟪w₀, p₀⟫_ℝ)) 0 := by
      have h2 : HasDerivAt (fun h : ℝ ↦ γ (t₀ - h)) (-w₀) 0 := by
        simpa [Function.comp_def, mul_neg, neg_smul] using
          (by simpa using hγ_der_t₀ : HasDerivAt γ w₀ (t₀ - 0)).scomp (0 : ℝ) hsub0
      have hφ0 : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (t₀, x₀))
          (t₀ - 0, γ (t₀ - 0)) := by
        simpa [hγ_t₀] using (hφ.differentiableAt one_ne_zero).hasFDerivAt
      have hcomp : HasDerivAt (fun h : ℝ ↦ φ (t₀ - h) (γ (t₀ - h)))
          (fderiv ℝ (Function.uncurry φ) (t₀, x₀) (-1, -w₀)) 0 := by
        simpa [Function.comp_def] using hφ0.comp_hasDerivAt (0 : ℝ) (hsub0.prodMk h2)
      refine hcomp.congr_deriv ?_
      rw [show ((-1 : ℝ), -w₀) = -((1 : ℝ), w₀) by ext <;> simp, map_neg, hd_split.2 w₀]
    rw [show (fun h : ℝ ↦ (φ t₀ x₀ - φ (t₀ - h) (γ (t₀ - h))) / h) =
        fun h ↦ -slope (fun r ↦ φ (t₀ - r) (γ (t₀ - r))) 0 h from funext fun h ↦ by
      simp only [slope, sub_zero, hγ_t₀, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv]; ring]
    simpa using ((hasDerivAt_iff_tendsto_slope.mp hcurve).mono_left
      (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)).neg
  have hlim_rhs : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ s in (t₀ - h)..t₀, gExt s)
      (𝓝[>] 0) (𝓝 (gExt t₀)) := by
    let G : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, gExt s
    have hG_der : HasDerivAt G (gExt t₀) t₀ :=
      intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 t₀)
        hgExt_cont.stronglyMeasurable.stronglyMeasurableAtFilter hgExt_cont.continuousAt
    have hG_back : HasDerivAt (fun h : ℝ ↦ G t₀ - G (t₀ - h)) (gExt t₀) 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ G (t₀ - h)) (-gExt t₀) 0 := by
        simpa [Function.comp_def] using
          (by simpa using hG_der : HasDerivAt G (gExt t₀) (t₀ - 0)).comp (0 : ℝ) hsub0
      simpa [sub_eq_add_neg] using h1.neg.const_add (G t₀)
    refine ((hasDerivAt_iff_tendsto_slope.mp hG_back).mono_left
      (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp only [slope, sub_zero, vsub_eq_sub, smul_eq_mul, G]
    rw [intervalIntegral.integral_interval_sub_left (hgExt_cont.intervalIntegrable 0 t₀)
      (hgExt_cont.intervalIntegrable 0 (t₀ - h))]; ring
  have hlim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs h_ineq
  have hleg := (velocityConstraintDensity_legendre_eq H₀ v A (hA_psd t₀ x₀) (p := p₀)).2
  have hg_eq : gExt t₀ = velocityConstraintDensity H₀ v A t₀ x₀ w₀ := by
    rw [hgExt_eq t₀ ⟨hγ_t₀_mem.1.le, hγ_t₀_mem.2.le⟩]; simp [g, w₀, hγ_t₀]
  linarith

private lemma supersolution_of_near_inf_piecewise
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hA_cont : Continuous (Function.uncurry A))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    (hA_psd : ∀ s z, (A s z).PosSemidef) {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H)
    {t₀ : ℝ} (ht₀_pos : 0 < t₀) {x₀ : EuclideanSpace ℝ ι} {φ : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) (B_shift : ℝ)
    (hnear : ∃ δ_touch > 0, ∀ η > 0, ∃ (y₀ : EuclideanSpace ℝ ι) (γ : ℝ → EuclideanSpace ℝ ι),
      IsPiecewiseAdmissiblePathOn v A 0 t₀ y₀ x₀ γ ∧
      pathAction H₀ v A 0 t₀ γ < φ t₀ x₀ - B_shift + η ∧
      ∀ h ∈ Ioo 0 t₀, (t₀ - h, γ (t₀ - h)) ∈ Metric.ball (t₀, x₀) δ_touch →
        φ (t₀ - h) (γ (t₀ - h)) + pathAction H₀ v A (t₀ - h) t₀ γ < φ t₀ x₀ + η) :
    0 ≤ deriv (fun t ↦ φ t x₀) t₀ + quadContactPotential H₀ v A t₀ x₀ (gradient (φ t₀) x₀) := by
  let Ψ : ℝ × EuclideanSpace ℝ ι → ℝ := fun p ↦
    deriv (fun s ↦ φ s p.2) p.1 + quadContactPotential H₀ v A p.1 p.2 (gradient (φ p.1) p.2)
  have hφ_info := deriv_time_and_gradient_of_contDiffAt hφ
  have hΨ_cont : ContinuousAt Ψ (t₀, x₀) := by
    have hA_c := (Matrix.continuous_toEuclideanCLM (𝕜 := ℝ) (ι := ι) |>.comp hA_cont).continuousAt
      (x := (t₀, x₀))
    exact hφ_info.1.add (((hH₀.continuousAt.add (hv.continuousAt.inner hφ_info.2.1)).add
      ((continuousAt_const (y := (1 / 2 : ℝ))).mul
        (hφ_info.2.1.inner (𝕜 := ℝ) (hA_c.clm_apply hφ_info.2.1)))).congr (.of_forall fun p ↦ by
          simp [quadContactPotential_apply, Function.uncurry]))
  obtain ⟨δ_touch, hδ_touch_pos, hnear_ex⟩ := hnear
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hnhds : ∀ᶠ p : ℝ × EuclideanSpace ℝ ι in 𝓝 (t₀, x₀),
      p ∈ Metric.ball (t₀, x₀) δ_touch ∧ ContDiffAt ℝ 1 (Function.uncurry φ) p ∧
      (∀ w, fderiv ℝ (Function.uncurry φ) p (1, w) =
        deriv (fun s ↦ φ s p.2) p.1 + ⟪w, gradient (φ p.1) p.2⟫_ℝ) ∧
      Ψ p < Ψ (t₀, x₀) + ε / 2 := by
    filter_upwards [Metric.ball_mem_nhds (t₀, x₀) hδ_touch_pos, hφ_info.2.2,
      hΨ_cont.tendsto.eventually (Iio_mem_nhds (by linarith : Ψ (t₀, x₀) < Ψ (t₀, x₀) + ε / 2))]
      with p hp1 hp2 hp3
    exact ⟨hp1, hp2.1, hp2.2, hp3⟩
  obtain ⟨δ_tot, hδ_tot_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let r₀ : ℝ := δ_tot / 2; have hr₀_pos : 0 < r₀ := half_pos hδ_tot_pos
  let δ₀ : ℝ := min (δ_tot / 2) (min (t₀ / 2) 1)
  have hδ₀_pos : 0 < δ₀ := lt_min hr₀_pos (lt_min (half_pos ht₀_pos) one_pos)
  let K_comp : Set (ℝ × EuclideanSpace ℝ ι) := Icc (t₀ / 2) t₀ ×ˢ closedBall x₀ r₀
  have hK_compact : IsCompact K_comp := isCompact_Icc.prod (isCompact_closedBall x₀ r₀)
  obtain ⟨B_v0, hBv0⟩ := hK_compact.exists_bound_of_continuousOn hv.continuousOn
  let B_v : ℝ := max B_v0 0; have hBv_nn : 0 ≤ B_v := le_max_right _ _
  have hBv : ∀ p ∈ K_comp, ‖v p.1 p.2‖ ≤ B_v := fun p hp ↦ (hBv0 p hp).trans (le_max_left _ _)
  obtain ⟨c_max0, hc0⟩ := hK_compact.exists_bound_of_continuousOn
    (Matrix.continuous_toEuclideanCLM (𝕜 := ℝ) (ι := ι) |>.comp hA_cont).continuousOn
  let c_max : ℝ := max c_max0 1
  have hc_max_pos : 0 < c_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAc : ∀ p ∈ K_comp, ∀ w : EuclideanSpace ℝ ι,
      ⟪w, (A p.1 p.2).toEuclideanLin w⟫_ℝ ≤ c_max * ‖w‖ ^ 2 := fun p hp w ↦ by
    have hop : ‖(A p.1 p.2).toEuclideanLin w‖ ≤ c_max * ‖w‖ :=
      (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
        ((hc0 p hp).trans (le_max_left _ _)) (norm_nonneg w))
    calc ⟪w, (A p.1 p.2).toEuclideanLin w⟫_ℝ ≤ ‖w‖ * ‖(A p.1 p.2).toEuclideanLin w‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖w‖ * (c_max * ‖w‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg w)
      _ = c_max * ‖w‖ ^ 2 := by ring
  let M_act : ℝ := max (φ t₀ x₀ - B_shift) 0 + 2 + (t₀ + 1) * max B_H 0
  have hM_act_pos : 0 < M_act := by
    have h2 : 0 ≤ (t₀ + 1) * max B_H 0 := mul_nonneg (by linarith) (le_max_right _ _)
    dsimp only [M_act]; linarith [le_max_right (φ t₀ x₀ - B_shift) 0]
  let h : ℝ := min δ₀ (min (r₀ / (2 * (B_v + 1))) (r₀ ^ 2 / (8 * c_max * M_act)))
  have hh_pos : 0 < h := lt_min hδ₀_pos (lt_min (by positivity) (by positivity))
  have hh_le_δ : h ≤ δ₀ := min_le_left _ _
  have hh_le_Bv : h * B_v ≤ r₀ / 2 := by
    calc h * B_v ≤ (r₀ / (2 * (B_v + 1))) * B_v :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hBv_nn
      _ ≤ (r₀ / (2 * (B_v + 1))) * (B_v + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = r₀ / 2 := by field_simp [(by linarith : 0 < B_v + 1).ne']
  have hh_cost : φ t₀ x₀ - B_shift + 1 + (t₀ + 1) * max B_H 0 < r₀ ^ 2 / (8 * c_max * h) := by
    have hinv : M_act ≤ r₀ ^ 2 / (8 * c_max * h) := by
      rw [le_div_iff₀ (by positivity)]
      calc M_act * (8 * c_max * h) = (8 * c_max * M_act) * h := by ring
        _ ≤ (8 * c_max * M_act) * (r₀ ^ 2 / (8 * c_max * M_act)) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
        _ = r₀ ^ 2 := by field_simp [(by positivity : 0 < 8 * c_max * M_act).ne']
    exact lt_of_lt_of_le (by dsimp only [M_act]; linarith [le_max_left (φ t₀ x₀ - B_shift) 0]) hinv
  have hth_ge : t₀ / 2 ≤ t₀ - h := by
    linarith [hh_le_δ.trans (min_le_right (δ_tot / 2) (min (t₀ / 2) 1)),
      min_le_left (t₀ / 2) (1 : ℝ)]
  have hth_pos : 0 < t₀ - h := by linarith [ht₀_pos, hth_ge]
  let η : ℝ := min 1 (h * (ε / 2))
  obtain ⟨y₀, γ, hγ, hact_lt, hsplit_lt⟩ :=
    hnear_ex η (lt_min one_pos (mul_pos hh_pos (half_pos hε)))
  have hstay : ∀ s ∈ Icc (t₀ - h) t₀, γ s ∈ closedBall x₀ r₀ :=
    stay_in_closedBall_of_near_inf_piecewise hH₀ hv hAinv hA_psd hH₀_ub hr₀_pos hBv_nn hc_max_pos
      hh_pos (hh_le_δ.trans ((min_le_right _ _).trans (min_le_right _ _))) hth_pos hh_le_Bv
      (fun p hp ↦ hBv p ⟨⟨hth_ge.trans hp.1.1, hp.1.2⟩, hp.2⟩)
      (fun p hp w ↦ hAc p ⟨⟨hth_ge.trans hp.1.1, hp.1.2⟩, hp.2⟩ w) hγ
      (by linarith [hact_lt, hh_cost, min_le_left (1 : ℝ) (h * (ε / 2))])
  have h_in_ball : ∀ s ∈ Icc (t₀ - h) t₀, (s, γ s) ∈ Metric.ball (t₀, x₀) δ_tot := fun s hs ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, lt_of_le_of_lt (mem_closedBall.mp (hstay s hs)) (half_lt_self hδ_tot_pos)⟩
    rw [Real.dist_eq, abs_lt]
    have hle_half : h ≤ δ_tot / 2 := hh_le_δ.trans (min_le_left _ _)
    constructor <;> linarith [hs.1, hs.2, hle_half]
  have hγ_right := isPiecewiseAdmissiblePathOn_restrict hth_pos.le (by linarith : t₀ - h ≤ t₀)
    le_rfl hγ
  have hyt_eq : γ t₀ = x₀ := (isPiecewiseAdmissiblePathOn_iff.mp hγ).2.2.2.1
  have hseg_bd := supersolution_segment_bound hH₀ hv hAinv hA_psd hh_pos (hyt_eq ▸ hγ_right)
    (C := Ψ (t₀, x₀) + ε / 2) fun s hs ↦ by
      have hb := hball (h_in_ball s hs); exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2⟩
  have hsum_lt := hsplit_lt h ⟨hh_pos, by linarith⟩
    (hball (h_in_ball (t₀ - h) ⟨le_rfl, by linarith⟩)).1
  have hmul_pos : 0 < h * (Ψ (t₀, x₀) + ε) := by
    linarith [hsum_lt, hseg_bd, min_le_right (1 : ℝ) (h * (ε / 2))]
  exact pos_of_mul_pos_right hmul_pos hh_pos.le

private lemma standing_H0_cont_and_ub (st : StandingAssumptions ι) {ρ_max : ℝ}
    (hρ_ub : ∀ z, st.ρ z ≤ ρ_max) :
    let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
    Continuous (Function.uncurry H₀) ∧ ∀ s z, H₀ s z ≤ st.γ₀ * Real.log (ρ_max / st.ρ₀) := by
  intro H₀
  refine ⟨?_, fun s z ↦ ?_⟩
  · have hflow_c := st.hflow_smooth.continuous.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd) :
        Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦ ((0 : ℝ), p.1, p.2))
    exact (continuous_const.mul (((st.hρ_smooth.continuous.comp hflow_c).div_const st.ρ₀).log
      fun p ↦ (div_pos (st.hρ_pos _) st.hρ₀).ne')).congr fun p ↦
        (zeroOrderPotential_apply st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w) p.1 p.2).symm
  · dsimp only [H₀]; rw [zeroOrderPotential_apply]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (st.hρ_pos _) st.hρ₀)
      (div_le_div_of_nonneg_right (hρ_ub _) st.hρ₀.le)) st.hγ₀.le

end PiecewiseHelpers

/-! ### Section 4: Theorem 3(i) for `piecewiseTwoPointAction` under Constant Rank -/

section DegenerateTwoPointViscosity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact singular initial data of `piecewiseTwoPointAction` at `t = 0`:
`0` on the diagonal `y = y₀` and `⊤` (`+∞`) for `y ≠ y₀`. -/
theorem piecewiseTwoPointAction_zero (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y₀ y : EuclideanSpace ℝ ι) :
    piecewiseTwoPointAction H₀ v A 0 y₀ y = if y = y₀ then 0 else ⊤ := by
  by_cases hy : y = y₀
  · subst y; simp only [↓reduceIte]
    have hγ₀_adm : IsPiecewiseAdmissiblePathOn v A 0 0 y₀ y₀ (fun _ ↦ y₀) :=
      isPiecewiseAdmissiblePathOn_of_single_piece le_rfl contDiffOn_const rfl rfl
        (fun s hs ↦ absurd (lt_trans hs.1 hs.2) (lt_irrefl 0))
    have hset : ((fun γ ↦ (pathAction H₀ v A 0 0 γ : EReal)) ''
        {γ | IsPiecewiseAdmissiblePathOn v A 0 0 y₀ y₀ γ}) = {(0 : EReal)} := by
      ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨γ, _, h⟩ ↦ by simpa [pathAction_def, intervalIntegral.integral_same] using h.symm,
        fun h ↦ ⟨fun _ ↦ y₀, hγ₀_adm, by simp [h, pathAction_def, intervalIntegral.integral_same]⟩⟩
    rw [piecewiseTwoPointAction_def, intervalPiecewiseTwoPointAction_def, hset, csInf_singleton]
  · simp only [hy, ↓reduceIte]
    have hempty : {γ | IsPiecewiseAdmissiblePathOn v A 0 0 y₀ y γ} = ∅ := by
      ext γ; simp only [Set.mem_ofPred_eq, isPiecewiseAdmissiblePathOn_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, h0, ht, _⟩; exact hy (ht.symm.trans h0)
    rw [piecewiseTwoPointAction_def, intervalPiecewiseTwoPointAction_def, hempty, Set.image_empty,
      _root_.sInf_empty]

/-- Crandall–Lions **extended-real viscosity solution** property (`\label{thm:contact-ldp}`(i),
`\label{eq:hj-two-point}`) for `piecewiseTwoPointAction` under arbitrary constant-rank
positive-semidefinite `A` (no `PosDef` assumption). -/
theorem isTimeDepHJERealSolutionOn_piecewiseTwoPointAction
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℕ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hA : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ ι ↦ A p.1 p.2 i j))
    (hA_psd : ∀ s z, (A s z).PosSemidef) (hA_rank : ∀ s z, (A s z).rank = r)
    {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H) (y₀ : EuclideanSpace ℝ ι) :
    IsTimeDepHJERealSolutionOn (quadContactPotential H₀ v A) (Ioi 0) univ
      (fun t y ↦ piecewiseTwoPointAction H₀ v A t y₀ y) := by
  have hv_cont : Continuous (Function.uncurry v) := hv.continuous
  have hA_cont : Continuous (Function.uncurry A) :=
    continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ (hA i j).continuous
  have hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse) :=
    continuous_hermitianPseudoInverse_of_const_rank hA_cont
      (fun p ↦ hA_psd p.1 p.2) (fun p ↦ hA_rank p.1 p.2)
  rw [isTimeDepHJERealSolutionOn_iff]
  constructor
  · rw [isTimeDepHJERealSubsolutionOn_iff]
    intro t₀ x₀ φ ht₀ _ hφ heq hle
    rw [(isOpen_Ioi.prod isOpen_univ).nhdsWithin_eq ⟨ht₀, mem_univ x₀⟩] at hle
    obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.mem_nhds_iff.mp hle
    refine subsolution_limit_of_dp hH₀ hv hA hAinv hA_psd ht₀ hφ hδ₁_pos
      fun h γ hh hlt hb hγ_adm ↦ ?_
    have hdp := piecewiseTwoPointAction_dp_eq hH₀ hv_cont hAinv hA_psd hH₀_ub
      (sub_pos.mpr hlt).le (by linarith : t₀ - h ≤ t₀) y₀ x₀
    have hdp_le : piecewiseTwoPointAction H₀ v A t₀ y₀ x₀ ≤
        piecewiseTwoPointAction H₀ v A (t₀ - h) y₀ (γ (t₀ - h)) +
          intervalPiecewiseTwoPointAction H₀ v A (t₀ - h) t₀ (γ (t₀ - h)) x₀ := by
      rw [piecewiseTwoPointAction_def, piecewiseTwoPointAction_def, hdp]
      exact iInf_le _ (γ (t₀ - h))
    have hseg_le : intervalPiecewiseTwoPointAction H₀ v A (t₀ - h) t₀ (γ (t₀ - h)) x₀ ≤
        (pathAction H₀ v A (t₀ - h) t₀ γ : EReal) := by
      rw [intervalPiecewiseTwoPointAction_def]; exact sInf_le ⟨γ, hγ_adm, rfl⟩
    have hcomb : (φ t₀ x₀ : EReal) ≤
        ((φ (t₀ - h) (γ (t₀ - h)) + pathAction H₀ v A (t₀ - h) t₀ γ : ℝ) : EReal) := by
      rw [EReal.coe_add, ← heq]; exact hdp_le.trans (add_le_add (hball hb) hseg_le)
    linarith [EReal.coe_le_coe_iff.mp hcomb]
  · rw [isTimeDepHJERealSupersolutionOn_iff]
    intro t₀ x₀ φ ht₀ _ hφ heq hge
    rw [(isOpen_Ioi.prod isOpen_univ).nhdsWithin_eq ⟨ht₀, mem_univ x₀⟩] at hge
    obtain ⟨δ_touch, hδ_touch_pos, hball_touch⟩ := Metric.mem_nhds_iff.mp hge
    refine supersolution_of_near_inf_piecewise hH₀ hv_cont hA_cont hAinv hA_psd hH₀_ub ht₀ hφ
      0 ⟨δ_touch, hδ_touch_pos, fun η hη ↦ ?_⟩
    have hlt_inf : piecewiseTwoPointAction H₀ v A t₀ y₀ x₀ < ((φ t₀ x₀ + η : ℝ) : EReal) := by
      rw [heq, EReal.coe_lt_coe_iff]; linarith
    rw [piecewiseTwoPointAction_def, intervalPiecewiseTwoPointAction_def, sInf_lt_iff] at hlt_inf
    obtain ⟨_, ⟨γ, hγ, rfl⟩, hact_lt⟩ := hlt_inf
    rw [EReal.coe_lt_coe_iff] at hact_lt
    refine ⟨y₀, γ, hγ, by linarith, fun h hh hb ↦ ?_⟩
    have hth_pos : 0 < t₀ - h := sub_pos.mpr hh.2
    have hγ_left := isPiecewiseAdmissiblePathOn_restrict le_rfl hth_pos.le
      (by linarith [hh.1] : t₀ - h ≤ t₀) hγ
    have hy0_eq : γ 0 = y₀ := (isPiecewiseAdmissiblePathOn_iff.mp hγ).2.2.1
    have hadd_act := piecewise_pathAction_split hH₀ hv_cont hAinv hth_pos.le
      (by linarith [hh.1] : t₀ - h ≤ t₀) hγ
    have hφ_left : φ (t₀ - h) (γ (t₀ - h)) ≤ pathAction H₀ v A 0 (t₀ - h) γ := by
      have h2 : piecewiseTwoPointAction H₀ v A (t₀ - h) y₀ (γ (t₀ - h)) ≤
          (pathAction H₀ v A 0 (t₀ - h) γ : EReal) := by
        rw [piecewiseTwoPointAction_def, intervalPiecewiseTwoPointAction_def]
        exact sInf_le ⟨γ, hy0_eq ▸ hγ_left, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((hball_touch hb).trans h2)
    linarith [hact_lt, hadd_act, hφ_left]

/-- Theorem `\label{thm:contact-ldp}`(i) (`\label{eq:hj-two-point}`) under the full constant-rank
`StandingAssumptions ι` with bounded invariant density `ρ ≤ ρ_max` and **no** positive-definiteness
assumption on `A`. -/
theorem isTimeDepHJERealSolutionOn_piecewiseTwoPointAction_of_standing
    (st : StandingAssumptions ι) {ρ_max : ℝ} (hρ_ub : ∀ z, st.ρ z ≤ ρ_max)
    (y₀ : EuclideanSpace ℝ ι) :
    let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
    IsTimeDepHJERealSolutionOn (quadContactPotential H₀ st.v st.A) (Ioi 0) univ
      (fun t y ↦ piecewiseTwoPointAction H₀ st.v st.A t y₀ y) := by
  obtain ⟨hH₀_cont, hH₀_ub⟩ := standing_H0_cont_and_ub st hρ_ub
  exact isTimeDepHJERealSolutionOn_piecewiseTwoPointAction hH₀_cont
    (st.hv_smooth.of_le (by simp)) (fun i j ↦ (st.hA_smooth i j).of_le (by simp))
    st.hA_psd st.hA_rank hH₀_ub y₀

end DegenerateTwoPointViscosity

/-! ### Section 5: Real-Valued Viscosity Solution for `piecewiseControlValueFunction` -/

section PiecewiseControlValue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-valued **piecewise `C¹` optimal-control value function**
$V(t, y) = \inf_{\gamma(t) = y} \bigl(S_0(\gamma(0)) + \mathcal{A}_{0 \to t}[\gamma]\bigr)$
over piecewise `C¹` admissible paths. -/
def piecewiseControlValueFunction
    (S₀ : EuclideanSpace ℝ ι → ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  sInf ((fun γ : ℝ → EuclideanSpace ℝ ι ↦ S₀ (γ 0) + pathAction H₀ v A 0 t γ) ''
    {γ | ∃ y₀, IsPiecewiseAdmissiblePathOn v A 0 t y₀ y γ})

theorem piecewiseControlValueFunction_def
    (S₀ : EuclideanSpace ℝ ι → ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ ι) :
    piecewiseControlValueFunction S₀ H₀ v A t y =
      sInf ((fun γ : ℝ → EuclideanSpace ℝ ι ↦ S₀ (γ 0) + pathAction H₀ v A 0 t γ) ''
        {γ | ∃ y₀, IsPiecewiseAdmissiblePathOn v A 0 t y₀ y γ}) := by rfl

private lemma flow_isPiecewiseAdmissiblePathOn (st : StandingAssumptions ι)
    {t : ℝ} (ht : 0 ≤ t) (y : EuclideanSpace ℝ ι) :
    IsPiecewiseAdmissiblePathOn st.v st.A 0 t (st.flow 0 t y) y (fun s ↦ st.flow s t y) := by
  have hcd : ContDiff ℝ 1 (fun s ↦ st.flow s t y) :=
    (st.hflow_smooth.of_le (by simp)).comp
      (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  refine isPiecewiseAdmissiblePathOn_of_single_piece ht hcd.contDiffOn rfl (st.hflow_id t y)
    fun s _ ↦ ?_
  rw [(st.hflow_ode s t y).deriv, sub_self]; exact Submodule.zero_mem _

private lemma control_set_bddBelow (st : StandingAssumptions ι)
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} (hH₀ : Continuous (Function.uncurry H₀))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (st.A s z).hermitianPseudoInverse))
    {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H) {S₀ : EuclideanSpace ℝ ι → ℝ} {B₀ : ℝ}
    (hS₀_lb : ∀ z, B₀ ≤ S₀ z) {t : ℝ} (ht : 0 ≤ t) (y : EuclideanSpace ℝ ι) :
    BddBelow ((fun γ : ℝ → EuclideanSpace ℝ ι ↦ S₀ (γ 0) + pathAction H₀ st.v st.A 0 t γ) ''
      {γ | ∃ y₀, IsPiecewiseAdmissiblePathOn st.v st.A 0 t y₀ y γ}) := by
  refine ⟨B₀ - t * max B_H 0, ?_⟩
  rintro _ ⟨γ, ⟨y₀, hγ⟩, rfl⟩
  have hge := intervalPiecewiseTwoPointAction_ge_of_upper_bound hH₀ st.hv_smooth.continuous hAinv
    st.hA_psd hH₀_ub ht y₀ y
  have hle : intervalPiecewiseTwoPointAction H₀ st.v st.A 0 t y₀ y ≤
      (pathAction H₀ st.v st.A 0 t γ : EReal) := by
    rw [intervalPiecewiseTwoPointAction_def]; exact sInf_le ⟨γ, hγ, rfl⟩
  linarith [hS₀_lb (γ 0), EReal.coe_le_coe_iff.mp (hge.trans hle)]

private lemma piecewiseTwoPointAction_ne_bot (st : StandingAssumptions ι)
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} (hH₀ : Continuous (Function.uncurry H₀))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (st.A s z).hermitianPseudoInverse))
    {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H) {t : ℝ} (ht : 0 ≤ t)
    (y₀ y : EuclideanSpace ℝ ι) : piecewiseTwoPointAction H₀ st.v st.A t y₀ y ≠ ⊥ := fun hb ↦ by
  have hge := intervalPiecewiseTwoPointAction_ge_of_upper_bound hH₀ st.hv_smooth.continuous
    hAinv st.hA_psd hH₀_ub ht y₀ y
  rw [← piecewiseTwoPointAction_def, hb] at hge; exact not_lt_of_ge hge (EReal.bot_lt_coe _)

private lemma piecewiseControlValueFunction_coe_eq_iInf (st : StandingAssumptions ι)
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} (hH₀ : Continuous (Function.uncurry H₀))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (st.A s z).hermitianPseudoInverse))
    {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H) {S₀ : EuclideanSpace ℝ ι → ℝ} {B₀ : ℝ}
    (hS₀_lb : ∀ z, B₀ ≤ S₀ z) {t : ℝ} (ht : 0 ≤ t) (y : EuclideanSpace ℝ ι) :
    (piecewiseControlValueFunction S₀ H₀ st.v st.A t y : EReal) =
      ⨅ y₀ : EuclideanSpace ℝ ι,
        ((S₀ y₀ : EReal) + piecewiseTwoPointAction H₀ st.v st.A t y₀ y) := by
  let Sset : Set ℝ := (fun γ : ℝ → EuclideanSpace ℝ ι ↦ S₀ (γ 0) + pathAction H₀ st.v st.A 0 t γ) ''
    {γ | ∃ y₀, IsPiecewiseAdmissiblePathOn st.v st.A 0 t y₀ y γ}
  have hne : Sset.Nonempty :=
    ⟨_, ⟨fun s ↦ st.flow s t y, ⟨st.flow 0 t y, flow_isPiecewiseAdmissiblePathOn st ht y⟩, rfl⟩⟩
  have hbdd : BddBelow Sset := control_set_bddBelow st hH₀ hAinv hH₀_ub hS₀_lb ht y
  rw [piecewiseControlValueFunction_def]; change ((sInf Sset : ℝ) : EReal) = _
  refine le_antisymm (le_iInf fun y₀ ↦ ?_) ?_
  · let a := piecewiseTwoPointAction H₀ st.v st.A t y₀ y
    have hnb : a ≠ ⊥ := piecewiseTwoPointAction_ne_bot st hH₀ hAinv hH₀_ub ht y₀ y
    by_cases htop : a = ⊤
    · change ((sInf Sset : ℝ) : EReal) ≤ (S₀ y₀ : EReal) + a
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · change ((sInf Sset : ℝ) : EReal) ≤ (S₀ y₀ : EReal) + a
      rw [← EReal.coe_toReal htop hnb, ← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : a < ((a.toReal + ε : ℝ) : EReal) := by
        conv_lhs => rw [← EReal.coe_toReal htop hnb]
        rw [EReal.coe_lt_coe_iff]; linarith
      dsimp only [a] at hlt
      rw [piecewiseTwoPointAction_def, intervalPiecewiseTwoPointAction_def, sInf_lt_iff] at hlt
      obtain ⟨_, ⟨γ, hγ, rfl⟩, hact_lt⟩ := hlt
      have hcs : sInf Sset ≤ S₀ y₀ + pathAction H₀ st.v st.A 0 t γ := by
        rw [← (isPiecewiseAdmissiblePathOn_iff.mp hγ).2.2.1]; exact csInf_le hbdd ⟨γ, ⟨y₀, hγ⟩, rfl⟩
      linarith [show pathAction H₀ st.v st.A 0 t γ < a.toReal + ε by
        simpa [a, piecewiseTwoPointAction_def, intervalPiecewiseTwoPointAction_def] using
          EReal.coe_lt_coe_iff.mp hact_lt]
  · have hle_eps : ∀ ε : ℝ, 0 < ε →
        ⨅ y₀, ((S₀ y₀ : EReal) + piecewiseTwoPointAction H₀ st.v st.A t y₀ y) ≤
          ((sInf Sset + ε : ℝ) : EReal) := fun ε hε ↦ by
      obtain ⟨_, ⟨γ, ⟨y₀, hγ⟩, rfl⟩, hr⟩ :=
        exists_lt_of_csInf_lt hne (by linarith : sInf Sset < sInf Sset + ε)
      have hle : piecewiseTwoPointAction H₀ st.v st.A t y₀ y ≤
          (pathAction H₀ st.v st.A 0 t γ : EReal) := by
        rw [piecewiseTwoPointAction_def, intervalPiecewiseTwoPointAction_def]
        exact sInf_le ⟨γ, hγ, rfl⟩
      calc ⨅ z, ((S₀ z : EReal) + piecewiseTwoPointAction H₀ st.v st.A t z y)
          ≤ (S₀ y₀ : EReal) + (pathAction H₀ st.v st.A 0 t γ : EReal) :=
            (iInf_le _ y₀).trans (add_le_add le_rfl hle)
        _ ≤ ((sInf Sset + ε : ℝ) : EReal) := by
            rw [← EReal.coe_add, ← (isPiecewiseAdmissiblePathOn_iff.mp hγ).2.2.1]
            exact EReal.coe_le_coe_iff.mpr hr.le
    by_contra hlt
    set L := ⨅ y₀, ((S₀ y₀ : EReal) + piecewiseTwoPointAction H₀ st.v st.A t y₀ y)
    have hlt' : ((sInf Sset : ℝ) : EReal) < L := not_le.mp hlt
    by_cases htop : L = ⊤
    · have h1 := hle_eps 1 one_pos; rw [htop] at h1; exact not_lt_of_ge h1 (EReal.coe_lt_top _)
    · have heqL : (L.toReal : EReal) = L := EReal.coe_toReal htop
        (fun hb ↦ by rw [hb] at hlt'; exact not_lt_of_ge bot_le hlt')
      have hreal : sInf Sset < L.toReal := by rwa [← heqL, EReal.coe_lt_coe_iff] at hlt'
      have h1 : (L.toReal : EReal) ≤ ((sInf Sset + (L.toReal - sInf Sset) / 2 : ℝ) : EReal) :=
        heqL.symm ▸ hle_eps ((L.toReal - sInf Sset) / 2) (by linarith)
      linarith [EReal.coe_le_coe_iff.mp h1]

/-- Real-valued Crandall–Lions **viscosity solution** property for `piecewiseControlValueFunction`
under the full constant-rank `StandingAssumptions ι` with bounded invariant density `ρ ≤ ρ_max`
and lower-bounded initial cost `S₀ ≥ B₀` (no `PosDef` assumption on `A`). -/
theorem isTimeDepHJSolutionOn_piecewiseControlValueFunction_of_standing
    (st : StandingAssumptions ι) {ρ_max : ℝ} (hρ_ub : ∀ z, st.ρ z ≤ ρ_max)
    {S₀ : EuclideanSpace ℝ ι → ℝ} {B₀ : ℝ} (hS₀_lb : ∀ z, B₀ ≤ S₀ z) :
    let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
    IsTimeDepHJSolutionOn (quadContactPotential H₀ st.v st.A) (Ioi 0) univ
      (piecewiseControlValueFunction S₀ H₀ st.v st.A) := by
  intro H₀
  obtain ⟨hH₀_cont, hH₀_ub⟩ := standing_H0_cont_and_ub st hρ_ub
  have hA_cont : Continuous (Function.uncurry st.A) :=
    continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ (st.hA_smooth i j).continuous
  have hAinv : Continuous (Function.uncurry fun s z ↦ (st.A s z).hermitianPseudoInverse) :=
    continuous_hermitianPseudoInverse_of_const_rank hA_cont
      (fun p ↦ st.hA_psd p.1 p.2) (fun p ↦ st.hA_rank p.1 p.2)
  let V := piecewiseControlValueFunction S₀ H₀ st.v st.A
  rw [isTimeDepHJSolutionOn_iff, isTimeDepHJSubsolutionOn_iff, isTimeDepHJSupersolutionOn_iff]
  constructor
  · intro t₀ x₀ φ hφ htouch
    rcases TauCeti.PDE.touchesEvoFromAboveOn_iff.mp htouch with ⟨ht₀, -, heq, hle⟩
    rw [(isOpen_Ioi.prod isOpen_univ).nhdsWithin_eq ⟨ht₀, mem_univ x₀⟩] at hle
    obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.mem_nhds_iff.mp hle
    refine subsolution_limit_of_dp hH₀_cont (st.hv_smooth.of_le (by simp))
      (fun i j ↦ (st.hA_smooth i j).of_le (by simp)) hAinv st.hA_psd ht₀ hφ hδ₁_pos
      fun h γ hh hlt hb hγ_adm ↦ ?_
    have hth_pos : 0 < t₀ - h := sub_pos.mpr hlt
    have hseg_le : intervalPiecewiseTwoPointAction H₀ st.v st.A (t₀ - h) t₀ (γ (t₀ - h)) x₀ ≤
        (pathAction H₀ st.v st.A (t₀ - h) t₀ γ : EReal) := by
      rw [intervalPiecewiseTwoPointAction_def]; exact sInf_le ⟨γ, hγ_adm, rfl⟩
    set c := pathAction H₀ st.v st.A (t₀ - h) t₀ γ
    have hV_sub : ((V t₀ x₀ - c : ℝ) : EReal) ≤ (V (t₀ - h) (γ (t₀ - h)) : EReal) := by
      rw [piecewiseControlValueFunction_coe_eq_iInf st hH₀_cont hAinv hH₀_ub hS₀_lb hth_pos.le]
      refine le_iInf fun y₀ ↦ ?_
      let a := piecewiseTwoPointAction H₀ st.v st.A (t₀ - h) y₀ (γ (t₀ - h))
      have hnb : a ≠ ⊥ := piecewiseTwoPointAction_ne_bot st hH₀_cont hAinv hH₀_ub hth_pos.le _ _
      by_cases htop : a = ⊤
      · change ((V t₀ x₀ - c : ℝ) : EReal) ≤ (S₀ y₀ : EReal) + a
        rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      · have hdp := piecewiseTwoPointAction_dp_eq hH₀_cont st.hv_smooth.continuous hAinv st.hA_psd
          hH₀_ub hth_pos.le (by linarith : t₀ - h ≤ t₀) y₀ x₀
        have hV_le : (V t₀ x₀ : EReal) ≤ ((S₀ y₀ + a.toReal + c : ℝ) : EReal) := by
          rw [piecewiseControlValueFunction_coe_eq_iInf st hH₀_cont hAinv hH₀_ub hS₀_lb ht₀.le]
          calc ⨅ z, ((S₀ z : EReal) + piecewiseTwoPointAction H₀ st.v st.A t₀ z x₀)
              ≤ (S₀ y₀ : EReal) + (a + (c : EReal)) :=
                (iInf_le _ y₀).trans (add_le_add le_rfl (by
                  rw [piecewiseTwoPointAction_def, hdp]
                  refine (iInf_le _ (γ (t₀ - h))).trans ?_
                  rw [← piecewiseTwoPointAction_def]; exact add_le_add le_rfl hseg_le))
            _ = ((S₀ y₀ + a.toReal + c : ℝ) : EReal) := by
                rw [EReal.coe_add, EReal.coe_add, EReal.coe_toReal htop hnb, add_assoc]
        change ((V t₀ x₀ - c : ℝ) : EReal) ≤ (S₀ y₀ : EReal) + a
        rw [← EReal.coe_toReal htop hnb, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [EReal.coe_le_coe_iff.mp hV_le]
    have hV_sub_r : V t₀ x₀ - c ≤ V (t₀ - h) (γ (t₀ - h)) := EReal.coe_le_coe_iff.mp hV_sub
    have hb_r : V (t₀ - h) (γ (t₀ - h)) ≤ φ (t₀ - h) (γ (t₀ - h)) := hball hb
    change V t₀ x₀ = φ t₀ x₀ at heq; linarith
  · intro t₀ x₀ φ hφ htouch
    rcases TauCeti.PDE.touchesEvoFromBelowOn_iff.mp htouch with ⟨ht₀, -, heq, hge⟩
    rw [(isOpen_Ioi.prod isOpen_univ).nhdsWithin_eq ⟨ht₀, mem_univ x₀⟩] at hge
    obtain ⟨δ_touch, hδ_touch_pos, hball_touch⟩ := Metric.mem_nhds_iff.mp hge
    refine supersolution_of_near_inf_piecewise hH₀_cont st.hv_smooth.continuous hA_cont hAinv
      st.hA_psd hH₀_ub ht₀ hφ B₀ ⟨δ_touch, hδ_touch_pos, fun η hη ↦ ?_⟩
    have hS_ne : ((fun γ : ℝ → EuclideanSpace ℝ ι ↦ S₀ (γ 0) + pathAction H₀ st.v st.A 0 t₀ γ) ''
        {γ | ∃ y₀, IsPiecewiseAdmissiblePathOn st.v st.A 0 t₀ y₀ x₀ γ}).Nonempty :=
      ⟨_, ⟨fun s ↦ st.flow s t₀ x₀,
        ⟨st.flow 0 t₀ x₀, flow_isPiecewiseAdmissiblePathOn st ht₀.le x₀⟩, rfl⟩⟩
    obtain ⟨_, ⟨γ, ⟨y₀, hγ⟩, rfl⟩, hact_lt⟩ := exists_lt_of_csInf_lt hS_ne
      (by rw [← piecewiseControlValueFunction_def]; linarith [heq, hη] : sInf _ < φ t₀ x₀ + η)
    refine ⟨y₀, γ, hγ, by linarith [hact_lt, hS₀_lb (γ 0)], fun h hh hb ↦ ?_⟩
    have hth_pos : 0 < t₀ - h := sub_pos.mpr hh.2
    have hadd_act := piecewise_pathAction_split hH₀_cont st.hv_smooth.continuous hAinv hth_pos.le
      (by linarith [hh.1] : t₀ - h ≤ t₀) hγ
    have hV_left_le : V (t₀ - h) (γ (t₀ - h)) ≤
        S₀ (γ 0) + pathAction H₀ st.v st.A 0 (t₀ - h) γ := by
      rw [show V (t₀ - h) (γ (t₀ - h)) = _ from piecewiseControlValueFunction_def ..]
      exact csInf_le (control_set_bddBelow st hH₀_cont hAinv hH₀_ub hS₀_lb hth_pos.le _)
        ⟨γ, ⟨γ 0, isPiecewiseAdmissiblePathOn_restrict le_rfl hth_pos.le
          (by linarith [hh.1] : t₀ - h ≤ t₀) hγ⟩, rfl⟩
    have hbt : φ (t₀ - h) (γ (t₀ - h)) ≤ V (t₀ - h) (γ (t₀ - h)) := hball_touch hb
    dsimp only [H₀] at hact_lt hV_left_le; linarith

end PiecewiseControlValue

/-! ### Section 6: Non-Vacuous Degenerate Rank-1 Bounded-`ρ` Witness -/

section DegenerateWitness

private lemma hasGradientAt_witness_H0 (y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log (2 + Real.cos (z 0)))
      ((-Real.sin (y 0) / (2 + Real.cos (y 0))) • EuclideanSpace.single 0 1) y := by
  have hpos : 0 < 2 + Real.cos (y 0) := by linarith [Real.neg_one_le_cos (y 0)]
  have hlog : HasDerivAt (fun r : ℝ ↦ Real.log (2 + Real.cos r))
      (-Real.sin (y 0) / (2 + Real.cos (y 0))) (y 0) := by
    simpa [div_eq_mul_inv, mul_comm] using
      ((by simpa using (Real.hasDerivAt_cos (y 0)).const_add 2 :
        HasDerivAt (fun r : ℝ ↦ 2 + Real.cos r) (-Real.sin (y 0)) (y 0)).log hpos.ne')
  have heqL : (toDual ℝ (EuclideanSpace ℝ (Fin 2)))
      ((-Real.sin (y 0) / (2 + Real.cos (y 0))) • EuclideanSpace.single 0 1) =
      (-Real.sin (y 0) / (2 + Real.cos (y 0))) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
    ext w; simp [toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [hasGradientAt_iff_hasFDerivAt, heqL]
  exact hlog.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt

/-- Non-vacuous rank-1 degenerate instance of `StandingAssumptions (Fin 2)` with bounded
invariant density `ρ(y) = 2 + cos(y₀) ≤ 3`, nontrivial `∇H⁽⁰⁾ ≠ 0`, and rank-1 singular
`A = diag(0, 1)`. -/
def boundedDegenerateRank1Witness : StandingAssumptions (Fin 2) where
  γ₀ := 1; hγ₀ := one_pos; ρ₀ := 1; hρ₀ := one_pos
  v := fun _ _ ↦ 0; hv_smooth := contDiff_const
  flow := fun _ _ y ↦ y; hflow_id := fun _ _ ↦ rfl; hflow_comp := fun _ _ _ _ ↦ rfl
  hflow_ode := fun s _ y ↦ hasDerivAt_const s y; hflow_smooth := contDiff_snd.comp contDiff_snd
  ρ := fun y ↦ 2 + Real.cos (y 0)
  hρ_smooth := contDiff_const.add
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  hρ_pos := fun y ↦ by linarith [Real.neg_one_le_cos (y 0)]
  hliouville := fun t y ↦ by rw [spatialDivergence_def]; simp only [smul_zero]; simp
  A := fun _ _ ↦ Matrix.diagonal ![0, 1]; hA_smooth := fun _ _ ↦ contDiff_const
  hA_psd := fun _ _ ↦ Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  rankA := 1
  hA_rank := fun _ _ ↦ by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hset : (Finset.univ.filter fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) i ≠ 0) = {1} := by
      ext i; fin_cases i <;> simp
    rw [hset, Finset.card_singleton]
  hA_deg := fun t y ↦ by
    have hH : zeroOrderPotential 1 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 + Real.cos (z 0))
        (fun _ z ↦ z) t = fun z ↦ Real.log (2 + Real.cos (z 0)) := by
      ext z; simp [zeroOrderPotential_apply]
    rw [hH, (hasGradientAt_witness_H0 y).gradient]
    ext i; fin_cases i <;> simp [Matrix.toLpLin_apply]
  hA_transport := fun t y ↦ by
    have hM0 : driftJacobian (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) t y = 0 := by
      ext a b; rw [driftJacobian_apply, fderiv_const_apply]; simp
    ext i j
    simp only [matrixMaterialDeriv_apply, materialDeriv_apply, reducedJacobian_def,
      rotationalCompensator_def, hM0]; simp

/-- Non-vacuity and genuine degeneracy properties of `boundedDegenerateRank1Witness`,
instantiating both `isTimeDepHJERealSolutionOn_piecewiseTwoPointAction_of_standing` and
`isTimeDepHJSolutionOn_piecewiseControlValueFunction_of_standing` in the strictly degenerate
`r = 1 < 2`, `∇H⁽⁰⁾ ≠ 0` regime. -/
theorem boundedDegenerateRank1Witness_properties :
    let st := boundedDegenerateRank1Witness
    let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
    st.rankA = 1 ∧ st.rankA < Fintype.card (Fin 2) ∧ ¬ (st.A 0 0).PosDef ∧
      (∀ z, st.ρ z ≤ 3) ∧ (∃ y, gradient (H₀ 0) y ≠ 0) ∧
      (∀ y₀, IsTimeDepHJERealSolutionOn (quadContactPotential H₀ st.v st.A) (Ioi 0) univ
        (fun t y ↦ piecewiseTwoPointAction H₀ st.v st.A t y₀ y)) ∧
      (∀ (S₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (B₀ : ℝ), (∀ z, B₀ ≤ S₀ z) →
        IsTimeDepHJSolutionOn (quadContactPotential H₀ st.v st.A) (Ioi 0) univ
          (piecewiseControlValueFunction S₀ H₀ st.v st.A)) := by
  intro st H₀
  have hρ_ub : ∀ z, st.ρ z ≤ 3 := fun z ↦ by
    dsimp only [st, boundedDegenerateRank1Witness]; linarith [Real.cos_le_one (z 0)]
  refine ⟨by dsimp [st, boundedDegenerateRank1Witness],
    by dsimp [st, boundedDegenerateRank1Witness]; decide, ?_, hρ_ub, ?_,
    fun y₀ ↦ isTimeDepHJERealSolutionOn_piecewiseTwoPointAction_of_standing st hρ_ub y₀,
    fun S₀ B₀ hB₀ ↦ isTimeDepHJSolutionOn_piecewiseControlValueFunction_of_standing st hρ_ub hB₀⟩
  · intro hpd
    have hpos := hpd.2 (Finsupp.single_ne_zero.mpr (one_ne_zero (α := ℝ)) :
      Finsupp.single (0 : Fin 2) (1 : ℝ) ≠ 0)
    dsimp only [st, boundedDegenerateRank1Witness] at hpos; simp [Finsupp.sum_single_index] at hpos
  · refine ⟨EuclideanSpace.single 0 (Real.pi / 2), ?_⟩
    have hH : H₀ 0 = fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log (2 + Real.cos (z 0)) := by
      ext z; simp [H₀, st, boundedDegenerateRank1Witness, zeroOrderPotential_apply]
    rw [hH, (hasGradientAt_witness_H0 (EuclideanSpace.single 0 (Real.pi / 2))).gradient]
    intro h0; have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [Real.sin_pi_div_two, Real.cos_pi_div_two] at hval

end DegenerateWitness

end Papers.arxiv_2609_19679
end
