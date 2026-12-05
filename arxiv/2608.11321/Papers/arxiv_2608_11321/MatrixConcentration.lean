module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.Defs
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Independence.Basic

/-!
# Matrix Bernstein Concentration for the Centered Adjacency Matrix

Conditional and unconditional operator-norm concentration of `A - 𝔼[A | X, σ]` for the
block latent-space random graph model (`arXiv:2608.11321v1`, Section 3 Lemma `lem: MatrixBernstein`,
eqs. `eq:TrustyLion` and `eq:BlueTea`, and Appendix A.2 eq. `eq:CheekyBeetle`), proved under
standard Lean axioms via `Matrix.intrinsic_matrix_bernstein_norm`:

* `edgeSummand`: the centered symmetric edge matrix `Y(v, w)` for each upper-triangular pair
  `p = (v, w)` with `v < w`, satisfying `upperEdgesToAdj n e - condExpAdj M ρ z = ∑ p, Y(p)`,
  symmetry, `‖Y(p)‖ ≤ 1`, zero conditional mean, and diagonal conditional second moment summing
  to at most `(n * ρ) • 1` in Loewner order.
* `cond_matrixBernstein_tail` and `sample_matrixBernstein_tail`: conditional and unconditional
  tail inequalities with rate `4 * n * exp (-(t ^ 2 / 2) / (n * ρ + t / 3))`.
* `lem_matrixBernstein` and `lem_matrixBernstein_twoCluster`: convergence in probability
  `‖A - 𝔼[A | X, σ]‖ / (n * ρ_n) → 0` under superlogarithmic sparsity `ρ_n = ω(ln(n) / n)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2608_11321

/-! ### 1. Centered Edge Matrix Summands -/

/-- Symmetric elementary pair matrix `E(v, w)` with `1` at `(v, w)` and `(w, v)` and `0`
elsewhere. -/
private def pairBasis {n : ℕ} (p : UpperPair n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (1 : ℝ) else 0

/-- Centered symmetric matrix summand `Y(v, w)` for the upper-triangular vertex pair `p = (v, w)`
(`v < w`) and edge indicator `b` (`main.tex`, eq. `eq:TrustyLion`). -/
def edgeSummand {d k n : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → M.X × Fin k)
    (p : UpperPair n) (b : Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then
      (if b then (1 : ℝ) else 0) - (edgeProbI M hρ z p : ℝ)
    else 0

@[simp]
lemma edgeSummand_apply {d k n : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → M.X × Fin k)
    (p : UpperPair n) (b : Bool) (i j : Fin n) :
    edgeSummand M hρ z p b i j =
      if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then
        (if b then (1 : ℝ) else 0) - (edgeProbI M hρ z p : ℝ)
      else 0 := by
  rfl

private lemma edgeSummand_eq_smul {d k n : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → M.X × Fin k)
    (p : UpperPair n) (b : Bool) :
    edgeSummand M hρ z p b =
      ((if b then (1 : ℝ) else 0) - (edgeProbI M hρ z p : ℝ)) • pairBasis p := by
  ext i j
  simp only [edgeSummand_apply, Matrix.smul_apply, smul_eq_mul, pairBasis, Matrix.of_apply]
  by_cases h : (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1)
  · simp [h]
  · simp [h]

lemma edgeSummand_isSymm {d k n : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → M.X × Fin k)
    (p : UpperPair n) (b : Bool) : (edgeSummand M hρ z p b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, edgeSummand_apply]
  congr 1
  exact propext (by tauto)

/-- Decomposition `A - 𝔼[A | X, σ] = ∑_{v < w} Y(v, w)` (`main.tex`, eq. `eq:TrustyLion`). -/
theorem upperEdgesToAdj_sub_condExpAdj {d k n : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → M.X × Fin k) (e : UpperPair n → Bool) :
    upperEdgesToAdj n e - condExpAdj M ρ z =
      ∑ p : UpperPair n, edgeSummand M hρ z p (e p) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.sum_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · let q : UpperPair n := ⟨(i, j), hij⟩
    rw [Finset.sum_eq_single q]
    · simp only [q, upperEdgesToAdj_of_lt e hij, condExpAdj_apply, hij.ne, ↓reduceIte,
        edgeSummand_apply, true_and, true_or, edgeProbI_coe]
    · intro p _ hpq
      simp only [edgeSummand_apply]
      have hnot : ¬((i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
        · exact hpq rfl
        · exact absurd (h1 ▸ h2 ▸ p.2) (not_lt.mpr hij.le)
      simp [hnot]
    · intro hq; exact (hq (Finset.mem_univ q)).elim
  · rw [upperEdgesToAdj_diag, condExpAdj_apply]
    simp only [↓reduceIte, sub_self]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp only [edgeSummand_apply]
    have hnot : ¬((i = p.1.1 ∧ i = p.1.2) ∨ (i = p.1.2 ∧ i = p.1.1)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact p.2.ne (h1.symm.trans h2)
      · exact p.2.ne (h2.symm.trans h1)
    simp [hnot]
  · let q : UpperPair n := ⟨(j, i), hij⟩
    have hA : upperEdgesToAdj n e i j = upperEdgesToAdj n e j i := by
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun (upperEdgesToAdj_isSymm n e) j) i
    have hE : condExpAdj M ρ z i j = condExpAdj M ρ z j i := by
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun (condExpAdj_isSymm M ρ z) j) i
    rw [hA, hE, Finset.sum_eq_single q]
    · simp only [q, upperEdgesToAdj_of_lt e hij, condExpAdj_apply, hij.ne, ↓reduceIte,
        edgeSummand_apply, and_self, or_true, edgeProbI_coe]
    · intro p _ hpq
      simp only [edgeSummand_apply]
      have hnot : ¬((i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1)) := by
        rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
        · exact absurd (h1 ▸ h2 ▸ p.2) (not_lt.mpr hij.le)
        · exact hpq rfl
      simp [hnot]
    · intro hq; exact (hq (Finset.mem_univ q)).elim

/-- Square of a centered edge summand is diagonal with entries `(b - p_vw)^2` at `v` and `w`. -/
lemma edgeSummand_sq {d k n : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → M.X × Fin k)
    (p : UpperPair n) (b : Bool) :
    (edgeSummand M hρ z p b) ^ 2 =
      Matrix.diagonal fun i : Fin n ↦
        if i = p.1.1 ∨ i = p.1.2 then
          ((if b then (1 : ℝ) else 0) - (edgeProbI M hρ z p : ℝ)) ^ 2
        else 0 := by
  have hp_ne : p.1.1 ≠ p.1.2 := p.2.ne
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hi1 : i = p.1.1
  · subst hi1
    rw [Finset.sum_eq_single p.1.2]
    · simp only [edgeSummand_apply, true_and, true_or, ↓reduceIte, hp_ne.symm, false_and,
        false_or]
      by_cases hj : p.1.1 = j
      · subst hj
        simp [sq]
      · simp [hj, Ne.symm hj]
    · intro l _ hl
      simp only [edgeSummand_apply, true_and, hp_ne, false_and, or_false, hl, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hi2 : i = p.1.2
    · subst hi2
      rw [Finset.sum_eq_single p.1.1]
      · simp only [edgeSummand_apply, hp_ne.symm, false_and, true_and, or_true, ↓reduceIte]
        by_cases hj : p.1.2 = j
        · subst hj
          simp [sq]
        · simp [hj, Ne.symm hj, hp_ne]
      · intro l _ hl
        simp only [edgeSummand_apply, hp_ne.symm, false_and, true_and, false_or, hl, ↓reduceIte,
          zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hi1, hi2, or_self, ↓reduceIte, ite_self]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [edgeSummand_apply, hi1, hi2]

/-- Each centered edge summand has spectral norm at most `1`. -/
lemma norm_edgeSummand_le_one {d k n : ℕ} (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → M.X × Fin k)
    (p : UpperPair n) (b : Bool) :
    ‖edgeSummand M hρ z p b‖ ≤ 1 := by
  have : Nonempty (Fin n) := ⟨p.1.1⟩
  set Y := edgeSummand M hρ z p b
  have hY_symm : Y.IsSymm := edgeSummand_isSymm M hρ z p b
  have hY_sq_le : Y ^ 2 ≤ (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.le_iff, one_smul, edgeSummand_sq]
    have hdiag : (1 : Matrix (Fin n) (Fin n) ℝ) -
        Matrix.diagonal (fun i : Fin n ↦
          if i = p.1.1 ∨ i = p.1.2 then
            ((if b then (1 : ℝ) else 0) - (edgeProbI M hρ z p : ℝ)) ^ 2
          else 0) =
        Matrix.diagonal fun i : Fin n ↦
          1 - if i = p.1.1 ∨ i = p.1.2 then
            ((if b then (1 : ℝ) else 0) - (edgeProbI M hρ z p : ℝ)) ^ 2
          else 0 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    change 0 ≤ 1 - _
    by_cases hi : i = p.1.1 ∨ i = p.1.2
    · simp only [hi, ↓reduceIte]
      have hp0 : (0 : ℝ) ≤ (edgeProbI M hρ z p : ℝ) := (edgeProbI M hρ z p).2.1
      have hp1 : (edgeProbI M hρ z p : ℝ) ≤ 1 := (edgeProbI M hρ z p).2.2
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith
    · simp [hi]
  have hsq_eq : Yᴴ * Y = Y ^ 2 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hY_symm.eq, sq]
  have hnorm_sq : ‖Y‖ ^ 2 ≤ 1 := by
    rw [Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self Y,
      ← (Matrix.isHermitian_conjTranspose_mul_self Y).lambdaMax_eq_eigenvalues₀, hsq_eq]
    have hY2_symm : (Y ^ 2).IsSymm := by
      rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hY_symm.eq]
    exact (hY2_symm.lambdaMax_le_iff_le_smul_one 1).mpr hY_sq_le
  nlinarith [norm_nonneg Y]

private lemma card_incident_upperPair_le (n : ℕ) (i : Fin n) :
    (Finset.univ.filter fun p : UpperPair n ↦ i = p.1.1 ∨ i = p.1.2).card ≤ n := by
  let s := Finset.univ.filter fun p : UpperPair n ↦ i = p.1.1 ∨ i = p.1.2
  let f : UpperPair n → Fin n := fun p ↦ if p.1.1 = i then p.1.2 else p.1.1
  have hinj : Set.InjOn f (s : Set (UpperPair n)) := by
    intro p hp q hq hfg
    simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    apply Subtype.ext
    apply Prod.ext
    · by_cases hp1 : p.1.1 = i <;> by_cases hq1 : q.1.1 = i
      · exact hp1.trans hq1.symm
      · exfalso
        have hq2 : q.1.2 = i := (hq.resolve_left (Ne.symm hq1)).symm
        have heq : p.1.2 = q.1.1 := by simpa [f, hp1, hq1] using hfg
        have hlt1 : i < p.1.2 := hp1 ▸ p.2
        have hlt2 : q.1.1 < i := hq2 ▸ q.2
        exact lt_asymm hlt1 (heq ▸ hlt2)
      · exfalso
        have hp2 : p.1.2 = i := (hp.resolve_left (Ne.symm hp1)).symm
        have heq : p.1.1 = q.1.2 := by simpa [f, hp1, hq1] using hfg
        have hlt1 : p.1.1 < i := hp2 ▸ p.2
        have hlt2 : i < q.1.2 := hq1 ▸ q.2
        exact lt_asymm hlt1 (heq.symm ▸ hlt2)
      · simpa [f, hp1, hq1] using hfg
    · by_cases hp1 : p.1.1 = i <;> by_cases hq1 : q.1.1 = i
      · simpa [f, hp1, hq1] using hfg
      · exfalso
        have hq2 : q.1.2 = i := (hq.resolve_left (Ne.symm hq1)).symm
        have heq : p.1.2 = q.1.1 := by simpa [f, hp1, hq1] using hfg
        have hlt1 : i < p.1.2 := hp1 ▸ p.2
        have hlt2 : q.1.1 < i := hq2 ▸ q.2
        exact lt_asymm hlt1 (heq ▸ hlt2)
      · exfalso
        have hp2 : p.1.2 = i := (hp.resolve_left (Ne.symm hp1)).symm
        have heq : p.1.1 = q.1.2 := by simpa [f, hp1, hq1] using hfg
        have hlt1 : p.1.1 < i := hp2 ▸ p.2
        have hlt2 : i < q.1.2 := hq1 ▸ q.2
        exact lt_asymm hlt1 (heq.symm ▸ hlt2)
      · have hp2 : p.1.2 = i := (hp.resolve_left (Ne.symm hp1)).symm
        have hq2 : q.1.2 = i := (hq.resolve_left (Ne.symm hq1)).symm
        exact hp2.trans hq2.symm
  calc s.card = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

/-! ### 2. Measurability of the Matrix Spectral Norm -/

/-- The L2 operator norm on real `n × n` matrices is measurable with respect to the canonical
entrywise Borel measurable structure. -/
lemma measurable_l2OpNorm_matrix (n : ℕ) :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖A‖) :=
  continuous_norm.measurable

/-- Measurability of `ω ↦ ‖S.A n ω - condExpAdj M (ρ n) (S.Z n ω)‖` for any model sample. -/
lemma measurable_norm_sub_condExpAdj {d k : ℕ} {M : MultiClusterModel d k} {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) (n : ℕ) :
    Measurable fun ω : Ω n ↦ ‖S.A n ω - condExpAdj M (ρ n) (S.Z n ω)‖ :=
  (measurable_l2OpNorm_matrix n).comp
    ((S.h_meas_A n).sub ((measurable_condExpAdj M (ρ n) n).comp (S.measurable_Z n)))

/-! ### 3. Conditional and Unconditional Matrix Bernstein Inequalities (`lem: MatrixBernstein`) -/

private lemma integral_edgeBitsMeasure_eval {d k n : ℕ} (M : MultiClusterModel d k)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → M.X × Fin k) (p : UpperPair n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Bool → E) :
    ∫ e, f (e p) ∂(edgeBitsMeasure M hρ n z) =
      ∫ b : Bool, f b ∂(bernoulliMeasure true false (edgeProbI M hρ z p)) := by
  let μi : UpperPair n → Measure Bool :=
    fun q ↦ bernoulliMeasure true false (edgeProbI M hρ z q)
  have : ∀ q : UpperPair n, IsProbabilityMeasure (μi q) := fun q ↦ ⟨by
    rw [bernoulliMeasure_apply_of_mem_of_mem _ MeasurableSet.univ (Set.mem_univ _)
      (Set.mem_univ _)]⟩
  have hmp : MeasurePreserving (Function.eval p) (Measure.pi μi) (μi p) :=
    MeasureTheory.measurePreserving_eval μi p
  rw [edgeBitsMeasure_def]
  exact (integral_map (measurable_pi_apply p).aemeasurable
    StronglyMeasurable.of_discrete.aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])

private lemma integral_bernoulli_edgeSummand {d k n : ℕ} (M : MultiClusterModel d k)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → M.X × Fin k) (p : UpperPair n) :
    ∫ b : Bool, edgeSummand M hρ z p b ∂(bernoulliMeasure true false (edgeProbI M hρ z p)) =
      0 := by
  let q := edgeProbI M hρ z p
  have : IsProbabilityMeasure (bernoulliMeasure true false q) := ⟨by
    rw [bernoulliMeasure_apply_of_mem_of_mem _ MeasurableSet.univ (Set.mem_univ _)
      (Set.mem_univ _)]⟩
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have ht : (bernoulliMeasure true false q).real {true} = (q : ℝ) := by
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    simp
  have hf : (bernoulliMeasure true false q).real {false} = 1 - (q : ℝ) := by
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    simp [unitInterval.coe_symm_eq]
  rw [ht, hf, edgeSummand_eq_smul, edgeSummand_eq_smul]
  simp only [↓reduceIte, Bool.false_eq_true, smul_smul]
  rw [← add_smul]
  convert zero_smul ℝ (pairBasis p) using 2
  ring

private lemma integral_bernoulli_edgeSummand_sq {d k n : ℕ} (M : MultiClusterModel d k)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → M.X × Fin k) (p : UpperPair n) :
    ∫ b : Bool, (edgeSummand M hρ z p b) ^ 2
        ∂(bernoulliMeasure true false (edgeProbI M hρ z p)) =
      Matrix.diagonal fun i : Fin n ↦
        if i = p.1.1 ∨ i = p.1.2 then
          (edgeProbI M hρ z p : ℝ) * (1 - (edgeProbI M hρ z p : ℝ))
        else 0 := by
  let q := edgeProbI M hρ z p
  have : IsProbabilityMeasure (bernoulliMeasure true false q) := ⟨by
    rw [bernoulliMeasure_apply_of_mem_of_mem _ MeasurableSet.univ (Set.mem_univ _)
      (Set.mem_univ _)]⟩
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have ht : (bernoulliMeasure true false q).real {true} = (q : ℝ) := by
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    simp
  have hf : (bernoulliMeasure true false q).real {false} = 1 - (q : ℝ) := by
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    simp [unitInterval.coe_symm_eq]
  rw [ht, hf, edgeSummand_sq, edgeSummand_sq]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = p.1.1 ∨ i = p.1.2
    · simp only [↓reduceIte, hi, Bool.false_eq_true]
      ring
    · simp [hi]
  · simp [hij]

/-- Conditional Matrix Bernstein inequality (`main.tex`, eq. `eq:BlueTea` with Tropp's intrinsic
dimension bound `4 n` in place of `2 n`). -/
theorem cond_matrixBernstein_tail {d k n : ℕ} (hn : 1 ≤ n) (M : MultiClusterModel d k) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → M.X × Fin k) {t : ℝ} (ht : 0 ≤ t) :
    (edgeBitsMeasure M hρ n z).real
        {e : UpperPair n → Bool | t ≤ ‖upperEdgesToAdj n e - condExpAdj M ρ z‖} ≤
      4 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) / ((n : ℝ) * ρ + t / 3)) := by
  have hprob : IsProbabilityMeasure (edgeBitsMeasure M hρ n z) :=
    isProbabilityMeasure_edgeBitsMeasure M hρ n z
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : Real.exp (-(0 ^ 2 / 2) / ((n : ℝ) * ρ + 0 / 3)) = 1 := by simp
    rw [hexp, mul_one]
    calc (edgeBitsMeasure M hρ n z).real _
        ≤ (edgeBitsMeasure M hρ n z).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ 4 * (n : ℝ) := by linarith
  · have : ∀ p : UpperPair n,
        IsProbabilityMeasure (bernoulliMeasure true false (edgeProbI M hρ z p)) := fun p ↦ by
      refine ⟨?_⟩
      rw [bernoulliMeasure_apply_of_mem_of_mem _ MeasurableSet.univ (Set.mem_univ _)
        (Set.mem_univ _)]
    let μi : UpperPair n → Measure Bool :=
      fun p ↦ bernoulliMeasure true false (edgeProbI M hρ z p)
    let Z : UpperPair n → (UpperPair n → Bool) → Matrix (Fin n) (Fin n) ℝ :=
      fun p e ↦ edgeSummand M hρ z p (e p)
    have hZ_ind : iIndepFun Z (edgeBitsMeasure M hρ n z) := by
      rw [edgeBitsMeasure_def]
      exact ProbabilityTheory.iIndepFun_pi (μ := μi) (X := fun p b ↦ edgeSummand M hρ z p b)
        fun p ↦ (measurable_of_finite _).aemeasurable
    have hZ_meas : ∀ p, AEMeasurable (Z p) (edgeBitsMeasure M hρ n z) := fun p ↦
      ((measurable_of_finite (fun b : Bool ↦ edgeSummand M hρ z p b)).comp
        (measurable_pi_apply p)).aemeasurable
    have hZ_symm : ∀ p ∈ (Finset.univ : Finset (UpperPair n)),
        ∀ᵐ e ∂(edgeBitsMeasure M hρ n z), (Z p e).IsSymm :=
      fun p _ ↦ Filter.Eventually.of_forall fun e ↦ edgeSummand_isSymm M hρ z p (e p)
    have hZ_mean : ∀ p ∈ (Finset.univ : Finset (UpperPair n)),
        ∫ e, Z p e ∂(edgeBitsMeasure M hρ n z) = 0 := by
      intro p _
      rw [show ∫ e, Z p e ∂(edgeBitsMeasure M hρ n z) =
          ∫ e, edgeSummand M hρ z p (e p) ∂(edgeBitsMeasure M hρ n z) from rfl,
        integral_edgeBitsMeasure_eval M hρ z p (fun b ↦ edgeSummand M hρ z p b)]
      exact integral_bernoulli_edgeSummand M hρ z p
    have hZ_bdd : ∀ p ∈ (Finset.univ : Finset (UpperPair n)),
        ∀ᵐ e ∂(edgeBitsMeasure M hρ n z), ‖Z p e‖ ≤ 1 :=
      fun p _ ↦ Filter.Eventually.of_forall fun e ↦ norm_edgeSummand_le_one M hρ z p (e p)
    let V : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ) * ρ) • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hV_diag : V = Matrix.diagonal (fun _ : Fin n ↦ (n : ℝ) * ρ) := by
      ext i j; by_cases hij : i = j <;> simp [V, hij]
    have hV : V.PosSemidef := by
      rw [hV_diag]
      exact Matrix.PosSemidef.diagonal fun _ ↦ mul_nonneg (Nat.cast_nonneg n) hρ.1
    have hV_le : ∑ p : UpperPair n, ∫ e, (Z p e) ^ 2 ∂(edgeBitsMeasure M hρ n z) ≤ V := by
      have hsum_eq : ∑ p : UpperPair n, ∫ e, (Z p e) ^ 2 ∂(edgeBitsMeasure M hρ n z) =
          Matrix.diagonal fun i : Fin n ↦
            ∑ p : UpperPair n,
              if i = p.1.1 ∨ i = p.1.2 then
                (edgeProbI M hρ z p : ℝ) * (1 - (edgeProbI M hρ z p : ℝ))
              else 0 := by
        have hterm : ∀ p : UpperPair n, ∫ e, (Z p e) ^ 2 ∂(edgeBitsMeasure M hρ n z) =
            Matrix.diagonal fun i : Fin n ↦
              if i = p.1.1 ∨ i = p.1.2 then
                (edgeProbI M hρ z p : ℝ) * (1 - (edgeProbI M hρ z p : ℝ))
              else 0 := fun p ↦ by
          rw [show ∫ e, (Z p e) ^ 2 ∂(edgeBitsMeasure M hρ n z) =
              ∫ e, (edgeSummand M hρ z p (e p)) ^ 2 ∂(edgeBitsMeasure M hρ n z) from rfl,
            integral_edgeBitsMeasure_eval M hρ z p (fun b ↦ (edgeSummand M hρ z p b) ^ 2)]
          exact integral_bernoulli_edgeSummand_sq M hρ z p
        simp_rw [hterm]
        ext i j
        rw [Matrix.sum_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [Matrix.le_iff, hV_diag, hsum_eq]
      have hdiff : Matrix.diagonal (fun _ : Fin n ↦ (n : ℝ) * ρ) -
          Matrix.diagonal (fun i : Fin n ↦ ∑ p : UpperPair n,
            if i = p.1.1 ∨ i = p.1.2 then
              (edgeProbI M hρ z p : ℝ) * (1 - (edgeProbI M hρ z p : ℝ))
            else 0) =
          Matrix.diagonal fun i : Fin n ↦ (n : ℝ) * ρ - ∑ p : UpperPair n,
            if i = p.1.1 ∨ i = p.1.2 then
              (edgeProbI M hρ z p : ℝ) * (1 - (edgeProbI M hρ z p : ℝ))
            else 0 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiff]
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      change 0 ≤ (n : ℝ) * ρ - ∑ p : UpperPair n, _
      let s_inc := Finset.univ.filter fun p : UpperPair n ↦ i = p.1.1 ∨ i = p.1.2
      have hsum_le : (∑ p : UpperPair n, if i = p.1.1 ∨ i = p.1.2 then
            (edgeProbI M hρ z p : ℝ) * (1 - (edgeProbI M hρ z p : ℝ)) else 0) ≤
          (n : ℝ) * ρ := by
        calc ∑ p : UpperPair n, (if i = p.1.1 ∨ i = p.1.2 then
                (edgeProbI M hρ z p : ℝ) * (1 - (edgeProbI M hρ z p : ℝ)) else 0)
            = ∑ p ∈ s_inc, (edgeProbI M hρ z p : ℝ) * (1 - (edgeProbI M hρ z p : ℝ)) := by
              rw [Finset.sum_filter]
          _ ≤ ∑ _ ∈ s_inc, ρ := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hp0 : (0 : ℝ) ≤ (edgeProbI M hρ z p : ℝ) := (edgeProbI M hρ z p).2.1
              have hp1 : (edgeProbI M hρ z p : ℝ) ≤ 1 := (edgeProbI M hρ z p).2.2
              have hp_le : (edgeProbI M hρ z p : ℝ) ≤ ρ := by
                rw [edgeProbI_coe]
                exact mul_le_of_le_one_right hρ.1 (M.blockKernel_le_one _ _)
              nlinarith
          _ = (s_inc.card : ℝ) * ρ := by simp
          _ ≤ (n : ℝ) * ρ := by
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast card_incident_upperPair_le n i) hρ.1
      linarith
    have hbern := Matrix.intrinsic_matrix_bernstein_norm hZ_ind hZ_meas
      (s_idx := Finset.univ) zero_le_one hZ_symm hZ_mean hZ_bdd hV hV_le ht (Or.inl ht_pos)
    have hevent : {e : UpperPair n → Bool | t ≤ ‖upperEdgesToAdj n e - condExpAdj M ρ z‖} =
        {e : UpperPair n → Bool | t ≤ ‖∑ p : UpperPair n, Z p e‖} := by
      ext e
      simp only [Set.mem_ofPred_eq]
      dsimp only [Z]
      rw [upperEdgesToAdj_sub_condExpAdj M hρ z e]
    rw [one_mul] at hbern
    have hdim : V.intrinsicDim ≤ (n : ℝ) := by
      simpa using hV.intrinsicDim_le_card
    have hVnorm : ‖V‖ ≤ (n : ℝ) * ρ := by
      have hnn : 0 ≤ (n : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg n) hρ.1
      calc ‖V‖ = |(n : ℝ) * ρ| * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
            simp [V, norm_smul, Real.norm_eq_abs]
        _ = (n : ℝ) * ρ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
            rw [abs_of_nonneg hnn]
        _ ≤ (n : ℝ) * ρ * 1 :=
            mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hnn
        _ = (n : ℝ) * ρ := mul_one _
    have hexp_le : Real.exp (-(t ^ 2 / 2) / (‖V‖ + t / 3)) ≤
        Real.exp (-(t ^ 2 / 2) / ((n : ℝ) * ρ + t / 3)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      have hden1 : 0 < ‖V‖ + t / 3 := by linarith [norm_nonneg V]
      exact div_le_div_of_nonneg_left (by positivity) hden1 (by linarith)
    rw [hevent]
    calc (edgeBitsMeasure M hρ n z).real {e | t ≤ ‖∑ p : UpperPair n, Z p e‖}
        ≤ 4 * V.intrinsicDim * Real.exp (-(t ^ 2 / 2) / (‖V‖ + t / 3)) := hbern
      _ ≤ 4 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) / ((n : ℝ) * ρ + t / 3)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hdim (by norm_num)) hexp_le
            (Real.exp_pos _).le (by positivity)

/-- Unconditional Matrix Bernstein tail inequality for any `BlockLatentSpaceSample`. -/
theorem sample_matrixBernstein_tail {d k : ℕ} {M : MultiClusterModel d k} {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (S.prob n).real {ω : Ω n | t ≤ ‖S.A n ω - condExpAdj M (ρ n) (S.Z n ω)‖} ≤
      4 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) / ((n : ℝ) * ρ n + t / 3)) := by
  have : IsProbabilityMeasure (S.prob n) := S.instProb n
  have : IsProbabilityMeasure (latentClusterPiMeasure M n) :=
    isProbabilityMeasure_latentClusterPiMeasure M n
  have : IsMarkovKernel (edgeKernel M (hρ n) n) := isMarkovKernel_edgeKernel M (hρ n) n
  let E : Set ((Fin n → M.X × Fin k) × Matrix (Fin n) (Fin n) ℝ) :=
    {p | t ≤ ‖p.2 - condExpAdj M (ρ n) p.1‖}
  have hE_meas : MeasurableSet E := by
    have hnorm : Measurable fun p : (Fin n → M.X × Fin k) × Matrix (Fin n) (Fin n) ℝ ↦
        ‖p.2 - condExpAdj M (ρ n) p.1‖ :=
      (measurable_l2OpNorm_matrix n).comp
        (measurable_snd.sub ((measurable_condExpAdj M (ρ n) n).comp measurable_fst))
    exact hnorm measurableSet_Ici
  have hset : {ω : Ω n | t ≤ ‖S.A n ω - condExpAdj M (ρ n) (S.Z n ω)‖} =
      {ω : Ω n | (S.Z n ω, S.A n ω) ∈ E} := rfl
  let B : ℝ := 4 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) / ((n : ℝ) * ρ n + t / 3))
  have hB_nn : 0 ≤ B := by positivity
  have hmeas_eq : S.prob n {ω | (S.Z n ω, S.A n ω) ∈ E} =
      jointModelMeasure M (hρ n) n E := S.prob_preimage_eq n hE_meas
  have hle_enn : S.prob n {ω | (S.Z n ω, S.A n ω) ∈ E} ≤ ENNReal.ofReal B := by
    rw [hmeas_eq, jointModelMeasure_def, Measure.compProd_apply hE_meas]
    calc ∫⁻ z, edgeKernel M (hρ n) n z (Prod.mk z ⁻¹' E) ∂(latentClusterPiMeasure M n)
        ≤ ∫⁻ _, ENNReal.ofReal B ∂(latentClusterPiMeasure M n) := by
          refine lintegral_mono fun z ↦ ?_
          rw [edgeKernel_apply,
            Measure.map_apply (measurable_upperEdgesToAdj n) (measurable_prodMk_left hE_meas)]
          have hcond := cond_matrixBernstein_tail hn M (hρ n) z ht
          have hpre : upperEdgesToAdj n ⁻¹' (Prod.mk z ⁻¹' E) =
              {e : UpperPair n → Bool | t ≤ ‖upperEdgesToAdj n e - condExpAdj M (ρ n) z‖} := rfl
          rw [hpre]
          have : IsProbabilityMeasure (edgeBitsMeasure M (hρ n) n z) :=
            isProbabilityMeasure_edgeBitsMeasure M (hρ n) n z
          rw [← ENNReal.ofReal_toReal (measure_ne_top (edgeBitsMeasure M (hρ n) n z) _)]
          exact ENNReal.ofReal_le_ofReal hcond
      _ = ENNReal.ofReal B := by simp
  rw [hset, measureReal_def]
  exact ((ENNReal.toReal_le_toReal (measure_ne_top (S.prob n) _)
    ENNReal.ofReal_ne_top).mpr hle_enn).trans_eq (ENNReal.toReal_ofReal hB_nn)

/-- Lemma `lem: MatrixBernstein` (`main.tex`, Section 3 & Appendix A.2 eq. `eq:CheekyBeetle`):
under `ρ_n = ω(ln(n) / n)`, `‖A - 𝔼[A | X, σ]‖ / (n ρ_n) → 0` in probability. -/
theorem lem_matrixBernstein {d k : ℕ} {M : MultiClusterModel d k} {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω) :
    TendstoInProb S.prob
      (fun n ω ↦ ‖S.A n ω - condExpAdj M (ρ n) (S.Z n ω)‖ / ((n : ℝ) * ρ n)) 0 := by
  rw [tendstoInProb_iff]
  intro ε hε
  let c : ℝ := ε ^ 2 / (2 * (1 + ε / 3))
  have hc_pos : 0 < c := by positivity
  have hbound_zero : Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  have hlog_ratio : ∀ᶠ n : ℕ in atTop, 2 / c ≤ (n : ℝ) * ρ n / Real.log n :=
    (isSuperLogSparsity_iff.mp h_sparsity).eventually (eventually_ge_atTop (2 / c))
  filter_upwards [eventually_ge_atTop 2, h_sparsity.eventually_pos, hlog_ratio]
    with n hn2 hρn hrat
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnr_pos : 0 < (n : ℝ) * ρ n := mul_pos hn_pos hρn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hevent : {ω : Ω n | ε ≤ |‖S.A n ω - condExpAdj M (ρ n) (S.Z n ω)‖ / ((n : ℝ) * ρ n) - 0|} =
      {ω : Ω n | ε * ((n : ℝ) * ρ n) ≤ ‖S.A n ω - condExpAdj M (ρ n) (S.Z n ω)‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hnr_pos.le),
      le_div_iff₀ hnr_pos]
  rw [hevent]
  have htail := sample_matrixBernstein_tail S hn1 (t := ε * ((n : ℝ) * ρ n))
    (mul_nonneg hε.le hnr_pos.le)
  have hexp_eq : -((ε * ((n : ℝ) * ρ n)) ^ 2 / 2) /
      ((n : ℝ) * ρ n + ε * ((n : ℝ) * ρ n) / 3) = -c * ((n : ℝ) * ρ n) := by
    dsimp only [c]
    field_simp [hnr_pos.ne']
  have h2log : 2 * Real.log (n : ℝ) ≤ c * ((n : ℝ) * ρ n) := by
    have hmul := (le_div_iff₀ hlog_pos).mp hrat
    have := mul_le_mul_of_nonneg_left hmul hc_pos.le
    calc 2 * Real.log (n : ℝ) = c * (2 / c * Real.log (n : ℝ)) := by field_simp [hc_pos.ne']
      _ ≤ c * ((n : ℝ) * ρ n) := this
  have hexp_bound : 4 * (n : ℝ) * Real.exp (-c * ((n : ℝ) * ρ n)) ≤ 4 / (n : ℝ) := by
    have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
    have hn_inv : Real.exp (-Real.log (n : ℝ)) = (n : ℝ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hn_pos]
    calc 4 * (n : ℝ) * Real.exp (-c * ((n : ℝ) * ρ n))
        = 4 * (Real.exp (Real.log (n : ℝ)) * Real.exp (-c * ((n : ℝ) * ρ n))) := by
          nth_rw 1 [hn_exp]
          rw [mul_assoc]
      _ = 4 * Real.exp (Real.log (n : ℝ) + (-c * ((n : ℝ) * ρ n))) := by
          rw [Real.exp_add]
      _ ≤ 4 * Real.exp (-Real.log (n : ℝ)) := by
          gcongr; linarith
      _ = 4 / (n : ℝ) := by rw [hn_inv, div_eq_mul_inv]
  rw [hexp_eq] at htail
  exact htail.trans hexp_bound

/-- Two-cluster specialization of Lemma `lem: MatrixBernstein`. -/
theorem lem_matrixBernstein_twoCluster {d : ℕ} {M : TwoClusterModel d} {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M.toMultiCluster ρ hρ Ω) :
    TendstoInProb S.prob
      (fun n ω ↦ ‖S.A n ω - condExpAdj M.toMultiCluster (ρ n) (S.Z n ω)‖ / ((n : ℝ) * ρ n)) 0 :=
  lem_matrixBernstein h_sparsity S

end Papers.arxiv_2608_11321
