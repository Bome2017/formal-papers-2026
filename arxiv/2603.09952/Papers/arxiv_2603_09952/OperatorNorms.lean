module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihan Xu, Jiajin Li, Yiping Lu, "On the
   Width Scaling of Neural Optimizers Under Matrix Operator Norms I: Row/Column Normalization
   and Hyperparameter Transfer", arXiv:2603.09952 (v1), https://arxiv.org/abs/2603.09952.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2603_09952.MeanNorms

/-!
# Matrix Operator Norms and Normed Matrix Spaces (`arXiv:2603.09952v1`)

Formalization of classical `p → q`, mean-normalized `(p, mean) → (q, mean)`, and hybrid
`p → (q, mean)` matrix operator norms, the normed matrix spaces
`MeanMatrix p q m n` and `LpToMeanMatrix p q m n`, identity cross-layer mismatch vs.
mean-normalized compatibility, LayerNorm diagonal operator norms, and operator-norm monotonicity
across exponents (reusing `Matrix.frobInner` for `\label{eq:steep_descent}`).

## Main declarations

- `opNorm`, `meanOpNorm`, `lpToMeanOpNorm`: induced operator norms `‖D‖_{p → q}`,
  `‖D‖_{(p, mean) → (q, mean)}`, and `‖D‖_{p → (q, mean)}`.
- `MeanMatrix`, `meanMatrixToCLM`, `LpToMeanMatrix`, `lpToMeanMatrixToCLM`: normed matrix spaces
  carrying `meanOpNorm p q` and `lpToMeanOpNorm p q`.
- `opNorm_id_eq_rpow`, `meanOpNorm_id_eq_one`: identity mismatch `‖I‖_{q → p} = n^{1/p - 1/q}` vs.
  mean-normalized non-expansiveness `‖I‖_{(q, mean) → (p, mean)} = 1`.
- `meanOpNorm_mono_left_right`, `meanOpNorm_two_two_le_one_top`: exponent comparison
  `‖D‖_{(p₂, mean) → (q₁, mean)} ≤ ‖D‖_{(p₁, mean) → (q₂, mean)}` and the spectral-condition
  bound `‖D‖_{(2, mean) → (2, mean)} ≤ ‖D‖_{(1, mean) → ∞}`.
- `meanOpNorm_diagonal_eq_top`: LayerNorm diagonal operator norm
  `‖diag(v)‖_{(q, mean) → (q, mean)} = ‖v‖_∞`.
- `lpToMeanOpNorm_eq_rpow_mul_opNorm`, `lpToMeanOpNorm_one_q_eq_sup`: embedding-layer scaling
  `‖D‖_{p → (q, mean)} = m^{-1/q} ‖D‖_{p → q}` and column-max characterization of
  `‖D‖_{1 → (q, mean)}`.

## Source correspondence

- `\label{def:op_norm}`: `opNorm`, `meanOpNorm`, `lpToMeanOpNorm`, `opNorm_eq_sSup_div`,
  `opNorm_eq_sSup_sphere`, `meanOpNorm_eq_sSup_div`, `meanOpNorm_eq_sSup_sphere`
- Section `\label{section:playtogher}`: `opNorm_id_eq_rpow`, `meanOpNorm_id_eq_one`
- Section `\label{subsection:scaling}`: `meanOpNorm_two_two_le_one_top`
- Section `\label{section:adaptation}`: `meanOpNorm_diagonal_eq_top`,
  `lpToMeanOpNorm_eq_rpow_mul_opNorm`, `lpToMeanOpNorm_one_q_eq_sup`
-/

@[expose] public section

open Filter Finset Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2603_09952

section ClassicalAndMeanOpNorms

/-- Linear map `PiLp p (Fin n → ℝ) →ₗ[ℝ] PiLp q (Fin m → ℝ)` induced by `D`. -/
def toLpLinear (p q : ℝ≥0∞) {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) :
    PiLp p (fun _ : Fin n ↦ ℝ) →ₗ[ℝ] PiLp q (fun _ : Fin m ↦ ℝ) where
  toFun x := WithLp.toLp q (D *ᵥ x.ofLp)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]

@[simp]
theorem toLpLinear_apply (p q : ℝ≥0∞) {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    (x : PiLp p (fun _ : Fin n ↦ ℝ)) :
    (toLpLinear p q D x).ofLp = D *ᵥ x.ofLp := rfl

/-- Continuous linear map `PiLp p (Fin n → ℝ) →L[ℝ] PiLp q (Fin m → ℝ)` induced by `D`. -/
noncomputable def toLpCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) :
    PiLp p (fun _ : Fin n ↦ ℝ) →L[ℝ] PiLp q (fun _ : Fin m ↦ ℝ) :=
  (toLpLinear p q D).toContinuousLinearMap

@[simp]
theorem toLpCLM_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) (x : PiLp p (fun _ : Fin n ↦ ℝ)) :
    toLpCLM p q D x = WithLp.toLp q (D *ᵥ x.ofLp) := rfl

@[simp]
theorem toLpCLM_neg (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) :
    toLpCLM p q (-D) = -toLpCLM p q D := by
  ext x i
  simp [Matrix.neg_mulVec]

@[simp]
theorem toLpCLM_smul (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (c : ℝ) (D : Matrix (Fin m) (Fin n) ℝ) :
    toLpCLM p q (c • D) = c • toLpCLM p q D := by
  ext x i
  simp [Matrix.smul_mulVec]

/-- Matrix operator norm `‖D‖_{p → q}`. -/
noncomputable def opNorm (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖toLpCLM p q D‖

theorem opNorm_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) :
    opNorm p q D = ‖toLpCLM p q D‖ := rfl

theorem opNorm_nonneg (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ opNorm p q D :=
  norm_nonneg _

theorem opNorm_mul_vec_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ‖WithLp.toLp q (D *ᵥ x)‖ ≤ opNorm p q D * ‖WithLp.toLp p x‖ :=
  (toLpCLM p q D).le_opNorm (WithLp.toLp p x)

theorem opNorm_le_of_forall (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : Fin n → ℝ, ‖WithLp.toLp q (D *ᵥ x)‖ ≤ M * ‖WithLp.toLp p x‖) :
    opNorm p q D ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  simpa using h x.ofLp

theorem opNorm_eq_sSup_div (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) :
    opNorm p q D = sSup { r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧
      r = ‖WithLp.toLp q (D *ᵥ x)‖ / ‖WithLp.toLp p x‖ } := by
  set S := { r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = ‖WithLp.toLp q (D *ᵥ x)‖ / ‖WithLp.toLp p x‖ }
  rcases eq_or_ne n 0 with rfl | hn
  · have hD0 : toLpCLM p q D = 0 := by
      ext x i
      have hx0 : x = 0 := Subsingleton.elim _ _
      simp [hx0]
    have hS0 : S = ∅ := by
      ext r
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx
      exact absurd (Subsingleton.elim x 0) hx
    rw [opNorm_def, hD0, norm_zero, hS0, Real.sSup_empty]
  · have h1 : (fun _ : Fin n ↦ (1 : ℝ)) ≠ 0 :=
      fun h ↦ one_ne_zero (congrFun h ⟨0, Nat.pos_of_ne_zero hn⟩)
    have hne : S.Nonempty := ⟨_, _, h1, rfl⟩
    have hbdd : BddAbove S := ⟨opNorm p q D, fun r ⟨x, _, hr⟩ ↦ by
      rw [hr]
      exact div_le_of_le_mul₀ (norm_nonneg _) (opNorm_nonneg p q D) (opNorm_mul_vec_le p q D x)⟩
    have hsSup_nonneg : 0 ≤ sSup S :=
      (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_csSup hbdd ⟨_, h1, rfl⟩)
    apply le_antisymm
    · refine opNorm_le_of_forall p q D hsSup_nonneg fun x ↦ ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hxpos : 0 < ‖WithLp.toLp p x‖ :=
          norm_pos_iff.mpr fun h0 ↦ hx (funext fun i ↦ congrArg (fun v ↦ v.ofLp i) h0)
        rw [← div_le_iff₀ hxpos]
        exact le_csSup hbdd ⟨x, hx, rfl⟩
    · exact csSup_le hne fun r ⟨x, _, hr⟩ ↦ by
        rw [hr]
        exact div_le_of_le_mul₀ (norm_nonneg _) (opNorm_nonneg p q D) (opNorm_mul_vec_le p q D x)

theorem opNorm_eq_sSup_sphere (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) :
    opNorm p q D = sSup { r : ℝ | ∃ x : Fin n → ℝ, ‖WithLp.toLp p x‖ = 1 ∧
      r = ‖WithLp.toLp q (D *ᵥ x)‖ } := by
  rw [opNorm_def, ← ContinuousLinearMap.sSup_sphere_eq_norm]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.ofLp, mem_sphere_zero_iff_norm.mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨WithLp.toLp p x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩

/-- Linear map `MeanLp p n →ₗ[ℝ] MeanLp q m` induced by `D`. -/
def toMeanLinear (p q : ℝ≥0∞) {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) :
    MeanLp p n →ₗ[ℝ] MeanLp q m where
  toFun x := toMeanLp q (D *ᵥ x.toFun)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]

/-- Continuous linear map `MeanLp p n →L[ℝ] MeanLp q m` induced by `D`. -/
noncomputable def toMeanCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) :
    MeanLp p n →L[ℝ] MeanLp q m :=
  (toMeanLinear p q D).toContinuousLinearMap

@[simp]
theorem toMeanCLM_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) (x : MeanLp p n) :
    toMeanCLM p q D x = toMeanLp q (D *ᵥ x.toFun) := rfl

@[simp]
theorem toMeanCLM_zero (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    toMeanCLM p q (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext x i
  simp

@[simp]
theorem toMeanCLM_add (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    toMeanCLM p q (A + B) = toMeanCLM p q A + toMeanCLM p q B := by
  ext x i
  simp [Matrix.add_mulVec]

@[simp]
theorem toMeanCLM_neg (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    toMeanCLM p q (-A) = -toMeanCLM p q A := by
  ext x i
  simp [Matrix.neg_mulVec]

@[simp]
theorem toMeanCLM_sub (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    toMeanCLM p q (A - B) = toMeanCLM p q A - toMeanCLM p q B := by
  ext x i
  simp [Matrix.sub_mulVec]

@[simp]
theorem toMeanCLM_smul (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    toMeanCLM p q (c • A) = c • toMeanCLM p q A := by
  ext x i
  simp [Matrix.smul_mulVec]

theorem toMeanCLM_injective (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    Function.Injective (toMeanCLM p q (m := m) (n := n)) := by
  intro A B h
  ext i j
  have h1 := congrArg (fun f : MeanLp p n →L[ℝ] MeanLp q m ↦
    (f (toMeanLp p (Pi.single j (1 : ℝ)))).toFun i) h
  simpa [Matrix.mulVec_single] using h1

/-- Mean-normalized matrix operator norm `‖D‖_{(p, mean) → (q, mean)}`. -/
noncomputable def meanOpNorm (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖toMeanCLM p q D‖

theorem meanOpNorm_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) :
    meanOpNorm p q D = ‖toMeanCLM p q D‖ := rfl

theorem meanOpNorm_nonneg (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ meanOpNorm p q D :=
  norm_nonneg _

theorem meanOpNorm_mul_vec_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ‖toMeanLp q (D *ᵥ x)‖ ≤ meanOpNorm p q D * ‖toMeanLp p x‖ := by
  rw [meanOpNorm_def]
  exact (toMeanCLM p q D).le_opNorm (toMeanLp p x)

theorem meanOpNorm_le_of_forall (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : Fin n → ℝ, ‖toMeanLp q (D *ᵥ x)‖ ≤ M * ‖toMeanLp p x‖) :
    meanOpNorm p q D ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  rw [toMeanCLM_apply]
  exact h x.toFun

theorem meanOpNorm_eq_sSup_div (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) :
    meanOpNorm p q D = sSup { r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧
      r = ‖toMeanLp q (D *ᵥ x)‖ / ‖toMeanLp p x‖ } := by
  set S := { r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = ‖toMeanLp q (D *ᵥ x)‖ / ‖toMeanLp p x‖ }
  rcases eq_or_ne n 0 with rfl | hn
  · have hD0 : toMeanCLM p q D = 0 := by
      ext x i
      have hx0 : x.toFun = 0 := Subsingleton.elim _ _
      simp [hx0]
    have hS0 : S = ∅ := by
      ext r
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx
      exact absurd (Subsingleton.elim x 0) hx
    rw [meanOpNorm_def, hD0, norm_zero, hS0, Real.sSup_empty]
  · have h1 : (fun _ : Fin n ↦ (1 : ℝ)) ≠ 0 :=
      fun h ↦ one_ne_zero (congrFun h ⟨0, Nat.pos_of_ne_zero hn⟩)
    have hne : S.Nonempty := ⟨_, _, h1, rfl⟩
    have hbdd : BddAbove S := ⟨meanOpNorm p q D, fun r ⟨x, _, hr⟩ ↦ by
      rw [hr]
      exact div_le_of_le_mul₀ (norm_nonneg _) (meanOpNorm_nonneg p q D)
        (meanOpNorm_mul_vec_le p q D x)⟩
    have hsSup_nonneg : 0 ≤ sSup S :=
      (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_csSup hbdd ⟨_, h1, rfl⟩)
    apply le_antisymm
    · refine meanOpNorm_le_of_forall p q D hsSup_nonneg fun x ↦ ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hxpos : 0 < ‖toMeanLp p x‖ :=
          norm_pos_iff.mpr fun h0 ↦ hx (congrArg MeanLp.toFun h0)
        rw [← div_le_iff₀ hxpos]
        exact le_csSup hbdd ⟨x, hx, rfl⟩
    · exact csSup_le hne fun r ⟨x, _, hr⟩ ↦ by
        rw [hr]
        exact div_le_of_le_mul₀ (norm_nonneg _) (meanOpNorm_nonneg p q D)
          (meanOpNorm_mul_vec_le p q D x)

theorem meanOpNorm_eq_sSup_sphere (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) :
    meanOpNorm p q D = sSup { r : ℝ | ∃ x : Fin n → ℝ, ‖toMeanLp p x‖ = 1 ∧
      r = ‖toMeanLp q (D *ᵥ x)‖ } := by
  rw [meanOpNorm_def, ← ContinuousLinearMap.sSup_sphere_eq_norm]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.toFun, mem_sphere_zero_iff_norm.mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨toMeanLp p x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩

/-- Matrix space `ℝ^{m × n}` endowed with the `(p, mean) → (q, mean)` operator norm. -/
structure MeanMatrix (p q : ℝ≥0∞) (m n : ℕ) where
  /-- Underlying `m × n` real matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) ℝ

namespace MeanMatrix

@[ext]
theorem ext {p q : ℝ≥0∞} {m n : ℕ} {A B : MeanMatrix p q m n}
    (h : ∀ i j, A.toMatrix i j = B.toMatrix i j) : A = B := by
  cases A
  cases B
  congr
  exact Matrix.ext h

instance {p q : ℝ≥0∞} {m n : ℕ} : Zero (MeanMatrix p q m n) := ⟨⟨0⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : Add (MeanMatrix p q m n) :=
  ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : Neg (MeanMatrix p q m n) := ⟨fun A ↦ ⟨-A.toMatrix⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : Sub (MeanMatrix p q m n) :=
  ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : SMul ℕ (MeanMatrix p q m n) :=
  ⟨fun k A ↦ ⟨k • A.toMatrix⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : SMul ℤ (MeanMatrix p q m n) :=
  ⟨fun k A ↦ ⟨k • A.toMatrix⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : SMul ℝ (MeanMatrix p q m n) :=
  ⟨fun c A ↦ ⟨c • A.toMatrix⟩⟩

@[simp] theorem zero_toMatrix {p q : ℝ≥0∞} {m n : ℕ} :
    (0 : MeanMatrix p q m n).toMatrix = 0 := rfl
@[simp] theorem add_toMatrix {p q : ℝ≥0∞} {m n : ℕ} (A B : MeanMatrix p q m n) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := rfl
@[simp] theorem neg_toMatrix {p q : ℝ≥0∞} {m n : ℕ} (A : MeanMatrix p q m n) :
    (-A).toMatrix = -A.toMatrix := rfl
@[simp] theorem sub_toMatrix {p q : ℝ≥0∞} {m n : ℕ} (A B : MeanMatrix p q m n) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := rfl
@[simp] theorem smul_toMatrix {p q : ℝ≥0∞} {m n : ℕ} (c : ℝ) (A : MeanMatrix p q m n) :
    (c • A).toMatrix = c • A.toMatrix := rfl

instance {p q : ℝ≥0∞} {m n : ℕ} : AddCommGroup (MeanMatrix p q m n) :=
  Function.Injective.addCommGroup MeanMatrix.toMatrix
    (fun _ _ h ↦ MeanMatrix.ext (fun i j ↦ congrFun (congrFun h i) j))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {p q : ℝ≥0∞} {m n : ℕ} : Module ℝ (MeanMatrix p q m n) :=
  Function.Injective.module ℝ
    { toFun := MeanMatrix.toMatrix, map_add' := fun _ _ ↦ rfl, map_zero' := rfl }
    (fun _ _ h ↦ MeanMatrix.ext (fun i j ↦ congrFun (congrFun h i) j))
    (fun _ _ ↦ rfl)

noncomputable instance {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    Norm (MeanMatrix p q m n) where
  norm A := meanOpNorm p q A.toMatrix

theorem norm_def {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (A : MeanMatrix p q m n) :
    ‖A‖ = meanOpNorm p q A.toMatrix := rfl

theorem normSpaceCore (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m n : ℕ) :
    NormedSpace.Core ℝ (MeanMatrix p q m n) where
  norm_nonneg A := meanOpNorm_nonneg p q A.toMatrix
  norm_smul c A := by
    rw [norm_def, norm_def, smul_toMatrix, meanOpNorm_def, toMeanCLM_smul, norm_smul,
      meanOpNorm_def]
  norm_triangle A B := by
    rw [norm_def, norm_def, norm_def, add_toMatrix, meanOpNorm_def, toMeanCLM_add]
    exact norm_add_le _ _
  norm_eq_zero_iff A := by
    rw [norm_def, meanOpNorm_def, norm_eq_zero]
    constructor
    · intro h
      have hmat : A.toMatrix = 0 := toMeanCLM_injective p q (by simpa using h)
      ext i j
      exact congrFun (congrFun hmat i) j
    · intro h
      subst h
      simp

noncomputable instance {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    NormedAddCommGroup (MeanMatrix p q m n) :=
  NormedAddCommGroup.ofCore (normSpaceCore p q m n)

noncomputable instance {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    NormedSpace ℝ (MeanMatrix p q m n) :=
  NormedSpace.ofCore (normSpaceCore p q m n)

end MeanMatrix

/-- Canonical linear equivalence `MeanMatrix p q m n ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ`. -/
def meanMatrixEquiv (p q : ℝ≥0∞) (m n : ℕ) :
    MeanMatrix p q m n ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun := MeanMatrix.toMatrix
  invFun := MeanMatrix.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable instance {p q : ℝ≥0∞} {m n : ℕ} : FiniteDimensional ℝ (MeanMatrix p q m n) :=
  (meanMatrixEquiv p q m n).symm.finiteDimensional

/-- Continuous linear embedding sending `A : MeanMatrix p q m n` to `toMeanCLM p q A.toMatrix`. -/
noncomputable def meanMatrixToCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m n : ℕ) :
    MeanMatrix p q m n →L[ℝ] (MeanLp p n →L[ℝ] MeanLp q m) :=
  ({ toFun := fun A ↦ toMeanCLM p q A.toMatrix
     map_add' := fun A B ↦ by simp
     map_smul' := fun c A ↦ by simp } :
    MeanMatrix p q m n →ₗ[ℝ] (MeanLp p n →L[ℝ] MeanLp q m)).toContinuousLinearMap

@[simp]
theorem meanMatrixToCLM_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m n : ℕ)
    (A : MeanMatrix p q m n) (x : MeanLp p n) :
    meanMatrixToCLM p q m n A x = toMeanLp q (A.toMatrix *ᵥ x.toFun) := rfl

theorem norm_meanMatrixToCLM_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m n : ℕ) :
    ‖meanMatrixToCLM p q m n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  rw [one_mul]
  exact le_rfl

end ClassicalAndMeanOpNorms

section LpToMeanOpNorms

/-- Linear map `PiLp p (Fin n → ℝ) →ₗ[ℝ] MeanLp q m` induced by `D`. -/
def lpToMeanLinear (p q : ℝ≥0∞) {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) :
    PiLp p (fun _ : Fin n ↦ ℝ) →ₗ[ℝ] MeanLp q m where
  toFun x := toMeanLp q (D *ᵥ x.ofLp)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]

/-- Continuous linear map `PiLp p (Fin n → ℝ) →L[ℝ] MeanLp q m` induced by `D`. -/
noncomputable def lpToMeanCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) :
    PiLp p (fun _ : Fin n ↦ ℝ) →L[ℝ] MeanLp q m :=
  (lpToMeanLinear p q D).toContinuousLinearMap

@[simp]
theorem lpToMeanCLM_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) (x : PiLp p (fun _ : Fin n ↦ ℝ)) :
    lpToMeanCLM p q D x = toMeanLp q (D *ᵥ x.ofLp) := rfl

@[simp]
theorem lpToMeanCLM_zero (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    lpToMeanCLM p q (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext x i
  simp

@[simp]
theorem lpToMeanCLM_add (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    lpToMeanCLM p q (A + B) = lpToMeanCLM p q A + lpToMeanCLM p q B := by
  ext x i
  simp [Matrix.add_mulVec]

@[simp]
theorem lpToMeanCLM_neg (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    lpToMeanCLM p q (-A) = -lpToMeanCLM p q A := by
  ext x i
  simp [Matrix.neg_mulVec]

@[simp]
theorem lpToMeanCLM_smul (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    lpToMeanCLM p q (c • A) = c • lpToMeanCLM p q A := by
  ext x i
  simp [Matrix.smul_mulVec]

theorem lpToMeanCLM_injective (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    Function.Injective (lpToMeanCLM p q (m := m) (n := n)) := by
  intro A B h
  ext i j
  have h1 := congrArg (fun f : PiLp p (fun _ : Fin n ↦ ℝ) →L[ℝ] MeanLp q m ↦
    (f (WithLp.toLp p (Pi.single j (1 : ℝ)))).toFun i) h
  simpa [Matrix.mulVec_single] using h1

/-- Hybrid matrix operator norm `‖D‖_{p → (q, mean)}` (used for the input layer `W₁` in
`\label{eq:block_norm}` and Transformer embedding layers in `\label{section:adaptation}`). -/
noncomputable def lpToMeanOpNorm (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖lpToMeanCLM p q D‖

theorem lpToMeanOpNorm_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) :
    lpToMeanOpNorm p q D = ‖lpToMeanCLM p q D‖ := rfl

theorem lpToMeanOpNorm_nonneg (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ lpToMeanOpNorm p q D :=
  norm_nonneg _

theorem lpToMeanOpNorm_mul_vec_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ‖toMeanLp q (D *ᵥ x)‖ ≤ lpToMeanOpNorm p q D * ‖WithLp.toLp p x‖ := by
  rw [lpToMeanOpNorm_def]
  exact (lpToMeanCLM p q D).le_opNorm (WithLp.toLp p x)

theorem lpToMeanOpNorm_le_of_forall (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : Fin n → ℝ, ‖toMeanLp q (D *ᵥ x)‖ ≤ M * ‖WithLp.toLp p x‖) :
    lpToMeanOpNorm p q D ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  rw [lpToMeanCLM_apply]
  exact h x.ofLp

/-- Exact rescaling identity `‖D‖_{p → (q, mean)} = m^{-1/q} ‖D‖_{p → q}`. -/
theorem lpToMeanOpNorm_eq_rpow_mul_opNorm (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {m n : ℕ} [NeZero m] (D : Matrix (Fin m) (Fin n) ℝ) :
    lpToMeanOpNorm p q D = (m : ℝ) ^ (-(q.toReal)⁻¹) * opNorm p q D := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  set c : ℝ := (m : ℝ) ^ (-(q.toReal)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hm _
  apply le_antisymm
  · refine lpToMeanOpNorm_le_of_forall p q D (mul_nonneg hc_pos.le (opNorm_nonneg p q D)) fun x ↦ ?_
    rw [norm_toMeanLp_eq_mul_piLp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (opNorm_mul_vec_le p q D x) hc_pos.le
  · rw [← le_div_iff₀' hc_pos]
    refine opNorm_le_of_forall p q D (div_nonneg (lpToMeanOpNorm_nonneg p q D) hc_pos.le) fun x ↦ ?_
    have hx := lpToMeanOpNorm_mul_vec_le p q D x
    rw [norm_toMeanLp_eq_mul_piLp] at hx
    calc ‖WithLp.toLp q (D *ᵥ x)‖
        = c⁻¹ * (c * ‖WithLp.toLp q (D *ᵥ x)‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c⁻¹ * (lpToMeanOpNorm p q D * ‖WithLp.toLp p x‖) :=
          mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hc_pos.le)
      _ = lpToMeanOpNorm p q D / c * ‖WithLp.toLp p x‖ := by ring

/-- Matrix space `ℝ^{m × n}` endowed with the hybrid `p → (q, mean)` operator norm. -/
structure LpToMeanMatrix (p q : ℝ≥0∞) (m n : ℕ) where
  /-- Underlying `m × n` real matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) ℝ

namespace LpToMeanMatrix

@[ext]
theorem ext {p q : ℝ≥0∞} {m n : ℕ} {A B : LpToMeanMatrix p q m n}
    (h : ∀ i j, A.toMatrix i j = B.toMatrix i j) : A = B := by
  cases A
  cases B
  congr
  exact Matrix.ext h

instance {p q : ℝ≥0∞} {m n : ℕ} : Zero (LpToMeanMatrix p q m n) := ⟨⟨0⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : Add (LpToMeanMatrix p q m n) :=
  ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : Neg (LpToMeanMatrix p q m n) := ⟨fun A ↦ ⟨-A.toMatrix⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : Sub (LpToMeanMatrix p q m n) :=
  ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : SMul ℕ (LpToMeanMatrix p q m n) :=
  ⟨fun k A ↦ ⟨k • A.toMatrix⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : SMul ℤ (LpToMeanMatrix p q m n) :=
  ⟨fun k A ↦ ⟨k • A.toMatrix⟩⟩
instance {p q : ℝ≥0∞} {m n : ℕ} : SMul ℝ (LpToMeanMatrix p q m n) :=
  ⟨fun c A ↦ ⟨c • A.toMatrix⟩⟩

@[simp] theorem zero_toMatrix {p q : ℝ≥0∞} {m n : ℕ} :
    (0 : LpToMeanMatrix p q m n).toMatrix = 0 := rfl
@[simp] theorem add_toMatrix {p q : ℝ≥0∞} {m n : ℕ} (A B : LpToMeanMatrix p q m n) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := rfl
@[simp] theorem neg_toMatrix {p q : ℝ≥0∞} {m n : ℕ} (A : LpToMeanMatrix p q m n) :
    (-A).toMatrix = -A.toMatrix := rfl
@[simp] theorem sub_toMatrix {p q : ℝ≥0∞} {m n : ℕ} (A B : LpToMeanMatrix p q m n) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := rfl
@[simp] theorem smul_toMatrix {p q : ℝ≥0∞} {m n : ℕ} (c : ℝ) (A : LpToMeanMatrix p q m n) :
    (c • A).toMatrix = c • A.toMatrix := rfl

instance {p q : ℝ≥0∞} {m n : ℕ} : AddCommGroup (LpToMeanMatrix p q m n) :=
  Function.Injective.addCommGroup LpToMeanMatrix.toMatrix
    (fun _ _ h ↦ LpToMeanMatrix.ext (fun i j ↦ congrFun (congrFun h i) j))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {p q : ℝ≥0∞} {m n : ℕ} : Module ℝ (LpToMeanMatrix p q m n) :=
  Function.Injective.module ℝ
    { toFun := LpToMeanMatrix.toMatrix, map_add' := fun _ _ ↦ rfl, map_zero' := rfl }
    (fun _ _ h ↦ LpToMeanMatrix.ext (fun i j ↦ congrFun (congrFun h i) j))
    (fun _ _ ↦ rfl)

noncomputable instance {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    Norm (LpToMeanMatrix p q m n) where
  norm A := lpToMeanOpNorm p q A.toMatrix

theorem norm_def {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (A : LpToMeanMatrix p q m n) :
    ‖A‖ = lpToMeanOpNorm p q A.toMatrix := rfl

theorem normSpaceCore (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m n : ℕ) :
    NormedSpace.Core ℝ (LpToMeanMatrix p q m n) where
  norm_nonneg A := lpToMeanOpNorm_nonneg p q A.toMatrix
  norm_smul c A := by
    rw [norm_def, norm_def, smul_toMatrix, lpToMeanOpNorm_def, lpToMeanCLM_smul, norm_smul,
      lpToMeanOpNorm_def]
  norm_triangle A B := by
    rw [norm_def, norm_def, norm_def, add_toMatrix, lpToMeanOpNorm_def, lpToMeanCLM_add]
    exact norm_add_le _ _
  norm_eq_zero_iff A := by
    rw [norm_def, lpToMeanOpNorm_def, norm_eq_zero]
    constructor
    · intro h
      have hmat : A.toMatrix = 0 := lpToMeanCLM_injective p q (by simpa using h)
      ext i j
      exact congrFun (congrFun hmat i) j
    · intro h
      subst h
      simp

noncomputable instance {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    NormedAddCommGroup (LpToMeanMatrix p q m n) :=
  NormedAddCommGroup.ofCore (normSpaceCore p q m n)

noncomputable instance {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    NormedSpace ℝ (LpToMeanMatrix p q m n) :=
  NormedSpace.ofCore (normSpaceCore p q m n)

end LpToMeanMatrix

/-- Canonical linear equivalence `LpToMeanMatrix p q m n ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ`. -/
def lpToMeanMatrixEquiv (p q : ℝ≥0∞) (m n : ℕ) :
    LpToMeanMatrix p q m n ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun := LpToMeanMatrix.toMatrix
  invFun := LpToMeanMatrix.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable instance {p q : ℝ≥0∞} {m n : ℕ} : FiniteDimensional ℝ (LpToMeanMatrix p q m n) :=
  (lpToMeanMatrixEquiv p q m n).symm.finiteDimensional

end LpToMeanOpNorms

section FrobeniusAndCompatibility

/-- Classical identity mismatch coefficient: for `1 ≤ p ≤ q ≤ ∞` and `n ≥ 1`,
`‖I_n‖_{q → p} = n^{1/p - 1/q}`. -/
theorem opNorm_id_eq_rpow {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {n : ℕ} [NeZero n] :
    let _ : Fact (1 ≤ p) := ⟨hp⟩
    let _ : Fact (1 ≤ q) := ⟨hp.trans hpq⟩
    opNorm q p (1 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) ^ (1 / p.toReal - 1 / q.toReal) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨hp.trans hpq⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  apply le_antisymm
  · refine opNorm_le_of_forall q p 1 (Real.rpow_nonneg hn.le _) fun x ↦ ?_
    rw [Matrix.one_mulVec, norm_piLp_eq_rpow_mul_meanLp (p := p),
      norm_piLp_eq_rpow_mul_meanLp (p := q)]
    have hmono := norm_toMeanLp_mono hp hpq x
    calc (n : ℝ) ^ (1 / p.toReal) * ‖toMeanLp p x‖
        ≤ (n : ℝ) ^ (1 / p.toReal) * ‖toMeanLp q x‖ :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hn.le _)
      _ = (n : ℝ) ^ (1 / p.toReal - 1 / q.toReal) *
            ((n : ℝ) ^ (1 / q.toReal) * ‖toMeanLp q x‖) := by
          rw [← mul_assoc, ← Real.rpow_add hn, sub_add_cancel]
  · have h1 := opNorm_mul_vec_le q p (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ : Fin n ↦ (1 : ℝ))
    rw [Matrix.one_mulVec, norm_ones_piLp hp, norm_ones_piLp (hp.trans hpq)] at h1
    have hq_pos : 0 < (n : ℝ) ^ (1 / q.toReal) := Real.rpow_pos_of_pos hn _
    rw [← mul_le_mul_iff_left₀ hq_pos, ← Real.rpow_add hn, sub_add_cancel]
    exact h1

/-- Cross-layer compatibility of `(p, mean)` norms: for `1 ≤ p ≤ q ≤ ∞` and `n ≥ 1`,
`‖I_n‖_{(q, mean) → (p, mean)} = 1`. -/
theorem meanOpNorm_id_eq_one {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {n : ℕ} [NeZero n] :
    let _ : Fact (1 ≤ p) := ⟨hp⟩
    let _ : Fact (1 ≤ q) := ⟨hp.trans hpq⟩
    meanOpNorm q p (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨hp.trans hpq⟩
  apply le_antisymm
  · refine meanOpNorm_le_of_forall q p 1 zero_le_one fun x ↦ ?_
    rw [Matrix.one_mulVec, one_mul]
    exact norm_toMeanLp_mono hp hpq x
  · have h1 := meanOpNorm_mul_vec_le q p (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ : Fin n ↦ (1 : ℝ))
    rw [Matrix.one_mulVec, norm_ones_toMeanLp hp, norm_ones_toMeanLp (hp.trans hpq), mul_one] at h1
    exact h1

/-- Monotonicity of mean operator norms in the input and output exponents:
if `1 ≤ p₁ ≤ p₂` and `1 ≤ q₁ ≤ q₂`, then
`‖D‖_{(p₂, mean) → (q₁, mean)} ≤ ‖D‖_{(p₁, mean) → (q₂, mean)}`. -/
theorem meanOpNorm_mono_left_right {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂)
    {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) :
    let _ : Fact (1 ≤ p₁) := ⟨hp₁⟩
    let _ : Fact (1 ≤ p₂) := ⟨hp₁.trans hp⟩
    let _ : Fact (1 ≤ q₁) := ⟨hq₁⟩
    let _ : Fact (1 ≤ q₂) := ⟨hq₁.trans hq⟩
    meanOpNorm p₂ q₁ D ≤ meanOpNorm p₁ q₂ D := by
  have : Fact (1 ≤ p₁) := ⟨hp₁⟩
  have : Fact (1 ≤ p₂) := ⟨hp₁.trans hp⟩
  have : Fact (1 ≤ q₁) := ⟨hq₁⟩
  have : Fact (1 ≤ q₂) := ⟨hq₁.trans hq⟩
  refine meanOpNorm_le_of_forall p₂ q₁ D (meanOpNorm_nonneg p₁ q₂ D) fun x ↦ ?_
  calc ‖toMeanLp q₁ (D *ᵥ x)‖
      ≤ ‖toMeanLp q₂ (D *ᵥ x)‖ := norm_toMeanLp_mono hq₁ hq _
    _ ≤ meanOpNorm p₁ q₂ D * ‖toMeanLp p₁ x‖ := meanOpNorm_mul_vec_le p₁ q₂ D x
    _ ≤ meanOpNorm p₁ q₂ D * ‖toMeanLp p₂ x‖ :=
        mul_le_mul_of_nonneg_left (norm_toMeanLp_mono hp₁ hp x) (meanOpNorm_nonneg p₁ q₂ D)

/-- Spectral-condition implication for `(1, mean) → ∞`:
`‖D‖_{(2, mean) → (2, mean)} ≤ ‖D‖_{(1, mean) → ∞}`. -/
theorem meanOpNorm_two_two_le_one_top {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) :
    meanOpNorm 2 2 D ≤ meanOpNorm 1 ⊤ D :=
  meanOpNorm_mono_left_right le_rfl (by norm_num) (by norm_num) le_top D

/-- LayerNorm diagonal operator norm: for any `1 ≤ q ≤ ∞` and
`v ∈ ℝ^n`, `‖diag(v)‖_{(q, mean) → (q, mean)} = ‖v‖_∞`. -/
theorem meanOpNorm_diagonal_eq_top {q : ℝ≥0∞} (hq : 1 ≤ q) {n : ℕ} (v : Fin n → ℝ) :
    let _ : Fact (1 ≤ q) := ⟨hq⟩
    meanOpNorm q q (Matrix.diagonal v) = ‖WithLp.toLp ⊤ v‖ := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : (WithLp.toLp (p := ⊤) v : PiLp ⊤ (fun _ : Fin 0 ↦ ℝ)) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    apply le_antisymm
    · refine meanOpNorm_le_of_forall q q (Matrix.diagonal v) le_rfl fun x ↦ ?_
      simp
    · exact meanOpNorm_nonneg q q _
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    apply le_antisymm
    · refine meanOpNorm_le_of_forall q q (Matrix.diagonal v) (norm_nonneg _) fun x ↦ ?_
      have hmul : Matrix.diagonal v *ᵥ x = v * x := by
        ext i
        simp [Matrix.mulVec_diagonal]
      rw [hmul]
      refine norm_toMeanLp_mul_le_const hq (norm_nonneg _) v x fun i ↦ ?_
      simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) v) i
    · rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      have he : toMeanLp q (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
        intro h
        have h1 : (1 : ℝ) = 0 := by simpa using congrArg (fun z ↦ z.toFun i) h
        exact one_ne_zero h1
      have hpos : 0 < ‖toMeanLp q (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ := norm_pos_iff.mpr he
      have hact : Matrix.diagonal v *ᵥ (Pi.single i (1 : ℝ) : Fin n → ℝ) =
          v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
        ext j
        by_cases hij : j = i
        · subst hij; simp [Matrix.mulVec_diagonal]
        · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hij]
      have hstep := meanOpNorm_mul_vec_le q q (Matrix.diagonal v) (Pi.single i (1 : ℝ))
      rw [hact, map_smul, norm_smul, Real.norm_eq_abs] at hstep
      exact le_of_mul_le_mul_right hstep hpos

end FrobeniusAndCompatibility

end Papers.arxiv_2603_09952
