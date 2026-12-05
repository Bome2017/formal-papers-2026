module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "A Robust Perceptron Cycling
   Theorem and Applications", arXiv:2609.18342 (v2), https://arxiv.org/abs/2609.18342. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.ToLin
import Papers.arxiv_2609_18342.Defs
import Papers.arxiv_2609_18342.MainTheorem

/-!
# Oblique Relaxation and Finite Coordinate Correction

Formalization of Section 4.2 (`\label{subsec:oblique-relaxation}`) and Corollary 4
(`\label{cor:coordinate-termination}`) of Tobias Harks, *A Robust Perceptron Cycling Theorem and
Applications* (`arXiv:2609.18342v2`).

## Main declarations

* `Papers.«arxiv-2609.18342».isUnit_of_symmPart_posDef`,
  `Papers.«arxiv-2609.18342».posDef_symmPart_inv_transpose`,
  `Papers.«arxiv-2609.18342».existsUnique_toEuclideanLin_eq_of_symmPart_posDef`: invertibility,
  inverse-transpose symmetric-part congruence, and unique equality solution.
* `Papers.«arxiv-2609.18342».rhsSpread`, `Papers.«arxiv-2609.18342».IsObliqueRelaxationRun`,
  `Papers.«arxiv-2609.18342».oblique_relaxation_bounded`,
  `Papers.«arxiv-2609.18342».oblique_relaxation_termination`,
  `Papers.«arxiv-2609.18342».oblique_relaxation`,
  `Papers.«arxiv-2609.18342».strictly_feasible_of_oblique_separator`: Proposition 3 (uniform
  boundedness without feasibility, separator termination & count bound, strict feasibility).
* `Papers.«arxiv-2609.18342».IsCoordCorrectionRun`,
  `Papers.«arxiv-2609.18342».isCoordCorrectionRun_iff_isObliqueRelaxationRun`,
  `Papers.«arxiv-2609.18342».coordinate_correction_termination`: Corollary 4 (oblique-relaxation
  identification, state bound around `G⁻¹ b`, and finite coordinate-correction count bound).
* `Papers.«arxiv-2609.18342».IsInexactCoordCorrectionRun`,
  `Papers.«arxiv-2609.18342».IsInexactCoordCorrectionRun.toCoordCorrectionRun`,
  `Papers.«arxiv-2609.18342».inexact_coordinate_correction_termination`: uniformly bounded
  residual-error extension (`B = η + 2 * ε`) with finite termination.
* `Papers.«arxiv-2609.18342».IsWeightedCoordCorrectionRun`,
  `Papers.«arxiv-2609.18342».weighted_coordinate_correction_termination`: weighted coordinate
  corrections with state bound, bounded positive-weight count bound, and diverging-weight
  termination.

## Source correspondence

Formalized from `arXiv:2609.18342v2`:
* `\label{prop:oblique-relaxation}`, `\label{eq:oblique-system}`, `\label{eq:oblique-rule}`,
  `\label{eq:oblique-bound}`, `\label{eq:oblique-separator}`, `\label{eq:oblique-count}`:
  `rhsSpread`, `IsObliqueRelaxationRun`, `oblique_relaxation_bounded`,
  `oblique_relaxation_termination`, `oblique_relaxation`,
  `strictly_feasible_of_oblique_separator`.
* `\label{cor:coordinate-termination}`, `\label{eq:coordinate-correction}`,
  `\label{eq:coordinate-count}`, `\label{eq:coordinate-state-bound}`: `IsCoordCorrectionRun`,
  `isCoordCorrectionRun_iff_isObliqueRelaxationRun`, `coordinate_correction_termination`.
* Section 4.2 inexact-residual and bounded/diverging weighted step-length extensions:
  `IsInexactCoordCorrectionRun`, `inexact_coordinate_correction_termination`,
  `IsWeightedCoordCorrectionRun`, `weighted_coordinate_correction_termination`.
-/

public section

open Filter
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_18342

/-! ### Matrix coercivity, invertibility, and shared stopping helpers -/

section MatrixHelpers

private lemma toEuclideanLin_mul_apply {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) := by
  ext i; change ((M * N) *ᵥ x.ofLp) i = (M *ᵥ (N *ᵥ x.ofLp)) i; rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i; change ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) i = x i; rw [Matrix.one_mulVec]

private lemma inner_toEuclideanLin_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin M x, y⟫_ℝ = ⟪x, Matrix.toEuclideanLin Mᵀ y⟫_ℝ := by
  have h1 : ⟪Matrix.toEuclideanLin M x, y⟫_ℝ = y.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
    rw [PiLp.inner_apply, dotProduct]; rfl
  have h2 : ⟪x, Matrix.toEuclideanLin Mᵀ y⟫_ℝ = (Mᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp := by
    rw [PiLp.inner_apply, dotProduct]; rfl
  rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma inner_single_one_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma toEuclideanLin_mul_inv_apply {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin M (Matrix.toEuclideanLin M⁻¹ x) = x := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM), toEuclideanLin_one_apply]

private lemma toEuclideanLin_inv_mul_apply {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M x) = x := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), toEuclideanLin_one_apply]

private lemma inner_toEuclideanLin_inv_transpose_left {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin (P⁻¹)ᵀ x, Matrix.toEuclideanLin P y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_toEuclideanLin_left, Matrix.transpose_transpose, toEuclideanLin_inv_mul_apply hP]

private lemma forall_le_add_iff_le_inf' {α : Type*} [Fintype α]
    (hne : (Finset.univ : Finset α).Nonempty) (f : α → ℝ) (c B : ℝ) :
    (∀ i : α, c ≤ f i + B) ↔ c ≤ Finset.univ.inf' hne f + B := by
  constructor
  · intro hall
    have hle : c - B ≤ Finset.univ.inf' hne f :=
      (Finset.le_inf'_iff hne f).mpr fun i _ ↦ by linarith [hall i]
    linarith
  · intro hinf i; linarith [Finset.inf'_le f (Finset.mem_univ i)]

private lemma eq_of_stop_const {α : Type*} {P : α → Prop} {x : ℕ → α}
    (hstep : ∀ k : ℕ, P (x k) → x (k + 1) = x k) {T : ℕ} (hPT : P (x T)) {k : ℕ} (hk : T ≤ k) :
    x k = x T := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (Nat.le_add_right T d)
    rw [Nat.add_succ, hstep (T + d) (hprev ▸ hPT), hprev]

private lemma existsUnique_first_stop {P Q : ℕ → Prop} (hterm : ∃ k : ℕ, P k)
    (hQ : ∀ T : ℕ, (∀ k < T, ¬ P k) → P T → Q T) :
    ∃! T : ℕ, (∀ k < T, ¬ P k) ∧ P T ∧ Q T := by
  classical
  let T : ℕ := Nat.find hterm
  have hPT : P T := Nat.find_spec hterm
  have hltT : ∀ k < T, ¬ P k := fun k hk ↦ Nat.find_min hterm hk
  refine ⟨T, ⟨hltT, hPT, hQ T hltT hPT⟩, fun T' ⟨hltT', hPT', _⟩ ↦ ?_⟩
  rcases lt_trichotomy T' T with hlt | heq | hgt
  · exact absurd hPT' (hltT T' hlt)
  · exact heq
  · exact absurd hPT (hltT' T hgt)

/-- A real square matrix with positive-definite symmetric part is invertible. -/
theorem isUnit_of_symmPart_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ((1 / 2 : ℝ) • (M + Mᵀ)).PosDef) : IsUnit M := by
  have hcoer := isCoerciveLinearMap_toEuclideanLin_of_symmPart_posDef M hM
  have hker : LinearMap.ker (Matrix.mulVecLin M) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    have hv0 : Matrix.toEuclideanLin M (WithLp.toLp 2 v) = 0 := by
      ext i; exact congrFun (LinearMap.mem_ker.mp hv) i
    have hlp : WithLp.toLp 2 v = 0 := hcoer.injective (hv0.trans (map_zero _).symm)
    ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hlp
  have hunit_lin : IsUnit (Matrix.toLinAlgEquiv' M) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker
  simpa using hunit_lin.map (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin n)).symm.toRingHom

/-- If `M` has positive-definite symmetric part, then `(M⁻¹)ᵀ` also has positive-definite
symmetric part, equal to `(M⁻¹)ᵀ * ((1 / 2) • (M + Mᵀ)) * M⁻¹`. -/
theorem posDef_symmPart_inv_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ((1 / 2 : ℝ) • (M + Mᵀ)).PosDef) :
    ((1 / 2 : ℝ) • ((M⁻¹)ᵀ + ((M⁻¹)ᵀ)ᵀ)).PosDef := by
  have hmul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp (isUnit_of_symmPart_posDef hM))
  have hcong : (1 / 2 : ℝ) • ((M⁻¹)ᵀ + ((M⁻¹)ᵀ)ᵀ) =
      (M⁻¹)ᵀ * ((1 / 2 : ℝ) • (M + Mᵀ)) * M⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.transpose_transpose]
    congr 1
    rw [Matrix.mul_assoc, hmul, Matrix.mul_one, ← Matrix.transpose_mul, hmul,
      Matrix.transpose_one, Matrix.one_mul]
  have hherm : ((1 / 2 : ℝ) • ((M⁻¹)ᵀ + ((M⁻¹)ᵀ)ᵀ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hherm, fun v hv ↦ ?_⟩
  rw [hcong]
  have hinv_ne : M⁻¹ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    have := congrArg (M *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  have hq : star v ⬝ᵥ (((M⁻¹)ᵀ * ((1 / 2 : ℝ) • (M + Mᵀ)) * M⁻¹) *ᵥ v) =
      star (M⁻¹ *ᵥ v) ⬝ᵥ (((1 / 2 : ℝ) • (M + Mᵀ)) *ᵥ (M⁻¹ *ᵥ v)) := by
    simp only [star_trivial]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [hq]; exact hM.dotProduct_mulVec_pos hinv_ne

/-- A matrix `G` with positive-definite symmetric part admits a unique equality solution
`x_eq = G⁻¹ b` to `G x_eq = b`. -/
theorem existsUnique_toEuclideanLin_eq_of_symmPart_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : ((1 / 2 : ℝ) • (G + Gᵀ)).PosDef) (b : EuclideanSpace ℝ (Fin n)) :
    ∃! x_eq : EuclideanSpace ℝ (Fin n), Matrix.toEuclideanLin G x_eq = b := by
  have hunit : IsUnit G := isUnit_of_symmPart_posDef hG
  exact ⟨Matrix.toEuclideanLin G⁻¹ b, toEuclideanLin_mul_inv_apply hunit b,
    fun y hy ↦ by rw [← hy, toEuclideanLin_inv_mul_apply hunit y]⟩

end MatrixHelpers

/-! ### Proposition 3: Bounded oblique relaxation -/

section ObliqueRelaxation

/-- Spread `Δ_b = max {0, b₁, …, bₘ} - min {0, b₁, …, bₘ}` of a right-hand side vector `b`. -/
noncomputable def rhsSpread {m : ℕ} (b : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' ⟨none, Finset.mem_univ none⟩ (Option.elim' (0 : ℝ) b) -
    Finset.univ.inf' ⟨none, Finset.mem_univ none⟩ (Option.elim' (0 : ℝ) b)

theorem rhsSpread_def {m : ℕ} (b : Fin m → ℝ) :
    rhsSpread b =
      Finset.univ.sup' ⟨none, Finset.mem_univ none⟩ (Option.elim' (0 : ℝ) b) -
        Finset.univ.inf' ⟨none, Finset.mem_univ none⟩ (Option.elim' (0 : ℝ) b) := by
  unfold rhsSpread; rfl

@[simp, grind =] theorem rhsSpread_zero {m : ℕ} : rhsSpread (0 : Fin m → ℝ) = 0 := by
  rw [rhsSpread_def]
  have hsup : Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
      (Option.elim' (0 : ℝ) (0 : Fin m → ℝ)) = 0 :=
    le_antisymm ((Finset.sup'_le_iff _ _).mpr fun o _ ↦ by cases o <;> simp)
      (Finset.le_sup' (Option.elim' (0 : ℝ) (0 : Fin m → ℝ)) (Finset.mem_univ none))
  have hinf : Finset.univ.inf' ⟨none, Finset.mem_univ none⟩
      (Option.elim' (0 : ℝ) (0 : Fin m → ℝ)) = 0 :=
    le_antisymm (Finset.inf'_le (Option.elim' (0 : ℝ) (0 : Fin m → ℝ)) (Finset.mem_univ none))
      ((Finset.le_inf'_iff _ _).mpr fun o _ ↦ by cases o <;> simp)
  rw [hsup, hinf, sub_self]

/-- Any difference between two entries of `{0, b₁, …, bₘ}` is bounded above by `rhsSpread b`. -/
theorem sub_option_le_rhsSpread {m : ℕ} (b : Fin m → ℝ) (i j : Option (Fin m)) :
    Option.elim' (0 : ℝ) b i - Option.elim' (0 : ℝ) b j ≤ rhsSpread b :=
  sub_le_sub (Finset.le_sup' (Option.elim' (0 : ℝ) b) (Finset.mem_univ i))
    (Finset.inf'_le (Option.elim' (0 : ℝ) b) (Finset.mem_univ j))

/-- `rhsSpread b` is nonnegative for every `b : Fin m → ℝ`. -/
theorem rhsSpread_nonneg {m : ℕ} (b : Fin m → ℝ) : 0 ≤ rhsSpread b := by
  simpa using sub_option_le_rhsSpread b none none

/-- Every pairwise difference `b i - b j` is at most `rhsSpread b`. -/
theorem sub_le_rhsSpread {m : ℕ} (b : Fin m → ℝ) (i j : Fin m) : b i - b j ≤ rhsSpread b :=
  sub_option_le_rhsSpread b (some i) (some j)

/-- Every entry `b i` is at most `rhsSpread b`. -/
theorem le_rhsSpread {m : ℕ} (b : Fin m → ℝ) (i : Fin m) : b i ≤ rhsSpread b := by
  simpa using sub_option_le_rhsSpread b (some i) none

/-- Every negated entry `-b j` is at most `rhsSpread b`. -/
theorem neg_le_rhsSpread {m : ℕ} (b : Fin m → ℝ) (j : Fin m) : -b j ≤ rhsSpread b := by
  simpa using sub_option_le_rhsSpread b none (some j)

/-- For nonempty `Fin m`, `rhsSpread b` equals `max 0 (max_i b_i) - min 0 (min_i b_i)`. -/
theorem rhsSpread_eq_max_sub_min {m : ℕ} (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    (b : Fin m → ℝ) :
    rhsSpread b = max 0 (Finset.univ.sup' hm b) - min 0 (Finset.univ.inf' hm b) := by
  rw [rhsSpread_def]
  have hsup : Finset.univ.sup' ⟨none, Finset.mem_univ none⟩ (Option.elim' (0 : ℝ) b) =
      max 0 (Finset.univ.sup' hm b) :=
    le_antisymm ((Finset.sup'_le_iff _ _).mpr fun o _ ↦ match o with
        | none => le_max_left _ _
        | some i => (Finset.le_sup' b (Finset.mem_univ i)).trans (le_max_right _ _))
      (max_le (Finset.le_sup' (Option.elim' (0 : ℝ) b) (Finset.mem_univ none))
        ((Finset.sup'_le_iff _ _).mpr fun i _ ↦
          Finset.le_sup' (Option.elim' (0 : ℝ) b) (Finset.mem_univ (some i))))
  have hinf : Finset.univ.inf' ⟨none, Finset.mem_univ none⟩ (Option.elim' (0 : ℝ) b) =
      min 0 (Finset.univ.inf' hm b) :=
    le_antisymm
      (le_min (Finset.inf'_le (Option.elim' (0 : ℝ) b) (Finset.mem_univ none))
        ((Finset.le_inf'_iff _ _).mpr fun i _ ↦
          Finset.inf'_le (Option.elim' (0 : ℝ) b) (Finset.mem_univ (some i))))
      ((Finset.le_inf'_iff _ _).mpr fun o _ ↦ match o with
        | none => min_le_left _ _
        | some i => (min_le_right _ _).trans (Finset.inf'_le b (Finset.mem_univ i)))
  rw [hsup, hinf]

/-- Predicate characterizing an oblique relaxation run for `⟪a i, x⟫_ℝ ≥ b i` with preconditioning
matrix `P` and additive tolerance `B`: once `x k` is feasible, the iterate stays constant forever;
before stopping, `x (k + 1) = x k + P a_{i_k}` for a `B`-approximately most-violated constraint
`i_k`. -/
def IsObliqueRelaxationRun {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (B : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, ((∀ i : Fin m, b i ≤ ⟪a i, x k⟫_ℝ) ∧ x (k + 1) = x k) ∨
    ((∃ i : Fin m, ⟪a i, x k⟫_ℝ < b i) ∧ ∃ i_k : Fin m,
      (∀ i : Fin m, ⟪a i_k, x k⟫_ℝ - b i_k ≤ (⟪a i, x k⟫_ℝ - b i) + B) ∧
      x (k + 1) = x k + Matrix.toEuclideanLin P (a i_k))

theorem isObliqueRelaxationRun_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (B : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsObliqueRelaxationRun a b P B x =
      ∀ k : ℕ, ((∀ i : Fin m, b i ≤ ⟪a i, x k⟫_ℝ) ∧ x (k + 1) = x k) ∨
        ((∃ i : Fin m, ⟪a i, x k⟫_ℝ < b i) ∧ ∃ i_k : Fin m,
          (∀ i : Fin m, ⟪a i_k, x k⟫_ℝ - b i_k ≤ (⟪a i, x k⟫_ℝ - b i) + B) ∧
          x (k + 1) = x k + Matrix.toEuclideanLin P (a i_k)) := by
  unfold IsObliqueRelaxationRun; rfl

@[simp, grind =] theorem isObliqueRelaxationRun_iff {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsObliqueRelaxationRun a b P B x ↔
      ∀ k : ℕ, ((∀ i : Fin m, b i ≤ ⟪a i, x k⟫_ℝ) ∧ x (k + 1) = x k) ∨
        ((∃ i : Fin m, ⟪a i, x k⟫_ℝ < b i) ∧ ∃ i_k : Fin m,
          (∀ i : Fin m, ⟪a i_k, x k⟫_ℝ - b i_k ≤ (⟪a i, x k⟫_ℝ - b i) + B) ∧
          x (k + 1) = x k + Matrix.toEuclideanLin P (a i_k)) := by
  unfold IsObliqueRelaxationRun; rfl

/-- Equivalent `Finset.inf'` characterization of `IsObliqueRelaxationRun` for nonempty `Fin m`. -/
theorem isObliqueRelaxationRun_iff_inf' {m n : ℕ} (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsObliqueRelaxationRun a b P B x ↔
      ∀ k : ℕ, ((∀ i : Fin m, b i ≤ ⟪a i, x k⟫_ℝ) ∧ x (k + 1) = x k) ∨
        ((∃ i : Fin m, ⟪a i, x k⟫_ℝ < b i) ∧ ∃ i_k : Fin m,
          ⟪a i_k, x k⟫_ℝ - b i_k ≤ Finset.univ.inf' hm (fun i ↦ ⟪a i, x k⟫_ℝ - b i) + B ∧
          x (k + 1) = x k + Matrix.toEuclideanLin P (a i_k)) := by
  rw [isObliqueRelaxationRun_iff]
  exact forall_congr' fun k ↦ or_congr_right (and_congr_right fun _ ↦
    exists_congr fun i_k ↦ and_congr_left fun _ ↦
      forall_le_add_iff_le_inf' hm (fun i ↦ ⟪a i, x k⟫_ℝ - b i) (⟪a i_k, x k⟫_ℝ - b i_k) B)

/-- Once an oblique relaxation run reaches a feasible point `x T`, it remains equal to `x T` for
all `k ≥ T`. -/
theorem IsObliqueRelaxationRun.eq_of_feasible_le {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {b : Fin m → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {B : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hrun : IsObliqueRelaxationRun a b P B x) {T : ℕ} (hfeas : ∀ i : Fin m, b i ≤ ⟪a i, x T⟫_ℝ)
    {k : ℕ} (hk : T ≤ k) : x k = x T :=
  eq_of_stop_const (P := fun y ↦ ∀ i : Fin m, b i ≤ ⟪a i, y⟫_ℝ)
    (fun j hj ↦ by
      rcases (isObliqueRelaxationRun_iff a b P B x).mp hrun j with ⟨_, hstay⟩ | ⟨⟨i, hi⟩, _⟩
      · exact hstay
      · exact absurd (hj i) (not_le_of_gt hi)) hfeas hk

/-- **Proposition 3** (Uniform boundedness, without feasibility): for finite constraint normals
`a` and matrix `P` with positive-definite symmetric part, there exists `C_P ≥ 1` depending only on
`(a, P)` such that every oblique relaxation run satisfies
`‖x k‖ ≤ C_P * (1 + ‖x 0‖ + B + rhsSpread b)` for all `k`. -/
theorem oblique_relaxation_bounded {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : ((1 / 2 : ℝ) • (P + Pᵀ)).PosDef) :
    ∃ C_P : ℝ, 1 ≤ C_P ∧
      ∀ (b : Fin m → ℝ) (B : ℝ), 0 ≤ B →
        ∀ x : ℕ → EuclideanSpace ℝ (Fin n), IsObliqueRelaxationRun a b P B x →
          (∀ k : ℕ, ‖x k‖ ≤ C_P * (1 + ‖x 0‖ + B + rhsSpread b)) ∧
          BddAbove (Set.range fun k : ℕ ↦ ‖x k‖) ∧
          (⨆ k : ℕ, ‖x k‖) ≤ C_P * (1 + ‖x 0‖ + B + rhsSpread b) := by
  classical
  have hunit : IsUnit P := isUnit_of_symmPart_posDef hP
  let a0 : Option (Fin m) → EuclideanSpace ℝ (Fin n) := Option.elim' 0 a
  let U_P : Finset (EuclideanSpace ℝ (Fin n)) :=
    Finset.univ.image fun o : Option (Fin m) ↦ Matrix.toEuclideanLin P (a0 o)
  have h0_mem_U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U_P :=
    Finset.mem_image.mpr ⟨none, Finset.mem_univ none, by simp [a0]⟩
  have hU_ne : U_P.Nonempty := ⟨0, h0_mem_U⟩
  have h0_hull : (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (U_P : Set _) :=
    subset_convexHull ℝ (U_P : Set (EuclideanSpace ℝ (Fin n))) (Finset.mem_coe.mpr h0_mem_U)
  let A_P := Matrix.toEuclideanLin (P⁻¹)ᵀ
  obtain ⟨C_P, hCP⟩ := exists_hasCyclingBound U_P hU_ne h0_hull A_P
    (isCoerciveLinearMap_toEuclideanLin_of_symmPart_posDef (P⁻¹)ᵀ
      (posDef_symmPart_inv_transpose hP))
  refine ⟨C_P, hCP.one_le, fun b B hB x hrun ↦ ?_⟩
  have hstep : ∀ k : ℕ, ∃ u : EuclideanSpace ℝ (Fin n), u ∈ U_P ∧ x (k + 1) = x k + u ∧
      ∀ v ∈ U_P, ⟪A_P (x k), u⟫_ℝ ≤ ⟪A_P (x k), v⟫_ℝ + (B + rhsSpread b) := fun k ↦ by
    rcases (isObliqueRelaxationRun_iff a b P B x).mp hrun k with
      ⟨hfeas, hstay⟩ | ⟨⟨i₀, hi₀⟩, ⟨i_k, hsel, hupd⟩⟩
    · refine ⟨0, h0_mem_U, by rw [hstay, add_zero], fun v hv ↦ ?_⟩
      rcases Finset.mem_image.mp hv with ⟨o, _, rfl⟩
      rw [inner_zero_right, inner_toEuclideanLin_inv_transpose_left hunit, real_inner_comm]
      cases o with
      | none => simp only [a0, Option.elim'_none, inner_zero_left]; linarith [rhsSpread_nonneg b]
      | some i => simp only [a0, Option.elim'_some]; linarith [hfeas i, neg_le_rhsSpread b i]
    · refine ⟨Matrix.toEuclideanLin P (a i_k),
        Finset.mem_image.mpr ⟨some i_k, Finset.mem_univ _, rfl⟩, hupd, fun v hv ↦ ?_⟩
      rcases Finset.mem_image.mp hv with ⟨o, _, rfl⟩
      rw [inner_toEuclideanLin_inv_transpose_left hunit, real_inner_comm (a i_k) (x k),
        inner_toEuclideanLin_inv_transpose_left hunit, real_inner_comm (a0 o) (x k)]
      cases o with
      | none => simp only [a0, Option.elim'_none, inner_zero_left]
                linarith [hsel i₀, hi₀, le_rhsSpread b i_k]
      | some i => simp only [a0, Option.elim'_some]; linarith [hsel i, sub_le_rhsSpread b i_k i]
  choose u hu_mem hu_step hu_opt using hstep
  have htraj : IsApproxTrajectory U_P A_P (B + rhsSpread b) x u :=
    (isApproxTrajectory_iff_forall_mem hU_ne A_P (B + rhsSpread b) x u).mpr
      ⟨(isPerceptronTrajectory_iff U_P x u).mpr fun k ↦ ⟨hu_mem k, hu_step k⟩, hu_opt⟩
  have hle : ∀ k : ℕ, ‖x k‖ ≤ C_P * (1 + ‖x 0‖ + B + rhsSpread b) := fun k ↦ by
    linarith [hCP.norm_le (add_nonneg hB (rhsSpread_nonneg b)) htraj k]
  exact ⟨hle, ⟨_, Set.forall_mem_range.mpr hle⟩, ciSup_le hle⟩

/-- **Proposition 3** (Finite termination and correction-count bound under a separator): if an
oblique relaxation run is uniformly bounded by `M` and `c, γ > 0` satisfy `γ ≤ ⟪c, P a_i⟫_ℝ` for
all `i`, then the run terminates after a unique finite number `T` of corrections with
`(T : ℝ) ≤ (‖c‖ / γ) * (M + ‖x 0‖)`. -/
theorem oblique_relaxation_termination {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {b : Fin m → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {B M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hrun : IsObliqueRelaxationRun a b P B x)
    (hM : ∀ k : ℕ, ‖x k‖ ≤ M) {c : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hsep : ∀ i : Fin m, γ ≤ ⟪c, Matrix.toEuclideanLin P (a i)⟫_ℝ) :
    ∃! T : ℕ, (∀ k < T, ∃ i : Fin m, ⟪a i, x k⟫_ℝ < b i) ∧
      (∀ i : Fin m, b i ≤ ⟪a i, x T⟫_ℝ) ∧ (∀ k ≥ T, x k = x T) ∧
      (T : ℝ) ≤ (‖c‖ / γ) * (M + ‖x 0‖) := by
  have hprogress : ∀ N : ℕ, (∀ k < N, ∃ i : Fin m, ⟪a i, x k⟫_ℝ < b i) →
      (N : ℝ) * γ ≤ ⟪c, x N - x 0⟫_ℝ := fun N hact ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hprev := ih fun k hk ↦ hact k (Nat.lt_succ_of_lt hk)
      obtain ⟨i₀, hi₀⟩ := hact N (Nat.lt_succ_self N)
      rcases (isObliqueRelaxationRun_iff a b P B x).mp hrun N with
        ⟨hfeas, _⟩ | ⟨_, ⟨i_N, _, hupd⟩⟩
      · exact absurd (hfeas i₀) (not_le_of_gt hi₀)
      · have hdiff : x (N + 1) - x 0 = (x N - x 0) + Matrix.toEuclideanLin P (a i_N) := by
          rw [hupd]; abel
        rw [hdiff, inner_add_right, Nat.cast_succ, add_mul, one_mul]; linarith [hsep i_N]
  have hcount : ∀ N : ℕ, (∀ k < N, ∃ i : Fin m, ⟪a i, x k⟫_ℝ < b i) →
      (N : ℝ) ≤ (‖c‖ / γ) * (M + ‖x 0‖) := fun N hact ↦ by
    have h2 : ⟪c, x N - x 0⟫_ℝ ≤ ‖c‖ * (M + ‖x 0‖) := calc
      ⟪c, x N - x 0⟫_ℝ ≤ ‖c‖ * ‖x N - x 0‖ := real_inner_le_norm _ _
      _ ≤ ‖c‖ * (‖x N‖ + ‖x 0‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le (x N) (x 0)) (norm_nonneg c)
      _ ≤ ‖c‖ * (M + ‖x 0‖) := mul_le_mul_of_nonneg_left (by linarith [hM N]) (norm_nonneg c)
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; exact (hprogress N hact).trans h2
  have hterm : ∃ k : ℕ, ∀ i : Fin m, b i ≤ ⟪a i, x k⟫_ℝ := by
    by_contra hinf; push Not at hinf
    obtain ⟨N, hN⟩ := exists_nat_gt ((‖c‖ / γ) * (M + ‖x 0‖))
    linarith [hcount N fun k _ ↦ hinf k]
  have huniq := existsUnique_first_stop (P := fun k ↦ ∀ i : Fin m, b i ≤ ⟪a i, x k⟫_ℝ)
    (Q := fun T ↦ (∀ k ≥ T, x k = x T) ∧ (T : ℝ) ≤ (‖c‖ / γ) * (M + ‖x 0‖)) hterm
    fun T hlt hfeas ↦ ⟨fun k hk ↦ hrun.eq_of_feasible_le hfeas hk,
      hcount T fun k hk ↦ by have h := hlt k hk; push Not at h; exact h⟩
  simpa only [not_forall, not_le] using huniq

/-- **Proposition 3** (Combined statement): there exists a uniform constant `C_P ≥ 1` depending
only on `(a, P)` that bounds every oblique relaxation run without assuming feasibility, and yields
finite termination with the explicit count bound whenever a separator `(c, γ)` exists. -/
theorem oblique_relaxation {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : ((1 / 2 : ℝ) • (P + Pᵀ)).PosDef) :
    ∃ C_P : ℝ, 1 ≤ C_P ∧
      ∀ (b : Fin m → ℝ) (B : ℝ), 0 ≤ B →
        ∀ x : ℕ → EuclideanSpace ℝ (Fin n), IsObliqueRelaxationRun a b P B x →
          let M : ℝ := C_P * (1 + ‖x 0‖ + B + rhsSpread b)
          (∀ k : ℕ, ‖x k‖ ≤ M) ∧ BddAbove (Set.range fun k : ℕ ↦ ‖x k‖) ∧
          (⨆ k : ℕ, ‖x k‖) ≤ M ∧
          (∀ (c : EuclideanSpace ℝ (Fin n)) (γ : ℝ), 0 < γ →
            (∀ i : Fin m, γ ≤ ⟪c, Matrix.toEuclideanLin P (a i)⟫_ℝ) →
            ∃! T : ℕ, (∀ k < T, ∃ i : Fin m, ⟪a i, x k⟫_ℝ < b i) ∧
              (∀ i : Fin m, b i ≤ ⟪a i, x T⟫_ℝ) ∧ (∀ k ≥ T, x k = x T) ∧
              (T : ℝ) ≤ (‖c‖ / γ) * (M + ‖x 0‖)) := by
  obtain ⟨C_P, hCP_one, hCP_bound⟩ := oblique_relaxation_bounded a P hP
  refine ⟨C_P, hCP_one, fun b B hB x hrun ↦ ?_⟩
  obtain ⟨hM, hbdd, hsup⟩ := hCP_bound b B hB x hrun
  exact ⟨hM, hbdd, hsup, fun c γ hγ hsep ↦ oblique_relaxation_termination hrun hM hγ hsep⟩

/-- A separator `(c, γ)` for `(a, P)` implies strict feasibility along `t • Pᵀ c` (for large
`t > 0`) and hence strict feasibility of `⟪a i, x⟫_ℝ ≥ b i`. -/
theorem strictly_feasible_of_oblique_separator {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (b : Fin m → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} {c : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hγ : 0 < γ) (hsep : ∀ i : Fin m, γ ≤ ⟪c, Matrix.toEuclideanLin P (a i)⟫_ℝ) :
    (∃ t : ℝ, 0 < t ∧ ∀ i : Fin m, b i < ⟪a i, t • Matrix.toEuclideanLin Pᵀ c⟫_ℝ) ∧
    (∃ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, b i < ⟪a i, x⟫_ℝ) := by
  let t : ℝ := (rhsSpread b + 1) / γ
  have ht_pos : 0 < t := div_pos (by linarith [rhsSpread_nonneg b]) hγ
  have hstrict : ∀ i : Fin m, b i < ⟪a i, t • Matrix.toEuclideanLin Pᵀ c⟫_ℝ := fun i ↦ by
    rw [real_inner_smul_right, ← inner_toEuclideanLin_left, real_inner_comm]
    have hmul : t * γ ≤ t * ⟪c, Matrix.toEuclideanLin P (a i)⟫_ℝ :=
      mul_le_mul_of_nonneg_left (hsep i) ht_pos.le
    have htγ : t * γ = rhsSpread b + 1 := div_mul_cancel₀ _ hγ.ne'
    linarith [le_rhsSpread b i]
  exact ⟨⟨t, ht_pos, hstrict⟩, ⟨t • Matrix.toEuclideanLin Pᵀ c, hstrict⟩⟩

end ObliqueRelaxation

/-! ### Corollary 4: Finite coordinate correction -/

section CoordinateCorrection

/-- Predicate characterizing a unit-step coordinate correction run for `G x ≥ b` with additive
selection tolerance `B`: once `G x_k ≥ b` componentwise, the iterate stays constant forever;
otherwise `x (k + 1) = x k + e_{i_k}` for a `B`-approximately most-violated coordinate `i_k`. -/
def IsCoordCorrectionRun {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (B : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, ((∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i) ∧ x (k + 1) = x k) ∨
    ((∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧ ∃ i_k : Fin n,
      (∀ i : Fin n,
        (Matrix.toEuclideanLin G (x k) - b) i_k ≤ (Matrix.toEuclideanLin G (x k) - b) i + B) ∧
      x (k + 1) = x k + EuclideanSpace.single i_k (1 : ℝ))

theorem isCoordCorrectionRun_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (B : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsCoordCorrectionRun G b B x =
      ∀ k : ℕ, ((∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i) ∧ x (k + 1) = x k) ∨
        ((∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧ ∃ i_k : Fin n,
          (∀ i : Fin n, (Matrix.toEuclideanLin G (x k) - b) i_k ≤
            (Matrix.toEuclideanLin G (x k) - b) i + B) ∧
          x (k + 1) = x k + EuclideanSpace.single i_k (1 : ℝ)) := by
  unfold IsCoordCorrectionRun; rfl

@[simp, grind =] theorem isCoordCorrectionRun_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (B : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsCoordCorrectionRun G b B x ↔
      ∀ k : ℕ, ((∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i) ∧ x (k + 1) = x k) ∨
        ((∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧ ∃ i_k : Fin n,
          (∀ i : Fin n, (Matrix.toEuclideanLin G (x k) - b) i_k ≤
            (Matrix.toEuclideanLin G (x k) - b) i + B) ∧
          x (k + 1) = x k + EuclideanSpace.single i_k (1 : ℝ)) := by
  unfold IsCoordCorrectionRun; rfl

/-- Equivalent `Finset.inf'` characterization of `IsCoordCorrectionRun` for nonempty `Fin n`. -/
theorem isCoordCorrectionRun_iff_inf' {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (G : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (B : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsCoordCorrectionRun G b B x ↔
      ∀ k : ℕ, ((∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i) ∧ x (k + 1) = x k) ∨
        ((∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧ ∃ i_k : Fin n,
          (Matrix.toEuclideanLin G (x k) - b) i_k ≤
            Finset.univ.inf' hn (fun i ↦ (Matrix.toEuclideanLin G (x k) - b) i) + B ∧
          x (k + 1) = x k + EuclideanSpace.single i_k (1 : ℝ)) := by
  rw [isCoordCorrectionRun_iff]
  exact forall_congr' fun k ↦ or_congr_right (and_congr_right fun _ ↦
    exists_congr fun i_k ↦ and_congr_left fun _ ↦
      forall_le_add_iff_le_inf' hn (fun i ↦ (Matrix.toEuclideanLin G (x k) - b) i)
        ((Matrix.toEuclideanLin G (x k) - b) i_k) B)

/-- Once a coordinate correction run reaches a feasible point `x T`, it remains equal to `x T` for
all `k ≥ T`. -/
theorem IsCoordCorrectionRun.eq_of_feasible_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {B : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hrun : IsCoordCorrectionRun G b B x) {T : ℕ}
    (hfeas : ∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x T) i) {k : ℕ} (hk : T ≤ k) :
    x k = x T :=
  eq_of_stop_const (P := fun y ↦ ∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G y i)
    (fun j hj ↦ by
      rcases (isCoordCorrectionRun_iff G b B x).mp hrun j with ⟨_, hstay⟩ | ⟨⟨i, hi⟩, _⟩
      · exact hstay
      · exact absurd (hj i) (not_le_of_gt hi)) hfeas hk

/-- Identification of coordinate corrections as an oblique relaxation with constraint normals
`a i = Gᵀ e_i` and preconditioning matrix `P = (G⁻¹)ᵀ`. -/
theorem isCoordCorrectionRun_iff_isObliqueRelaxationRun {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G) (b : EuclideanSpace ℝ (Fin n)) (B : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsCoordCorrectionRun G b B x ↔
      IsObliqueRelaxationRun
        (fun i : Fin n ↦ Matrix.toEuclideanLin Gᵀ (EuclideanSpace.single i 1))
        (fun i ↦ b i) (G⁻¹)ᵀ B x := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hinner : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)),
      ⟪Matrix.toEuclideanLin Gᵀ (EuclideanSpace.single i (1 : ℝ)), y⟫_ℝ =
        Matrix.toEuclideanLin G y i := fun i y ↦ by
    rw [inner_toEuclideanLin_left, Matrix.transpose_transpose, real_inner_comm,
      inner_single_one_right]
  have hstep : ∀ i : Fin n,
      Matrix.toEuclideanLin (G⁻¹)ᵀ (Matrix.toEuclideanLin Gᵀ (EuclideanSpace.single i (1 : ℝ))) =
        EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    rw [← toEuclideanLin_mul_apply, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv G hdet,
      Matrix.transpose_one, toEuclideanLin_one_apply]
  rw [isCoordCorrectionRun_iff, isObliqueRelaxationRun_iff]
  exact forall_congr' fun k ↦ by simp only [hinner, hstep, PiLp.sub_apply]

private def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

private lemma norm_onesVec (n : ℕ) : ‖onesVec n‖ = Real.sqrt (n : ℝ) := by
  rw [EuclideanSpace.norm_eq]; simp [onesVec]

private lemma inner_onesVec_single {n : ℕ} (i : Fin n) :
    ⟪onesVec n, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := by
  rw [inner_single_one_right]; rfl

private lemma inner_onesVec_sub_le {n : ℕ} {z : ℕ → EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hstate : ∀ k : ℕ, ‖z k‖ ≤ M) (N : ℕ) :
    ⟪onesVec n, z N - z 0⟫_ℝ ≤ Real.sqrt (n : ℝ) * (M + ‖z 0‖) := calc
  ⟪onesVec n, z N - z 0⟫_ℝ ≤ ‖onesVec n‖ * ‖z N - z 0‖ := real_inner_le_norm _ _
  _ = Real.sqrt (n : ℝ) * ‖z N - z 0‖ := by rw [norm_onesVec]
  _ ≤ Real.sqrt (n : ℝ) * (‖z N‖ + ‖z 0‖) :=
    mul_le_mul_of_nonneg_left (norm_sub_le (z N) (z 0)) (Real.sqrt_nonneg _)
  _ ≤ Real.sqrt (n : ℝ) * (M + ‖z 0‖) :=
    mul_le_mul_of_nonneg_left (by linarith [hstate N]) (Real.sqrt_nonneg _)

private noncomputable def coordUpdateSet (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact Finset.univ.image (Option.elim' (0 : EuclideanSpace ℝ (Fin n))
    fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))

private lemma zero_mem_coordUpdateSet (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ coordUpdateSet n := by
  classical exact Finset.mem_image.mpr ⟨none, Finset.mem_univ none, rfl⟩

private lemma single_mem_coordUpdateSet {n : ℕ} (i : Fin n) :
    EuclideanSpace.single i (1 : ℝ) ∈ coordUpdateSet n := by
  classical exact Finset.mem_image.mpr ⟨some i, Finset.mem_univ (some i), rfl⟩

private lemma zero_mem_convexHull_coordUpdateSet (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      convexHull ℝ (coordUpdateSet n : Set (EuclideanSpace ℝ (Fin n))) :=
  subset_convexHull ℝ (coordUpdateSet n : Set (EuclideanSpace ℝ (Fin n)))
    (Finset.mem_coe.mpr (zero_mem_coordUpdateSet n))

private lemma coord_score_stopped {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {b x_k z_k : EuclideanSpace ℝ (Fin n)} {B : ℝ} (hB : 0 ≤ B)
    (hGz : Matrix.toEuclideanLin G z_k = Matrix.toEuclideanLin G x_k - b)
    (hfeas : ∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G x_k i)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ coordUpdateSet n) :
    ⟪Matrix.toEuclideanLin G z_k, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤
      ⟪Matrix.toEuclideanLin G z_k, v⟫_ℝ + B := by
  classical
  rcases Finset.mem_image.mp hv with ⟨o, _, rfl⟩
  rw [inner_zero_right]
  cases o with
  | none => simp only [Option.elim'_none, inner_zero_right]; linarith
  | some i =>
    simp only [Option.elim'_some]; rw [hGz, inner_single_one_right, PiLp.sub_apply]
    linarith [hfeas i]

private lemma coord_score_active {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {b x_k z_k : EuclideanSpace ℝ (Fin n)} {B : ℝ} {i₀ i_k : Fin n}
    (hGz : Matrix.toEuclideanLin G z_k = Matrix.toEuclideanLin G x_k - b)
    (hi₀ : Matrix.toEuclideanLin G x_k i₀ < b i₀)
    (hsel : ∀ i : Fin n,
      (Matrix.toEuclideanLin G x_k - b) i_k ≤ (Matrix.toEuclideanLin G x_k - b) i + B)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ coordUpdateSet n) :
    ⟪Matrix.toEuclideanLin G z_k, EuclideanSpace.single i_k (1 : ℝ)⟫_ℝ ≤
      ⟪Matrix.toEuclideanLin G z_k, v⟫_ℝ + B := by
  classical
  rcases Finset.mem_image.mp hv with ⟨o, _, rfl⟩
  rw [hGz, inner_single_one_right]
  cases o with
  | none =>
    simp only [Option.elim'_none, inner_zero_right]
    have hi0_neg : (Matrix.toEuclideanLin G x_k - b) i₀ < 0 := by rw [PiLp.sub_apply]; linarith
    linarith [hsel i₀]
  | some i => simp only [Option.elim'_some]; rw [inner_single_one_right]; exact hsel i

private lemma coord_first_stop {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {x : ℕ → EuclideanSpace ℝ (Fin n)} {R : ℕ → Prop}
    (hterm : ∃ k : ℕ, ∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i)
    (hconst : ∀ T : ℕ, (∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x T) i) →
      ∀ k ≥ T, x k = x T)
    (hR : ∀ T : ℕ, (∀ k < T, ∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) → R T) :
    ∃! T : ℕ, (∀ k < T, ∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧
      (∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x T) i) ∧ (∀ k ≥ T, x k = x T) ∧ R T := by
  have huniq := existsUnique_first_stop
    (P := fun k ↦ ∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i)
    (Q := fun T ↦ (∀ k ≥ T, x k = x T) ∧ R T) hterm
    fun T hlt hfeas ↦ ⟨hconst T hfeas,
      hR T fun k hk ↦ by have h := hlt k hk; push Not at h; exact h⟩
  simpa only [not_forall, not_le] using huniq

/-- **Corollary 4** (Finite coordinate correction): for any `G : Matrix (Fin n) (Fin n) ℝ` with
positive-definite symmetric part, there exists a uniform constant `C ≥ 1` depending only on
`(n, G)` such that for every `b`, every `B ≥ 0`, and every coordinate correction run `x`, setting
`x_eq = G⁻¹ b` and `ρ = ‖x 0 - x_eq‖`, we have the state bound `‖x k - x_eq‖ ≤ C * (1 + ρ + B)`
and finite termination after a unique number `T` of corrections satisfying
`(T : ℝ) ≤ Real.sqrt n * (C * (1 + B) + (C + 1) * ρ)`. -/
theorem coordinate_correction_termination {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ((1 / 2 : ℝ) • (G + Gᵀ)).PosDef) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (b : EuclideanSpace ℝ (Fin n)) (B : ℝ), 0 ≤ B →
        ∀ x : ℕ → EuclideanSpace ℝ (Fin n), IsCoordCorrectionRun G b B x →
          let x_eq : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G⁻¹ b
          let ρ : ℝ := ‖x 0 - x_eq‖
          Matrix.toEuclideanLin G x_eq = b ∧
          (∀ k : ℕ, ‖x k - x_eq‖ ≤ C * (1 + ρ + B)) ∧
          BddAbove (Set.range fun k : ℕ ↦ ‖x k - x_eq‖) ∧
          (⨆ k : ℕ, ‖x k - x_eq‖) ≤ C * (1 + ρ + B) ∧
          ∃! T : ℕ, (∀ k < T, ∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧
            (∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x T) i) ∧ (∀ k ≥ T, x k = x T) ∧
            (T : ℝ) ≤ Real.sqrt (n : ℝ) * (C * (1 + B) + (C + 1) * ρ) := by
  have hunit : IsUnit G := isUnit_of_symmPart_posDef hG
  have hU_ne : (coordUpdateSet n).Nonempty := ⟨0, zero_mem_coordUpdateSet n⟩
  obtain ⟨C, hC⟩ := exists_hasCyclingBound (coordUpdateSet n) hU_ne
    (zero_mem_convexHull_coordUpdateSet n) (Matrix.toEuclideanLin G)
    (isCoerciveLinearMap_toEuclideanLin_of_symmPart_posDef G hG)
  refine ⟨C, hC.one_le, fun b B hB x hrun ↦ ?_⟩
  let x_eq : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G⁻¹ b
  let ρ : ℝ := ‖x 0 - x_eq‖
  let z : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x k - x_eq
  have hx_eq : Matrix.toEuclideanLin G x_eq = b := toEuclideanLin_mul_inv_apply hunit b
  have hGz : ∀ k : ℕ, Matrix.toEuclideanLin G (z k) = Matrix.toEuclideanLin G (x k) - b :=
    fun k ↦ by dsimp [z]; rw [map_sub, hx_eq]
  have hstep : ∀ k : ℕ, ∃ u : EuclideanSpace ℝ (Fin n),
      u ∈ coordUpdateSet n ∧ z (k + 1) = z k + u ∧ ∀ v ∈ coordUpdateSet n,
        ⟪Matrix.toEuclideanLin G (z k), u⟫_ℝ ≤ ⟪Matrix.toEuclideanLin G (z k), v⟫_ℝ + B :=
    fun k ↦ by
      rcases (isCoordCorrectionRun_iff G b B x).mp hrun k with
        ⟨hfeas, hstay⟩ | ⟨⟨i₀, hi₀⟩, ⟨i_k, hsel, hupd⟩⟩
      · exact ⟨0, zero_mem_coordUpdateSet n, by dsimp [z]; rw [hstay, add_zero],
          fun _ hv ↦ coord_score_stopped hB (hGz k) hfeas hv⟩
      · exact ⟨EuclideanSpace.single i_k (1 : ℝ), single_mem_coordUpdateSet i_k,
          by dsimp [z]; rw [hupd]; abel, fun _ hv ↦ coord_score_active (hGz k) hi₀ hsel hv⟩
  choose u hu_mem hu_step hu_opt using hstep
  have htraj : IsApproxTrajectory (coordUpdateSet n) (Matrix.toEuclideanLin G) B z u :=
    (isApproxTrajectory_iff_forall_mem hU_ne (Matrix.toEuclideanLin G) B z u).mpr
      ⟨(isPerceptronTrajectory_iff (coordUpdateSet n) z u).mpr fun k ↦ ⟨hu_mem k, hu_step k⟩,
        hu_opt⟩
  have hstate : ∀ k : ℕ, ‖x k - x_eq‖ ≤ C * (1 + ρ + B) := fun k ↦ hC.norm_le hB htraj k
  have hprogress : ∀ N : ℕ, (∀ k < N, ∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) →
      (N : ℝ) = ⟪onesVec n, z N - z 0⟫_ℝ := fun N hact ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hprev := ih fun k hk ↦ hact k (Nat.lt_succ_of_lt hk)
      obtain ⟨i₀, hi₀⟩ := hact N (Nat.lt_succ_self N)
      rcases (isCoordCorrectionRun_iff G b B x).mp hrun N with ⟨hfeas, _⟩ | ⟨_, ⟨i_N, _, hupd⟩⟩
      · exact absurd (hfeas i₀) (not_le_of_gt hi₀)
      · have hdiff : z (N + 1) - z 0 = (z N - z 0) + EuclideanSpace.single i_N (1 : ℝ) := by
          dsimp [z]; rw [hupd]; abel
        rw [hdiff, inner_add_right, inner_onesVec_single, ← hprev, Nat.cast_succ]
  have hcount : ∀ N : ℕ, (∀ k < N, ∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) →
      (N : ℝ) ≤ Real.sqrt (n : ℝ) * (C * (1 + B) + (C + 1) * ρ) := fun N hact ↦ by
    rw [hprogress N hact]
    exact (inner_onesVec_sub_le hstate N).trans_eq (by dsimp [z, ρ]; ring)
  have hterm : ∃ k : ℕ, ∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i := by
    by_contra hinf; push Not at hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (n : ℝ) * (C * (1 + B) + (C + 1) * ρ))
    linarith [hcount N fun k _ ↦ hinf k]
  exact ⟨hx_eq, hstate, ⟨_, Set.forall_mem_range.mpr hstate⟩, ciSup_le hstate,
    coord_first_stop hterm (fun _ hfeas _ hk ↦ hrun.eq_of_feasible_le hfeas hk) hcount⟩

end CoordinateCorrection

/-! ### Inexact residual and weighted step-length extensions -/

section Extensions

/-- Predicate characterizing a coordinate correction run with uniformly bounded residual errors:
the stopping test checks exact feasibility `G x_k ≥ b`; before stopping, available residuals
`r_hat k i` approximate `(G x_k - b)_i` within `ε`, and the chosen coordinate `i_k` minimizes
`r_hat k` up to additive error `η`. -/
def IsInexactCoordCorrectionRun {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (ε η : ℝ) (r_hat : ℕ → Fin n → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, ((∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i) ∧ x (k + 1) = x k) ∨
    ((∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧
      (∀ i : Fin n, |r_hat k i - (Matrix.toEuclideanLin G (x k) - b) i| ≤ ε) ∧
      ∃ i_k : Fin n, (∀ i : Fin n, r_hat k i_k ≤ r_hat k i + η) ∧
        x (k + 1) = x k + EuclideanSpace.single i_k (1 : ℝ))

theorem isInexactCoordCorrectionRun_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (ε η : ℝ) (r_hat : ℕ → Fin n → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsInexactCoordCorrectionRun G b ε η r_hat x =
      ∀ k : ℕ, ((∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i) ∧ x (k + 1) = x k) ∨
        ((∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧
          (∀ i : Fin n, |r_hat k i - (Matrix.toEuclideanLin G (x k) - b) i| ≤ ε) ∧
          ∃ i_k : Fin n, (∀ i : Fin n, r_hat k i_k ≤ r_hat k i + η) ∧
            x (k + 1) = x k + EuclideanSpace.single i_k (1 : ℝ)) := by
  unfold IsInexactCoordCorrectionRun; rfl

@[simp, grind =] theorem isInexactCoordCorrectionRun_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (ε η : ℝ) (r_hat : ℕ → Fin n → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsInexactCoordCorrectionRun G b ε η r_hat x ↔
      ∀ k : ℕ, ((∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i) ∧ x (k + 1) = x k) ∨
        ((∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧
          (∀ i : Fin n, |r_hat k i - (Matrix.toEuclideanLin G (x k) - b) i| ≤ ε) ∧
          ∃ i_k : Fin n, (∀ i : Fin n, r_hat k i_k ≤ r_hat k i + η) ∧
            x (k + 1) = x k + EuclideanSpace.single i_k (1 : ℝ)) := by
  unfold IsInexactCoordCorrectionRun; rfl

/-- Reduction of uniformly bounded residual errors (`ε`) and `η`-optimal selection to exact-model
coordinate corrections with additive tolerance `B = η + 2 * ε`. -/
theorem IsInexactCoordCorrectionRun.toCoordCorrectionRun {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {ε η : ℝ} {r_hat : ℕ → Fin n → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hrun : IsInexactCoordCorrectionRun G b ε η r_hat x) :
    IsCoordCorrectionRun G b (η + 2 * ε) x := by
  rw [isCoordCorrectionRun_iff]; intro k
  rcases (isInexactCoordCorrectionRun_iff G b ε η r_hat x).mp hrun k with
    hstop | ⟨hinfeas, herr, ⟨i_k, hsel, hupd⟩⟩
  · exact Or.inl hstop
  · refine Or.inr ⟨hinfeas, ⟨i_k, fun i ↦ ?_, hupd⟩⟩
    linarith [(abs_le.mp (herr i_k)).1, (abs_le.mp (herr i)).2, hsel i]

/-- Finite termination and state/count bounds for coordinate corrections with uniformly bounded
residual errors `ε ≥ 0` and selection error `η ≥ 0` (no error decay), using `B = η + 2 * ε`. -/
theorem inexact_coordinate_correction_termination {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ((1 / 2 : ℝ) • (G + Gᵀ)).PosDef) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (b : EuclideanSpace ℝ (Fin n)) (ε η : ℝ), 0 ≤ ε → 0 ≤ η →
        ∀ (r_hat : ℕ → Fin n → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)),
          IsInexactCoordCorrectionRun G b ε η r_hat x →
            let x_eq : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G⁻¹ b
            let ρ : ℝ := ‖x 0 - x_eq‖
            let B : ℝ := η + 2 * ε
            Matrix.toEuclideanLin G x_eq = b ∧
            (∀ k : ℕ, ‖x k - x_eq‖ ≤ C * (1 + ρ + B)) ∧
            ∃! T : ℕ, (∀ k < T, ∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧
              (∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x T) i) ∧ (∀ k ≥ T, x k = x T) ∧
              (T : ℝ) ≤ Real.sqrt (n : ℝ) * (C * (1 + B) + (C + 1) * ρ) := by
  obtain ⟨C, hC_one, hC_term⟩ := coordinate_correction_termination G hG
  refine ⟨C, hC_one, fun b ε η hε hη r_hat x hrun ↦ ?_⟩
  obtain ⟨hx_eq, hstate, _, _, hT⟩ :=
    hC_term b (η + 2 * ε) (by linarith) x hrun.toCoordCorrectionRun
  exact ⟨hx_eq, hstate, hT⟩

/-- Predicate characterizing a weighted coordinate correction run for `G x ≥ b` with nonnegative
step lengths `0 ≤ w k ≤ w_bar` before stopping and additive selection tolerance `B`. -/
def IsWeightedCoordCorrectionRun {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (w_bar B : ℝ) (w : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, ((∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i) ∧ x (k + 1) = x k) ∨
    ((∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧
      ∃ i_k : Fin n,
        (∀ i : Fin n,
          (Matrix.toEuclideanLin G (x k) - b) i_k ≤ (Matrix.toEuclideanLin G (x k) - b) i + B) ∧
        x (k + 1) = x k + w k • EuclideanSpace.single i_k (1 : ℝ))

theorem isWeightedCoordCorrectionRun_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (w_bar B : ℝ) (w : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsWeightedCoordCorrectionRun G b w_bar B w x =
      ∀ k : ℕ, ((∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i) ∧ x (k + 1) = x k) ∨
        ((∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧
          ∃ i_k : Fin n, (∀ i : Fin n, (Matrix.toEuclideanLin G (x k) - b) i_k ≤
            (Matrix.toEuclideanLin G (x k) - b) i + B) ∧
            x (k + 1) = x k + w k • EuclideanSpace.single i_k (1 : ℝ)) := by
  unfold IsWeightedCoordCorrectionRun; rfl

@[simp, grind =] theorem isWeightedCoordCorrectionRun_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (w_bar B : ℝ) (w : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsWeightedCoordCorrectionRun G b w_bar B w x ↔
      ∀ k : ℕ, ((∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i) ∧ x (k + 1) = x k) ∨
        ((∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧
          ∃ i_k : Fin n, (∀ i : Fin n, (Matrix.toEuclideanLin G (x k) - b) i_k ≤
            (Matrix.toEuclideanLin G (x k) - b) i + B) ∧
            x (k + 1) = x k + w k • EuclideanSpace.single i_k (1 : ℝ)) := by
  unfold IsWeightedCoordCorrectionRun; rfl

/-- Once a weighted coordinate correction run reaches a feasible point `x T`, it remains equal to
`x T` for all `k ≥ T`. -/
theorem IsWeightedCoordCorrectionRun.eq_of_feasible_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {w_bar B : ℝ} {w : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hrun : IsWeightedCoordCorrectionRun G b w_bar B w x)
    {T : ℕ} (hfeas : ∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x T) i) {k : ℕ} (hk : T ≤ k) :
    x k = x T :=
  eq_of_stop_const (P := fun y ↦ ∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G y i)
    (fun j hj ↦ by
      rcases (isWeightedCoordCorrectionRun_iff G b w_bar B w x).mp hrun j with
        ⟨_, hstay⟩ | ⟨⟨i, hi⟩, _⟩
      · exact hstay
      · exact absurd (hj i) (not_le_of_gt hi)) hfeas hk

/-- Weighted coordinate corrections: there exists a uniform constant `C_w ≥ 1` depending only on
`(n, G)` such that every weighted coordinate correction run with `0 ≤ w k ≤ w_bar` satisfies
`‖x k - G⁻¹ b‖ ≤ C_w * (w_bar + ρ + B)` and:
1. under a uniform positive lower bound `0 < w_min ≤ w k` before stopping, the run terminates in a
   unique finite number `T` of corrections with
   `(T : ℝ) ≤ (Real.sqrt n / w_min) * (C_w * (w_bar + ρ + B) + ρ)`;
2. more generally, whenever `∑ k < N, w k → ∞`, the run terminates in a unique finite number `T`
   of corrections with `∑ k < T, w k ≤ Real.sqrt n * (C_w * (w_bar + ρ + B) + ρ)`. -/
theorem weighted_coordinate_correction_termination {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ((1 / 2 : ℝ) • (G + Gᵀ)).PosDef) :
    ∃ C_w : ℝ, 1 ≤ C_w ∧
      ∀ (b : EuclideanSpace ℝ (Fin n)) (w_bar B : ℝ), 0 ≤ w_bar → 0 ≤ B →
        ∀ (w : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)),
          IsWeightedCoordCorrectionRun G b w_bar B w x →
            let x_eq : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G⁻¹ b
            let ρ : ℝ := ‖x 0 - x_eq‖
            Matrix.toEuclideanLin G x_eq = b ∧
            (∀ k : ℕ, ‖x k - x_eq‖ ≤ C_w * (w_bar + ρ + B)) ∧
            BddAbove (Set.range fun k : ℕ ↦ ‖x k - x_eq‖) ∧
            (⨆ k : ℕ, ‖x k - x_eq‖) ≤ C_w * (w_bar + ρ + B) ∧
            (∀ w_min : ℝ, 0 < w_min →
              (∀ k : ℕ, (∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) → w_min ≤ w k) →
              ∃! T : ℕ, (∀ k < T, ∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧
                (∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x T) i) ∧ (∀ k ≥ T, x k = x T) ∧
                (T : ℝ) ≤ (Real.sqrt (n : ℝ) / w_min) * (C_w * (w_bar + ρ + B) + ρ)) ∧
            (Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, w k) atTop atTop →
              ∃! T : ℕ, (∀ k < T, ∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) ∧
                (∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x T) i) ∧ (∀ k ≥ T, x k = x T) ∧
                ∑ k ∈ Finset.range T, w k ≤
                  Real.sqrt (n : ℝ) * (C_w * (w_bar + ρ + B) + ρ)) := by
  have hunit : IsUnit G := isUnit_of_symmPart_posDef hG
  have hU_ne : (coordUpdateSet n).Nonempty := ⟨0, zero_mem_coordUpdateSet n⟩
  obtain ⟨C_w, hCw⟩ := exists_hasWeightedCyclingBound (coordUpdateSet n) hU_ne
    (zero_mem_convexHull_coordUpdateSet n) (Matrix.toEuclideanLin G)
    (isCoerciveLinearMap_toEuclideanLin_of_symmPart_posDef G hG)
  refine ⟨C_w, hCw.one_le, fun b w_bar B hw_bar hB w x hrun ↦ ?_⟩
  let x_eq : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G⁻¹ b
  let ρ : ℝ := ‖x 0 - x_eq‖
  let z : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x k - x_eq
  have hx_eq : Matrix.toEuclideanLin G x_eq = b := toEuclideanLin_mul_inv_apply hunit b
  have hGz : ∀ k : ℕ, Matrix.toEuclideanLin G (z k) = Matrix.toEuclideanLin G (x k) - b :=
    fun k ↦ by dsimp [z]; rw [map_sub, hx_eq]
  have hstep : ∀ k : ℕ, ∃ (wk : ℝ) (uk : EuclideanSpace ℝ (Fin n)),
      uk ∈ coordUpdateSet n ∧ 0 ≤ wk ∧ wk ≤ w_bar ∧ z (k + 1) = z k + wk • uk ∧
      ⟪Matrix.toEuclideanLin G (z k), uk⟫_ℝ ≤
        minLinearScore (coordUpdateSet n) (Matrix.toEuclideanLin G (z k)) + B := fun k ↦ by
    obtain ⟨v, hv, hveq⟩ := exists_mem_minLinearScore_eq hU_ne (Matrix.toEuclideanLin G (z k))
    rcases (isWeightedCoordCorrectionRun_iff G b w_bar B w x).mp hrun k with
      ⟨hfeas, hstay⟩ | ⟨⟨i₀, hi₀⟩, hw0, hwle, ⟨i_k, hsel, hupd⟩⟩
    · exact ⟨0, 0, zero_mem_coordUpdateSet n, le_rfl, hw_bar,
        by dsimp [z]; rw [hstay, zero_smul, add_zero],
        hveq ▸ coord_score_stopped hB (hGz k) hfeas hv⟩
    · exact ⟨w k, EuclideanSpace.single i_k (1 : ℝ), single_mem_coordUpdateSet i_k, hw0, hwle,
        by dsimp [z]; rw [hupd]; abel, hveq ▸ coord_score_active (hGz k) hi₀ hsel hv⟩
  choose w' u hu_mem hw'0 hw'le hu_step hu_opt using hstep
  have htraj : IsWeightedApproxTrajectory (coordUpdateSet n) (Matrix.toEuclideanLin G)
      w_bar B z w' u :=
    (isWeightedApproxTrajectory_iff (coordUpdateSet n) (Matrix.toEuclideanLin G)
      w_bar B z w' u).mpr fun k ↦ ⟨hu_mem k, hw'0 k, hw'le k, hu_step k, hu_opt k⟩
  have hstate : ∀ k : ℕ, ‖x k - x_eq‖ ≤ C_w * (w_bar + ρ + B) :=
    fun k ↦ hCw.norm_le hw_bar hB htraj k
  have hprogress : ∀ N : ℕ, (∀ k < N, ∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) →
      ∑ k ∈ Finset.range N, w k = ⟪onesVec n, z N - z 0⟫_ℝ := fun N hact ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hprev := ih fun k hk ↦ hact k (Nat.lt_succ_of_lt hk)
      obtain ⟨i₀, hi₀⟩ := hact N (Nat.lt_succ_self N)
      rcases (isWeightedCoordCorrectionRun_iff G b w_bar B w x).mp hrun N with
        ⟨hfeas, _⟩ | ⟨_, _, _, ⟨i_N, _, hupd⟩⟩
      · exact absurd (hfeas i₀) (not_le_of_gt hi₀)
      · have hdiff : z (N + 1) - z 0 =
            (z N - z 0) + w N • EuclideanSpace.single i_N (1 : ℝ) := by
          dsimp [z]; rw [hupd]; abel
        rw [Finset.sum_range_succ, hdiff, inner_add_right, real_inner_smul_right,
          inner_onesVec_single, mul_one, hprev]
  have hsum_le : ∀ N : ℕ, (∀ k < N, ∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) →
      ∑ k ∈ Finset.range N, w k ≤ Real.sqrt (n : ℝ) * (C_w * (w_bar + ρ + B) + ρ) :=
    fun N hact ↦ by rw [hprogress N hact]; exact inner_onesVec_sub_le hstate N
  refine ⟨hx_eq, hstate, ⟨_, Set.forall_mem_range.mpr hstate⟩, ciSup_le hstate, ?_, ?_⟩
  · intro w_min hw_min hw_ge
    have hcount : ∀ N : ℕ, (∀ k < N, ∃ i : Fin n, Matrix.toEuclideanLin G (x k) i < b i) →
        (N : ℝ) ≤ (Real.sqrt (n : ℝ) / w_min) * (C_w * (w_bar + ρ + B) + ρ) := fun N hact ↦ by
      have hlb : (N : ℝ) * w_min ≤ ∑ k ∈ Finset.range N, w k := calc
        (N : ℝ) * w_min = ∑ _k ∈ Finset.range N, w_min := by simp
        _ ≤ ∑ k ∈ Finset.range N, w k :=
          Finset.sum_le_sum fun k hk ↦ hw_ge k (hact k (Finset.mem_range.mp hk))
      rw [div_mul_eq_mul_div, le_div_iff₀ hw_min]; exact hlb.trans (hsum_le N hact)
    have hterm : ∃ k : ℕ, ∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i := by
      by_contra hinf; push Not at hinf
      obtain ⟨N, hN⟩ :=
        exists_nat_gt ((Real.sqrt (n : ℝ) / w_min) * (C_w * (w_bar + ρ + B) + ρ))
      linarith [hcount N fun k _ ↦ hinf k]
    exact coord_first_stop hterm (fun _ hfeas _ hk ↦ hrun.eq_of_feasible_le hfeas hk) hcount
  · intro hdiv
    have hterm : ∃ k : ℕ, ∀ i : Fin n, b i ≤ Matrix.toEuclideanLin G (x k) i := by
      by_contra hinf; push Not at hinf
      obtain ⟨N, hN⟩ :=
        (hdiv.eventually_gt_atTop (Real.sqrt (n : ℝ) * (C_w * (w_bar + ρ + B) + ρ))).exists
      linarith [hsum_le N fun k _ ↦ hinf k]
    exact coord_first_stop hterm (fun _ hfeas _ hk ↦ hrun.eq_of_feasible_le hfeas hk) hsum_le

end Extensions

end Papers.arxiv_2609_18342
