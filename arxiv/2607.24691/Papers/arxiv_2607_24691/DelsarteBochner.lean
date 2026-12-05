module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Matić, Radoš Radoičić, "A
   computer-assisted proof of Kuperberg's six-cylinder conjecture", arXiv:2607.24691,
   https://arxiv.org/abs/2607.24691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2607_24691.Defs
import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Delsarte–Bochner Supremum and Cardinality Bound

General Delsarte–Bochner method for bounding the cardinality of non-overlapping configurations in
`SO(3)` using finite families of `D_l`-orthogonal matrix representations `T^l` and symmetric
positive-semidefinite weight matrices `C_l`.

## Main declarations

* `Papers.arxiv_2607_24691.rep_det_sq_eq_one`, `rep_det_eq_one_or_neg_one`, `rep_isUnit`,
  `rep_one`, `rep_inv`, `rep_inv_eq`, `rep_inv_mul_eq`: basic properties of `D`-orthogonal
  representations of `SO(3)`.
* `Papers.arxiv_2607_24691.dbSum`, `dbSum_one`, `dbSup`, `bddAbove_dbSum_image`,
  `dbSum_le_dbSup`, `dbSup_le`: the Delsarte–Bochner sum, its supremum over the safe zone
  `safeZone`, and boundedness above.
* `Papers.arxiv_2607_24691.trace_diagonal_inv_mul_eq`, `trace_diagonal_inv_mul_one_eq`:
  explicit entrywise pairing when `D` is diagonal and `C` is symmetric.
* `Papers.arxiv_2607_24691.trace_inv_mul_nonneg`, `card_le_dbBound`:
  the Delsarte–Bochner cardinality upper bound for finite non-overlapping subsets of `SO(3)`.

## Source correspondence

* `cylindersKuperberg.tex` (`arXiv:2607.24691`):
  - Section 3:
    - `\label{lem:Torth}`: `rep_det_sq_eq_one`, `rep_det_eq_one_or_neg_one`, `rep_isUnit`,
      `rep_one`, `rep_inv`, `rep_inv_eq`, `rep_inv_mul_eq`.
    - `\label{def:DB}`: `dbSum`, `dbSum_one`, `dbSup`, `bddAbove_dbSum_image`, `dbSum_le_dbSup`,
      `dbSup_le`.
    - `\label{rem:entrywise}`: `trace_diagonal_inv_mul_eq`, `trace_diagonal_inv_mul_one_eq`.
    - `\label{thm:dbBound}`, `\label{eq:dbBound}`: `trace_inv_mul_nonneg`, `card_le_dbBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24691

open scoped Matrix

/-! ### Properties of `D`-orthogonal representations -/

private lemma posDef_isUnit_det {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    IsUnit D.det :=
  (ne_of_gt hD.det_pos).isUnit

/-- Any matrix preserving a positive-definite bilinear form `D` has determinant squared `1`. -/
theorem rep_det_sq_eq_one {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {T : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hOrth : ∀ g, (T g)ᵀ * D * T g = D)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (T g).det ^ 2 = 1 := by
  have hdet := congrArg Matrix.det (hOrth g)
  simp only [Matrix.det_mul, Matrix.det_transpose] at hdet
  have hDne : D.det ≠ 0 := ne_of_gt hD.det_pos
  have hsq : (T g).det ^ 2 * D.det = 1 * D.det := by linarith [hdet]
  exact mul_right_cancel₀ hDne hsq

/-- Any `D`-orthogonal representation matrix has determinant `1` or `-1`. -/
theorem rep_det_eq_one_or_neg_one {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {T : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hOrth : ∀ g, (T g)ᵀ * D * T g = D)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (T g).det = 1 ∨ (T g).det = -1 :=
  sq_eq_one_iff.mp (rep_det_sq_eq_one hD hOrth g)

/-- Every matrix in a `D`-orthogonal representation is invertible. -/
theorem rep_isUnit {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {T : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hOrth : ∀ g, (T g)ᵀ * D * T g = D)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsUnit (T g) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hsq := rep_det_sq_eq_one hD hOrth g
  have hne : (T g).det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq
    exact zero_ne_one hsq
  exact hne.isUnit

/-- A multiplicative `D`-orthogonal representation maps the identity element to `1`. -/
theorem rep_one {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {T : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hMul : ∀ g₁ g₂, T (g₁ * g₂) = T g₁ * T g₂)
    (hOrth : ∀ g, (T g)ᵀ * D * T g = D) :
    T 1 = 1 := by
  have h1 : T 1 * T 1 = T 1 * 1 := by
    rw [← hMul 1 1, mul_one, mul_one]
  exact (rep_isUnit hD hOrth 1).mul_left_cancel h1

/-- A multiplicative `D`-orthogonal representation preserves inverses. -/
theorem rep_inv {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {T : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hMul : ∀ g₁ g₂, T (g₁ * g₂) = T g₁ * T g₂)
    (hOrth : ∀ g, (T g)ᵀ * D * T g = D)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    T g⁻¹ = (T g)⁻¹ := by
  have hu := rep_isUnit hD hOrth g
  have hdet : IsUnit (T g).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hmul : T g * T g⁻¹ = T g * (T g)⁻¹ := by
    rw [← hMul, mul_inv_cancel, rep_one hD hMul hOrth, Matrix.mul_nonsing_inv _ hdet]
  exact hu.mul_left_cancel hmul

/-- The inverse of a `D`-orthogonal representation matrix equals `D⁻¹ * (T g)ᵀ * D`. -/
theorem rep_inv_eq {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {T : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hOrth : ∀ g, (T g)ᵀ * D * T g = D)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (T g)⁻¹ = D⁻¹ * (T g)ᵀ * D := by
  have hDdet : IsUnit D.det := posDef_isUnit_det hD
  have hTdet : IsUnit (T g).det := (Matrix.isUnit_iff_isUnit_det _).mp (rep_isUnit hD hOrth g)
  calc (T g)⁻¹
      = 1 * (T g)⁻¹ := by rw [Matrix.one_mul]
    _ = (D⁻¹ * D) * (T g)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hDdet]
    _ = (D⁻¹ * ((T g)ᵀ * D * T g)) * (T g)⁻¹ := by rw [hOrth g]
    _ = (D⁻¹ * (T g)ᵀ * D) * (T g * (T g)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = D⁻¹ * (T g)ᵀ * D := by rw [Matrix.mul_nonsing_inv _ hTdet, Matrix.mul_one]

/-- Formula for `T (g₁⁻¹ * g₂)` in terms of `D`, `T g₁`, and `T g₂`. -/
theorem rep_inv_mul_eq {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {T : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hMul : ∀ g₁ g₂, T (g₁ * g₂) = T g₁ * T g₂)
    (hOrth : ∀ g, (T g)ᵀ * D * T g = D)
    (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    T (g₁⁻¹ * g₂) = D⁻¹ * (T g₁)ᵀ * D * T g₂ := by
  rw [hMul, rep_inv hD hMul hOrth, rep_inv_eq hD hOrth]

/-! ### Delsarte–Bochner sum and supremum -/

/-- The Delsarte–Bochner sum `∑ l, tr(D_l⁻¹ C_l T^l(g))` evaluated at `g ∈ SO(3)`. -/
noncomputable def dbSum {L : ℕ} {n : Fin L → ℕ}
    (D : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (T : ∀ l : Fin L, Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (C : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  ∑ l : Fin L, ((D l)⁻¹ * C l * T l g).trace

theorem dbSum_def {L : ℕ} {n : Fin L → ℕ}
    (D : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (T : ∀ l : Fin L, Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (C : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    dbSum D T C g = ∑ l : Fin L, ((D l)⁻¹ * C l * T l g).trace := by
  rw [dbSum]

/-- Evaluation of the Delsarte–Bochner sum at the identity rotation `1 ∈ SO(3)`. -/
theorem dbSum_one {L : ℕ} {n : Fin L → ℕ}
    {D : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {T : ∀ l : Fin L, Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (C : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (hD : ∀ l, (D l).PosDef)
    (hMul : ∀ l g₁ g₂, T l (g₁ * g₂) = T l g₁ * T l g₂)
    (hOrth : ∀ l g, (T l g)ᵀ * D l * T l g = D l) :
    dbSum D T C 1 = ∑ l : Fin L, ((D l)⁻¹ * C l).trace := by
  rw [dbSum_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [rep_one (hD l) (hMul l) (hOrth l), Matrix.mul_one]

/-- The Delsarte–Bochner supremum `\sup_{g ∈ \mathcal{D}} ∑ l, tr(D_l⁻¹ C_l T^l(g))`. -/
noncomputable def dbSup {L : ℕ} {n : Fin L → ℕ}
    (D : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (T : ∀ l : Fin L, Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (C : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ) : ℝ :=
  sSup (dbSum D T C '' safeZone)

theorem dbSup_def {L : ℕ} {n : Fin L → ℕ}
    (D : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (T : ∀ l : Fin L, Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (C : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ) :
    dbSup D T C = sSup (dbSum D T C '' safeZone) := by
  rw [dbSup]

/-- Coercivity lower bound for a real symmetric positive-definite matrix `D`. -/
private lemma exists_pos_mul_dotProduct_le {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : Fin n → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (D *ᵥ x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    simp [dotProduct]
  · let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ WithLp.ofLp v ⬝ᵥ (D *ᵥ WithLp.ofLp v)
    have hcomp : IsCompact S := isCompact_sphere 0 1
    have hne : S.Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩
      simp [S]
    have hcont : Continuous f := by
      have hcoord : ∀ i : Fin n, Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) :=
        fun i ↦ (EuclideanSpace.proj i).continuous
      have hmul : ∀ i : Fin n,
          Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ (D *ᵥ WithLp.ofLp v) i) := by
        intro i
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      simpa only [f, dotProduct] using show Continuous
        (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, v i * (D *ᵥ WithLp.ofLp v) i) by fun_prop
    obtain ⟨v₀, hv₀S, hv₀min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    let x₀ : Fin n → ℝ := fun i ↦ v₀ i
    have hv₀_ne : x₀ ≠ 0 := by
      intro h0
      have hnorm : ‖v₀‖ = 1 := by simpa [S] using hv₀S
      have hv₀0 : v₀ = 0 := by
        ext i
        exact congrFun h0 i
      rw [hv₀0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hμ : 0 < f v₀ := by
      simpa [f, x₀] using hD.dotProduct_mulVec_pos hv₀_ne
    refine ⟨f v₀, hμ, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
      have hv_ne : v ≠ 0 := by
        intro h0
        apply hx
        ext i
        exact congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) h0
      have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have huS : (‖v‖⁻¹ • v) ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hle : f v₀ ≤ f (‖v‖⁻¹ • v) := hv₀min huS
      have hdot : x ⬝ᵥ x = ‖v‖ ^ 2 := by
        have := real_inner_self_eq_norm_sq v
        rw [← this, PiLp.inner_apply]
        simp [v, dotProduct, sq]
      have hfu : f (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * (x ⬝ᵥ (D *ᵥ x)) := by
        rw [show f (‖v‖⁻¹ • v) = (‖v‖⁻¹ • x) ⬝ᵥ (D *ᵥ (‖v‖⁻¹ • x)) from rfl,
          Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hfu] at hle
      have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnorm_pos
      have hmul_le := mul_le_mul_of_nonneg_right hle hsq_pos.le
      have hrhs : (‖v‖ ^ 2)⁻¹ * (x ⬝ᵥ (D *ᵥ x)) * ‖v‖ ^ 2 = x ⬝ᵥ (D *ᵥ x) := by
        rw [mul_right_comm, inv_mul_cancel₀ hsq_pos.ne', one_mul]
      rw [hrhs, ← hdot] at hmul_le
      exact hmul_le

/-- Uniform trace bound for any matrix `M` satisfying `Mᵀ * D * M = D`. -/
private lemma exists_trace_bound_of_posDef {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ B : ℝ, ∀ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ * D * M = D → (A * M).trace ≤ B := by
  obtain ⟨μ, hμ, hcoerc⟩ := exists_pos_mul_dotProduct_le hD
  refine ⟨∑ i : Fin n, ∑ j : Fin n, |A i j| * (1 + D i i / μ), fun M hM ↦ ?_⟩
  have hentry : ∀ j i : Fin n, |M j i| ≤ 1 + D i i / μ := by
    intro j i
    let col : Fin n → ℝ := M *ᵥ Pi.single i 1
    have hcol_apply : ∀ k, col k = M k i := by
      intro k
      simp [col]
    have hquad : col ⬝ᵥ (D *ᵥ col) = D i i := by
      calc col ⬝ᵥ (D *ᵥ col)
          = (Pi.single i (1 : ℝ) ᵥ* Mᵀ) ⬝ᵥ ((D * M) *ᵥ Pi.single i 1) := by
            simp only [col, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
        _ = Pi.single i (1 : ℝ) ⬝ᵥ (Mᵀ *ᵥ ((D * M) *ᵥ Pi.single i 1)) := by
            rw [← Matrix.dotProduct_mulVec]
        _ = Pi.single i (1 : ℝ) ⬝ᵥ ((Mᵀ * D * M) *ᵥ Pi.single i 1) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Pi.single i (1 : ℝ) ⬝ᵥ (D *ᵥ Pi.single i 1) := by rw [hM]
        _ = D i i := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hsq_sum : (M j i) ^ 2 ≤ col ⬝ᵥ col := by
      have hterm : (M j i) ^ 2 = col j * col j := by rw [hcol_apply, sq]
      rw [hterm, dotProduct]
      exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (col k)) (Finset.mem_univ j)
    have hsq_le : (M j i) ^ 2 ≤ D i i / μ := by
      have h1 := hcoerc col
      rw [hquad] at h1
      have h2 : μ * (M j i) ^ 2 ≤ D i i := le_trans (mul_le_mul_of_nonneg_left hsq_sum hμ.le) h1
      exact (le_div_iff₀ hμ).mpr (by linarith)
    have habs : |M j i| ≤ 1 + (M j i) ^ 2 := by
      nlinarith [sq_nonneg (|M j i| - 1), sq_abs (M j i)]
    linarith
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc A i j * M j i
      ≤ |A i j * M j i| := le_abs_self _
    _ = |A i j| * |M j i| := abs_mul _ _
    _ ≤ |A i j| * (1 + D i i / μ) := mul_le_mul_of_nonneg_left (hentry j i) (abs_nonneg _)

/-- The image of the safe zone under `dbSum D T C` is bounded above. -/
theorem bddAbove_dbSum_image {L : ℕ} {n : Fin L → ℕ}
    {D : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {T : ∀ l : Fin L, Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (C : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (hD : ∀ l, (D l).PosDef)
    (hOrth : ∀ l g, (T l g)ᵀ * D l * T l g = D l) :
    BddAbove (dbSum D T C '' safeZone) := by
  have hB : ∀ l : Fin L, ∃ B : ℝ, ∀ g, ((D l)⁻¹ * C l * T l g).trace ≤ B := fun l ↦ by
    obtain ⟨B, hB⟩ := exists_trace_bound_of_posDef (hD l) ((D l)⁻¹ * C l)
    exact ⟨B, fun g ↦ hB (T l g) (hOrth l g)⟩
  choose B hB using hB
  refine ⟨∑ l : Fin L, B l, ?_⟩
  rintro _ ⟨g, _, rfl⟩
  rw [dbSum_def]
  exact Finset.sum_le_sum fun l _ ↦ hB l g

/-- Every element `g ∈ safeZone` satisfies `dbSum D T C g ≤ dbSup D T C`. -/
theorem dbSum_le_dbSup {L : ℕ} {n : Fin L → ℕ}
    {D : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {T : ∀ l : Fin L, Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (C : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (hD : ∀ l, (D l).PosDef)
    (hOrth : ∀ l g, (T l g)ᵀ * D l * T l g = D l)
    {g : Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hg : g ∈ safeZone) :
    dbSum D T C g ≤ dbSup D T C := by
  rw [dbSup_def]
  exact le_csSup (bddAbove_dbSum_image C hD hOrth) ⟨g, hg, rfl⟩

/-- If `dbSum D T C g ≤ M` for all `g ∈ safeZone`, then `dbSup D T C ≤ M`. -/
theorem dbSup_le {L : ℕ} {n : Fin L → ℕ}
    {D : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {T : ∀ l : Fin L, Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (C : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    {M : ℝ} (hM : ∀ g ∈ safeZone, dbSum D T C g ≤ M) :
    dbSup D T C ≤ M := by
  rw [dbSup_def]
  exact csSup_le (safeZone_nonempty.image _) (Set.forall_mem_image.mpr hM)

/-! ### Explicit entrywise formula for diagonal `D` -/

private lemma inv_diagonal_eq {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal fun i ↦ (w i)⁻¹ := by
  have hmul : Matrix.diagonal w * Matrix.diagonal (fun i ↦ (w i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp [mul_inv_cancel₀ (hw i)]
    · simp [h]
  exact Matrix.inv_eq_right_inv hmul

/-- Entrywise formula for `tr((diagonal w)⁻¹ * C * M)` when `w` is nowhere zero and `C` is
symmetric. -/
theorem trace_diagonal_inv_mul_eq {n : ℕ} {w : Fin n → ℝ}
    {C M : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i, w i ≠ 0) (hC : C.IsHermitian) :
    ((Matrix.diagonal w)⁻¹ * C * M).trace = ∑ i : Fin n, ∑ j : Fin n, (C i j / w j) * M i j := by
  have hdiag : (Matrix.diagonal w)⁻¹ * C = Matrix.of fun i j ↦ (w i)⁻¹ * C i j := by
    rw [inv_diagonal_eq hw]
    ext i j
    simp [Matrix.diagonal_mul]
  rw [hdiag, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : C j i = C i j := by
    simpa [Matrix.IsHermitian] using congrFun (congrFun hC i) j
  rw [hsym, div_eq_inv_mul]

/-- Entrywise trace formula for `(diagonal w)⁻¹ * C` when `w` is nowhere zero. -/
theorem trace_diagonal_inv_mul_one_eq {n : ℕ} {w : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i, w i ≠ 0) :
    ((Matrix.diagonal w)⁻¹ * C).trace = ∑ i : Fin n, C i i / w i := by
  rw [inv_diagonal_eq hw, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [div_eq_inv_mul]

/-! ### Delsarte–Bochner cardinality bound -/

private lemma posDef_inv_isHermitian {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    D⁻¹.IsHermitian := by
  have hDdet : IsUnit D.det := posDef_isUnit_det hD
  have hDsym : Dᵀ = D := by simpa [Matrix.IsHermitian] using hD.isHermitian
  change (D⁻¹)ᵀ = D⁻¹
  have h1 : (D⁻¹)ᵀ * D = 1 := by
    calc (D⁻¹)ᵀ * D = (D⁻¹)ᵀ * Dᵀ := by rw [hDsym]
      _ = (D * D⁻¹)ᵀ := by rw [Matrix.transpose_mul]
      _ = 1ᵀ := by rw [Matrix.mul_nonsing_inv _ hDdet]
      _ = 1 := Matrix.transpose_one
  exact Matrix.inv_eq_left_inv h1 |>.symm

/-- For positive-definite `D` and positive-semidefinite `C`, `tr(D⁻¹ * C) ≥ 0`. -/
theorem trace_inv_mul_nonneg {n : ℕ} {D C : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hC : C.PosSemidef) :
    0 ≤ (D⁻¹ * C).trace := by
  have hDdet : IsUnit D.det := posDef_isUnit_det hD
  have hDinv_sym : (D⁻¹)ᴴ = D⁻¹ := posDef_inv_isHermitian hD
  have hA : (D⁻¹ * C * D⁻¹).PosSemidef := by
    have h := hC.conjTranspose_mul_mul_same D⁻¹
    rwa [hDinv_sym] at h
  have hmul : (D⁻¹ * C * D⁻¹) * D = D⁻¹ * C := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDdet, Matrix.mul_one]
  rw [← hmul]
  exact hA.trace_mul_nonneg hD.posSemidef

/-- Delsarte–Bochner cardinality upper bound: if `dbSup D T C ≤ M` with `M < 0`, then every finite
non-overlapping configuration `X ⊆ SO(3)` satisfies
`|X| ≤ 1 + ⌊(∑ l, tr(D_l⁻¹ C_l)) / (-M)⌋`. -/
theorem card_le_dbBound {L : ℕ} {n : Fin L → ℕ}
    {D : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {T : ∀ l : Fin L, Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {C : ∀ l : Fin L, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {M : ℝ} {X : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)}
    (hD : ∀ l, (D l).PosDef)
    (hMul : ∀ l g₁ g₂, T l (g₁ * g₂) = T l g₁ * T l g₂)
    (hOrth : ∀ l g, (T l g)ᵀ * D l * T l g = D l)
    (hC : ∀ l, (C l).PosSemidef)
    (hM : dbSup D T C ≤ M)
    (hMneg : M < 0)
    (hXfin : X.Finite)
    (hX : IsNonOverlapping X) :
    X.ncard ≤ 1 + Nat.floor ((∑ l : Fin L, ((D l)⁻¹ * C l).trace) / (-M)) := by
  classical
  let S : Finset (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := hXfin.toFinset
  have hcard : X.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card X hXfin]
  rw [hcard]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  have hlevel_nonneg : ∀ l : Fin L,
      0 ≤ ∑ g₁ ∈ S, ∑ g₂ ∈ S, ((D l)⁻¹ * C l * T l (g₁⁻¹ * g₂)).trace := by
    intro l
    let Smat : Matrix (Fin (n l)) (Fin (n l)) ℝ := ∑ g ∈ S, T l g
    have hDinv_sym : ((D l)⁻¹)ᴴ = (D l)⁻¹ := posDef_inv_isHermitian (hD l)
    have hP : ((D l)⁻¹ * C l * (D l)⁻¹).PosSemidef := by
      have h := (hC l).conjTranspose_mul_mul_same (D l)⁻¹
      rwa [hDinv_sym] at h
    have hQ : (Smatᵀ * D l * Smat).PosSemidef := by
      simpa using (hD l).posSemidef.conjTranspose_mul_mul_same Smat
    have hsum_eq :
        ∑ g₁ ∈ S, ∑ g₂ ∈ S, ((D l)⁻¹ * C l * T l (g₁⁻¹ * g₂)).trace =
          (((D l)⁻¹ * C l * (D l)⁻¹) * (Smatᵀ * D l * Smat)).trace := by
      have h1 :
          ∑ g₁ ∈ S, ∑ g₂ ∈ S, ((D l)⁻¹ * C l * T l (g₁⁻¹ * g₂)).trace =
            ∑ g₁ ∈ S, ∑ g₂ ∈ S,
              (((D l)⁻¹ * C l * (D l)⁻¹) * ((T l g₁)ᵀ * D l * T l g₂)).trace := by
        refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
        rw [rep_inv_mul_eq (hD l) (hMul l) (hOrth l) g₁ g₂]
        simp only [Matrix.mul_assoc]
      rw [h1]
      simp only [← Matrix.trace_sum]
      congr 1
      simp only [Smat, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
      exact Finset.sum_comm
    rw [hsum_eq]
    exact hP.trace_mul_nonneg hQ
  have hdouble_nonneg : 0 ≤ ∑ g₁ ∈ S, ∑ g₂ ∈ S, dbSum D T C (g₁⁻¹ * g₂) := by
    have hswap :
        ∑ g₁ ∈ S, ∑ g₂ ∈ S, dbSum D T C (g₁⁻¹ * g₂) =
          ∑ l : Fin L, ∑ g₁ ∈ S, ∑ g₂ ∈ S, ((D l)⁻¹ * C l * T l (g₁⁻¹ * g₂)).trace := by
      calc ∑ g₁ ∈ S, ∑ g₂ ∈ S, dbSum D T C (g₁⁻¹ * g₂)
          = ∑ g₁ ∈ S, ∑ l : Fin L, ∑ g₂ ∈ S, ((D l)⁻¹ * C l * T l (g₁⁻¹ * g₂)).trace := by
            refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
            simp only [dbSum_def]
            exact Finset.sum_comm
        _ = ∑ l : Fin L, ∑ g₁ ∈ S, ∑ g₂ ∈ S, ((D l)⁻¹ * C l * T l (g₁⁻¹ * g₂)).trace :=
            Finset.sum_comm
    rw [hswap]
    exact Finset.sum_nonneg fun l _ ↦ hlevel_nonneg l
  set Tsum : ℝ := ∑ l : Fin L, ((D l)⁻¹ * C l).trace
  have hupper :
      ∑ g₁ ∈ S, ∑ g₂ ∈ S, dbSum D T C (g₁⁻¹ * g₂) ≤
        (S.card : ℝ) * Tsum + (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) * M := by
    have hinner : ∀ g₁ ∈ S,
        ∑ g₂ ∈ S, dbSum D T C (g₁⁻¹ * g₂) ≤ Tsum + ((S.card - 1 : ℕ) : ℝ) * M := by
      intro g₁ hg₁
      rw [← Finset.add_sum_erase _ _ hg₁, inv_mul_cancel, dbSum_one C hD hMul hOrth]
      refine add_le_add le_rfl ?_
      have hoff : ∀ g₂ ∈ S.erase g₁, dbSum D T C (g₁⁻¹ * g₂) ≤ M := by
        intro g₂ hg₂
        have hne : g₁ ≠ g₂ := (Finset.mem_erase.mp hg₂).1.symm
        have hg₁X : g₁ ∈ X := (Set.Finite.mem_toFinset hXfin).mp hg₁
        have hg₂X : g₂ ∈ X := (Set.Finite.mem_toFinset hXfin).mp (Finset.mem_of_mem_erase hg₂)
        have hsafe : g₁⁻¹ * g₂ ∈ safeZone := (isNonOverlapping_def X).mp hX hg₁X hg₂X hne
        exact le_trans (dbSum_le_dbSup C hD hOrth hsafe) hM
      calc ∑ g₂ ∈ S.erase g₁, dbSum D T C (g₁⁻¹ * g₂)
          ≤ ∑ _g₂ ∈ S.erase g₁, M := Finset.sum_le_sum hoff
        _ = ((S.erase g₁).card : ℝ) * M := by simp
        _ = ((S.card - 1 : ℕ) : ℝ) * M := by rw [Finset.card_erase_of_mem hg₁]
    calc ∑ g₁ ∈ S, ∑ g₂ ∈ S, dbSum D T C (g₁⁻¹ * g₂)
        ≤ ∑ _g₁ ∈ S, (Tsum + ((S.card - 1 : ℕ) : ℝ) * M) := Finset.sum_le_sum hinner
      _ = (S.card : ℝ) * Tsum + (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) * M := by
          simp [mul_assoc]
  have hineq : 0 ≤ (S.card : ℝ) * Tsum + (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) * M :=
    le_trans hdouble_nonneg hupper
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
  have hreduced : ((S.card - 1 : ℕ) : ℝ) * (-M) ≤ Tsum := by
    nlinarith
  have hnegM_pos : 0 < -M := neg_pos.mpr hMneg
  have hdiv : ((S.card - 1 : ℕ) : ℝ) ≤ Tsum / (-M) :=
    (le_div_iff₀ hnegM_pos).mpr hreduced
  have hfloor : S.card - 1 ≤ Nat.floor (Tsum / (-M)) :=
    Nat.le_floor hdiv
  omega

end Papers.arxiv_2607_24691
