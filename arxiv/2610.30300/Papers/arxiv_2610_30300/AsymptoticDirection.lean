module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30300.NNLSDirection

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Limit Direction, Shifted Potential, and Asymptotic Slow Dynamics

Formalization of the recession cone `recessionCone`, limit direction `limitDir` (`d^s`),
zero-slack index set `nullSlacks` (`I₀`), Moreau optimality relation,
shifted polyhedron `shiftedPoly` (`C₀`), shifted objective `shiftedObj` (`f₀`), shifted
potential `shiftedPot` (`V₀`), asymptotic direction properties, and global
asymptotic convergence from Appendix B.2.3 of Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon,
*"Continuous-time analysis and algorithms for linear and convex quadratic programs via exactly
solvable differential inclusions"* (`arXiv:2610.30300`).

## Main declarations

- **Asymptotic objects & API**: `recessionCone`, `limitDir`, `nullSlacks`, `shiftedPoly`,
  `shiftedObj`, `shiftedPot`, `nullSlacksMatrix`, `nullSlacksRhs`.
- **Moreau relation & limit-direction properties**: `eq_ds_moreau`,
  `lem_ds_ii`, `lem_ds_iii`, `lem_ds`.
- **Global asymptotic behavior**:
  `prop_limit_direction_eq_slowSolution`, `prop_limit_direction`.

## Source correspondence

Read against `sections/B_appendix_proofs.tex`
(lines 285–358, `arXiv:2610.30300`):
- `\label{eq:ds}`: `recessionCone`, `limitDir`, `nullSlacks`.
- `\label{eq:ds_moreau}`: `eq_ds_moreau`.
- Shifted problem `(C₀, f₀, V₀)` (line 306): `shiftedPoly`, `shiftedObj`, `shiftedPot`,
  `nullSlacksMatrix`, `nullSlacksRhs`.
- `\label{lem:ds}`: `lem_ds_ii`, `lem_ds_iii`, `lem_ds`.
- `\label{prop:limit_direction}`: `prop_limit_direction_eq_slowSolution`, `prop_limit_direction`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace Metric Set
open scoped BigOperators Matrix NNReal Pointwise RealInnerProductSpace Topology

/-! ### Recession cone, limit direction, null-slack index set, and shifted problem -/

section AsymptoticObjects
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c x y : EuclideanSpace ℝ (Fin n)}

/-- Recession cone `ℛ = {v ∈ ℝⁿ : A v ≤ 0, Q v = 0}`. -/
def recessionCone (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | (∀ i : Fin m, (A *ᵥ v.ofLp) i ≤ 0) ∧ Q.toEuclideanLin v = 0}
theorem recessionCone_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    recessionCone Q A = {v | (∀ i : Fin m, (A *ᵥ v.ofLp) i ≤ 0) ∧ Q.toEuclideanLin v = 0} := by
  rfl
@[simp, grind =] theorem mem_recessionCone_iff {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ recessionCone Q A ↔ (∀ i : Fin m, (A *ᵥ v.ofLp) i ≤ 0) ∧ Q.toEuclideanLin v = 0 := by
  rfl
theorem zero_mem_recessionCone (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ recessionCone Q A := by simp [mem_recessionCone_iff]
theorem nonempty_recessionCone (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (recessionCone Q A).Nonempty := ⟨0, zero_mem_recessionCone Q A⟩
theorem isClosed_recessionCone (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    IsClosed (recessionCone Q A) := by
  rw [show recessionCone Q A = (⋂ i : Fin m, {v | ⟪rowVec A i, v⟫_ℝ ≤ 0}) ∩
      Q.toEuclideanLin ⁻¹' {0} by ext v; simp [mem_recessionCone_iff, inner_rowVec_left]]
  exact (isClosed_iInter fun _ ↦ isClosed_le (continuous_const.inner continuous_id)
    continuous_const).inter (isClosed_singleton.preimage
      Q.toEuclideanLin.continuous_of_finiteDimensional)
theorem smul_mem_recessionCone {r : ℝ} (hr : 0 ≤ r) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ recessionCone Q A) : r • v ∈ recessionCone Q A := by
  rw [mem_recessionCone_iff] at hv ⊢
  refine ⟨fun i ↦ ?_, by rw [map_smul, hv.2, smul_zero]⟩
  rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hr (hv.1 i)
theorem add_mem_recessionCone {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ recessionCone Q A) (hv : v ∈ recessionCone Q A) :
    u + v ∈ recessionCone Q A := by
  rw [mem_recessionCone_iff] at hu hv ⊢
  refine ⟨fun i ↦ ?_, by rw [map_add, hu.2, hv.2, add_zero]⟩
  rw [WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]; exact add_nonpos (hu.1 i) (hv.1 i)
theorem convex_recessionCone (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Convex ℝ (recessionCone Q A) := fun _ hu _ hv _ _ hs ht _ ↦
  add_mem_recessionCone (smul_mem_recessionCone hs hu) (smul_mem_recessionCone ht hv)
theorem recessionCone_subset_bouligandTangentCone (Q : Matrix (Fin n) (Fin n) ℝ)
    (hx : x ∈ qpPolyhedron A b) :
    recessionCone Q A ⊆ Optimization.bouligandTangentCone (qpPolyhedron A b) x := fun _ hv ↦
  (mem_bouligandTangentCone_qpPolyhedron_iff hx).mpr fun i _ ↦ (mem_recessionCone_iff.mp hv).1 i

/-- Asymptotic limit direction `d^s = proj_{ℛ}(-c)`. -/
def limitDir (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (recessionCone Q A) (-c)
theorem limitDir_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    limitDir Q A c = Optimization.metricProj (recessionCone Q A) (-c) := by rfl
theorem limitDir_mem_recessionCone (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    limitDir Q A c ∈ recessionCone Q A :=
  Optimization.metricProj_mem (nonempty_recessionCone Q A) (isClosed_recessionCone Q A)
    (convex_recessionCone Q A) (-c)

/-- Index set `I₀ = {i ∈ [m] : [A d^s]_i = 0}` of zero-slack constraints. -/
def nullSlacks (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ (A *ᵥ (limitDir Q A c).ofLp) i = 0
theorem nullSlacks_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    nullSlacks Q A c = Finset.univ.filter fun i ↦ (A *ᵥ (limitDir Q A c).ofLp) i = 0 := by rfl
@[simp, grind =] theorem mem_nullSlacks_iff {i : Fin m} :
    i ∈ nullSlacks Q A c ↔ (A *ᵥ (limitDir Q A c).ofLp) i = 0 := by simp [nullSlacks_def]
theorem lt_zero_of_notMem_nullSlacks {i : Fin m} (hi : i ∉ nullSlacks Q A c) :
    (A *ᵥ (limitDir Q A c).ofLp) i < 0 :=
  lt_of_le_of_ne ((mem_recessionCone_iff.mp (limitDir_mem_recessionCone Q A c)).1 i)
    (by simpa using hi)
theorem nullSlacks_of_limitDir_eq_zero (h0 : limitDir Q A c = 0) :
    nullSlacks Q A c = Finset.univ := by ext i; simp [h0]

/-- Reduced feasible polyhedron `C₀ = {y ∈ ℝⁿ : [A y]_{I₀} ≤ b_{I₀}}`. -/
def shiftedPoly (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i ∈ nullSlacks Q A c, (A *ᵥ y.ofLp) i ≤ b i}
theorem shiftedPoly_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    shiftedPoly Q A b c = {y | ∀ i ∈ nullSlacks Q A c, (A *ᵥ y.ofLp) i ≤ b i} := by rfl
@[simp, grind =] theorem mem_shiftedPoly_iff :
    y ∈ shiftedPoly Q A b c ↔ ∀ i ∈ nullSlacks Q A c, (A *ᵥ y.ofLp) i ≤ b i := by rfl
theorem qpPolyhedron_subset_shiftedPoly (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    qpPolyhedron A b ⊆ shiftedPoly Q A b c := fun _ hy i _ ↦ mem_qpPolyhedron_iff.mp hy i
theorem shiftedPoly_of_limitDir_eq_zero (h0 : limitDir Q A c = 0) :
    shiftedPoly Q A b c = qpPolyhedron A b := by ext z; simp [nullSlacks_of_limitDir_eq_zero h0]

/-- Shifted quadratic objective `f₀(y) = f(y) + ⟪d^s, y⟫_ℝ`. -/
def shiftedObj (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  quadFun Q c y + ⟪limitDir Q A c, y⟫_ℝ
theorem shiftedObj_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c y : EuclideanSpace ℝ (Fin n)) :
    shiftedObj Q A c y = quadFun Q c y + ⟪limitDir Q A c, y⟫_ℝ := by rfl
theorem shiftedObj_eq_quadFun (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c y : EuclideanSpace ℝ (Fin n)) :
    shiftedObj Q A c y = quadFun Q (c + limitDir Q A c) y := by
  rw [shiftedObj_def, quadFun_def, quadFun_def, inner_add_left]; ring
theorem shiftedObj_of_limitDir_eq_zero (h0 : limitDir Q A c = 0) :
    shiftedObj Q A c y = quadFun Q c y := by simp [shiftedObj_def, h0]

/-- Shifted extended-real potential `V₀(x) = f₀(x) + χ_{C₀}(x)`. -/
def shiftedPot (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (shiftedObj Q A c x : EReal) + Optimization.erealIndicator (shiftedPoly Q A b c) x
theorem shiftedPot_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    shiftedPot Q A b c x =
      (shiftedObj Q A c x : EReal) + Optimization.erealIndicator (shiftedPoly Q A b c) x := by
  rfl
@[simp, grind =] theorem shiftedPot_of_mem (hx : x ∈ shiftedPoly Q A b c) :
    shiftedPot Q A b c x = (shiftedObj Q A c x : EReal) := by simp [shiftedPot_def, hx]
@[simp, grind =] theorem shiftedPot_of_notMem (hx : x ∉ shiftedPoly Q A b c) :
    shiftedPot Q A b c x = ⊤ := by simp [shiftedPot_def, hx]
theorem shiftedPot_of_limitDir_eq_zero (h0 : limitDir Q A c = 0) :
    shiftedPot Q A b c x = qpPotential Q A b c x := by
  rw [shiftedPot_def, qpPotential_def, shiftedPoly_of_limitDir_eq_zero h0,
    shiftedObj_of_limitDir_eq_zero h0]

/-- Constraint submatrix `A_{I₀}` and RHS `b_{I₀}` reindexed over `Fin (nullSlacks Q A c).card`. -/
def nullSlacksMatrix (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : Matrix (Fin (nullSlacks Q A c).card) (Fin n) ℝ :=
  Matrix.of fun k j ↦ A ((nullSlacks Q A c).orderIsoOfFin rfl k).1 j
theorem nullSlacksMatrix_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    nullSlacksMatrix Q A c =
      Matrix.of fun k j ↦ A ((nullSlacks Q A c).orderIsoOfFin rfl k).1 j := by rfl
/-- Zero-slack constraint RHS `b_{I₀}` reindexed over `Fin (nullSlacks Q A c).card`. -/
def nullSlacksRhs (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) : Fin (nullSlacks Q A c).card → ℝ :=
  fun k ↦ b ((nullSlacks Q A c).orderIsoOfFin rfl k).1
theorem nullSlacksRhs_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    nullSlacksRhs Q A b c = fun k ↦ b ((nullSlacks Q A c).orderIsoOfFin rfl k).1 := by rfl
@[simp, grind =] theorem nullSlacksMatrix_mulVec_apply (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ)
    (k : Fin (nullSlacks Q A c).card) :
    (nullSlacksMatrix Q A c *ᵥ v) k = (A *ᵥ v) ((nullSlacks Q A c).orderIsoOfFin rfl k).1 := by
  simp [nullSlacksMatrix_def, Matrix.mulVec, dotProduct]

private lemma nullSlacks_iso_symm_val (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    {i : Fin m} (hi : i ∈ nullSlacks Q A c) :
    (((nullSlacks Q A c).orderIsoOfFin rfl)
      (((nullSlacks Q A c).orderIsoOfFin rfl).symm ⟨i, hi⟩) : Fin m) = i :=
  congrArg Subtype.val (((nullSlacks Q A c).orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)

theorem qpPolyhedron_nullSlacksMatrix (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    qpPolyhedron (nullSlacksMatrix Q A c) (nullSlacksRhs Q A b c) = shiftedPoly Q A b c := by
  ext z; rw [mem_qpPolyhedron_iff, mem_shiftedPoly_iff]
  refine ⟨fun hz i hi ↦ ?_, fun hz k ↦ ?_⟩
  · have h := hz (((nullSlacks Q A c).orderIsoOfFin rfl).symm ⟨i, hi⟩)
    rw [nullSlacksMatrix_mulVec_apply, nullSlacksRhs_def] at h; dsimp only at h
    rwa [nullSlacks_iso_symm_val] at h
  · rw [nullSlacksMatrix_mulVec_apply, nullSlacksRhs_def]
    exact hz _ ((nullSlacks Q A c).orderIsoOfFin rfl k).2
theorem qpPotential_nullSlacksMatrix (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    qpPotential Q (nullSlacksMatrix Q A c) (nullSlacksRhs Q A b c) (c + limitDir Q A c) =
      shiftedPot Q A b c := by
  ext z
  rw [qpPotential_def, shiftedPot_def, qpPolyhedron_nullSlacksMatrix, ← shiftedObj_eq_quadFun]
theorem isQPOptimal_nullSlacksMatrix_iff :
    IsQPOptimal Q (nullSlacksMatrix Q A c) (nullSlacksRhs Q A b c) (c + limitDir Q A c) y ↔
      y ∈ shiftedPoly Q A b c ∧
        ∀ z ∈ shiftedPoly Q A b c, shiftedObj Q A c y ≤ shiftedObj Q A c z := by
  rw [isQPOptimal_iff, qpPolyhedron_nullSlacksMatrix]; simp_rw [shiftedObj_eq_quadFun]
theorem isClosed_shiftedPoly (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) : IsClosed (shiftedPoly Q A b c) := by
  rw [← qpPolyhedron_nullSlacksMatrix]; exact isClosed_qpPolyhedron _ _
theorem convex_shiftedPoly (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) : Convex ℝ (shiftedPoly Q A b c) := by
  rw [← qpPolyhedron_nullSlacksMatrix]; exact convex_qpPolyhedron _ _

end AsymptoticObjects

/-! ### Moreau optimality relation and Lemma `lem_ds` -/

section LimitDirectionProperties
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c x : EuclideanSpace ℝ (Fin n)}

/-- Moreau optimality identity for `d^s = proj_{ℛ}(-c)`. -/
theorem eq_ds_moreau (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    ⟪c + limitDir Q A c, limitDir Q A c⟫_ℝ = 0 ∧
      ∀ r ∈ recessionCone Q A, 0 ≤ ⟪c + limitDir Q A c, r⟫_ℝ := by
  have hvi : ∀ u ∈ recessionCone Q A, ⟪-c - limitDir Q A c, u - limitDir Q A c⟫_ℝ ≤ 0 :=
    fun u hu ↦ by
      have h := Optimization.inner_sub_metricProj_le_zero (nonempty_recessionCone Q A)
        (isClosed_recessionCone Q A) (convex_recessionCone Q A) (-c) hu
      rwa [← limitDir_def] at h
  have h0 := hvi 0 (zero_mem_recessionCone Q A)
  have h2 := hvi ((2 : ℝ) • limitDir Q A c)
    (smul_mem_recessionCone (by norm_num) (limitDir_mem_recessionCone Q A c))
  have hneg : -c - limitDir Q A c = -(c + limitDir Q A c) := by abel
  rw [zero_sub, inner_neg_right, hneg, inner_neg_left, neg_neg] at h0
  rw [show (2 : ℝ) • limitDir Q A c - limitDir Q A c = limitDir Q A c by rw [two_smul]; abel,
    hneg, inner_neg_left] at h2
  refine ⟨by linarith, fun r hr ↦ ?_⟩
  have hrs := hvi (r + limitDir Q A c)
    (add_mem_recessionCone hr (limitDir_mem_recessionCone Q A c))
  rw [add_sub_cancel_right, hneg, inner_neg_left] at hrs; linarith

theorem add_smul_limitDir_mem_qpPolyhedron (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (hx : x ∈ qpPolyhedron A b) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    x + Δ • limitDir Q A c ∈ qpPolyhedron A b := by
  rw [mem_qpPolyhedron_iff]; intro i
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linarith [mem_qpPolyhedron_iff.mp hx i, mul_nonpos_of_nonneg_of_nonpos hΔ
    ((mem_recessionCone_iff.mp (limitDir_mem_recessionCone Q A c)).1 i)]

theorem quadFun_add_smul_limitDir (hQ : Q.IsSymm) (c x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    quadFun Q c (x + Δ • limitDir Q A c) = quadFun Q c x - Δ * ‖limitDir Q A c‖ ^ 2 := by
  have hQds := (mem_recessionCone_iff.mp (limitDir_mem_recessionCone Q A c)).2
  have hcds : ⟪c, limitDir Q A c⟫_ℝ = -‖limitDir Q A c‖ ^ 2 := by
    have hm := (eq_ds_moreau Q A c).1
    rw [inner_add_left, real_inner_self_eq_norm_sq] at hm; linarith
  have hgrad : ⟪quadGrad Q c x, limitDir Q A c⟫_ℝ = -‖limitDir Q A c‖ ^ 2 := by
    rw [quadGrad_def, inner_add_left, ← isSymm_toEuclideanLin hQ x _, hQds, inner_zero_right,
      zero_add, hcds]
  rw [quadFun_add_smul hQ c x (limitDir Q A c) Δ, hgrad,
    show ⟪limitDir Q A c, Q.toEuclideanLin (limitDir Q A c)⟫_ℝ = 0 by rw [hQds, inner_zero_right]]
  ring

theorem metricProj_recessionCone_neg_quadGrad (hQ : Q.IsSymm) (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    Optimization.metricProj (recessionCone Q A) (-quadGrad Q c x) = limitDir Q A c := by
  have hds_mem := limitDir_mem_recessionCone Q A c; symm
  rw [Optimization.eq_metricProj_iff (nonempty_recessionCone Q A) (isClosed_recessionCone Q A)
    (convex_recessionCone Q A)]
  refine ⟨hds_mem, fun r hr ↦ ?_⟩
  have hQ_orth : ⟪Q.toEuclideanLin x, r - limitDir Q A c⟫_ℝ = 0 := by
    rw [← isSymm_toEuclideanLin hQ x _, map_sub, (mem_recessionCone_iff.mp hr).2,
      (mem_recessionCone_iff.mp hds_mem).2, sub_self, inner_zero_right]
  have hvi := Optimization.inner_sub_metricProj_le_zero (nonempty_recessionCone Q A)
    (isClosed_recessionCone Q A) (convex_recessionCone Q A) (-c) hr
  rw [← limitDir_def] at hvi
  rw [show -quadGrad Q c x - limitDir Q A c = -Q.toEuclideanLin x + (-c - limitDir Q A c) by
    rw [quadGrad_def]; abel, inner_add_left, inner_neg_left, hQ_orth, neg_zero, zero_add]; exact hvi

/-- Asymptotic direction projection norm bound:
`‖d(x) - d^s‖² ≤ ‖d(x)‖² - ‖d^s‖²` for every `x ∈ C`. -/
theorem lem_ds_ii (hQ : Q.IsSymm) (hx : x ∈ qpPolyhedron A b) :
    ‖slowDirection Q A b c x - limitDir Q A c‖ ^ 2 ≤
      ‖slowDirection Q A b c x‖ ^ 2 - ‖limitDir Q A c‖ ^ 2 := by
  rw [slowDirection_def, ← metricProj_recessionCone_neg_quadGrad hQ A c x]
  exact norm_sub_proj_sq_le_of_subset_cone ⟨0, Optimization.zero_mem_bouligandTangentCone hx⟩
    (Optimization.isClosed_bouligandTangentCone (qpPolyhedron A b) x)
    (Optimization.convex_bouligandTangentCone (convex_qpPolyhedron A b) hx)
    (fun _ hr _ hu ↦ Optimization.smul_mem_bouligandTangentCone (convex_qpPolyhedron A b) hx hr hu)
    (nonempty_recessionCone Q A) (isClosed_recessionCone Q A) (convex_recessionCone Q A)
    (fun _ hr _ hu ↦ smul_mem_recessionCone hr hu)
    (recessionCone_subset_bouligandTangentCone Q hx) (-quadGrad Q c x)

/-- Shifted objective attainment: `shiftedObj` attains its minimum over
`shiftedPoly`. -/
theorem lem_ds_iii (hQ : Q.PosSemidef) (hfeas : (qpPolyhedron A b).Nonempty) :
    ∃ yMin ∈ shiftedPoly Q A b c,
      ∀ y ∈ shiftedPoly Q A b c, shiftedObj Q A c yMin ≤ shiftedObj Q A c y := by
  classical
  have hfeas₀ : (qpPolyhedron (nullSlacksMatrix Q A c) (nullSlacksRhs Q A b c)).Nonempty :=
    let ⟨x₀, hx₀⟩ := hfeas
    ⟨x₀, (qpPolyhedron_nullSlacksMatrix Q A b c).symm ▸ qpPolyhedron_subset_shiftedPoly Q A b c hx₀⟩
  simp_rw [← isQPOptimal_nullSlacksMatrix_iff]
  rw [exists_isQPOptimal_iff_no_recession_ray hQ hfeas₀]
  rintro ⟨r, hrA, hrQ, hrc⟩
  let I₀ := nullSlacks Q A c
  let Δ : ℝ := ∑ i ∈ Finset.univ \ I₀,
    max 0 ((A *ᵥ r.ofLp) i / (-(A *ᵥ (limitDir Q A c).ofLp) i))
  have hΔ_nonneg : 0 ≤ Δ := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hmem_rec : r + Δ • limitDir Q A c ∈ recessionCone Q A := by
    rw [mem_recessionCone_iff]
    refine ⟨fun i ↦ ?_, by rw [map_add, map_smul, hrQ,
      (mem_recessionCone_iff.mp (limitDir_mem_recessionCone Q A c)).2, smul_zero, add_zero]⟩
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ I₀
    · have h := hrA ((I₀.orderIsoOfFin rfl).symm ⟨i, hi⟩)
      rw [nullSlacksMatrix_mulVec_apply, nullSlacks_iso_symm_val Q A c hi] at h
      rw [mem_nullSlacks_iff.mp hi, mul_zero, add_zero]; exact h
    · have hmul : (A *ᵥ r.ofLp) i ≤ Δ * (-(A *ᵥ (limitDir Q A c).ofLp) i) :=
        (div_le_iff₀ (neg_pos.mpr (lt_zero_of_notMem_nullSlacks hi))).mp ((le_max_right _ _).trans
          (Finset.single_le_sum (f := fun j ↦
            max 0 ((A *ᵥ r.ofLp) j / (-(A *ᵥ (limitDir Q A c).ofLp) j)))
            (fun _ _ ↦ le_max_left _ _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)))
      linarith
  have hnonneg := (eq_ds_moreau Q A c).2 (r + Δ • limitDir Q A c) hmem_rec
  rw [inner_add_right, real_inner_smul_right, (eq_ds_moreau Q A c).1, mul_zero, add_zero] at hnonneg
  linarith

/-- Properties of `d^s`: ray unboundedness of `V`, squared-norm decrease along
`d(x) - d^s`, and attainment of `f₀` over `C₀`. -/
theorem lem_ds (hQ : Q.PosSemidef) (hfeas : (qpPolyhedron A b).Nonempty) :
    ((∀ i : Fin m, (A *ᵥ (limitDir Q A c).ofLp) i ≤ 0) ∧
      Q.toEuclideanLin (limitDir Q A c) = 0 ∧
      ⟪c, limitDir Q A c⟫_ℝ = -‖limitDir Q A c‖ ^ 2 ∧
      (limitDir Q A c ≠ 0 → ∀ x ∈ qpPolyhedron A b,
        (∀ Δ : ℝ, 0 ≤ Δ →
          x + Δ • limitDir Q A c ∈ qpPolyhedron A b ∧
          qpPotential Q A b c (x + Δ • limitDir Q A c) =
            qpPotential Q A b c x - ((Δ * ‖limitDir Q A c‖ ^ 2 : ℝ) : EReal) ∧
          quadFun Q c (x + Δ • limitDir Q A c) =
            quadFun Q c x - Δ * ‖limitDir Q A c‖ ^ 2) ∧
        Tendsto (fun Δ : ℝ ↦ quadFun Q c (x + Δ • limitDir Q A c)) atTop atBot ∧
        Tendsto (fun Δ : ℝ ↦ qpPotential Q A b c (x + Δ • limitDir Q A c)) atTop (𝓝 ⊥))) ∧
    (∀ x ∈ qpPolyhedron A b,
      ‖slowDirection Q A b c x - limitDir Q A c‖ ^ 2 ≤
        ‖slowDirection Q A b c x‖ ^ 2 - ‖limitDir Q A c‖ ^ 2) ∧
    (∃ yMin ∈ shiftedPoly Q A b c,
      ∀ y ∈ shiftedPoly Q A b c, shiftedObj Q A c yMin ≤ shiftedObj Q A c y) := by
  have hSymm := isSymm_of_posSemidef hQ
  have hds_mem := mem_recessionCone_iff.mp (limitDir_mem_recessionCone Q A c)
  have hcds : ⟪c, limitDir Q A c⟫_ℝ = -‖limitDir Q A c‖ ^ 2 := by
    have hm := (eq_ds_moreau Q A c).1
    rw [inner_add_left, real_inner_self_eq_norm_sq] at hm; linarith
  refine ⟨⟨hds_mem.1, hds_mem.2, hcds, fun hne x hx ↦ ?_⟩,
    fun _ hx ↦ lem_ds_ii hSymm hx, lem_ds_iii hQ hfeas⟩
  have hray : ∀ Δ : ℝ, 0 ≤ Δ →
      x + Δ • limitDir Q A c ∈ qpPolyhedron A b ∧
      qpPotential Q A b c (x + Δ • limitDir Q A c) =
        qpPotential Q A b c x - ((Δ * ‖limitDir Q A c‖ ^ 2 : ℝ) : EReal) ∧
      quadFun Q c (x + Δ • limitDir Q A c) = quadFun Q c x - Δ * ‖limitDir Q A c‖ ^ 2 :=
    fun Δ hΔ ↦ by
      have hmem := add_smul_limitDir_mem_qpPolyhedron Q c hx hΔ
      have hq := quadFun_add_smul_limitDir (A := A) hSymm c x Δ
      exact ⟨hmem, by rw [qpPotential_of_mem c hmem, qpPotential_of_mem c hx, hq, EReal.coe_sub],
        hq⟩
  have hbot_quad : Tendsto (fun Δ : ℝ ↦ quadFun Q c (x + Δ • limitDir Q A c)) atTop atBot := by
    rw [Filter.tendsto_atBot]; intro M
    refine Filter.eventually_atTop.mpr ⟨(quadFun Q c x - M) / ‖limitDir Q A c‖ ^ 2, fun Δ hΔ ↦ ?_⟩
    rw [quadFun_add_smul_limitDir hSymm c x Δ]
    linarith [(div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))).mp hΔ]
  exact ⟨hray, hbot_quad, (EReal.tendsto_coe_atBot.comp hbot_quad).congr'
    (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with Δ hΔ
        exact (qpPotential_of_mem c (hray Δ hΔ).1).symm)⟩

end LimitDirectionProperties

/-! ### Proposition `prop_limit_direction`: asymptotic direction and shifted gradient flow -/

section AsymptoticConvergence
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c x₀ : EuclideanSpace ℝ (Fin n)}

private lemma le_of_deriv_right_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ ρ ∈ Ico a b, HasDerivWithinAt f (f' ρ) (Ici ρ) ρ ∧ f' ρ ≤ 0) :
    f b ≤ f a :=
  image_le_of_deriv_right_le_deriv_boundary (f := f) (f' := f') (a := a) (b := b) hc
    (fun ρ hρ ↦ (hd ρ hρ).1) (B := fun _ ↦ f a) (B' := fun _ ↦ (0 : ℝ)) le_rfl continuousOn_const
    (fun ρ _ ↦ hasDerivWithinAt_const ρ (Ici ρ) (f a)) (fun ρ hρ ↦ (hd ρ hρ).2) ⟨hab, le_rfl⟩

private lemma mem_normalCone_nullSlacksMatrix {x y s : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ qpPolyhedron A b)
    (hy : y ∈ qpPolyhedron (nullSlacksMatrix Q A c) (nullSlacksRhs Q A b c))
    (hE_sub : equicorrelationSet A b x ⊆ nullSlacks Q A c)
    (hEq : ∀ i ∈ nullSlacks Q A c, (A *ᵥ y.ofLp) i = (A *ᵥ x.ofLp) i)
    (hs : s ∈ Optimization.normalCone (qpPolyhedron A b) x) :
    s ∈ Optimization.normalCone
      (qpPolyhedron (nullSlacksMatrix Q A c) (nullSlacksRhs Q A b c)) y := by
  classical
  obtain ⟨p, hp0, hpsupp, hs_eq⟩ := (mem_normalCone_qpPolyhedron_iff hx).mp hs
  let I₀ := nullSlacks Q A c; let e := I₀.orderIsoOfFin rfl
  rw [mem_normalCone_qpPolyhedron_iff hy]
  refine ⟨fun k ↦ p (e k).1, fun _ ↦ hp0 _, fun k hk ↦ hpsupp _ fun hiE ↦ hk ?_, ?_⟩
  · rw [mem_equicorrelationSet_iff, nullSlacksMatrix_mulVec_apply, nullSlacksRhs_def,
      hEq (e k).1 (e k).2]
    exact mem_equicorrelationSet_iff.mp hiE
  · have hrow : ∀ k : Fin I₀.card, rowVec (nullSlacksMatrix Q A c) k = rowVec A (e k).1 :=
      fun k ↦ WithLp.ofLp_injective 2 <| by
        ext j; dsimp [e, I₀]; rw [ofLp_rowVec, ofLp_rowVec, nullSlacksMatrix_def]; rfl
    rw [hs_eq, transpose_toEuclideanLin_toLp, transpose_toEuclideanLin_toLp]; simp_rw [hrow]
    exact ((Equiv.sum_comp e.toEquiv fun u : I₀ ↦ p u.1 • rowVec A u.1).trans
      ((Finset.sum_coe_sort I₀ fun i ↦ p i • rowVec A i).trans
        (Finset.sum_subset (Finset.subset_univ I₀) fun i _ hi ↦ by
          simp [hpsupp i fun hiE ↦ hi (hE_sub hiE)]))).symm

private lemma isSubdifferentialGradientCurve_of_eqOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {u w : ℝ → H}
    (hw : TauCeti.IsSubdifferentialGradientCurve 0 φ w) {K : ℝ≥0}
    (hlip : LipschitzOnWith K w (Ici 0)) (heq : EqOn u w (Ici 0)) :
    TauCeti.IsSubdifferentialGradientCurve 0 φ u := by
  obtain ⟨hw_c, _, hw_fin, hw_ae⟩ := (TauCeti.isSubdifferentialGradientCurve_def 0 φ w).mp hw
  have hulip : LipschitzOnWith K u (Ici 0) := fun a ha b hb ↦ by
    simpa [heq ha, heq hb] using hlip ha hb
  rw [TauCeti.isSubdifferentialGradientCurve_def]
  refine ⟨hw_c.congr heq, fun a b ha hab ↦
    (hulip.mono (uIcc_of_le hab ▸ fun _ hr ↦ ha.le.trans hr.1)).absolutelyContinuousOnInterval,
    fun t ht ↦ heq ht.le ▸ hw_fin ht, ?_⟩
  filter_upwards [hw_ae] with t ht_ae ht_pos
  obtain ⟨v, hv_deriv, hv_sub⟩ := ht_ae ht_pos
  exact ⟨v, hv_deriv.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ioi 0, isOpen_Ioi.mem_nhds ht_pos, fun _ hs ↦ heq (mem_Ioi.mp hs).le⟩),
    heq ht_pos.le ▸ hv_sub⟩

private lemma tendsto_slowDirection_limitDir (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) :
    Tendsto (fun τ ↦ slowDirection Q A b c (slowSolution Q A b c x₀ τ)) atTop
      (𝓝 (limitDir Q A c)) := by
  set x := slowSolution Q A b c x₀; set ds := limitDir Q A c
  let φ : ℝ → ℝ := fun ρ ↦ ‖slowDirection Q A b c (x ρ)‖
  have hanti := antitoneOn_norm_slowDirection_slowSolution hQ c hx₀
  have hlb : ∀ ρ ∈ Ici (0 : ℝ), ‖ds‖ ≤ φ ρ := fun ρ hρ ↦ by
    have hle := lem_ds_ii (c := c) (isSymm_of_posSemidef hQ)
      (slowSolution_mem_qpPolyhedron hQ c hx₀ hρ)
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖slowDirection Q A b c (x ρ) - ds‖])
      (norm_nonneg _)
  let S : Set ℝ := φ '' Ici 0
  have hS_ne : S.Nonempty := ⟨φ 0, 0, le_rfl, rfl⟩
  have hS_bdd : BddBelow S := ⟨‖ds‖, by rintro _ ⟨ρ, hρ, rfl⟩; exact hlb ρ hρ⟩
  set ν : ℝ := sInf S
  have hds_le_ν : ‖ds‖ ≤ ν := le_csInf hS_ne (by rintro _ ⟨ρ, hρ, rfl⟩; exact hlb ρ hρ)
  have hν_le : ∀ ρ ≥ (0 : ℝ), ν ≤ φ ρ := fun ρ hρ ↦ csInf_le hS_bdd ⟨ρ, hρ, rfl⟩
  have hφ_lim : Tendsto φ atTop (𝓝 ν) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT, rfl⟩, hT_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right ν hε)
    refine ⟨T, fun ρ hρT ↦ ?_⟩
    have h1 := hν_le ρ (hT.trans hρT); have h2 := hanti hT (hT.trans hρT) hρT
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  obtain ⟨yMin, _, hyMin_opt⟩ := lem_ds_iii (c := c) hQ ⟨x₀, hx₀⟩
  have hderiv_psi : ∀ T ≥ (0 : ℝ),
      shiftedObj Q A c (x T) + T * (ν - ‖ds‖) ^ 2 ≤ shiftedObj Q A c x₀ := fun T hT ↦ by
    let ψ : ℝ → ℝ := fun ρ ↦ shiftedObj Q A c (x ρ) + ρ * (ν - ‖ds‖) ^ 2
    have hψ_cont : ContinuousOn ψ (Icc 0 T) := by
      simp_rw [ψ, shiftedObj_eq_quadFun]
      exact ((continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_quadFun
        (isSymm_of_posSemidef hQ) (c + ds) z).continuousAt).comp_continuousOn
        ((lipschitzOnWith_slowSolution hQ c hx₀).continuousOn.mono Icc_subset_Ici_self)).add
        (continuousOn_id.mul continuousOn_const)
    have hbd := le_of_deriv_right_nonpos hT hψ_cont
      (f' := fun ρ ↦ ⟪quadGrad Q (c + ds) (x ρ), slowDirection Q A b c (x ρ)⟫_ℝ +
        (ν - ‖ds‖) ^ 2)
      fun ρ hρ ↦ by
        have hxρ := slowSolution_mem_qpPolyhedron hQ c hx₀ hρ.1
        have hd_obj : HasDerivWithinAt (fun s ↦ shiftedObj Q A c (x s))
            ⟪quadGrad Q (c + ds) (x ρ), slowDirection Q A b c (x ρ)⟫_ℝ (Ici ρ) ρ := by
          rw [show (fun s ↦ shiftedObj Q A c (x s)) = quadFun Q (c + ds) ∘ x from
            funext fun s ↦ shiftedObj_eq_quadFun Q A c (x s)]
          simpa [InnerProductSpace.toDual_apply_apply] using (hasFDerivAt_quadFun
            (isSymm_of_posSemidef hQ) (c + ds) (x ρ)).comp_hasDerivWithinAt ρ
            (hasDerivWithinAt_slowSolution hQ c hx₀ hρ.1)
        have hd_lin : HasDerivWithinAt (fun s : ℝ ↦ s * (ν - ‖ds‖) ^ 2)
            ((ν - ‖ds‖) ^ 2) (Ici ρ) ρ := by
          simpa using ((hasDerivAt_id ρ).mul_const ((ν - ‖ds‖) ^ 2)).hasDerivWithinAt
        have horth := nnls_kkt_orth (Q := Q) (A := A) (b := b) (c := c) hxρ
        have hds_le := lem_ds_ii (c := c) (isSymm_of_posSemidef hQ) hxρ
        have hexp : ‖slowDirection Q A b c (x ρ) - ds‖ ^ 2 =
            (φ ρ) ^ 2 - 2 * ⟪ds, slowDirection Q A b c (x ρ)⟫_ℝ + ‖ds‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_comm]
        have hnu_sq : (ν - ‖ds‖) ^ 2 ≤ ‖slowDirection Q A b c (x ρ) - ds‖ ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr hds_le_ν)
            ((sub_le_sub_right (hν_le ρ hρ.1) ‖ds‖).trans (norm_sub_norm_le _ ds)) 2
        refine ⟨hd_obj.fun_add hd_lin, ?_⟩
        rw [show quadGrad Q (c + ds) (x ρ) = quadGrad Q c (x ρ) + ds by
          rw [quadGrad_def, quadGrad_def]; abel, inner_add_left]; linarith
    simpa [ψ, x, slowSolution_zero] using hbd
  have hν_eq : ν = ‖ds‖ := by
    by_contra hne
    have hpos : 0 < (ν - ‖ds‖) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    set T : ℝ := max 0 ((shiftedObj Q A c x₀ - shiftedObj Q A c yMin + 1) / (ν - ‖ds‖) ^ 2)
    have hbd := hderiv_psi T (le_max_left _ _)
    have hyMin_le := hyMin_opt (x T) (qpPolyhedron_subset_shiftedPoly Q A b c
      (slowSolution_mem_qpPolyhedron hQ c hx₀ (le_max_left _ _)))
    have hm := mul_le_mul_of_nonneg_right
      (le_max_right 0 ((shiftedObj Q A c x₀ - shiftedObj Q A c yMin + 1) / (ν - ‖ds‖) ^ 2))
      hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hm; linarith
  have hsq_lim : Tendsto (fun τ ↦ (φ τ) ^ 2 - ‖ds‖ ^ 2) atTop (𝓝 0) := by
    have h0 := (hφ_lim.pow 2).sub_const (‖ds‖ ^ 2); rwa [hν_eq, sub_self] at h0
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨max 0 T, fun τ hτ ↦ ?_⟩
  have hle := lem_ds_ii (c := c) (isSymm_of_posSemidef hQ)
    (slowSolution_mem_qpPolyhedron hQ c hx₀ ((le_max_left 0 T).trans hτ))
  have h1 := hT τ ((le_max_right 0 T).trans hτ); rw [Real.dist_eq, sub_zero] at h1
  rw [dist_eq_norm, ← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg hε.le]
  exact sq_lt_sq.mp (by simpa [sq_abs] using hle.trans_lt ((le_abs_self _).trans_lt h1))

private lemma exists_equicorrelationSet_subset_nullSlacks (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ qpPolyhedron A b) :
    ∃ τ₀ ≥ (0 : ℝ), ∀ τ ≥ τ₀,
      equicorrelationSet A b (slowSolution Q A b c x₀ τ) ⊆ nullSlacks Q A c := by
  classical
  set x := slowSolution Q A b c x₀
  have hd_lim := tendsto_slowDirection_limitDir hQ c hx₀
  have hrow_time : ∀ i : Fin m, ∃ τi ≥ (0 : ℝ),
      i ∉ nullSlacks Q A c → ∀ τ ≥ τi, (A *ᵥ (x τ).ofLp) i < b i := fun i ↦ by
    by_cases hi : i ∈ nullSlacks Q A c
    · exact ⟨0, le_rfl, fun hnot ↦ absurd hi hnot⟩
    · set α : ℝ := (A *ᵥ (limitDir Q A c).ofLp) i
      have hα : α < 0 := lt_zero_of_notMem_nullSlacks hi
      have hcont_row : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪rowVec A i, v⟫_ℝ) :=
        continuous_const.inner continuous_id
      have hlim_i : Tendsto (fun τ ↦ (A *ᵥ (slowDirection Q A b c (x τ)).ofLp) i) atTop (𝓝 α) := by
        simpa [Function.comp_def, inner_rowVec_left] using
          (hcont_row.tendsto (limitDir Q A c)).comp hd_lim
      obtain ⟨T', hT'⟩ :=
        Filter.eventually_atTop.mp ((tendsto_order.mp hlim_i).2 (α / 2) (by linarith))
      set T : ℝ := max 0 T'; have hT0 : 0 ≤ T := le_max_left 0 T'
      have hbound_T : ∀ τ ≥ T,
          (A *ᵥ (x τ).ofLp) i ≤ (A *ᵥ (x T).ofLp) i + (α / 2) * (τ - T) := fun τ hτ ↦ by
        let g : ℝ → ℝ := fun ρ ↦ (A *ᵥ (x ρ).ofLp) i - (α / 2) * ρ
        have hg_cont : ContinuousOn g (Icc T τ) := by
          rw [show g = fun ρ ↦ ⟪rowVec A i, x ρ⟫_ℝ - (α / 2) * ρ by
            ext ρ; simp [g, inner_rowVec_left]]
          exact (hcont_row.comp_continuousOn
            ((lipschitzOnWith_slowSolution hQ c hx₀).continuousOn.mono
              fun ρ (hρ : ρ ∈ Icc T τ) ↦ hT0.trans hρ.1)).sub
            (continuousOn_const.mul continuousOn_id)
        have hbd := le_of_deriv_right_nonpos hτ hg_cont
          (f' := fun ρ ↦ (A *ᵥ (slowDirection Q A b c (x ρ)).ofLp) i - α / 2) fun ρ hρ ↦ by
            have hx_row : HasDerivWithinAt (fun s ↦ (A *ᵥ (x s).ofLp) i)
                ((A *ᵥ (slowDirection Q A b c (x ρ)).ofLp) i) (Ici ρ) ρ := by
              simpa [inner_rowVec_left] using (hasDerivWithinAt_const ρ (Ici ρ)
                (rowVec A i)).inner ℝ (hasDerivWithinAt_slowSolution hQ c hx₀ (hT0.trans hρ.1))
            have hlin : HasDerivWithinAt (fun s : ℝ ↦ (α / 2) * s) (α / 2) (Ici ρ) ρ := by
              simpa using ((hasDerivAt_id ρ).const_mul (α / 2)).hasDerivWithinAt
            exact ⟨hx_row.fun_sub hlin, sub_nonpos.mpr (hT' ρ ((le_max_right 0 T').trans hρ.1)).le⟩
        dsimp [g] at hbd; linarith
      let τi : ℝ := max T (T + (b i - (A *ᵥ (x T).ofLp) i - 1) / (α / 2))
      refine ⟨τi, hT0.trans (le_max_left _ _), fun _ τ hτ ↦ ?_⟩
      have hτT : T ≤ τ := (le_max_left _ _).trans hτ
      have hτR : T + (b i - (A *ᵥ (x T).ofLp) i - 1) / (α / 2) ≤ τ := (le_max_right _ _).trans hτ
      have h1 := mul_le_mul_of_nonpos_left
        (by linarith : (b i - (A *ᵥ (x T).ofLp) i - 1) / (α / 2) ≤ τ - T)
        (by linarith : α / 2 ≤ 0)
      rw [mul_div_cancel₀ _ (by linarith : α / 2 ≠ 0)] at h1; linarith [hbound_T τ hτT]
  choose τi hτi0 hτi_lt using hrow_time
  refine ⟨∑ i : Fin m, τi i, Finset.sum_nonneg fun i _ ↦ hτi0 i, fun τ hτ i hiE ↦ ?_⟩
  by_contra hiI₀
  exact (hτi_lt i hiI₀ τ ((Finset.single_le_sum (fun j _ ↦ hτi0 j)
    (Finset.mem_univ i)).trans hτ)).ne (mem_equicorrelationSet_iff.mp hiE)

private lemma hasDerivWithinAt_shifted_y (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt
      (fun s ↦ slowSolution Q A b c x₀ (τ₀ + s) - (τ₀ + s) • limitDir Q A c)
      (slowDirection Q A b c (slowSolution Q A b c x₀ (τ₀ + τ)) - limitDir Q A c)
      (Ici τ) τ := by
  have hd_add : HasDerivWithinAt (fun s : ℝ ↦ τ₀ + s) (1 : ℝ) (Ici τ) τ :=
    ((hasDerivAt_id τ).const_add τ₀).hasDerivWithinAt
  have hd_comp : HasDerivWithinAt (fun s : ℝ ↦ slowSolution Q A b c x₀ (τ₀ + s))
      (slowDirection Q A b c (slowSolution Q A b c x₀ (τ₀ + τ))) (Ici τ) τ := by
    simpa [Function.comp_def] using (hasDerivWithinAt_slowSolution hQ c hx₀
      (add_nonneg hτ₀ hτ)).scomp τ hd_add fun _ hs ↦
        mem_Ici.mpr (add_le_add_right (mem_Ici.mp hs) τ₀)
  exact hd_comp.sub (by simpa using hd_add.smul_const (limitDir Q A c))

private lemma shifted_y_mem_nullSlacksPoly (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i ∈ nullSlacks Q A c,
      (A *ᵥ (slowSolution Q A b c x₀ t - t • limitDir Q A c).ofLp) i =
        (A *ᵥ (slowSolution Q A b c x₀ t).ofLp) i) ∧
    slowSolution Q A b c x₀ t - t • limitDir Q A c ∈
      qpPolyhedron (nullSlacksMatrix Q A c) (nullSlacksRhs Q A b c) := by
  have hEq : ∀ i ∈ nullSlacks Q A c,
      (A *ᵥ (slowSolution Q A b c x₀ t - t • limitDir Q A c).ofLp) i =
        (A *ᵥ (slowSolution Q A b c x₀ t).ofLp) i := fun i hi ↦ by
    rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mem_nullSlacks_iff.mp hi, mul_zero, sub_zero]
  refine ⟨hEq, ?_⟩
  rw [qpPolyhedron_nullSlacksMatrix, mem_shiftedPoly_iff]
  exact fun i hi ↦ hEq i hi ▸ mem_qpPolyhedron_iff.mp (slowSolution_mem_qpPolyhedron hQ c hx₀ ht) i

/-- Shifted-trajectory identification with `slowSolution` for `(A_{I₀}, b_{I₀}, c + d^s)` once
all active constraints lie in `nullSlacks Q A c`. -/
theorem prop_limit_direction_eq_slowSolution (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hsub : ∀ τ ≥ τ₀,
      equicorrelationSet A b (slowSolution Q A b c x₀ τ) ⊆ nullSlacks Q A c) :
    let y : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ slowSolution Q A b c x₀ τ - τ • limitDir Q A c
    ∀ τ ≥ 0, y (τ₀ + τ) =
      slowSolution Q (nullSlacksMatrix Q A c) (nullSlacksRhs Q A b c)
        (c + limitDir Q A c) (y τ₀) τ := by
  intro y
  set x := slowSolution Q A b c x₀; set ds := limitDir Q A c
  have hds_mem := mem_recessionCone_iff.mp (limitDir_mem_recessionCone Q A c)
  have hcont : ContinuousOn (fun τ ↦ y (τ₀ + τ)) (Ici 0) :=
    ((lipschitzOnWith_slowSolution hQ c hx₀).continuousOn.comp
      (continuous_const.add continuous_id).continuousOn
      fun _ hτ ↦ add_nonneg hτ₀ (mem_Ici.mp hτ)).sub
      ((continuous_const.add continuous_id).smul continuous_const).continuousOn
  refine eq_slowSolution_of_Ici_subdiff hQ (c + ds)
    (shifted_y_mem_nullSlacksPoly hQ c hx₀ hτ₀).2 hcont (by simp [y])
    (fun τ hτ ↦ (shifted_y_mem_nullSlacksPoly hQ c hx₀ (add_nonneg hτ₀ hτ.le)).2)
    fun τ hτ ↦ ⟨slowDirection Q A b c (x (τ₀ + τ)) - ds,
      hasDerivWithinAt_shifted_y hQ c hx₀ hτ₀ hτ.le, ?_⟩
  have ht0 : 0 ≤ τ₀ + τ := add_nonneg hτ₀ hτ.le
  have hxt_mem := slowSolution_mem_qpPolyhedron hQ c hx₀ ht0
  have hgrad_eq : quadGrad Q (c + ds) (y (τ₀ + τ)) = quadGrad Q c (x (τ₀ + τ)) + ds := by
    dsimp only [y]
    rw [quadGrad_def, quadGrad_def, map_sub, map_smul, hds_mem.2, smul_zero, sub_zero]; abel
  have hres_eq : -quadGrad Q (c + ds) (y (τ₀ + τ)) - (slowDirection Q A b c (x (τ₀ + τ)) - ds) =
      slowNormal Q A b c (x (τ₀ + τ)) := by
    rw [hgrad_eq, show -(quadGrad Q c (x (τ₀ + τ)) + ds) -
        (slowDirection Q A b c (x (τ₀ + τ)) - ds) =
      -quadGrad Q c (x (τ₀ + τ)) - slowDirection Q A b c (x (τ₀ + τ)) by abel,
      (moreau_decomp_qp Q c hxt_mem).1]; abel
  rw [hres_eq]
  exact mem_normalCone_nullSlacksMatrix hxt_mem (shifted_y_mem_nullSlacksPoly hQ c hx₀ ht0).2
    (hsub (τ₀ + τ) (by linarith)) (shifted_y_mem_nullSlacksPoly hQ c hx₀ ht0).1
    (moreau_decomp_qp Q c hxt_mem).2.2.2.1

/-- Asymptotic convergence of `d(x(τ))` to `d^s`, eventual containment `E(x(τ)) ⊆ I₀`, and
shifted differential-inclusion dynamics on `(C₀, f₀, V₀)`. -/
theorem prop_limit_direction (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) :
    let x := slowSolution Q A b c x₀
    let ds := limitDir Q A c
    let y : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ x τ - τ • ds
    Tendsto (fun τ ↦ slowDirection Q A b c (x τ)) atTop (𝓝 ds) ∧
      ∃ τ₀ ≥ (0 : ℝ),
        (∀ τ ≥ τ₀, equicorrelationSet A b (x τ) ⊆ nullSlacks Q A c) ∧
        TauCeti.IsSubdifferentialGradientCurve 0 (shiftedPot Q A b c) (fun τ ↦ y (τ₀ + τ)) ∧
        (fun τ ↦ y (τ₀ + τ)) 0 = y τ₀ ∧
        (∀ z : ℝ → EuclideanSpace ℝ (Fin n),
          TauCeti.IsSubdifferentialGradientCurve 0 (shiftedPot Q A b c) z →
          z 0 = y τ₀ → EqOn z (fun τ ↦ y (τ₀ + τ)) (Ici 0)) ∧
        AntitoneOn (fun τ ↦ ‖slowDirection Q A b c (x τ) - ds‖) (Ici τ₀) ∧
        ∃ yBar : EuclideanSpace ℝ (Fin n),
          yBar ∈ shiftedPoly Q A b c ∧
          (∀ z ∈ shiftedPoly Q A b c, shiftedObj Q A c yBar ≤ shiftedObj Q A c z) ∧
          Tendsto y atTop (𝓝 yBar) ∧
          (ds = 0 → IsQPOptimal Q A b c yBar ∧ Tendsto x atTop (𝓝 yBar)) := by
  intro x ds y
  obtain ⟨τ₀, hτ₀, hsub⟩ := exists_equicorrelationSet_subset_nullSlacks hQ c hx₀
  have hyShift_eq := prop_limit_direction_eq_slowSolution hQ c hx₀ hτ₀ hsub
  set A₀ := nullSlacksMatrix Q A c; set b₀ := nullSlacksRhs Q A b c; set c₀ := c + ds
  have hy₀_mem := (shifted_y_mem_nullSlacksPoly hQ c hx₀ hτ₀).2
  obtain ⟨⟨hmsp_curve, _, _⟩, hmsp_uniq, hmsp_lip, _, hmsp_opt, _⟩ := thm_msp hQ c₀ hy₀_mem
  have hcurve :
      TauCeti.IsSubdifferentialGradientCurve 0 (shiftedPot Q A b c) (fun τ ↦ y (τ₀ + τ)) := by
    rw [← qpPotential_nullSlacksMatrix]
    exact isSubdifferentialGradientCurve_of_eqOn hmsp_curve hmsp_lip
      fun τ hτ ↦ hyShift_eq τ (mem_Ici.mp hτ)
  have huniq : ∀ z : ℝ → EuclideanSpace ℝ (Fin n),
      TauCeti.IsSubdifferentialGradientCurve 0 (shiftedPot Q A b c) z →
      z 0 = y τ₀ → EqOn z (fun τ ↦ y (τ₀ + τ)) (Ici 0) := fun z hz hz0 τ hτ ↦ by
    rw [← qpPotential_nullSlacksMatrix] at hz
    exact (hmsp_uniq z hz hz0 hτ).trans (hyShift_eq τ (mem_Ici.mp hτ)).symm
  have hdir_eq : ∀ τ ≥ (0 : ℝ), slowDirection Q A b c (x (τ₀ + τ)) - ds =
      slowDirection Q A₀ b₀ c₀ (slowSolution Q A₀ b₀ c₀ (y τ₀) τ) := fun τ hτ ↦ by
    have hd_s := (hasDerivWithinAt_slowSolution hQ c₀ hy₀_mem hτ).congr
      (fun s hs ↦ hyShift_eq s (hτ.trans (mem_Ici.mp hs))) (hyShift_eq τ hτ)
    exact ((hasDerivWithinAt_shifted_y hQ c hx₀ hτ₀ hτ).derivWithin
      (uniqueDiffWithinAt_Ici τ)).symm.trans (hd_s.derivWithin (uniqueDiffWithinAt_Ici τ))
  have hanti : AntitoneOn (fun τ ↦ ‖slowDirection Q A b c (x τ) - ds‖) (Ici τ₀) :=
    fun τ₁ hτ₁ τ₂ hτ₂ hτ₁₂ ↦ by
      dsimp only
      rw [← add_sub_cancel τ₀ τ₁, ← add_sub_cancel τ₀ τ₂,
        hdir_eq (τ₁ - τ₀) (sub_nonneg.mpr hτ₁), hdir_eq (τ₂ - τ₀) (sub_nonneg.mpr hτ₂)]
      exact antitoneOn_norm_slowDirection_slowSolution hQ c₀ hy₀_mem
        (sub_nonneg.mpr hτ₁) (sub_nonneg.mpr hτ₂) (sub_le_sub_right hτ₁₂ τ₀)
  obtain ⟨yMin, hyMin⟩ := lem_ds_iii (c := c) hQ ⟨x₀, hx₀⟩
  obtain ⟨yBar, hyBar_opt, hyBar_lim, _, _⟩ :=
    hmsp_opt ⟨yMin, isQPOptimal_nullSlacksMatrix_iff.mpr hyMin⟩
  have hy_lim : Tendsto y atTop (𝓝 yBar) := by
    rw [Metric.tendsto_atTop] at hyBar_lim ⊢
    intro ε hε; obtain ⟨S, hS⟩ := hyBar_lim ε hε
    refine ⟨τ₀ + max 0 S, fun τ hτ ↦ ?_⟩
    have hy_eq : y τ = slowSolution Q A₀ b₀ c₀ (y τ₀) (τ - τ₀) := by
      conv_lhs => rw [← add_sub_cancel τ₀ τ]
      exact hyShift_eq (τ - τ₀) (sub_nonneg.mpr (by linarith [le_max_left (0 : ℝ) S]))
    rw [hy_eq]; exact hS (τ - τ₀) (by linarith [le_max_right (0 : ℝ) S])
  have hzero : ds = 0 → IsQPOptimal Q A b c yBar ∧ Tendsto x atTop (𝓝 yBar) := fun hds0 ↦ by
    have hopt := isQPOptimal_nullSlacksMatrix_iff.mp hyBar_opt
    refine ⟨?_, by simpa [y, hds0] using hy_lim⟩
    rw [isQPOptimal_iff, ← shiftedPoly_of_limitDir_eq_zero (Q := Q) (A := A) (b := b) hds0]
    exact ⟨hopt.1, fun z hz ↦ by simpa [shiftedObj_of_limitDir_eq_zero hds0] using hopt.2 z hz⟩
  exact ⟨tendsto_slowDirection_limitDir hQ c hx₀, τ₀, hτ₀, hsub, hcurve, (by simp), huniq, hanti,
    ⟨yBar, (isQPOptimal_nullSlacksMatrix_iff.mp hyBar_opt).1,
      (isQPOptimal_nullSlacksMatrix_iff.mp hyBar_opt).2, hy_lim, hzero⟩⟩

end AsymptoticConvergence

end Papers.arxiv_2610_30300
