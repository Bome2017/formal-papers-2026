module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import PaperLib.Geometry.Polygon.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import PaperLib.Geometry.Polygon.Convex.FanDissection
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Invariant-Polygon Criterion and Basic Properties of the Karpelevič Region

Basic properties of the Karpelevič eigenvalue region $\Theta_n$, the invariant-polygon criterion
of Dmitriev–Dynkin, the polytope-to-convex-polygon correspondence in $\mathbb{C}$ with area and
face rules, and the unit-circle root-of-unity classification from *A proof of the Karpelevič
theorem via invariant polygons* (`arXiv:2609.26058`):

* **Region properties**: `norm_le_one_of_mem_karpelevicSet`, `conj_mem_karpelevicSet_iff`,
  `karpelevicSet_mono`, `isCompact_karpelevicSet`, `smul_mem_karpelevicSet`,
  `radialMax_mul_exp_mem_karpelevicSet`, `mem_karpelevicSet_iff_le_radialMax`.
* **Invariant-polygon criterion**: `mem_karpelevicSet_iff_exists_polytope` and
  `zero_mem_interior_of_nonreal_polytope`.
* **Polytope–polygon correspondence**: `exists_isStrictlyPosConvex_polygon_of_isPolytope`,
  `isPolytope_hull_of_isStrictlyPosConvex`, `volume_real_hull_eq_signedArea_complex`, and
  `convexComb_frontier_mem_edge`.
* **Unit-circle classification**: `mem_karpelevicSet_of_norm_eq_one_iff`.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

@[expose] public section

open scoped ComplexConjugate Pointwise
open Matrix

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 1: Basic Properties of `karpelevicSet` and `radialMax` -/

/-- Every eigenvalue in `karpelevicSet n` lies in the closed unit disk. -/
theorem norm_le_one_of_mem_karpelevicSet {n : ℕ} {μ : ℂ} (hμ : μ ∈ karpelevicSet n) :
    ‖μ‖ ≤ 1 := by
  classical
  rcases hμ with ⟨A, hA, v, hv, hAv⟩
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) ⟨k₀, Finset.mem_univ k₀⟩
  have hpos : 0 < ‖v i₀‖ := lt_of_lt_of_le (norm_pos_iff.mpr hk₀) (hi₀ k₀ (Finset.mem_univ k₀))
  have hrow := congrFun hAv i₀
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have hbound : ‖μ‖ * ‖v i₀‖ ≤ ‖v i₀‖ := by
    calc ‖μ‖ * ‖v i₀‖ = ‖μ * v i₀‖ := (norm_mul _ _).symm
      _ = ‖∑ j : Fin n, (A i₀ j : ℂ) * v j‖ := by rw [← hrow]
      _ ≤ ∑ j : Fin n, ‖(A i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, A i₀ j * ‖v j‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nonneg_of_mem_rowStochastic hA)]
      _ ≤ ∑ j : Fin n, A i₀ j * ‖v i₀‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (nonneg_of_mem_rowStochastic hA)
      _ = ‖v i₀‖ := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hA i₀, one_mul]
  exact le_of_mul_le_mul_right (by simpa using hbound) hpos

private lemma conj_mem_karpelevicSet_of_mem {n : ℕ} {μ : ℂ} (hμ : μ ∈ karpelevicSet n) :
    conj μ ∈ karpelevicSet n := by
  rcases hμ with ⟨A, hA, v, hv, hAv⟩
  refine ⟨A, hA, fun i ↦ conj (v i),
    fun h0 ↦ hv (funext fun i ↦ by simpa using congrArg conj (congrFun h0 i)), ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Complex.conj_ofReal] using
    congrArg conj (congrFun hAv i)

/-- `karpelevicSet n` is invariant under complex conjugation. -/
theorem conj_mem_karpelevicSet_iff {n : ℕ} {μ : ℂ} :
    conj μ ∈ karpelevicSet n ↔ μ ∈ karpelevicSet n :=
  ⟨fun h ↦ by simpa using conj_mem_karpelevicSet_of_mem h, conj_mem_karpelevicSet_of_mem⟩

private lemma sum_fin_castLE {m n : ℕ} (hmn : m ≤ n) {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) (hf : ∀ j : Fin n, ¬ j.val < m → f j = 0) :
    ∑ j : Fin n, f j = ∑ k : Fin m, f (Fin.castLE hmn k) := by
  rw [← Finset.sum_image (f := f) (g := Fin.castLE hmn)
    fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hf j fun hlt ↦ ?_).symm
  exact hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- Monotonicity of the Karpelevič sets: `Θ_m ⊆ Θ_n` whenever `m ≤ n`. -/
theorem karpelevicSet_mono {m n : ℕ} (hmn : m ≤ n) :
    karpelevicSet m ⊆ karpelevicSet n := by
  classical
  intro μ ⟨A, hA, v, hv, hAv⟩
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if hi : i.val < m then (if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0)
    else if i = j then 1 else 0
  have hB : B ∈ rowStochastic ℝ (Fin n) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> by_cases hij : i = j <;>
        simp [B, hi, hj, hij, nonneg_of_mem_rowStochastic hA]
    · by_cases hi : i.val < m
      · rw [sum_fin_castLE hmn (fun j ↦ B i j) fun j hj ↦ by simp [B, hi, hj]]
        simpa [B, hi, Fin.isLt, Fin.eta] using sum_row_of_mem_rowStochastic hA ⟨i.val, hi⟩
      · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [B, hi, hji.symm]) (by simp)]
        simp [B, hi]
  let w : Fin n → ℂ := fun i ↦ if hi : i.val < m then v ⟨i.val, hi⟩ else 0
  have hw : w ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    exact fun hw0 ↦ hk (by simpa [w, k.isLt] using congrFun hw0 (Fin.castLE hmn k))
  refine ⟨B, hB, w, hw, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.val < m
  · rw [sum_fin_castLE hmn (fun j ↦ (B i j : ℂ) * w j) fun j hj ↦ by simp [w, hj]]
    simpa [B, w, hi, Fin.isLt, Fin.eta, Matrix.mulVec, dotProduct] using congrFun hAv ⟨i.val, hi⟩
  · have hz : ∀ j : Fin n, (B i j : ℂ) * w j = 0 := fun j ↦ by
      by_cases hj : j.val < m
      · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        simp [B, hi, hij]
      · simp [w, hj]
    rw [Finset.sum_eq_zero fun j _ ↦ hz j]; simp [w, hi]

/-- Every Karpelevič set `karpelevicSet n` is compact in `ℂ`. -/
theorem isCompact_karpelevicSet (n : ℕ) : IsCompact (karpelevicSet n) := by
  classical
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := (rowStochastic ℝ (Fin n) : Set _)
  have hS_closed : IsClosed S := by
    have hS_eq : S =
        (⋂ i : Fin n, ⋂ j : Fin n, (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) ⁻¹' Set.Ici 0) ∩
        (⋂ i : Fin n, (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j, A i j) ⁻¹' {1}) := by
      ext A; simp [S, Matrix.mem_rowStochastic_iff_sum]
    rw [hS_eq]
    exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_Ici.preimage (continuous_id.matrix_elem i j)).inter
      (isClosed_iInter fun i ↦ isClosed_singleton.preimage
        (continuous_finsetSum _ fun j _ ↦ continuous_id.matrix_elem i j))
  have hS_compact : IsCompact S :=
    (isCompact_Icc.matrix (m := Fin n) (n := Fin n)).of_isClosed_subset hS_closed
      fun A hA i j ↦ ⟨nonneg_of_mem_rowStochastic hA, le_one_of_mem_rowStochastic hA⟩
  let Φ : Matrix (Fin n) (Fin n) ℝ × ℂ → ℂ :=
    fun p ↦ (Matrix.scalar (Fin n) p.2 - p.1.map Complex.ofReal).det
  have hΦ_cont : Continuous Φ := by
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
        Matrix.map_apply]
      exact continuous_snd.sub (Complex.continuous_ofReal.comp (continuous_fst.matrix_elem i i))
    · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, hij, ↓reduceIte,
        Matrix.map_apply]
      exact continuous_const.sub (Complex.continuous_ofReal.comp (continuous_fst.matrix_elem i j))
  let Z : Set (Matrix (Fin n) (Fin n) ℝ × ℂ) := (S ×ˢ Metric.closedBall (0 : ℂ) 1) ∩ Φ ⁻¹' {0}
  have hZ_compact : IsCompact Z :=
    (hS_compact.prod (isCompact_closedBall (0 : ℂ) 1)).inter_right
      (isClosed_singleton.preimage hΦ_cont)
  have himg : Prod.snd '' Z = karpelevicSet n := by
    ext μ; constructor
    · rintro ⟨⟨A, μ'⟩, ⟨⟨hA, _⟩, hdet⟩, rfl⟩
      rw [mem_karpelevicSet_iff_isRoot_charpoly]
      refine ⟨A, hA, ?_⟩
      change (A.map Complex.ofReal).charpoly.eval μ' = 0; rwa [Matrix.eval_charpoly]
    · intro hμ
      have hnorm : μ ∈ Metric.closedBall (0 : ℂ) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_one_of_mem_karpelevicSet hμ
      rw [mem_karpelevicSet_iff_isRoot_charpoly] at hμ
      obtain ⟨A, hA, hroot⟩ := hμ
      refine ⟨(A, μ), ⟨⟨hA, hnorm⟩, ?_⟩, rfl⟩
      change (Matrix.scalar (Fin n) μ - A.map Complex.ofReal).det = 0
      rwa [← Matrix.eval_charpoly]
  exact himg ▸ hZ_compact.image continuous_snd

/-- For `n ≥ 2`, `karpelevicSet n` is star-shaped about `0`. -/
theorem smul_mem_karpelevicSet {n : ℕ} (hn : 2 ≤ n) {μ : ℂ} (hμ : μ ∈ karpelevicSet n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (t : ℂ) * μ ∈ karpelevicSet n := by
  classical
  rcases eq_or_ne μ 1 with rfl | hμ1
  · let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1 - t, t]]
    have hB : B ∈ rowStochastic ℝ (Fin 2) := by
      rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [B] <;> linarith [ht.1, ht.2]
      · fin_cases i <;> simp [B, Fin.sum_univ_two]
    let w : Fin 2 → ℂ := ![0, 1]
    have hBw : (B.map Complex.ofReal) *ᵥ w = ((t : ℂ) * 1) • w := by
      ext i; fin_cases i <;> simp [B, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact karpelevicSet_mono hn ⟨B, hB, w, fun h ↦ by simpa [w] using congrFun h 1, hBw⟩
  · rcases hμ with ⟨A, hA, v, hv, hAv⟩
    have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨r, -, -, π, hπ_nn, hπ0, hATπ⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg (A := Aᵀ) fun i j ↦ nonneg_of_mem_rowStochastic hA
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hπ0
    have hπ_sum_pos : 0 < ∑ i : Fin n, π i :=
      Finset.sum_pos' (fun i _ ↦ hπ_nn i) ⟨i₀, Finset.mem_univ i₀,
        lt_of_le_of_ne (hπ_nn i₀) hi₀.symm⟩
    have hr_eq : r = 1 := by
      have hsum_lhs : ∑ i : Fin n, (Aᵀ *ᵥ π) i = ∑ j : Fin n, π j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hA j, one_mul]
      have heq := congrArg (Finset.sum Finset.univ) hATπ
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at heq
      exact mul_right_cancel₀ hπ_sum_pos.ne' (by linarith)
    rw [hr_eq, one_smul] at hATπ
    let π₀ : Fin n → ℝ := (∑ i : Fin n, π i)⁻¹ • π
    have hπ₀_nn : ∀ i, 0 ≤ π₀ i := fun i ↦ mul_nonneg (inv_nonneg.mpr hπ_sum_pos.le) (hπ_nn i)
    have hπ₀_sum : ∑ i : Fin n, π₀ i = 1 := by
      simp only [π₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hπ_sum_pos.ne'
    have hπ₀A : ∀ j : Fin n, ∑ i : Fin n, π₀ i * A i j = π₀ j := fun j ↦ by
      have hj := congrFun hATπ j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
      calc ∑ i : Fin n, π₀ i * A i j
          = (∑ k : Fin n, π k)⁻¹ * ∑ i : Fin n, A i j * π i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [π₀, mul_comm, mul_assoc]
        _ = π₀ j := by rw [hj]; rfl
    have hpair : ∑ i : Fin n, (π₀ i : ℂ) * v i = 0 := by
      have hmul : μ * ∑ i : Fin n, (π₀ i : ℂ) * v i = ∑ i : Fin n, (π₀ i : ℂ) * v i := by
        calc μ * ∑ i : Fin n, (π₀ i : ℂ) * v i
            = ∑ i : Fin n, (π₀ i : ℂ) * (μ * v i) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i : Fin n, (π₀ i : ℂ) * ∑ j : Fin n, (A i j : ℂ) * v j :=
              Finset.sum_congr rfl fun i _ ↦ by
                have hrow := congrFun hAv i
                simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
                  smul_eq_mul] at hrow
                rw [hrow]
          _ = ∑ j : Fin n, (∑ i : Fin n, (π₀ i : ℂ) * (A i j : ℂ)) * v j := by
              simp only [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ j : Fin n, (π₀ j : ℂ) * v j := Finset.sum_congr rfl fun j _ ↦ by
              have hcast : ∑ i : Fin n, (π₀ i : ℂ) * (A i j : ℂ) = (π₀ j : ℂ) := by
                exact_mod_cast hπ₀A j
              rw [hcast]
      exact (mul_eq_zero.mp (by linear_combination hmul :
        (μ - 1) * ∑ i : Fin n, (π₀ i : ℂ) * v i = 0)).resolve_left (sub_ne_zero.mpr hμ1)
    let Aₜ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ t * A i j + (1 - t) * π₀ j
    have hAₜ : Aₜ ∈ rowStochastic ℝ (Fin n) := by
      rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun i j ↦ add_nonneg (mul_nonneg ht.1 (nonneg_of_mem_rowStochastic hA))
        (mul_nonneg (sub_nonneg.mpr ht.2) (hπ₀_nn j)), fun i ↦ ?_⟩
      simp only [Aₜ, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_row_of_mem_rowStochastic hA i, hπ₀_sum]; ring
    refine ⟨Aₜ, hAₜ, v, hv, ?_⟩
    ext i
    have hrow := congrFun hAv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    calc ∑ j : Fin n, (Aₜ i j : ℂ) * v j
        = (t : ℂ) * ∑ j : Fin n, (A i j : ℂ) * v j +
            ((1 - t : ℝ) : ℂ) * ∑ j : Fin n, (π₀ j : ℂ) * v j := by
          simp only [Aₜ, Matrix.of_apply, Complex.ofReal_add, Complex.ofReal_mul, add_mul,
            Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ = ((t : ℂ) * μ) * v i := by rw [hrow, hpair, mul_zero, add_zero, mul_assoc]

/-- Upper bound `radialMax n θ ≤ 1` for every `n` and `θ`. -/
theorem radialMax_le_one (n : ℕ) (θ : ℝ) : radialMax n θ ≤ 1 := by
  rw [radialMax_def]
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ (r : ℂ) * Complex.exp (θ * Complex.I) ∈ karpelevicSet n}
  by_cases hne : S.Nonempty
  · refine csSup_le hne fun r hr ↦ ?_
    have hnorm := norm_le_one_of_mem_karpelevicSet hr.2
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1] at hnorm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

/-- For `n ≥ 2`, `(radialMax n θ : ℂ) * exp (θ * I)` belongs to `karpelevicSet n`. -/
theorem radialMax_mul_exp_mem_karpelevicSet {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    (radialMax n θ : ℂ) * Complex.exp (θ * Complex.I) ∈ karpelevicSet n := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ (r : ℂ) * Complex.exp (θ * Complex.I) ∈ karpelevicSet n}
  have hS_closed : IsClosed S := isClosed_Ici.inter
    ((isCompact_karpelevicSet n).isClosed.preimage
      (Complex.continuous_ofReal.mul continuous_const))
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using zero_mem_karpelevicSet hn⟩
  have hS_bdd : BddAbove S := ⟨1, fun r hr ↦ by
    have hnorm := norm_le_one_of_mem_karpelevicSet hr.2
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1] at hnorm⟩
  exact (hS_closed.csSup_mem hS_ne hS_bdd).2

/-- Characterization of `karpelevicSet n` along rays via `radialMax n θ`. -/
theorem mem_karpelevicSet_iff_le_radialMax {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    (r : ℂ) * Complex.exp (θ * Complex.I) ∈ karpelevicSet n ↔ r ≤ radialMax n θ := by
  constructor
  · intro hmem
    refine le_csSup ⟨1, fun s hs ↦ ?_⟩ ⟨hr, hmem⟩
    have hnorm := norm_le_one_of_mem_karpelevicSet hs.2
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.1] at hnorm
  · intro hle
    rcases eq_or_lt_of_le (radialMax_nonneg n θ) with h0 | hpos
    · have hr0 : r = 0 := le_antisymm (hle.trans h0.symm.le) hr
      simpa [hr0] using zero_mem_karpelevicSet hn
    · have hsmul := smul_mem_karpelevicSet hn (radialMax_mul_exp_mem_karpelevicSet hn θ)
        ⟨div_nonneg hr hpos.le, (div_le_one hpos).mpr hle⟩
      have hmul : ((r / radialMax n θ : ℝ) : ℂ) *
          ((radialMax n θ : ℂ) * Complex.exp (θ * Complex.I)) =
          (r : ℂ) * Complex.exp (θ * Complex.I) := by
        rw [← mul_assoc]; congr 1; exact_mod_cast div_mul_cancel₀ r hpos.ne'
      rwa [hmul] at hsmul

/-- Characterization of membership in `karpelevicSet n` via norm and argument. -/
theorem mem_karpelevicSet_iff_norm_le_radialMax {n : ℕ} (hn : 2 ≤ n) (μ : ℂ) :
    μ ∈ karpelevicSet n ↔ ‖μ‖ ≤ radialMax n μ.arg := by
  rw [← mem_karpelevicSet_iff_le_radialMax hn (norm_nonneg μ) μ.arg,
    Complex.norm_mul_exp_arg_mul_I]

/-! ### Section 2: Invariant-Polygon Criterion -/

private lemma isPolytope_extremePoints_finite {P : Set ℂ} (hpoly : Convex.IsPolytope P) :
    (P.extremePoints ℝ).Finite := by
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hpoly
  exact S.finite_toSet.subset (hS ▸ extremePoints_convexHull_subset)

private lemma isPolytope_eq_convexHull_extremePoints {P : Set ℂ} (hpoly : Convex.IsPolytope P) :
    P = convexHull ℝ (P.extremePoints ℝ) := by
  have hcl := closure_convexHull_extremePoints hpoly.isCompact hpoly.convex
  have hfin := isPolytope_extremePoints_finite hpoly
  rwa [(hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq, eq_comm] at hcl

/-- **Dmitriev–Dynkin invariant-polygon criterion**: for `n ≥ 2`, `μ ∈ karpelevicSet n` iff
there exists a non-singleton polytope `P ⊆ ℂ` with at most `n` vertices satisfying `μ • P ⊆ P`. -/
theorem mem_karpelevicSet_iff_exists_polytope {n : ℕ} (hn : 2 ≤ n) {μ : ℂ} :
    μ ∈ karpelevicSet n ↔
      ∃ P : Set ℂ, P.Nontrivial ∧ Convex.IsPolytope P ∧ (μ • P) ⊆ P ∧
        (P.extremePoints ℝ).ncard ≤ n := by
  classical
  constructor
  · intro ⟨A, hA, v, hv, hAv⟩
    let S : Finset ℂ := Finset.univ.image v
    let P : Set ℂ := convexHull ℝ (S : Set ℂ)
    have hP_card : (P.extremePoints ℝ).ncard ≤ n := by
      have hle := Set.ncard_le_ncard
        (extremePoints_convexHull_subset (𝕜 := ℝ) (A := (S : Set ℂ))) S.finite_toSet
      rw [Set.ncard_coe_finset] at hle
      exact hle.trans (Finset.card_image_le.trans (by simp))
    have hP_inv : (μ • P) ⊆ P := by
      let T : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ μ
      have himg : μ • P = T '' P := by ext z; simp [Set.mem_smul_set, T]
      rw [himg, T.image_convexHull]
      refine convexHull_min ?_ (convex_convexHull ℝ (S : Set ℂ))
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      have hrow := congrFun hAv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
      rw [show T (v i) = ∑ j : Fin n, A i j • v j from hrow.symm]
      exact (convex_convexHull ℝ (S : Set ℂ)).sum_mem
        (fun j _ ↦ nonneg_of_mem_rowStochastic hA) (sum_row_of_mem_rowStochastic hA i)
        fun j _ ↦ subset_convexHull ℝ (S : Set ℂ)
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ j)))
    by_cases hnt : P.Nontrivial
    · exact ⟨P, hnt, Convex.isPolytope_convexHull_finset S, hP_inv, hP_card⟩
    · rw [Set.not_nontrivial_iff] at hnt
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      have hvi₀ : v i₀ ∈ P := subset_convexHull ℝ (S : Set ℂ)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ i₀)))
      have hμ1 : μ = 1 :=
        mul_right_cancel₀ hi₀ (by simpa using hnt (hP_inv ⟨v i₀, hvi₀, rfl⟩) hvi₀)
      subst hμ1
      let Q : Set ℂ := convexHull ℝ (({(0 : ℂ), 1} : Finset ℂ) : Set ℂ)
      refine ⟨Q, ⟨0, subset_convexHull ℝ _ (by simp), 1, subset_convexHull ℝ _ (by simp),
        zero_ne_one⟩, Convex.isPolytope_convexHull_finset {0, 1}, by simp, ?_⟩
      have hle := Set.ncard_le_ncard
        (extremePoints_convexHull_subset (𝕜 := ℝ) (A := (({(0 : ℂ), 1} : Finset ℂ) : Set ℂ)))
        (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at hle
      exact hle.trans (Finset.card_le_two.trans hn)
  · rintro ⟨P, hnt, hpoly, hinv, hcard⟩
    let V : Set ℂ := P.extremePoints ℝ
    have hfin : V.Finite := isPolytope_extremePoints_finite hpoly
    have hP_hull : P = convexHull ℝ V := isPolytope_eq_convexHull_extremePoints hpoly
    set k : ℕ := V.ncard
    let S : Finset ℂ := hfin.toFinset
    have hS_eq : (S : Set ℂ) = V := hfin.coe_toFinset
    have hS_card : Fintype.card S = k := by rw [Fintype.card_coe, ← Set.ncard_coe_finset S, hS_eq]
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq hS_card).symm
    let v : Fin k → ℂ := fun i ↦ (e i).1
    have hrange : Set.range v = V := by
      rw [← hS_eq]; ext x; simp only [Set.mem_range, v, SetLike.mem_coe]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    have hv_ne : v ≠ 0 := by
      have hV_nt : V.Nontrivial := by
        by_contra hsub; rw [Set.not_nontrivial_iff] at hsub
        exact hnt.not_subsingleton (by rwa [hP_hull, hsub.convex.convexHull_eq])
      obtain ⟨x, hx, y, hy, hxy⟩ := hV_nt
      obtain ⟨z, hz, hz0⟩ : ∃ z ∈ V, z ≠ 0 :=
        if hx0 : x = 0 then ⟨y, hy, fun hy0 ↦ hxy (hx0.trans hy0.symm)⟩ else ⟨x, hx, hx0⟩
      rw [← hrange] at hz; obtain ⟨i, rfl⟩ := hz; exact fun hv0 ↦ hz0 (congrFun hv0 i)
    have hrow_ex : ∀ i : Fin k, ∃ a : Fin k → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j = 1) ∧
        ∑ j : Fin k, (a j : ℂ) * v j = μ * v i := fun i ↦ by
      have hmul_P : μ * v i ∈ P :=
        hinv ⟨v i, extremePoints_subset (hrange ▸ Set.mem_range_self i), rfl⟩
      rw [hP_hull, ← hrange, convexHull_range_eq_exists_affineCombination] at hmul_P
      obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hmul_P
      refine ⟨fun j ↦ if j ∈ s then w j else 0,
        fun j ↦ by dsimp only; split_ifs with hj; exacts [hw_nn j hj, le_rfl],
        by simp [hw_sum], ?_⟩
      rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
      calc ∑ j : Fin k, ((if j ∈ s then w j else 0 : ℝ) : ℂ) * v j
          = ∑ j : Fin k, (if j ∈ s then (w j : ℂ) * v j else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        _ = ∑ j ∈ s, (w j : ℂ) * v j := by rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ j ∈ s, w j • v j := Finset.sum_congr rfl fun j _ ↦ (Complex.real_smul).symm
    choose a ha_nn ha_sum ha_eq using hrow_ex
    refine karpelevicSet_mono hcard ⟨Matrix.of a,
      Matrix.mem_rowStochastic_iff_sum.mpr ⟨ha_nn, ha_sum⟩, v, hv_ne, ?_⟩
    ext i; simpa [Matrix.mulVec, dotProduct] using ha_eq i

private lemma not_forall_pow_mul_re_nonneg {u z₀ : ℂ} (hu_norm : ‖u‖ = 1) (hu_im : u.im ≠ 0)
    (hz₀ : z₀ ≠ 0) (hu_nn : ∀ k : ℕ, 0 ≤ (u ^ k * z₀).re) : False := by
  by_cases hfin : ∃ m : ℕ, 0 < m ∧ u ^ m = 1
  · obtain ⟨m, hm_pos, hm1⟩ := hfin
    have hu1 : u ≠ 1 := fun h ↦ hu_im (by simp [h])
    have hsum_u : ∑ k ∈ Finset.range m, u ^ k = 0 :=
      (mul_eq_zero.mp (by rw [geom_sum_mul u m, hm1, sub_self])).resolve_right
        (sub_ne_zero.mpr hu1)
    have hsum_re : ∑ k ∈ Finset.range m, (u ^ k * z₀).re = 0 := by
      rw [← Complex.re_sum, ← Finset.sum_mul, hsum_u, zero_mul, Complex.zero_re]
    have hall0 : ∀ k ∈ Finset.range m, (u ^ k * z₀).re = 0 := fun k hk ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hu_nn j).mp hsum_re k hk
    have hre0 : z₀.re = 0 := by simpa using hall0 0 (Finset.mem_range.mpr hm_pos)
    have hm1_gt : 1 < m := by
      by_contra hle1; have : m = 1 := by omega
      rw [this, pow_one] at hm1; exact hu1 hm1
    have hre1 : (u * z₀).re = 0 := by simpa using hall0 1 (Finset.mem_range.mpr hm1_gt)
    simp only [Complex.mul_re, hre0, mul_zero, zero_sub, neg_eq_zero] at hre1
    exact hz₀ (Complex.ext hre0 ((mul_eq_zero.mp hre1).resolve_left hu_im))
  · push Not at hfin
    have hsph : ∀ k : ℕ, u ^ k ∈ Metric.sphere (0 : ℂ) 1 := fun k ↦
      mem_sphere_zero_iff_norm.mpr (by rw [norm_pow, hu_norm, one_pow])
    obtain ⟨l, -, φ, hφ_mono, hφ_lim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hsph
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq 1 one_pos
    have hφ_lt : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
    let d : ℕ := φ (N + 1) - φ N
    let w₁ : ℂ := u ^ d
    have hw₁_ne : w₁ ≠ 1 := hfin d (Nat.sub_pos_of_lt hφ_lt)
    have hw₁_norm : ‖w₁‖ = 1 := by simp [w₁, hu_norm]
    have hw₁_close : ‖w₁ - 1‖ < 1 := by
      have hdiff : u ^ φ (N + 1) - u ^ φ N = u ^ φ N * (w₁ - 1) := by
        dsimp [w₁, d]; rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hφ_lt.le]
      have hdist := hN (N + 1) (Nat.le_succ N) N le_rfl
      dsimp only [Function.comp_def] at hdist
      rwa [dist_eq_norm, hdiff, norm_mul, norm_pow, hu_norm, one_pow, one_mul] at hdist
    have hw₁_re : 1 / 2 < w₁.re := by
      have hsq : ‖w₁ - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w₁ - 1)]
      have hnorm_sq : ‖w₁ - 1‖ ^ 2 = (w₁.re - 1) ^ 2 + w₁.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      have hw₁_sq : w₁.re ^ 2 + w₁.im ^ 2 = 1 := by
        have h := Complex.normSq_eq_norm_sq w₁
        rw [hw₁_norm, one_pow, Complex.normSq_apply] at h; linarith
      linarith
    let θ : ℝ := w₁.arg
    have hθ_ne : θ ≠ 0 := fun h0 ↦ hw₁_ne (by
      have he := Complex.norm_mul_exp_arg_mul_I w₁
      rw [hw₁_norm, Complex.ofReal_one, one_mul] at he; simpa [θ, h0] using he.symm)
    have hcos_θ : Real.cos θ = w₁.re := by
      have he := Complex.norm_mul_exp_arg_mul_I w₁
      rw [hw₁_norm, Complex.ofReal_one, one_mul] at he
      simpa [θ, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re he
    have hθ_abs_lt : |θ| < Real.pi / 3 := by
      by_contra hge; rw [not_lt] at hge
      have hle_cos : Real.cos |θ| ≤ Real.cos (Real.pi / 3) := Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨abs_nonneg θ, abs_le.mpr ⟨(Complex.arg_mem_Ioc w₁).1.le, (Complex.arg_mem_Ioc w₁).2⟩⟩
        hge
      rw [Real.cos_abs, hcos_θ, Real.cos_pi_div_three] at hle_cos; linarith
    let α : ℝ := z₀.arg
    have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
    have hcos_α : 0 ≤ Real.cos α := by
      have hre := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z₀)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re] at hre
      exact nonneg_of_mul_nonneg_right (hre.symm ▸ (by simpa using hu_nn 0)) hz₀_pos
    have hα_half : α ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := ⟨by
      by_contra hlt; rw [not_le] at hlt
      have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -α) (by linarith)
        (by linarith [(Complex.arg_mem_Ioc z₀).1, Real.pi_pos])
      rw [Real.cos_neg] at hneg; linarith, by
      by_contra hgt; rw [not_le] at hgt
      linarith [Real.cos_neg_of_pi_div_two_lt_of_lt hgt
        (lt_of_le_of_lt (Complex.arg_mem_Ioc z₀).2 (by linarith [Real.pi_pos]))]⟩
    have hcos_step : ∀ {α₀ s : ℝ}, α₀ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) → 0 < s →
        s < Real.pi / 3 → ∃ j : ℕ, Real.cos (α₀ + (j : ℝ) * s) < 0 := by
      intro α₀ s hα₀ hs_pos hs_lt
      let j : ℕ := Nat.floor ((Real.pi / 2 - α₀) / s) + 1
      refine ⟨j, ?_⟩
      have hj_coe : (j : ℝ) = (Nat.floor ((Real.pi / 2 - α₀) / s) : ℝ) + 1 := by
        push_cast [j]; ring
      have hj_gt : Real.pi / 2 - α₀ < (j : ℝ) * s := by
        rw [hj_coe]; exact (div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one _)
      have hj_le : ((j : ℝ) - 1) * s ≤ Real.pi / 2 - α₀ := by
        rw [show (j : ℝ) - 1 = (Nat.floor ((Real.pi / 2 - α₀) / s) : ℝ) by linarith]
        exact (le_div_iff₀ hs_pos).mp (Nat.floor_le
          (div_nonneg (show 0 ≤ Real.pi / 2 - α₀ by linarith [hα₀.2]) hs_pos.le))
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (x := α₀ + (j : ℝ) * s)
        (by linarith) (by linarith [Real.pi_pos])
    have hex_j : ∃ j : ℕ, Real.cos (α + (j : ℝ) * θ) < 0 := by
      rcases lt_or_gt_of_ne hθ_ne with hθ_neg | hθ_pos
      · obtain ⟨j, hj⟩ := hcos_step (α₀ := -α)
          ⟨by linarith [hα_half.2], by linarith [hα_half.1]⟩
          (neg_pos.mpr hθ_neg) (by rwa [abs_of_neg hθ_neg] at hθ_abs_lt)
        rw [← Real.cos_neg] at hj
        exact ⟨j, by convert hj using 2; ring⟩
      · exact hcos_step hα_half hθ_pos (by rwa [abs_of_pos hθ_pos] at hθ_abs_lt)
    obtain ⟨j, hj⟩ := hex_j
    have hprod : u ^ (j * d) * z₀ =
        (‖z₀‖ : ℂ) * Complex.exp (((α + (j : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      have hw1_exp : w₁ = Complex.exp ((θ : ℂ) * Complex.I) := by
        have he := Complex.norm_mul_exp_arg_mul_I w₁
        rwa [hw₁_norm, Complex.ofReal_one, one_mul, eq_comm] at he
      calc u ^ (j * d) * z₀ = w₁ ^ j * z₀ := by rw [mul_comm j d, pow_mul]
        _ = Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
              ((‖z₀‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := by
            rw [hw1_exp, ← Complex.exp_nat_mul]; conv_rhs => rw [Complex.norm_mul_exp_arg_mul_I]
        _ = (‖z₀‖ : ℂ) * Complex.exp (((α + (j : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
            rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have hre_neg : (u ^ (j * d) * z₀).re < 0 := by
      rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      exact mul_neg_of_pos_of_neg hz₀_pos hj
    linarith [hu_nn (j * d)]

/-- For a nonreal `μ` with `0 < ‖μ‖ ≤ 1`, any non-singleton `μ`-invariant polytope `P ⊆ ℂ`
contains `0` in its interior. -/
theorem zero_mem_interior_of_nonreal_polytope {μ : ℂ} (him : μ.im ≠ 0) (hpos : 0 < ‖μ‖)
    (hle : ‖μ‖ ≤ 1) {P : Set ℂ} (hnt : P.Nontrivial) (hpoly : Convex.IsPolytope P)
    (hinv : (μ • P) ⊆ P) : (0 : ℂ) ∈ interior P := by
  classical
  have hpow_inv : ∀ k : ℕ, ∀ w ∈ P, μ ^ k * w ∈ P := fun k w hw ↦ by
    induction k with
    | zero => simpa using hw
    | succ k ih => rw [pow_succ']; exact hinv ⟨μ ^ k * w, ih, by simp [smul_eq_mul, mul_assoc]⟩
  obtain ⟨w₀, hw₀⟩ := hnt.nonempty
  have hzero_mem : (0 : ℂ) ∈ P := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hpoly.isCompact.isClosed.mem_of_tendsto
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).mul_const w₀)
        (Filter.Eventually.of_forall fun k ↦ hpow_inv k w₀ hw₀)
    · have hμ1 : μ ≠ 1 := fun h ↦ him (by simp [h])
      let x : ℕ → ℂ := fun N ↦ ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), μ ^ k * w₀
      have hx_mem : ∀ N : ℕ, x N ∈ P := fun N ↦ by
        have hsum_w : ∑ _ ∈ Finset.range (N + 1), ((N + 1 : ℝ)⁻¹) = 1 := by
          simp [mul_inv_cancel₀ (by positivity : (N + 1 : ℝ) ≠ 0)]
        rw [show x N = (Finset.range (N + 1)).centerMass (fun _ ↦ (N + 1 : ℝ)⁻¹)
          (fun k ↦ μ ^ k * w₀) by
          rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_w, ← Finset.smul_sum]]
        exact hpoly.convex.centerMass_mem (fun _ _ ↦ by positivity)
          (by rw [hsum_w]; exact zero_lt_one) fun k _ ↦ hpow_inv k w₀ hw₀
      have hbound : ∀ N : ℕ, ‖x N‖ ≤ (2 * ‖w₀‖ / ‖μ - 1‖) * ((N + 1 : ℝ)⁻¹) := fun N ↦ by
        have hsum_eq : ∑ k ∈ Finset.range (N + 1), μ ^ k * w₀ =
            ((μ ^ (N + 1) - 1) / (μ - 1)) * w₀ := by
          rw [← Finset.sum_mul, (eq_div_iff (sub_ne_zero.mpr hμ1)).mpr (geom_sum_mul μ (N + 1))]
        rw [show x N = ((N + 1 : ℝ)⁻¹) • (((μ ^ (N + 1) - 1) / (μ - 1)) * w₀) from by
          simp [x, hsum_eq], norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, norm_div]
        have hpow1 : ‖μ ^ (N + 1) - 1‖ ≤ 2 := by
          calc ‖μ ^ (N + 1) - 1‖ ≤ ‖μ ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_pow, heq, one_pow, norm_one]; norm_num
        have hstep : ‖μ ^ (N + 1) - 1‖ / ‖μ - 1‖ * ‖w₀‖ ≤ 2 * ‖w₀‖ / ‖μ - 1‖ := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow1 (norm_nonneg _))
            (norm_nonneg _)
        nlinarith [show (0 : ℝ) ≤ (N + 1 : ℝ)⁻¹ by positivity]
      have hinv_tend : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      exact hpoly.isCompact.isClosed.mem_of_tendsto (tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hinv_tend.const_mul (2 * ‖w₀‖ / ‖μ - 1‖))
          (fun N ↦ norm_nonneg _) hbound)) (Filter.Eventually.of_forall hx_mem)
  obtain ⟨w, hwP, hw_ne⟩ : ∃ w ∈ P, w ≠ 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := hnt
    exact if ha0 : a = 0 then ⟨b, hb, fun hb0 ↦ hab (ha0.trans hb0.symm)⟩ else ⟨a, ha, ha0⟩
  have harea : Complex.orientation.areaForm (w -ᵥ 0) (μ * w -ᵥ 0) ≠ 0 := by
    simp only [vsub_eq_sub, sub_zero, Complex.areaForm]
    have hcw : conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow, Complex.conj_mul']
    have him' : (conj w * (μ * w)).im = ‖w‖ ^ 2 * μ.im := by
      calc (conj w * (μ * w)).im = (μ * (conj w * w)).im := by ring_nf
        _ = (μ * ((‖w‖ ^ 2 : ℝ) : ℂ)).im := by rw [hcw]
        _ = ‖w‖ ^ 2 * μ.im := by
            rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
              mul_comm]
    rw [him']; exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)) him
  have haff := (Complex.orientation.areaForm_ne_zero_iff_affineIndependent 0 w (μ * w)).mp harea
  have hspan_top : affineSpan ℝ P = ⊤ := by
    have hmem0 : (0 : ℂ) ∈ affineSpan ℝ (Set.range ![(0 : ℂ), w, μ * w]) :=
      subset_affineSpan ℝ _ ⟨0, rfl⟩
    have hspan3 : affineSpan ℝ (Set.range ![(0 : ℂ), w, μ * w]) = ⊤ := by
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨(0 : ℂ), hmem0⟩,
        direction_affineSpan]
      exact haff.vectorSpan_eq_top_of_card_eq_finrank_add_one
        (by rw [Fintype.card_fin, Complex.finrank_real_complex])
    refine eq_top_iff.mpr (hspan3 ▸ affineSpan_mono ℝ ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> first | exact hzero_mem | exact hwP | exact hinv ⟨w, hwP, rfl⟩
  have hint_ne : (interior P).Nonempty :=
    hpoly.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hspan_top
  by_contra h0_not_int
  obtain ⟨f, hf_lt⟩ :=
    geometric_hahn_banach_point_open hpoly.convex.interior isOpen_interior h0_not_int
  have hclos : closure (interior P) = P :=
    (hpoly.convex.closure_interior_eq_closure_of_nonempty_interior hint_ne).trans
      hpoly.isCompact.isClosed.closure_eq
  have hf_nonneg : ∀ y ∈ P, 0 ≤ f y := fun y hy ↦
    ((isClosed_Ici.preimage f.continuous).closure_subset_iff.mpr fun z hz ↦
      (map_zero f ▸ hf_lt z hz).le) (hclos.symm ▸ hy)
  have hf_ne : (f : ℂ →ₗ[ℝ] ℝ) ≠ 0 := by
    obtain ⟨y₀, hy₀⟩ := hint_ne; intro hf0
    have := hf_lt y₀ hy₀
    simp only [show ∀ z, f z = 0 from fun z ↦ congrFun (congrArg DFunLike.coe hf0) z] at this
    exact lt_irrefl 0 this
  let c : ℂ := (f 1 : ℂ) - (f Complex.I : ℂ) * Complex.I
  have hf_eq : ∀ z : ℂ, f z = (c * z).re := fun z ↦ by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [c]; ring
  have hc_ne : c ≠ 0 := fun hc0 ↦ hf_ne (by ext z; change f z = 0; simp [hf_eq z, hc0])
  refine not_forall_pow_mul_re_nonneg (u := μ / (‖μ‖ : ℂ)) (z₀ := c * w)
    (by simp [Complex.norm_real, div_self hpos.ne'])
    (by simp only [Complex.div_ofReal_im]; exact div_ne_zero him hpos.ne')
    (mul_ne_zero hc_ne hw_ne) fun k ↦ ?_
  have hmem := hf_nonneg (μ ^ k * w) (hpow_inv k w hwP)
  rw [hf_eq] at hmem
  have hpow_u : (μ / (‖μ‖ : ℂ)) ^ k * (c * w) = (‖μ‖ ^ k : ℝ)⁻¹ • (c * (μ ^ k * w)) := by
    simp only [div_pow, Complex.ofReal_pow, Complex.real_smul, Complex.ofReal_inv]; ring
  rw [hpow_u, Complex.real_smul, Complex.re_ofReal_mul]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hpos.le k)) hmem

/-! ### Section 3: Polytope–Polygon Bridge, Area, and Face Rule -/

private lemma complex_areaForm_eq_norm_mul_sin (x y : ℂ) :
    Complex.orientation.areaForm x y = ‖x‖ * ‖y‖ * Real.sin (y.arg - x.arg) := by
  rw [Complex.areaForm]
  have hconj : conj x = (‖x‖ : ℂ) * Complex.exp (-(x.arg : ℂ) * Complex.I) := by
    calc conj x = conj ((‖x‖ : ℂ) * Complex.exp ((x.arg : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖x‖ : ℂ) * Complex.exp (-(x.arg : ℂ) * Complex.I) := by
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
            Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
  have hprod : conj x * y = ((‖x‖ * ‖y‖ : ℝ) : ℂ) *
      Complex.exp (((y.arg - x.arg : ℝ) : ℂ) * Complex.I) := by
    calc conj x * y = ((‖x‖ : ℂ) * Complex.exp (-(x.arg : ℂ) * Complex.I)) *
          ((‖y‖ : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I)) := by
            conv_lhs => rw [hconj, ← Complex.norm_mul_exp_arg_mul_I y]
      _ = ((‖x‖ * ‖y‖ : ℝ) : ℂ) * Complex.exp (((y.arg - x.arg : ℝ) : ℂ) * Complex.I) := by
            rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2
            · push_cast; rfl
            · rw [Complex.ofReal_sub]; ring
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im, mul_assoc]

private lemma not_mem_extremePoints_of_mem_interior {P : Set ℂ} {c : ℂ}
    (hc : c ∈ interior P) : c ∉ P.extremePoints ℝ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc)
  intro hce
  have hlt : ‖((r / 2 : ℝ) : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hx₁ : c - ((r / 2 : ℝ) : ℂ) ∈ P := interior_subset (hball (by
    simpa [Metric.mem_ball, dist_eq_norm] using hlt))
  have hx₂ : c + ((r / 2 : ℝ) : ℂ) ∈ P := interior_subset (hball (by
    simpa [Metric.mem_ball, dist_eq_norm] using hlt))
  have hx1_eq := (mem_extremePoints_iff_left.mp hce).2 _ hx₁ _ hx₂
    ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, by
      simp only [Complex.real_smul]; push_cast; ring⟩
  have hr0 : ((r / 2 : ℝ) : ℂ) = 0 := by
    linear_combination -(hx1_eq : c - ((r / 2 : ℝ) : ℂ) = c)
  have := congrArg Complex.re hr0; simp at this; linarith

private lemma not_extremePoints_of_pos_combo {P : Set ℂ} (hpoly : Convex.IsPolytope P)
    {c : ℂ} (hc : c ∈ interior P) {v₁ v₂ v₃ : ℂ} (hv₁ : v₁ ∈ P.extremePoints ℝ)
    (hv₂ : v₂ ∈ P.extremePoints ℝ) (hv₃ : v₃ ∈ P.extremePoints ℝ) (h12 : v₁ ≠ v₂)
    {w₂ w₃ w₀ : ℝ} (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hw₀ : 0 ≤ w₀)
    (hw_sum : w₂ + w₃ + w₀ = 1) (hcomb : v₁ = w₂ • v₂ + w₃ • v₃ + w₀ • c) : False := by
  rcases eq_or_lt_of_le hw₀ with hw₀0 | hw₀_pos
  · exact h12 ((mem_extremePoints_iff_left.mp hv₁).2 v₂ (extremePoints_subset hv₂)
      v₃ (extremePoints_subset hv₃) ⟨w₂, w₃, hw₂, hw₃, by linarith,
        by rw [hcomb, ← hw₀0, zero_smul, add_zero]⟩).symm
  · let y : ℂ := (w₂ / (w₂ + w₃)) • v₂ + (w₃ / (w₂ + w₃)) • v₃
    have hy_mem : y ∈ P := hpoly.convex (extremePoints_subset hv₂) (extremePoints_subset hv₃)
      (div_nonneg hw₂.le (by linarith)) (div_nonneg hw₃.le (by linarith))
      (by field_simp [show w₂ + w₃ ≠ 0 by linarith])
    have hv₁_eq : v₁ = w₀ • c + (w₂ + w₃) • y := by
      have hne : w₂ + w₃ ≠ 0 := by linarith
      rw [hcomb]; simp only [y, smul_add, smul_smul, mul_div_cancel₀ _ hne]; abel
    exact not_mem_extremePoints_of_mem_interior
      (hv₁_eq ▸ hpoly.convex.combo_interior_self_mem_interior hc hy_mem hw₀_pos (by linarith)
        (by linarith)) hv₁

private lemma arg_sub_injOn_extremePoints {P : Set ℂ} (hpoly : Convex.IsPolytope P)
    {c : ℂ} (hc : c ∈ interior P) :
    Set.InjOn (fun x ↦ Complex.arg (x - c)) (P.extremePoints ℝ) := by
  have hlt_absurd : ∀ {x y : ℂ}, x ∈ P.extremePoints ℝ → y ∈ P.extremePoints ℝ →
      Complex.arg (x - c) = Complex.arg (y - c) → ‖x - c‖ < ‖y - c‖ → False := by
    intro x y hx hy hxy hlt
    have hnx : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
      not_mem_extremePoints_of_mem_interior hc (h ▸ hx))
    have hny : 0 < ‖y - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
      not_mem_extremePoints_of_mem_interior hc (h ▸ hy))
    let t : ℝ := ‖x - c‖ / ‖y - c‖
    have hx_eq : x = (1 - t) • c + t • y := by
      have h1 : x - c = (t : ℂ) * (y - c) := by
        calc x - c = (‖x - c‖ : ℂ) * Complex.exp ((Complex.arg (x - c) : ℂ) * Complex.I) :=
              (Complex.norm_mul_exp_arg_mul_I _).symm
          _ = (t : ℂ) * ((‖y - c‖ : ℂ) *
                Complex.exp ((Complex.arg (y - c) : ℂ) * Complex.I)) := by
              rw [hxy, ← mul_assoc]; congr 1
              exact_mod_cast (div_mul_cancel₀ ‖x - c‖ hny.ne').symm
          _ = (t : ℂ) * (y - c) := by rw [Complex.norm_mul_exp_arg_mul_I]
      simp only [Complex.real_smul]; push_cast; linear_combination h1
    exact not_mem_extremePoints_of_mem_interior (hx_eq ▸
      hpoly.convex.combo_interior_self_mem_interior hc (extremePoints_subset hy)
        (sub_pos.mpr ((div_lt_one hny).mpr hlt)) (div_pos hnx hny).le (by ring)) hx
  intro x hx y hy hxy
  dsimp only at hxy
  rcases lt_trichotomy ‖x - c‖ ‖y - c‖ with hlt | heq | hgt
  · exact (hlt_absurd hx hy hxy hlt).elim
  · calc x = c + (‖x - c‖ : ℂ) * Complex.exp ((Complex.arg (x - c) : ℂ) * Complex.I) := by
          rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
      _ = c + (‖y - c‖ : ℂ) * Complex.exp ((Complex.arg (y - c) : ℂ) * Complex.I) := by
          rw [heq, hxy]
      _ = y := by rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  · exact (hlt_absurd hy hx hxy.symm hgt).elim

private lemma complex_linear_comb_of_areaForm_ne_zero {u v w : ℂ}
    (hD : Complex.orientation.areaForm u v ≠ 0) :
    w = (Complex.orientation.areaForm w v / Complex.orientation.areaForm u v) • u +
      (Complex.orientation.areaForm u w / Complex.orientation.areaForm u v) • v := by
  set D := Complex.orientation.areaForm u v
  have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  apply mul_left_cancel₀ hDC
  have heq : (D : ℂ) * ((Complex.orientation.areaForm w v / D) • u +
      (Complex.orientation.areaForm u w / D) • v) =
      (Complex.orientation.areaForm w v : ℂ) * u +
      (Complex.orientation.areaForm u w : ℂ) * v := by
    simp only [Complex.real_smul, mul_add]; push_cast
    rw [← mul_assoc (D : ℂ), mul_div_cancel₀ _ hDC, ← mul_assoc (D : ℂ), mul_div_cancel₀ _ hDC]
  rw [heq]
  simp only [D, Complex.areaForm, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  apply Complex.ext <;> simp <;> ring

private lemma isPolytope_three_le_ncard_extremePoints {P : Set ℂ}
    (hpoly : Convex.IsPolytope P) (hint : (interior P).Nonempty) :
    3 ≤ (P.extremePoints ℝ).ncard := by
  classical
  set V : Set ℂ := P.extremePoints ℝ
  have hfin : V.Finite := isPolytope_extremePoints_finite hpoly
  have hint_hull : (interior (convexHull ℝ V)).Nonempty := by
    rwa [← isPolytope_eq_convexHull_extremePoints hpoly]
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top] at hint_hull
  have hvspan_eq : vectorSpan ℝ V = ⊤ := by rw [← direction_affineSpan, hint_hull]; simp
  by_contra hlt
  set N : ℕ := V.ncard
  have hle : N ≤ 2 := by omega
  rcases eq_or_ne N 0 with h0 | hN0
  · have hV0 : V = ∅ := (Set.ncard_eq_zero hfin).mp h0
    have hbot : (⊤ : Submodule ℝ ℂ) = ⊥ := by rw [← hvspan_eq, hV0, vectorSpan_empty]
    have h1 : (1 : ℂ) ∈ (⊤ : Submodule ℝ ℂ) := Submodule.mem_top
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · let S0 : Finset ℂ := hfin.toFinset
    have hS0_eq : (S0 : Set ℂ) = V := hfin.coe_toFinset
    have hcard0 : Fintype.card S0 = N := by
      rw [Fintype.card_coe, ← Set.ncard_coe_finset S0, hS0_eq]
    let e0 : Fin N ≃ S0 := (Fintype.equivFinOfCardEq hcard0).symm
    let p0 : Fin N → ℂ := fun i ↦ (e0 i).1
    have hrange0 : Set.range p0 = V := by
      rw [← hS0_eq]; ext x; simp only [Set.mem_range, p0, SetLike.mem_coe]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e0 i).2, fun hx ↦ ⟨e0.symm ⟨x, hx⟩, by simp⟩⟩
    have hN_eq : Fintype.card (Fin N) = (N - 1) + 1 := by rw [Fintype.card_fin]; omega
    have hvspan_le :=
      (finrank_vectorSpan_range_le ℝ p0 (n := N - 1) hN_eq).trans (show N - 1 ≤ 1 by omega)
    rw [hrange0, hvspan_eq, finrank_top, Complex.finrank_real_complex] at hvspan_le; omega

private lemma exists_neg_areaForm_of_mem_interior {P : Set ℂ} {c : ℂ}
    (hc : c ∈ interior P) {u : ℂ} (hu : u ≠ 0) :
    ∃ z ∈ P, Complex.orientation.areaForm u (z - c) < 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc)
  let dir : ℂ := -Complex.I * u
  have hdir_pos : 0 < ‖dir‖ :=
    norm_pos_iff.mpr (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu)
  let ε : ℝ := (δ / 2) / ‖dir‖
  have hε : 0 < ε := div_pos (by positivity) hdir_pos
  refine ⟨c + (ε : ℂ) * dir, interior_subset (hball (by
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hε.le, ε]
    rw [div_mul_cancel₀ _ hdir_pos.ne']; linarith)), ?_⟩
  have hcu : conj u * ((ε : ℂ) * dir) = ((-(ε * ‖u‖ ^ 2) : ℝ) : ℂ) * Complex.I := by
    calc conj u * ((ε : ℂ) * dir) = -((ε : ℂ) * Complex.I) * (conj u * u) := by
          dsimp [dir]; ring
      _ = ((-(ε * ‖u‖ ^ 2) : ℝ) : ℂ) * Complex.I := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow]; push_cast; ring
  simp only [add_sub_cancel_left, Complex.areaForm, hcu, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  exact neg_neg_of_pos (mul_pos hε (pow_pos (norm_pos_iff.mpr hu) 2))

private lemma gap_areaForm_pos_of_strictMono_arg {P : Set ℂ} {c : ℂ} (hc_int : c ∈ interior P)
    {m : ℕ} {poly : Polygon ℂ (m + 3)} (hhull_eq : poly.hull ℝ = P)
    (hc_ne_vert : ∀ i : Fin (m + 3), poly i - c ≠ 0)
    (harg_mono : StrictMono fun i : Fin (m + 3) ↦ Complex.arg (poly i - c))
    (i : Fin (m + 3)) :
    0 < Complex.orientation.areaForm (poly i - c) (poly (finRotate (m + 3) i) - c) := by
  have hno_halfplane : ∀ u : ℂ, u ≠ 0 →
      ¬ (∀ k : Fin (m + 3), 0 ≤ Complex.orientation.areaForm u (poly k - c)) := by
    intro u hu hle
    have hP_le : ∀ z ∈ P, 0 ≤ Complex.orientation.areaForm u (z - c) := by
      rw [← hhull_eq, Polygon.hull_def, Polygon.vertexSet_def]
      let ψ : ℂ →ᵃ[ℝ] ℝ := AffineMap.mk' (fun z ↦ Complex.orientation.areaForm u (z - c))
        (Complex.orientation.areaForm u) c fun z ↦ by simp [vadd_eq_add]
      refine convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage ψ)
      rintro _ ⟨k, rfl⟩; exact hle k
    obtain ⟨z, hzP, hz_neg⟩ := exists_neg_areaForm_of_mem_interior hc_int hu
    linarith [hP_le z hzP]
  let j := finRotate (m + 3) i
  rw [complex_areaForm_eq_norm_mul_sin]
  refine mul_pos (mul_pos (norm_pos_iff.mpr (hc_ne_vert i)) (norm_pos_iff.mpr (hc_ne_vert j))) ?_
  by_cases hi_lt : i.val + 1 < m + 3
  · have hj_coe : (j : ℕ) = i.val + 1 := by
      dsimp [j]; rw [coe_finRotate, ite_eq_right_iff.mpr fun h ↦ by subst h; simp at hi_lt]
    have hij : i < j := Fin.lt_def.mpr (by omega)
    have hdiff_lt_pi : Complex.arg (poly j - c) - Complex.arg (poly i - c) < Real.pi := by
      by_contra hge; rw [not_lt] at hge
      refine hno_halfplane (-(poly i - c)) (neg_ne_zero.mpr (hc_ne_vert i)) fun k ↦ ?_
      rw [map_neg, LinearMap.neg_apply, complex_areaForm_eq_norm_mul_sin]
      have hsin : Real.sin (Complex.arg (poly k - c) - Complex.arg (poly i - c)) ≤ 0 := by
        rcases le_or_gt k i with hki | hik
        · exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr (harg_mono.monotone hki))
            (by linarith [(Complex.arg_mem_Ioc (poly k - c)).1,
              (Complex.arg_mem_Ioc (poly j - c)).2])
        · have hle_arg := harg_mono.monotone (Fin.le_def.mpr (by omega) : j ≤ k)
          simpa [Real.sin_sub_two_pi] using Real.sin_nonpos_of_nonpos_of_neg_pi_le
            (x := Complex.arg (poly k - c) - Complex.arg (poly i - c) - 2 * Real.pi)
            (by linarith [(Complex.arg_mem_Ioc (poly k - c)).2,
              (Complex.arg_mem_Ioc (poly i - c)).1])
            (by linarith [(Complex.arg_mem_Ioc (poly j - c)).2])
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsin)
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (harg_mono hij)) hdiff_lt_pi
  · have hi_last : i = Fin.last (m + 2) := Fin.ext (by simp; omega)
    have hj0 : j = 0 := by dsimp [j]; rw [hi_last, finRotate_last]
    have hθ_diff_gt : Real.pi < Complex.arg (poly i - c) - Complex.arg (poly j - c) := by
      by_contra hle; rw [not_lt] at hle
      refine hno_halfplane (poly j - c) (hc_ne_vert j) fun k ↦ ?_
      rw [complex_areaForm_eq_norm_mul_sin]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.sin_nonneg_of_nonneg_of_le_pi
          (sub_nonneg.mpr (harg_mono.monotone (hj0 ▸ Fin.zero_le k)))
          (by linarith [harg_mono.monotone (hi_last ▸ Fin.le_last k)]))
    have h1 : 0 < Complex.arg (poly j - c) - Complex.arg (poly i - c) + 2 * Real.pi := by
      linarith [(Complex.arg_mem_Ioc (poly j - c)).1, (Complex.arg_mem_Ioc (poly i - c)).2]
    have h2 : Complex.arg (poly j - c) - Complex.arg (poly i - c) + 2 * Real.pi < Real.pi := by
      linarith
    rw [← Real.sin_add_two_pi]; exact Real.sin_pos_of_pos_of_lt_pi h1 h2

private lemma isStrictlyPosConvex_of_strictMono_arg {P : Set ℂ} (hpoly : Convex.IsPolytope P)
    {c : ℂ} (hc_int : c ∈ interior P) {m : ℕ} {poly : Polygon ℂ (m + 3)}
    (hpoly_mem : ∀ i : Fin (m + 3), poly i ∈ P.extremePoints ℝ) (hhull_eq : poly.hull ℝ = P)
    (hpoly_inj : Function.Injective poly)
    (harg_mono : StrictMono fun i : Fin (m + 3) ↦ Complex.arg (poly i - c)) :
    poly.IsStrictlyPosConvex Complex.orientation := by
  have hc_ne_vert : ∀ i : Fin (m + 3), poly i - c ≠ 0 := fun i h ↦
    not_mem_extremePoints_of_mem_interior hc_int ((sub_eq_zero.mp h) ▸ hpoly_mem i)
  refine ⟨by omega, fun i k hki hkj ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  let j := finRotate (m + 3) i
  let x := poly i - c; let y := poly j - c; let z := poly k - c
  have hD_pos : 0 < Complex.orientation.areaForm x y :=
    gap_areaForm_pos_of_strictMono_arg hc_int hhull_eq hc_ne_vert harg_mono i
  set D := Complex.orientation.areaForm x y
  set a := Complex.orientation.areaForm z y / D
  set b := Complex.orientation.areaForm x z / D
  have hcomb := complex_linear_comb_of_areaForm_ne_zero hD_pos.ne' (w := z)
  have hnot_ab : ¬ (0 ≤ a ∧ 0 ≤ b) := by
    rintro ⟨ha, hb⟩
    have ha_num : 0 ≤ Complex.orientation.areaForm z y := by
      have := div_mul_cancel₀ (Complex.orientation.areaForm z y) hD_pos.ne'
      nlinarith [mul_nonneg ha hD_pos.le]
    have hb_num : 0 ≤ Complex.orientation.areaForm x z := by
      have := div_mul_cancel₀ (Complex.orientation.areaForm x z) hD_pos.ne'
      nlinarith [mul_nonneg hb hD_pos.le]
    rw [complex_areaForm_eq_norm_mul_sin] at ha_num hb_num
    have hsin_a : 0 ≤ Real.sin (y.arg - z.arg) := nonneg_of_mul_nonneg_right ha_num
      (mul_pos (norm_pos_iff.mpr (hc_ne_vert k)) (norm_pos_iff.mpr (hc_ne_vert j)))
    have hsin_b : 0 ≤ Real.sin (z.arg - x.arg) := nonneg_of_mul_nonneg_right hb_num
      (mul_pos (norm_pos_iff.mpr (hc_ne_vert i)) (norm_pos_iff.mpr (hc_ne_vert k)))
    have hsin_neg_le : ∀ θ : ℝ, -2 * Real.pi < θ → θ < 0 → 0 ≤ Real.sin θ → θ ≤ -Real.pi :=
      fun θ h1 h2 hs ↦ by_contra fun hgt ↦ by
        linarith [Real.sin_neg_of_neg_of_neg_pi_lt h2 (not_le.mp hgt)]
    have hsin_neg_Ioo : ∀ θ : ℝ, Real.pi < θ → θ < 2 * Real.pi → Real.sin θ < 0 :=
      fun θ h1 h2 ↦ by
        simpa [Real.sin_sub_two_pi] using
          Real.sin_neg_of_neg_of_neg_pi_lt (x := θ - 2 * Real.pi) (by linarith) (by linarith)
    by_cases hi_lt : i.val + 1 < m + 3
    · have hj_coe : (j : ℕ) = i.val + 1 := by
        dsimp [j]; rw [coe_finRotate, ite_eq_right_iff.mpr fun h ↦ by subst h; simp at hi_lt]
      have hij : i < j := Fin.lt_def.mpr (by omega)
      have hθ_ij_lt : y.arg - x.arg < Real.pi := by
        have hD' : 0 < ‖x‖ * ‖y‖ * Real.sin (y.arg - x.arg) := by
          rw [← complex_areaForm_eq_norm_mul_sin]; exact hD_pos
        have hsin_ij : 0 < Real.sin (y.arg - x.arg) :=
          pos_of_mul_pos_right hD' (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        by_contra hge; rw [not_lt] at hge
        have hsn := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := y.arg - x.arg - 2 * Real.pi)
          (by linarith [(Complex.arg_mem_Ioc y).2, (Complex.arg_mem_Ioc x).1]) (by linarith)
        rw [Real.sin_sub_two_pi] at hsn; linarith
      rcases lt_or_gt_of_ne hki with hlt_ki | hgt_ki
      · have hle_pi := hsin_neg_le (z.arg - x.arg)
          (by linarith [(Complex.arg_mem_Ioc z).1, (Complex.arg_mem_Ioc x).2])
          (sub_neg.mpr (harg_mono hlt_ki)) hsin_b
        linarith [hsin_neg_Ioo (y.arg - z.arg) (by linarith [harg_mono hij])
          (by linarith [(Complex.arg_mem_Ioc y).2, (Complex.arg_mem_Ioc z).1])]
      · have hj_lt_k : j < k := Fin.lt_def.mpr (by have : i.val < k.val := hgt_ki; omega)
        have hle_pi := hsin_neg_le (y.arg - z.arg)
          (by linarith [(Complex.arg_mem_Ioc y).1, (Complex.arg_mem_Ioc z).2])
          (sub_neg.mpr (harg_mono hj_lt_k)) hsin_a
        linarith [hsin_neg_Ioo (z.arg - x.arg) (by linarith [harg_mono hij])
          (by linarith [(Complex.arg_mem_Ioc z).2, (Complex.arg_mem_Ioc x).1])]
    · have hi_last : i = Fin.last (m + 2) := Fin.ext (by simp; omega)
      have hj0 : j = 0 := by dsimp [j]; rw [hi_last, finRotate_last]
      have hle_a := hsin_neg_le (y.arg - z.arg)
        (by linarith [(Complex.arg_mem_Ioc y).1, (Complex.arg_mem_Ioc z).2])
        (sub_neg.mpr (harg_mono (hj0 ▸ Fin.pos_iff_ne_zero.mpr (hj0 ▸ hkj)))) hsin_a
      have hle_b := hsin_neg_le (z.arg - x.arg)
        (by linarith [(Complex.arg_mem_Ioc z).1, (Complex.arg_mem_Ioc x).2])
        (sub_neg.mpr (harg_mono (hi_last ▸ Fin.lt_last_iff_ne_last.mpr (hi_last ▸ hki)))) hsin_b
      linarith [(Complex.arg_mem_Ioc y).1, (Complex.arg_mem_Ioc x).2]
  have ha_eq : Complex.orientation.areaForm z y = a * D := (div_mul_cancel₀ _ hD_pos.ne').symm
  have hb_eq : Complex.orientation.areaForm x z = b * D := (div_mul_cancel₀ _ hD_pos.ne').symm
  have hphi_eq : Complex.orientation.areaForm (poly j - poly i) (poly k - poly i) =
      (1 - a - b) * D := by
    have h1 : poly j - poly i = y - x := by dsimp [x, y]; abel
    have h2 : poly k - poly i = z - x := by dsimp [x, z]; abel
    have hji : Complex.orientation.areaForm y x = -D := Complex.orientation.areaForm_swap _ _
    have hkj' : Complex.orientation.areaForm y z = -(a * D) := by
      rw [Complex.orientation.areaForm_swap, ha_eq]
    have h_yx : Complex.orientation.areaForm y (z - x) =
        Complex.orientation.areaForm y z - Complex.orientation.areaForm y x := map_sub _ z x
    have h_xz : Complex.orientation.areaForm x (z - x) =
        Complex.orientation.areaForm x z - Complex.orientation.areaForm x x := map_sub _ z x
    rw [h1, h2, LinearMap.map_sub₂, h_yx, h_xz,
      Complex.orientation.areaForm_apply_self, hji, hkj', hb_eq]
    ring
  rw [hphi_eq]; refine mul_pos ?_ hD_pos
  by_contra hle0; rw [not_lt] at hle0
  have hcombC : z = (a : ℂ) * x + (b : ℂ) * y := by
    rw [← Complex.real_smul, ← Complex.real_smul]; exact hcomb
  rcases not_and_or.mp hnot_ab with ha_neg | hb_neg
  · rw [not_le] at ha_neg; have hb_pos : 0 < b := by linarith
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    have hvj : poly j = (1 / b) • poly k + ((-a) / b) • poly i + ((a + b - 1) / b) • c := by
      apply mul_left_cancel₀ hbC; simp only [Complex.real_smul, mul_add]; push_cast
      rw [← mul_assoc (b : ℂ), mul_one_div_cancel hbC, ← mul_assoc (b : ℂ), mul_div_cancel₀ _ hbC,
        ← mul_assoc (b : ℂ), mul_div_cancel₀ _ hbC]
      dsimp [x, y, z] at hcombC; linear_combination -hcombC
    exact not_extremePoints_of_pos_combo hpoly hc_int (hpoly_mem j) (hpoly_mem k) (hpoly_mem i)
      (fun h ↦ hkj (hpoly_inj h).symm) (div_pos zero_lt_one hb_pos)
      (div_pos (neg_pos.mpr ha_neg) hb_pos) (div_nonneg (by linarith) hb_pos.le)
      (by field_simp [hb_pos.ne']; ring) hvj
  · rw [not_le] at hb_neg; have ha_pos : 0 < a := by linarith
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hvi : poly i = (1 / a) • poly k + ((-b) / a) • poly j + ((a + b - 1) / a) • c := by
      apply mul_left_cancel₀ haC; simp only [Complex.real_smul, mul_add]; push_cast
      rw [← mul_assoc (a : ℂ), mul_one_div_cancel haC, ← mul_assoc (a : ℂ), mul_div_cancel₀ _ haC,
        ← mul_assoc (a : ℂ), mul_div_cancel₀ _ haC]
      dsimp [x, y, z] at hcombC; linear_combination -hcombC
    exact not_extremePoints_of_pos_combo hpoly hc_int (hpoly_mem i) (hpoly_mem k) (hpoly_mem j)
      (fun h ↦ hki (hpoly_inj h).symm) (div_pos zero_lt_one ha_pos)
      (div_pos (neg_pos.mpr hb_neg) ha_pos) (div_nonneg (by linarith) ha_pos.le)
      (by field_simp [ha_pos.ne']; ring) hvi

/-- Every polytope `P ⊆ ℂ` with nonempty interior and `N = (P.extremePoints ℝ).ncard` is the
convex hull of a strictly positively convex `poly : Polygon ℂ N` (with strictly increasing polar
arguments when `0 ∈ interior P`). -/
theorem exists_isStrictlyPosConvex_polygon_of_isPolytope {P : Set ℂ} {N : ℕ}
    (hpoly : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (hN : N = (P.extremePoints ℝ).ncard) :
    ∃ poly : Polygon ℂ N, poly.IsStrictlyPosConvex Complex.orientation ∧
      poly.hull ℝ = P ∧ Function.Injective poly ∧
      ((0 : ℂ) ∈ interior P → StrictMono fun i : Fin N ↦ Complex.arg (poly i)) := by
  classical
  let c : ℂ := if (0 : ℂ) ∈ interior P then 0 else hint.some
  have hc_int : c ∈ interior P := by
    by_cases h0 : (0 : ℂ) ∈ interior P <;> simp [c, h0, hint.some_mem]
  have h3le : 3 ≤ N := hN ▸ isPolytope_three_le_ncard_extremePoints hpoly hint
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  let V : Set ℂ := P.extremePoints ℝ
  have hfin : V.Finite := isPolytope_extremePoints_finite hpoly
  let S : Finset ℂ := hfin.toFinset
  have hS_eq : (S : Set ℂ) = V := hfin.coe_toFinset
  have hS_card : S.card = m + 3 := by rw [hN, ← Set.ncard_coe_finset S, hS_eq]
  have harg_inj : Set.InjOn (fun x ↦ Complex.arg (x - c)) (S : Set ℂ) :=
    hS_eq.symm ▸ arg_sub_injOn_extremePoints hpoly hc_int
  let Θ : Finset ℝ := S.image (fun x ↦ Complex.arg (x - c))
  have hΘ_card : Θ.card = m + 3 := (Finset.card_image_of_injOn harg_inj).trans hS_card
  let emb : Fin (m + 3) ↪o ℝ := Θ.orderEmbOfFin hΘ_card
  have hex_v : ∀ i : Fin (m + 3), ∃ x ∈ S, Complex.arg (x - c) = emb i := fun i ↦
    Finset.mem_image.mp (Θ.orderEmbOfFin_mem hΘ_card i)
  let poly : Polygon ℂ (m + 3) := ⟨fun i ↦ Classical.choose (hex_v i)⟩
  have hpoly_mem : ∀ i : Fin (m + 3), poly i ∈ V := fun i ↦
    hS_eq ▸ (Classical.choose_spec (hex_v i)).1
  have hpoly_arg : ∀ i : Fin (m + 3), Complex.arg (poly i - c) = emb i := fun i ↦
    (Classical.choose_spec (hex_v i)).2
  have harg_mono : StrictMono fun i : Fin (m + 3) ↦ Complex.arg (poly i - c) := fun i j hij ↦ by
    change Complex.arg (poly i - c) < Complex.arg (poly j - c)
    rw [hpoly_arg i, hpoly_arg j]; exact emb.strictMono hij
  have hpoly_inj : Function.Injective poly := fun i j hij ↦
    harg_mono.injective (by simp [hij] : Complex.arg (poly i - c) = Complex.arg (poly j - c))
  have hvset_eq : poly.vertexSet = V := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact hpoly_mem i
    · intro hx
      have hxS : x ∈ S := Finset.mem_coe.mp (hS_eq.symm ▸ hx)
      have harg_mem : Complex.arg (x - c) ∈ Θ := Finset.mem_image_of_mem _ hxS
      rw [← SetLike.mem_coe, ← Finset.range_orderEmbOfFin Θ hΘ_card] at harg_mem
      obtain ⟨i, hi⟩ := harg_mem
      exact ⟨i, harg_inj (Finset.mem_coe.mp (hS_eq.symm ▸ hpoly_mem i)) hxS
        ((hpoly_arg i).trans hi)⟩
  have hhull_eq : poly.hull ℝ = P := by
    rw [Polygon.hull_def, hvset_eq, ← isPolytope_eq_convexHull_extremePoints hpoly]
  exact ⟨poly,
    isStrictlyPosConvex_of_strictMono_arg hpoly hc_int hpoly_mem hhull_eq hpoly_inj harg_mono,
    hhull_eq, hpoly_inj, fun h0 ↦ by simpa [c, h0] using harg_mono⟩

/-- Converse bridge: the convex hull of a strictly positively convex `poly : Polygon ℂ N` is a
polytope with nonempty interior whose `N` extreme points are exactly `poly.vertexSet`. -/
theorem isPolytope_hull_of_isStrictlyPosConvex {N : ℕ} {o : Orientation ℝ ℂ (Fin 2)}
    {poly : Polygon ℂ N} (h : poly.IsStrictlyPosConvex o) :
    Convex.IsPolytope (poly.hull ℝ) ∧ (interior (poly.hull ℝ)).Nonempty ∧
      (poly.hull ℝ).extremePoints ℝ = poly.vertexSet ∧
      ((poly.hull ℝ).extremePoints ℝ).ncard = N := by
  classical
  have hpoly : Convex.IsPolytope (poly.hull ℝ) := by
    rw [Polygon.hull_def, Polygon.vertexSet_def, ← Set.image_univ, ← Finset.coe_univ,
      ← Finset.coe_image]
    exact Convex.isPolytope_convexHull_finset (Finset.univ.image poly)
  exact ⟨hpoly, ⟨_, h.centroid_mem_interior_hull⟩, h.extremePoints_hull, by
    rw [h.extremePoints_hull, Polygon.vertexSet_def, Set.ncard_range_of_injective h.injective,
      Nat.card_fin]⟩

/-- The real Lebesgue area of a strictly positively convex polygon in `ℂ` equals its signed
area with respect to `o : Orientation ℝ ℂ (Fin 2)`. -/
theorem volume_real_hull_eq_signedArea_complex {N : ℕ} {o : Orientation ℝ ℂ (Fin 2)}
    {poly : Polygon ℂ N} (h : poly.IsStrictlyPosConvex o) :
    MeasureTheory.volume.real (poly.hull ℝ) = poly.signedArea o := by
  have hvol := h.euclideanHausdorffMeasure_real_hull_eq_signedArea
  have hmeas : (MeasureTheory.Measure.euclideanHausdorffMeasure 2 :
      MeasureTheory.Measure ℂ) = MeasureTheory.volume := by
    simpa [Complex.finrank_real_complex] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ))
  rwa [hmeas] at hvol

/-- **Face rule**: any positive convex combination of vertices of a strictly positively convex
polygon lying on `frontier (poly.hull ℝ)` uses only endpoints of a single edge
`{i, finRotate N i}`. -/
theorem convexComb_frontier_mem_edge {N : ℕ} {o : Orientation ℝ ℂ (Fin 2)}
    {poly : Polygon ℂ N} (h : poly.IsStrictlyPosConvex o)
    {S : Finset (Fin N)} {w : Fin N → ℝ}
    (hw_pos : ∀ k ∈ S, 0 < w k) (hw_sum : ∑ k ∈ S, w k = 1)
    (hfront : (∑ k ∈ S, w k • poly k) ∈ frontier (poly.hull ℝ)) :
    ∃ i : Fin N, ∀ k ∈ S, k = i ∨ k = finRotate N i := by
  rw [h.frontier_hull_eq_boundary, Polygon.mem_boundary_iff] at hfront
  obtain ⟨i, s, -, hs_eq⟩ := hfront
  refine ⟨i, fun k hk ↦ ?_⟩
  let φ : ℂ →ᵃ[ℝ] ℝ := AffineMap.mk' (fun z ↦ o.areaForm (poly.edgeVec i) (z -ᵥ poly i))
    (o.areaForm (poly.edgeVec i)) (poly i) fun z ↦ by simp
  have hφ_z : φ (∑ k ∈ S, w k • poly k) = 0 := by
    rw [← hs_eq]
    change o.areaForm (poly.edgeVec i)
      (AffineMap.lineMap (poly i) (poly (finRotate N i)) s -ᵥ poly i) = 0
    rw [AffineMap.lineMap_apply, vadd_vsub, ← Polygon.edgeVec_def, map_smul,
      o.areaForm_apply_self, smul_zero]
  have hφ_sum : φ (∑ k ∈ S, w k • poly k) = ∑ k ∈ S, w k * φ (poly k) := by
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
      Finset.map_affineCombination _ _ _ hw_sum,
      Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    simp [smul_eq_mul]
  rw [hφ_sum] at hφ_z
  have hterm_nn : ∀ m ∈ S, 0 ≤ w m * φ (poly m) := fun m hm ↦
    mul_nonneg (hw_pos m hm).le (Polygon.mem_closedEdgeHalfPlane_iff.mp
      (h.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i m))
  have hzero_k := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hφ_z k hk
  have hφ_k0 : φ (poly k) = 0 := (mul_eq_zero.mp hzero_k).resolve_left (hw_pos k hk).ne'
  by_contra hnot; push Not at hnot
  have hpos := Polygon.mem_openEdgeHalfPlane_iff.mp
    (h.vertex_mem_openEdgeHalfPlane i k hnot.1 hnot.2)
  change 0 < φ (poly k) at hpos
  linarith

/-- Full-sum variant of `convexComb_frontier_mem_edge` for nonnegative vertex weights summing to
`1`. -/
theorem mem_edge_of_convexComb_frontier {N : ℕ} {o : Orientation ℝ ℂ (Fin 2)}
    {poly : Polygon ℂ N} (h : poly.IsStrictlyPosConvex o)
    {w : Fin N → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    (hfront : (∑ k, w k • poly k) ∈ frontier (poly.hull ℝ)) :
    ∃ i : Fin N, ∀ k, 0 < w k → k = i ∨ k = finRotate N i := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun k ↦ 0 < w k)
  have hS_zero : ∀ k ∈ Finset.univ, k ∉ S → w k = 0 := fun k _ hk ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    exact le_antisymm hk (hw_nn k)
  have hsum_S : ∑ k ∈ S, w k = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) hS_zero).trans hw_sum
  have hvec_S : ∑ k ∈ S, w k • poly k = ∑ k : Fin N, w k • poly k :=
    Finset.sum_subset (Finset.filter_subset _ _)
      fun k hk hkn ↦ by rw [hS_zero k hk hkn, zero_smul]
  obtain ⟨i, hi⟩ := convexComb_frontier_mem_edge h
    (fun k hk ↦ (Finset.mem_filter.mp hk).2) hsum_S (hvec_S ▸ hfront)
  exact ⟨i, fun k hk ↦ hi k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩

/-! ### Section 4: Unit-Circle Classification -/

/-- **Unit-circle classification**: for `n ≥ 1` and `‖μ‖ = 1`, `μ ∈ karpelevicSet n` iff `μ` is an
`l`-th root of unity for some `1 ≤ l ≤ n`. -/
theorem mem_karpelevicSet_of_norm_eq_one_iff {n : ℕ} (hn : 1 ≤ n) {μ : ℂ} (hnorm : ‖μ‖ = 1) :
    μ ∈ karpelevicSet n ↔ ∃ l : ℕ, 1 ≤ l ∧ l ≤ n ∧ μ ^ l = 1 := by
  classical
  constructor
  · intro ⟨A, hA, v, hv, hAv⟩
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set M : ℝ := ‖v i₀‖
    have hM_pos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hk₀) (hi₀ k₀ (Finset.mem_univ k₀))
    let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ ‖v j‖ = M)
    have hstep : ∀ i ∈ S, ∃ j ∈ S, v j = μ * v i := fun i hiS ↦ by
      have hvi_norm : ‖v i‖ = M := (Finset.mem_filter.mp hiS).2
      have hrow := congrFun hAv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
      have hle : ∑ j : Fin n, A i j * ‖v j‖ ≤ M := by
        calc ∑ j : Fin n, A i j * ‖v j‖
            ≤ ∑ j : Fin n, A i j * M := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j))
                (nonneg_of_mem_rowStochastic hA)
          _ = M := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hA i, one_mul]
      have hge : M ≤ ∑ j : Fin n, A i j * ‖v j‖ := by
        calc M = ‖∑ j : Fin n, (A i j : ℂ) * v j‖ := by
              rw [hrow, norm_mul, hnorm, one_mul, hvi_norm]
          _ ≤ ∑ j : Fin n, ‖(A i j : ℂ) * v j‖ := norm_sum_le _ _
          _ = ∑ j : Fin n, A i j * ‖v j‖ := Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (nonneg_of_mem_rowStochastic hA)]
      have hsum_norm : ∑ j : Fin n, A i j * ‖v j‖ = M := le_antisymm hle hge
      have hμvi_ne : μ * v i ≠ 0 := by
        rw [← norm_pos_iff, norm_mul, hnorm, one_mul, hvi_norm]; exact hM_pos
      have hex_j : ∃ j : Fin n, 0 < A i j := by
        by_contra hall0; push Not at hall0
        have h0 : ∑ j : Fin n, A i j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall0 j) (nonneg_of_mem_rowStochastic hA)
        linarith [sum_row_of_mem_rowStochastic hA i]
      obtain ⟨j, hij⟩ := hex_j
      have hjS : j ∈ S := by
        have hdiff0 : ∑ k : Fin n, A i k * (M - ‖v k‖) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            sum_row_of_mem_rowStochastic hA i, one_mul, hsum_norm, sub_self]
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg
          (nonneg_of_mem_rowStochastic hA) (sub_nonneg.mpr (hi₀ k (Finset.mem_univ k)))).mp
          hdiff0 j (Finset.mem_univ j)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          (eq_of_sub_eq_zero ((mul_eq_zero.mp hj0).resolve_left hij.ne')).symm⟩
      have hsum_w : ∑ k : Fin n, (A i k : ℂ) * (v k / (μ * v i)) = 1 := by
        calc ∑ k : Fin n, (A i k : ℂ) * (v k / (μ * v i))
            = (∑ k : Fin n, (A i k : ℂ) * v k) / (μ * v i) := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 1 := by rw [hrow, div_self hμvi_ne]
      have hsum_re : ∑ k : Fin n, A i k * (1 - (v k / (μ * v i)).re) = 0 := by
        have hre1 : ∑ k : Fin n, A i k * (v k / (μ * v i)).re = 1 := by
          simpa [Complex.re_sum] using congrArg Complex.re hsum_w
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_row_of_mem_rowStochastic hA i,
          hre1, sub_self]
      have hre1 : (v j / (μ * v i)).re = 1 := by
        have hnn : ∀ k ∈ Finset.univ, 0 ≤ A i k * (1 - (v k / (μ * v i)).re) := fun k _ ↦ by
          have hnorm_le : ‖v k / (μ * v i)‖ ≤ 1 := by
            rw [norm_div, norm_mul, hnorm, one_mul, hvi_norm]
            exact (div_le_one hM_pos).mpr (hi₀ k (Finset.mem_univ k))
          exact mul_nonneg (nonneg_of_mem_rowStochastic hA)
            (sub_nonneg.mpr ((Complex.re_le_norm _).trans hnorm_le))
        exact (eq_of_sub_eq_zero (((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp
          hsum_re j (Finset.mem_univ j))).resolve_left hij.ne'))).symm
      have him0 : (v j / (μ * v i)).im = 0 := by
        have hsq := Complex.normSq_eq_norm_sq (v j / (μ * v i))
        have hw_norm : ‖v j / (μ * v i)‖ = 1 := by
          rw [norm_div, norm_mul, hnorm, one_mul, hvi_norm, (Finset.mem_filter.mp hjS).2,
            div_self hM_pos.ne']
        rw [hw_norm, one_pow, Complex.normSq_apply, hre1] at hsq; nlinarith
      exact ⟨j, hjS, (div_eq_one_iff_eq hμvi_ne).mp (Complex.ext hre1 him0)⟩
    choose next hnext_S hnext_eq using fun x : S ↦ hstep x.1 x.2
    let nextS : S → S := fun x ↦ ⟨next x, hnext_S x⟩
    let x₀ : S := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let f : ℕ → S := fun k ↦ nextS^[k] x₀
    have hf_val : ∀ k : ℕ, v (f k).1 = μ ^ k * v x₀.1 := fun k ↦ by
      induction k with
      | zero => simp [f]
      | succ k ih =>
        calc v (f (k + 1)).1 = v (next (f k)) := by simp [f, Function.iterate_succ_apply', nextS]
          _ = μ * v (f k).1 := hnext_eq (f k)
          _ = μ ^ (k + 1) * v x₀.1 := by rw [ih, pow_succ']; ring
    obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (S.card + 1) ↦ f i.val) (by simp)
    have hab_val : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm hfab.symm hab_val.symm (lt_of_le_of_ne (not_lt.mp hlt) hab_val.symm)
    let l : ℕ := b.val - a.val
    refine ⟨l, Nat.sub_pos_of_lt hlt, ?_, ?_⟩
    · have hb_le : b.val ≤ S.card := Nat.lt_succ_iff.mp b.isLt
      have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega
    · have hvb := hf_val b.val; rw [← hfab] at hvb
      have hpow_eq : μ ^ a.val * v x₀.1 = μ ^ l * (μ ^ a.val * v x₀.1) := by
        calc μ ^ a.val * v x₀.1 = μ ^ b.val * v x₀.1 := (hf_val a.val).symm.trans hvb
          _ = μ ^ (l + a.val) * v x₀.1 := by rw [Nat.sub_add_cancel hlt.le]
          _ = μ ^ l * (μ ^ a.val * v x₀.1) := by rw [pow_add, mul_assoc]
      have hvx_ne : μ ^ a.val * v x₀.1 ≠ 0 := by
        rw [← norm_pos_iff, norm_mul, norm_pow, hnorm, one_pow, one_mul]; exact hM_pos
      exact (mul_eq_right₀ hvx_ne).mp hpow_eq.symm
  · rintro ⟨l, hl1, hln, hμl⟩
    let P : Matrix (Fin l) (Fin l) ℝ := (finRotate l).permMatrix ℝ
    have hP : P ∈ rowStochastic ℝ (Fin l) := Matrix.permMatrix_mem_rowStochastic
    let v : Fin l → ℂ := fun i ↦ μ ^ i.val
    have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h ⟨0, hl1⟩
    have hP_map : P.map Complex.ofReal = (finRotate l).permMatrix ℂ := by
      ext i j; simp only [P, Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      split_ifs <;> simp
    have hPv : (P.map Complex.ofReal) *ᵥ v = μ • v := by
      rw [hP_map, Matrix.permMatrix_mulVec]
      ext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, v]
      obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := ⟨l - 1, (Nat.sub_add_cancel hl1).symm⟩
      subst hm; rw [coe_finRotate]
      split_ifs with hil
      · rw [pow_zero, ← hμl, congrArg Fin.val hil, Fin.val_last, pow_succ']
      · rw [pow_succ']
    exact karpelevicSet_mono hln ⟨P, hP, v, hv, hPv⟩

end Papers.arxiv_2609_26058
