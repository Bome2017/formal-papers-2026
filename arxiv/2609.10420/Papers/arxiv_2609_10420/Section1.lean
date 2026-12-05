module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Junyu Ren,
   "Pierce-Birkhoff conjecture is false", arXiv:2609.10420, https://arxiv.org/abs/2609.10420.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10420.Defs
public import PaperLib.LinearAlgebra.Matrix.DiagDominant

/-!
# Section 1: Invertibility, Continuity, Homogeneity, and Piecewise Quadraticity

This module formalizes Section 1 of `arXiv:2609.10420`:
* Lemma 2 (`invertible_of_minForm_pos`): positivity of `minForm (X, Y)` implies strict row diagonal
  dominance of `P = X * Y`, hence invertibility of `P`, `X`, and `Y`.
* Proposition 3 (`continuous_counterexampleFn`, `counterexampleFn_smul`,
  `isPiecewiseQuadraticSpline_counterexampleCoordFn`): `counterexampleFn` is continuous,
  positively homogeneous of degree `2`, and a piecewise quadratic semialgebraic spline on
  `Fin 30 → ℝ`.

## Main declarations

* `Papers.arxiv_2609_10420.invertible_of_minForm_pos`: Lemma 2 of `arXiv:2609.10420`.
* `Papers.arxiv_2609_10420.continuous_counterexampleFn`: continuity part of Proposition 3.
* `Papers.arxiv_2609_10420.counterexampleFn_smul`: degree-2 positive homogeneity part of
  Proposition 3.
* `Papers.arxiv_2609_10420.isPiecewiseQuadraticSpline_counterexampleCoordFn`: piecewise
  quadratic semialgebraic spline property of Proposition 3.

## Source correspondence

* Section 1 (Lemma 2, Proposition 3) of `arXiv:2609.10420`.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Set Topology

namespace Papers.arxiv_2609_10420

/-! ### Section 1, Lemma 2: Invertibility from positivity of `minForm` -/

/-- If `0 < minForm z`, then `4 * |P_{ij}| < P_{ii}` and `0 < P_{ii}` for all `i ≠ j`. -/
theorem abs_prodMat_offDiag_lt_of_minForm_pos {z : SpaceV} (hmin : 0 < minForm z)
    {i j : Fin 5} (hij : i ≠ j) :
    4 * |prodMat z i j| < prodMat z i i ∧ 0 < prodMat z i i := by
  let ij : OffDiagPair := ⟨(i, j), hij⟩
  have hpos : 0 < prodMat z i i + 4 * prodMat z i j := by
    have h := lt_minForm_iff.mp hmin (ij, true)
    rwa [quadForm_true, quadFormPos_def] at h
  have hneg : 0 < prodMat z i i - 4 * prodMat z i j := by
    have h := lt_minForm_iff.mp hmin (ij, false)
    rwa [quadForm_false, quadFormNeg_def] at h
  have habs : 4 * |prodMat z i j| < prodMat z i i := by
    rcases le_total 0 (prodMat z i j) with h | h
    · rw [abs_of_nonneg h]
      linarith
    · rw [abs_of_nonpos h]
      linarith
  exact ⟨habs, lt_of_le_of_lt (mul_nonneg (by norm_num) (abs_nonneg _)) habs⟩

/-- If `0 < minForm z`, then `P = X * Y` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_prodMat_of_minForm_pos {z : SpaceV} (hmin : 0 < minForm z) :
    Matrix.IsStrictlyRowDiagDominant (prodMat z) := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  rw [Matrix.offDiagRowSum_def, Real.norm_eq_abs]
  have hdiag : 0 < prodMat z i i := by
    have hne : i ≠ i + 1 := by
      intro h
      simp at h
    exact (abs_prodMat_offDiag_lt_of_minForm_pos hmin hne).2
  rw [abs_of_pos hdiag]
  have hne_mem : (Finset.univ.erase i).Nonempty := by
    refine ⟨i + 1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    simp at h
  have hsum_lt :
      ∑ j ∈ Finset.univ.erase i, ‖prodMat z i j‖ <
        ∑ _j ∈ Finset.univ.erase i, (prodMat z i i / 4) := by
    refine Finset.sum_lt_sum_of_nonempty hne_mem fun j hj ↦ ?_
    rw [Real.norm_eq_abs]
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    linarith [(abs_prodMat_offDiag_lt_of_minForm_pos hmin hij).1]
  have hcard : (Finset.univ.erase i).card = 4 := by
    simp
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_lt
  linarith

/-- **Lemma 2 (`arXiv:2609.10420`)**: If `h(X, Y) > 0`, then `P = X * Y`, `X`, and `Y` are
invertible (`IsUnit`). -/
theorem invertible_of_minForm_pos {z : SpaceV} (hmin : 0 < minForm z) :
    IsUnit (prodMat z) ∧
      IsUnit (z.1 : Matrix (Fin 5) (Fin 5) ℝ) ∧
      IsUnit (z.2 : Matrix (Fin 5) (Fin 5) ℝ) := by
  have hP : IsUnit (prodMat z) :=
    Matrix.IsStrictlyRowDiagDominant.isUnit (isStrictlyRowDiagDominant_prodMat_of_minForm_pos hmin)
  have hdetP : IsUnit ((z.1 : Matrix (Fin 5) (Fin 5) ℝ).det *
      (z.2 : Matrix (Fin 5) (Fin 5) ℝ).det) := by
    rw [← Matrix.det_mul, ← prodMat_def]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hX : IsUnit (z.1 : Matrix (Fin 5) (Fin 5) ℝ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdetP)
  have hY : IsUnit (z.2 : Matrix (Fin 5) (Fin 5) ℝ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hdetP)
  exact ⟨hP, hX, hY⟩

/-! ### Section 1, Proposition 3: Continuity, positive homogeneity, and piecewise quadraticity -/

private lemma continuous_fst_mat :
    Continuous (fun z : SpaceV ↦ (z.1 : Matrix (Fin 5) (Fin 5) ℝ)) :=
  continuous_subtype_val.comp continuous_fst

private lemma continuous_snd_mat :
    Continuous (fun z : SpaceV ↦ (z.2 : Matrix (Fin 5) (Fin 5) ℝ)) :=
  continuous_subtype_val.comp continuous_snd

private lemma continuous_prodMat : Continuous prodMat :=
  continuous_fst_mat.mul continuous_snd_mat

/-- Each of the 40 defining quadratic forms `quadForm idx` is continuous on `SpaceV`. -/
theorem continuous_quadForm (idx : FormIndex) : Continuous (quadForm idx) := by
  rw [funext (quadForm_def idx)]
  exact
    ((continuous_apply idx.1.1.1).comp ((continuous_apply idx.1.1.1).comp continuous_prodMat)).add
      (continuous_const.mul
        ((continuous_apply idx.1.1.2).comp ((continuous_apply idx.1.1.1).comp continuous_prodMat)))

private lemma minForm_eq_inf' (z : SpaceV) :
    minForm z = Finset.univ.inf' Finset.univ_nonempty fun idx : FormIndex ↦ quadForm idx z := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro idx _
    exact minForm_le z idx
  · rw [minForm_def]
    refine le_ciInf fun idx ↦ ?_
    exact Finset.inf'_le _ (Finset.mem_univ idx)

private lemma continuous_finset_inf'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.inf' hs fun i ↦ f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert i s' hi ih =>
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf i (Finset.mem_singleton_self i)
    · have heq : (fun a ↦ (insert i s').inf' (Finset.insert_nonempty i s') fun j ↦ f j a) =
          fun a ↦ min (f i a) (s'.inf' hs' fun j ↦ f j a) := by
        funext a
        exact Finset.inf'_insert (f := fun j ↦ f j a) hs'
      rw [heq]
      exact (hf i (Finset.mem_insert_self i s')).min
        (ih hs' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The pointwise minimum `minForm` is continuous on `SpaceV`. -/
theorem continuous_minForm : Continuous minForm := by
  have heq : minForm = fun z : SpaceV ↦
      Finset.univ.inf' Finset.univ_nonempty fun idx : FormIndex ↦ quadForm idx z :=
    funext minForm_eq_inf'
  rw [heq]
  exact continuous_finset_inf'_real Finset.univ Finset.univ_nonempty _ fun idx _ ↦
    continuous_quadForm idx

/-- **Proposition 3 (Continuity)**: `counterexampleFn` is continuous on `SpaceV`. -/
theorem continuous_counterexampleFn : Continuous counterexampleFn := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hmin : 0 < minForm z₀
  · have hunit := (invertible_of_minForm_pos hmin).2.1
    have hdet_ne : (z₀.1 : Matrix (Fin 5) (Fin 5) ℝ).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    have hdet_cont : Continuous (fun z : SpaceV ↦ (z.1 : Matrix (Fin 5) (Fin 5) ℝ).det) :=
      continuous_fst_mat.matrix_det
    rcases lt_or_gt_of_ne hdet_ne with hdet_neg | hdet_pos
    · have hU : {z : SpaceV | (z.1 : Matrix (Fin 5) (Fin 5) ℝ).det < 0} ∈ 𝓝 z₀ :=
        (isOpen_lt hdet_cont continuous_const).mem_nhds hdet_neg
      refine ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_
      filter_upwards [hU] with z hz
      simp [counterexampleFn_def, not_lt.mpr hz.le]
    · have hU : {z : SpaceV | 0 < minForm z ∧ 0 < (z.1 : Matrix (Fin 5) (Fin 5) ℝ).det} ∈ 𝓝 z₀ :=
        ((isOpen_lt continuous_const continuous_minForm).inter
          (isOpen_lt continuous_const hdet_cont)).mem_nhds ⟨hmin, hdet_pos⟩
      refine ContinuousAt.congr (f := minForm) continuous_minForm.continuousAt ?_
      filter_upwards [hU] with z hz
      simp [counterexampleFn_def, hz]
  · have hle : minForm z₀ ≤ 0 := not_lt.mp hmin
    have hz₀ : counterexampleFn z₀ = 0 := by simp [counterexampleFn_def, hmin]
    rw [ContinuousAt, hz₀, tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ z : SpaceV, ‖counterexampleFn z - 0‖ ≤ max (minForm z) 0 := by
      intro z
      rw [sub_zero, Real.norm_eq_abs]
      by_cases hc : 0 < minForm z ∧ 0 < (z.1 : Matrix (Fin 5) (Fin 5) ℝ).det
      · rw [counterexampleFn_def, ite_eq_left hc, abs_of_pos hc.1]
        exact le_max_left _ _
      · simp [counterexampleFn_def, hc]
    have htop : Tendsto (fun z : SpaceV ↦ max (minForm z) 0) (𝓝 z₀) (𝓝 0) := by
      convert (continuous_minForm.max continuous_const).tendsto z₀
      exact (max_eq_right hle).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun _ ↦ norm_nonneg _) hbound

/-- Coordinate version of continuity of `counterexampleCoordFn`. -/
theorem continuous_counterexampleCoordFn : Continuous counterexampleCoordFn :=
  continuous_counterexampleFn.comp (coordEquivV.symm.toContinuousLinearEquiv.continuous)

/-- **Proposition 3 (Positive homogeneity)**:
`counterexampleFn (t • z) = t ^ 2 * counterexampleFn z` for all `t > 0` and `z : SpaceV`. -/
theorem counterexampleFn_smul {t : ℝ} (ht : 0 < t) (z : SpaceV) :
    counterexampleFn (t • z) = t ^ 2 * counterexampleFn z := by
  have hprod : prodMat (t • z) = t ^ 2 • prodMat z := by
    ext i j
    simp only [prodMat_def, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul,
      Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hquad : ∀ idx : FormIndex, quadForm idx (t • z) = t ^ 2 * quadForm idx z := by
    intro idx
    simp only [quadForm_def, hprod, Matrix.smul_apply, smul_eq_mul]
    ring
  have hmin : minForm (t • z) = t ^ 2 * minForm z := by
    apply le_antisymm
    · obtain ⟨idx, hidx⟩ := minForm_le_iff.mp (le_refl (minForm z))
      exact (minForm_le (t • z) idx).trans (by
        rw [hquad]
        exact mul_le_mul_of_nonneg_left hidx (sq_nonneg t))
    · rw [minForm_def]
      refine le_ciInf fun idx ↦ ?_
      rw [hquad]
      exact mul_le_mul_of_nonneg_left (minForm_le z idx) (sq_nonneg t)
  have hdet : ((t • z).1 : Matrix (Fin 5) (Fin 5) ℝ).det =
      t ^ 5 * (z.1 : Matrix (Fin 5) (Fin 5) ℝ).det := by
    change (t • (z.1 : Matrix (Fin 5) (Fin 5) ℝ)).det = _
    rw [Matrix.det_smul, Fintype.card_fin]
  have hcond : (0 < minForm (t • z) ∧ 0 < ((t • z).1 : Matrix (Fin 5) (Fin 5) ℝ).det) ↔
      (0 < minForm z ∧ 0 < (z.1 : Matrix (Fin 5) (Fin 5) ℝ).det) := by
    rw [hmin, hdet]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨pos_of_mul_pos_right h1 (sq_nonneg t),
        pos_of_mul_pos_right h2 (pow_nonneg ht.le 5)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos (sq_pos_of_pos ht) h1, mul_pos (pow_pos ht 5) h2⟩
  by_cases hc : 0 < minForm z ∧ 0 < (z.1 : Matrix (Fin 5) (Fin 5) ℝ).det
  · have hc' : 0 < minForm (t • z) ∧ 0 < ((t • z).1 : Matrix (Fin 5) (Fin 5) ℝ).det :=
      hcond.mpr hc
    rw [counterexampleFn_def, counterexampleFn_def, ite_eq_left hc', ite_eq_left hc, hmin]
  · have hc' : ¬(0 < minForm (t • z) ∧ 0 < ((t • z).1 : Matrix (Fin 5) (Fin 5) ℝ).det) :=
      fun h ↦ hc (hcond.mp h)
    rw [counterexampleFn_def, counterexampleFn_def, ite_eq_right hc', ite_eq_right hc, mul_zero]

/-- Coordinate version of positive degree-2 homogeneity of `counterexampleCoordFn`. -/
theorem counterexampleCoordFn_smul {t : ℝ} (ht : 0 < t) (x : Fin 30 → ℝ) :
    counterexampleCoordFn (t • x) = t ^ 2 * counterexampleCoordFn x := by
  simp only [counterexampleCoordFn_apply, map_smul]
  exact counterexampleFn_smul ht (coordEquivV.symm x)

private lemma totalDegree_finset_sum_le {σ R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ) (hd : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s' hi ih =>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hd i (Finset.mem_insert_self i s'))
        (ih fun j hj ↦ hd j (Finset.mem_insert_of_mem hj)))

private def linPoly {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ k : Fin n, MvPolynomial.C (φ (Pi.single k 1)) * MvPolynomial.X k

private lemma eval_linPoly {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (linPoly φ) = φ x := by
  simp only [linPoly, map_sum, map_mul, eval_C, eval_X]
  conv_rhs => rw [pi_eq_sum_univ x, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

private lemma totalDegree_linPoly_le_one {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    (linPoly φ).totalDegree ≤ 1 := by
  refine totalDegree_finset_sum_le Finset.univ _ 1 fun k _ ↦ ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private def entry1Lin (i j : Fin 5) : (Fin 30 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ((coordEquivV.symm x).1 : Matrix (Fin 5) (Fin 5) ℝ) i j
  map_add' x y := by simp
  map_smul' c x := by simp

private def entry2Lin (i j : Fin 5) : (Fin 30 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ((coordEquivV.symm x).2 : Matrix (Fin 5) (Fin 5) ℝ) i j
  map_add' x y := by simp
  map_smul' c x := by simp

private def quadPoly (idx : FormIndex) : MvPolynomial (Fin 30) ℝ :=
  let i := idx.1.1.1
  let j := idx.1.1.2
  let c : ℝ := if idx.2 then 4 else -4
  (∑ k : Fin 5, linPoly (entry1Lin i k) * linPoly (entry2Lin k i)) +
    MvPolynomial.C c * (∑ k : Fin 5, linPoly (entry1Lin i k) * linPoly (entry2Lin k j))

private lemma eval_quadPoly (idx : FormIndex) (x : Fin 30 → ℝ) :
    MvPolynomial.eval x (quadPoly idx) = quadForm idx (coordEquivV.symm x) := by
  simp only [quadPoly, quadForm_def, prodMat_def, Matrix.mul_apply, map_add, map_sum, map_mul,
    eval_C, eval_linPoly, entry1Lin, entry2Lin, LinearMap.coe_mk, AddHom.coe_mk]

private lemma totalDegree_quadPoly_le_two (idx : FormIndex) :
    (quadPoly idx).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine totalDegree_finset_sum_le Finset.univ _ 2 fun k _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_linPoly_le_one _) (totalDegree_linPoly_le_one _))
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine totalDegree_finset_sum_le Finset.univ _ 2 fun k _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_linPoly_le_one _) (totalDegree_linPoly_le_one _))

private def detPoly : MvPolynomial (Fin 30) ℝ :=
  (Matrix.of fun i j : Fin 5 ↦ linPoly (entry1Lin i j)).det

private lemma eval_detPoly (x : Fin 30 → ℝ) :
    MvPolynomial.eval x detPoly = ((coordEquivV.symm x).1 : Matrix (Fin 5) (Fin 5) ℝ).det := by
  have hmap : ((Matrix.of fun i j : Fin 5 ↦ linPoly (entry1Lin i j)).map
      (MvPolynomial.eval x)) = ((coordEquivV.symm x).1 : Matrix (Fin 5) (Fin 5) ℝ) := by
    ext i j
    simp [eval_linPoly, entry1Lin]
  rw [detPoly, RingHom.map_det, RingHom.mapMatrix_apply, hmap]

private def pieceOpt (o : Option FormIndex) : Set (Fin 30 → ℝ) :=
  match o with
  | some idx =>
      {x | 0 < MvPolynomial.eval x (quadPoly idx) ∧
           0 < MvPolynomial.eval x detPoly ∧
           (∀ idx' : FormIndex, MvPolynomial.eval x (quadPoly idx) ≤
             MvPolynomial.eval x (quadPoly idx')) ∧
           (∀ idx' : FormIndex,
             Fintype.equivFin FormIndex idx' < Fintype.equivFin FormIndex idx →
             MvPolynomial.eval x (quadPoly idx) < MvPolynomial.eval x (quadPoly idx'))}
  | none =>
      (⋃ idx : FormIndex,
        {x | 0 < MvPolynomial.eval x (quadPoly idx) ∧
             0 < MvPolynomial.eval x detPoly ∧
             (∀ idx' : FormIndex, MvPolynomial.eval x (quadPoly idx) ≤
               MvPolynomial.eval x (quadPoly idx')) ∧
             (∀ idx' : FormIndex,
               Fintype.equivFin FormIndex idx' < Fintype.equivFin FormIndex idx →
               MvPolynomial.eval x (quadPoly idx) < MvPolynomial.eval x (quadPoly idx'))})ᶜ

private lemma isSemialgebraic_pieceOpt (o : Option FormIndex) :
    TauCeti.IsSemialgebraic (pieceOpt o) := by
  have hsome : ∀ idx : FormIndex, TauCeti.IsSemialgebraic (pieceOpt (some idx)) := by
    intro idx
    have h1 : TauCeti.IsSemialgebraic {x : Fin 30 → ℝ | 0 < MvPolynomial.eval x (quadPoly idx)} :=
      TauCeti.isSemialgebraic_eval_pos _
    have h2 : TauCeti.IsSemialgebraic {x : Fin 30 → ℝ | 0 < MvPolynomial.eval x detPoly} :=
      TauCeti.isSemialgebraic_eval_pos _
    have h3 : TauCeti.IsSemialgebraic
        (⋂ idx' : FormIndex, {x | MvPolynomial.eval x (quadPoly idx) ≤
          MvPolynomial.eval x (quadPoly idx')}) :=
      TauCeti.IsSemialgebraic.iInter fun idx' ↦ TauCeti.isSemialgebraic_eval_le _ _
    have h4 : TauCeti.IsSemialgebraic
        (⋂ idx' ∈ {idx' : FormIndex |
          Fintype.equivFin FormIndex idx' < Fintype.equivFin FormIndex idx},
          {x | MvPolynomial.eval x (quadPoly idx) < MvPolynomial.eval x (quadPoly idx')}) :=
      TauCeti.IsSemialgebraic.biInter (Set.toFinite _) fun idx' _ ↦
        TauCeti.isSemialgebraic_eval_lt _ _
    have heq : pieceOpt (some idx) =
        {x | 0 < MvPolynomial.eval x (quadPoly idx)} ∩
          ({x | 0 < MvPolynomial.eval x detPoly} ∩
            ((⋂ idx' : FormIndex, {x | MvPolynomial.eval x (quadPoly idx) ≤
              MvPolynomial.eval x (quadPoly idx')}) ∩
              (⋂ idx' ∈ {idx' : FormIndex |
                Fintype.equivFin FormIndex idx' < Fintype.equivFin FormIndex idx},
                {x | MvPolynomial.eval x (quadPoly idx) <
                  MvPolynomial.eval x (quadPoly idx')}))) := by
      ext x
      simp [pieceOpt]
    rw [heq]
    exact h1.inter (h2.inter (h3.inter h4))
  cases o with
  | some idx => exact hsome idx
  | none =>
      have hnone : pieceOpt none = (⋃ idx : FormIndex, pieceOpt (some idx))ᶜ := rfl
      rw [hnone]
      exact (TauCeti.IsSemialgebraic.iUnion hsome).compl

private def optionFormEquiv : Option FormIndex ≃ Fin 41 :=
  (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_option, card_formIndex]))

/-- **Proposition 3 (Piecewise quadratic semialgebraic spline)**: `counterexampleCoordFn` is a
continuous piecewise quadratic function on a finite semialgebraic partition of `Fin 30 → ℝ`. -/
theorem isPiecewiseQuadraticSpline_counterexampleCoordFn :
    IsPiecewiseQuadraticSpline counterexampleCoordFn := by
  refine ⟨continuous_counterexampleCoordFn, 41,
    fun k ↦ pieceOpt (optionFormEquiv.symm k),
    fun k ↦ match optionFormEquiv.symm k with
      | some idx => quadPoly idx
      | none => 0,
    ?_, ?_, ?_⟩
  · refine ⟨fun k ↦ isSemialgebraic_pieceOpt (optionFormEquiv.symm k), ?_, ?_⟩
    · intro k₁ k₂ hne
      dsimp only [Function.onFun]
      have hne' : optionFormEquiv.symm k₁ ≠ optionFormEquiv.symm k₂ :=
        optionFormEquiv.symm.injective.ne hne
      rcases h₁ : optionFormEquiv.symm k₁ with _ | idx₁ <;>
        rcases h₂ : optionFormEquiv.symm k₂ with _ | idx₂
      · exact absurd (h₁.trans h₂.symm) hne'
      · rw [Set.disjoint_left]
        intro x hx₁ hx₂
        exact hx₁ (Set.mem_iUnion.mpr ⟨idx₂, hx₂⟩)
      · rw [Set.disjoint_left]
        intro x hx₁ hx₂
        exact hx₂ (Set.mem_iUnion.mpr ⟨idx₁, hx₁⟩)
      · have hidx : idx₁ ≠ idx₂ := fun h ↦ hne' (h₁.trans ((congrArg some h).trans h₂.symm))
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        rcases lt_trichotomy (Fintype.equivFin FormIndex idx₁)
            (Fintype.equivFin FormIndex idx₂) with hlt | heq | hgt
        · exact not_lt.mpr (hx₁.2.2.1 idx₂) (hx₂.2.2.2 idx₁ hlt)
        · exact hidx ((Fintype.equivFin FormIndex).injective heq)
        · exact not_lt.mpr (hx₂.2.2.1 idx₁) (hx₁.2.2.2 idx₂ hgt)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hex : ∃ idx : FormIndex, x ∈ pieceOpt (some idx)
      · obtain ⟨idx, hidx⟩ := hex
        exact ⟨optionFormEquiv (some idx), by simpa using hidx⟩
      · refine ⟨optionFormEquiv none, ?_⟩
        simpa [pieceOpt] using hex
  · intro k
    dsimp only
    cases optionFormEquiv.symm k with
    | some idx => exact totalDegree_quadPoly_le_two idx
    | none => simp
  · intro k x hx
    dsimp only at hx ⊢
    rcases hk : optionFormEquiv.symm k with _ | idx
    · rw [hk] at hx
      dsimp only
      rw [map_zero, counterexampleCoordFn_apply, counterexampleFn_def, ite_eq_right]
      rintro ⟨hmin, hdet⟩
      obtain ⟨idx₀, hidx₀⟩ := minForm_le_iff.mp (le_refl (minForm (coordEquivV.symm x)))
      let Smin : Finset FormIndex := Finset.univ.filter fun idx ↦
        quadForm idx (coordEquivV.symm x) ≤ minForm (coordEquivV.symm x)
      have hSmin : Smin.Nonempty := ⟨idx₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx₀⟩⟩
      obtain ⟨idx_min, hmem_Smin, hmin_rank⟩ :=
        Finset.exists_min_image Smin (Fintype.equivFin FormIndex) hSmin
      have hle_min : quadForm idx_min (coordEquivV.symm x) ≤ minForm (coordEquivV.symm x) :=
        (Finset.mem_filter.mp hmem_Smin).2
      have heq_min : quadForm idx_min (coordEquivV.symm x) = minForm (coordEquivV.symm x) :=
        le_antisymm hle_min (minForm_le _ _)
      refine hx (Set.mem_iUnion.mpr ⟨idx_min, ?_⟩)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eval_quadPoly, heq_min]; exact hmin
      · rw [eval_detPoly]; exact hdet
      · intro idx'
        rw [eval_quadPoly, eval_quadPoly, heq_min]
        exact minForm_le _ idx'
      · intro idx' hlt
        rw [eval_quadPoly, eval_quadPoly, heq_min]
        by_contra hnotlt
        have hmem' : idx' ∈ Smin :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnotlt⟩
        exact not_le.mpr hlt (hmin_rank idx' hmem')
    · rw [hk] at hx
      dsimp only
      have hmin_eq : minForm (coordEquivV.symm x) = quadForm idx (coordEquivV.symm x) := by
        apply le_antisymm (minForm_le _ idx)
        rw [minForm_def]
        refine le_ciInf fun idx' ↦ ?_
        have hle := hx.2.2.1 idx'
        rwa [eval_quadPoly, eval_quadPoly] at hle
      have hcond : 0 < minForm (coordEquivV.symm x) ∧
          0 < ((coordEquivV.symm x).1 : Matrix (Fin 5) (Fin 5) ℝ).det := by
        refine ⟨?_, ?_⟩
        · rw [hmin_eq, ← eval_quadPoly]; exact hx.1
        · rw [← eval_detPoly]; exact hx.2.1
      rw [counterexampleCoordFn_apply, counterexampleFn_def, ite_eq_left hcond, hmin_eq,
        ← eval_quadPoly]

end Papers.arxiv_2609_10420
