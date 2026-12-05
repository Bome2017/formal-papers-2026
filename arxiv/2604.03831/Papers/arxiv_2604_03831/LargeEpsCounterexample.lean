module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2604_03831.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_03831.Counterexamples
import Papers.arxiv_2604_03831.SubspaceMeasurability
import Papers.arxiv_2604_03831.TermLemmas
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Large-`ε` Counterexample to Unbounded-`ε` Theorem 1.1 (`main.tex:150-155,285`)

Proves `thm_main_large_eps_counterexample` unconditionally under standard Lean axioms, disproving
the literal unbounded-`ε > 0` statement of Theorem 1.1 (`main.tex:150-155,285`) in
*SVD Provably Denoises Nearest Neighbor Data* (`arXiv:2604.03831`).

At `n = d = 2^90`, `m = 2^89`, `k = 63 ≥ ln n`, `ε = 2^57`, `σ = 2^21`, `s = 38400`, `M = ε + 2`,
and `R = 2^80`, every standing and local hypothesis of Theorem 1.1 holds verbatim (including exact
rank `k` on both data halves and the exact `240, 75, 36` threshold on `σ`), yet Algorithm 1
(`svdNNS`) returns a `(1 + ε)`-approximate nearest neighbor with probability strictly less than
`1 - 1 / n` (in fact at most `74 / 100`).
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory Matrix.OrderedSVD Real Set Filter
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### Section 1: Fixed-Subspace Tie-Zero and Column-Swap Half-Probability Lemmas -/

section FixedSubspaceSwap

/-- Zero-tie probability for `‖P_U (f x_0)‖ = ‖P_U (f x_1)‖` under i.i.d. `N(0, σ²)` noise `f`
and any fixed `k`-dimensional subspace `U` (`k ≥ 1`, `m ≥ 2`). -/
private theorem prob_proj_diff_tie_zero {d m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k)
    {σ : ℝ} (hσ : 0 < σ) (U : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hdimU : Module.finrank ℝ U = k) :
    (Measure.pi fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
      {f | ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i j ↦ f (i, j))
          (diffVec m ⟨0, by omega⟩))‖ =
        ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i j ↦ f (i, j))
          (diffVec m ⟨1, by omega⟩))‖} = 0 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change σ ^ 2 = 0 at this
    nlinarith
  have : NullSingletonClass (gaussianReal 0 v) :=
    ⟨fun x ↦ gaussianReal_absolutelyContinuous 0 hv (by simp)⟩
  let Pmat := orthProjMatrix U
  let Q : MvPolynomial (Fin d × Fin (m + 1)) ℝ :=
    ∑ r : Fin d, ∑ s : Fin d, MvPolynomial.C (Pmat r s) *
      ((MvPolynomial.X (r, (⟨0, by omega⟩ : Fin (m + 1))) -
          MvPolynomial.X (r, (⟨m, by omega⟩ : Fin (m + 1)))) *
        (MvPolynomial.X (s, (⟨0, by omega⟩ : Fin (m + 1))) -
          MvPolynomial.X (s, (⟨m, by omega⟩ : Fin (m + 1)))) -
      (MvPolynomial.X (r, (⟨1, by omega⟩ : Fin (m + 1))) -
          MvPolynomial.X (r, (⟨m, by omega⟩ : Fin (m + 1)))) *
        (MvPolynomial.X (s, (⟨1, by omega⟩ : Fin (m + 1))) -
          MvPolynomial.X (s, (⟨m, by omega⟩ : Fin (m + 1)))))
  have heval : ∀ f : Fin d × Fin (m + 1) → ℝ,
      MvPolynomial.eval f Q =
        ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i j ↦ f (i, j))
          (diffVec m ⟨0, by omega⟩))‖ ^ 2 -
        ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i j ↦ f (i, j))
          (diffVec m ⟨1, by omega⟩))‖ ^ 2 := by
    intro f
    have hnorm_sq : ∀ j : Fin m,
        ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c))
          (diffVec m j))‖ ^ 2 =
        ∑ r : Fin d, ∑ s : Fin d, Pmat r s *
          ((f (r, ⟨j.1, by omega⟩) - f (r, ⟨m, by omega⟩)) *
            (f (s, ⟨j.1, by omega⟩) - f (s, ⟨m, by omega⟩))) := fun j ↦ by
      set z := Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c)) (diffVec m j)
      have hinner : ‖U.starProjection z‖ ^ 2 = ⟪z, U.starProjection z⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        have h0 := (Submodule.mem_orthogonal' U _).mp (U.sub_starProjection_mem_orthogonal z)
          (U.starProjection z) (U.starProjection_apply_mem z)
        rw [inner_sub_left, sub_eq_zero] at h0
        exact h0.symm
      rw [hinner, PiLp.inner_apply]
      have hP : U.starProjection z = Matrix.toEuclideanLin Pmat z := by
        rw [toEuclideanLin_orthProjMatrix]; rfl
      rw [hP]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      have hzr : z.ofLp r = f (r, ⟨j.1, by omega⟩) - f (r, ⟨m, by omega⟩) :=
        toEuclideanLin_diffVec (Matrix.of fun i c ↦ f (i, c)) j r
      have hzs : z.ofLp s = f (s, ⟨j.1, by omega⟩) - f (s, ⟨m, by omega⟩) :=
        toEuclideanLin_diffVec (Matrix.of fun i c ↦ f (i, c)) j s
      rw [hzr, hzs]; ring
    rw [hnorm_sq ⟨0, by omega⟩, hnorm_sq ⟨1, by omega⟩, ← Finset.sum_sub_distrib]
    simp only [Q, map_sum, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hQ_ne : Q ≠ 0 := by
    have hU_nt : Nontrivial U :=
      Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ U)
    obtain ⟨⟨u, hu_mem⟩, hu_ne⟩ := exists_ne (0 : U)
    have hu0 : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
    let f₀ : Fin d × Fin (m + 1) → ℝ := fun p ↦ if p.2.1 = 0 then u.ofLp p.1 else 0
    have hval : MvPolynomial.eval f₀ Q = ‖u‖ ^ 2 := by
      rw [heval f₀]
      have hz0 : Matrix.toEuclideanLin (Matrix.of fun i j ↦ f₀ (i, j))
          (diffVec m ⟨0, by omega⟩) = u := by
        ext r; rw [toEuclideanLin_diffVec]
        simp [f₀, show m ≠ 0 by omega]
      have hz1 : Matrix.toEuclideanLin (Matrix.of fun i j ↦ f₀ (i, j))
          (diffVec m ⟨1, by omega⟩) = 0 := by
        ext r; rw [toEuclideanLin_diffVec]
        simp [f₀, show m ≠ 0 by omega]
      rw [hz0, hz1, Submodule.starProjection_eq_self_iff.mpr hu_mem, map_zero, norm_zero,
        zero_pow two_ne_zero, sub_zero]
    intro h0
    rw [h0, map_zero] at hval
    have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    linarith
  have hsub : {f : Fin d × Fin (m + 1) → ℝ |
        ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i j ↦ f (i, j))
          (diffVec m ⟨0, by omega⟩))‖ =
        ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i j ↦ f (i, j))
          (diffVec m ⟨1, by omega⟩))‖} ⊆
      {f | MvPolynomial.eval f Q = 0} := by
    intro f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [heval f, hf, sub_self]
  exact measure_mono_null hsub
    (MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ gaussianReal 0 v) Q hQ_ne)

/-- Under i.i.d. `N(0, σ²)` noise `f` on `Fin d × Fin (m + 1)` and any fixed `k`-dimensional
subspace `U` (`k ≥ 1`, `m ≥ 2`), `Pr[‖P_U (f x_0)‖ ≤ ‖P_U (f x_1)‖] = 1 / 2`. -/
private theorem prob_proj_diff_le_eq_half {d m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k)
    {σ : ℝ} (hσ : 0 < σ) (U : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hdimU : Module.finrank ℝ U = k) :
    (Measure.pi fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
      {f | ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i j ↦ f (i, j))
          (diffVec m ⟨0, by omega⟩))‖ ≤
        ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i j ↦ f (i, j))
          (diffVec m ⟨1, by omega⟩))‖} = 1 / 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let μ₁ := Measure.pi fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 v
  let φ : Fin m → (Fin d × Fin (m + 1) → ℝ) → ℝ := fun j f ↦
    ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c)) (diffVec m j))‖
  have hm_φ : ∀ j : Fin m, Measurable (φ j) := fun j ↦ by
    have hm_z : Measurable (fun f : Fin d × Fin (m + 1) → ℝ ↦
        Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c)) (diffVec m j)) := by
      refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
      have hcoord : (fun f : Fin d × Fin (m + 1) → ℝ ↦
          (Matrix.toEuclideanLin (Matrix.of fun r c ↦ f (r, c)) (diffVec m j)).ofLp i) =
          fun f ↦ f (i, ⟨j.1, by omega⟩) - f (i, ⟨m, by omega⟩) := funext fun f ↦
        toEuclideanLin_diffVec (Matrix.of fun r c ↦ f (r, c)) j i
      change Measurable (fun f : Fin d × Fin (m + 1) → ℝ ↦
        (Matrix.toEuclideanLin (Matrix.of fun r c ↦ f (r, c)) (diffVec m j)).ofLp i)
      rw [hcoord]
      exact (measurable_pi_apply ((i, ⟨j.1, by omega⟩) : Fin d × Fin (m + 1))).sub
        (measurable_pi_apply ((i, ⟨m, by omega⟩) : Fin d × Fin (m + 1)))
    exact (U.starProjection.continuous.measurable.comp hm_z).norm
  let A : Set (Fin d × Fin (m + 1) → ℝ) := {f | φ ⟨0, by omega⟩ f ≤ φ ⟨1, by omega⟩ f}
  let B : Set (Fin d × Fin (m + 1) → ℝ) := {f | φ ⟨1, by omega⟩ f ≤ φ ⟨0, by omega⟩ f}
  have hmA : MeasurableSet A := measurableSet_le (hm_φ _) (hm_φ _)
  have hmB : MeasurableSet B := measurableSet_le (hm_φ _) (hm_φ _)
  let sw : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let e_idx : Fin d × Fin (m + 1) ≃ Fin d × Fin (m + 1) := Equiv.prodCongr (Equiv.refl _) sw
  let swapF : (Fin d × Fin (m + 1) → ℝ) ≃ᵐ (Fin d × Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_idx
  have hmp : MeasurePreserving swapF μ₁ μ₁ :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 v) e_idx
  have hswapF_apply : ∀ (f : Fin d × Fin (m + 1) → ℝ) (i : Fin d) (c : Fin (m + 1)),
      swapF f (i, c) = f (i, sw c) := fun f i c ↦ by
    have h1 : (i, c) = e_idx (i, sw c) := by simp [e_idx, sw]
    conv_lhs => rw [h1]
    exact Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e_idx f (i, sw c)
  have hsw_m : sw ⟨m, by omega⟩ = ⟨m, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
  have hsw_0 : sw ⟨0, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
  have hsw_1 : sw ⟨1, by omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
  have hpre : swapF ⁻¹' A = B := by
    ext f
    have h0 : Matrix.toEuclideanLin (Matrix.of fun i c ↦ swapF f (i, c))
          (diffVec m ⟨0, by omega⟩) =
        Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c)) (diffVec m ⟨1, by omega⟩) := by
      ext i
      rw [toEuclideanLin_diffVec, toEuclideanLin_diffVec]
      simp only [Matrix.of_apply, hswapF_apply, hsw_0, hsw_m]
    have h1 : Matrix.toEuclideanLin (Matrix.of fun i c ↦ swapF f (i, c))
          (diffVec m ⟨1, by omega⟩) =
        Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c)) (diffVec m ⟨0, by omega⟩) := by
      ext i
      rw [toEuclideanLin_diffVec, toEuclideanLin_diffVec]
      simp only [Matrix.of_apply, hswapF_apply, hsw_1, hsw_m]
    simp only [Set.mem_preimage, A, B, Set.mem_ofPred_eq, φ, h0, h1]
  have hAB : μ₁.real A = μ₁.real B := by
    rw [← hpre, Measure.real_def, Measure.real_def, hmp.measure_preimage hmA.nullMeasurableSet]
  have huniv : A ∪ B = Set.univ := by
    ext f; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total _ _
  have hinter : A ∩ B = {f | φ ⟨0, by omega⟩ f = φ ⟨1, by omega⟩ f} := by
    ext f; simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq]; exact le_antisymm_iff.symm
  have hzero : μ₁.real (A ∩ B) = 0 := by
    rw [hinter, Measure.real_def, prob_proj_diff_tie_zero hm hk1 hσ U hdimU, ENNReal.toReal_zero]
  have hsum := measureReal_union_add_inter (μ := μ₁) (s := A) hmB
  rw [huniv, probReal_univ, hzero, add_zero] at hsum
  change μ₁.real A = 1 / 2
  linarith

end FixedSubspaceSwap

/-! ### Section 2: Parametric Counterexample Matrix `ce2Matrix` and Algebraic Specs -/

section ParametricMatrix

private def ce2Matrix (d m k : ℕ) (R M s : ℝ) : Matrix (Fin d) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if j.1 = 2 * m then (if i.1 = 0 then R else 0)
    else if j.1 = 0 then (if i.1 = 0 then R + 1 else 0)
    else if j.1 = 1 then (if i.1 = 0 then R else if i.1 = 1 then M else 0)
    else if j.1 = 2 then (if i.1 = 1 then R else 0)
    else if j.1 ≤ k then (if i.1 + 1 = j.1 then R else 0)
    else if j.1 < m then 0
    else if j.1 = m then (if i.1 = 0 then 2 * R else if i.1 = 1 then 4 * s else 0)
    else if j.1 = m + 1 then (if i.1 = 0 then 2 * R else 0)
    else if j.1 < m + k then (if i.1 + m = j.1 then R else 0)
    else 0

private theorem ce2Matrix_cols_mem {d m k : ℕ} (hk2 : 2 ≤ k)
    (R M s : ℝ) (j : Fin (2 * m + 1)) :
    WithLp.toLp 2 (fun i ↦ ce2Matrix d m k R M s i j) ∈ coordSubspace d k := by
  rw [mem_coordSubspace]
  intro i hi
  change ce2Matrix d m k R M s i j = 0
  simp only [ce2Matrix, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

private theorem ce2Matrix_firstHalf_spec {d m k : ℕ} (hk2 : 2 ≤ k) (hkm2 : k + 2 ≤ m)
    (hkd : k ≤ d) {R : ℝ} (hR : 0 < R) (M s : ℝ) :
    (firstHalfData (ce2Matrix d m k R M s)).rank = k ∧
      R ≤ kthSingVal (firstHalfData (ce2Matrix d m k R M s)) k := by
  set B := ce2Matrix d m k R M s
  refine rank_eq_and_kthSingVal_ge_of_lower_bound (by omega) (by omega) hR
    (firstHalfData B) (cols_mem_firstHalfData (ce2Matrix_cols_mem hk2 R M s)) ?_
  intro u hu
  have hsq : (R * ‖u‖) ^ 2 ≤ ‖Matrix.toEuclideanLin (firstHalfData B)ᴴ u‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    have hcol0 : (Matrix.toEuclideanLin (firstHalfData B)ᴴ u).ofLp ⟨0, by omega⟩ =
        (R + 1) * u.ofLp ⟨0, by omega⟩ := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, firstHalfData_apply, B, ce2Matrix,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · have hne : (0 : ℕ) ≠ 2 * m := by omega
        simp [hne]
      · intro i _ hi
        have hne0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hne : (0 : ℕ) ≠ 2 * m := by omega
        simp [hne, hne0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcol2 : (Matrix.toEuclideanLin (firstHalfData B)ᴴ u).ofLp ⟨2, by omega⟩ =
        R * u.ofLp ⟨1, by omega⟩ := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, firstHalfData_apply, B, ce2Matrix,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin d)]
      · have hne : (2 : ℕ) ≠ 2 * m := by omega
        simp [hne]
      · intro i _ hi
        have hne1 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
        have hne : (2 : ℕ) ≠ 2 * m := by omega
        simp [hne, hne1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcolr : ∀ r : Fin k, 2 ≤ r.1 →
        (Matrix.toEuclideanLin (firstHalfData B)ᴴ u).ofLp ⟨r.1 + 1, by omega⟩ =
          R * u.ofLp ⟨r.1, by omega⟩ := fun r hr ↦ by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, firstHalfData_apply, B, ce2Matrix,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (⟨r.1, by omega⟩ : Fin d)]
      · have h1 : r.1 + 1 ≠ 2 * m := by omega
        have h2 : r.1 + 1 ≠ 0 := by omega
        have h3 : r.1 + 1 ≠ 1 := by omega
        have h4 : r.1 + 1 ≠ 2 := by omega
        have h5 : r.1 + 1 ≤ k := by omega
        simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      · intro i _ hi
        have h1 : r.1 + 1 ≠ 2 * m := by omega
        have h2 : r.1 + 1 ≠ 0 := by omega
        have h3 : r.1 + 1 ≠ 1 := by omega
        have h4 : r.1 + 1 ≠ 2 := by omega
        have h5 : r.1 + 1 ≤ k := by omega
        have hne : i.1 + 1 ≠ r.1 + 1 := fun h ↦ hi (Fin.ext (by dsimp only; omega))
        simp only [h1, h2, h3, h4, h5, hne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hu_sum : ∑ i : Fin d, R ^ 2 * ‖u.ofLp i‖ ^ 2 =
        ∑ r : Fin k, R ^ 2 * ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2 := by
      have hcast : d = k + (d - k) := by omega
      trans ∑ i : Fin (k + (d - k)), R ^ 2 * ‖u.ofLp ⟨i.1, by omega⟩‖ ^ 2
      · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add]
        have h0 : ∑ i : Fin (d - k), R ^ 2 * ‖u.ofLp ⟨(Fin.natAdd k i).1, by omega⟩‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [mem_coordSubspace.mp hu ⟨(Fin.natAdd k i).1, by omega⟩ (by simp [Fin.val_natAdd])]
            simp
        rw [h0, add_zero]; rfl
    have hrhs_ge : ∑ r : Fin k, R ^ 2 * ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2 ≤
        ∑ j : Fin m, ‖(Matrix.toEuclideanLin (firstHalfData B)ᴴ u).ofLp j‖ ^ 2 := by
      have hcast : m = (k + 1) + (m - (k + 1)) := by omega
      have hsplit : ∑ j : Fin m, ‖(Matrix.toEuclideanLin (firstHalfData B)ᴴ u).ofLp j‖ ^ 2 =
          (∑ j : Fin (k + 1),
            ‖(Matrix.toEuclideanLin (firstHalfData B)ᴴ u).ofLp ⟨j.1, by omega⟩‖ ^ 2) +
          (∑ j : Fin (m - (k + 1)),
            ‖(Matrix.toEuclideanLin (firstHalfData B)ᴴ u).ofLp ⟨k + 1 + j.1, by omega⟩‖ ^ 2) := by
        trans ∑ j : Fin ((k + 1) + (m - (k + 1))),
            ‖(Matrix.toEuclideanLin (firstHalfData B)ᴴ u).ofLp ⟨j.1, by omega⟩‖ ^ 2
        · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
        · rw [Fin.sum_univ_add]; rfl
      rw [hsplit]
      have hnn_tail : 0 ≤ ∑ j : Fin (m - (k + 1)),
          ‖(Matrix.toEuclideanLin (firstHalfData B)ᴴ u).ofLp ⟨k + 1 + j.1, by omega⟩‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      let f : Fin (k + 1) → ℝ := fun j ↦
        ‖(Matrix.toEuclideanLin (firstHalfData B)ᴴ u).ofLp ⟨j.1, by omega⟩‖ ^ 2
      have hsum_k1 : ∑ j : Fin (k + 1), f j =
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ r : Fin (k - 1), f ⟨r.1 + 2, by omega⟩ := by
        have hc : k + 1 = 2 + (k - 1) := by omega
        trans ∑ j : Fin (2 + (k - 1)), f ⟨j.1, by omega⟩
        · exact Fintype.sum_equiv (finCongr hc) _ _ fun _ ↦ rfl
        · rw [Fin.sum_univ_add, Fin.sum_univ_two]
          have hv0 : (Fin.castAdd (k - 1) (0 : Fin 2)).1 = 0 := by simp [Fin.val_castAdd]
          have hv1 : (Fin.castAdd (k - 1) (1 : Fin 2)).1 = 1 := by simp [Fin.val_castAdd]
          have h0 : (⟨(Fin.castAdd (k - 1) 0).1, by rw [hv0]; omega⟩ : Fin (k + 1)) =
              ⟨0, by omega⟩ := Fin.ext hv0
          have h1 : (⟨(Fin.castAdd (k - 1) 1).1, by rw [hv1]; omega⟩ : Fin (k + 1)) =
              ⟨1, by omega⟩ := Fin.ext hv1
          rw [h0, h1]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1; exact Fin.ext (by simp [Fin.val_natAdd]; omega)
      let g : Fin k → ℝ := fun r ↦ R ^ 2 * ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2
      have hsum_k : ∑ r : Fin k, g r =
          g ⟨0, by omega⟩ + ∑ r : Fin (k - 1), g ⟨r.1 + 1, by omega⟩ := by
        have hc : k = 1 + (k - 1) := by omega
        trans ∑ r : Fin (1 + (k - 1)), g ⟨r.1, by omega⟩
        · exact Fintype.sum_equiv (finCongr hc) _ _ fun _ ↦ rfl
        · rw [Fin.sum_univ_add, Fin.sum_univ_one]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1; exact Fin.ext (by simp [Fin.val_natAdd]; omega)
      have hf0 : g ⟨0, by omega⟩ ≤ f ⟨0, by omega⟩ := by
        simp only [g, f, hcol0, Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith [sq_nonneg (u.ofLp ⟨0, by omega⟩)]
      have hf1_nn : 0 ≤ f ⟨1, by omega⟩ := sq_nonneg _
      have htail_le : ∑ r : Fin (k - 1), g ⟨r.1 + 1, by omega⟩ ≤
          ∑ r : Fin (k - 1), f ⟨r.1 + 2, by omega⟩ := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        by_cases hr0 : r.1 = 0
        · simp only [g, f, hr0, zero_add, hcol2, Real.norm_eq_abs, mul_pow, sq_abs]
          exact le_rfl
        · have h2 : 2 ≤ (⟨r.1 + 1, by omega⟩ : Fin k).1 := by dsimp only; omega
          have hc := hcolr ⟨r.1 + 1, by omega⟩ h2
          simp only [g, f]
          have hidx : (⟨r.1 + 2, by omega⟩ : Fin m) =
              ⟨(⟨r.1 + 1, by omega⟩ : Fin k).1 + 1, by omega⟩ := Fin.ext rfl
          rw [hidx, hc]
          simp only [Real.norm_eq_abs, mul_pow, sq_abs]
          exact le_rfl
      change ∑ r : Fin k, g r ≤ (∑ j : Fin (k + 1), f j) + _
      linarith
    linarith
  nlinarith [mul_nonneg hR.le (norm_nonneg u),
    norm_nonneg (Matrix.toEuclideanLin (firstHalfData B)ᴴ u)]

private theorem ce2Matrix_secondHalf_spec {d m k : ℕ} (hk2 : 2 ≤ k) (hkm2 : k + 2 ≤ m)
    (hkd : k ≤ d) {R s : ℝ} (hs : 0 < s) (hRs : s ≤ R) (M : ℝ) :
    (secondHalfData (ce2Matrix d m k R M s)).rank = k ∧
      s ≤ kthSingVal (secondHalfData (ce2Matrix d m k R M s)) k := by
  set B := ce2Matrix d m k R M s
  refine rank_eq_and_kthSingVal_ge_of_lower_bound (by omega) (by omega) hs
    (secondHalfData B) (cols_mem_secondHalfData (ce2Matrix_cols_mem hk2 R M s)) ?_
  intro u hu
  have hsq : (s * ‖u‖) ^ 2 ≤ ‖Matrix.toEuclideanLin (secondHalfData B)ᴴ u‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    have hcol0 : (Matrix.toEuclideanLin (secondHalfData B)ᴴ u).ofLp ⟨0, by omega⟩ =
        2 * R * u.ofLp ⟨0, by omega⟩ + 4 * s * u.ofLp ⟨1, by omega⟩ := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, secondHalfData_apply, B, ce2Matrix,
        Matrix.of_apply]
      have hc : d = 2 + (d - 2) := by omega
      trans ∑ i : Fin (2 + (d - 2)),
          (if i.1 = 0 then 2 * R else if i.1 = 1 then 4 * s else 0) * u.ofLp ⟨i.1, by omega⟩
      · refine Fintype.sum_equiv (finCongr hc) _ _ fun i ↦ ?_
        have h1 : m ≠ 2 * m := by omega
        have h2 : m ≠ 0 := by omega
        have h3 : m ≠ 1 := by omega
        have h4 : m ≠ 2 := by omega
        have h5 : ¬ (m ≤ k) := by omega
        have h6 : ¬ (m < m) := by omega
        simp only [Nat.zero_add, h1, h2, h3, h4, h5, h6, ↓reduceIte, finCongr_apply,
          Fin.val_cast, Fin.eta]
      · rw [Fin.sum_univ_add, Fin.sum_univ_two]
        have h0 : ∑ i : Fin (d - 2),
            (if (Fin.natAdd 2 i).1 = 0 then 2 * R
              else if (Fin.natAdd 2 i).1 = 1 then 4 * s else 0) *
            u.ofLp ⟨(Fin.natAdd 2 i).1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have h1 : (Fin.natAdd 2 i).1 ≠ 0 := by rw [Fin.val_natAdd]; omega
            have h2 : (Fin.natAdd 2 i).1 ≠ 1 := by rw [Fin.val_natAdd]; omega
            simp only [h1, h2, ↓reduceIte, zero_mul]
        rw [h0, add_zero]
        have hc0 : (Fin.castAdd (d - 2) (0 : Fin 2)).1 = 0 := by simp [Fin.val_castAdd]
        have hc1 : (Fin.castAdd (d - 2) (1 : Fin 2)).1 = 1 := by simp [Fin.val_castAdd]
        simp only [hc0, hc1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
    have hcol1 : (Matrix.toEuclideanLin (secondHalfData B)ᴴ u).ofLp ⟨1, by omega⟩ =
        2 * R * u.ofLp ⟨0, by omega⟩ := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, secondHalfData_apply, B, ce2Matrix,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · have hcomm : 1 + m = m + 1 := Nat.add_comm 1 m
        have h1 : m + 1 ≠ 2 * m := by omega
        have h2 : m + 1 ≠ 0 := by omega
        have h3 : m + 1 ≠ 1 := by omega
        have h4 : m + 1 ≠ 2 := by omega
        have h5 : ¬ (m + 1 ≤ k) := by omega
        have h6 : ¬ (m + 1 < m) := by omega
        have h7 : m + 1 ≠ m := by omega
        simp only [hcomm, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
      · intro i _ hi
        have hcomm : 1 + m = m + 1 := Nat.add_comm 1 m
        have h1 : m + 1 ≠ 2 * m := by omega
        have h2 : m + 1 ≠ 0 := by omega
        have h3 : m + 1 ≠ 1 := by omega
        have h4 : m + 1 ≠ 2 := by omega
        have h5 : ¬ (m + 1 ≤ k) := by omega
        have h6 : ¬ (m + 1 < m) := by omega
        have h7 : m + 1 ≠ m := by omega
        have hne0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp only [hcomm, h1, h2, h3, h4, h5, h6, h7, hne0, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcolr : ∀ r : Fin k, 2 ≤ r.1 →
        (Matrix.toEuclideanLin (secondHalfData B)ᴴ u).ofLp ⟨r.1, by omega⟩ =
          R * u.ofLp ⟨r.1, by omega⟩ := fun r hr ↦ by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, secondHalfData_apply, B, ce2Matrix,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (⟨r.1, by omega⟩ : Fin d)]
      · have h1 : r.1 + m ≠ 2 * m := by omega
        have h2 : r.1 + m ≠ 0 := by omega
        have h3 : r.1 + m ≠ 1 := by omega
        have h4 : r.1 + m ≠ 2 := by omega
        have h5 : ¬ (r.1 + m ≤ k) := by omega
        have h6 : ¬ (r.1 + m < m) := by omega
        have h7 : r.1 + m ≠ m := by omega
        have h8 : r.1 + m ≠ m + 1 := by omega
        have h9 : r.1 + m < m + k := by omega
        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
      · intro i _ hi
        have h1 : r.1 + m ≠ 2 * m := by omega
        have h2 : r.1 + m ≠ 0 := by omega
        have h3 : r.1 + m ≠ 1 := by omega
        have h4 : r.1 + m ≠ 2 := by omega
        have h5 : ¬ (r.1 + m ≤ k) := by omega
        have h6 : ¬ (r.1 + m < m) := by omega
        have h7 : r.1 + m ≠ m := by omega
        have h8 : r.1 + m ≠ m + 1 := by omega
        have h9 : r.1 + m < m + k := by omega
        have hne : i.1 + m ≠ r.1 + m := fun h ↦ hi (Fin.ext (by dsimp only; omega))
        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hu_sum : ∑ i : Fin d, s ^ 2 * ‖u.ofLp i‖ ^ 2 =
        ∑ r : Fin k, s ^ 2 * ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2 := by
      have hcast : d = k + (d - k) := by omega
      trans ∑ i : Fin (k + (d - k)), s ^ 2 * ‖u.ofLp ⟨i.1, by omega⟩‖ ^ 2
      · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add]
        have h0 : ∑ i : Fin (d - k), s ^ 2 * ‖u.ofLp ⟨(Fin.natAdd k i).1, by omega⟩‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [mem_coordSubspace.mp hu ⟨(Fin.natAdd k i).1, by omega⟩ (by simp [Fin.val_natAdd])]
            simp
        rw [h0, add_zero]; rfl
    have hrhs_ge : ∑ r : Fin k, s ^ 2 * ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2 ≤
        ∑ j : Fin m, ‖(Matrix.toEuclideanLin (secondHalfData B)ᴴ u).ofLp j‖ ^ 2 := by
      have hcast : m = k + (m - k) := by omega
      have hsplit : ∑ j : Fin m, ‖(Matrix.toEuclideanLin (secondHalfData B)ᴴ u).ofLp j‖ ^ 2 =
          (∑ r : Fin k,
            ‖(Matrix.toEuclideanLin (secondHalfData B)ᴴ u).ofLp ⟨r.1, by omega⟩‖ ^ 2) +
          (∑ r : Fin (m - k),
            ‖(Matrix.toEuclideanLin (secondHalfData B)ᴴ u).ofLp ⟨k + r.1, by omega⟩‖ ^ 2) := by
        trans ∑ j : Fin (k + (m - k)),
            ‖(Matrix.toEuclideanLin (secondHalfData B)ᴴ u).ofLp ⟨j.1, by omega⟩‖ ^ 2
        · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
        · rw [Fin.sum_univ_add]; rfl
      rw [hsplit]
      have hnn_tail : 0 ≤ ∑ r : Fin (m - k),
          ‖(Matrix.toEuclideanLin (secondHalfData B)ᴴ u).ofLp ⟨k + r.1, by omega⟩‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      let f : Fin k → ℝ := fun r ↦
        ‖(Matrix.toEuclideanLin (secondHalfData B)ᴴ u).ofLp ⟨r.1, by omega⟩‖ ^ 2
      let g : Fin k → ℝ := fun r ↦ s ^ 2 * ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2
      have hc : k = 2 + (k - 2) := by omega
      have hsf : ∑ r : Fin k, f r =
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ r : Fin (k - 2), f ⟨r.1 + 2, by omega⟩ := by
        trans ∑ r : Fin (2 + (k - 2)), f ⟨r.1, by omega⟩
        · exact Fintype.sum_equiv (finCongr hc) _ _ fun _ ↦ rfl
        · rw [Fin.sum_univ_add, Fin.sum_univ_two]
          have hv0 : (Fin.castAdd (k - 2) (0 : Fin 2)).1 = 0 := by simp [Fin.val_castAdd]
          have hv1 : (Fin.castAdd (k - 2) (1 : Fin 2)).1 = 1 := by simp [Fin.val_castAdd]
          have h0 : (⟨(Fin.castAdd (k - 2) 0).1, by rw [hv0]; omega⟩ : Fin k) = ⟨0, by omega⟩ :=
            Fin.ext hv0
          have h1 : (⟨(Fin.castAdd (k - 2) 1).1, by rw [hv1]; omega⟩ : Fin k) = ⟨1, by omega⟩ :=
            Fin.ext hv1
          rw [h0, h1]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1; exact Fin.ext (by simp [Fin.val_natAdd]; omega)
      have hsg : ∑ r : Fin k, g r =
          g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + ∑ r : Fin (k - 2), g ⟨r.1 + 2, by omega⟩ := by
        trans ∑ r : Fin (2 + (k - 2)), g ⟨r.1, by omega⟩
        · exact Fintype.sum_equiv (finCongr hc) _ _ fun _ ↦ rfl
        · rw [Fin.sum_univ_add, Fin.sum_univ_two]
          have hv0 : (Fin.castAdd (k - 2) (0 : Fin 2)).1 = 0 := by simp [Fin.val_castAdd]
          have hv1 : (Fin.castAdd (k - 2) (1 : Fin 2)).1 = 1 := by simp [Fin.val_castAdd]
          have h0 : (⟨(Fin.castAdd (k - 2) 0).1, by rw [hv0]; omega⟩ : Fin k) = ⟨0, by omega⟩ :=
            Fin.ext hv0
          have h1 : (⟨(Fin.castAdd (k - 2) 1).1, by rw [hv1]; omega⟩ : Fin k) = ⟨1, by omega⟩ :=
            Fin.ext hv1
          rw [h0, h1]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1; exact Fin.ext (by simp [Fin.val_natAdd]; omega)
      have h01 : g ⟨0, by omega⟩ + g ⟨1, by omega⟩ ≤ f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
        simp only [g, f, hcol0, hcol1, Real.norm_eq_abs, sq_abs]
        set u0 := u.ofLp ⟨0, by omega⟩
        set u1 := u.ofLp ⟨1, by omega⟩
        have hsq3 : 0 ≤ (3 * R * u0 + 4 * s * u1) ^ 2 := sq_nonneg _
        have hRs2 : s ^ 2 ≤ R ^ 2 := by nlinarith
        nlinarith [sq_nonneg u0, sq_nonneg u1]
      have htail : ∑ r : Fin (k - 2), g ⟨r.1 + 2, by omega⟩ ≤
          ∑ r : Fin (k - 2), f ⟨r.1 + 2, by omega⟩ := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        simp only [g, f, hcolr ⟨r.1 + 2, by omega⟩ (by dsimp only; omega), Real.norm_eq_abs,
          mul_pow, sq_abs]
        have hRs2 : s ^ 2 ≤ R ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hRs2 (sq_nonneg _)
      change ∑ r : Fin k, g r ≤ (∑ r : Fin k, f r) + _
      linarith
    linarith
  nlinarith [mul_nonneg hs.le (norm_nonneg u),
    norm_nonneg (Matrix.toEuclideanLin (secondHalfData B)ᴴ u)]

private theorem ce2Matrix_dist0 {d m k : ℕ} (hk2 : 2 ≤ k) (hkm2 : k + 2 ≤ m) (hkd : k ≤ d)
    (R M s : ℝ) :
    Matrix.toEuclideanLin (ce2Matrix d m k R M s) (fullDiffVec (2 * m) ⟨0, by omega⟩) =
      EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  ext i
  rw [toEuclideanLin_fullDiffVec]
  simp only [ce2Matrix, Matrix.of_apply, EuclideanSpace.single, PiLp.single_apply]
  have hne : (0 : ℕ) ≠ 2 * m := by omega
  simp only [hne, ↓reduceIte]
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi; simp
  · have hne0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi, hne0]

private theorem ce2Matrix_dist1 {d m k : ℕ} (hk2 : 2 ≤ k) (hkm2 : k + 2 ≤ m) (hkd : k ≤ d)
    (R M s : ℝ) :
    Matrix.toEuclideanLin (ce2Matrix d m k R M s) (fullDiffVec (2 * m) ⟨1, by omega⟩) =
      M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  ext i
  rw [toEuclideanLin_fullDiffVec]
  simp only [ce2Matrix, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply]
  have h1 : (1 : ℕ) ≠ 2 * m := by omega
  simp only [h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
  by_cases hi0 : i.1 = 0
  · have hne1 : i ≠ ⟨1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp [hi0, hne1]
  · by_cases hi1 : i = ⟨1, by omega⟩
    · subst hi1; simp
    · have hne1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
      simp [hi0, hi1, hne1]

private theorem ce2Matrix_dist_ge_M {d m k : ℕ} (hk2 : 2 ≤ k) (hkm2 : k + 2 ≤ m) (hkd : k ≤ d)
    {R M : ℝ} (hM : 0 < M) (hRM : M ≤ R) (s : ℝ) (i : Fin (2 * m)) (hi0 : i.1 ≠ 0) :
    M ≤ ‖Matrix.toEuclideanLin (ce2Matrix d m k R M s) (fullDiffVec (2 * m) i)‖ := by
  have hR : 0 < R := lt_of_lt_of_le hM hRM
  by_cases hi1 : i.1 = 1
  · have heq : i = ⟨1, by omega⟩ := Fin.ext hi1
    rw [heq, ce2Matrix_dist1 hk2 hkm2 hkd, norm_smul, Real.norm_eq_abs, abs_of_pos hM]
    simp
  · have hcoord0 :
        |((Matrix.toEuclideanLin (ce2Matrix d m k R M s) (fullDiffVec (2 * m) i)).ofLp
          ⟨0, by omega⟩)| = R := by
      rw [toEuclideanLin_fullDiffVec]
      simp only [ce2Matrix, Matrix.of_apply]
      have hlt2m : i.1 ≠ 2 * m := by omega
      have h01 : (0 : ℕ) ≠ 1 := by omega
      have h0p1 : (0 : ℕ) + 1 ≠ i.1 := by omega
      simp only [hlt2m, ↓reduceIte, hi0, hi1, h01, h0p1]
      by_cases h2 : i.1 = 2
      · simp only [h2, ↓reduceIte, zero_sub, abs_neg, abs_of_pos hR]
      · simp only [h2, ↓reduceIte]
        by_cases hk : i.1 ≤ k
        · simp only [hk, ↓reduceIte, zero_sub, abs_neg, abs_of_pos hR]
        · simp only [hk, ↓reduceIte]
          by_cases hm : i.1 < m
          · simp only [hm, ↓reduceIte, zero_sub, abs_neg, abs_of_pos hR]
          · simp only [hm, ↓reduceIte]
            by_cases hem : i.1 = m
            · simp only [hem, ↓reduceIte, show 2 * R - R = R by ring, abs_of_pos hR]
            · simp only [hem, ↓reduceIte]
              by_cases hem1 : i.1 = m + 1
              · simp only [hem1, ↓reduceIte, show 2 * R - R = R by ring, abs_of_pos hR]
              · have h0pm : (0 : ℕ) + m ≠ i.1 := by omega
                simp only [hem1, h0pm, ↓reduceIte, ite_self, zero_sub, abs_neg, abs_of_pos hR]
    have hle_norm :
        |((Matrix.toEuclideanLin (ce2Matrix d m k R M s) (fullDiffVec (2 * m) i)).ofLp
          ⟨0, by omega⟩)| ≤
          ‖Matrix.toEuclideanLin (ce2Matrix d m k R M s) (fullDiffVec (2 * m) i)‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (Matrix.toEuclideanLin (ce2Matrix d m k R M s) (fullDiffVec (2 * m) i))
          ⟨0, by omega⟩
    linarith

private theorem ce2Matrix_dist_ge_1 {d m k : ℕ} (hk2 : 2 ≤ k) (hkm2 : k + 2 ≤ m) (hkd : k ≤ d)
    {R M : ℝ} (hM1 : 1 ≤ M) (hRM : M ≤ R) (s : ℝ) (i : Fin (2 * m)) :
    1 ≤ ‖Matrix.toEuclideanLin (ce2Matrix d m k R M s) (fullDiffVec (2 * m) i)‖ := by
  by_cases hi0 : i.1 = 0
  · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [heq, ce2Matrix_dist0 hk2 hkm2 hkd]; simp
  · exact hM1.trans (ce2Matrix_dist_ge_M hk2 hkm2 hkd (by linarith) hRM s i hi0)

end ParametricMatrix

/-! ### Section 3: Main Large-`ε` Disproof of Theorem 1.1 (`main.tex:150-155,285`) -/

section LargeEpsMain

/-- Helper 1 for `ce2Matrix_alg_prob_le`: Fubini conditioning on the second half + KL column shift
+ col-(0,1) swap symmetry gives `Pr[Bad_joint] ≤ 3 / 5`. -/
private theorem ce2Matrix_prob_bad_joint_le {d m k : ℕ} (hk2 : 2 ≤ k) (hkm2 : k + 2 ≤ m)
    (hkd : k ≤ d) {σ M : ℝ} (hσ : 0 < σ) (h1_le : (1 : ℝ) ≤ (3 / 100 : ℝ) * σ ^ 2)
    (B₀ : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    let hkm : k ≤ min d m := by omega
    let P : Measure (Fin d × Fin (2 * m + 1) → ℝ) :=
      Measure.pi fun _ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
    let C : (Fin d × Fin (2 * m + 1) → ℝ) → Matrix (Fin d) (Fin (2 * m + 1)) ℝ :=
      fun w ↦ Matrix.of fun i j ↦ w (i, j)
    P.real {w |
      ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
          (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ ≤ σ / 10 ∧
      ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
          (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
            Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨0, by omega⟩))‖ ≤
      ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
          (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
            Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨1, by omega⟩))‖} ≤
      3 / 5 := by
  intro hkm P C
  have hm_ge : 2 ≤ m := by omega
  have hk1 : 1 ≤ k := by omega
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change σ ^ 2 = 0 at this
    nlinarith
  have hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 v) P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let Bad_joint : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ) :=
    {q | ‖Matrix.toEuclideanLin q.1 (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ ≤ σ / 10 ∧
        ‖Matrix.toEuclideanLin q.1 (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
            Matrix.toEuclideanLin q.2 (diffVec m ⟨0, by omega⟩))‖ ≤
        ‖Matrix.toEuclideanLin q.1 (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
            Matrix.toEuclideanLin q.2 (diffVec m ⟨1, by omega⟩))‖}
  have hm_Bad_joint : MeasurableSet Bad_joint := by
    have hm_q1 : ∀ (i r : Fin d),
        Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
          q.1 i r) := fun i r ↦
      (measurable_pi_apply r).comp ((measurable_pi_apply i).comp
        (measurable_fst : Measurable fun q : Matrix (Fin d) (Fin d) ℝ ×
          Matrix (Fin d) (Fin (m + 1)) ℝ ↦ (q.1 : Fin d → Fin d → ℝ)))
    have hm_q2 : ∀ (r : Fin d) (c : Fin (m + 1)),
        Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
          q.2 r c) := fun r c ↦
      (measurable_pi_apply c).comp ((measurable_pi_apply r).comp
        (measurable_snd : Measurable fun q : Matrix (Fin d) (Fin d) ℝ ×
          Matrix (Fin d) (Fin (m + 1)) ℝ ↦ (q.2 : Fin d → Fin (m + 1) → ℝ)))
    have hm_const_mul : ∀ u0 : EuclideanSpace ℝ (Fin d),
        Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
          Matrix.toEuclideanLin q.1 u0) := fun u0 ↦ by
      refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
      have hsum : (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
          (Matrix.toEuclideanLin q.1 u0).ofLp i) =
          fun q ↦ ∑ r : Fin d, q.1 i r * u0.ofLp r := by
        ext q; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      change Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
        (Matrix.toEuclideanLin q.1 u0).ofLp i)
      rw [hsum]
      exact Finset.measurable_sum Finset.univ fun r _ ↦ (hm_q1 i r).mul measurable_const
    have hm_add_mul : ∀ (u0 : EuclideanSpace ℝ (Fin d)) (j : Fin m),
        Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
          Matrix.toEuclideanLin q.1 (u0 + Matrix.toEuclideanLin q.2 (diffVec m j))) := fun u0 j ↦
      by
      refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
      have hsum : (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
          (Matrix.toEuclideanLin q.1 (u0 + Matrix.toEuclideanLin q.2 (diffVec m j))).ofLp i) =
          fun q ↦ ∑ r : Fin d, q.1 i r *
            (u0.ofLp r + (q.2 r ⟨j.1, by omega⟩ - q.2 r ⟨m, by omega⟩)) := by
        ext q
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          PiLp.add_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 2; exact toEuclideanLin_diffVec q.2 j r
      change Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
        (Matrix.toEuclideanLin q.1 (u0 + Matrix.toEuclideanLin q.2 (diffVec m j))).ofLp i)
      rw [hsum]
      exact Finset.measurable_sum Finset.univ fun r _ ↦
        (hm_q1 i r).mul (measurable_const.add
          ((hm_q2 r ⟨j.1, by omega⟩).sub (hm_q2 r ⟨m, by omega⟩)))
    exact (measurableSet_le (hm_const_mul _).norm measurable_const).inter
      (measurableSet_le (hm_add_mul _ _).norm (hm_add_mul _ _).norm)
  have hset_eq : {w : Fin d × Fin (2 * m + 1) → ℝ |
        ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
            (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ ≤ σ / 10 ∧
        ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
            (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
              Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨0, by omega⟩))‖ ≤
        ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
            (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
              Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨1, by omega⟩))‖} =
      {w | (topLeftProj (secondHalfData (B₀ + C w)) k hkm, firstHalf (C w)) ∈ Bad_joint} := by
    ext w
    simp only [Bad_joint, Set.mem_ofPred_eq, topLeftProj_eq, toEuclideanLin_orthProjMatrix,
      ContinuousLinearMap.coe_coe]
  rw [hset_eq]
  refine prob_firstHalf_topLeftProj_le_of_fixed_subspace hk1 hkm hσ B₀ hC hm_Bad_joint
    (by norm_num) ?_
  intro U hdimU
  let μ₁ := Measure.pi fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 v
  by_cases hU_good : ‖U.starProjection (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ ≤
      σ / 10
  · let u0 := U.starProjection (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
    let u1 := U.starProjection (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))
    let sh1 : Fin d × Fin (m + 1) → ℝ := fun p ↦
      if p.2.1 = 0 then u0.ofLp p.1
      else if p.2.1 = 1 then u1.ofLp p.1
      else 0
    let S_unshifted : Set (Fin d × Fin (m + 1) → ℝ) :=
      {f | ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c))
          (diffVec m ⟨0, by omega⟩))‖ ≤
        ‖U.starProjection (Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c))
          (diffVec m ⟨1, by omega⟩))‖}
    have hm_Su : MeasurableSet S_unshifted := by
      have hm_z : ∀ j : Fin m, Measurable (fun f : Fin d × Fin (m + 1) → ℝ ↦
          Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c)) (diffVec m j)) := fun j ↦ by
        refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
        have hcoord : (fun f : Fin d × Fin (m + 1) → ℝ ↦
            (Matrix.toEuclideanLin (Matrix.of fun r c ↦ f (r, c)) (diffVec m j)).ofLp i) =
            fun f ↦ f (i, ⟨j.1, by omega⟩) - f (i, ⟨m, by omega⟩) := funext fun f ↦
          toEuclideanLin_diffVec (Matrix.of fun r c ↦ f (r, c)) j i
        change Measurable (fun f : Fin d × Fin (m + 1) → ℝ ↦
          (Matrix.toEuclideanLin (Matrix.of fun r c ↦ f (r, c)) (diffVec m j)).ofLp i)
        rw [hcoord]
        exact (measurable_pi_apply ((i, ⟨j.1, by omega⟩) : Fin d × Fin (m + 1))).sub
          (measurable_pi_apply ((i, ⟨m, by omega⟩) : Fin d × Fin (m + 1)))
      exact measurableSet_le (U.starProjection.continuous.measurable.comp (hm_z _)).norm
        (U.starProjection.continuous.measurable.comp (hm_z _)).norm
    have hset_sub : {f : Fin d × Fin (m + 1) → ℝ |
        (orthProjMatrix U, Matrix.of fun i c ↦ f (i, c)) ∈ Bad_joint} ⊆
        {f | (fun p ↦ f p + sh1 p) ∈ S_unshifted} := by
      intro f hf
      have h2 := hf.2
      simp only [toEuclideanLin_orthProjMatrix, ContinuousLinearMap.coe_coe] at h2
      simp only [Set.mem_ofPred_eq, S_unshifted]
      have h0_eq : U.starProjection (Matrix.toEuclideanLin
            (Matrix.of fun i c ↦ f (i, c) + sh1 (i, c)) (diffVec m ⟨0, by omega⟩)) =
          U.starProjection (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
            Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c)) (diffVec m ⟨0, by omega⟩)) := by
        have hvec : Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c) + sh1 (i, c))
              (diffVec m ⟨0, by omega⟩) =
            u0 + Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c))
              (diffVec m ⟨0, by omega⟩) := by
          ext i
          rw [toEuclideanLin_diffVec, PiLp.add_apply, toEuclideanLin_diffVec]
          simp only [Matrix.of_apply, sh1, ↓reduceIte, show m ≠ 0 by omega, show m ≠ 1 by omega]
          ring
        rw [hvec, map_add, map_add,
          Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _)]
      have h1_eq : U.starProjection (Matrix.toEuclideanLin
            (Matrix.of fun i c ↦ f (i, c) + sh1 (i, c)) (diffVec m ⟨1, by omega⟩)) =
          U.starProjection (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
            Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c)) (diffVec m ⟨1, by omega⟩)) := by
        have hvec : Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c) + sh1 (i, c))
              (diffVec m ⟨1, by omega⟩) =
            u1 + Matrix.toEuclideanLin (Matrix.of fun i c ↦ f (i, c))
              (diffVec m ⟨1, by omega⟩) := by
          ext i
          rw [toEuclideanLin_diffVec, PiLp.add_apply, toEuclideanLin_diffVec]
          simp only [Matrix.of_apply, sh1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
            show m ≠ 0 by omega, show m ≠ 1 by omega]
          ring
        rw [hvec, map_add, map_add,
          Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _)]
      rw [h0_eq, h1_eq]; exact h2
    have hsum_sh1 : ∑ p : Fin d × Fin (m + 1), sh1 p ^ 2 = ‖u0‖ ^ 2 + ‖u1‖ ^ 2 := by
      rw [Fintype.sum_prod_type_right]
      have hc : m + 1 = 2 + (m - 1) := by omega
      trans ∑ c : Fin (2 + (m - 1)), ∑ i : Fin d, sh1 (i, ⟨c.1, by omega⟩) ^ 2
      · exact Fintype.sum_equiv (finCongr hc) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add, Fin.sum_univ_two]
        have htail : ∑ c : Fin (m - 1), ∑ i : Fin d,
            sh1 (i, ⟨(Fin.natAdd 2 c).1, by omega⟩) ^ 2 = 0 :=
          Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun i _ ↦ by
            have h0 : (Fin.natAdd 2 c).1 ≠ 0 := by rw [Fin.val_natAdd]; omega
            have h1 : (Fin.natAdd 2 c).1 ≠ 1 := by rw [Fin.val_natAdd]; omega
            simp only [sh1, h0, h1, ↓reduceIte, zero_pow two_ne_zero]
        rw [htail, add_zero]
        have hv0 : (Fin.castAdd (m - 1) (0 : Fin 2)).1 = 0 := by simp [Fin.val_castAdd]
        have hv1 : (Fin.castAdd (m - 1) (1 : Fin 2)).1 = 1 := by simp [Fin.val_castAdd]
        have hc0 : ∑ i : Fin d,
            sh1 (i, ⟨(Fin.castAdd (m - 1) 0).1, by rw [hv0]; omega⟩) ^ 2 = ‖u0‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ by
            simp only [sh1, hv0, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        have hc1 : ∑ i : Fin d,
            sh1 (i, ⟨(Fin.castAdd (m - 1) 1).1, by rw [hv1]; omega⟩) ^ 2 = ‖u1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ by
            simp only [sh1, hv1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        rw [hc0, hc1]
    have hu0_le : ‖u0‖ ≤ 1 := by
      refine (Submodule.norm_starProjection_apply_le U _).trans_eq ?_; simp
    have hpin := (abs_le.mp (measureReal_pi_shift_sub_le sh1 hv hm_Su)).2
    have hhalf : μ₁.real S_unshifted = 1 / 2 := prob_proj_diff_le_eq_half hm_ge hk1 hσ U hdimU
    have hsqrt : √((∑ p : Fin d × Fin (m + 1), sh1 p ^ 2) / (4 * (v : ℝ))) ≤ 1 / 10 := by
      rw [hsum_sh1]
      have hsq : (‖u0‖ ^ 2 + ‖u1‖ ^ 2) / (4 * (v : ℝ)) ≤ (1 / 10 : ℝ) ^ 2 := by
        have hv_eq : (v : ℝ) = σ ^ 2 := rfl
        rw [hv_eq, div_le_iff₀ (by positivity : 0 < 4 * σ ^ 2)]
        have hu0_sq : ‖u0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u0]
        have hu1_sq : ‖u1‖ ^ 2 ≤ (σ / 10) ^ 2 := by nlinarith [norm_nonneg u1]
        nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
    have hμ₁_ne : μ₁ {f | (fun p ↦ f p + sh1 p) ∈ S_unshifted} ≠ ⊤ := by
      dsimp only [μ₁]; exact measure_ne_top _ _
    exact (measureReal_mono hset_sub hμ₁_ne).trans (by linarith)
  · have hempty : {f : Fin d × Fin (m + 1) → ℝ |
        (orthProjMatrix U, Matrix.of fun i c ↦ f (i, c)) ∈ Bad_joint} = ∅ := by
      ext f
      simp only [Bad_joint, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        toEuclideanLin_orthProjMatrix, ContinuousLinearMap.coe_coe]
      intro h; exact absurd h hU_good
    rw [hempty, measureReal_empty]; norm_num

/-- Helper 2 for `ce2Matrix_alg_prob_le`: row-permutation symmetry on `{i | i = 1 ∨ k ≤ i}` bounds
the large-projection tail of `e_1` under `U(B₀^{(2)} + C^{(2)})` by `1 / 10`. -/
private theorem ce2Matrix_prob_proj_le {d m k : ℕ} (hk2 : 2 ≤ k) (hkm2 : k + 2 ≤ m)
    (hkd : k ≤ d) {σ M R : ℝ} (hσ : 0 < σ) (hM_pos : 0 < M)
    (hproj_num : (k : ℝ) ≤ (1 / 10 : ℝ) * ((σ / (10 * M)) ^ 2 * ((d - k : ℕ) : ℝ))) :
    let hkm : k ≤ min d m := by omega
    let B₀ := ce2Matrix d m k R M 0
    let P : Measure (Fin d × Fin (2 * m + 1) → ℝ) :=
      Measure.pi fun _ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
    let C : (Fin d × Fin (2 * m + 1) → ℝ) → Matrix (Fin d) (Fin (2 * m + 1)) ℝ :=
      fun w ↦ Matrix.of fun i j ↦ w (i, j)
    P.real {w | (σ / (10 * M)) ^ 2 ≤
      ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
        (EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ ^ 2} ≤
      1 / 10 := by
  intro hkm B₀ P C
  have hk1 : 1 ≤ k := by omega
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 v) P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  let I : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.1 = 1 ∨ k ≤ i.1
  have hi1_mem : (⟨1, by omega⟩ : Fin d) ∈ I := by simp [I]
  have hI_ne : I.Nonempty := ⟨⟨1, by omega⟩, hi1_mem⟩
  have hB0_I : ∀ i ∈ I, ∀ j : Fin m, secondHalfData B₀ i j = 0 := by
    intro i hi j
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [secondHalfData_apply]
    simp only [B₀, ce2Matrix, Matrix.of_apply]
    have h1 : j.1 + m ≠ 2 * m := by omega
    have h2 : j.1 + m ≠ 0 := by omega
    have h3 : j.1 + m ≠ 1 := by omega
    have h4 : j.1 + m ≠ 2 := by omega
    have h5 : ¬ j.1 + m ≤ k := by omega
    have h6 : ¬ j.1 + m < m := by omega
    have hi0 : i.1 ≠ 0 := by rcases hi with h | h <;> omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
    by_cases hjm : j.1 + m = m
    · simp only [hjm, hi0, ↓reduceIte, mul_zero, ite_self]
    · simp only [hjm, ↓reduceIte]
      by_cases hjm1 : j.1 + m = m + 1
      · simp only [hjm1, hi0, ↓reduceIte]
      · simp only [hjm1, ↓reduceIte]
        by_cases hjk : j.1 + m < m + k
        · have hne : i.1 + m ≠ j.1 + m := by rcases hi with h | h <;> omega
          simp only [hjk, hne, ↓reduceIte]
        · simp only [hjk, ↓reduceIte]
  have hI_card : d - k ≤ I.card := by
    have hsub_I : Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1) ⊆ I := fun i hi ↦ by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact Or.inr hi
    have hcard_ge : (Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1)).card = d - k := by
      have hbij : (Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1)).card =
          (Finset.univ : Finset (Fin (d - k))).card := by
        refine Finset.card_bij (fun i hi ↦ ⟨i.1 - k, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hval := congrArg Fin.val hab; dsimp only at hval
          exact Fin.ext (by omega)
        · intro b _
          refine ⟨⟨k + b.1, by omega⟩, by simp, Fin.ext (by dsimp only; omega)⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [← hcard_ge]; exact Finset.card_le_card hsub_I
  let S₂ : Set (Fin d × Fin m → ℝ) :=
    {f | (σ / (10 * M)) ^ 2 ≤ ‖(topLeftSingularSubspace
        (secondHalfData B₀ + Matrix.of fun i j ↦ f (i, j)) k hkm).starProjection
      (EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ ^ 2}
  let μ₂ := Measure.pi fun _ : Fin d × Fin m ↦ gaussianReal 0 v
  let T₂ := toMeasurable μ₂ S₂
  have hmT₂ : MeasurableSet T₂ := measurableSet_toMeasurable μ₂ S₂
  have hpre : {w | (σ / (10 * M)) ^ 2 ≤
        ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
          (EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ ^ 2} =
      (fun w (p : Fin d × Fin m) ↦ secondHalfData (C w) p.1 p.2) ⁻¹' S₂ := by
    ext w; simp only [S₂, Set.mem_preimage, Set.mem_ofPred_eq]
    have heq : secondHalfData (B₀ + C w) =
        secondHalfData B₀ + Matrix.of fun i j ↦ secondHalfData (C w) i j := by
      ext i j; simp [secondHalfData_apply]
    rw [heq]
  have hP_le : P.real {w | (σ / (10 * M)) ^ 2 ≤
        ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
          (EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ ^ 2} ≤ μ₂.real S₂ := by
    calc P.real _
        ≤ P.real ((fun w (p : Fin d × Fin m) ↦ secondHalfData (C w) p.1 p.2) ⁻¹' T₂) :=
          measureReal_mono (hpre ▸ Set.preimage_mono (subset_toMeasurable μ₂ S₂))
      _ = μ₂.real T₂ := by
          rw [Measure.real_def, Measure.real_def,
            ← Measure.map_apply_of_aemeasurable (hasLaw_secondHalfData hC).aemeasurable hmT₂,
            (hasLaw_secondHalfData hC).map_eq]
      _ = μ₂.real S₂ := by rw [Measure.real_def, Measure.real_def, measure_toMeasurable S₂]
  refine hP_le.trans ?_
  have hsym := prob_proj_single_ge_le_of_row_symm hk1 hkm hσ (secondHalfData B₀) I hI_ne
    hB0_I hi1_mem (by positivity : 0 < (σ / (10 * M)) ^ 2)
  refine hsym.trans ?_
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
  rw [div_le_iff₀ (mul_pos (by positivity) hI_pos)]
  have hI_real : ((d - k : ℕ) : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI_card
  have hnn : 0 ≤ (1 / 10 : ℝ) * (σ / (10 * M)) ^ 2 := by positivity
  nlinarith

/-- Abstract probabilistic upper bound for the `ce2Matrix` family (avoiding any concrete numeral
reduction on `Fin d` or `Fin m`): under all parameter relations, Algorithm 1's `(1 + ε)`-ANN
success probability is at most `3 / 5 + 1 / 10 + 1 / 25`. -/
private theorem ce2Matrix_alg_prob_le {d m k : ℕ} (hk2 : 2 ≤ k) (hkm2 : k + 2 ≤ m) (hkd : k ≤ d)
    {ε σ s R : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hRM : ε + 2 ≤ R)
    (h1_le : (1 : ℝ) ≤ (3 / 100 : ℝ) * σ ^ 2)
    (hshift_num : (4 * s) ^ 2 ≤ (1 / 25 : ℝ) ^ 2 * (4 * σ ^ 2))
    (hproj_num : (k : ℝ) ≤ (1 / 10 : ℝ) * ((σ / (10 * (ε + 2))) ^ 2 * ((d - k : ℕ) : ℝ))) :
    let M : ℝ := ε + 2
    let B := ce2Matrix d m k R M s
    let P : Measure (Fin d × Fin (2 * m + 1) → ℝ) :=
      Measure.pi fun _ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
    let C : (Fin d × Fin (2 * m + 1) → ℝ) → Matrix (Fin d) (Fin (2 * m + 1)) ℝ :=
      fun w ↦ Matrix.of fun i j ↦ w (i, j)
    P.real {w | ∀ i : Fin (2 * m),
      ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m)
        (svdNNS (B + C w) k (by omega) (by omega)))‖ ≤
        (1 + ε) * ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) i)‖} ≤
      3 / 5 + 1 / 10 + 1 / 25 := by
  intro M B P C
  have hm_ge : 2 ≤ m := by omega
  have hk1 : 1 ≤ k := by omega
  have hkm : k ≤ min d m := by omega
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change σ ^ 2 = 0 at this
    nlinarith
  let B₀ := ce2Matrix d m k R M 0
  let Ω := Fin d × Fin (2 * m + 1) → ℝ
  have hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 v) P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hdist0 := ce2Matrix_dist0 hk2 hkm2 hkd R M s
  have hdist1 := ce2Matrix_dist1 hk2 hkm2 hkd R M s
  have hsucc_imp : ∀ w : Ω,
      (∀ i : Fin (2 * m),
        ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) (svdNNS (B + C w) k hkm (by omega)))‖ ≤
          (1 + ε) * ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) i)‖) →
      ‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
          (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
            Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨0, by omega⟩))‖ ≤
      ‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
          (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
            Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨1, by omega⟩))‖ := by
    intro w hgood
    set j_star := svdNNS (B + C w) k hkm (by omega)
    have hj0 : j_star = ⟨0, by omega⟩ := by
      by_contra hne
      have hne0 : j_star.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hlb := ce2Matrix_dist_ge_M hk2 hkm2 hkd hM_pos hRM s j_star hne0
      have hub := hgood ⟨0, by omega⟩
      have hdist0_norm : ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) ⟨0, by omega⟩)‖ = 1 := by
        rw [show B = ce2Matrix d m k R M s from rfl, hdist0]; simp
      rw [hdist0_norm, mul_one] at hub
      dsimp only [M] at hlb
      linarith
    have hmin : svdProjectedNormSq (B + C w) k hkm j_star ≤
        svdProjectedNormSq (B + C w) k hkm ⟨1, by omega⟩ :=
      svdProjectedNormSq_svdNNS_le (B + C w) k hkm (by omega) ⟨1, by omega⟩
    rw [hj0, svdProjectedNormSq_of_lt _ _ _ (by dsimp only; omega),
      svdProjectedNormSq_of_lt _ _ _ (by dsimp only; omega)] at hmin
    have h0_eq : Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m ⟨0, by omega⟩) =
        EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
          Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨0, by omega⟩) := by
      rw [firstHalf_add, map_add, LinearMap.add_apply, toEuclideanLin_firstHalf_diffVec, hdist0]
    have h1_eq : Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m ⟨1, by omega⟩) =
        M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
          Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨1, by omega⟩) := by
      rw [firstHalf_add, map_add, LinearMap.add_apply, toEuclideanLin_firstHalf_diffVec, hdist1]
    rw [h0_eq, h1_eq] at hmin
    nlinarith [norm_nonneg ((topLeftSingularSubspace (secondHalfData (B + C w)) k
        hkm).starProjection (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
          Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨0, by omega⟩))),
      norm_nonneg ((topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
        (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
          Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨1, by omega⟩)))]
  let E_meas : Set Ω :=
    {w | ‖Matrix.toEuclideanLin (topLeftProjMeas k hkm (secondHalfData (B₀ + C w)))
          (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
            Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨0, by omega⟩))‖ ≤
        ‖Matrix.toEuclideanLin (topLeftProjMeas k hkm (secondHalfData (B₀ + C w)))
          (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
            Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨1, by omega⟩))‖}
  have hm_proj_vec : ∀ (u0 : EuclideanSpace ℝ (Fin d)) (j : Fin m),
      Measurable (fun w : Ω ↦
        Matrix.toEuclideanLin (topLeftProjMeas k hkm (secondHalfData (B₀ + C w)))
          (u0 + Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))) := by
    intro u0 j
    have hm_A2 : Measurable (fun w : Ω ↦ secondHalfData (B₀ + C w)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun c ↦ by
        have hfun : (fun w : Ω ↦ secondHalfData (B₀ + C w) i c) =
            fun w ↦ B₀ i ⟨c.1 + m, by omega⟩ + w (i, ⟨c.1 + m, by omega⟩) :=
          funext fun w ↦ by rw [secondHalfData_apply]; rfl
        rw [hfun]
        exact measurable_const.add
          (measurable_pi_apply ((i, ⟨c.1 + m, by omega⟩) : Fin d × Fin (2 * m + 1)))
    have hm_z : Measurable (fun w : Ω ↦
        u0 + Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j)) := by
      refine measurable_const.add
        ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_))
      have hcoord : (fun w : Ω ↦ (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j)).ofLp i) =
          fun w ↦ w (i, ⟨j.1, by omega⟩) - w (i, ⟨2 * m, by omega⟩) := funext fun w ↦ by
        rw [toEuclideanLin_firstHalf_diffVec_apply]; rfl
      change Measurable (fun w : Ω ↦
        (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j)).ofLp i)
      rw [hcoord]
      exact (measurable_pi_apply ((i, ⟨j.1, by omega⟩) : Fin d × Fin (2 * m + 1))).sub
        (measurable_pi_apply ((i, ⟨2 * m, by omega⟩) : Fin d × Fin (2 * m + 1)))
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    have hsum : (fun w : Ω ↦
        (Matrix.toEuclideanLin (topLeftProjMeas k hkm (secondHalfData (B₀ + C w)))
          (u0 + Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))).ofLp i) =
        fun w ↦ ∑ r : Fin d,
          topLeftProjMeas k hkm (secondHalfData (B₀ + C w)) i r *
            (u0 + Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j)).ofLp r := by
      ext w; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    change Measurable (fun w : Ω ↦
      (Matrix.toEuclideanLin (topLeftProjMeas k hkm (secondHalfData (B₀ + C w)))
        (u0 + Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))).ofLp i)
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp
        ((measurable_topLeftProjMeas hkm).comp hm_A2))).mul
      ((measurable_pi_apply r).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hm_z))
  have hm_E : MeasurableSet E_meas :=
    measurableSet_le (hm_proj_vec _ _).norm (hm_proj_vec _ _).norm
  let shift : Fin d × Fin (2 * m + 1) → ℝ := fun p ↦ B p.1 p.2 - B₀ p.1 p.2
  have hshift_only : ∀ p : Fin d × Fin (2 * m + 1),
      shift p = if p = (⟨1, by omega⟩, ⟨m, by omega⟩) then 4 * s else 0 := fun ⟨i, j⟩ ↦ by
    simp only [shift, B, B₀, ce2Matrix, Matrix.of_apply]
    by_cases hj : j.1 = m
    · simp only [hj]
      have h1 : m ≠ 2 * m := by omega
      have h2 : m ≠ 0 := by omega
      have h3 : m ≠ 1 := by omega
      have h4 : m ≠ 2 := by omega
      have h5 : ¬ m ≤ k := by omega
      have h6 : ¬ m < m := by omega
      simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
      by_cases hi1 : i.1 = 1
      · have hp : (i, j) = (⟨1, by omega⟩, ⟨m, by omega⟩) := Prod.ext (Fin.ext hi1) (Fin.ext hj)
        simp only [hp, hi1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; ring
      · have hp : (i, j) ≠ (⟨1, by omega⟩, ⟨m, by omega⟩) :=
          fun h ↦ hi1 (congrArg (fun q ↦ q.1.1) h)
        simp only [hp, hi1, ↓reduceIte, sub_self]
    · have hp : (i, j) ≠ (⟨1, by omega⟩, ⟨m, by omega⟩) :=
        fun h ↦ hj (congrArg (fun q ↦ q.2.1) h)
      simp only [hp, hj, ↓reduceIte, sub_self]
  have hshift_eq : ∀ w : Ω,
      secondHalfData (B + C w) = secondHalfData (B₀ + C (fun p ↦ w p + shift p)) ∧
      firstHalf (C w) = firstHalf (C (fun p ↦ w p + shift p)) := fun w ↦ by
    constructor
    · ext i j
      rw [secondHalfData_apply, secondHalfData_apply, Matrix.add_apply, Matrix.add_apply]
      change B i ⟨j.1 + m, by omega⟩ + w (i, ⟨j.1 + m, by omega⟩) =
        B₀ i ⟨j.1 + m, by omega⟩ + (w (i, ⟨j.1 + m, by omega⟩) +
          (B i ⟨j.1 + m, by omega⟩ - B₀ i ⟨j.1 + m, by omega⟩))
      ring
    · ext i j
      rw [firstHalf_apply, firstHalf_apply]
      by_cases hj : j.1 < m
      · simp only [hj, ↓reduceDIte, C, Matrix.of_apply, hshift_only]
        have hne : (i, (⟨j.1, by omega⟩ : Fin (2 * m + 1))) ≠ (⟨1, by omega⟩, ⟨m, by omega⟩) :=
          fun h ↦ by have := congrArg (fun p ↦ p.2.1) h; dsimp only at this; omega
        simp [hne]
      · simp only [hj, ↓reduceDIte, C, Matrix.of_apply, hshift_only]
        have hne : (i, (⟨2 * m, by omega⟩ : Fin (2 * m + 1))) ≠ (⟨1, by omega⟩, ⟨m, by omega⟩) :=
          fun h ↦ by have := congrArg (fun p ↦ p.2.1) h; dsimp only at this; omega
        simp [hne]
  let N_B : Set Ω := {w | ¬ kthSingVal (secondHalfData (B + C w)) (k + 1) <
    kthSingVal (secondHalfData (B + C w)) k}
  have hNB_zero : P N_B = 0 := by
    let S_bad : Set (Fin d × Fin m → ℝ) :=
      {f | ¬ kthSingVal (secondHalfData B + Matrix.of fun i j ↦ f (i, j)) (k + 1) <
        kthSingVal (secondHalfData B + Matrix.of fun i j ↦ f (i, j)) k}
    have hm_S : MeasurableSet S_bad := by
      have hcont : Continuous (fun f : Fin d × Fin m → ℝ ↦
          secondHalfData B + Matrix.of fun i j ↦ f (i, j)) :=
        continuous_const.add
          (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j))
      exact ((isOpen_kthSingVal_gap d m k).preimage hcont).measurableSet.compl
    have hpre : N_B = (fun w (p : Fin d × Fin m) ↦ secondHalfData (C w) p.1 p.2) ⁻¹' S_bad := by
      ext w; simp only [N_B, S_bad, Set.mem_preimage, Set.mem_ofPred_eq]
      have heq : secondHalfData (B + C w) =
          secondHalfData B + Matrix.of fun i j ↦ secondHalfData (C w) i j := by
        ext i j; simp [secondHalfData_apply]
      rw [heq]
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hasLaw_secondHalfData hC).aemeasurable hm_S,
      (hasLaw_secondHalfData hC).map_eq]
    exact ae_kthSingVal_lt hk1 hkm (secondHalfData B) hv
  have hmem_E : ∀ w' : Ω, w' ∈ E_meas ↔
      ‖Matrix.toEuclideanLin (topLeftProjMeas k hkm (secondHalfData (B₀ + C w')))
        (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
          Matrix.toEuclideanLin (firstHalf (C w')) (diffVec m ⟨0, by omega⟩))‖ ≤
      ‖Matrix.toEuclideanLin (topLeftProjMeas k hkm (secondHalfData (B₀ + C w')))
        (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
          Matrix.toEuclideanLin (firstHalf (C w')) (diffVec m ⟨1, by omega⟩))‖ :=
    fun _ ↦ Iff.rfl
  have hsub_E :
      {w | ∀ i : Fin (2 * m),
        ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) (svdNNS (B + C w) k hkm (by omega)))‖ ≤
          (1 + ε) * ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) i)‖} ⊆
      {w | (fun p ↦ w p + shift p) ∈ E_meas} ∪ N_B := by
    intro w hw
    by_cases hgap : w ∈ N_B
    · exact Or.inr hgap
    · left
      have hlt : kthSingVal (secondHalfData (B + C w)) (k + 1) <
          kthSingVal (secondHalfData (B + C w)) k := by
        by_contra h; exact hgap h
      change (fun p ↦ w p + shift p) ∈ E_meas
      rw [hmem_E, ← (hshift_eq w).1, ← (hshift_eq w).2, topLeftProjMeas_of_lt hkm hlt,
        topLeftProj_eq, toEuclideanLin_orthProjMatrix]
      exact hsucc_imp w hw
  have hshift_bd : P.real {w | (fun p ↦ w p + shift p) ∈ E_meas} ≤ P.real E_meas + 1 / 25 := by
    have hpin := (abs_le.mp (measureReal_pi_shift_sub_le shift hv hm_E)).2
    have hsum : ∑ p : Fin d × Fin (2 * m + 1), shift p ^ 2 = (4 * s) ^ 2 := by
      rw [Finset.sum_eq_single ((⟨1, by omega⟩, ⟨m, by omega⟩) : Fin d × Fin (2 * m + 1))]
      · simp [hshift_only]
      · intro p _ hp; simp [hshift_only, hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hpin
    have hsqrt : √((4 * s) ^ 2 / (4 * (v : ℝ))) ≤ 1 / 25 := by
      have hsq : (4 * s) ^ 2 / (4 * (v : ℝ)) ≤ (1 / 25 : ℝ) ^ 2 := by
        have hv_eq : (v : ℝ) = σ ^ 2 := rfl
        rw [hv_eq, div_le_iff₀ (by positivity : 0 < 4 * σ ^ 2)]
        exact hshift_num
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
    linarith
  let N_B0 : Set Ω := {w | ¬ kthSingVal (secondHalfData (B₀ + C w)) (k + 1) <
    kthSingVal (secondHalfData (B₀ + C w)) k}
  have hNB0_zero : P N_B0 = 0 := by
    let S_bad : Set (Fin d × Fin m → ℝ) :=
      {f | ¬ kthSingVal (secondHalfData B₀ + Matrix.of fun i j ↦ f (i, j)) (k + 1) <
        kthSingVal (secondHalfData B₀ + Matrix.of fun i j ↦ f (i, j)) k}
    have hm_S : MeasurableSet S_bad := by
      have hcont : Continuous (fun f : Fin d × Fin m → ℝ ↦
          secondHalfData B₀ + Matrix.of fun i j ↦ f (i, j)) :=
        continuous_const.add
          (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j))
      exact ((isOpen_kthSingVal_gap d m k).preimage hcont).measurableSet.compl
    have hpre : N_B0 = (fun w (p : Fin d × Fin m) ↦ secondHalfData (C w) p.1 p.2) ⁻¹' S_bad := by
      ext w; simp only [N_B0, S_bad, Set.mem_preimage, Set.mem_ofPred_eq]
      have heq : secondHalfData (B₀ + C w) =
          secondHalfData B₀ + Matrix.of fun i j ↦ secondHalfData (C w) i j := by
        ext i j; simp [secondHalfData_apply]
      rw [heq]
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hasLaw_secondHalfData hC).aemeasurable hm_S,
      (hasLaw_secondHalfData hC).map_eq]
    exact ae_kthSingVal_lt hk1 hkm (secondHalfData B₀) hv
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  let E_joint : Set Ω :=
    {w | ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
            (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ ≤ σ / 10 ∧
        ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
            (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
              Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨0, by omega⟩))‖ ≤
        ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
            (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
              Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m ⟨1, by omega⟩))‖}
  have hP_joint : P.real E_joint ≤ 3 / 5 :=
    ce2Matrix_prob_bad_joint_le hk2 hkm2 hkd hσ h1_le B₀
  let E_proj : Set Ω :=
    {w | (σ / (10 * M)) ^ 2 ≤
      ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
        (EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ ^ 2}
  have hP_proj : P.real E_proj ≤ 1 / 10 :=
    ce2Matrix_prob_proj_le hk2 hkm2 hkd hσ hM_pos hproj_num
  have hE0_sub : E_meas ⊆ E_joint ∪ (E_proj ∪ N_B0) := by
    intro w hw
    by_cases hgap : w ∈ N_B0
    · exact Or.inr (Or.inr hgap)
    · have hlt : kthSingVal (secondHalfData (B₀ + C w)) (k + 1) <
          kthSingVal (secondHalfData (B₀ + C w)) k := by
        by_contra h; exact hgap h
      rw [hmem_E, topLeftProjMeas_of_lt hkm hlt, topLeftProj_eq,
        toEuclideanLin_orthProjMatrix] at hw
      by_cases hsmall :
          ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
            (M • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ ≤ σ / 10
      · exact Or.inl ⟨hsmall, hw⟩
      · right; left
        push Not at hsmall
        change (σ / (10 * M)) ^ 2 ≤ _
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos] at hsmall
        have h1 : σ / (10 * M) <
            ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) k hkm).starProjection
              (EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        nlinarith [norm_nonneg ((topLeftSingularSubspace
            (secondHalfData (B₀ + C w)) k hkm).starProjection
            (EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))),
          show (0 : ℝ) ≤ σ / (10 * M) by positivity]
  have hNB_r : P.real N_B = 0 := by rw [Measure.real_def, hNB_zero, ENNReal.toReal_zero]
  have hNB0_r : P.real N_B0 = 0 := by rw [Measure.real_def, hNB0_zero, ENNReal.toReal_zero]
  have hPE0 : P.real E_meas ≤ 3 / 5 + 1 / 10 := by
    calc P.real E_meas
        ≤ P.real (E_joint ∪ (E_proj ∪ N_B0)) := measureReal_mono hE0_sub
      _ ≤ P.real E_joint + P.real (E_proj ∪ N_B0) := measureReal_union_le _ _
      _ ≤ P.real E_joint + (P.real E_proj + P.real N_B0) :=
          add_le_add le_rfl (measureReal_union_le _ _)
      _ ≤ 3 / 5 + 1 / 10 := by linarith
  calc P.real _
      ≤ P.real ({w | (fun p ↦ w p + shift p) ∈ E_meas} ∪ N_B) := measureReal_mono hsub_E
    _ ≤ P.real {w | (fun p ↦ w p + shift p) ∈ E_meas} + P.real N_B := measureReal_union_le _ _
    _ ≤ 3 / 5 + 1 / 10 + 1 / 25 := by linarith

/-- **Public Disproof of Unbounded-`ε` Theorem 1.1 (`main.tex:150-155,285`)**:
there exists a non-degenerate instance (`n = d = 2^90`, `m = 2^89`, `k = 63 ≥ ln n`,
`ε = 2^57 > 0`, `σ = 2^21 > 0`, both data halves of exact rank `63`, all columns in a
`63`-dimensional subspace `V`) satisfying every standing and local hypothesis of Theorem 1.1
verbatim (including the exact `240, 75, 36` threshold on `σ`), for which Algorithm 1 (`svdNNS`)
returns a `(1 + ε)`-approximate nearest neighbor with probability strictly less than `1 - 1 / n`
(in fact at most `74 / 100`). -/
theorem thm_main_large_eps_counterexample :
    ∃ (d m k : ℕ) (hm : 0 < m) (hkm : k ≤ min d m)
      (ε σ : ℝ)
      (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ),
      2 ≤ m ∧ d ≤ 2 * m ∧ 1 ≤ k ∧ 0 < ε ∧ 0 < σ ∧
      Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ) ∧
      Module.finrank ℝ V = k ∧
      (∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V) ∧
      (firstHalfData B).rank = k ∧
      (secondHalfData B).rank = k ∧
      (∀ j : Fin m,
        σ ≤ min
          (√(ε / 240) *
            min ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖
                ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
            ((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ))
          (min
            (ε * min (kthSingVal (firstHalfData B) k) (kthSingVal (secondHalfData B) k) /
              (75 * √((2 * m : ℕ) : ℝ)))
            (ε * min ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖
                     ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
              (36 * √(Real.log ((2 * m : ℕ) : ℝ)))))) ∧
      HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
        (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P ∧
      P.real {w | ∀ i : Fin (2 * m),
        ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) (svdNNS (B + C w) k hkm hm))‖ ≤
          (1 + ε) * ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) i)‖} <
        1 - 1 / ((2 * m : ℕ) : ℝ) := by
  let m : ℕ := 2 ^ 89
  let d : ℕ := 2 ^ 90
  let k : ℕ := 63
  have hm_ge : 2 ≤ m := by dsimp only [m]; norm_num
  have h2m_eq : 2 * m = d := by dsimp only [m, d]; norm_num
  have hd_le : d ≤ 2 * m := h2m_eq.ge
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hkm2 : k + 2 ≤ m := by dsimp only [k, m]; norm_num
  have hkd : k ≤ d := by dsimp only [k, d]; norm_num
  have hkm : k ≤ min d m := by dsimp only [k, d, m]; norm_num
  let ε : ℝ := (2 : ℝ) ^ (57 : ℕ)
  let σ : ℝ := (2 : ℝ) ^ (21 : ℕ)
  let s : ℝ := 38400
  let M : ℝ := ε + 2
  let R : ℝ := (2 : ℝ) ^ (80 : ℕ)
  have hε : (0 : ℝ) < ε := by positivity
  have hσ : (0 : ℝ) < σ := by positivity
  have hs_pos : (0 : ℝ) < s := by norm_num [s]
  have hR_pos : (0 : ℝ) < R := by positivity
  have hR_ge_M : M ≤ R := by dsimp only [M, ε, R]; norm_num
  have hR_ge_s : s ≤ R := by dsimp only [s, R]; norm_num
  have hM1 : (1 : ℝ) ≤ M := by dsimp only [M, ε]; norm_num
  let B := ce2Matrix d m k R M s
  let P : Measure (Fin d × Fin (2 * m + 1) → ℝ) :=
    Measure.pi fun _ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  let C : (Fin d × Fin (2 * m + 1) → ℝ) → Matrix (Fin d) (Fin (2 * m + 1)) ℝ :=
    fun w ↦ Matrix.of fun i j ↦ w (i, j)
  have hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hB1 := ce2Matrix_firstHalf_spec hk2 hkm2 hkd hR_pos M s
  have hB2 := ce2Matrix_secondHalf_spec hk2 hkm2 hkd hs_pos hR_ge_s M
  have hlogn_eq : Real.log ((2 * m : ℕ) : ℝ) = 90 * Real.log 2 := by
    have h : ((2 * m : ℕ) : ℝ) = (2 : ℝ) ^ (90 : ℕ) := by dsimp only [m]; norm_num
    rw [h, Real.log_pow]; norm_num
  have hlogn_le : Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ) := by
    rw [hlogn_eq]; dsimp only [k]; push_cast; linarith [Real.log_two_lt_d9]
  have hlogn_pos : 0 < Real.log ((2 * m : ℕ) : ℝ) := by
    rw [hlogn_eq]; linarith [Real.log_two_gt_d9]
  refine ⟨d, m, k, by omega, hkm, ε, σ, coordSubspace d k, B,
    Fin d × Fin (2 * m + 1) → ℝ, inferInstance, P, C,
    hm_ge, hd_le, hk1, hε, hσ, hlogn_le, finrank_coordSubspace hkd,
    ce2Matrix_cols_mem hk2 R M s, hB1.1, hB2.1, ?_, hC, ?_⟩
  · intro j
    have hmin_d : (1 : ℝ) ≤ min ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖
        ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ := by
      rw [toEuclideanLin_firstHalf_diffVec, toEuclideanLin_secondHalf_diffVec]
      exact le_min (ce2Matrix_dist_ge_1 hk2 hkm2 hkd hM1 hR_ge_M s _)
        (ce2Matrix_dist_ge_1 hk2 hkm2 hkd hM1 hR_ge_M s _)
    have hmin_s : s ≤ min (kthSingVal (firstHalfData B) k) (kthSingVal (secondHalfData B) k) :=
      le_min (hR_ge_s.trans hB1.2) hB2.2
    refine le_min ?_ (le_min ?_ ?_)
    · have hden_pos : 0 < ((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (by positivity) _
      refine le_trans ?_ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin_d (Real.sqrt_nonneg _)) hden_pos.le)
      rw [mul_one, le_div_iff₀ hden_pos]
      have hr4 : (((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) =
          (k : ℝ) * Real.log ((2 * m : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have h4 : (σ * ((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤
          (√(ε / 240)) ^ (4 : ℕ) := by
        rw [mul_pow, hr4]
        have hsq : (√(ε / 240)) ^ (4 : ℕ) = (ε / 240) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
        rw [hsq]
        have hkl : (k : ℝ) * Real.log ((2 * m : ℕ) : ℝ) ≤ 63 * 63 := by
          have hk_eq : (k : ℝ) = 63 := by dsimp only [k]; norm_num
          rw [hk_eq] at hlogn_le ⊢; linarith
        have hnum : σ ^ 4 * (63 * 63) ≤ (ε / 240) ^ 2 := by dsimp only [σ, ε]; norm_num
        calc σ ^ 4 * ((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ))
            ≤ σ ^ 4 * (63 * 63) := mul_le_mul_of_nonneg_left hkl (pow_nonneg hσ.le 4)
          _ ≤ (ε / 240) ^ 2 := hnum
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg _) h4
    · have hsqrtn : √((2 * m : ℕ) : ℝ) = (2 : ℝ) ^ (45 : ℕ) := by
        rw [show ((2 * m : ℕ) : ℝ) = ((2 : ℝ) ^ (45 : ℕ)) ^ 2 by dsimp only [m]; norm_num,
          Real.sqrt_sq (by positivity)]
      refine le_trans ?_ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin_s hε.le) (by positivity))
      rw [hsqrtn]; dsimp only [σ, ε, s]; norm_num
    · refine le_trans ?_ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin_d hε.le) (by positivity))
      rw [mul_one, le_div_iff₀ (by positivity : 0 < 36 * √(Real.log ((2 * m : ℕ) : ℝ)))]
      have hsq : √(Real.log ((2 * m : ℕ) : ℝ)) ≤ 8 := by
        refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8))
        have hk_eq : (k : ℝ) = 63 := by dsimp only [k]; norm_num
        rw [hk_eq] at hlogn_le; linarith
      have hnum : σ * (36 * 8) ≤ ε := by dsimp only [σ, ε]; norm_num
      calc σ * (36 * √(Real.log ((2 * m : ℕ) : ℝ)))
          ≤ σ * (36 * 8) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq (by norm_num)) hσ.le
        _ ≤ ε := hnum
  · have hprob : P.real {w | ∀ i : Fin (2 * m),
        ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) (svdNNS (B + C w) k hkm (by omega)))‖ ≤
          (1 + ε) * ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) i)‖} ≤
        3 / 5 + 1 / 10 + 1 / 25 :=
      ce2Matrix_alg_prob_le hk2 hkm2 hkd hε hσ hR_ge_M
        (by dsimp only [σ]; norm_num)
        (by dsimp only [s, σ]; norm_num)
        (by dsimp only [k, σ, ε, d]; norm_num)
    have hinv_small : 1 / ((2 * m : ℕ) : ℝ) < 1 / 10 := by dsimp only [m]; norm_num
    linarith

end LargeEpsMain

end Papers.arxiv_2604_03831
