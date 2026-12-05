module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.BrascampLiebHeat
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple Brascamp–Lieb Data Reduce to Geometric Data (§4.2)

Proves that every **simple** Brascamp–Lieb datum (`n = ∑ r_k u_k` and `dim V < ∑ u_k dim(B_k V)`
for every proper nontrivial subspace `V ⊆ ℝ^n`) admits a positive definite scaling matrix `A*`
minimizing the scale-invariant log-determinant functional
`Φ(A) = (∑ u_k log det(B_k A B_kᵀ)) - log det A`, hence reduces by `GL`-rescaling to a geometric
BL-datum (`B̃_k B̃_kᵀ = 1`, `∑ u_k B̃_kᵀ B̃_k = 1`) and has finite Brascamp–Lieb constant
`C_BL < ∞`.

## Main results

* `Papers.arxiv_2608_13972.lintegral_comp_mulVec_of_det_ne_zero`: Lebesgue change of variables
  under invertible `M : Matrix (Fin d) (Fin d) ℝ`.
* `Papers.arxiv_2608_13972.simple_bl_exists_geometric_scaling`: coercivity + criticality of `Φ`
  yields `A* > 0` with `(A*)⁻¹ = ∑ u_k B_kᵀ (B_k A* B_kᵀ)⁻¹ B_k`.
* `Papers.arxiv_2608_13972.simple_brascampLieb_finite`: every simple BL-datum has
  `brascampLiebConst B u < ⊤`.
-/

public section

namespace Papers.arxiv_2608_13972

open MeasureTheory Filter Topology Real Finset Matrix TauCeti
open scoped ENNReal NNReal

/-! ### Linear change of variables and matrix positive-definiteness helpers -/

section MatrixChangeOfVars

/-- Change of variables for Lebesgue `lintegral` under invertible `M : Matrix (Fin d) (Fin d) ℝ`. -/
theorem lintegral_comp_mulVec_of_det_ne_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) {g : (Fin d → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Fin d → ℝ, g (M *ᵥ x) = ENNReal.ofReal |M.det|⁻¹ * ∫⁻ y : Fin d → ℝ, g y := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap M.mulVecLin M⁻¹.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv M hunit, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul M hunit, Matrix.mulVecLin_one])
  have he_apply : ∀ x, e x = M *ᵥ x := fun _ => rfl
  have he_meas : Measurable (e : (Fin d → ℝ) → (Fin d → ℝ)) :=
    e.toLinearMap.continuous_of_finiteDimensional.measurable
  have hdet_symm : LinearMap.det (e.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = M.det⁻¹ := by
    change LinearMap.det M⁻¹.mulVecLin = M.det⁻¹
    rw [show M⁻¹.mulVecLin = Matrix.toLin' M⁻¹ from rfl, LinearMap.det_toLin',
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hmap : Measure.map (e : (Fin d → ℝ) → (Fin d → ℝ)) volume =
      ENNReal.ofReal |M.det|⁻¹ • (volume : Measure (Fin d → ℝ)) := by
    ext s hs
    rw [Measure.map_apply he_meas hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.addHaar_preimage_linearEquiv volume e s, hdet_symm, abs_inv]
  have h1 := lintegral_map hg he_meas (μ := (volume : Measure (Fin d → ℝ)))
  rw [hmap, lintegral_smul_measure] at h1
  simpa [he_apply] using h1.symm

private lemma conj_posDef_of_surjective {n r : ℕ} {B : Matrix (Fin r) (Fin n) ℝ}
    (hB : Function.Surjective B.mulVecLin) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (B * A * Bᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y hy => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
    have hAsym : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian
    rw [hAsym]
  · have hBy_ne : Bᵀ *ᵥ y ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := hB y
      have hdot : y ⬝ᵥ y = 0 := by
        calc y ⬝ᵥ y = (B *ᵥ x) ⬝ᵥ y := by rw [← hx]; rfl
          _ = x ⬝ᵥ (Bᵀ *ᵥ y) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                dotProduct_comm]
          _ = 0 := by rw [h0, dotProduct_zero]
      have hsq : ∑ i : Fin r, y i ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      have hy0 : y = 0 := funext fun i => by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (y j)).mp hsq i
          (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      exact hy hy0
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hBy_ne
    have hEq : star y ⬝ᵥ ((B * A * Bᵀ) *ᵥ y) = star (Bᵀ *ᵥ y) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ y)) := by
      simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rwa [hEq]

private lemma eventually_posDef_add_smul {n : ℕ} {A H : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hH : Hᵀ = H) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (A + t • H).PosDef := by
  by_cases hn : n = 0
  · subst hn
    refine Filter.Eventually.of_forall fun t => ?_
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨by ext i; exact Fin.elim0 i, fun x hx => (hx (funext fun i => Fin.elim0 i)).elim⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := by
    refine ⟨EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn_pos⟩, ?_⟩
    simp [S]
  have hcont_quad : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      Continuous (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) := fun M => by
    have h1 : ∀ x : EuclideanSpace ℝ (Fin n),
        x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = ∑ i : Fin n, ∑ j : Fin n, M i j * (x.ofLp i * x.ofLp j) := by
      intro x
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    have hc : ∀ k : Fin n, Continuous (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp k) := fun k =>
      (EuclideanSpace.proj k).continuous
    fun_prop
  obtain ⟨x0, hx0S, hx0_min⟩ := hS_comp.exists_isMinOn hS_ne (hcont_quad A).continuousOn
  have hx0_ne : x0.ofLp ≠ 0 := by
    intro h0
    have hnorm : ‖x0‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hx0S
    have hx00 : x0 = 0 := by ext i; exact congrFun h0 i
    rw [hx00, norm_zero] at hnorm; norm_num at hnorm
  set mA : ℝ := x0.ofLp ⬝ᵥ (A *ᵥ x0.ofLp)
  have hmA_pos : 0 < mA := by
    simpa [mA, star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx0_ne
  obtain ⟨x1, _, hx1_max⟩ := hS_comp.exists_isMaxOn hS_ne (hcont_quad H).abs.continuousOn
  set MH : ℝ := |x1.ofLp ⬝ᵥ (H *ᵥ x1.ofLp)|
  have hMH_nn : 0 ≤ MH := abs_nonneg _
  set δ : ℝ := mA / (MH + 1)
  have hδ_pos : 0 < δ := div_pos hmA_pos (by linarith)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun t ht => ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    have hAsym : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_smul, hAsym, hH]
  · let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 => hv (funext fun i => by
      simpa [x] using congrFun (congrArg WithLp.ofLp h0) i)
    let y : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hyS : y ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, y, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ (ne_of_gt hx_pos)]
    have hyA : mA ≤ y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := hx0_min hyS
    have hyH : |y.ofLp ⬝ᵥ (H *ᵥ y.ofLp)| ≤ MH := hx1_max hyS
    have hy_pos : 0 < y.ofLp ⬝ᵥ ((A + t • H) *ᵥ y.ofLp) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hterm : -(|t| * MH) ≤ t * (y.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) := by
        have h1 : |t * (y.ofLp ⬝ᵥ (H *ᵥ y.ofLp))| ≤ |t| * MH := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hyH (abs_nonneg t)
        linarith [(abs_le.mp h1).1]
      have hlt : |t| * MH < mA := by
        have h1 : |t| * (MH + 1) < mA := (lt_div_iff₀ (by linarith)).mp ht
        nlinarith [abs_nonneg t]
      linarith
    have hscale : star v ⬝ᵥ ((A + t • H) *ᵥ v) = ‖x‖ ^ 2 * (y.ofLp ⬝ᵥ ((A + t • H) *ᵥ y.ofLp)) := by
      have hv_eq : v = ‖x‖ • y.ofLp := by
        ext i; simp [y, x, mul_inv_cancel_left₀ (ne_of_gt hx_pos)]
      conv_lhs => rw [hv_eq]
      simp only [star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hscale]
    exact mul_pos (sq_pos_of_pos hx_pos) hy_pos

private lemma mul_transpose_eq_one_comm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) : Qᵀ * Q = 1 := by
  have hdet : IsUnit Q.det := isUnit_iff_ne_zero.mpr
    (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hQ, Matrix.det_one]))
  calc Qᵀ * Q = (Q⁻¹ * Q) * Qᵀ * Q := by rw [Matrix.nonsing_inv_mul Q hdet, Matrix.one_mul]
    _ = Q⁻¹ * (Q * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hQ, Matrix.mul_one, Matrix.nonsing_inv_mul Q hdet]

private lemma exists_antitone_spectral_decomp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ Antitone lam ∧ (∀ i, 0 < lam i) ∧
      A = Q * Matrix.diagonal lam * Qᵀ ∧ A.trace = ∑ i, lam i ∧ A.det = ∏ i, lam i := by
  have hH : A.IsHermitian := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let ev : Fin n → ℝ := hH.eigenvalues
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => OrderDual.toDual (ev i))
  let Q : Matrix (Fin n) (Fin n) ℝ := U.submatrix id σ
  let lam : Fin n → ℝ := ev ∘ σ
  have hUU : U * Uᵀ = 1 := by
    have hmem := hH.eigenvectorUnitary.2
    rw [Matrix.mem_unitaryGroup_iff] at hmem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
  have hQQt : Q * Qᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Q]
    rw [Equiv.sum_comp σ (fun l => U i l * U j l)]
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hUU i) j
  have hQtQ : Qᵀ * Q = 1 := mul_transpose_eq_one_comm hQQt
  have hanti : Antitone lam := fun i j hij =>
    Tuple.monotone_sort (fun r : Fin n => OrderDual.toDual (ev r)) hij
  have hpos : ∀ i, 0 < lam i := fun i => hA.eigenvalues_pos (σ i)
  have hspec : A = Q * Matrix.diagonal lam * Qᵀ := by
    have hs := hH.spectral_theorem
    have hs' : A = U * Matrix.diagonal ev * Uᵀ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hs
    rw [hs']
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Q, lam, Function.comp_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (Equiv.sum_comp σ (fun l => U i l * ev l * U j l)).symm
  have htr : A.trace = ∑ i, lam i := by
    rw [hspec, Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul, Matrix.trace_diagonal]
  have hdet : A.det = ∏ i, lam i := by
    have hQdet : Q.det * Qᵀ.det = 1 := by rw [← Matrix.det_mul, hQQt, Matrix.det_one]
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc Q.det * (∏ i, lam i) * Qᵀ.det = (Q.det * Qᵀ.det) * (∏ i, lam i) := by ring
      _ = ∏ i, lam i := by rw [hQdet, one_mul]
  exact ⟨Q, lam, hQQt, hQtQ, hanti, hpos, hspec, htr, hdet⟩

private lemma isCompact_orthogonalMatrices (n : ℕ) :
    IsCompact {Q : Matrix (Fin n) (Fin n) ℝ | Q * Qᵀ = 1} := by
  have hclosed : IsClosed {Q : Matrix (Fin n) (Fin n) ℝ | Q * Qᵀ = 1} := by
    have heq : {Q : Matrix (Fin n) (Fin n) ℝ | Q * Qᵀ = 1} =
        ⋂ i : Fin n, ⋂ j : Fin n,
          {Q : Matrix (Fin n) (Fin n) ℝ | (∑ l : Fin n, Q i l * Q j l) =
            (1 : Matrix (Fin n) (Fin n) ℝ) i j} := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h i j
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun h i) j
      · intro h
        ext i j
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using h i j
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ continuous_const
    have hc : ∀ a b : Fin n, Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ => Q a b) := fun a b =>
      (continuous_apply b).comp (continuous_apply a)
    fun_prop
  have hbox : IsCompact {Q : Matrix (Fin n) (Fin n) ℝ | ∀ i j, Q i j ∈ Set.Icc (-1 : ℝ) 1} := by
    have h1 : IsCompact (Set.pi Set.univ fun _ : Fin n =>
        Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have heq : {Q : Matrix (Fin n) (Fin n) ℝ | ∀ i j, Q i j ∈ Set.Icc (-1 : ℝ) 1} =
        Set.pi Set.univ fun _ : Fin n =>
          Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1 := by
      ext Q
      change (∀ i j, Q i j ∈ Set.Icc (-1 : ℝ) 1) ↔
        ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, Q i j ∈ Set.Icc (-1 : ℝ) 1
      simp
    rw [heq]
    exact h1
  refine hbox.of_isClosed_subset hclosed fun Q hQ i j => ?_
  have hsq : ∑ l : Fin n, Q i l ^ 2 = 1 := by
    have h := congrFun (congrFun hQ i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h
  have hle : Q i j ^ 2 ≤ 1 := by
    rw [← hsq]
    exact Finset.single_le_sum (fun l _ => sq_nonneg (Q i l)) (Finset.mem_univ j)
  exact abs_le.mp (by nlinarith [sq_abs (Q i j), abs_nonneg (Q i j)])

end MatrixChangeOfVars

/-! ### Greedy Plücker basis, coercivity, and existence of the scaling minimizer -/

section CoercivityAndScaling

private lemma exists_greedy_plucker_subset {n r : ℕ} {B : Matrix (Fin r) (Fin n) ℝ}
    (hB : Function.Surjective B.mulVecLin) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) :
    let W (j : Fin (n + 1)) : Submodule ℝ (Fin n → ℝ) :=
      Submodule.span ℝ (Set.image (fun i : Fin n => fun a => Q a i) {i : Fin n | i.val < j.val})
    ∃ I : Set.powersetCard (Fin n) r,
      TauCeti.plucker (B * Q).row I ≠ 0 ∧
      ∀ j : Fin (n + 1),
        (I.1.filter fun i : Fin n => i.val < j.val).card =
          Module.finrank ℝ ((W j).map B.mulVecLin) := by
  intro W
  -- Define `J := {i : Fin n | dim (B W_{i+1}) > dim (B W_i)}`.
  let dW (j : Fin (n + 1)) : ℕ := Module.finrank ℝ ((W j).map B.mulVecLin)
  let J : Finset (Fin n) := Finset.univ.filter fun i : Fin n => dW i.castSucc < dW i.succ
  have hstep_le : ∀ i : Fin n, dW i.succ ≤ dW i.castSucc + 1 := fun i => by
    have hW_succ : W i.succ = W i.castSucc ⊔ Submodule.span ℝ {fun a => Q a i} := by
      dsimp only [W]
      rw [← Submodule.span_union]
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
        Fin.val_succ, Fin.val_castSucc]
      constructor
      · rintro ⟨l, hl, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | heq
        · exact Or.inl ⟨l, hlt, rfl⟩
        · exact Or.inr (by rw [show l = i from Fin.ext heq])
      · rintro (⟨l, hl, rfl⟩ | rfl)
        · exact ⟨l, Nat.lt_succ_of_lt hl, rfl⟩
        · exact ⟨i, Nat.lt_succ_self i.val, rfl⟩
    have hmap : (W i.succ).map B.mulVecLin =
        (W i.castSucc).map B.mulVecLin ⊔ Submodule.span ℝ {B *ᵥ (fun a => Q a i)} := by
      rw [hW_succ, Submodule.map_sup]
      congr 1
      rw [Submodule.map_span, Set.image_singleton]
      rfl
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      ((W i.castSucc).map B.mulVecLin) (Submodule.span ℝ {B *ᵥ (fun a => Q a i)})
    have hsp : Module.finrank ℝ (Submodule.span ℝ {B *ᵥ (fun a => Q a i)}) ≤ 1 := by
      by_cases hv : B *ᵥ (fun a => Q a i) = 0
      · rw [hv, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton hv]
    dsimp only [dW]
    rw [hmap]
    omega
  have hstep_ge : ∀ i : Fin n, dW i.castSucc ≤ dW i.succ := fun i =>
    Submodule.finrank_mono (Submodule.map_mono (Submodule.span_mono
      (Set.image_mono fun l hl => Nat.lt_succ_of_lt hl)))
  have hcard_pref : ∀ j : Fin (n + 1), (J.filter fun i : Fin n => i.val < j.val).card = dW j := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      have hf0 : (J.filter fun i : Fin n => i.val < (⟨0, hj⟩ : Fin (n + 1)).val) = ∅ := by
        ext i; simp
      have h0 : W ⟨0, hj⟩ = ⊥ := by
        dsimp only [W]
        rw [show {i : Fin n | i.val < (⟨0, hj⟩ : Fin (n + 1)).val} = ∅ by ext i; simp]
        simp
      rw [hf0, Finset.card_empty]
      dsimp only [dW]
      rw [h0, Submodule.map_bot, finrank_bot]
    | succ j ih =>
      have hj' : j < n := Nat.lt_of_succ_lt_succ hj
      let i0 : Fin n := ⟨j, hj'⟩
      have hsplit : (J.filter fun i : Fin n => i.val < j + 1) =
          (J.filter fun i : Fin n => i.val < j) ∪ (if i0 ∈ J then {i0} else ∅) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_union]
        by_cases hli : l = i0
        · subst hli
          by_cases hlJ : i0 ∈ J <;> simp [hlJ, i0]
        · have hne : l.val ≠ j := fun h => hli (Fin.ext h)
          have hiff : l.val < j + 1 ↔ l.val < j := by omega
          by_cases hJ : i0 ∈ J <;> simp [hJ, hli, hiff]
      rw [hsplit]
      have hdisj : Disjoint (J.filter fun i : Fin n => i.val < j) (if i0 ∈ J then {i0} else ∅) := by
        split_ifs
        · rw [Finset.disjoint_singleton_right]
          simp [i0]
        · exact Finset.disjoint_empty_right _
      rw [Finset.card_union_of_disjoint hdisj, ih (Nat.lt_of_succ_lt hj)]
      have h1 := hstep_ge i0
      have h2 := hstep_le i0
      have hcast : i0.castSucc = ⟨j, Nat.lt_of_succ_lt hj⟩ := rfl
      have hsucc : i0.succ = ⟨j + 1, hj⟩ := rfl
      split_ifs with hmem
      · have hlt : dW i0.castSucc < dW i0.succ := (Finset.mem_filter.mp hmem).2
        simp only [Finset.card_singleton]
        rw [← hcast, ← hsucc]; omega
      · have hnot : ¬ dW i0.castSucc < dW i0.succ := fun h =>
          hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [Finset.card_empty, add_zero]
        rw [← hcast, ← hsucc]; omega
  have hWn : W (Fin.last n) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i : Fin n, (Qᵀ *ᵥ v) i • (fun a => Q a i) := by
      funext a
      have h1 : (Q *ᵥ (Qᵀ *ᵥ v)) a = v a := by
        rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h1.symm
    rw [hv]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, i.isLt, rfl⟩)
  have hJ_card : J.card = r := by
    have h1 := hcard_pref (Fin.last n)
    have hfilt : (J.filter fun i : Fin n => i.val < (Fin.last n).val) = J := by
      ext i; simp [Fin.val_last]
    rw [hfilt] at h1
    dsimp only [dW] at h1
    rw [hWn, Submodule.map_top, LinearMap.range_eq_top.mpr hB, finrank_top, Module.finrank_pi,
      Fintype.card_fin] at h1
    exact h1
  let I : Set.powersetCard (Fin n) r := ⟨J, hJ_card⟩
  -- The columns of `B * Q` indexed by `I` are linearly independent!
  have hcols_li : LinearIndependent ℝ (fun j : Fin r => fun a : Fin r =>
      (B * Q) a (Set.powersetCard.ofFinEmbEquiv.symm I j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hne_exists : ∃ j : Fin r, g j ≠ 0 := by
      by_contra hall; push Not at hall; exact hne hall
    -- Pick the largest index `j₀` with `g j₀ ≠ 0`.
    let e := Set.powersetCard.ofFinEmbEquiv.symm I
    let S_nz : Finset (Fin r) := Finset.univ.filter fun j => g j ≠ 0
    have hSne : S_nz.Nonempty := by
      obtain ⟨j, hj⟩ := hne_exists
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨j₀, hj₀S, hj₀_max⟩ := S_nz.exists_max_image (fun j => (e j).val) hSne
    have hgj₀ : g j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    have hej₀_mem : e j₀ ∈ J :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I (e j₀)).mp ⟨j₀, rfl⟩
    have hlt_dim : dW (e j₀).castSucc < dW (e j₀).succ := (Finset.mem_filter.mp hej₀_mem).2
    -- Express `B *ᵥ (Q col (e j₀))` as a linear combination of earlier columns, hence in `B W_{e
    -- j₀}`.
    have hcol_eq : ∀ j : Fin r, (fun a : Fin r => (B * Q) a (e j)) = B *ᵥ (fun a => Q a (e j)) :=
      fun j => funext fun a => by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hmem_prev : B *ᵥ (fun a => Q a (e j₀)) ∈ (W (e j₀).castSucc).map B.mulVecLin := by
      have hsum0 : g j₀ • (B *ᵥ (fun a => Q a (e j₀))) +
          ∑ j ∈ Finset.univ.erase j₀, g j • (B *ᵥ (fun a => Q a (e j))) = 0 := by
        rw [Finset.add_sum_erase _ (fun j => g j • (B *ᵥ (fun a => Q a (e j))))
          (Finset.mem_univ j₀)]
        simpa [hcol_eq, e] using hg
      have hsolve : B *ᵥ (fun a => Q a (e j₀)) =
          -(g j₀)⁻¹ • ∑ j ∈ Finset.univ.erase j₀, g j • (B *ᵥ (fun a => Q a (e j))) := by
        have h1 : g j₀ • (B *ᵥ (fun a => Q a (e j₀))) =
            -∑ j ∈ Finset.univ.erase j₀, g j • (B *ᵥ (fun a => Q a (e j))) :=
          eq_neg_of_add_eq_zero_left hsum0
        have h2 := congrArg ((g j₀)⁻¹ • ·) h1
        rw [inv_smul_smul₀ hgj₀, smul_neg, ← neg_smul] at h2
        exact h2
      rw [hsolve]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => ?_)
      by_cases hgj : g j = 0
      · simp [hgj]
      · have hjS : j ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgj⟩
        have hle : (e j).val ≤ (e j₀).val := hj₀_max j hjS
        have hne_ej : e j ≠ e j₀ := fun h => (Finset.mem_erase.mp hj).1 (e.injective h)
        have hlt_ej : (e j).val < (e j₀).val := lt_of_le_of_ne hle (fun h => hne_ej (Fin.ext h))
        exact Submodule.smul_mem _ _ ⟨fun a => Q a (e j),
          Submodule.subset_span ⟨e j, hlt_ej, rfl⟩, rfl⟩
    -- Then `(W (e j₀).succ).map B.mulVecLin = (W (e j₀).castSucc).map B.mulVecLin`, contradicting
    -- `hlt_dim`!
    have heq_map : (W (e j₀).succ).map B.mulVecLin = (W (e j₀).castSucc).map B.mulVecLin := by
      have hW_succ : W (e j₀).succ =
        W (e j₀).castSucc ⊔ Submodule.span ℝ {fun a => Q a (e j₀)} := by
        dsimp only [W]
        rw [← Submodule.span_union]
        congr 1; ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
          Fin.val_succ, Fin.val_castSucc]
        constructor
        · rintro ⟨l, hl, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | heq
          · exact Or.inl ⟨l, hlt, rfl⟩
          · exact Or.inr (by rw [show l = e j₀ from Fin.ext heq])
        · rintro (⟨l, hl, rfl⟩ | rfl)
          · exact ⟨l, Nat.lt_succ_of_lt hl, rfl⟩
          · exact ⟨e j₀, Nat.lt_succ_self _, rfl⟩
      rw [hW_succ, Submodule.map_sup]
      have hsp_map : (Submodule.span ℝ {fun a => Q a (e j₀)}).map B.mulVecLin =
          Submodule.span ℝ {B *ᵥ (fun a => Q a (e j₀))} := by
        rw [Submodule.map_span, Set.image_singleton]; rfl
      rw [hsp_map]
      exact sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem_prev))
    have hEq_d : dW (e j₀).succ = dW (e j₀).castSucc := by
      dsimp only [dW]; rw [heq_map]
    omega
  have hplucker_ne : TauCeti.plucker (B * Q).row I ≠ 0 := by
    rw [TauCeti.plucker_apply]
    let M : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun a j => (B * Q) a (Set.powersetCard.ofFinEmbEquiv.symm I j)
    change M.det ≠ 0
    intro hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hv0 := Fintype.linearIndependent_iff.mp hcols_li v (funext fun a => by
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using congrFun hv_mul a)
    exact hv_ne (funext hv0)
  exact ⟨I, hplucker_ne, hcard_pref⟩

/-- Abel summation (summation by parts) for `a, b : Fin n → ℝ` with `∑ i, a i = 0`. -/
private lemma abel_sum_eq_zero_total {n : ℕ} (a b : Fin n → ℝ) (ha : ∑ i : Fin n, a i = 0) :
    ∑ i : Fin n, a i * b i =
      ∑ j : Fin (n - 1),
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ j.val), a i) *
          (b ⟨j.val, by omega⟩ - b ⟨j.val + 1, by omega⟩) := by
  cases n with
  | zero => simp
  | succ m =>
    have hS : ∀ k : ℕ, (hk : k ≤ m + 1) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < k), a i * b i) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val + 1 < k),
            (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ j.val), a i) *
              (b ⟨j.val, by omega⟩ - b ⟨j.val + 1, by omega⟩)) +
          (if h : 0 < k then
            (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < k), a i) *
              b ⟨k - 1, by omega⟩
           else 0) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst hk0
          have hflt : (Finset.univ.filter fun i : Fin (m + 1) => i.val < 1) = {0} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Fin.val_zero]
            omega
          have hflt0 : (Finset.univ.filter fun j : Fin m => j.val + 1 < 1) = ∅ := by
            ext j; simp
          rw [hflt, hflt0]
          simp
        · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          have ih' := ih (Nat.le_of_succ_le hk)
          have hsplit_lhs :
              (Finset.univ.filter fun i : Fin (m + 1) => i.val < k + 1) =
                insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin (m + 1) => i.val < k) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnotin_lhs : (⟨k, by omega⟩ : Fin (m + 1)) ∉
              (Finset.univ.filter fun i : Fin (m + 1) => i.val < k) := by simp
          have hsplit_j :
              (Finset.univ.filter fun j : Fin m => j.val + 1 < k + 1) =
                insert ⟨k - 1, by omega⟩ (Finset.univ.filter fun j : Fin m => j.val + 1 < k) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnotin_j : (⟨k - 1, by omega⟩ : Fin m) ∉
              (Finset.univ.filter fun j : Fin m => j.val + 1 < k) := by simp; omega
          have hflt_le : (Finset.univ.filter fun i : Fin (m + 1) => i.val ≤ k - 1) =
              (Finset.univ.filter fun i : Fin (m + 1) => i.val < k) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hsplit_lhs, Finset.sum_insert hnotin_lhs, ih', hsplit_j, Finset.sum_insert hnotin_j,
            Finset.sum_insert hnotin_lhs]
          simp only [hk_pos, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, hflt_le,
            Nat.sub_add_cancel hk_pos]
          ring
    have hfull := hS (m + 1) le_rfl
    have h1 : (Finset.univ.filter fun i : Fin (m + 1) => i.val < m + 1) = Finset.univ := by
      ext i
      simp only [Order.lt_add_one_iff, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.le_of_lt_succ i.isLt
    have h2 : (Finset.univ.filter fun j : Fin m => j.val + 1 < m + 1) = Finset.univ := by
      ext j; simp
    rw [h1, h2, ha] at hfull
    simpa using hfull

/-- **Existence of geometric scaling for simple BL-data**: given `n ≥ 1`, surjective
`B_k : ℝ^n → ℝ^{r_k}`, `u_k ≥ 0`, `n = ∑ r_k u_k`, and strict inequality
`dim V < ∑ u_k dim(B_k V)` for every proper nontrivial subspace `V ⊆ ℝ^n`, there exists
`A* : Matrix (Fin n) (Fin n) ℝ` positive definite satisfying
`(A*)⁻¹ = ∑ k, u k • ((B k)ᵀ * (B k * A* * (B k)ᵀ)⁻¹ * B k)`. -/
theorem simple_bl_exists_geometric_scaling {n m : ℕ} {r : Fin m → ℕ}
    (hn : 1 ≤ n)
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ)
    (u : Fin m → ℝ)
    (hu : ∀ k, 0 ≤ u k)
    (hsurj : ∀ k, Function.Surjective (B k).mulVecLin)
    (hscale : (n : ℝ) = ∑ k : Fin m, (r k : ℝ) * u k)
    (hsimple : ∀ V : Submodule ℝ (Fin n → ℝ), V ≠ ⊥ → V ≠ ⊤ →
      (Module.finrank ℝ V : ℝ) <
        ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ)) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef ∧
      A⁻¹ = ∑ k : Fin m, u k • ((B k)ᵀ * (B k * A * (B k)ᵀ)⁻¹ * B k) := by
  let Φ (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
    (∑ k : Fin m, u k * Real.log (B k * A * (B k)ᵀ).det) - Real.log A.det
  -- Scale invariance: `Φ (c • A) = Φ A` for `c > 0` and `A.PosDef`.
  have hΦ_scale : ∀ {c : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}, 0 < c → A.PosDef →
      Φ (c • A) = Φ A := fun {c A} hc hA => by
    dsimp only [Φ]
    have hdetA : (c • A).det = c ^ n * A.det := by simp [Fintype.card_fin]
    have hdetB : ∀ k, (B k * (c • A) * (B k)ᵀ).det = c ^ r k * (B k * A * (B k)ᵀ).det := fun k => by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.det_smul, Fintype.card_fin]
    have hA_pos : 0 < A.det := hA.det_pos
    have hBA_pos : ∀ k, 0 < (B k * A * (B k)ᵀ).det := fun k =>
      (conj_posDef_of_surjective (hsurj k) hA).det_pos
    rw [hdetA, Real.log_mul (pow_ne_zero n (ne_of_gt hc)) (ne_of_gt hA_pos), Real.log_pow]
    have hsum : ∑ k : Fin m, u k * Real.log (B k * (c • A) * (B k)ᵀ).det =
        (∑ k : Fin m, (r k : ℝ) * u k) * Real.log c +
          ∑ k : Fin m, u k * Real.log (B k * A * (B k)ᵀ).det := by
      have h1 : ∀ k : Fin m,
          u k * Real.log (B k * (c • A) * (B k)ᵀ).det =
            ((r k : ℝ) * u k) * Real.log c + u k * Real.log (B k * A * (B k)ᵀ).det := fun k => by
        rw [hdetB k, Real.log_mul (pow_ne_zero (r k) (ne_of_gt hc)) (ne_of_gt (hBA_pos k)),
          Real.log_pow]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsum, ← hscale]
    ring
  -- Coercivity on trace-1 positive definite matrices: `Φ` is bounded below and achieves its
  -- infimum!
  let T1 : Set (Matrix (Fin n) (Fin n) ℝ) := {A | A.PosDef ∧ A.trace = 1}
  have hI_mem : ((n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∈ T1 := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine ⟨?_, ?_⟩
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp [Matrix.one_apply, eq_comm], fun x hx => ?_⟩
      simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hxx : 0 < x ⬝ᵥ x := by
        have hne : ∃ i, x i ≠ 0 := by
          by_contra hall; push Not at hall; exact hx (funext hall)
        obtain ⟨i, hi⟩ := hne
        have h1 : 0 < x i ^ 2 := sq_pos_of_ne_zero hi
        have h2 : x i ^ 2 ≤ ∑ j : Fin n, x j ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        simpa [dotProduct, sq] using lt_of_lt_of_le h1 h2
      exact mul_pos (inv_pos.mpr hnR) hxx
    · simp [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀ (ne_of_gt hnR)]
  -- Show any sequence `A_s ∈ T1` with `Φ (A_s)` bounded above has a convergent subsequence in `T1`!
  have hcoercive : ∀ (Aseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (M : ℝ),
      (∀ s, Aseq s ∈ T1) → (∀ s, Φ (Aseq s) ≤ M) →
      ∃ Astar ∈ T1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun s => Aseq (φ s)) atTop (𝓝 Astar) := by
    intro Aseq M hmem hleM
    choose Qseq lamseq hQQ hQtQ hanti hpos hspec htr hdet using
      fun s => exists_antitone_spectral_decomp (hmem s).1
    have hlam_sum : ∀ s, ∑ i : Fin n, lamseq s i = 1 := fun s => (htr s).symm.trans (hmem s).2
    have hlam_box : ∀ s i, lamseq s i ∈ Set.Icc (0 : ℝ) 1 := fun s i =>
      ⟨(hpos s i).le, by
        rw [← hlam_sum s]
        exact Finset.single_le_sum (fun j _ => (hpos s j).le) (Finset.mem_univ i)⟩
    have hcomp_prod : IsCompact
        ({Q : Matrix (Fin n) (Fin n) ℝ | Q * Qᵀ = 1} ×ˢ
          (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
      (isCompact_orthogonalMatrices n).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
      inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))
    obtain ⟨⟨Q, lamInf⟩, ⟨hQ_orth, hlamInf_box⟩, φ, hφ_mono, hφ_lim⟩ :=
      hcomp_prod.tendsto_subseq (x := fun s => (Qseq s, lamseq s))
        (fun s => ⟨hQQ s, fun i _ => hlam_box s i⟩)
    have hQ_lim : Tendsto (fun s => Qseq (φ s)) atTop (𝓝 Q) :=
      (continuous_fst.tendsto _).comp hφ_lim
    have hlam_lim : Tendsto (fun s => lamseq (φ s)) atTop (𝓝 lamInf) :=
      (continuous_snd.tendsto _).comp hφ_lim
    have hlamInf_anti : Antitone lamInf := fun i j hij =>
      le_of_tendsto_of_tendsto ((continuous_apply j).tendsto _ |>.comp hlam_lim)
        ((continuous_apply i).tendsto _ |>.comp hlam_lim)
        (Filter.Eventually.of_forall fun s => hanti (φ s) hij)
    have hlamInf_sum : ∑ i : Fin n, lamInf i = 1 := by
      have hcont_sum : Continuous (fun v : Fin n → ℝ => ∑ i : Fin n, v i) := by fun_prop
      have h1 : Tendsto (fun s => ∑ i : Fin n, lamseq (φ s) i) atTop (𝓝 (∑ i : Fin n, lamInf i)) :=
        (hcont_sum.tendsto lamInf).comp hlam_lim
      have h2 : (fun s => ∑ i : Fin n, lamseq (φ s) i) = fun _ => (1 : ℝ) :=
        funext fun s => hlam_sum (φ s)
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hlam0_ge : (n : ℝ)⁻¹ ≤ lamInf ⟨0, by omega⟩ := by
      have h1 : ∑ i : Fin n, lamInf i ≤ ∑ _i : Fin n, lamInf ⟨0, by omega⟩ :=
        Finset.sum_le_sum fun i _ => hlamInf_anti (Fin.le_def.mpr (Nat.zero_le i.val))
      rw [hlamInf_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [inv_le_iff_one_le_mul₀' hnR]; linarith
    -- Prove `0 < lamInf ⟨n - 1, _⟩` by contradiction using greedy Plücker + Abel summation!
    have hlast_pos : 0 < lamInf ⟨n - 1, by omega⟩ := by
      by_contra hnot
      have hlast0 : lamInf ⟨n - 1, by omega⟩ = 0 :=
        le_antisymm (le_of_not_gt hnot) (hlamInf_box ⟨n - 1, by omega⟩ trivial).1
      -- Notice `n ≥ 2` since `lamInf 0 ≥ 1/n > 0` and `lamInf (n-1) = 0`.
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        have heq0 : (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by omega)
        rw [heq0, hlast0] at hlam0_ge
        have : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
        linarith
      let W (j : Fin (n + 1)) : Submodule ℝ (Fin n → ℝ) :=
        Submodule.span ℝ (Set.image (fun i : Fin n => fun a => Q a i) {i : Fin n | i.val < j.val})
      have hW_dim : ∀ j : Fin (n + 1), Module.finrank ℝ (W j) = j.val := fun j => by
        have hcols_li : LinearIndependent ℝ (fun i : Fin n => fun a => Q a i) := by
          have hQtQ' : Qᵀ * Q = 1 := mul_transpose_eq_one_comm hQ_orth
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hmul : Q *ᵥ g = 0 := funext fun a => by
            simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg a
          have hinv := congrArg (Qᵀ *ᵥ ·) hmul
          rw [Matrix.mulVec_mulVec, hQtQ', Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
          exact congrFun hinv
        let S_j : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < j.val
        have hW_eq : W j = Submodule.span ℝ
            (Set.range ((fun i : Fin n => fun a => Q a i) ∘ (Subtype.val : S_j → Fin n))) := by
          dsimp only [W]; congr 1; ext v
          simp [S_j]
        rw [hW_eq, finrank_span_eq_card (hcols_li.comp Subtype.val Subtype.val_injective),
          Fintype.card_coe]
        refine (Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun a ha => ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) (Nat.le_of_lt_succ j.isLt)⟩,
            by simp [Finset.mem_range.mp ha], rfl⟩)).trans (Finset.card_range j.val)
      choose I hI_ne hI_pref using fun k => exists_greedy_plucker_subset (hsurj k) hQ_orth
      -- Positive lower bound `c_k` on `plucker (B_k * Q_{φ s}).row (I k) ^ 2` for large `s`.
      have hpl_cont : ∀ k : Fin m,
          Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => TauCeti.plucker (B k * X).row (I k) ^ 2)
            :=
        fun k => by
          have h1 : ∀ X : Matrix (Fin n) (Fin n) ℝ,
              TauCeti.plucker (B k * X).row (I k) =
                (Matrix.of fun a b =>
                  (B k * X) a (Set.powersetCard.ofFinEmbEquiv.symm (I k) b)).det :=
            fun X => TauCeti.plucker_apply _ _
          simp_rw [h1]
          refine (Continuous.pow ?_ 2)
          refine Continuous.matrix_det (continuous_pi fun a => continuous_pi fun b => ?_)
          change Continuous (fun X : Matrix (Fin n) (Fin n) ℝ =>
            ∑ l : Fin n, B k a l * X l (Set.powersetCard.ofFinEmbEquiv.symm (I k) b))
          have hc : ∀ l : Fin n, Continuous (fun X : Matrix (Fin n) (Fin n) ℝ =>
              X l (Set.powersetCard.ofFinEmbEquiv.symm (I k) b)) := fun l =>
            (continuous_apply _).comp (continuous_apply l)
          fun_prop
      let ck (k : Fin m) : ℝ := TauCeti.plucker (B k * Q).row (I k) ^ 2 / 2
      have hck_pos : ∀ k, 0 < ck k := fun k => by
        dsimp only [ck]; exact half_pos (sq_pos_of_ne_zero (hI_ne k))
      have hev_pl : ∀ k : Fin m, ∀ᶠ s in atTop,
          ck k ≤ TauCeti.plucker (B k * Qseq (φ s)).row (I k) ^ 2 := fun k => by
        have hlim := ((hpl_cont k).tendsto Q).comp hQ_lim
        have hlt : ck k < TauCeti.plucker (B k * Q).row (I k) ^ 2 := by
          dsimp only [ck]; linarith [sq_pos_of_ne_zero (hI_ne k)]
        exact (hlim.eventually (Ioi_mem_nhds hlt)).mono fun s hs => le_of_lt hs
      rw [← Filter.eventually_all] at hev_pl
      -- Positive simplicity gap `δ > 0` across all proper prefixes `W_1, ..., W_{n-1}`.
      let gap (j : Fin (n - 1)) : ℝ :=
        (∑ k : Fin m, u k * (Module.finrank ℝ ((W ⟨j.val +
          1, by omega⟩).map (B k).mulVecLin) : ℝ)) -
          (j.val + 1 : ℝ)
      have hgap_pos : ∀ j : Fin (n - 1), 0 < gap j := fun j => by
        have hjlt : j.val < n - 1 := j.isLt
        have hne_bot : W ⟨j.val + 1, by omega⟩ ≠ ⊥ := by
          intro h0
          have := hW_dim ⟨j.val + 1, by omega⟩
          rw [h0, finrank_bot] at this; dsimp at this; omega
        have hne_top : W ⟨j.val + 1, by omega⟩ ≠ ⊤ := by
          intro htop
          have := hW_dim ⟨j.val + 1, by omega⟩
          rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at this
          dsimp at this; omega
        have hlt := hsimple (W ⟨j.val + 1, by omega⟩) hne_bot hne_top
        rw [hW_dim ⟨j.val + 1, by omega⟩] at hlt
        dsimp only [gap]; push_cast at hlt; linarith
      obtain ⟨jMin, _, hjMin⟩ := Finset.univ.exists_min_image gap
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      set δ : ℝ := gap jMin
      have hδ_pos : 0 < δ := hgap_pos jMin
      -- Lower bound `Φ (Aseq (φ s))` for all eventually large `s` using Cauchy–Binet + Abel sum!
      have hlog_lb : ∀ᶠ s in atTop,
          (∑ k : Fin m, u k * Real.log (ck k)) +
            δ * (Real.log (lamseq (φ s) ⟨0, by omega⟩) -
              Real.log (lamseq (φ s) ⟨n - 1, by omega⟩)) ≤ Φ (Aseq (φ s)) := by
        filter_upwards [hev_pl] with s hs_pl
        have hdet_lb : ∀ k : Fin m,
            ck k * (∏ i ∈ (I k).1, lamseq (φ s) i) ≤ (B k * Aseq (φ s) * (B k)ᵀ).det := fun k => by
          let M : Matrix (Fin (r k)) (Fin n) ℝ :=
            B k * Qseq (φ s) * Matrix.diagonal (fun i => Real.sqrt (lamseq (φ s) i))
          have hMMt : M * Mᵀ = B k * Aseq (φ s) * (B k)ᵀ := by
            have hdiag : Matrix.diagonal (fun i => Real.sqrt (lamseq (φ s) i)) *
                (Matrix.diagonal (fun i => Real.sqrt (lamseq (φ s) i)))ᵀ =
                Matrix.diagonal (lamseq (φ s)) := by
              rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
              congr 1; ext i; exact Real.mul_self_sqrt (hpos (φ s) i).le
            calc M * Mᵀ
                = B k * Qseq (φ s) * (Matrix.diagonal (fun i => Real.sqrt (lamseq (φ s) i)) *
                    (Matrix.diagonal (fun i => Real.sqrt (lamseq (φ s) i)))ᵀ) *
                    (Qseq (φ s))ᵀ * (B k)ᵀ := by
                  simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
              _ = B k * (Qseq (φ s) * Matrix.diagonal (lamseq (φ s)) * (Qseq (φ s))ᵀ) * (B k)ᵀ := by
                  rw [hdiag]; simp only [Matrix.mul_assoc]
              _ = B k * Aseq (φ s) * (B k)ᵀ := by rw [← hspec (φ s)]
          rw [← hMMt, Matrix.det_mul_transpose_eq_sum_plucker_sq]
          have hsingle : TauCeti.plucker M.row (I k) ^ 2 ≤
              ∑ S : Set.powersetCard (Fin n) (r k), TauCeti.plucker M.row S ^ 2 :=
            Finset.single_le_sum (fun S _ => sq_nonneg _) (Finset.mem_univ (I k))
          have hpl_M : TauCeti.plucker M.row (I k) =
              TauCeti.plucker (B k * Qseq (φ s)).row (I k) *
                ∏ a : Fin (r k),
                  Real.sqrt (lamseq (φ s) (Set.powersetCard.ofFinEmbEquiv.symm (I k) a)) := by
            rw [TauCeti.plucker_apply, TauCeti.plucker_apply]
            simp only [Matrix.row_apply]
            have hmat : Matrix.of (fun a b : Fin (r k) =>
                  M a (Set.powersetCard.ofFinEmbEquiv.symm (I k) b)) =
                Matrix.of (fun a b : Fin (r k) =>
                  (B k * Qseq (φ s)) a (Set.powersetCard.ofFinEmbEquiv.symm (I k) b)) *
                  Matrix.diagonal (fun b : Fin (r k) =>
                    Real.sqrt (lamseq (φ s) (Set.powersetCard.ofFinEmbEquiv.symm (I k) b))) := by
              ext a b
              simp [M, Matrix.mul_diagonal]
            rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
          have hsq_prod : (∏ a : Fin (r k),
              Real.sqrt (lamseq (φ s) (Set.powersetCard.ofFinEmbEquiv.symm (I k) a))) ^ 2 =
              ∏ i ∈ (I k).1, lamseq (φ s) i := by
            rw [← Finset.prod_pow]
            have h1 : ∀ a : Fin (r k),
                Real.sqrt (lamseq (φ s) (Set.powersetCard.ofFinEmbEquiv.symm (I k) a)) ^ 2 =
                  lamseq (φ s) (Set.powersetCard.ofFinEmbEquiv.symm (I k) a) :=
              fun a => Real.sq_sqrt (hpos (φ s) _).le
            simp_rw [h1]
            let e := Set.powersetCard.ofFinEmbEquiv.symm (I k)
            refine Finset.prod_bij (fun a _ => e a)
              (fun a _ =>
                (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (I k) (e a)).mp ⟨a, rfl⟩)
              (fun a₁ _ a₂ _ h => e.injective h)
              (fun i hi => by
                obtain ⟨a, ha⟩ :=
                  (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (I k) i).mpr hi
                exact ⟨a, Finset.mem_univ a, ha⟩)
              (fun _ _ => rfl)
          have hpl_sq : TauCeti.plucker M.row (I k) ^ 2 =
              TauCeti.plucker (B k * Qseq (φ s)).row (I k) ^ 2 *
                ∏ i ∈ (I k).1, lamseq (φ s) i := by
            rw [hpl_M, mul_pow, hsq_prod]
          rw [hpl_sq] at hsingle
          exact (mul_le_mul_of_nonneg_right (hs_pl k)
            (Finset.prod_nonneg fun i _ => (hpos (φ s) i).le)).trans hsingle
        have hlog_det : ∀ k : Fin m,
            Real.log (ck k) + ∑ i ∈ (I k).1, Real.log (lamseq (φ s) i) ≤
              Real.log (B k * Aseq (φ s) * (B k)ᵀ).det := fun k => by
          have hprod_pos : 0 < ∏ i ∈ (I k).1, lamseq (φ s) i :=
            Finset.prod_pos fun i _ => hpos (φ s) i
          have h1 := Real.log_le_log (mul_pos (hck_pos k) hprod_pos) (hdet_lb k)
          rw [Real.log_mul (ne_of_gt (hck_pos k)) (ne_of_gt hprod_pos),
            Real.log_prod fun i _ => ne_of_gt (hpos (φ s) i)] at h1
          exact h1
        have hlog_A : Real.log (Aseq (φ s)).det = ∑ i : Fin n, Real.log (lamseq (φ s) i) := by
          rw [hdet (φ s), Real.log_prod fun i _ => ne_of_gt (hpos (φ s) i)]
        let a (i : Fin n) : ℝ := (∑ k : Fin m, if i ∈ (I k).1 then u k else 0) - 1
        have ha_total : ∑ i : Fin n, a i = 0 := by
          simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          rw [Finset.sum_comm]
          have h1 : ∀ k : Fin m, (∑ i : Fin n, if i ∈ (I k).1 then u k else 0) = (r k : ℝ) * u k :=
            fun k => by
              rw [← Finset.sum_filter,
                show (Finset.univ.filter fun i : Fin n => i ∈ (I k).1) = (I k).1 by ext i; simp,
                Finset.sum_const, (I k).prop, nsmul_eq_mul]
          simp_rw [h1, ← hscale, sub_self]
        have hΦ_ge : (∑ k : Fin m, u k * Real.log (ck k)) +
            ∑ i : Fin n, a i * Real.log (lamseq (φ s) i) ≤ Φ (Aseq (φ s)) := by
          dsimp only [Φ]
          rw [hlog_A]
          have hsum_u : ∑ k : Fin m, u k * (Real.log (ck k) +
            ∑ i ∈ (I k).1, Real.log (lamseq (φ s) i)) ≤
              ∑ k : Fin m, u k * Real.log (B k * Aseq (φ s) * (B k)ᵀ).det :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hlog_det k) (hu k)
          have hrearr : (∑ k : Fin m, u k * (Real.log (ck k) +
            ∑ i ∈ (I k).1, Real.log (lamseq (φ s) i))) -
              ∑ i : Fin n, Real.log (lamseq (φ s) i) =
              (∑ k : Fin m, u k * Real.log (ck k)) +
                ∑ i : Fin n, a i * Real.log (lamseq (φ s) i) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            have hswap : ∑ k : Fin m, u k * ∑ i ∈ (I k).1, Real.log (lamseq (φ s) i) =
                ∑ i : Fin n, (∑ k : Fin m,
                  if i ∈ (I k).1 then u k else 0) * Real.log (lamseq (φ s) i) := by
              have h2 : ∀ k : Fin m, u k * ∑ i ∈ (I k).1, Real.log (lamseq (φ s) i) =
                  ∑ i : Fin n, (if i ∈ (I k).1 then u k else 0) * Real.log (lamseq (φ s) i) :=
                    fun k => by
                rw [Finset.mul_sum]
                have hf : (Finset.univ.filter fun i : Fin n => i ∈ (I k).1) = (I k).1 := by
                  ext i; simp
                conv_lhs => rw [← hf]
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun i _ => by simp only [ite_mul, zero_mul]
              simp_rw [h2]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
            rw [hswap]
            simp only [a, sub_mul, one_mul, Finset.sum_sub_distrib]
            ring
          linarith
        have habel := abel_sum_eq_zero_total a (fun i => Real.log (lamseq (φ s) i)) ha_total
        have hpref_eq : ∀ j : Fin (n - 1),
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ j.val), a i) = gap j := fun j => by
          have hjlt : j.val < n - 1 := j.isLt
          have hcard_le : (Finset.univ.filter fun i : Fin n => i.val ≤ j.val).card = j.val + 1 := by
            refine (Finset.card_bij (fun i _ => i.val)
              (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
              (fun _ _ _ _ h => Fin.ext h)
              (fun b hb => ⟨⟨b, by have := Finset.mem_range.mp hb; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have := Finset.mem_range.mp hb; dsimp; omega⟩, rfl⟩)).trans (Finset.card_range _)
          simp only [a, Finset.sum_sub_distrib, Finset.sum_const, hcard_le, nsmul_eq_mul, mul_one,
            gap]
          push_cast
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter]
          have hfeq : ((Finset.univ.filter fun i : Fin n => i.val ≤ j.val).filter
              fun i : Fin n => i ∈ (I k).1) =
              (I k).1.filter fun i : Fin n => i.val < (⟨j.val + 1, by omega⟩ : Fin (n +
                1)).val := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [and_comm]
            refine and_congr_right fun _ => ?_
            omega
          rw [hfeq, Finset.sum_const, hI_pref k ⟨j.val + 1, by omega⟩, nsmul_eq_mul, mul_comm]
        have habel_ge : δ * (Real.log (lamseq (φ s) ⟨0, by omega⟩) -
              Real.log (lamseq (φ s) ⟨n - 1, by omega⟩)) ≤
            ∑ i : Fin n, a i * Real.log (lamseq (φ s) i) := by
          rw [habel]
          simp_rw [hpref_eq]
          have hdiff_nn : ∀ j : Fin (n - 1),
              0 ≤ Real.log (lamseq (φ s) ⟨j.val, by omega⟩) -
                Real.log (lamseq (φ s) ⟨j.val + 1, by omega⟩) := fun j =>
            sub_nonneg.mpr (Real.log_le_log (hpos (φ s) _)
              (hanti (φ s) (Fin.le_def.mpr (Nat.le_succ j.val))))
          have htele : ∑ j : Fin (n - 1),
              (Real.log (lamseq (φ s) ⟨j.val, by omega⟩) -
                Real.log (lamseq (φ s) ⟨j.val + 1, by omega⟩)) =
              Real.log (lamseq (φ s) ⟨0, by omega⟩) -
                Real.log (lamseq (φ s) ⟨n - 1, by omega⟩) := by
            have hgen : ∀ k : ℕ, (hk : k ≤ n - 1) →
                (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.val < k),
                  (Real.log (lamseq (φ s) ⟨j.val, by omega⟩) -
                    Real.log (lamseq (φ s) ⟨j.val + 1, by omega⟩))) =
                  Real.log (lamseq (φ s) ⟨0, by omega⟩) -
                    Real.log (lamseq (φ s) ⟨k, by omega⟩) := by
              intro k
              induction k with
              | zero => intro _; simp
              | succ k ih =>
                intro hk
                have hsplit : (Finset.univ.filter fun j : Fin (n - 1) => j.val < k + 1) =
                    insert ⟨k, by omega⟩ (Finset.univ.filter fun j : Fin (n - 1) => j.val < k) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.ext_iff]; omega
                have hnot : (⟨k, by omega⟩ : Fin (n - 1)) ∉
                    (Finset.univ.filter fun j : Fin (n - 1) => j.val < k) := by simp
                rw [hsplit, Finset.sum_insert hnot, ih (Nat.le_of_succ_le hk)]
                ring
            have hfull := hgen (n - 1) le_rfl
            have hf : (Finset.univ.filter fun j : Fin (n - 1) => j.val < n - 1) = Finset.univ := by
              ext j; simp
            rwa [hf] at hfull
          calc δ * (Real.log (lamseq (φ s) ⟨0, by omega⟩) - Real.log (lamseq (φ s) ⟨n -
            1, by omega⟩))
              = ∑ j : Fin (n - 1), δ * (Real.log (lamseq (φ s) ⟨j.val, by omega⟩) -
                  Real.log (lamseq (φ s) ⟨j.val + 1, by omega⟩)) := by rw [← Finset.mul_sum, htele]
            _ ≤ ∑ j : Fin (n - 1), gap j * (Real.log (lamseq (φ s) ⟨j.val, by omega⟩) -
                  Real.log (lamseq (φ s) ⟨j.val + 1, by omega⟩)) :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_right (hjMin j (Finset.mem_univ j)) (hdiff_nn j)
        linarith
      -- Yet `Real.log (lamseq (φ s) ⟨n-1⟩) → -∞` while `Real.log (lamseq (φ s) ⟨0⟩) → log (lamInf
      -- 0)`,
      -- so RHS of `hlog_lb` tends to `+∞`, contradicting `Φ (Aseq (φ s)) ≤ M`!
      have hlim_last : Tendsto (fun s => lamseq (φ s) ⟨n - 1, by omega⟩) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun s => hpos (φ s) _⟩
        have h := ((continuous_apply ⟨n - 1, by omega⟩).tendsto _).comp hlam_lim
        rwa [hlast0] at h
      have hlog_last_bot : Tendsto (fun s => Real.log (lamseq (φ s) ⟨n -
        1, by omega⟩)) atTop atBot :=
        Real.tendsto_log_nhdsGT_zero.comp hlim_last
      have hlog_0_lim : Tendsto (fun s => Real.log (lamseq (φ s) ⟨0, by omega⟩)) atTop
          (𝓝 (Real.log (lamInf ⟨0, by omega⟩))) :=
        (Real.continuousAt_log (ne_of_gt (lt_of_lt_of_le (by positivity) hlam0_ge))).tendsto.comp
          (((continuous_apply (⟨0, by omega⟩ : Fin n)).tendsto lamInf).comp hlam_lim)
      have hdiff_top : Tendsto (fun s => Real.log (lamseq (φ s) ⟨0, by omega⟩) -
          Real.log (lamseq (φ s) ⟨n - 1, by omega⟩)) atTop atTop := by
        have hneg : Tendsto (fun s => -Real.log (lamseq (φ s) ⟨n - 1, by omega⟩)) atTop atTop :=
          Filter.tendsto_neg_atBot_atTop.comp hlog_last_bot
        simpa [sub_eq_add_neg] using hlog_0_lim.add_atTop hneg
      have hlb_top : Tendsto (fun s => (∑ k : Fin m, u k * Real.log (ck k)) +
          δ * (Real.log (lamseq (φ s) ⟨0, by omega⟩) -
            Real.log (lamseq (φ s) ⟨n - 1, by omega⟩))) atTop atTop :=
        tendsto_const_nhds.add_atTop (hdiff_top.const_mul_atTop hδ_pos)
      have hev_gt : ∀ᶠ s in atTop,
          M < (∑ k : Fin m, u k * Real.log (ck k)) +
            δ * (Real.log (lamseq (φ s) ⟨0, by omega⟩) -
              Real.log (lamseq (φ s) ⟨n - 1, by omega⟩)) :=
        hlb_top.eventually (Filter.Ioi_mem_atTop M)
      obtain ⟨s, hs1, hs2⟩ := (hlog_lb.and hev_gt).exists
      linarith [hleM (φ s)]
    -- Since `lamInf ⟨n - 1⟩ > 0`, `Astar := Q * diagonal lamInf * Qᵀ ∈ T1` and `Aseq (φ s) →
    -- Astar`!
    let Astar : Matrix (Fin n) (Fin n) ℝ := Q * Matrix.diagonal lamInf * Qᵀ
    have hlamInf_pos : ∀ i : Fin n, 0 < lamInf i := fun i =>
      lt_of_lt_of_le hlast_pos (hlamInf_anti (Fin.le_def.mpr (show i.val ≤ n - 1 by
        have := i.isLt; omega)))
    have hAstar_mem : Astar ∈ T1 := by
      have hQtQ' : Qᵀ * Q = 1 := mul_transpose_eq_one_comm hQ_orth
      refine ⟨?_, ?_⟩
      · rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          dsimp only [Astar]
          simp [Matrix.mul_assoc],
          fun x hx => ?_⟩
        have hQx_ne : Qᵀ *ᵥ x ≠ 0 := by
          intro h0
          have h1 := congrArg (Q *ᵥ ·) h0
          rw [Matrix.mulVec_mulVec, hQ_orth, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact hx h1
        obtain ⟨i₀, hi₀⟩ : ∃ i, (Qᵀ *ᵥ x) i ≠ 0 := by
          by_contra hall; push Not at hall; exact hQx_ne (funext hall)
        have hEq : star x ⬝ᵥ (Astar *ᵥ x) = ∑ i : Fin n, lamInf i * (Qᵀ *ᵥ x) i ^ 2 := by
          simp only [Astar, star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          change (Qᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal lamInf *ᵥ (Qᵀ *ᵥ x)) = _
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hEq]
        exact lt_of_lt_of_le (mul_pos (hlamInf_pos i₀) (sq_pos_of_ne_zero hi₀))
          (Finset.single_le_sum (fun i _ => mul_nonneg (hlamInf_pos i).le (sq_nonneg _))
            (Finset.mem_univ i₀))
      · dsimp only [Astar]
        rw [Matrix.trace_mul_cycle, hQtQ', Matrix.one_mul, Matrix.trace_diagonal, hlamInf_sum]
    have hAstar_lim : Tendsto (fun s => Aseq (φ s)) atTop (𝓝 Astar) := by
      have hEq : (fun s => Aseq (φ s)) =
        fun s => Qseq (φ s) * Matrix.diagonal (lamseq (φ s)) * (Qseq (φ s))ᵀ :=
        funext fun s => hspec (φ s)
      rw [hEq]
      have hcont_diag : Continuous (Matrix.diagonal : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :=
        continuous_pi fun i => continuous_pi fun j => by
          by_cases hij : i = j
          · subst hij; simpa [Matrix.diagonal_apply] using continuous_apply i
          · simpa [Matrix.diagonal_apply, hij] using continuous_const
      have hcont_tr : Continuous (Matrix.transpose : Matrix (Fin n) (Fin n) ℝ →
        Matrix (Fin n) (Fin n) ℝ) :=
        continuous_pi fun i => continuous_pi fun j =>
          (continuous_apply i).comp (continuous_apply j)
      exact (hQ_lim.mul ((hcont_diag.tendsto _).comp hlam_lim)).mul
        ((hcont_tr.tendsto _).comp hQ_lim)
    exact ⟨Astar, hAstar_mem, φ, hφ_mono, hAstar_lim⟩
  -- Continuity of `Φ` on `{A | A.PosDef}`.
  have hΦ_cont : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef → ContinuousAt Φ A := fun A hA => by
    have hdet_cont : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
      Continuous.matrix_det continuous_id
    have h1 : ContinuousAt (fun X => Real.log X.det) A :=
      (Real.continuousAt_log (ne_of_gt hA.det_pos)).comp hdet_cont.continuousAt
    have h2 : ContinuousAt (fun X => ∑ k : Fin m, u k * Real.log (B k * X * (B k)ᵀ).det) A := by
      have hk_cont : ∀ k : Fin m,
          ContinuousAt (fun X => u k * Real.log (B k * X * (B k)ᵀ).det) A := fun k => by
        have hmul_cont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => B k * X * (B k)ᵀ) :=
          continuous_pi fun i => continuous_pi fun j => by
            simp only [Matrix.mul_apply]
            have hc : ∀ a b : Fin n, Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => X a b) :=
              fun a b => (continuous_apply b).comp (continuous_apply a)
            fun_prop
        have hdetB : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => (B k * X * (B k)ᵀ).det) :=
          Continuous.matrix_det hmul_cont
        exact continuousAt_const.mul
          (ContinuousAt.comp (g := Real.log) (f := fun X => (B k * X * (B k)ᵀ).det)
            (Real.continuousAt_log (ne_of_gt (conj_posDef_of_surjective (hsurj k) hA).det_pos))
            hdetB.continuousAt)
      fun_prop
    exact h2.sub h1
  -- `Φ` is bounded below on `T1` (otherwise a sequence with `Φ (A_s) ≤ -s` contradicts
  -- `hcoercive`).
  have hbdd : BddBelow (Φ '' T1) := by
    by_contra hnot
    rw [bddBelow_def] at hnot; push Not at hnot
    have hex : ∀ s : ℕ, ∃ A ∈ T1, Φ A < -(s : ℝ) := fun s => by
      obtain ⟨y, ⟨A, hAT1, rfl⟩, hlt⟩ := hnot (-(s : ℝ))
      exact ⟨A, hAT1, hlt⟩
    choose Aseq hAseq_mem hAseq_lt using hex
    obtain ⟨Astar, hAstar_mem, φ, hφ_mono, hφ_lim⟩ :=
      hcoercive Aseq 0 hAseq_mem (fun s => by linarith [hAseq_lt s])
    have hlim_val : Tendsto (fun s => Φ (Aseq (φ s))) atTop (𝓝 (Φ Astar)) :=
      (hΦ_cont Astar hAstar_mem.1).tendsto.comp hφ_lim
    have hbot : Tendsto (fun s => Φ (Aseq (φ s))) atTop atBot :=
      Filter.tendsto_atBot_mono (fun s => (hAseq_lt (φ s)).le)
        (Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    have hev1 := hlim_val.eventually (Ioi_mem_nhds (show Φ Astar - 1 < Φ Astar by linarith))
    have hev2 := hbot.eventually (Filter.Iic_mem_atBot (Φ Astar - 1))
    obtain ⟨s, hs1, hs2⟩ := (hev1.and hev2).exists
    linarith
  -- Minimize `Φ` over `T1` by taking a minimizing sequence and applying `hcoercive`.
  set infΦ : ℝ := sInf (Φ '' T1)
  have hne_img : (Φ '' T1).Nonempty := ⟨Φ _, _, hI_mem, rfl⟩
  have hseq_min : ∀ s : ℕ, ∃ A ∈ T1, Φ A < infΦ + 1 / ((s : ℝ) + 1) := fun s => by
    have hpos_eps : (0 : ℝ) < 1 / ((s : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨A, hAT1, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne_img
      (show infΦ < infΦ + 1 / ((s : ℝ) + 1) by linarith)
    exact ⟨A, hAT1, hlt⟩
  choose Aseq hAseq_mem hAseq_lt using hseq_min
  obtain ⟨Astar, hAstar_mem, φ, hφ_mono, hφ_lim⟩ := hcoercive Aseq (infΦ + 1) hAseq_mem
    (fun s => by
      have h1 : (1 : ℝ) / ((s : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [hAseq_lt s])
  have hAstar_min_T1 : ∀ A ∈ T1, Φ Astar ≤ Φ A := fun A hA => by
    have hlim_val : Tendsto (fun s => Φ (Aseq (φ s))) atTop (𝓝 (Φ Astar)) :=
      (hΦ_cont Astar hAstar_mem.1).tendsto.comp hφ_lim
    have hlim_rhs : Tendsto (fun s => infΦ + 1 / ((φ s : ℝ) + 1)) atTop (𝓝 infΦ) := by
      simpa [Function.comp_def, add_zero] using (tendsto_const_nhds (x := infΦ)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    have hle_inf : Φ Astar ≤ infΦ :=
      le_of_tendsto_of_tendsto hlim_val hlim_rhs
        (Filter.Eventually.of_forall fun s => (hAseq_lt (φ s)).le)
    exact hle_inf.trans (csInf_le hbdd ⟨A, hA, rfl⟩)
  -- By scale invariance, `Astar` is a global minimizer on ALL positive definite matrices!
  have hAstar_min_all : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef → Φ Astar ≤ Φ A := fun A hA => by
    have htr_pos : 0 < A.trace := by
      obtain ⟨_, lam, _, _, _, hpos, _, htr, _⟩ := exists_antitone_spectral_decomp hA
      rw [htr]
      exact Finset.sum_pos (fun i _ => hpos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hmem' : (A.trace⁻¹ • A) ∈ T1 := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
              Matrix.transpose_smul]
            congr 1
            simpa [Matrix.IsHermitian] using hA.isHermitian,
          fun x hx => by
            simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
            exact mul_pos (inv_pos.mpr htr_pos)
              (by simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx)⟩
      · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt htr_pos)]
    rw [← hΦ_scale (inv_pos.mpr htr_pos) hA]
    exact hAstar_min_T1 _ hmem'
  -- First-order optimality along `Astar + t • H` for `H := (∑ u_k B_kᵀ (B_k A* B_kᵀ)⁻¹ B_k) -
  -- (A*)⁻¹`.
  let H : Matrix (Fin n) (Fin n) ℝ :=
    (∑ k : Fin m, u k • ((B k)ᵀ * (B k * Astar * (B k)ᵀ)⁻¹ * B k)) - Astar⁻¹
  have hAstar_sym : Astarᵀ = Astar := by
    simpa [Matrix.IsHermitian] using hAstar_mem.1.isHermitian
  have hH_sym : Hᵀ = H := by
    dsimp only [H]
    rw [Matrix.transpose_sub, Matrix.transpose_sum, Matrix.transpose_nonsing_inv, hAstar_sym]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv]
    have hBsym : (B k * Astar * (B k)ᵀ)ᵀ = B k * Astar * (B k)ᵀ := by
      simpa [Matrix.IsHermitian] using
        (conj_posDef_of_surjective (hsurj k) hAstar_mem.1).isHermitian
    rw [hBsym]
    simp only [Matrix.mul_assoc]
  have hderiv0 : HasDerivAt (fun t : ℝ => Φ (Astar + t • H)) ((H * H).trace) 0 := by
    have hdetA : HasDerivAt (fun t : ℝ => (Astar + t • H).det)
        (Astar.det * (Astar⁻¹ * H).trace) 0 := by
      have h1 := Matrix.hasDerivAt_det_of_entries (A := fun t : ℝ => Astar + t • H) (A' := H) (t :=
        0)
        (fun i j => by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H i j)).const_add (Astar i j))
        (by simpa using isUnit_iff_ne_zero.mpr (ne_of_gt hAstar_mem.1.det_pos))
      simpa using h1
    have hlogA : HasDerivAt (fun t : ℝ => Real.log (Astar + t • H).det)
        ((Astar⁻¹ * H).trace) 0 := by
      have h1 := hdetA.log (by simpa using ne_of_gt hAstar_mem.1.det_pos)
      have hne : Astar.det ≠ 0 := ne_of_gt hAstar_mem.1.det_pos
      simpa [mul_div_cancel_left₀ _ hne] using h1
    have hlogB : ∀ k : Fin m,
        HasDerivAt (fun t : ℝ => u k * Real.log (B k * (Astar + t • H) * (B k)ᵀ).det)
          (u k * ((B k * Astar * (B k)ᵀ)⁻¹ * (B k * H * (B k)ᵀ)).trace) 0 := fun k => by
      have hlin : ∀ t : ℝ, B k * (Astar + t • H) * (B k)ᵀ =
          B k * Astar * (B k)ᵀ + t • (B k * H * (B k)ᵀ) := fun t => by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp_rw [hlin]
      have hBA_pos := (conj_posDef_of_surjective (hsurj k) hAstar_mem.1).det_pos
      have hdetB := Matrix.hasDerivAt_det_of_entries
        (A := fun t : ℝ => B k * Astar * (B k)ᵀ + t • (B k * H * (B k)ᵀ))
        (A' := B k * H * (B k)ᵀ) (t := 0)
        (fun i j => by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((B k * H * (B k)ᵀ) i j)).const_add
            ((B k * Astar * (B k)ᵀ) i j))
        (by simpa using isUnit_iff_ne_zero.mpr (ne_of_gt hBA_pos))
      simp only [zero_smul, add_zero] at hdetB
      have hlog := hdetB.log (by simpa using ne_of_gt hBA_pos)
      have hne : (B k * Astar * (B k)ᵀ).det ≠ 0 := ne_of_gt hBA_pos
      have hlog' : HasDerivAt
          (fun t : ℝ => Real.log (B k * Astar * (B k)ᵀ + t • (B k * H * (B k)ᵀ)).det)
          (((B k * Astar * (B k)ᵀ)⁻¹ * (B k * H * (B k)ᵀ)).trace) 0 := by
        simpa [mul_div_cancel_left₀ _ hne] using hlog
      exact hlog'.const_mul (u k)
    have hfull := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hlogB k).sub hlogA
    have htr_eq : (∑ k : Fin m, u k * ((B k * Astar * (B k)ᵀ)⁻¹ * (B k * H * (B k)ᵀ)).trace) -
        (Astar⁻¹ * H).trace = (H * H).trace := by
      have hcyc : ∀ k : Fin m,
          u k * ((B k * Astar * (B k)ᵀ)⁻¹ * (B k * H * (B k)ᵀ)).trace =
            ((u k • ((B k)ᵀ * (B k * Astar * (B k)ᵀ)⁻¹ * B k)) * H).trace := fun k => by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        congr 1
        calc ((B k * Astar * (B k)ᵀ)⁻¹ * (B k * H * (B k)ᵀ)).trace
            = (((B k * Astar * (B k)ᵀ)⁻¹ * B k * H) * (B k)ᵀ).trace := by
                simp only [Matrix.mul_assoc]
          _ = ((B k)ᵀ * ((B k * Astar * (B k)ᵀ)⁻¹ * B k * H)).trace := Matrix.trace_mul_comm _ _
          _ = ((B k)ᵀ * (B k * Astar * (B k)ᵀ)⁻¹ * B k * H).trace := by
                simp only [Matrix.mul_assoc]
      simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, ← Matrix.trace_sub, ← Matrix.sub_mul]
      rfl
    rw [htr_eq] at hfull
    exact hfull
  have hloc_min : IsLocalMin (fun t : ℝ => Φ (Astar + t • H)) 0 := by
    filter_upwards [eventually_posDef_add_smul hAstar_mem.1 hH_sym] with t ht
    simpa using hAstar_min_all (Astar + t • H) ht
  have htr_zero : (H * H).trace = 0 := by
    have h := hloc_min.deriv_eq_zero
    rwa [hderiv0.deriv] at h
  have hH_zero : H = 0 := by
    have hsum_sq : ∑ i : Fin n, ∑ j : Fin n, H i j ^ 2 = 0 := by
      have h1 : (H * H).trace = ∑ i : Fin n, ∑ j : Fin n, H i j ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hj : H j i = H i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hH_sym i) j
        rw [hj, sq]
      rwa [h1] at htr_zero
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg (H a b)).mp hsum_sq i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (H i b)).mp hi j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  exact ⟨Astar, hAstar_mem.1, (sub_eq_zero.mp hH_zero).symm⟩

/-- **Simple Brascamp–Lieb finiteness**: every simple BL-datum has a finite Brascamp–Lieb bound. -/
theorem simple_brascampLieb_finite {n m : ℕ} {r : Fin m → ℕ}
    (hn : 1 ≤ n)
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ)
    (u : Fin m → ℝ)
    (hu : ∀ k, 0 ≤ u k)
    (hsurj : ∀ k, Function.Surjective (B k).mulVecLin)
    (hscale : (n : ℝ) = ∑ k : Fin m, (r k : ℝ) * u k)
    (hsimple : ∀ V : Submodule ℝ (Fin n → ℝ), V ≠ ⊥ → V ≠ ⊤ →
      (Module.finrank ℝ V : ℝ) <
        ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ)) :
    ∃ C : ℝ≥0, IsBrascampLiebBound (fun k => (B k).mulVecLin) u (C : ℝ≥0∞) := by
  obtain ⟨A, hA_pd, hA_crit⟩ := simple_bl_exists_geometric_scaling hn B u hu hsurj hscale hsimple
  obtain ⟨C_gl, hC_eq⟩ := hA_pd.exists_generalLinearGroup_mul_transpose_eq
  let C : Matrix (Fin n) (Fin n) ℝ := (C_gl : Matrix (Fin n) (Fin n) ℝ)
  have hC_det : C.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det C).mp C_gl.isUnit |>.ne_zero
  choose Ck_gl hCk_eq using fun k : Fin m =>
    (conj_posDef_of_surjective (hsurj k) hA_pd).exists_generalLinearGroup_mul_transpose_eq
  let Ck (k : Fin m) : Matrix (Fin (r k)) (Fin (r k)) ℝ :=
    (Ck_gl k : Matrix (Fin (r k)) (Fin (r k)) ℝ)
  have hCk_det : ∀ k, (Ck k).det ≠ 0 := fun k =>
    (Matrix.isUnit_iff_isUnit_det (Ck k)).mp (Ck_gl k).isUnit |>.ne_zero
  let Btilde (k : Fin m) : Matrix (Fin (r k)) (Fin n) ℝ := (Ck k)⁻¹ * B k * C
  have horth : ∀ k, Btilde k * (Btilde k)ᵀ = 1 := fun k => by
    have hCk_u : IsUnit (Ck k).det := isUnit_iff_ne_zero.mpr (hCk_det k)
    have hCkT_u : IsUnit (Ck k)ᵀ.det := by simpa [Matrix.det_transpose] using hCk_u
    calc Btilde k * (Btilde k)ᵀ
        = (Ck k)⁻¹ * (B k * (C * Cᵀ) * (B k)ᵀ) * ((Ck k)⁻¹)ᵀ := by
            simp only [Btilde, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Ck k)⁻¹ * (Ck k * (Ck k)ᵀ) * ((Ck k)ᵀ)⁻¹ := by
            rw [hC_eq, hCk_eq k, Matrix.transpose_nonsing_inv]
      _ = ((Ck k)⁻¹ * Ck k) * ((Ck k)ᵀ * ((Ck k)ᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ hCk_u, Matrix.mul_nonsing_inv _ hCkT_u, Matrix.one_mul]
  have hframe : ∑ k : Fin m, u k • ((Btilde k)ᵀ * Btilde k) = 1 := by
    have hC_u : IsUnit C.det := isUnit_iff_ne_zero.mpr hC_det
    have hCT_u : IsUnit Cᵀ.det := by simpa [Matrix.det_transpose] using hC_u
    have hA_inv : A⁻¹ = (Cᵀ)⁻¹ * C⁻¹ := by
      have h1 : (C * Cᵀ)⁻¹ = (Cᵀ)⁻¹ * C⁻¹ := by
        rw [Matrix.mul_inv_rev]
      rw [← hC_eq]
      exact h1
    have hCk_inv : ∀ k, ((Ck k)⁻¹)ᵀ * (Ck k)⁻¹ = (B k * A * (B k)ᵀ)⁻¹ := fun k => by
      have h1 : (Ck k * (Ck k)ᵀ)⁻¹ = ((Ck k)ᵀ)⁻¹ * (Ck k)⁻¹ := by
        rw [Matrix.mul_inv_rev]
      rw [← hCk_eq k, h1, Matrix.transpose_nonsing_inv]
    have hterm : ∀ k : Fin m,
        u k • ((Btilde k)ᵀ * Btilde k) =
          Cᵀ * (u k • ((B k)ᵀ * (B k * A * (B k)ᵀ)⁻¹ * B k)) * C := fun k => by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc (Btilde k)ᵀ * Btilde k
          = Cᵀ * (B k)ᵀ * (((Ck k)⁻¹)ᵀ * (Ck k)⁻¹) * B k * C := by
              simp only [Btilde, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Cᵀ * ((B k)ᵀ * (B k * A * (B k)ᵀ)⁻¹ * B k) * C := by
              rw [hCk_inv k]; simp only [Matrix.mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← hA_crit, hA_inv]
    calc Cᵀ * ((Cᵀ)⁻¹ * C⁻¹) * C
        = (Cᵀ * (Cᵀ)⁻¹) * (C⁻¹ * C) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hCT_u, Matrix.nonsing_inv_mul _ hC_u, Matrix.one_mul]
  have hgeom := geometric_brascampLieb_bound hu horth hframe
  let K_val : ℝ := |C.det| * ∏ k : Fin m, (|(Ck k).det|⁻¹) ^ (u k)
  have hK_nn : 0 ≤ K_val := mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (inv_nonneg.mpr (abs_nonneg _)) _)
  refine ⟨⟨K_val, hK_nn⟩, fun f hf => ?_⟩
  let ftilde (k : Fin m) (y : Fin (r k) → ℝ) : ℝ≥0 := f k (Ck k *ᵥ y)
  have hft_meas : ∀ k, Measurable (ftilde k) := fun k =>
    (hf k).comp (Ck k).mulVecLin.continuous_of_finiteDimensional.measurable
  have hbound := hgeom ftilde hft_meas
  rw [one_mul] at hbound
  have hCk_u : ∀ k, IsUnit (Ck k).det := fun k => isUnit_iff_ne_zero.mpr (hCk_det k)
  have hlhs_comp : ∀ x : Fin n → ℝ,
      ∏ k : Fin m, ((ftilde k (Btilde k *ᵥ x) : ℝ≥0∞)) ^ (u k) =
        ∏ k : Fin m, ((f k (B k *ᵥ (C *ᵥ x)) : ℝ≥0∞)) ^ (u k) := fun x =>
    Finset.prod_congr rfl fun k _ => by
      dsimp only [ftilde, Btilde]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc (Ck k),
        ← Matrix.mul_assoc (Ck k), Matrix.mul_nonsing_inv _ (hCk_u k), Matrix.one_mul,
        ← Matrix.mulVec_mulVec]
  have hlhs_meas : Measurable (fun x : Fin n →
    ℝ => ∏ k : Fin m, ((f k (B k *ᵥ x) : ℝ≥0∞)) ^ (u k)) :=
    Finset.measurable_prod _ fun k _ =>
      ((ENNReal.continuous_coe.measurable.comp (hf k)).comp
        (B k).mulVecLin.continuous_of_finiteDimensional.measurable).pow_const (u k)
  have hlhs_eq : ∫⁻ x : Fin n → ℝ, ∏ k : Fin m, ((ftilde k (Btilde k *ᵥ x) : ℝ≥0∞)) ^ (u k) =
      ENNReal.ofReal |C.det|⁻¹ *
        ∫⁻ x : Fin n → ℝ, ∏ k : Fin m, ((f k (B k *ᵥ x) : ℝ≥0∞)) ^ (u k) := by
    simp_rw [hlhs_comp]
    exact lintegral_comp_mulVec_of_det_ne_zero hC_det hlhs_meas
  have hrhs_eq : ∀ k : Fin m,
      ∫⁻ y : Fin (r k) → ℝ, (ftilde k y : ℝ≥0∞) =
        ENNReal.ofReal |(Ck k).det|⁻¹ * ∫⁻ y : Fin (r k) → ℝ, (f k y : ℝ≥0∞) := fun k =>
    lintegral_comp_mulVec_of_det_ne_zero (hCk_det k) (ENNReal.continuous_coe.measurable.comp (hf k))
  dsimp only [Matrix.mulVecLin_apply] at hbound ⊢
  rw [hlhs_eq] at hbound
  simp_rw [hrhs_eq, ENNReal.mul_rpow_of_nonneg _ _ (hu _), Finset.prod_mul_distrib] at hbound
  have hmul_C := mul_le_mul' (le_refl (ENNReal.ofReal |C.det|)) hbound
  have hcancel : ENNReal.ofReal |C.det| * ENNReal.ofReal |C.det|⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (abs_ne_zero.mpr hC_det),
      ENNReal.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul, ← mul_assoc] at hmul_C
  let K_nn : ℝ≥0 := ⟨K_val, hK_nn⟩
  have hK_coe : (K_nn : ℝ≥0∞) =
      ENNReal.ofReal |C.det| * ∏ k : Fin m, (ENNReal.ofReal |(Ck k).det|⁻¹) ^ (u k) := by
    have h1 : (K_nn : ℝ≥0∞) = ENNReal.ofReal K_val := (ENNReal.ofReal_eq_coe_nnreal hK_nn).symm
    rw [h1]
    dsimp only [K_val]
    rw [ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_prod_of_nonneg fun k _ => Real.rpow_nonneg (inv_nonneg.mpr (abs_nonneg _)) _]
    congr 1
    refine Finset.prod_congr rfl fun k _ =>
      (ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (abs_nonneg _)) (hu k)).symm
  rw [← hK_coe] at hmul_C
  exact hmul_C

end CoercivityAndScaling

end Papers.arxiv_2608_13972
