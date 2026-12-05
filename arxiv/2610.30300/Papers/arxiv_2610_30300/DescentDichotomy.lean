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

public import Papers.arxiv_2610_30300.BlockedTailExclusion

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Perturbed KKT System, Hoffman Error Bound, and MSD Dichotomy

Formalization of the sufficient-decrease eigenvalue form, perturbed KKT and residual polyhedra,
Hoffman quadratic error bound, minimal selection descent (MSD) dichotomy and recession
certificate, and the two-dimensional unboundedness counterexample from Section 5.1 and
Appendix B.3.3 of Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon (`arXiv:2610.30300`).

## Main declarations

- Eigenvalue sufficient decrease (Section 5.1): `lem_sufficient_decrease_eigenvalues`,
  `lem_sufficient_decrease_eigenvalues_real`.
- Perturbed KKT system and residual polyhedra (Appendix B.3.3): `msdKKTSet`, `msdResidualSet`,
  `perturbed_kkt`, `isClosed_msdResidualSet`, `msdKKTSet_nonempty_iff_zero_mem`,
  `neg_slowDirection_mem_msdResidualSet`, `neg_slowDirection_mem_msdResidualSet_nnlsSolLI`,
  `isQPOptimal_of_mem_msdKKTSet`, `mem_msdKKTSet_of_isQPOptimal`.
- Hoffman error bound (Appendix B.3.3): `lem_hoffman_error_bound`.
- MSD dichotomy, recession certificate, and unboundedness counterexample (Section 5.1,
  Appendix B.3.3): `recession_certificate_of_msdStep_eq_top`, `prop_descent_dichotomy`,
  `rem_unbounded_detection`.

## Source correspondence

Read against `sections/3_main-results_III.tex` (lines 12–51) and
`sections/B_appendix_proofs.tex` (lines 775–826) in `arXiv:2610.30300`:
- `\label{lem:sufficient_decrease}`, `\label{eq:sufficient_decrease}`:
  `lem_sufficient_decrease_eigenvalues`, `lem_sufficient_decrease_eigenvalues_real` (extending
  `lem_sufficient_decrease` and `lem_sufficient_decrease_real` via `opNormMat_eq_sup_eigenvalues`).
- `\label{app:proof_descent_psd}`, `\label{eq:perturbed_kkt}`: `msdKKTSet`, `msdResidualSet`,
  `perturbed_kkt`, `isClosed_msdResidualSet`, `msdKKTSet_nonempty_iff_zero_mem`,
  `neg_slowDirection_mem_msdResidualSet`, `isQPOptimal_of_mem_msdKKTSet`.
- `\label{lem:hoffman_error_bound}`, `\label{eq:hoffman_error_bound}`: `lem_hoffman_error_bound`.
- `\label{prop:descent_dichotomy}`, `\label{eq:recession_certificate}`:
  `recession_certificate_of_msdStep_eq_top`, `prop_descent_dichotomy`.
- `\label{rem:unbounded_detection}`: `rem_unbounded_detection`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace Metric Set
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

/-! ### Private helpers -/

private lemma inner_transpose_submatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (s : EuclideanSpace ℝ J) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪(submatrixRows A J)ᵀ.toEuclideanLin s, v⟫_ℝ =
      ⟪s, (submatrixRows A J).toEuclideanLin v⟫_ℝ := by
  have hadj : LinearMap.adjoint (submatrixRows A J).toEuclideanLin =
      (submatrixRows A J)ᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← hadj, LinearMap.adjoint_inner_left]

private lemma tendsto_atBot_of_antitone_of_not_bddBelow {f : ℕ → ℝ} (hanti : Antitone f)
    (hunbdd : ¬ BddBelow (Set.range f)) : Tendsto f atTop atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  have hex : ∃ k : ℕ, f k < M := by
    by_contra h
    push Not at h
    exact hunbdd ⟨M, by rintro _ ⟨k, rfl⟩; exact h k⟩
  obtain ⟨k₀, hk₀⟩ := hex
  exact Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ (hanti hk).trans hk₀.le⟩

/-! ### Sufficient decrease in terms of the largest eigenvalue -/

section SufficientDecreaseEigenvalues
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c x : EuclideanSpace ℝ (Fin n)}

/-- Extended-real sufficient decrease written directly in terms of the largest eigenvalue `λ_max`
of SPSD `Q`. -/
theorem lem_sufficient_decrease_eigenvalues [NeZero n] (hQ : Q.PosSemidef)
    (hx : x ∈ qpPolyhedron A b) (hd : slowDirection Q A b c x ≠ 0)
    (hfin : msdStep Q A b c x ≠ ⊤) :
    let lamMax : ℝ := Finset.univ.sup' Finset.univ_nonempty hQ.1.eigenvalues
    quadFun Q c (msdNext Q A b c x) ≤
      quadFun Q c x -
        (min (deltaFeas Q A b c x) ((1 : ℝ≥0∞) / ENNReal.ofReal lamMax)).toReal *
          ‖slowDirection Q A b c x‖ ^ 2 / 2 := by
  dsimp only
  rw [← opNormMat_eq_sup_eigenvalues hQ]
  exact lem_sufficient_decrease hQ hx hd hfin

/-- Real-valued sufficient decrease in terms of `λ_max` when `0 < λ_max` and
`deltaFeas Q A b c x ≠ ⊤`. -/
theorem lem_sufficient_decrease_eigenvalues_real [NeZero n] (hQ : Q.PosSemidef)
    (hlam : 0 < Finset.univ.sup' Finset.univ_nonempty hQ.1.eigenvalues)
    (hx : x ∈ qpPolyhedron A b) (hd : slowDirection Q A b c x ≠ 0)
    (hfeas : deltaFeas Q A b c x ≠ ⊤) :
    let lamMax : ℝ := Finset.univ.sup' Finset.univ_nonempty hQ.1.eigenvalues
    quadFun Q c (msdNext Q A b c x) ≤
      quadFun Q c x -
        min (deltaFeas Q A b c x).toReal (1 / lamMax) *
          ‖slowDirection Q A b c x‖ ^ 2 / 2 := by
  dsimp only
  rw [← opNormMat_eq_sup_eigenvalues hQ] at hlam ⊢
  exact lem_sufficient_decrease_real hQ hlam hx hd hfeas

end SufficientDecreaseEigenvalues

/-! ### Perturbed KKT system, exact KKT sets `Υ_J`, and residual polyhedra `D_J` -/

section PerturbedKKT
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c x : EuclideanSpace ℝ (Fin n)} {J : Finset (Fin m)}

/-- Exact KKT solution set `Υ_J` for an active index set `J : Finset (Fin m)`: all
`(y, s) ∈ ℝⁿ × ℝ^{|J|}` satisfying `A y ≤ b`, `A_J y = b_J`, `s ≥ 0`, and `∇f(y) + A_Jᵀ s = 0`. -/
def msdKKTSet (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n) × (J → ℝ)) :=
  {p | p.1 ∈ qpPolyhedron A b ∧ (∀ j : J, (A *ᵥ p.1.ofLp) j.1 = b j.1) ∧
    (∀ j : J, 0 ≤ p.2 j) ∧
    quadGrad Q c p.1 + (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 p.2) = 0}

theorem msdKKTSet_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin m)) :
    msdKKTSet Q A b c J =
      {p | p.1 ∈ qpPolyhedron A b ∧ (∀ j : J, (A *ᵥ p.1.ofLp) j.1 = b j.1) ∧
        (∀ j : J, 0 ≤ p.2 j) ∧
        quadGrad Q c p.1 + (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 p.2) = 0} := by
  rfl

@[simp, grind =]
theorem mem_msdKKTSet_iff {y : EuclideanSpace ℝ (Fin n)} {s : J → ℝ} :
    (y, s) ∈ msdKKTSet Q A b c J ↔
      y ∈ qpPolyhedron A b ∧ (∀ j : J, (A *ᵥ y.ofLp) j.1 = b j.1) ∧ (∀ j : J, 0 ≤ s j) ∧
        quadGrad Q c y + (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 s) = 0 := by
  rfl

/-- Stationarity residual set `D_J`: all vectors `∇f(y) + A_Jᵀ s` attainable by `(y, s)`
satisfying `A y ≤ b`, `A_J y = b_J`, and `s ≥ 0`. -/
def msdResidualSet (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {r | ∃ (y : EuclideanSpace ℝ (Fin n)) (s : J → ℝ),
    y ∈ qpPolyhedron A b ∧ (∀ j : J, (A *ᵥ y.ofLp) j.1 = b j.1) ∧ (∀ j : J, 0 ≤ s j) ∧
    r = quadGrad Q c y + (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 s)}

theorem msdResidualSet_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin m)) :
    msdResidualSet Q A b c J =
      {r | ∃ (y : EuclideanSpace ℝ (Fin n)) (s : J → ℝ),
        y ∈ qpPolyhedron A b ∧ (∀ j : J, (A *ᵥ y.ofLp) j.1 = b j.1) ∧ (∀ j : J, 0 ≤ s j) ∧
        r = quadGrad Q c y + (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 s)} := by
  rfl

@[simp, grind =]
theorem mem_msdResidualSet_iff {r : EuclideanSpace ℝ (Fin n)} :
    r ∈ msdResidualSet Q A b c J ↔
      ∃ (y : EuclideanSpace ℝ (Fin n)) (s : J → ℝ),
        y ∈ qpPolyhedron A b ∧ (∀ j : J, (A *ᵥ y.ofLp) j.1 = b j.1) ∧ (∀ j : J, 0 ≤ s j) ∧
        r = quadGrad Q c y + (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 s) := by
  rfl

/-- Perturbed KKT system: at any feasible `x` and `(LI)` NNLS solution
`p` with `J = activeSet p`, the pair `(x, lsMultiplier Q A c x J)` satisfies `A x ≤ b`,
`A_J x = b_J`, `p_J ≥ 0`, and `∇f(x) + A_Jᵀ p_J = -d(x)`. -/
theorem perturbed_kkt (hx : x ∈ qpPolyhedron A b) {p : Fin m → ℝ}
    (hp : IsLINNLSSolution Q A b c x p) :
    let J := activeSet p
    let s := lsMultiplier Q A c x J
    x ∈ qpPolyhedron A b ∧
      (∀ j : J, (A *ᵥ x.ofLp) j.1 = b j.1) ∧
      (∀ j : J, 0 ≤ s j) ∧
      quadGrad Q c x + (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 s) =
        -slowDirection Q A b c x := by
  dsimp only
  have hp' := isLINNLSSolution_iff.mp hp
  have hp_feas := (isNNLSSolution_iff.mp hp'.1).1
  refine ⟨hx, fun j ↦
      mem_equicorrelationSet_iff.mp (activeSet_subset_equicorrelationSet hp_feas j.2),
    fun j ↦ ?_, ?_⟩
  · rw [← nnls_explicit_formula hx hp j]
    exact (isNNLSFeasible_iff.mp hp_feas).1 j.1
  · have hdecomp := neg_quadGrad_eq_neg_nullProj_add_lsMultiplier hp'.2 Q c x
    rw [← slowDirection_eq_neg_nullProj_quadGrad hx hp] at hdecomp
    calc quadGrad Q c x +
            (submatrixRows A (activeSet p))ᵀ.toEuclideanLin
              (WithLp.toLp 2 (lsMultiplier Q A c x (activeSet p)))
        = -(-quadGrad Q c x) +
            (submatrixRows A (activeSet p))ᵀ.toEuclideanLin
              (WithLp.toLp 2 (lsMultiplier Q A c x (activeSet p))) := by abel
      _ = -(slowDirection Q A b c x +
            (submatrixRows A (activeSet p))ᵀ.toEuclideanLin
              (WithLp.toLp 2 (lsMultiplier Q A c x (activeSet p)))) +
            (submatrixRows A (activeSet p))ᵀ.toEuclideanLin
              (WithLp.toLp 2 (lsMultiplier Q A c x (activeSet p))) := by rw [hdecomp]
      _ = -slowDirection Q A b c x := by abel

/-- Closedness of the residual polyhedron image: `msdResidualSet Q A b c J` is closed in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_msdResidualSet (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin m)) :
    IsClosed (msdResidualSet Q A b c J) := by
  let W := (Fin n → ℝ) × (J → ℝ) × ℝ
  let Z := (Fin n → ℝ) × ℝ
  let φ : Fin m ⊕ J ⊕ J ⊕ Unit → Module.Dual ℝ W
    | Sum.inl i =>
        { toFun := fun w ↦ w.2.2 * b i - (A *ᵥ w.1) i
          map_add' := fun u v ↦ by
            change (u.2.2 + v.2.2) * b i - (A *ᵥ (u.1 + v.1)) i =
              (u.2.2 * b i - (A *ᵥ u.1) i) + (v.2.2 * b i - (A *ᵥ v.1) i)
            rw [Matrix.mulVec_add, Pi.add_apply]; ring
          map_smul' := fun r u ↦ by
            change (r * u.2.2) * b i - (A *ᵥ (r • u.1)) i = r * (u.2.2 * b i - (A *ᵥ u.1) i)
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring }
    | Sum.inr (Sum.inl j) =>
        { toFun := fun w ↦ (A *ᵥ w.1) j.1 - w.2.2 * b j.1
          map_add' := fun u v ↦ by
            change (A *ᵥ (u.1 + v.1)) j.1 - (u.2.2 + v.2.2) * b j.1 =
              ((A *ᵥ u.1) j.1 - u.2.2 * b j.1) + ((A *ᵥ v.1) j.1 - v.2.2 * b j.1)
            rw [Matrix.mulVec_add, Pi.add_apply]; ring
          map_smul' := fun r u ↦ by
            change (A *ᵥ (r • u.1)) j.1 - (r * u.2.2) * b j.1 =
              r * ((A *ᵥ u.1) j.1 - u.2.2 * b j.1)
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring }
    | Sum.inr (Sum.inr (Sum.inl j)) =>
        { toFun := fun w ↦ w.2.1 j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    | Sum.inr (Sum.inr (Sum.inr ())) =>
        { toFun := fun w ↦ w.2.2
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
  let K_hom : PointedCone ℝ W :=
    PointedCone.dual (LinearMap.id : Module.Dual ℝ W →ₗ[ℝ] Module.Dual ℝ W) (Set.range φ)
  have hK_fg : K_hom.FG :=
    (PointedCone.DualFG.dual_of_finite (p := (LinearMap.id : Module.Dual ℝ W →ₗ[ℝ] Module.Dual ℝ W))
      (Set.finite_range φ)).fg
  let T : W →ₗ[ℝ] Z :=
    { toFun := fun w ↦ (Q *ᵥ w.1 + (submatrixRows A J)ᵀ *ᵥ w.2.1 + w.2.2 • c.ofLp, w.2.2)
      map_add' := fun u v ↦ by
        refine Prod.ext (funext fun k ↦ ?_) rfl
        change (Q *ᵥ (u.1 + v.1) + (submatrixRows A J)ᵀ *ᵥ (u.2.1 + v.2.1) +
            (u.2.2 + v.2.2) • c.ofLp) k =
          ((Q *ᵥ u.1 + (submatrixRows A J)ᵀ *ᵥ u.2.1 + u.2.2 • c.ofLp) +
            (Q *ᵥ v.1 + (submatrixRows A J)ᵀ *ᵥ v.2.1 + v.2.2 • c.ofLp)) k
        simp only [Matrix.mulVec_add, add_smul, Pi.add_apply]; ring
      map_smul' := fun r u ↦ by
        refine Prod.ext (funext fun k ↦ ?_) rfl
        change (Q *ᵥ (r • u.1) + (submatrixRows A J)ᵀ *ᵥ (r • u.2.1) +
            (r * u.2.2) • c.ofLp) k =
          r * (Q *ᵥ u.1 + (submatrixRows A J)ᵀ *ᵥ u.2.1 + u.2.2 • c.ofLp) k
        simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring }
  let C : PointedCone ℝ Z := K_hom.map T
  have hC_fg : C.FG := hK_fg.map (T.restrictScalars ℝ≥0)
  have hC_cl : IsClosed (C : Set Z) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨f, hfC, hfz⟩ := hC_fg.exists_cone_dual_nonneg_and_lt_zero (show z ∉ C from hz)
    have hopen : IsOpen {w : Z | f w < 0} :=
      isOpen_lt f.continuous_of_finiteDimensional continuous_const
    exact Filter.mem_of_superset (hopen.mem_nhds hfz) fun w hw hwC ↦ not_le_of_gt hw (hfC w hwC)
  let g : EuclideanSpace ℝ (Fin n) → Z := fun r ↦ (r.ofLp, (1 : ℝ))
  have hg_cont : Continuous g :=
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.prodMk continuous_const
  have hpre : msdResidualSet Q A b c J = g ⁻¹' (C : Set Z) := by
    ext r
    simp only [mem_msdResidualSet_iff, Set.mem_preimage, SetLike.mem_coe, C]
    constructor
    · rintro ⟨y, s, hy, hyeq, hs, hr⟩
      refine ⟨(y.ofLp, s, (1 : ℝ)), ?_, ?_⟩
      · intro f hf
        rcases hf with ⟨idx, rfl⟩
        rcases idx with i | j | j | ⟨⟩
        · change 0 ≤ 1 * b i - (A *ᵥ y.ofLp) i
          linarith [mem_qpPolyhedron_iff.mp hy i]
        · change 0 ≤ (A *ᵥ y.ofLp) j.1 - 1 * b j.1
          linarith [hyeq j]
        · exact hs j
        · exact zero_le_one
      · refine Prod.ext ?_ rfl
        have hr' := congrArg WithLp.ofLp hr
        simpa [T, g, quadGrad_def, add_assoc, add_comm, add_left_comm] using hr'.symm
    · rintro ⟨⟨y, s, t⟩, hwK, hTw⟩
      have ht : t = 1 := congrArg Prod.snd hTw
      subst ht
      refine ⟨WithLp.toLp 2 y, s, ?_, ?_, ?_, ?_⟩
      · rw [mem_qpPolyhedron_iff]
        intro i
        have hi : 0 ≤ (1 : ℝ) * b i - (A *ᵥ y) i := hwK (Set.mem_range_self (Sum.inl i))
        simpa using sub_nonneg.mp hi
      · intro j
        have hle : (A *ᵥ y) j.1 ≤ b j.1 := by
          have hi : 0 ≤ (1 : ℝ) * b j.1 - (A *ᵥ y) j.1 := hwK (Set.mem_range_self (Sum.inl j.1))
          linarith
        have hge : b j.1 ≤ (A *ᵥ y) j.1 := by
          have hj : 0 ≤ (A *ᵥ y) j.1 - (1 : ℝ) * b j.1 :=
            hwK (Set.mem_range_self (Sum.inr (Sum.inl j)))
          linarith
        exact le_antisymm hle hge
      · intro j
        exact hwK (Set.mem_range_self (Sum.inr (Sum.inr (Sum.inl j))))
      · apply WithLp.ofLp_injective 2
        have hfst := congrArg Prod.fst hTw
        simpa [T, g, quadGrad_def, add_assoc, add_comm, add_left_comm] using hfst.symm
  rw [hpre]
  exact hC_cl.preimage hg_cont

/-- Nonemptiness of the exact KKT set `Υ_J`: `Υ_J` is nonempty if and only if `0 ∈ D_J`. -/
theorem msdKKTSet_nonempty_iff_zero_mem :
    (msdKKTSet Q A b c J).Nonempty ↔ (0 : EuclideanSpace ℝ (Fin n)) ∈ msdResidualSet Q A b c J := by
  constructor
  · rintro ⟨⟨y, s⟩, hy, hyeq, hs, hstat⟩
    exact ⟨y, s, hy, hyeq, hs, hstat.symm⟩
  · rintro ⟨y, s, hy, hyeq, hs, h0⟩
    exact ⟨(y, s), hy, hyeq, hs, h0.symm⟩

/-- Perturbed residual membership: for any feasible `x` and `(LI)` NNLS solution `p`,
`-d(x) ∈ D_{activeSet p}`. -/
theorem neg_slowDirection_mem_msdResidualSet (hx : x ∈ qpPolyhedron A b) {p : Fin m → ℝ}
    (hp : IsLINNLSSolution Q A b c x p) :
    -slowDirection Q A b c x ∈ msdResidualSet Q A b c (activeSet p) := by
  obtain ⟨hxf, hxeq, hs0, hstat⟩ := perturbed_kkt hx hp
  exact ⟨x, lsMultiplier Q A c x (activeSet p), hxf, hxeq, hs0, hstat.symm⟩

/-- Perturbed residual membership for the canonical `(LI)` NNLS selection `nnlsSolLI`. -/
theorem neg_slowDirection_mem_msdResidualSet_nnlsSolLI (hx : x ∈ qpPolyhedron A b) :
    -slowDirection Q A b c x ∈ msdResidualSet Q A b c (activeSet (nnlsSolLI Q A b c x)) :=
  neg_slowDirection_mem_msdResidualSet hx (isLINNLSSolution_nnlsSolLI hx)

/-- Primal optimality from exact KKT membership: for SPSD `Q`, every `(y, s) ∈ Υ_J` yields an
optimal solution `y`. -/
theorem isQPOptimal_of_mem_msdKKTSet (hQ : Q.PosSemidef) {y : EuclideanSpace ℝ (Fin n)}
    {s : J → ℝ} (h : (y, s) ∈ msdKKTSet Q A b c J) : IsQPOptimal Q A b c y := by
  classical
  obtain ⟨hy, hyeq, hs0, hstat⟩ := mem_msdKKTSet_iff.mp h
  let p : Fin m → ℝ := fun i ↦ if hi : i ∈ J then s ⟨i, hi⟩ else 0
  have hp0 : ∀ i : Fin m, 0 ≤ p i := fun i ↦ by
    dsimp [p]; split_ifs with hi
    · exact hs0 ⟨i, hi⟩
    · exact le_rfl
  have hpsupp : ∀ i ∉ equicorrelationSet A b y, p i = 0 := fun i hi ↦ by
    dsimp [p]; split_ifs with hiJ
    · exact absurd (mem_equicorrelationSet_iff.mpr (hyeq ⟨i, hiJ⟩)) hi
    · rfl
  have hp_out : ∀ i ∉ J, p i = 0 := fun i hi ↦ by simp [p, hi]
  have hAt : Aᵀ.toEuclideanLin (WithLp.toLp 2 p) =
      (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 s) := by
    rw [transpose_toEuclideanLin_eq_submatrixRows A J p hp_out]
    congr 2; ext j; simp [p]
  exact (isQPOptimal_iff_exists_multiplier hQ).mpr ⟨hy, p, hp0, hpsupp, by rwa [hAt]⟩

/-- Every optimal solution `x` gives an exact KKT pair `(x, p_J(x)) ∈ Υ_{J(x)}`. -/
theorem mem_msdKKTSet_of_isQPOptimal (hQ : Q.PosSemidef) (hx : IsQPOptimal Q A b c x) :
    (x, lsMultiplier Q A c x (activeSet (nnlsSolLI Q A b c x))) ∈
      msdKKTSet Q A b c (activeSet (nnlsSolLI Q A b c x)) := by
  have hx_feas : x ∈ qpPolyhedron A b := (isQPOptimal_iff.mp hx).1
  have hd0 : slowDirection Q A b c x = 0 :=
    (slowDirection_eq_zero_iff_isQPOptimal hQ hx_feas).mpr hx
  obtain ⟨hxf, hxeq, hs0, hstat⟩ := perturbed_kkt hx_feas (isLINNLSSolution_nnlsSolLI hx_feas)
  exact ⟨hxf, hxeq, hs0, by rw [hstat, hd0, neg_zero]⟩

end PerturbedKKT

/-! ### Hoffman quadratic error bound -/

section HoffmanErrorBound
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c : EuclideanSpace ℝ (Fin n)}

private lemma exists_pos_le_norm_of_zero_notMem_msdResidualSet
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ J : Finset (Fin m),
      (0 : EuclideanSpace ℝ (Fin n)) ∉ msdResidualSet Q A b c J →
      ∀ r ∈ msdResidualSet Q A b c J, ε₀ ≤ ‖r‖ := by
  classical
  have hδ : ∀ J : Finset (Fin m), ∃ δ > 0,
      (0 : EuclideanSpace ℝ (Fin n)) ∉ msdResidualSet Q A b c J →
        ∀ r ∈ msdResidualSet Q A b c J, δ ≤ ‖r‖ := fun J ↦ by
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ msdResidualSet Q A b c J
    · exact ⟨1, zero_lt_one, fun hnot ↦ absurd h0 hnot⟩
    · have hopen : IsOpen (msdResidualSet Q A b c J)ᶜ :=
        (isClosed_msdResidualSet Q A b c J).isOpen_compl
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
      refine ⟨δ, hδ_pos, fun _ r hr ↦ ?_⟩
      by_contra hlt; push Not at hlt
      exact hball (by simpa [Metric.mem_ball, dist_zero_right] using hlt) hr
  choose δ hδ_pos hδ_le using hδ
  let ε₀ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty δ)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun J _ ↦ hδ_pos J)
  refine ⟨ε₀, hε₀_pos, min_le_left _ _, fun J h0 r hr ↦ ?_⟩
  exact (min_le_right _ _).trans ((Finset.inf'_le δ (Finset.mem_univ J)).trans (hδ_le J h0 r hr))

private lemma exists_hoffman_msdKKTSet {J : Finset (Fin m)}
    (hne : (msdKKTSet Q A b c J).Nonempty) :
    ∃ hJ > 0, ∀ (x : EuclideanSpace ℝ (Fin n)) (s : J → ℝ),
      x ∈ qpPolyhedron A b → (∀ j : J, (A *ᵥ x.ofLp) j.1 = b j.1) → (∀ j : J, 0 ≤ s j) →
      ∃ (yHat : EuclideanSpace ℝ (Fin n)) (sHat : J → ℝ),
        (yHat, sHat) ∈ msdKKTSet Q A b c J ∧
        ‖x - yHat‖ ≤
          hJ * ‖quadGrad Q c x + (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 s)‖ := by
  classical
  let E := EuclideanSpace ℝ (Fin n ⊕ J)
  let π₁ : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ WithLp.toLp 2 fun k : Fin n ↦ z.ofLp (Sum.inl k)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let π₂ : E →L[ℝ] EuclideanSpace ℝ J :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ WithLp.toLp 2 fun j : J ↦ z.ofLp (Sum.inr j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let pairE : EuclideanSpace ℝ (Fin n) → (J → ℝ) → E :=
    fun y s ↦ WithLp.toLp 2 (Sum.elim y.ofLp s)
  have hπ₁_pair : ∀ y s, π₁ (pairE y s) = y := fun y s ↦ by
    apply WithLp.ofLp_injective 2; ext k; rfl
  have hπ₂_pair : ∀ y s, (π₂ (pairE y s)).ofLp = s := fun y s ↦ by ext j; rfl
  have hnorm_π₁ : ∀ z : E, ‖π₁ z‖ ≤ ‖z‖ := fun z ↦ by
    have hsq : ‖π₁ z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg z)
  let a : Fin m ⊕ J ⊕ J → E
    | Sum.inl i => pairE (rowVec A i) 0
    | Sum.inr (Sum.inl j) => pairE (-rowVec A j.1) 0
    | Sum.inr (Sum.inr j) => pairE 0 (-Pi.single j (1 : ℝ))
  let rhs : Fin m ⊕ J ⊕ J → ℝ
    | Sum.inl i => b i
    | Sum.inr (Sum.inl j) => -b j.1
    | Sum.inr (Sum.inr _) => 0
  have hinner_a : ∀ (z : E),
      (∀ i : Fin m, ⟪a (Sum.inl i), z⟫_ℝ = (A *ᵥ (π₁ z).ofLp) i) ∧
      (∀ j : J, ⟪a (Sum.inr (Sum.inl j)), z⟫_ℝ = -(A *ᵥ (π₁ z).ofLp) j.1) ∧
      (∀ j : J, ⟪a (Sum.inr (Sum.inr j)), z⟫_ℝ = -(π₂ z).ofLp j) := by
    intro z
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [a, pairE, star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.mulVec,
        ofLp_rowVec]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm (z.ofLp (Sum.inl k)) (A i k)
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [a, pairE, star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.mulVec,
        WithLp.ofLp_neg, Pi.neg_apply, ofLp_rowVec, mul_neg, Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm (z.ofLp (Sum.inl k)) (A j.1 k)
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [a, pairE, star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      change ∑ x : J, z.ofLp (Sum.inr x) * ((-Pi.single j (1 : ℝ) : J → ℝ) x) =
        -z.ofLp (Sum.inr j)
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp
  let P : Set E := {z | ∀ idx, ⟪a idx, z⟫_ℝ ≤ rhs idx}
  have hP : TauCeti.IsConvexPolyhedron P := TauCeti.isConvexPolyhedron_halfspaceInter a rhs
  have hmem_P : ∀ z : E, z ∈ P ↔
      π₁ z ∈ qpPolyhedron A b ∧ (∀ j : J, (A *ᵥ (π₁ z).ofLp) j.1 = b j.1) ∧
        (∀ j : J, 0 ≤ (π₂ z).ofLp j) := fun z ↦ by
    obtain ⟨h1, h2, h3⟩ := hinner_a z
    simp only [P, Set.mem_ofPred_eq, Sum.forall, h1, h2, h3, rhs, neg_le_neg_iff, neg_nonpos,
      mem_qpPolyhedron_iff]
    exact ⟨fun ⟨hle, hge, hs⟩ ↦ ⟨hle, fun j ↦ le_antisymm (hle j.1) (hge j), hs⟩,
      fun ⟨hle, heq, hs⟩ ↦ ⟨hle, fun j ↦ (heq j).ge, hs⟩⟩
  let L : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.toEuclideanLin.toContinuousLinearMap.comp π₁ +
      (submatrixRows A J)ᵀ.toEuclideanLin.toContinuousLinearMap.comp π₂
  have hL_apply : ∀ z : E, L z - (-c) =
      quadGrad Q c (π₁ z) + (submatrixRows A J)ᵀ.toEuclideanLin (π₂ z) := fun z ↦ by
    simp only [L, add_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', quadGrad_def]
    abel
  let S : Set E := {z ∈ P | L z = -c}
  have hmem_S : ∀ z : E, z ∈ S ↔ (π₁ z, (π₂ z).ofLp) ∈ msdKKTSet Q A b c J := fun z ↦ by
    simp only [S, Set.mem_ofPred_eq, hmem_P, mem_msdKKTSet_iff, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [← sub_eq_zero, hL_apply z, WithLp.toLp_ofLp]
  have hS_ne : S.Nonempty := by
    obtain ⟨⟨y, s⟩, hys⟩ := hne
    refine ⟨pairE y s, (hmem_S (pairE y s)).mpr ?_⟩
    rwa [hπ₁_pair, hπ₂_pair]
  obtain ⟨hJ, hhJ_pos, hhJ⟩ := TauCeti.exists_hoffman_bound_inter_affine hP L (-c) hS_ne
  refine ⟨hJ, hhJ_pos, fun x s hx hxeq hs0 ↦ ?_⟩
  let z : E := pairE x s
  have hzP : z ∈ P := (hmem_P z).mpr (by rw [hπ₁_pair, hπ₂_pair]; exact ⟨hx, hxeq, hs0⟩)
  let hSc := (TauCeti.isConvexPolyhedron_inter_affine hP L (-c)).isClosed.isComplete
  let hSv := (TauCeti.isConvexPolyhedron_inter_affine hP L (-c)).convex
  let zHat : E := GameTheory.hilbertProjection S hS_ne hSc hSv z
  have hzHat_mem : zHat ∈ S := GameTheory.hilbertProjection_mem S hS_ne hSc hSv z
  refine ⟨π₁ zHat, (π₂ zHat).ofLp, (hmem_S zHat).mp hzHat_mem, ?_⟩
  have hdist : ‖x - π₁ zHat‖ ≤ ‖z - zHat‖ := by
    rw [show x - π₁ zHat = π₁ (z - zHat) by rw [map_sub, hπ₁_pair]]
    exact hnorm_π₁ (z - zHat)
  have hres : L z - (-c) =
      quadGrad Q c x + (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 s) := by
    rw [hL_apply z, hπ₁_pair]
    have hs_eq : π₂ z = WithLp.toLp 2 s := by
      apply WithLp.ofLp_injective 2; exact hπ₂_pair x s
    rw [hs_eq]
  exact hdist.trans ((hhJ z hzP).trans_eq (by rw [hres]))

/-- Hoffman quadratic error bound: for SPSD `Q`, there exist `ε₀ > 0` and `κ₀ > 0` depending only on
`Q, A, b, c` such that for every optimal solution `xSol` and every feasible `x` with `‖d(x)‖ < ε₀`,
`V(x) - V(xSol) ≤ κ₀ ‖d(x)‖²`. -/
theorem lem_hoffman_error_bound (hQ : Q.PosSemidef) :
    ∃ ε₀ > 0, ∃ κ₀ > 0, ∀ xSol, IsQPOptimal Q A b c xSol →
      ∀ x ∈ qpPolyhedron A b, ‖slowDirection Q A b c x‖ < ε₀ →
        quadFun Q c x - quadFun Q c xSol ≤ κ₀ * ‖slowDirection Q A b c x‖ ^ 2 := by
  classical
  obtain ⟨ε₀, hε₀_pos, _, hε₀_le⟩ := exists_pos_le_norm_of_zero_notMem_msdResidualSet Q A b c
  have hconst : ∀ J : Finset (Fin m), ∃ hJ > 0,
      (msdKKTSet Q A b c J).Nonempty →
        ∀ (x : EuclideanSpace ℝ (Fin n)) (s : J → ℝ),
          x ∈ qpPolyhedron A b → (∀ j : J, (A *ᵥ x.ofLp) j.1 = b j.1) → (∀ j : J, 0 ≤ s j) →
          ∃ (yHat : EuclideanSpace ℝ (Fin n)) (sHat : J → ℝ),
            (yHat, sHat) ∈ msdKKTSet Q A b c J ∧
            ‖x - yHat‖ ≤
              hJ * ‖quadGrad Q c x + (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 s)‖ :=
    fun J ↦ by
      by_cases hne : (msdKKTSet Q A b c J).Nonempty
      · obtain ⟨hJ, hhJ_pos, hhJ⟩ :=
          exists_hoffman_msdKKTSet (Q := Q) (A := A) (b := b) (c := c) hne
        exact ⟨hJ, hhJ_pos, fun _ ↦ hhJ⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hne⟩
  choose hJ hhJ_pos hhJ_spec using hconst
  let H : ℝ := Finset.univ.sup' Finset.univ_nonempty hJ
  have hH_le : ∀ J : Finset (Fin m), hJ J ≤ H := fun J ↦ Finset.le_sup' hJ (Finset.mem_univ J)
  let κ₀ : ℝ := max 1 ((opNormMat Q / 2) * H ^ 2)
  have hκ₀_pos : 0 < κ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨ε₀, hε₀_pos, κ₀, hκ₀_pos, fun xSol hxSol x hx hdx ↦ ?_⟩
  let p := nnlsSolLI Q A b c x
  have hp : IsLINNLSSolution Q A b c x p := isLINNLSSolution_nnlsSolLI hx
  let J := activeSet p
  let s := lsMultiplier Q A c x J
  obtain ⟨_, hxeq, hs0, hstat⟩ := perturbed_kkt hx hp
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ msdResidualSet Q A b c J := by
    by_contra hnot
    have hge := hε₀_le J hnot (-slowDirection Q A b c x)
      (neg_slowDirection_mem_msdResidualSet hx hp)
    rw [norm_neg] at hge
    linarith
  have hneJ : (msdKKTSet Q A b c J).Nonempty := msdKKTSet_nonempty_iff_zero_mem.mpr hzero_mem
  obtain ⟨yHat, sHat, hyHat_mem, hdist⟩ := hhJ_spec J hneJ x s hx hxeq hs0
  rw [hstat, norm_neg] at hdist
  have hdistH : ‖x - yHat‖ ≤ H * ‖slowDirection Q A b c x‖ :=
    hdist.trans (mul_le_mul_of_nonneg_right (hH_le J) (norm_nonneg _))
  have hyHat_opt : IsQPOptimal Q A b c yHat := isQPOptimal_of_mem_msdKKTSet hQ hyHat_mem
  have hval_eq : quadFun Q c yHat = quadFun Q c xSol :=
    le_antisymm ((isQPOptimal_iff.mp hyHat_opt).2 xSol (isQPOptimal_iff.mp hxSol).1)
      ((isQPOptimal_iff.mp hxSol).2 yHat (isQPOptimal_iff.mp hyHat_opt).1)
  obtain ⟨_, hyHat_eq, _, hyHat_stat⟩ := mem_msdKKTSet_iff.mp hyHat_mem
  have hgrad_orth : ⟪quadGrad Q c yHat, x - yHat⟫_ℝ = 0 := by
    have hgrad_eq : quadGrad Q c yHat =
        -(submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 sHat) :=
      eq_neg_of_add_eq_zero_left hyHat_stat
    rw [hgrad_eq, inner_neg_left, inner_transpose_submatrix]
    have hsub0 : (submatrixRows A J).toEuclideanLin (x - yHat) = 0 := by
      apply WithLp.ofLp_injective 2; ext j
      change (submatrixRows A J *ᵥ (x - yHat).ofLp) j = 0
      rw [submatrixRows_mulVec_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, hxeq j,
        hyHat_eq j, sub_self]
    rw [hsub0, inner_zero_right, neg_zero]
  have hexp : quadFun Q c x - quadFun Q c xSol =
      (1 / 2 : ℝ) * ⟪x - yHat, Q.toEuclideanLin (x - yHat)⟫_ℝ := by
    have hx_split : x = yHat + (x - yHat) := by abel
    conv_lhs => rw [hx_split]
    rw [quadFun_add (isSymm_of_posSemidef hQ) c yHat (x - yHat), hgrad_orth, hval_eq]
    ring
  have hquad_le : (1 / 2 : ℝ) * ⟪x - yHat, Q.toEuclideanLin (x - yHat)⟫_ℝ ≤
      (opNormMat Q / 2) * ‖x - yHat‖ ^ 2 := by
    have h1 := inner_toEuclideanLin_le_opNormMat Q (x - yHat)
    linarith
  have hsq : ‖x - yHat‖ ^ 2 ≤ (H * ‖slowDirection Q A b c x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdistH 2
  have hQ0 : 0 ≤ opNormMat Q / 2 := div_nonneg (opNormMat_nonneg Q) zero_le_two
  calc quadFun Q c x - quadFun Q c xSol
      = (1 / 2 : ℝ) * ⟪x - yHat, Q.toEuclideanLin (x - yHat)⟫_ℝ := hexp
    _ ≤ (opNormMat Q / 2) * ‖x - yHat‖ ^ 2 := hquad_le
    _ ≤ (opNormMat Q / 2) * (H * ‖slowDirection Q A b c x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hQ0
    _ = ((opNormMat Q / 2) * H ^ 2) * ‖slowDirection Q A b c x‖ ^ 2 := by ring
    _ ≤ κ₀ * ‖slowDirection Q A b c x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end HoffmanErrorBound

/-! ### Recession certificate and MSD dichotomy -/

section DescentDichotomy
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c x x₀ : EuclideanSpace ℝ (Fin n)}

/-- Recession certificate: whenever a feasible point `x`
satisfies `d(x) ≠ 0` and `msdStep Q A b c x = ⊤`, the direction `d = slowDirection Q A b c x`
satisfies `A d ≤ 0`, `Q d = 0`, `⟪c, d⟫_ℝ = -‖d‖² < 0`, the ray `x + Δ • d` remains feasible
for all `Δ ≥ 0`, and `quadFun Q c (x + Δ • d) → -∞` as `Δ → +∞`. -/
theorem recession_certificate_of_msdStep_eq_top (hQ : Q.PosSemidef) (hx : x ∈ qpPolyhedron A b)
    (hd : slowDirection Q A b c x ≠ 0) (htop : msdStep Q A b c x = ⊤) :
    let d := slowDirection Q A b c x
    (∀ i : Fin m, (A *ᵥ d.ofLp) i ≤ 0) ∧
      Q.toEuclideanLin d = 0 ∧
      ⟪c, d⟫_ℝ = -‖d‖ ^ 2 ∧
      ⟪c, d⟫_ℝ < 0 ∧
      (∀ Δ : ℝ, 0 ≤ Δ → x + Δ • d ∈ qpPolyhedron A b) ∧
      Tendsto (fun Δ : ℝ ↦ quadFun Q c (x + Δ • d)) atTop atBot := by
  dsimp only
  set d := slowDirection Q A b c x
  have hfeas_top : deltaFeas Q A b c x = ⊤ :=
    top_unique (htop ▸ (msdStep_def Q A b c x ▸ min_le_left _ _))
  have hparab_top : msdParabolaStep Q A b c x = ⊤ :=
    top_unique (htop ▸ (msdStep_def Q A b c x ▸ min_le_right _ _))
  have hinner_zero : ⟪d, Q.toEuclideanLin d⟫_ℝ = 0 := by
    by_contra hne
    have hpos : 0 < ⟪d, Q.toEuclideanLin d⟫_ℝ :=
      lt_of_le_of_ne (inner_toEuclideanLin_nonneg hQ d) (Ne.symm hne)
    apply ENNReal.ofReal_ne_top (r := ‖d‖ ^ 2 / ⟪d, Q.toEuclideanLin d⟫_ℝ)
    rw [ENNReal.ofReal_div_of_pos hpos, ← msdParabolaStep_def, hparab_top]
  have hQd : Q.toEuclideanLin d = 0 :=
    (toEuclideanLin_eq_zero_iff_inner_eq_zero hQ d).mpr hinner_zero
  have hray_feas : ∀ Δ : ℝ, 0 ≤ Δ → x + Δ • d ∈ qpPolyhedron A b := fun Δ hΔ ↦
    (add_smul_mem_qpPolyhedron_iff_le_deltaFeas hx hΔ).mpr (hfeas_top ▸ le_top)
  have hAd : ∀ i : Fin m, (A *ᵥ d.ofLp) i ≤ 0 := fun i ↦ by
    by_contra hgt; push Not at hgt
    set Δ : ℝ := (b i - (A *ᵥ x.ofLp) i + 1) / (A *ᵥ d.ofLp) i
    have hΔ0 : 0 ≤ Δ := div_nonneg (by linarith [mem_qpPolyhedron_iff.mp hx i]) hgt.le
    have hmem := mem_qpPolyhedron_iff.mp (hray_feas Δ hΔ0) i
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hgt.ne'] at hmem
    linarith
  have hQxd : ⟪Q.toEuclideanLin x, d⟫_ℝ = 0 := by
    rw [← isSymm_toEuclideanLin_of_posSemidef hQ x d, hQd, inner_zero_right]
  have hcd : ⟪c, d⟫_ℝ = -‖d‖ ^ 2 := by
    have horth := nnls_kkt_orth (Q := Q) (A := A) (b := b) (c := c) hx
    rw [quadGrad_def, inner_add_left, hQxd, zero_add] at horth
    linarith
  have hnd2_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
  have hcd_neg : ⟪c, d⟫_ℝ < 0 := by linarith
  have htend : Tendsto (fun Δ : ℝ ↦ quadFun Q c (x + Δ • d)) atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro M
    refine Filter.eventually_atTop.mpr ⟨max 0 ((quadFun Q c x - M) / ‖d‖ ^ 2), fun Δ hΔ ↦ ?_⟩
    rw [quadFun_along_slowDirection (isSymm_of_posSemidef hQ) hx Δ, hinner_zero, mul_zero,
      add_zero]
    have hmul : quadFun Q c x - M ≤ Δ * ‖d‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) hΔ) hnd2_pos.le
      rwa [div_mul_cancel₀ _ hnd2_pos.ne'] at h1
    linarith
  exact ⟨hAd, hQd, hcd, hcd_neg, hray_feas, htend⟩

/-- Minimal selection descent dichotomy initialized at
`x₀ ∈ qpPolyhedron A b` with SPSD `Q`:
1. If the problem is unbounded below, then either `V(x^{(k)}) → -∞` or some iterate `K` exits
   with `d^{(K)} ≠ 0`, `Δ^{(K)} = +∞`, and the full recession certificate along which `V(x^{(K)}
   + Δ d^{(K)}) → -∞`.
2. If the problem admits an optimal solution `xSol`, then every iterate satisfies
   `V(xSol) ≤ V(x^{(k)})` and no iterate with `d^{(k)} ≠ 0` has `Δ^{(k)} = +∞`. -/
theorem prop_descent_dichotomy (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b) :
    (¬ BddBelow (quadFun Q c '' qpPolyhedron A b) →
      Tendsto (fun k : ℕ ↦ quadFun Q c (msdIter Q A b c x₀ k)) atTop atBot ∨
        ∃ K : ℕ,
          let xK := msdIter Q A b c x₀ K
          let dK := slowDirection Q A b c xK
          dK ≠ 0 ∧ msdStep Q A b c xK = ⊤ ∧
            (∀ i : Fin m, (A *ᵥ dK.ofLp) i ≤ 0) ∧
            Q.toEuclideanLin dK = 0 ∧
            ⟪c, dK⟫_ℝ = -‖dK‖ ^ 2 ∧
            ⟪c, dK⟫_ℝ < 0 ∧
            (∀ Δ : ℝ, 0 ≤ Δ → xK + Δ • dK ∈ qpPolyhedron A b) ∧
            Tendsto (fun Δ : ℝ ↦ quadFun Q c (xK + Δ • dK)) atTop atBot) ∧
    (∀ xSol, IsQPOptimal Q A b c xSol → ∀ k : ℕ,
      quadFun Q c xSol ≤ quadFun Q c (msdIter Q A b c x₀ k) ∧
        (slowDirection Q A b c (msdIter Q A b c x₀ k) ≠ 0 →
          msdStep Q A b c (msdIter Q A b c x₀ k) ≠ ⊤)) := by
  refine ⟨fun hunbdd ↦ ?_, fun xSol hxSol k ↦ ?_⟩
  · by_cases hex : ∃ K : ℕ, slowDirection Q A b c (msdIter Q A b c x₀ K) ≠ 0 ∧
        msdStep Q A b c (msdIter Q A b c x₀ K) = ⊤
    · obtain ⟨K, hdK, htopK⟩ := hex
      exact Or.inr ⟨K, hdK, htopK,
        recession_certificate_of_msdStep_eq_top hQ (msdIter_mem_qpPolyhedron hx₀ K) hdK htopK⟩
    · left
      push Not at hex
      have hno_opt : ∀ y : EuclideanSpace ℝ (Fin n), ¬ IsQPOptimal Q A b c y := fun y hy ↦
        hunbdd ((exists_isQPOptimal_iff_bddBelow ⟨x₀, hx₀⟩).mp ⟨y, hy⟩)
      have hd_ne : ∀ k : ℕ, slowDirection Q A b c (msdIter Q A b c x₀ k) ≠ 0 := fun k h0 ↦
        hno_opt _
          ((slowDirection_eq_zero_iff_isQPOptimal hQ (msdIter_mem_qpPolyhedron hx₀ k)).mp h0)
      have hfin : ∀ k : ℕ, msdStep Q A b c (msdIter Q A b c x₀ k) ≠ ⊤ := fun k ↦ hex k (hd_ne k)
      have hzero_notMem : ∀ J : Finset (Fin m),
          (0 : EuclideanSpace ℝ (Fin n)) ∉ msdResidualSet Q A b c J := fun J h0 ↦ by
        obtain ⟨⟨y, s⟩, hys⟩ := msdKKTSet_nonempty_iff_zero_mem.mpr h0
        exact hno_opt y (isQPOptimal_of_mem_msdKKTSet hQ hys)
      obtain ⟨θ₀, hθ₀_pos, _, hθ₀_le⟩ :=
        exists_pos_le_norm_of_zero_notMem_msdResidualSet Q A b c
      have hnorm_ge : ∀ k : ℕ, θ₀ ≤ ‖slowDirection Q A b c (msdIter Q A b c x₀ k)‖ := fun k ↦ by
        have hmem : -slowDirection Q A b c (msdIter Q A b c x₀ k) ∈
            msdResidualSet Q A b c (activeSet (nnlsSolLI Q A b c (msdIter Q A b c x₀ k))) :=
          neg_slowDirection_mem_msdResidualSet_nnlsSolLI (msdIter_mem_qpPolyhedron hx₀ k)
        simpa [norm_neg] using hθ₀_le _ (hzero_notMem _) _ hmem
      refine tendsto_atBot_of_antitone_of_not_bddBelow (antitone_quadFun_msdIter hQ hx₀) ?_
      intro hbdd
      obtain ⟨_, K₀, htail⟩ :=
        lem_tail_extraction hQ hx₀ hfin ⟨θ₀, hθ₀_pos, hnorm_ge⟩ hbdd
      exact not_isBlockedTail_msdIter x₀ K₀ htail
  · refine ⟨(isQPOptimal_iff.mp hxSol).2 _ (msdIter_mem_qpPolyhedron hx₀ k), fun hdk htop ↦ ?_⟩
    obtain ⟨hAd, hQd, _, hcd_neg, _, _⟩ :=
      recession_certificate_of_msdStep_eq_top hQ (msdIter_mem_qpPolyhedron hx₀ k) hdk htop
    exact (exists_isQPOptimal_iff_no_recession_ray hQ ⟨x₀, hx₀⟩).mp ⟨xSol, hxSol⟩
      ⟨slowDirection Q A b c (msdIter Q A b c x₀ k), hAd, hQd, hcd_neg⟩

end DescentDichotomy

/-! ### Two-dimensional unboundedness counterexample (`rem:unbounded_detection`) -/

section UnboundedDetectionRemark

/-- Two-dimensional unboundedness benchmark: for
`Q = diag(1, 0)`, `c = (0, -1)`, `C = {x ∈ ℝ² : -1 ≤ x₁ ≤ 1}`, and `x₀ = (1, 0)`, the problem is
unbounded below along `(0, 1)`, yet every MSD iterate satisfies `x^{(k)} = ((-1)^k, 2 k)`,
`d^{(k)} ≠ 0`, and `Δ^{(k)} = 2 ≠ +∞`, while `V(x^{(k)}) → -∞`. -/
theorem rem_unbounded_detection :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (0 : ℝ)]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![-1, 0]]
    let b : Fin 2 → ℝ := ![(1 : ℝ), 1]
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    Q.PosSemidef ∧
      x₀ ∈ qpPolyhedron A b ∧
      ¬ BddBelow (quadFun Q c '' qpPolyhedron A b) ∧
      (∀ k : ℕ, msdIter Q A b c x₀ k = WithLp.toLp 2 ![(-1 : ℝ) ^ k, 2 * (k : ℝ)]) ∧
      (∀ k : ℕ, slowDirection Q A b c (msdIter Q A b c x₀ k) ≠ 0) ∧
      (∀ k : ℕ, msdStep Q A b c (msdIter Q A b c x₀ k) = ENNReal.ofReal 2) ∧
      Tendsto (fun k : ℕ ↦ quadFun Q c (msdIter Q A b c x₀ k)) atTop atBot := by
  dsimp only
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (0 : ℝ)]
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![-1, 0]]
  set b : Fin 2 → ℝ := ![(1 : ℝ), 1]
  set c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -1]
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hQ : Q.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Q], fun u ↦ ?_⟩
    dsimp only [Q]
    rw [dotProduct, Fin.sum_univ_two]
    simp [Matrix.mulVec_diagonal, mul_self_nonneg]
  have hAx : ∀ (u : Fin 2 → ℝ), (A *ᵥ u) 0 = u 0 ∧ (A *ᵥ u) 1 = -u 0 := fun u ↦ by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hQx : ∀ (u : Fin 2 → ℝ), (Q *ᵥ u) 0 = u 0 ∧ (Q *ᵥ u) 1 = 0 := fun u ↦ by
    simp [Q, Matrix.mulVec_diagonal]
  have hx_mem : ∀ (s y : ℝ), s = 1 ∨ s = -1 → WithLp.toLp 2 ![s, y] ∈ qpPolyhedron A b := by
    intro s y hs
    rw [mem_qpPolyhedron_iff]
    refine Fin.forall_fin_two.mpr ?_
    obtain ⟨h0, h1⟩ := hAx ![s, y]
    rcases hs with rfl | rfl <;> simp [b, h0, h1]
  have hx₀ : x₀ ∈ qpPolyhedron A b := hx_mem 1 0 (Or.inl rfl)
  have hunbdd : ¬ BddBelow (quadFun Q c '' qpPolyhedron A b) := by
    rw [← exists_isQPOptimal_iff_bddBelow ⟨x₀, hx₀⟩,
      exists_isQPOptimal_iff_no_recession_ray hQ ⟨x₀, hx₀⟩]
    push Not
    refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1], ?_, ?_, ?_⟩
    · refine Fin.forall_fin_two.mpr ?_
      obtain ⟨h0, h1⟩ := hAx ![(0 : ℝ), 1]
      simp [h0, h1]
    · apply WithLp.ofLp_injective 2
      ext i; fin_cases i
      · exact (hQx ![(0 : ℝ), 1]).1
      · exact (hQx ![(0 : ℝ), 1]).2
    · simp [c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hstep_gen : ∀ (s y : ℝ), s = 1 ∨ s = -1 →
      let x := WithLp.toLp 2 ![s, y]
      slowDirection Q A b c x = WithLp.toLp 2 ![-s, (1 : ℝ)] ∧
        msdStep Q A b c x = ENNReal.ofReal 2 ∧
        msdNext Q A b c x = WithLp.toLp 2 ![-s, y + 2] := by
    intro s y hs
    dsimp only
    set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, y]
    have hx : x ∈ qpPolyhedron A b := hx_mem s y hs
    have hgrad : -quadGrad Q c x = WithLp.toLp 2 ![-s, (1 : ℝ)] := by
      apply WithLp.ofLp_injective 2; ext i
      obtain ⟨hq0, hq1⟩ := hQx ![s, y]
      fin_cases i
      · simp [quadGrad_def, c, x, hq0]
      · simp [quadGrad_def, c, x, hq1]
    have hmem_tan :
        WithLp.toLp 2 ![-s, (1 : ℝ)] ∈ Optimization.bouligandTangentCone (qpPolyhedron A b) x := by
      rw [mem_bouligandTangentCone_qpPolyhedron_iff hx]
      intro i hi
      rw [mem_equicorrelationSet_iff] at hi
      obtain ⟨hx0, hx1⟩ := hAx ![s, y]
      obtain ⟨hd0, hd1⟩ := hAx ![-s, (1 : ℝ)]
      fin_cases i
      · change (A *ᵥ ![-s, (1 : ℝ)]) 0 ≤ 0
        rw [hd0]
        change (A *ᵥ ![s, y]) 0 = b 0 at hi
        rw [hx0] at hi; simp [b] at hi
        change -s ≤ 0; linarith
      · change (A *ᵥ ![-s, (1 : ℝ)]) 1 ≤ 0
        rw [hd1]
        change (A *ᵥ ![s, y]) 1 = b 1 at hi
        rw [hx1] at hi; simp [b] at hi
        change -(-s) ≤ 0; linarith
    have hd : slowDirection Q A b c x = WithLp.toLp 2 ![-s, (1 : ℝ)] := by
      rw [slowDirection_def, hgrad]
      exact Optimization.metricProj_eq_self hmem_tan
    have hsd : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hnorm_sq : ‖slowDirection Q A b c x‖ ^ 2 = 2 := by
      rw [hd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, hsd]; norm_num
    have hquad_d : ⟪slowDirection Q A b c x, Q.toEuclideanLin (slowDirection Q A b c x)⟫_ℝ = 1 := by
      rw [hd, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      obtain ⟨hq0, hq1⟩ := hQx ![-s, (1 : ℝ)]
      simp only [toEuclideanLin_apply_coord, hq0, hq1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [hsd]
    have hparab : msdParabolaStep Q A b c x = ENNReal.ofReal 2 := by
      rw [msdParabolaStep_def, hnorm_sq, hquad_d, ENNReal.ofReal_one, div_one]
    have hfeas : deltaFeas Q A b c x = ENNReal.ofReal 2 := by
      rw [deltaFeas_def, hd]
      obtain ⟨hx0, hx1⟩ := hAx ![s, y]
      obtain ⟨hd0, hd1⟩ := hAx ![-s, (1 : ℝ)]
      rcases hs with rfl | rfl
      · have hE : equicorrelationSet A b x = {0} := by
          ext i; rw [mem_equicorrelationSet_iff, Finset.mem_singleton]
          fin_cases i
          · change (A *ᵥ ![1, y]) 0 = b 0 ↔ (0 : Fin 2) = 0; simp [hx0, b]
          · change (A *ᵥ ![1, y]) 1 = b 1 ↔ (1 : Fin 2) = 0; simp [hx1, b]; norm_num
        have hdiff : Finset.univ \ equicorrelationSet A b x = {1} := by
          rw [hE]; ext i; fin_cases i <;> simp
        rw [hdiff, Finset.inf_singleton]
        change ENNReal.ofReal (b 1 - (A *ᵥ ![1, y]) 1) /
          ENNReal.ofReal (max 0 ((A *ᵥ ![-1, (1 : ℝ)]) 1)) = ENNReal.ofReal 2
        rw [hx1, hd1]; norm_num [b]
      · have hE : equicorrelationSet A b x = {1} := by
          ext i; rw [mem_equicorrelationSet_iff, Finset.mem_singleton]
          fin_cases i
          · change (A *ᵥ ![-1, y]) 0 = b 0 ↔ (0 : Fin 2) = 1; simp [hx0, b]; norm_num
          · change (A *ᵥ ![-1, y]) 1 = b 1 ↔ (1 : Fin 2) = 1; simp [hx1, b]
        have hdiff : Finset.univ \ equicorrelationSet A b x = {0} := by
          rw [hE]; ext i; fin_cases i <;> simp
        rw [hdiff, Finset.inf_singleton]
        change ENNReal.ofReal (b 0 - (A *ᵥ ![-1, y]) 0) /
          ENNReal.ofReal (max 0 ((A *ᵥ ![-(-1 : ℝ), (1 : ℝ)]) 0)) = ENNReal.ofReal 2
        rw [hx0, hd0]; norm_num [b]
    have hstep : msdStep Q A b c x = ENNReal.ofReal 2 := by
      rw [msdStep_def, hfeas, hparab, min_self]
    have hd_ne : slowDirection Q A b c x ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; norm_num at hnorm_sq
    have hnext : msdNext Q A b c x = WithLp.toLp 2 ![-s, y + 2] := by
      rw [msdNext_def]; split_ifs with h
      · exact absurd h (not_or.mpr ⟨hd_ne, hstep ▸ ENNReal.ofReal_ne_top⟩)
      · rw [hstep, ENNReal.toReal_ofReal (by norm_num), hd]
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [x]; ring
    exact ⟨hd, hstep, hnext⟩
  have hsign : ∀ k : ℕ, (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := fun k ↦ by
    rcases Nat.even_or_odd k with hk | hk
    · exact Or.inl hk.neg_one_pow
    · exact Or.inr hk.neg_one_pow
  have hiter : ∀ k : ℕ, msdIter Q A b c x₀ k = WithLp.toLp 2 ![(-1 : ℝ) ^ k, 2 * (k : ℝ)] := by
    intro k; induction k with
    | zero => simp [x₀]
    | succ k ih =>
      rw [msdIter_succ, ih, (hstep_gen ((-1 : ℝ) ^ k) (2 * (k : ℝ)) (hsign k)).2.2]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      · simp [pow_succ]
      · simp [Nat.cast_add]; ring
  have hd_ne : ∀ k : ℕ, slowDirection Q A b c (msdIter Q A b c x₀ k) ≠ 0 := fun k h0 ↦ by
    rw [hiter k, (hstep_gen _ _ (hsign k)).1] at h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) 1
    simp at h1
  have hstep_all : ∀ k : ℕ, msdStep Q A b c (msdIter Q A b c x₀ k) = ENNReal.ofReal 2 := fun k ↦ by
    rw [hiter k]; exact (hstep_gen _ _ (hsign k)).2.1
  have htend : Tendsto (fun k : ℕ ↦ quadFun Q c (msdIter Q A b c x₀ k)) atTop atBot := by
    have hval : ∀ k : ℕ, quadFun Q c (msdIter Q A b c x₀ k) = 1 / 2 - 2 * (k : ℝ) := fun k ↦ by
      rw [hiter k, quadFun_def, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial, dotProduct, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_two]
      obtain ⟨hq0, hq1⟩ := hQx ![(-1 : ℝ) ^ k, 2 * (k : ℝ)]
      have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rcases hsign k with h | h <;> rw [h] <;> norm_num
      simp only [toEuclideanLin_apply_coord, c, hq0, hq1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
        add_zero, zero_add]
      nlinarith [hsq]
    simp_rw [hval]
    rw [Filter.tendsto_atBot]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 / 2 - M) / 2)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  exact ⟨hQ, hx₀, hunbdd, hiter, hd_ne, hstep_all, htend⟩

end UnboundedDetectionRemark

end Papers.arxiv_2610_30300
