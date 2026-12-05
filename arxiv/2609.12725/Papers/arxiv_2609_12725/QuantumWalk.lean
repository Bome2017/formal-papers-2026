module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarojini Mohapatra, Hiranmoy Pal,
   "Fractional revival in complementary prisms of graphs", arXiv:2609.12725,
   https://arxiv.org/abs/2609.12725v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ComplementaryPrism
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Spectral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Real-Symmetric Continuous-Time Quantum Walks and Pure States

Core definitions and spectral decomposition of continuous-time quantum walks
`U_M(t) = exp(i t M)` for real symmetric matrices `M`, real pure states (vertex, pair, and plus
states), fixed states, periodicity, perfect state transfer, fractional revival, strong
cospectrality, and the three canonical graph Hamiltonians `A`, `L`, and `Q` from Sections 1–2
of Mohapatra and Pal (*Fractional revival in complementary prisms of graphs*, `arXiv:2609.12725v1`).

## Main declarations

- **Real pure states**: `IsRealPureState`, `vertexState`, `pairState`, `plusState`,
  `linearIndependent_pair_iff_ne_pm`, `pairState_eq_pm_pairState_iff`,
  `plusState_eq_pm_plusState_iff`.
- **General real-symmetric CTQW**: `matrixWalk`, `matrixWalk_mulVec_eq_sum_eigenProjection`,
  `mem_activeEigenvalues_iff_exists_eigenvector`, `activeEigenvalues_nonempty_of_ne_zero`,
  `eigenProjection_dotProduct_eigenvector`, `eigenProjection_eq_smul_iff_forall_eigenvector`.
- **Quantum state transfer & graph matrices**: `IsFixedRealState`, `IsPeriodicRealAt`,
  `IsPeriodicReal`, `HasRealPSTAt`, `HasRealPST`, `HasFractionalRevivalAt`,
  `HasFractionalRevival`, `AreStronglyCospectralReal`, `GraphMatrixKind`, `graphMatrix`,
  `graphMatrixInt`, `graphMatrix_eq_map_int`, `HasPairPST`, `HasPlusPST`.

## Source correspondence

Corresponds to Sections 1–2 of `ComplementaryPrism2026.tex` (`arXiv:2609.12725v1`):
- Eqs. `\eqref{6e1}`–`\eqref{6eq2}`: `matrixWalk`, `HasRealPST`, `IsPeriodicReal`,
  `HasFractionalRevival`.
- Spectral decomposition and eigenvalue support `\sigma_u(M)`:
  `matrixWalk_mulVec_eq_sum_eigenProjection`, `mem_activeEigenvalues_iff_exists_eigenvector`.
- Graph Hamiltonians `A, L, Q` and pair/plus PST: `GraphMatrixKind`, `graphMatrix`,
  `HasPairPST`, `HasPlusPST`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2609_12725

/-! ### 1. Real Pure States: Vertex, Pair, and Plus States -/

section RealPureStates

section PureStateDefs

variable {V : Type*} [DecidableEq V]

/-- The vertex characteristic state `e_a`. -/
def vertexState (a : V) : V → ℝ := Pi.single a 1

theorem vertexState_def (a : V) : vertexState a = Pi.single a 1 := by rfl

@[simp, grind =]
theorem vertexState_apply (a v : V) : vertexState a v = if v = a then 1 else 0 := by
  simp [vertexState, Pi.single_apply]

/-- The pair state `(1 / √2) (e_a - e_b)`. -/
noncomputable def pairState (a b : V) : V → ℝ :=
  (1 / Real.sqrt 2) • (Pi.single a 1 - Pi.single b 1)

theorem pairState_def (a b : V) :
    pairState a b = (1 / Real.sqrt 2) • (Pi.single a 1 - Pi.single b 1) := by rfl

@[simp, grind =]
theorem pairState_apply (a b v : V) :
    pairState a b v = (1 / Real.sqrt 2) * ((if v = a then 1 else 0) - if v = b then 1 else 0) := by
  simp [pairState, Pi.single_apply]

/-- The plus state `(1 / √2) (e_a + e_b)`. -/
noncomputable def plusState (a b : V) : V → ℝ :=
  (1 / Real.sqrt 2) • (Pi.single a 1 + Pi.single b 1)

theorem plusState_def (a b : V) :
    plusState a b = (1 / Real.sqrt 2) • (Pi.single a 1 + Pi.single b 1) := by rfl

@[simp, grind =]
theorem plusState_apply (a b v : V) :
    plusState a b v = (1 / Real.sqrt 2) * ((if v = a then 1 else 0) + if v = b then 1 else 0) := by
  simp [plusState, Pi.single_apply]

theorem pairState_eq_pm_pairState_iff {a b c d : V} (hab : a ≠ b) :
    (pairState a b = pairState c d ∨ pairState a b = -pairState c d) ↔
      ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  have hs : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  constructor
  · rintro (h | h)
    · have ha : ((if a = c then (1 : ℝ) else 0) - if a = d then 1 else 0) = 1 := by
        have h' := congrFun h a
        rw [pairState_apply, pairState_apply, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hab), sub_zero] at h'
        exact (mul_left_cancel₀ hs h').symm
      have hb : ((if b = c then (1 : ℝ) else 0) - if b = d then 1 else 0) = -1 := by
        have h' := congrFun h b
        rw [pairState_apply, pairState_apply, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hab.symm),
          ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), zero_sub] at h'
        exact (mul_left_cancel₀ hs h').symm
      have hac : a = c := by
        by_contra hnc
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnc)] at ha
        split_ifs at ha <;> norm_num at ha
      have hbd : b = d := by
        by_contra hnd
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnd)] at hb
        split_ifs at hb <;> norm_num at hb
      exact Or.inl ⟨hac, hbd⟩
    · have ha : -((if a = c then (1 : ℝ) else 0) - if a = d then 1 else 0) = 1 := by
        have h' := congrFun h a
        rw [Pi.neg_apply, pairState_apply, pairState_apply,
          ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hab), sub_zero, ← mul_neg] at h'
        exact (mul_left_cancel₀ hs h').symm
      have hb : -((if b = c then (1 : ℝ) else 0) - if b = d then 1 else 0) = -1 := by
        have h' := congrFun h b
        rw [Pi.neg_apply, pairState_apply, pairState_apply,
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hab.symm),
          ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), zero_sub, ← mul_neg] at h'
        exact (mul_left_cancel₀ hs h').symm
      have had : a = d := by
        by_contra hnd
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnd)] at ha
        split_ifs at ha <;> norm_num at ha
      have hbc : b = c := by
        by_contra hnc
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnc)] at hb
        split_ifs at hb <;> norm_num at hb
      exact Or.inr ⟨had, hbc⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · right; ext v; rw [Pi.neg_apply, pairState_apply, pairState_apply]; ring

theorem plusState_eq_pm_plusState_iff {a b c d : V} (hab : a ≠ b) :
    (plusState a b = plusState c d ∨ plusState a b = -plusState c d) ↔
      ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  have hs : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  constructor
  · rintro (h | h)
    · have ha : ((if a = c then (1 : ℝ) else 0) + if a = d then 1 else 0) = 1 := by
        have h' := congrFun h a
        rw [plusState_apply, plusState_apply, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hab), add_zero] at h'
        exact (mul_left_cancel₀ hs h').symm
      have hb : ((if b = c then (1 : ℝ) else 0) + if b = d then 1 else 0) = 1 := by
        have h' := congrFun h b
        rw [plusState_apply, plusState_apply, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hab.symm),
          ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), zero_add] at h'
        exact (mul_left_cancel₀ hs h').symm
      by_cases hac : a = c
      · have hbd : b = d := by
          by_contra hnd
          rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnd), add_zero] at hb
          have hbc : b = c := by
            by_contra hnc
            rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnc)] at hb; norm_num at hb
          exact hab (hac.trans hbc.symm)
        exact Or.inl ⟨hac, hbd⟩
      · have had : a = d := by
          rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hac), zero_add] at ha
          by_contra hnd
          rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnd)] at ha; norm_num at ha
        have hbc : b = c := by
          by_contra hnc
          rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnc), zero_add] at hb
          have hbd : b = d := by
            by_contra hnd
            rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnd)] at hb; norm_num at hb
          exact hab (had.trans hbd.symm)
        exact Or.inr ⟨had, hbc⟩
    · have h'a := congrFun h a
      rw [Pi.neg_apply, plusState_apply, plusState_apply,
        ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hab), add_zero, ← mul_neg] at h'a
      have ha := (mul_left_cancel₀ hs h'a).symm
      split_ifs at ha <;> norm_num at ha
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · left; ext v; rw [plusState_apply, plusState_apply]; ring

end PureStateDefs

section PureStateNorm

variable {V : Type*} [Fintype V]

/-- A real vector `u : V → ℝ` represents a *real pure state* if it has Euclidean unit norm
(`u ⬝ᵥ u = 1`). -/
def IsRealPureState (u : V → ℝ) : Prop := u ⬝ᵥ u = 1

theorem isRealPureState_def (u : V → ℝ) : IsRealPureState u ↔ u ⬝ᵥ u = 1 := by rfl

theorem IsRealPureState.ne_zero {u : V → ℝ} (hu : IsRealPureState u) : u ≠ 0 := fun h0 ↦ by
  rw [isRealPureState_def, h0, dotProduct_zero] at hu; norm_num at hu

theorem IsRealPureState.norm_toLp {u : V → ℝ} (hu : IsRealPureState u) :
    ‖WithLp.toLp 2 u‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]; exact hu
  nlinarith [norm_nonneg (WithLp.toLp 2 u)]

end PureStateNorm

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem isRealPureState_vertexState (a : V) : IsRealPureState (vertexState a) := by
  simp [isRealPureState_def, vertexState, dotProduct, Pi.single_apply]

theorem pairState_dotProduct (a b : V) (w : V → ℝ) :
    w ⬝ᵥ pairState a b = (1 / Real.sqrt 2) * (w a - w b) := by
  simp only [pairState_def, dotProduct_smul, dotProduct_sub, smul_eq_mul, dotProduct_single,
    mul_one]

theorem pairState_dotProduct_ones (a b : V) : pairState a b ⬝ᵥ (1 : V → ℝ) = 0 := by
  rw [dotProduct_comm, pairState_dotProduct]; simp

theorem isRealPureState_pairState {a b : V} (hab : a ≠ b) : IsRealPureState (pairState a b) := by
  rw [isRealPureState_def, pairState_dotProduct, pairState_apply, pairState_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hab.symm), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs]
  norm_num

theorem plusState_dotProduct (a b : V) (w : V → ℝ) :
    w ⬝ᵥ plusState a b = (1 / Real.sqrt 2) * (w a + w b) := by
  simp only [plusState_def, dotProduct_smul, dotProduct_add, smul_eq_mul, dotProduct_single,
    mul_one]

theorem isRealPureState_plusState {a b : V} (hab : a ≠ b) : IsRealPureState (plusState a b) := by
  rw [isRealPureState_def, plusState_dotProduct, plusState_apply, plusState_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hab.symm), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs]
  norm_num

omit [DecidableEq V] in
/-- Two real unit vectors are linearly independent over `ℝ` iff `u ≠ v` and `u ≠ -v`. -/
theorem linearIndependent_pair_iff_ne_pm {u v : V → ℝ} (hu : IsRealPureState u)
    (hv : IsRealPureState v) : LinearIndependent ℝ ![u, v] ↔ u ≠ v ∧ u ≠ -v := by
  classical
  rw [isRealPureState_def] at hu hv
  constructor
  · intro hli
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hc := Fintype.linearIndependent_iff.mp hli ![1, -1] (by
        simp [Fin.sum_univ_two, heq]) 0
      norm_num at hc
    · have hc := Fintype.linearIndependent_iff.mp hli ![1, 1] (by
        simp [Fin.sum_univ_two, heq]) 0
      norm_num at hc
  · rintro ⟨hne, hneg⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
    have hdot_u := congrArg (· ⬝ᵥ u) h0
    have hdot_v := congrArg (· ⬝ᵥ v) h0
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, hu] at hdot_u
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, hv] at hdot_v
    have hdet : 1 - (u ⬝ᵥ v) ^ 2 ≠ 0 := by
      intro h0'
      have hsq : (u ⬝ᵥ v) ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · have hnorm : (u - v) ⬝ᵥ (u - v) = 0 := by
          simp only [sub_dotProduct, dotProduct_sub, hu, hv, h1, dotProduct_comm v u]
          ring
        have hdiff : u - v = 0 := funext fun w ↦ by
          have hw := Finset.single_le_sum (f := fun x : V ↦ (u x - v x) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)
          have hsum0 : ∑ x : V, (u x - v x) ^ 2 = 0 := by
            simpa [dotProduct, sq] using hnorm
          rw [hsum0] at hw
          exact sq_eq_zero_iff.mp (le_antisymm hw (sq_nonneg _))
        exact hne (sub_eq_zero.mp hdiff)
      · have hnorm : (u + v) ⬝ᵥ (u + v) = 0 := by
          simp only [add_dotProduct, dotProduct_add, hu, hv, h1, dotProduct_comm v u]
          ring
        have hsum : u + v = 0 := funext fun w ↦ by
          have hw := Finset.single_le_sum (f := fun x : V ↦ (u x + v x) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)
          have hsum0 : ∑ x : V, (u x + v x) ^ 2 = 0 := by
            simpa [dotProduct, sq] using hnorm
          rw [hsum0] at hw
          exact sq_eq_zero_iff.mp (le_antisymm hw (sq_nonneg _))
        exact hneg (eq_neg_of_add_eq_zero_left hsum)
    have hdot_u' : c 0 + c 1 * (u ⬝ᵥ v) = 0 := by
      simpa [dotProduct_comm] using hdot_u
    have hdot_v' : c 0 * (u ⬝ᵥ v) + c 1 = 0 := by simpa using hdot_v
    have hc0 : c 0 = 0 := by
      have hcomb : c 0 * (1 - (u ⬝ᵥ v) ^ 2) = 0 := by
        linear_combination hdot_u' - (u ⬝ᵥ v) * hdot_v'
      exact (mul_eq_zero.mp hcomb).resolve_right hdet
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_mul, zero_add] at hdot_v'; exact hdot_v'
    fin_cases i <;> assumption

end RealPureStates

/-! ### 2. Continuous-Time Quantum Walk for General Real Symmetric Matrices -/

section MatrixQuantumWalk

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The continuous-time quantum walk transition matrix `U_M(t) = exp(i t M)` of a real matrix
`M : Matrix V V ℝ` at time `t : ℝ`. -/
noncomputable def matrixWalk (M : Matrix V V ℝ) (t : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom)

theorem matrixWalk_def (M : Matrix V V ℝ) (t : ℝ) :
    matrixWalk M t = NormedSpace.exp ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) := by rfl

@[simp, grind =]
theorem matrixWalk_zero (M : Matrix V V ℝ) : matrixWalk M 0 = 1 := by
  simp [matrixWalk_def, NormedSpace.exp_zero]

theorem matrixWalk_add (M : Matrix V V ℝ) (s t : ℝ) :
    matrixWalk M (s + t) = matrixWalk M s * matrixWalk M t := by
  rw [matrixWalk_def, matrixWalk_def, matrixWalk_def, ← Matrix.exp_add_of_commute]
  · congr 1; push_cast; rw [mul_add, add_smul]
  · exact ((Commute.refl _).smul_left _).smul_right _

theorem matrixWalk_transpose {M : Matrix V V ℝ} (hM : M.IsSymm) (t : ℝ) :
    (matrixWalk M t)ᵀ = matrixWalk M t := by
  rw [matrixWalk_def, ← Matrix.exp_transpose, Matrix.transpose_smul, ← Matrix.transpose_map, hM.eq]

theorem matrixWalk_conjTranspose {M : Matrix V V ℝ} (hM : M.IsSymm) (t : ℝ) :
    (matrixWalk M t)ᴴ = matrixWalk M (-t) := by
  rw [matrixWalk_def, matrixWalk_def, ← Matrix.exp_conjTranspose]
  congr 1; ext u v
  have huv : M v u = M u v := congrArg (fun A : Matrix V V ℝ ↦ A u v) hM.eq
  simp [Matrix.conjTranspose_apply, huv]

theorem matrixWalk_mul_conjTranspose {M : Matrix V V ℝ} (hM : M.IsSymm) (t : ℝ) :
    matrixWalk M t * (matrixWalk M t)ᴴ = 1 := by
  rw [matrixWalk_conjTranspose hM, ← matrixWalk_add, add_neg_cancel, matrixWalk_zero]

theorem matrixWalk_conjTranspose_mul {M : Matrix V V ℝ} (hM : M.IsSymm) (t : ℝ) :
    (matrixWalk M t)ᴴ * matrixWalk M t = 1 := by
  rw [matrixWalk_conjTranspose hM, ← matrixWalk_add, neg_add_cancel, matrixWalk_zero]

omit [Fintype V] [DecidableEq V] in
theorem isHermitian_iff_isSymm_real (M : Matrix V V ℝ) :
    M.IsHermitian ↔ M.IsSymm := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm]

private lemma matrix_complex_pow_eq_map (M : Matrix V V ℝ) (k : ℕ) :
    (M.map Complex.ofRealHom) ^ k = (M ^ k).map Complex.ofRealHom := by
  induction k with
  | zero =>
    ext u v
    by_cases h : u = v
    · subst h; simp
    · simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]

private lemma matrix_pow_mulVec_eq_aeval (M : Matrix V V ℝ) (k : ℕ) (u : V → ℝ) :
    (M ^ k) *ᵥ u =
      ⇑(Polynomial.aeval M.toEuclideanLin ((Polynomial.X : ℝ[X]) ^ k) (WithLp.toLp 2 u)) := by
  rw [map_pow, Polynomial.aeval_X, ← Matrix.toLpLin_pow, Matrix.toLpLin_apply, WithLp.ofLp_toLp]

/-- Spectral decomposition of `matrixWalk M t *ᵥ (Complex.ofReal ∘ u)` for real symmetric `M`. -/
theorem matrixWalk_mulVec_eq_sum_eigenProjection {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (t : ℝ) (u : V → ℝ) :
    matrixWalk M t *ᵥ (Complex.ofReal ∘ u) =
      ∑ θ ∈ hM.spectrumFinset,
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) •
          (Complex.ofReal ∘ ⇑(hM.eigenProjection θ (WithLp.toLp 2 u))) := by
  have hvec (k : ℕ) :
      ((k.factorial : ℚ)⁻¹ • ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) *ᵥ
          (Complex.ofReal ∘ u) =
        ∑ θ ∈ hM.spectrumFinset,
          ((k.factorial : ℚ)⁻¹ • (Complex.I * (t : ℂ) * (θ : ℂ)) ^ k) •
            (Complex.ofReal ∘ ⇑(hM.eigenProjection θ (WithLp.toLp 2 u))) := by
    rw [smul_pow, matrix_complex_pow_eq_map, Matrix.smul_mulVec, Matrix.smul_mulVec]
    have hmap : ((M ^ k).map Complex.ofRealHom) *ᵥ (Complex.ofReal ∘ u) =
        Complex.ofReal ∘ ((M ^ k) *ᵥ u) := by
      ext v; simp [Matrix.mulVec, dotProduct]
    rw [hmap, matrix_pow_mulVec_eq_aeval, hM.aeval_toEuclideanLin_eq_sum_eigenProjection]
    ext v
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Function.comp_apply, Finset.sum_apply,
      Pi.smul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Polynomial.eval_pow,
      Polynomial.eval_X, smul_eq_mul, Finset.mul_sum, Rat.smul_def, mul_pow]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    push_cast; ring
  have hsumm_entry (i j : V) : Summable
      (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ •
        ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) i j) := by
    open scoped Matrix.Norms.Operator in
    have hsummA : Summable
        (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ •
          ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) :=
      NormedSpace.expSeries_summable' (𝕂 := ℚ)
        ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom)
    let evalHom : Matrix V V ℂ →+ ℂ :=
      { toFun := fun B ↦ B i j
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hbound (B : Matrix V V ℂ) : ‖evalHom B‖ ≤ 1 * ‖B‖ := by
      rw [one_mul]
      change ‖B i j‖ ≤ ‖B‖
      have h1 : ‖B i j‖₊ ≤ ∑ k : V, ‖B i k‖₊ :=
        Finset.single_le_sum (f := fun k : V ↦ ‖B i k‖₊)
          (fun _ _ ↦ bot_le) (Finset.mem_univ j)
      have h2 : (∑ k : V, ‖B i k‖₊) ≤
          Finset.sup Finset.univ (fun r : V ↦ ∑ k : V, ‖B r k‖₊) :=
        Finset.le_sup (f := fun r : V ↦ ∑ k : V, ‖B r k‖₊) (Finset.mem_univ i)
      exact NNReal.coe_le_coe.mpr (h1.trans (h2.trans_eq (Matrix.linfty_opNNNorm_def B).symm))
    have hcont : Continuous evalHom := AddMonoidHomClass.continuous_of_bound evalHom 1 hbound
    exact hsummA.map evalHom hcont
  have hhasSum_mat : HasSum
      (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ •
        ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k)
      (matrixWalk M t) := by
    have hsumm_mat : Summable
        (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ •
          ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) :=
      Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hsumm_entry i j
    rw [matrixWalk_def, NormedSpace.exp_eq_tsum_rat]
    exact hsumm_mat.hasSum
  ext i
  have hhasSum_L : HasSum
      (fun k : ℕ ↦ (((k.factorial : ℚ)⁻¹ •
        ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) *ᵥ (Complex.ofReal ∘ u)) i)
      ((matrixWalk M t *ᵥ (Complex.ofReal ∘ u)) i) := by
    refine hasSum_sum fun j _ ↦ ?_
    exact (Pi.hasSum.mp (Pi.hasSum.mp hhasSum_mat i) j).mul_right ((u j : ℂ))
  have hhasSum_R : HasSum
      (fun k : ℕ ↦ (((k.factorial : ℚ)⁻¹ •
        ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) *ᵥ (Complex.ofReal ∘ u)) i)
      ((∑ θ ∈ hM.spectrumFinset,
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) •
          (Complex.ofReal ∘ ⇑(hM.eigenProjection θ (WithLp.toLp 2 u)))) i) := by
    simp_rw [hvec, Finset.sum_apply]
    refine hasSum_sum fun θ _ ↦ ?_
    have hexp : HasSum
        (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (Complex.I * (t : ℂ) * (θ : ℂ)) ^ k)
        (Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) := by
      simpa [Complex.exp_eq_exp_ℂ, Rat.smul_def, div_eq_inv_mul] using
        NormedSpace.expSeries_div_hasSum_exp (Complex.I * (t : ℂ) * (θ : ℂ))
    simpa [Pi.smul_apply, smul_eq_mul] using
      hexp.mul_right (Complex.ofReal (⇑(hM.eigenProjection θ (WithLp.toLp 2 u)) i))
  exact hhasSum_L.unique hhasSum_R

theorem dotProduct_eigenProjection_of_ne {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {μ ν : ℝ} (hμν : μ ≠ ν) (x y : EuclideanSpace ℝ V) :
    ⇑(hM.eigenProjection μ x) ⬝ᵥ ⇑(hM.eigenProjection ν y) = 0 := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    hM.inner_eigenProjection_of_ne hμν x y

theorem sum_eigenProjection_ofLp {M : Matrix V V ℝ} (hM : M.IsHermitian) (u : V → ℝ) :
    ∑ θ ∈ hM.spectrumFinset, ⇑(hM.eigenProjection θ (WithLp.toLp 2 u)) = u := by
  have h := congrArg WithLp.ofLp (hM.sum_eigenProjection (WithLp.toLp 2 u))
  simpa [WithLp.ofLp_sum] using h

theorem eigenProjection_dotProduct_self_eq_norm_sq {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (θ : ℝ) (u : V → ℝ) :
    ⇑(hM.eigenProjection θ (WithLp.toLp 2 u)) ⬝ᵥ u =
      ‖hM.eigenProjection θ (WithLp.toLp 2 u)‖ ^ 2 := by
  have h := hM.inner_eigenProjection_left θ (WithLp.toLp 2 u) (WithLp.toLp 2 u)
  rw [real_inner_self_eq_norm_sq] at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h

theorem eigenProjection_mulVec {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (θ : ℝ) (u : V → ℝ) :
    M *ᵥ ⇑(hM.eigenProjection θ (WithLp.toLp 2 u)) =
      θ • ⇑(hM.eigenProjection θ (WithLp.toLp 2 u)) := by
  have h := congrArg WithLp.ofLp (hM.toEuclideanLin_eigenProjection θ (WithLp.toLp 2 u))
  simpa [Matrix.toLpLin_apply] using h

theorem eigenProjection_of_eigenvector {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {v : V → ℝ} {θ : ℝ} (hv : M *ᵥ v = θ • v) (μ : ℝ) :
    ⇑(hM.eigenProjection μ (WithLp.toLp 2 v)) = if μ = θ then v else 0 := by
  have hSymm := (isHermitian_iff_isSymm_real M).mp hM
  have horth : ∀ ν : ℝ, ν ≠ θ → hM.eigenProjection ν (WithLp.toLp 2 v) = 0 := fun ν hne ↦ by
    have h1 : ⇑(hM.eigenProjection ν (WithLp.toLp 2 v)) ⬝ᵥ (M *ᵥ v) =
        θ * (⇑(hM.eigenProjection ν (WithLp.toLp 2 v)) ⬝ᵥ v) := by
      rw [hv, dotProduct_smul, smul_eq_mul]
    have h2 : ⇑(hM.eigenProjection ν (WithLp.toLp 2 v)) ⬝ᵥ (M *ᵥ v) =
        ν * (⇑(hM.eigenProjection ν (WithLp.toLp 2 v)) ⬝ᵥ v) := by
      rw [hSymm.dotProduct_mulVec_comm, eigenProjection_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_comm v]
    have h0 : (ν - θ) * ‖hM.eigenProjection ν (WithLp.toLp 2 v)‖ ^ 2 = 0 := by
      rw [← eigenProjection_dotProduct_self_eq_norm_sq]; linear_combination h1 - h2
    have hnorm : ‖hM.eigenProjection ν (WithLp.toLp 2 v)‖ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne))
    exact norm_eq_zero.mp hnorm
  split_ifs with h
  · subst h
    have hsum := sum_eigenProjection_ofLp hM v
    by_cases hθ : μ ∈ hM.spectrumFinset
    · rw [Finset.sum_eq_single μ] at hsum
      · exact hsum
      · intro ν _ hne; simp [horth ν hne]
      · intro hc; exact absurd hθ hc
    · rw [Finset.sum_eq_zero (fun ν hν ↦ ?_)] at hsum
      · rw [hM.eigenProjection_eq_zero_of_notMem hθ, WithLp.ofLp_zero, ← hsum]
      · have hne : ν ≠ μ := fun heq ↦ hθ (heq ▸ hν)
        simp [horth ν hne]
  · simp [horth μ h]

/-- Spectral projection of `u` is orthogonal to every eigenvector for another eigenvalue, and
satisfies `(E_θ u) ⬝ᵥ v = u ⬝ᵥ v` for every `θ`-eigenvector `v`. -/
theorem eigenProjection_dotProduct_eigenvector {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u : V → ℝ) {v : V → ℝ} {θ : ℝ} (hv : M *ᵥ v = θ • v) :
    ⇑(hM.eigenProjection θ (WithLp.toLp 2 u)) ⬝ᵥ v = u ⬝ᵥ v := by
  conv_rhs => rw [← sum_eigenProjection_ofLp hM u]
  rw [sum_dotProduct]
  have hv_eq : v = ⇑(hM.eigenProjection θ (WithLp.toLp 2 v)) := by
    rw [eigenProjection_of_eigenvector hM hv θ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  by_cases hθ : θ ∈ hM.spectrumFinset
  · rw [Finset.sum_eq_single θ]
    · intro μ _ hμθ; rw [hv_eq]; exact dotProduct_eigenProjection_of_ne hM hμθ _ _
    · intro hc; exact absurd hθ hc
  · rw [hM.eigenProjection_eq_zero_of_notMem hθ, WithLp.ofLp_zero, zero_dotProduct]
    symm
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hne : μ ≠ θ := fun heq ↦ hθ (heq ▸ hμ)
    rw [hv_eq]; exact dotProduct_eigenProjection_of_ne hM hne _ _

/-- Eigenvector characterization of the eigenvalue support `hM.activeEigenvalues`:
`θ ∈ σ_u(M)` iff there is a `θ`-eigenvector `v` of `M` not orthogonal to `u`. -/
theorem mem_activeEigenvalues_iff_exists_eigenvector {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u : V → ℝ) (θ : ℝ) :
    θ ∈ hM.activeEigenvalues (WithLp.toLp 2 u) ↔ ∃ v : V → ℝ, M *ᵥ v = θ • v ∧ v ⬝ᵥ u ≠ 0 := by
  rw [hM.mem_activeEigenvalues_iff]
  constructor
  · intro hne
    refine ⟨⇑(hM.eigenProjection θ (WithLp.toLp 2 u)), eigenProjection_mulVec hM θ u, ?_⟩
    rw [eigenProjection_dotProduct_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  · rintro ⟨v, hv, hdot⟩ h0
    apply hdot
    rw [dotProduct_comm, ← eigenProjection_dotProduct_eigenvector hM u hv, h0, WithLp.ofLp_zero,
      zero_dotProduct]

theorem activeEigenvalues_nonempty_of_ne_zero {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u : V → ℝ} (hu : u ≠ 0) : (hM.activeEigenvalues (WithLp.toLp 2 u)).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  apply hu
  rw [← sum_eigenProjection_ofLp hM u]
  refine Finset.sum_eq_zero fun θ _ ↦ ?_
  have h0 : θ ∉ hM.activeEigenvalues (WithLp.toLp 2 u) := by rw [hne]; simp
  rw [hM.mem_activeEigenvalues_iff] at h0
  push Not at h0
  simp [h0]

/-- `E_θ u = δ • E_θ v` iff `u ⬝ᵥ w = δ * (v ⬝ᵥ w)` for all `θ`-eigenvectors `w`. -/
theorem eigenProjection_eq_smul_iff_forall_eigenvector {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u v : V → ℝ) (θ δ : ℝ) :
    hM.eigenProjection θ (WithLp.toLp 2 u) = δ • hM.eigenProjection θ (WithLp.toLp 2 v) ↔
      ∀ w : V → ℝ, M *ᵥ w = θ • w → u ⬝ᵥ w = δ * (v ⬝ᵥ w) := by
  constructor
  · intro h w hw
    rw [← eigenProjection_dotProduct_eigenvector hM u hw,
      ← eigenProjection_dotProduct_eigenvector hM v hw, h, WithLp.ofLp_smul, smul_dotProduct,
      smul_eq_mul]
  · intro h
    let d : V → ℝ := ⇑(hM.eigenProjection θ (WithLp.toLp 2 u)) -
      δ • ⇑(hM.eigenProjection θ (WithLp.toLp 2 v))
    have hd_eig : M *ᵥ d = θ • d := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, eigenProjection_mulVec, eigenProjection_mulVec,
        smul_sub, smul_comm]
    have hd_dot : d ⬝ᵥ d = 0 := by
      have hu := eigenProjection_dotProduct_eigenvector hM u hd_eig
      have hv := eigenProjection_dotProduct_eigenvector hM v hd_eig
      calc d ⬝ᵥ d
          = ⇑(hM.eigenProjection θ (WithLp.toLp 2 u)) ⬝ᵥ d -
              δ * (⇑(hM.eigenProjection θ (WithLp.toLp 2 v)) ⬝ᵥ d) := by
            simp only [d, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        _ = u ⬝ᵥ d - δ * (v ⬝ᵥ d) := by rw [hu, hv]
        _ = 0 := sub_eq_zero.mpr (h d hd_eig)
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_smul]
    exact sub_eq_zero.mp (funext fun i ↦ by
      have hi := Finset.single_le_sum (f := fun x : V ↦ d x ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hsum : ∑ x : V, d x ^ 2 = 0 := by simpa [dotProduct, sq] using hd_dot
      rw [hsum] at hi
      exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

end MatrixQuantumWalk

/-! ### 3. Fixed States, Strong Cospectrality, PST, Fractional Revival, and Graph Matrices -/

section StateTransferDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `u ≠ 0` is a *fixed state* relative to `M` if `U_M(t) u` is a unit-modulus scalar multiple of
`u` at every time `t : ℝ`. -/
def IsFixedRealState (M : Matrix V V ℝ) (u : V → ℝ) : Prop :=
  u ≠ 0 ∧ ∀ t : ℝ, ∃ γ : ℂ, ‖γ‖ = 1 ∧ matrixWalk M t *ᵥ (Complex.ofReal ∘ u) =
    γ • (Complex.ofReal ∘ u)

theorem isFixedRealState_def (M : Matrix V V ℝ) (u : V → ℝ) :
    IsFixedRealState M u ↔
      u ≠ 0 ∧ ∀ t : ℝ, ∃ γ : ℂ, ‖γ‖ = 1 ∧ matrixWalk M t *ᵥ (Complex.ofReal ∘ u) =
        γ • (Complex.ofReal ∘ u) := by rfl

/-- `u ≠ 0` is *periodic* at time `τ > 0` relative to `M` if `U_M(τ) u = γ u` (`‖γ‖ = 1`). -/
def IsPeriodicRealAt (M : Matrix V V ℝ) (u : V → ℝ) (τ : ℝ) : Prop :=
  u ≠ 0 ∧ 0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ matrixWalk M τ *ᵥ (Complex.ofReal ∘ u) =
    γ • (Complex.ofReal ∘ u)

theorem isPeriodicRealAt_def (M : Matrix V V ℝ) (u : V → ℝ) (τ : ℝ) :
    IsPeriodicRealAt M u τ ↔
      u ≠ 0 ∧ 0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ matrixWalk M τ *ᵥ (Complex.ofReal ∘ u) =
        γ • (Complex.ofReal ∘ u) := by rfl

/-- `u` is *periodic* relative to `M` if it is periodic at some `τ > 0`. -/
def IsPeriodicReal (M : Matrix V V ℝ) (u : V → ℝ) : Prop :=
  ∃ τ : ℝ, IsPeriodicRealAt M u τ

theorem isPeriodicReal_def (M : Matrix V V ℝ) (u : V → ℝ) :
    IsPeriodicReal M u ↔ ∃ τ : ℝ, IsPeriodicRealAt M u τ := by rfl

/-- `M` exhibits *perfect state transfer* between linearly independent real pure states `u, v` at
time `τ > 0` if `U_M(τ) u = γ v` for some `γ : ℂ` with `‖γ‖ = 1`. -/
def HasRealPSTAt (M : Matrix V V ℝ) (u v : V → ℝ) (τ : ℝ) : Prop :=
  IsRealPureState u ∧ IsRealPureState v ∧ LinearIndependent ℝ ![u, v] ∧ 0 < τ ∧
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ matrixWalk M τ *ᵥ (Complex.ofReal ∘ u) = γ • (Complex.ofReal ∘ v)

theorem hasRealPSTAt_def (M : Matrix V V ℝ) (u v : V → ℝ) (τ : ℝ) :
    HasRealPSTAt M u v τ ↔
      IsRealPureState u ∧ IsRealPureState v ∧ LinearIndependent ℝ ![u, v] ∧ 0 < τ ∧
        ∃ γ : ℂ, ‖γ‖ = 1 ∧ matrixWalk M τ *ᵥ (Complex.ofReal ∘ u) = γ • (Complex.ofReal ∘ v) := by
  rfl

/-- `M` exhibits *perfect state transfer* between `u` and `v` if PST occurs at some `τ > 0`. -/
def HasRealPST (M : Matrix V V ℝ) (u v : V → ℝ) : Prop :=
  ∃ τ : ℝ, HasRealPSTAt M u v τ

theorem hasRealPST_def (M : Matrix V V ℝ) (u v : V → ℝ) :
    HasRealPST M u v ↔ ∃ τ : ℝ, HasRealPSTAt M u v τ := by rfl

/-- `M` exhibits *fractional revival* from linearly independent real pure states `u` to `v` at
time `τ > 0` if `U_M(τ) u = α u + β v` with `β ≠ 0`. -/
def HasFractionalRevivalAt (M : Matrix V V ℝ) (u v : V → ℝ) (τ : ℝ) : Prop :=
  IsRealPureState u ∧ IsRealPureState v ∧ LinearIndependent ℝ ![u, v] ∧ 0 < τ ∧
    ∃ α β : ℂ, β ≠ 0 ∧
      matrixWalk M τ *ᵥ (Complex.ofReal ∘ u) = α • (Complex.ofReal ∘ u) + β • (Complex.ofReal ∘ v)

theorem hasFractionalRevivalAt_def (M : Matrix V V ℝ) (u v : V → ℝ) (τ : ℝ) :
    HasFractionalRevivalAt M u v τ ↔
      IsRealPureState u ∧ IsRealPureState v ∧ LinearIndependent ℝ ![u, v] ∧ 0 < τ ∧
        ∃ α β : ℂ, β ≠ 0 ∧
          matrixWalk M τ *ᵥ (Complex.ofReal ∘ u) =
            α • (Complex.ofReal ∘ u) + β • (Complex.ofReal ∘ v) := by rfl

/-- `M` exhibits *fractional revival* from `u` to `v` if it does at some `τ > 0`. -/
def HasFractionalRevival (M : Matrix V V ℝ) (u v : V → ℝ) : Prop :=
  ∃ τ : ℝ, HasFractionalRevivalAt M u v τ

theorem hasFractionalRevival_def (M : Matrix V V ℝ) (u v : V → ℝ) :
    HasFractionalRevival M u v ↔ ∃ τ : ℝ, HasFractionalRevivalAt M u v τ := by rfl

/-- Real pure states `u ≠ ±v` are *strongly cospectral* relative to real symmetric `M` if
`E_θ u = ± E_θ v` for every `θ ∈ σ_u(M)`. -/
def AreStronglyCospectralReal {M : Matrix V V ℝ} (hM : M.IsHermitian) (u v : V → ℝ) : Prop :=
  IsRealPureState u ∧ IsRealPureState v ∧ (u ≠ v ∧ u ≠ -v) ∧
    ∀ θ ∈ hM.activeEigenvalues (WithLp.toLp 2 u),
      hM.eigenProjection θ (WithLp.toLp 2 u) = hM.eigenProjection θ (WithLp.toLp 2 v) ∨
      hM.eigenProjection θ (WithLp.toLp 2 u) = -(hM.eigenProjection θ (WithLp.toLp 2 v))

theorem areStronglyCospectralReal_def {M : Matrix V V ℝ} (hM : M.IsHermitian) (u v : V → ℝ) :
    AreStronglyCospectralReal hM u v ↔
      IsRealPureState u ∧ IsRealPureState v ∧ (u ≠ v ∧ u ≠ -v) ∧
        ∀ θ ∈ hM.activeEigenvalues (WithLp.toLp 2 u),
          hM.eigenProjection θ (WithLp.toLp 2 u) = hM.eigenProjection θ (WithLp.toLp 2 v) ∨
          hM.eigenProjection θ (WithLp.toLp 2 u) = -(hM.eigenProjection θ (WithLp.toLp 2 v)) := by
  rfl

/-- The three canonical graph matrices `A`, `L`, `Q` considered in the paper. -/
inductive GraphMatrixKind where
  | adj
  | lap
  | signless
  deriving DecidableEq, Repr

/-- Graph matrix `M(G) ∈ {A(G), L(G), Q(G)}` over `ℝ`. -/
noncomputable def graphMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    GraphMatrixKind → Matrix V V ℝ
  | .adj => G.adjMatrix ℝ
  | .lap => G.lapMatrix ℝ
  | .signless => G.signlessLapMatrix ℝ

@[simp, grind =]
theorem graphMatrix_adj (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphMatrix G .adj = G.adjMatrix ℝ := by rfl

@[simp, grind =]
theorem graphMatrix_lap (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphMatrix G .lap = G.lapMatrix ℝ := by rfl

@[simp, grind =]
theorem graphMatrix_signless (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphMatrix G .signless = G.signlessLapMatrix ℝ := by rfl

theorem graphMatrix_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) :
    (graphMatrix G kind).IsSymm := by
  cases kind
  · exact G.isSymm_adjMatrix
  · exact G.isSymm_lapMatrix ℝ
  · exact G.isSymm_signlessLapMatrix ℝ

theorem graphMatrix_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) :
    (graphMatrix G kind).IsHermitian :=
  (isHermitian_iff_isSymm_real _).mpr (graphMatrix_isSymm G kind)

/-- Integer-entry realization of `graphMatrix G kind`. -/
def graphMatrixInt (G : SimpleGraph V) [DecidableRel G.Adj] :
    GraphMatrixKind → Matrix V V ℤ
  | .adj => G.adjMatrix ℤ
  | .lap => G.lapMatrix ℤ
  | .signless => G.signlessLapMatrix ℤ

theorem graphMatrix_eq_map_int (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) :
    graphMatrix G kind = (graphMatrixInt G kind).map (Int.castRingHom ℝ) := by
  cases kind
  · ext i j; by_cases hij : G.Adj i j <;> simp [graphMatrixInt, SimpleGraph.adjMatrix_apply, hij]
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [graphMatrixInt, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply]
    · by_cases hadj : G.Adj i j <;> simp [graphMatrixInt, SimpleGraph.lapMatrix,
        SimpleGraph.degMatrix, hij, SimpleGraph.adjMatrix_apply, hadj]
  · ext i j
    simp only [graphMatrix_signless, graphMatrixInt, Matrix.map_apply]
    by_cases hij : i = j
    · subst hij; simp [SimpleGraph.signlessLapMatrix_apply_eq]
    · rw [SimpleGraph.signlessLapMatrix_apply_ne _ _ hij,
        SimpleGraph.signlessLapMatrix_apply_ne _ _ hij]
      split_ifs <;> simp

/-- `G` exhibits *perfect pair state transfer* relative to `kind` if there exist two distinct pairs
of vertices `(a, b)` and `(c, d)` with PST between `pairState a b` and `pairState c d`. -/
def HasPairPST (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ c ≠ d ∧
    HasRealPST (graphMatrix G kind) (pairState a b) (pairState c d)

theorem hasPairPST_def (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) :
    HasPairPST G kind ↔
      ∃ a b c d : V, a ≠ b ∧ c ≠ d ∧
        HasRealPST (graphMatrix G kind) (pairState a b) (pairState c d) :=
  by rfl

/-- `G` exhibits *perfect plus state transfer* relative to `kind` if there exist two pairs of
distinct vertices `(a, b)` and `(c, d)` with PST between `plusState a b` and `plusState c d`. -/
def HasPlusPST (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ c ≠ d ∧
    HasRealPST (graphMatrix G kind) (plusState a b) (plusState c d)

theorem hasPlusPST_def (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) :
    HasPlusPST G kind ↔
      ∃ a b c d : V, a ≠ b ∧ c ≠ d ∧
        HasRealPST (graphMatrix G kind) (plusState a b) (plusState c d) :=
  by rfl

end StateTransferDefs

end Papers.arxiv_2609_12725
