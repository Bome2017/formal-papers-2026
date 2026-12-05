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

public import Papers.arxiv_2609_12725.BlockRevival
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Block-Matrix Examples and Infinite Families with `(m, L)`-State Transfer

Section 3 examples and corollaries of Mohapatra and Pal (*Fractional revival in complementary
prisms of graphs*, `arXiv:2609.12725v1`): `P_3` PST, `(m, L)`-states, Example `\label{6ex1}`,
Figure `\label{6fig1}`, Corollary `\label{6cor3}`, and infinite families of trees, unicyclic
graphs, and connected graphs. Corresponds to lines 365–480 of `ComplementaryPrism2026.tex`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_12725

/-! ### 1. Spectral Walk on Eigenvectors, PST on `P_3`, and Isomorphism Transfer -/

section SpectralAndIso

private lemma matrixWalk_mulVec_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {w : V → ℝ} {θ : ℝ}
    (hw : M *ᵥ w = θ • w) (t : ℝ) : matrixWalk M t *ᵥ (Complex.ofReal ∘ w) =
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) • (Complex.ofReal ∘ w) := by
  by_cases hθ : θ ∈ hM.spectrumFinset
  · rw [matrixWalk_mulVec_eq_sum_eigenProjection hM t w, Finset.sum_eq_single θ]
    · ext x; simp [eigenProjection_of_eigenvector hM hw θ]
    · intro μ _ hne; ext x; simp [eigenProjection_of_eigenvector hM hw μ, hne]
    · exact (absurd hθ ·)
  · have hw0 : w = 0 := by
      have hs := sum_eigenProjection_ofLp hM w
      rw [Finset.sum_eq_zero fun μ hμ ↦ by rw [eigenProjection_of_eigenvector hM hw μ,
        ite_eq_right_iff.mpr fun (h : μ = θ) ↦ absurd (h ▸ hμ) hθ]] at hs
      exact hs.symm
    rw [hw0]; ext x; simp

/-- `P_3` exhibits adjacency PST between endpoints `0` and `2` at time `π / √2`. -/
theorem pathGraph_three_pst_adj :
    HasRealPSTAt (graphMatrix (SimpleGraph.pathGraph 3) .adj)
      (vertexState 0) (vertexState 2) (Real.pi / Real.sqrt 2) := by
  rw [hasRealPSTAt_def]
  have hli : LinearIndependent ℝ ![vertexState (0 : Fin 3), vertexState 2] :=
    (linearIndependent_pair_iff_ne_pm (isRealPureState_vertexState 0)
      (isRealPureState_vertexState 2)).mpr
      ⟨fun h ↦ by simpa [vertexState_apply] using congrFun h 0,
       fun h ↦ by simpa [vertexState_apply] using congrFun h 0⟩
  refine ⟨isRealPureState_vertexState 0, isRealPureState_vertexState 2, hli, by positivity,
    -1, by simp, ?_⟩
  let A := graphMatrix (SimpleGraph.pathGraph 3) .adj
  have hmul (a b c : ℝ) : A *ᵥ ![a, b, c] = ![b, a + c, b] := by
    ext i; fin_cases i <;> simp [A, graphMatrix_adj, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj, Fin.isValue]
  let w₁ : Fin 3 → ℝ := ![1, Real.sqrt 2, 1]; let w₂ : Fin 3 → ℝ := ![1, 0, -1]
  let w₃ : Fin 3 → ℝ := ![1, -Real.sqrt 2, 1]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hw₁ : A *ᵥ w₁ = Real.sqrt 2 • w₁ := by
    rw [hmul]; ext i; (fin_cases i <;> simp [w₁]); linarith [hsq]
  have hw₂ : A *ᵥ w₂ = (0 : ℝ) • w₂ := by rw [hmul]; ext i; fin_cases i <;> simp [w₂]
  have hw₃ : A *ᵥ w₃ = (-Real.sqrt 2) • w₃ := by
    rw [hmul]; ext i; (fin_cases i <;> simp [w₃]); linarith [hsq]
  have hexp : Complex.exp (Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) *
      ((Real.sqrt 2 : ℝ) : ℂ)) = -1 := by
    rw [mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by positivity), mul_comm,
      Complex.exp_pi_mul_I]
  have hexp' : Complex.exp (Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) *
      ((-Real.sqrt 2 : ℝ) : ℂ)) = -1 := by
    rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, hexp]; norm_num
  rw [show Complex.ofReal ∘ (vertexState (0 : Fin 3)) = (1 / 4 : ℂ) • (Complex.ofReal ∘ w₁) +
      (1 / 2 : ℂ) • (Complex.ofReal ∘ w₂) + (1 / 4 : ℂ) • (Complex.ofReal ∘ w₃) from by
      ext i; fin_cases i <;> simp [vertexState_apply, w₁, w₂, w₃] <;> ring,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, matrixWalk_mulVec_eigenvector (graphMatrix_isHermitian _ _) hw₁,
    matrixWalk_mulVec_eigenvector (graphMatrix_isHermitian _ _) hw₂,
    matrixWalk_mulVec_eigenvector (graphMatrix_isHermitian _ _) hw₃, hexp, hexp']
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  ext i; fin_cases i <;> simp [vertexState_apply, w₁, w₂, w₃] <;> ring

private lemma iso_hasRealPSTAt_iff {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (kind : GraphMatrixKind) (u v : V → ℝ) (τ : ℝ) :
    HasRealPSTAt (graphMatrix G kind) u v τ ↔
      HasRealPSTAt (graphMatrix H kind) (u ∘ e.symm) (v ∘ e.symm) τ := by
  have hpure (z : V → ℝ) : IsRealPureState (z ∘ e.symm) ↔ IsRealPureState z := by
    simp only [isRealPureState_def, dotProduct, Function.comp_apply]
    rw [Fintype.sum_equiv e.toEquiv.symm
      (fun w ↦ z (e.symm w) * z (e.symm w)) (fun x ↦ z x * z x) fun _ ↦ rfl]
  have hli : LinearIndependent ℝ ![u ∘ e.symm, v ∘ e.symm] ↔ LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
    refine ⟨fun h c hc i ↦ h c (funext fun w ↦ ?_) i, fun h c hc i ↦ h c (funext fun a ↦ ?_) i⟩
    · simpa [Fin.sum_univ_two] using congrFun hc (e.symm w)
    · simpa [Fin.sum_univ_two] using congrFun hc (e a)
  rw [hasRealPSTAt_def, hasRealPSTAt_def, hpure u, hpure v, hli, iso_matrixWalk_mulVec e kind τ u]
  exact and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    exists_congr fun _ ↦ and_congr Iff.rfl
      ⟨fun h ↦ funext fun w ↦ congrFun h (e.symm w),
       fun h ↦ funext fun a ↦ by simpa [Function.comp_apply] using congrFun h (e a)⟩

end SpectralAndIso

/-! ### 2. `(m, L)`-States -/

section MLStates

variable {V : Type*} [DecidableEq V]

/-- An `(m, L)`-state `∑ k, L k • e_{j k}` supported on `m` vertices `j : Fin m → V`. -/
def mLState {m : ℕ} (L : Fin m → ℝ) (j : Fin m → V) : V → ℝ :=
  ∑ k : Fin m, L k • vertexState (j k)

theorem mLState_def {m : ℕ} (L : Fin m → ℝ) (j : Fin m → V) :
    mLState L j = ∑ k : Fin m, L k • vertexState (j k) := by rfl

@[simp, grind =] theorem mLState_apply {m : ℕ} (L : Fin m → ℝ) (j : Fin m → V) (v : V) :
    mLState L j v = ∑ k : Fin m, if v = j k then L k else 0 := by
  simp [mLState, Finset.sum_apply, vertexState_apply]

theorem mLState_apply_of_injective {m : ℕ} (L : Fin m → ℝ) {j : Fin m → V}
    (hj : Function.Injective j) (k : Fin m) : mLState L j (j k) = L k := by
  rw [mLState_apply, Finset.sum_eq_single k (fun _ _ hb ↦ by simp [hj.ne hb.symm])
    fun hc ↦ absurd (Finset.mem_univ k) hc]; simp

theorem mLState_comp_symm {W : Type*} [DecidableEq W] {m : ℕ} (L : Fin m → ℝ)
    (j : Fin m → V) (e : V ≃ W) : mLState L j ∘ e.symm = mLState L (e ∘ j) := by
  ext w; simp [Equiv.symm_apply_eq]

theorem mLState_comp_inl {E : Type*} [DecidableEq E] {m : ℕ} (L : Fin m → ℝ) (j : Fin m → V) :
    mLState L (Sum.inl ∘ j) = Sum.elim (mLState L j) (0 : E → ℝ) := by ext (v | e) <;> simp

theorem mLState_dotProduct_self [Fintype V] {m : ℕ} (L : Fin m → ℝ) {j : Fin m → V}
    (hj : Function.Injective j) : mLState L j ⬝ᵥ mLState L j = ∑ k : Fin m, L k ^ 2 := by
  rw [mLState_def, sum_dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hv : vertexState (j k) ⬝ᵥ mLState L j = mLState L j (j k) := by
    simp [dotProduct, vertexState_apply]
  rw [smul_dotProduct, smul_eq_mul, ← mLState_def, hv, mLState_apply_of_injective L hj k, sq]

theorem isRealPureState_mLState [Fintype V] {m : ℕ} (L : Fin m → ℝ) {j : Fin m → V}
    (hj : Function.Injective j) (hL : ∑ k : Fin m, L k ^ 2 = 1) :
    IsRealPureState (mLState L j) := by
  rw [isRealPureState_def, mLState_dotProduct_self L hj, hL]

/-- Coefficient tuple `L = (1/√3, -1/√3, 1/√3)` used in the `P_{11}` and cycle examples. -/
noncomputable def threeHalfSqrtTuple : Fin 3 → ℝ :=
  ![1 / Real.sqrt 3, -(1 / Real.sqrt 3), 1 / Real.sqrt 3]

theorem threeHalfSqrtTuple_def :
    threeHalfSqrtTuple = ![1 / Real.sqrt 3, -(1 / Real.sqrt 3), 1 / Real.sqrt 3] := by rfl

@[simp, grind =] theorem threeHalfSqrtTuple_zero :
    threeHalfSqrtTuple 0 = 1 / Real.sqrt 3 := by rfl
@[simp, grind =] theorem threeHalfSqrtTuple_one :
    threeHalfSqrtTuple 1 = -(1 / Real.sqrt 3) := by rfl
@[simp, grind =] theorem threeHalfSqrtTuple_two :
    threeHalfSqrtTuple 2 = 1 / Real.sqrt 3 := by rfl

theorem sum_sq_threeHalfSqrtTuple : ∑ k : Fin 3, threeHalfSqrtTuple k ^ 2 = 1 := by
  rw [Fin.sum_univ_three, threeHalfSqrtTuple_zero, threeHalfSqrtTuple_one,
    threeHalfSqrtTuple_two, neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num

end MLStates

/-! ### 3. Example `\label{6ex1}` and Figure `\label{6fig1}` -/

section ExampleAndFigure

/-- Block sizes `(4, 3, 4)` for the three blocks of `P_{11}` in Example `\label{6ex1}`. -/
@[reducible] def p11BlockSize : Fin 3 → ℕ | 0 => 4 | 1 => 3 | 2 => 4

/-- Bijection `(Σ j : Fin 3, Fin (p11BlockSize j)) ≃ Fin 11` for
`(0, 6, 8, 7; 1, 5, 9; 2, 4, 10, 3)`. -/
def p11BlockEquiv : (Σ j : Fin 3, Fin (p11BlockSize j)) ≃ Fin 11 where
  toFun | ⟨0, x⟩ => ![0, 6, 8, 7] x | ⟨1, x⟩ => ![1, 5, 9] x | ⟨2, x⟩ => ![2, 4, 10, 3] x
  invFun
    | 0 => ⟨0, 0⟩ | 1 => ⟨1, 0⟩ | 2 => ⟨2, 0⟩ | 3 => ⟨2, 3⟩ | 4 => ⟨2, 1⟩
    | 5 => ⟨1, 1⟩ | 6 => ⟨0, 1⟩ | 7 => ⟨0, 3⟩ | 8 => ⟨0, 2⟩ | 9 => ⟨1, 2⟩ | 10 => ⟨2, 2⟩
  left_inv := by rintro ⟨j, x⟩; fin_cases j <;> fin_cases x <;> rfl
  right_inv := by intro u; fin_cases u <;> rfl

private lemma p11_chord_adj (u v : Fin 11) :
    (SimpleGraph.fromRel (fun a b : Fin 11 ↦ a = 3 ∧ b = 7)).Adj u v ↔
      (u = 3 ∧ v = 7) ∨ (u = 7 ∧ v = 3) := by
  rw [SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ h.2.imp id And.symm,
    fun h ↦ ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide, h.imp id And.symm⟩⟩

/-- `P_{11}` (`chord = false`) or `P_{11}` with chord `3 ~ 7` (`chord = true`). -/
def p11Graph (chord : Bool) : SimpleGraph (Fin 11) :=
  if chord then SimpleGraph.pathGraph 11 ⊔ SimpleGraph.fromRel (fun u v : Fin 11 ↦ u = 3 ∧ v = 7)
  else SimpleGraph.pathGraph 11

theorem p11Graph_adj (chord : Bool) (u v : Fin 11) :
    (p11Graph chord).Adj u v ↔ (SimpleGraph.pathGraph 11).Adj u v ∨
      (chord = true ∧ ((u = 3 ∧ v = 7) ∨ (u = 7 ∧ v = 3))) := by
  cases chord
  · simp [p11Graph]
  · simp only [p11Graph, ↓reduceIte, SimpleGraph.sup_adj, p11_chord_adj, true_and]

instance instDecidableRelP11Graph (chord : Bool) : DecidableRel (p11Graph chord).Adj :=
  fun u v ↦ decidable_of_iff _ (p11Graph_adj chord u v).symm

private noncomputable def p11BlockW : ∀ j : Fin 3, Fin (p11BlockSize j) → ℝ
  | 0 => ![1 / Real.sqrt 3, -(1 / Real.sqrt 3), 1 / Real.sqrt 3, 0]
  | 1 => threeHalfSqrtTuple
  | 2 => ![1 / Real.sqrt 3, -(1 / Real.sqrt 3), 1 / Real.sqrt 3, 0]

/-- Block-matrix system from Example `\label{6ex1}` on `P_{11}` (`chord = false`) and `P_{11}`
with chord `3 ~ 7` (`chord = true`), whose quotient matrix `blockQuotient` is `A(P_3)`. -/
noncomputable def p11ExmBlockSystem (chord : Bool) :
    BlockSystem 3 (fun j ↦ Fin (p11BlockSize j)) where
  M := (graphMatrix (p11Graph chord) .adj).reindex p11BlockEquiv.symm p11BlockEquiv.symm
  symm := by ext p q; exact ((graphMatrix_isSymm (p11Graph chord) .adj).apply _ _).symm
  w := p11BlockW
  w_ne := fun j h ↦ (by positivity : (1 / Real.sqrt 3 : ℝ) ≠ 0)
    (by fin_cases j <;> simpa [p11BlockW] using congrFun h 0)
  ev := 0; α := (SimpleGraph.pathGraph 3).adjMatrix ℝ; β := (SimpleGraph.pathGraph 3).adjMatrix ℝ
  diag_eig := by
    intro j; fin_cases j <;> cases chord <;> ext x <;> fin_cases x <;> simp [Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.reindex_apply,
      Matrix.submatrix_apply, graphMatrix_adj, SimpleGraph.adjMatrix_apply, p11Graph_adj,
      p11BlockEquiv, p11BlockW, threeHalfSqrtTuple, SimpleGraph.pathGraph_adj, Fin.isValue]
  upper_eig := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> cases chord <;> ext x <;>
      fin_cases x <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four,
        Matrix.reindex_apply, Matrix.submatrix_apply, graphMatrix_adj,
        SimpleGraph.adjMatrix_apply, p11Graph_adj, p11BlockEquiv, p11BlockW,
        threeHalfSqrtTuple, SimpleGraph.pathGraph_adj, Fin.isValue]
  lower_eig := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> cases chord <;> ext x <;>
      fin_cases x <;> simp [Matrix.mulVec, dotProduct, Matrix.transpose, Fin.sum_univ_three,
        Fin.sum_univ_four, Matrix.reindex_apply, Matrix.submatrix_apply, graphMatrix_adj,
        SimpleGraph.adjMatrix_apply, p11Graph_adj, p11BlockEquiv, p11BlockW,
        threeHalfSqrtTuple, SimpleGraph.pathGraph_adj, Fin.isValue]

theorem p11ExmBlockSystem_quotient (chord : Bool) :
    blockQuotient (p11ExmBlockSystem chord).ev (p11ExmBlockSystem chord).α
      (p11ExmBlockSystem chord).β = (SimpleGraph.pathGraph 3).adjMatrix ℝ := by
  let S := p11ExmBlockSystem chord
  ext i j; have hcol := congrFun (S.mulVec_blockLift j) ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩
  have hR : (∑ m : Fin 3, blockQuotient S.ev S.α S.β m j • blockLift S.w m)
      ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩ =
      blockQuotient S.ev S.α S.β i j * (1 / Real.sqrt 3) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun m _ hm ↦ by rw [blockLift_apply_ne _ hm.symm, mul_zero])
      fun hc ↦ absurd (Finset.mem_univ i) hc]
    fin_cases i <;> simp [S, p11ExmBlockSystem, p11BlockW]
  have hL : (S.M *ᵥ blockLift S.w j) ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩ =
      (SimpleGraph.pathGraph 3).adjMatrix ℝ i j * (1 / Real.sqrt 3) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single j
      (fun _ _ hm ↦ Finset.sum_eq_zero fun _ _ ↦ by rw [blockLift_apply_ne _ hm, mul_zero])
      fun hc ↦ absurd (Finset.mem_univ j) hc]
    simp_rw [blockLift_apply_same]; fin_cases i <;> fin_cases j <;> cases chord <;>
      simp [S, p11ExmBlockSystem, Matrix.reindex_apply, Matrix.submatrix_apply,
        Fin.sum_univ_three, Fin.sum_univ_four, graphMatrix_adj, SimpleGraph.adjMatrix_apply,
        p11Graph_adj, p11BlockEquiv, p11BlockW, threeHalfSqrtTuple, SimpleGraph.pathGraph_adj,
        Fin.isValue]
  rw [hL, hR] at hcol; exact (mul_right_cancel₀ (by positivity) hcol).symm

theorem p11ExmBlockSystem_pure (chord : Bool) (j : Fin 3) :
    IsRealPureState ((p11ExmBlockSystem chord).w j) := by
  rw [isRealPureState_def]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases j
  · simp [dotProduct, Fin.sum_univ_four, p11ExmBlockSystem, p11BlockW]; field_simp; norm_num [hsq]
  · simpa [p11ExmBlockSystem, p11BlockW, dotProduct, ← sq] using sum_sq_threeHalfSqrtTuple
  · simp [dotProduct, Fin.sum_univ_four, p11ExmBlockSystem, p11BlockW]; field_simp; norm_num [hsq]

private lemma blockLiftMatrix_apply_eq {k : ℕ} {B : Fin k → Type*}
    (w : ∀ j : Fin k, B j → ℝ) (p : Σ m : Fin k, B m) (j : Fin k) :
    blockLiftMatrix w p j = blockLift w j p := by
  simpa [Matrix.mulVec, dotProduct, vertexState_apply] using
    congrFun (blockLiftMatrix_mulVec_vertexState w j) p

private noncomputable def p11LiftMatrix : Matrix (Fin 11) (Fin 3) ℝ :=
  fun u j ↦ blockLift p11BlockW j (p11BlockEquiv.symm u)

private lemma p11LiftMatrix_mulVec_basis (j : Fin 3) : p11LiftMatrix *ᵥ vertexState j =
    mLState threeHalfSqrtTuple (![![0, 6, 8], ![1, 5, 9], ![2, 4, 10]] j) := by
  ext u
  have h : (p11LiftMatrix *ᵥ vertexState j) u = blockLift p11BlockW j (p11BlockEquiv.symm u) := by
    simp [p11LiftMatrix, Matrix.mulVec, dotProduct, vertexState_apply]
  rw [h]; fin_cases j <;> fin_cases u <;> simp [p11BlockEquiv, p11BlockW, Fin.sum_univ_three]

private lemma p11LiftMatrix_transpose_mul : p11LiftMatrixᵀ * p11LiftMatrix = 1 := by
  have hQ :=
    (p11ExmBlockSystem false).blockLiftMatrix_transpose_mul (p11ExmBlockSystem_pure false)
  ext i j; have hij := congrFun (congrFun hQ i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockLiftMatrix_apply_eq,
    p11ExmBlockSystem] at hij
  simpa [Matrix.mul_apply, Matrix.transpose_apply, p11LiftMatrix] using (Equiv.sum_comp
    p11BlockEquiv.symm (fun u ↦ blockLift p11BlockW i u * blockLift p11BlockW j u)).trans hij

private lemma p11LiftMatrix_intertwine (chord : Bool) :
    graphMatrix (p11Graph chord) .adj * p11LiftMatrix =
      p11LiftMatrix * (SimpleGraph.pathGraph 3).adjMatrix ℝ := by
  have hMQ := (p11ExmBlockSystem chord).mul_blockLiftMatrix; rw [p11ExmBlockSystem_quotient] at hMQ
  ext u j; have hij := congrFun (congrFun hMQ (p11BlockEquiv.symm u)) j
  simp only [Matrix.mul_apply, blockLiftMatrix_apply_eq, p11ExmBlockSystem, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hij
  simpa [Matrix.mul_apply, p11LiftMatrix, Equiv.symm_apply_apply] using
    (Equiv.sum_comp p11BlockEquiv fun y ↦ graphMatrix (p11Graph chord) .adj u y *
      blockLift p11BlockW j (p11BlockEquiv.symm y)).symm.trans hij

private lemma p11LiftMatrix_apply_three_or_seven (j : Fin 3) :
    (p11LiftMatrix *ᵥ vertexState j) 3 = 0 ∧ (p11LiftMatrix *ᵥ vertexState j) 7 = 0 := by
  rw [p11LiftMatrix_mulVec_basis]; fin_cases j <;> simp [Fin.sum_univ_three]

private lemma p11Graph_hasRealPSTAt_adj (chord : Bool) :
    HasRealPSTAt (graphMatrix (p11Graph chord) .adj)
      (mLState threeHalfSqrtTuple ![0, 6, 8]) (mLState threeHalfSqrtTuple ![2, 4, 10])
      (Real.pi / Real.sqrt 2) := by
  have hMQ := p11LiftMatrix_intertwine chord
  rw [← graphMatrix_adj (SimpleGraph.pathGraph 3)] at hMQ
  have h0 : p11LiftMatrix *ᵥ vertexState 0 = mLState threeHalfSqrtTuple ![0, 6, 8] :=
    p11LiftMatrix_mulVec_basis 0
  have h2 : p11LiftMatrix *ᵥ vertexState 2 = mLState threeHalfSqrtTuple ![2, 4, 10] :=
    p11LiftMatrix_mulVec_basis 2
  rw [← h0, ← h2]; exact (intertwine_hasRealPSTAt_iff hMQ p11LiftMatrix_transpose_mul
    (Real.pi / Real.sqrt 2)).mp pathGraph_three_pst_adj

/-- **Example `\label{6ex1}` (part 1)**: `P_{11}` exhibits adjacency PST between
`1/√3 (e_0 - e_6 + e_8)` and `1/√3 (e_2 - e_4 + e_{10})` at time `π / √2`. -/
theorem pathGraph_11_hasRealPSTAt_adj :
    HasRealPSTAt (graphMatrix (SimpleGraph.pathGraph 11) .adj)
      (mLState threeHalfSqrtTuple ![0, 6, 8]) (mLState threeHalfSqrtTuple ![2, 4, 10])
      (Real.pi / Real.sqrt 2) := by
  rw [show graphMatrix (SimpleGraph.pathGraph 11) .adj = graphMatrix (p11Graph false) .adj from by
    rw [graphMatrix_adj, graphMatrix_adj]; ext u v
    simp [SimpleGraph.adjMatrix_apply, p11Graph_adj]]
  exact p11Graph_hasRealPSTAt_adj false

/-- **Example `\label{6ex1}` (part 2)**: adding the chord `3 ~ 7` (`4 ~ 8` in 1-based indexing)
to `P_{11}` preserves adjacency PST at time `π / √2`. -/
theorem pathGraph_11_addEdge_hasRealPSTAt_adj :
    HasRealPSTAt
      (graphMatrix (SimpleGraph.pathGraph 11 ⊔
        SimpleGraph.fromRel (fun u v : Fin 11 ↦ u = 3 ∧ v = 7)) .adj)
      (mLState threeHalfSqrtTuple ![0, 6, 8]) (mLState threeHalfSqrtTuple ![2, 4, 10])
      (Real.pi / Real.sqrt 2) := by
  rw [show graphMatrix (SimpleGraph.pathGraph 11 ⊔
        SimpleGraph.fromRel (fun u v : Fin 11 ↦ u = 3 ∧ v = 7)) .adj =
      graphMatrix (p11Graph true) .adj from by
    rw [graphMatrix_adj, graphMatrix_adj]; ext u v
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.sup_adj, p11Graph_adj, p11_chord_adj,
      true_and]]
  exact p11Graph_hasRealPSTAt_adj true

/-- Exterior vertex type for Figure `\label{6fig1}`: `t₁` copies of `P_3` at `3`, `t₂` copies of
`P_3` at `7`, and `r` internal vertices on the extra path joining `3` and `7`. -/
abbrev Fig6Ext (t₁ t₂ r : ℕ) : Type := (Fin t₁ × Fin 3) ⊕ (Fin t₂ × Fin 3) ⊕ Fin r

/-- Graph of Figure `\label{6fig1}`: `P_{11}` with `t₁` disjoint copies of `P_3` at `3`, `t₂`
disjoint copies of `P_3` at `7`, and an `r`-vertex internal path joining `3` and `7` (`r = 0`
adds the chord `3 ~ 7`). -/
def fig6Graph (t₁ t₂ r : ℕ) : SimpleGraph (Fin 11 ⊕ Fig6Ext t₁ t₂ r) where
  Adj
    | .inl u, .inl v => (SimpleGraph.pathGraph 11).Adj u v ∨
        (r = 0 ∧ ((u = 3 ∧ v = 7) ∨ (u = 7 ∧ v = 3)))
    | .inl u, .inr (.inl (_, x)) | .inr (.inl (_, x)), .inl u => u = 3 ∧ x = 0
    | .inl u, .inr (.inr (.inl (_, y))) | .inr (.inr (.inl (_, y))), .inl u => u = 7 ∧ y = 0
    | .inl u, .inr (.inr (.inr k)) | .inr (.inr (.inr k)), .inl u =>
        (u = 3 ∧ k.1 = 0) ∨ (u = 7 ∧ k.1 + 1 = r)
    | .inr (.inl (i₁, x₁)), .inr (.inl (i₂, x₂)) => i₁ = i₂ ∧ (SimpleGraph.pathGraph 3).Adj x₁ x₂
    | .inr (.inr (.inl (j₁, y₁))), .inr (.inr (.inl (j₂, y₂))) =>
        j₁ = j₂ ∧ (SimpleGraph.pathGraph 3).Adj y₁ y₂
    | .inr (.inr (.inr k₁)), .inr (.inr (.inr k₂)) => (SimpleGraph.pathGraph r).Adj k₁ k₂
    | _, _ => False
  symm := ⟨by
    rintro (u | ⟨_, _⟩ | ⟨_, _⟩ | _) (v | ⟨_, _⟩ | ⟨_, _⟩ | _) h <;>
      first | exact h | exact ⟨h.1.symm, h.2.symm⟩ | exact h.symm |
      (rcases h with h | ⟨hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exact Or.inl h.symm;
        exact Or.inr ⟨hr, Or.inr ⟨rfl, rfl⟩⟩; exact Or.inr ⟨hr, Or.inl ⟨rfl, rfl⟩⟩)⟩
  loopless := ⟨by
    rintro (u | ⟨_, x⟩ | ⟨_, y⟩ | k) h
    · rcases h with h | ⟨_, ⟨rfl, h'⟩ | ⟨rfl, h'⟩⟩
      · exact (SimpleGraph.pathGraph 11).loopless.irrefl u h
      · simp at h'
      · simp at h'
    · exact (SimpleGraph.pathGraph 3).loopless.irrefl x h.2
    · exact (SimpleGraph.pathGraph 3).loopless.irrefl y h.2
    · exact (SimpleGraph.pathGraph r).loopless.irrefl k h⟩

theorem fig6Graph_adj (t₁ t₂ r : ℕ) (p q : Fin 11 ⊕ Fig6Ext t₁ t₂ r) :
    (fig6Graph t₁ t₂ r).Adj p q ↔ match p, q with
      | .inl u, .inl v => (SimpleGraph.pathGraph 11).Adj u v ∨
          (r = 0 ∧ ((u = 3 ∧ v = 7) ∨ (u = 7 ∧ v = 3)))
      | .inl u, .inr (.inl (_, x)) | .inr (.inl (_, x)), .inl u => u = 3 ∧ x = 0
      | .inl u, .inr (.inr (.inl (_, y))) | .inr (.inr (.inl (_, y))), .inl u => u = 7 ∧ y = 0
      | .inl u, .inr (.inr (.inr k)) | .inr (.inr (.inr k)), .inl u =>
          (u = 3 ∧ k.1 = 0) ∨ (u = 7 ∧ k.1 + 1 = r)
      | .inr (.inl (i₁, x₁)), .inr (.inl (i₂, x₂)) =>
          i₁ = i₂ ∧ (SimpleGraph.pathGraph 3).Adj x₁ x₂
      | .inr (.inr (.inl (j₁, y₁))), .inr (.inr (.inl (j₂, y₂))) =>
          j₁ = j₂ ∧ (SimpleGraph.pathGraph 3).Adj y₁ y₂
      | .inr (.inr (.inr k₁)), .inr (.inr (.inr k₂)) => (SimpleGraph.pathGraph r).Adj k₁ k₂
      | _, _ => False := by rfl

instance instDecidableRelFig6Graph (t₁ t₂ r : ℕ) : DecidableRel (fig6Graph t₁ t₂ r).Adj :=
  fun p q ↦ by
    rcases p with _ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rcases q with _ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;>
      exact decidable_of_iff _ (fig6Graph_adj t₁ t₂ r _ _).symm

private lemma p11_ext_hasRealPSTAt_adj {E : Type} [Fintype E] [DecidableEq E]
    (X : SimpleGraph (Fin 11 ⊕ E)) [DecidableRel X.Adj] (chord : Bool)
    (hinduced : ∀ u v : Fin 11, X.Adj (.inl u) (.inl v) ↔ (p11Graph chord).Adj u v)
    (hS : ∀ u : Fin 11, (∃ e : E, X.Adj (.inl u) (.inr e)) → u = 3 ∨ u = 7) :
    HasRealPSTAt (graphMatrix X .adj) (Sum.elim (mLState threeHalfSqrtTuple ![0, 6, 8]) 0)
      (Sum.elim (mLState threeHalfSqrtTuple ![2, 4, 10]) 0) (Real.pi / Real.sqrt 2) := by
  have hS' : ∀ u : Fin 11, (∃ e : E, X.Adj (.inl u) (.inr e)) →
      ∀ j : Fin 3, (p11LiftMatrix *ᵥ vertexState j) u = 0 := fun u hu j ↦ by
    rcases hS u hu with rfl | rfl
    · exact (p11LiftMatrix_apply_three_or_seven j).1
    · exact (p11LiftMatrix_apply_three_or_seven j).2
  have hMQ := p11LiftMatrix_intertwine chord
  rw [← graphMatrix_adj (SimpleGraph.pathGraph 3)] at hMQ
  have h0 : p11LiftMatrix *ᵥ vertexState 0 = mLState threeHalfSqrtTuple ![0, 6, 8] :=
    p11LiftMatrix_mulVec_basis 0
  have h2 : p11LiftMatrix *ᵥ vertexState 2 = mLState threeHalfSqrtTuple ![2, 4, 10] :=
    p11LiftMatrix_mulVec_basis 2
  have hpst := (induced_ext_hasRealPSTAt_iff hinduced .adj hMQ p11LiftMatrix_transpose_mul hS'
    (Real.pi / Real.sqrt 2) (a := 0) (b := 2)).mp
    (by rw [h0, h2]; exact p11Graph_hasRealPSTAt_adj chord)
  rwa [h0, h2] at hpst

/-- **Figure `\label{6fig1}`**: `fig6Graph t₁ t₂ r` exhibits adjacency PST between
`[u₁, 0]^T` and `[u₃, 0]^T` at time `π / √2` for all `t₁, t₂, r : ℕ`. -/
theorem fig6Graph_hasRealPSTAt_adj (t₁ t₂ r : ℕ) :
    HasRealPSTAt (graphMatrix (fig6Graph t₁ t₂ r) .adj)
      (Sum.elim (mLState threeHalfSqrtTuple ![0, 6, 8]) 0)
      (Sum.elim (mLState threeHalfSqrtTuple ![2, 4, 10]) 0) (Real.pi / Real.sqrt 2) := by
  refine p11_ext_hasRealPSTAt_adj (fig6Graph t₁ t₂ r) (decide (r = 0)) (fun u v ↦ ?_) ?_
  · rw [fig6Graph_adj, p11Graph_adj]; by_cases hr : r = 0 <;> simp [hr]
  · rintro u ⟨⟨_, _⟩ | ⟨_, _⟩ | _, h⟩ <;> rw [fig6Graph_adj] at h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

end ExampleAndFigure

/-! ### 4. Corollary `\label{6cor3}` -/

section CycleAttachP3

/-- Attach two disjoint copies of `P_3` (`Fin 3`) to vertices `a` and `b` of `G` by joining `a`
and `b` to vertex `0` of the respective copy. -/
def attachTwoP3 {V : Type*} (G : SimpleGraph V) (a b : V) :
    SimpleGraph (V ⊕ Fin 3 ⊕ Fin 3) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (.inl x) | .inr (.inl x), .inl u => u = a ∧ x = 0
    | .inl u, .inr (.inr y) | .inr (.inr y), .inl u => u = b ∧ y = 0
    | .inr (.inl x₁), .inr (.inl x₂) => (SimpleGraph.pathGraph 3).Adj x₁ x₂
    | .inr (.inr y₁), .inr (.inr y₂) => (SimpleGraph.pathGraph 3).Adj y₁ y₂
    | _, _ => False
  symm := ⟨by rintro (u | x₁ | y₁) (v | x₂ | y₂) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (u | _ | _) h <;>
    first | exact G.loopless.irrefl _ h | exact (SimpleGraph.pathGraph 3).loopless.irrefl _ h⟩

theorem attachTwoP3_adj {V : Type*} (G : SimpleGraph V) (a b : V) (p q : V ⊕ Fin 3 ⊕ Fin 3) :
    (attachTwoP3 G a b).Adj p q ↔ match p, q with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr (.inl x) | .inr (.inl x), .inl u => u = a ∧ x = 0
      | .inl u, .inr (.inr y) | .inr (.inr y), .inl u => u = b ∧ y = 0
      | .inr (.inl x₁), .inr (.inl x₂) => (SimpleGraph.pathGraph 3).Adj x₁ x₂
      | .inr (.inr y₁), .inr (.inr y₂) => (SimpleGraph.pathGraph 3).Adj y₁ y₂
      | _, _ => False := by rfl

instance instDecidableRelAttachTwoP3 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) : DecidableRel (attachTwoP3 G a b).Adj := fun p q ↦ by
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;>
    exact decidable_of_iff _ (attachTwoP3_adj G a b _ _).symm

private lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨
      (u.1 = 0 ∧ v.1 + 1 = n) ∨ (v.1 = 0 ∧ u.1 + 1 = n) := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 (x y : Fin n) : (x - y).1 = 1 ↔ y.1 + 1 = x.1 ∨ (x.1 = 0 ∧ y.1 + 1 = n) := by
    rw [Fin.val_sub]; have := x.isLt; have := y.isLt; by_cases hyx : y.1 ≤ x.1
    · rw [show n - y.1 + x.1 = n + (x.1 - y.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [h1 v u, h1 u v]; tauto

private lemma cycleGraph_adj_iff_add_sub {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  rw [SimpleGraph.cycleGraph_adj']
  have hone : (1 : Fin n).1 = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  constructor
  · rintro (h | h)
    · right; rw [eq_sub_iff_add_eq, add_comm]
      exact (eq_add_of_sub_eq (Fin.ext (h.trans hone.symm))).symm
    · left; rw [← sub_eq_iff_eq_add']; exact Fin.ext (h.trans hone.symm)
  · rintro (rfl | rfl)
    · right; rw [add_sub_cancel_left, hone]
    · left; rw [sub_sub_cancel, hone]

private lemma cycleGraph_walk_length_four {n : ℕ} [NeZero n] (hn : 5 ≤ n) {a b : Fin n}
    (w : (SimpleGraph.cycleGraph n).Walk a b) (hw : w.IsPath) (hlen : w.length = 4) :
    (w.getVert 1 = a + 1 ∧ w.getVert 3 = a + 3 ∧ b = a + 4) ∨
      (w.getVert 1 = a - 1 ∧ w.getVert 3 = a - 3 ∧ b = a - 4) := by
  have hne {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) (hij : i ≠ j) : w.getVert i ≠ w.getVert j := by
    intro h; have : w.support.length = 5 := by rw [SimpleGraph.Walk.length_support, hlen]
    rw [w.getVert_eq_support_getElem (by omega), w.getVert_eq_support_getElem (by omega)] at h
    exact hij (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hw.support_nodup
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) h))
  have step {u v z s : Fin n} (hs : s = 1 ∨ s = -1) (hv : v = u + s)
      (hvz : (SimpleGraph.cycleGraph n).Adj v z) (hne' : u ≠ z) : z = v + s := by
    rw [cycleGraph_adj_iff_add_sub (by omega)] at hvz
    rcases hs with rfl | rfl <;> rcases hvz with h | h
    · exact h
    · exact absurd (by rw [h, hv, add_sub_cancel_right]) hne'
    · exact absurd (by rw [h, hv, neg_add_cancel_right]) hne'
    · simpa [sub_eq_add_neg] using h
  have hstep (s : Fin n) (hs : s = 1 ∨ s = -1) (h1 : w.getVert 1 = a + s) :
      w.getVert 3 = a + s + s + s ∧ b = a + s + s + s + s := by
    have h2 : w.getVert 2 = a + s + s := by
      rw [← h1]
      exact step hs h1 (w.adj_getVert_succ (i := 1) (by omega))
        (fun h ↦ hne (i := 0) (j := 2) (by omega) (by omega) (by omega) (w.getVert_zero.trans h))
    have h3 : w.getVert 3 = a + s + s + s := by
      rw [← h2]
      exact step hs h2 (w.adj_getVert_succ (i := 2) (by omega))
        (by rw [← h1]; exact hne (i := 1) (j := 3) (by omega) (by omega) (by omega))
    have h4 : w.getVert 4 = a + s + s + s + s := by
      rw [← h3]
      exact step hs h3 (w.adj_getVert_succ (i := 3) (by omega))
        (by rw [← h2]; exact hne (i := 2) (j := 4) (by omega) (by omega) (by omega))
    exact ⟨h3, by rw [← h4, ← hlen, w.getVert_length]⟩
  have h13 : (1 : Fin n) + 1 + 1 = 3 := Fin.ext (by simp [Fin.val_add,
    Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 3 < n)])
  have h14 : (1 : Fin n) + 1 + 1 + 1 = 4 := Fin.ext (by simp [Fin.val_add,
    Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 4 < n)])
  rcases (cycleGraph_adj_iff_add_sub (by omega) a (w.getVert 1)).mp
      (by simpa using w.adj_getVert_succ (by omega : 0 < w.length)) with h1 | h1
  · obtain ⟨h3, h4⟩ := hstep 1 (Or.inl rfl) h1
    exact Or.inl ⟨h1, by rw [h3, add_assoc a, add_assoc a, h13],
      by rw [h4, add_assoc a, add_assoc a, add_assoc a, h14]⟩
  · obtain ⟨h3, h4⟩ := hstep (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using h1)
    exact Or.inr ⟨h1, by rw [h3, add_assoc a, add_assoc a, ← neg_add, ← neg_add, h13,
      ← sub_eq_add_neg], by rw [h4, add_assoc a, add_assoc a, add_assoc a, ← neg_add,
      ← neg_add, ← neg_add, h14, ← sub_eq_add_neg]⟩

private def cyclePosToFig6 {n : ℕ} (hn : 5 ≤ n) (a x : Fin n) :
    Fin 11 ⊕ Fig6Ext 0 0 (n - 5) :=
  let d := (x - a).1
  if h : d < 5 then .inl ⟨3 + d, by omega⟩
  else .inr (.inr (.inr ⟨n - 1 - d, by have := (x - a).isLt; omega⟩))

private lemma cyclePosToFig6_add {n : ℕ} [NeZero n] (hn : 5 ≤ n) (a : Fin n)
    {d : Fin n} (hd : d.1 < 5) : cyclePosToFig6 hn a (a + d) = .inl ⟨3 + d.1, by omega⟩ := by
  simp [cyclePosToFig6, add_sub_cancel_left, hd]

private def cycleAttachPosFun {n : ℕ} (hn : 5 ≤ n) (a : Fin n) :
    Fin n ⊕ Fin 3 ⊕ Fin 3 → Fin 11 ⊕ Fig6Ext 0 0 (n - 5)
  | .inl x => cyclePosToFig6 hn a x
  | .inr (.inl x) => .inl ⟨2 - x.1, by omega⟩ | .inr (.inr y) => .inl ⟨8 + y.1, by omega⟩

private lemma cycleAttachPosFun_map_rel_iff {n : ℕ} [NeZero n] (hn : 5 ≤ n) (a : Fin n)
    (p q : Fin n ⊕ Fin 3 ⊕ Fin 3) :
    (fig6Graph 0 0 (n - 5)).Adj (cycleAttachPosFun hn a p) (cycleAttachPosFun hn a q) ↔
      (attachTwoP3 (SimpleGraph.cycleGraph n) a (a + 4)).Adj p q := by
  have h4 : (4 : Fin n).1 = 4 := by simp [Nat.mod_eq_of_lt (by omega : 4 < n)]
  have h0 : ((0 : Fin 3) : ℕ) = 0 := rfl; have h3 : ((3 : Fin 11) : ℕ) = 3 := rfl
  have h7 : ((7 : Fin 11) : ℕ) = 7 := rfl
  have hL (x : Fin n) (x₂ : Fin 3) :
      (fig6Graph 0 0 (n - 5)).Adj (cyclePosToFig6 hn a x) (.inl ⟨2 - x₂.1, by omega⟩) ↔
        x = a ∧ x₂ = 0 := by
    rw [show x = a ↔ (x - a).1 = 0 from ⟨by rintro rfl; simp,
      fun h ↦ eq_of_sub_eq_zero (Fin.ext (by simp [h]))⟩]
    dsimp only [cyclePosToFig6]; have := x₂.isLt; split_ifs <;> rw [fig6Graph_adj] <;>
      dsimp only <;> simp only [SimpleGraph.pathGraph_adj, Fin.ext_iff, h0, h3, h7] <;> omega
  have hR (x : Fin n) (y₂ : Fin 3) :
      (fig6Graph 0 0 (n - 5)).Adj (cyclePosToFig6 hn a x) (.inl ⟨8 + y₂.1, by omega⟩) ↔
        x = a + 4 ∧ y₂ = 0 := by
    rw [show x = a + 4 ↔ (x - a).1 = 4 from ⟨by rintro rfl; simp only [add_sub_cancel_left, h4],
      fun h ↦ by rw [add_comm a 4]; exact eq_add_of_sub_eq (Fin.ext (by rw [h, h4]))⟩]
    dsimp only [cyclePosToFig6]; have := y₂.isLt; split_ifs <;> rw [fig6Graph_adj] <;>
      dsimp only <;> simp only [SimpleGraph.pathGraph_adj, Fin.ext_iff, h0, h3, h7] <;> omega
  rcases p with x | x₁ | y₁ <;> rcases q with y | x₂ | y₂ <;>
    rw [attachTwoP3_adj] <;> dsimp only [cycleAttachPosFun]
  · rw [show (SimpleGraph.cycleGraph n).Adj x y ↔ (SimpleGraph.cycleGraph n).Adj (x - a) (y - a)
      from by simp [SimpleGraph.cycleGraph_adj', sub_sub_sub_cancel_right],
      cycleGraph_adj_iff_val (by omega)]
    dsimp only [cyclePosToFig6]; have hx := (x - a).isLt; have hy := (y - a).isLt
    split_ifs <;> rw [fig6Graph_adj] <;> dsimp only
    · rw [SimpleGraph.pathGraph_adj]; simp_rw [Fin.ext_iff]; simp; omega
    · simp_rw [Fin.ext_iff]; simp; omega
    · simp_rw [Fin.ext_iff]; simp; omega
    · rw [SimpleGraph.pathGraph_adj]; dsimp only; omega
  · exact hL x x₂
  · exact hR x y₂
  · rw [(fig6Graph 0 0 (n - 5)).adj_comm]; exact hL y x₁
  · rw [fig6Graph_adj]; dsimp only
    fin_cases x₁ <;> fin_cases x₂ <;> simp [SimpleGraph.pathGraph_adj]
  · rw [fig6Graph_adj]; dsimp only
    fin_cases x₁ <;> fin_cases y₂ <;> simp [SimpleGraph.pathGraph_adj]
  · rw [(fig6Graph 0 0 (n - 5)).adj_comm]; exact hR y y₁
  · rw [fig6Graph_adj]; dsimp only
    fin_cases y₁ <;> fin_cases x₂ <;> simp [SimpleGraph.pathGraph_adj]
  · rw [fig6Graph_adj]; dsimp only
    fin_cases y₁ <;> fin_cases y₂ <;> simp [SimpleGraph.pathGraph_adj]

private def cycleAttachIsoPos {n : ℕ} [NeZero n] (hn : 5 ≤ n) (a : Fin n) :
    attachTwoP3 (SimpleGraph.cycleGraph n) a (a + 4) ≃g fig6Graph 0 0 (n - 5) where
  toFun := cycleAttachPosFun hn a
  invFun
    | .inl u => if h1 : u.1 < 3 then .inr (.inl ⟨2 - u.1, by omega⟩)
      else if h2 : u.1 < 8 then .inl (a + ⟨u.1 - 3, by omega⟩) else .inr (.inr ⟨u.1 - 8, by omega⟩)
    | .inr (.inl (i, _)) => Fin.elim0 i | .inr (.inr (.inl (j, _))) => Fin.elim0 j
    | .inr (.inr (.inr k)) => .inl (a + ⟨n - 1 - k.1, by omega⟩)
  left_inv := by
    rintro (x | x | y)
    · dsimp only [cycleAttachPosFun, cyclePosToFig6]
      have hx_eq : a + ⟨(x - a).1, (x - a).isLt⟩ = x := by
        rw [show (⟨(x - a).1, (x - a).isLt⟩ : Fin n) = x - a from Fin.ext rfl, add_sub_cancel]
      split_ifs
      · simp [show ¬3 + (x - a).1 < 3 by omega, show 3 + (x - a).1 < 8 by omega, hx_eq]
      · simp only [show n - 1 - (n - 1 - (x - a).1) = (x - a).1 by omega]
        exact congrArg Sum.inl hx_eq
    · fin_cases x <;> rfl
    · fin_cases y <;> rfl
  right_inv := by
    rintro (u | ⟨i, _⟩ | ⟨j, _⟩ | k)
    · fin_cases u <;> simp [cycleAttachPosFun, cyclePosToFig6]
    · exact Fin.elim0 i
    · exact Fin.elim0 j
    · dsimp only [cycleAttachPosFun, cyclePosToFig6]; have hk := k.isLt
      simp [add_sub_cancel_left, show ¬n - 1 - k.1 < 5 by omega,
        show n - 1 - (n - 1 - k.1) = k.1 by omega]
  map_rel_iff' := fun {p q} ↦ cycleAttachPosFun_map_rel_iff hn a p q

private def attachTwoP3NegIso {n : ℕ} [NeZero n] (a b : Fin n) :
    attachTwoP3 (SimpleGraph.cycleGraph n) a b ≃g
      attachTwoP3 (SimpleGraph.cycleGraph n) (-a) (-b) where
  toFun | .inl x => .inl (-x) | .inr (.inl x) => .inr (.inl x) | .inr (.inr y) => .inr (.inr y)
  invFun | .inl x => .inl (-x) | .inr (.inl x) => .inr (.inl x) | .inr (.inr y) => .inr (.inr y)
  left_inv := by rintro (x | x | y) <;> simp
  right_inv := by rintro (x | x | y) <;> simp
  map_rel_iff' := by
    rintro (x | x₁ | y₁) (y | x₂ | y₂) <;> simp only [Equiv.coe_fn_mk, attachTwoP3_adj]
    · simp only [SimpleGraph.cycleGraph_adj', neg_sub_neg, or_comm]
    all_goals simp [neg_inj]

/-- **Corollary `\label{6cor3}`**: if `a` and `b` in `C_n` (`n ≥ 5`) are joined by a path `w` of
length `4` and two disjoint copies of `P_3` are attached at `a` and `b`, the resulting graph
exhibits perfect `(3, L)`-state transfer (`L = (1/√3, -1/√3, 1/√3)`) at time `π / √2`. -/
theorem cycleGraph_attachP3_hasRealPSTAt_adj {n : ℕ} (hn : 5 ≤ n) {a b : Fin n}
    (w : (SimpleGraph.cycleGraph n).Walk a b) (hw : w.IsPath) (hlen : w.length = 4) :
    HasRealPSTAt (graphMatrix (attachTwoP3 (SimpleGraph.cycleGraph n) a b) .adj)
      (mLState threeHalfSqrtTuple ![Sum.inr (.inl 2), Sum.inl (w.getVert 3), Sum.inr (.inr 0)])
      (mLState threeHalfSqrtTuple ![Sum.inr (.inl 0), Sum.inl (w.getVert 1), Sum.inr (.inr 2)])
      (Real.pi / Real.sqrt 2) := by
  have : NeZero n := ⟨by omega⟩
  have hpos (c : Fin n) :
      HasRealPSTAt (graphMatrix (attachTwoP3 (SimpleGraph.cycleGraph n) c (c + 4)) .adj)
        (mLState threeHalfSqrtTuple ![Sum.inr (.inl 2), Sum.inl (c + 3), Sum.inr (.inr 0)])
        (mLState threeHalfSqrtTuple ![Sum.inr (.inl 0), Sum.inl (c + 1), Sum.inr (.inr 2)])
        (Real.pi / Real.sqrt 2) := by
    let e := cycleAttachIsoPos hn c
    have hcomp (f : Fin 3 → Fin n ⊕ Fin 3 ⊕ Fin 3) (g : Fin 3 → Fin 11)
        (hfg : ∀ k, e (f k) = .inl (g k)) :
        mLState threeHalfSqrtTuple f ∘ e.symm = Sum.elim (mLState threeHalfSqrtTuple g) 0 := by
      change _ ∘ e.toEquiv.symm = _; rw [mLState_comp_symm, ← mLState_comp_inl]
      congr 1; exact funext hfg
    have hu := hcomp ![Sum.inr (.inl 2), Sum.inl (c + 3), Sum.inr (.inr 0)] ![0, 6, 8] fun k ↦ by
      fin_cases k <;> try rfl
      change cyclePosToFig6 hn c (c + 3) = .inl 6
      simpa [Nat.mod_eq_of_lt (by omega : 3 < n)] using
        cyclePosToFig6_add hn c (d := 3) (by simp [Nat.mod_eq_of_lt (by omega : 3 < n)])
    have hv := hcomp ![Sum.inr (.inl 0), Sum.inl (c + 1), Sum.inr (.inr 2)] ![2, 4, 10] fun k ↦ by
      fin_cases k <;> try rfl
      change cyclePosToFig6 hn c (c + 1) = .inl 4
      simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using
        cyclePosToFig6_add hn c (d := 1) (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)])
    rw [iso_hasRealPSTAt_iff e .adj, hu, hv]; exact fig6Graph_hasRealPSTAt_adj 0 0 (n - 5)
  rcases cycleGraph_walk_length_four hn w hw hlen with ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩
  · subst h4; rw [h1, h3]; exact hpos a
  · subst h4; rw [h1, h3]; let e := attachTwoP3NegIso a (a - 4)
    have hneg (f g : Fin 3 → Fin n ⊕ Fin 3 ⊕ Fin 3) (hfg : ∀ k, e (f k) = g k) :
        mLState threeHalfSqrtTuple f ∘ e.symm = mLState threeHalfSqrtTuple g := by
      change _ ∘ e.toEquiv.symm = _; rw [mLState_comp_symm]; congr 1; exact funext hfg
    rw [iso_hasRealPSTAt_iff e .adj,
      hneg ![Sum.inr (.inl 2), Sum.inl (a - 3), Sum.inr (.inr 0)]
        ![Sum.inr (.inl 2), Sum.inl (-a + 3), Sum.inr (.inr 0)]
        (fun k ↦ by fin_cases k <;> simp [e, attachTwoP3NegIso]; abel),
      hneg ![Sum.inr (.inl 0), Sum.inl (a - 1), Sum.inr (.inr 2)]
        ![Sum.inr (.inl 0), Sum.inl (-a + 1), Sum.inr (.inr 2)]
        (fun k ↦ by fin_cases k <;> simp [e, attachTwoP3NegIso]; abel),
      show -(a - 4) = -a + 4 by abel]
    exact hpos (-a)

end CycleAttachP3

/-! ### 5. Infinite Families of Trees, Unicyclic, and Connected Graphs -/

section InfiniteFamilies

/-- Exterior vertex type for the tree family: `t` pendant leaves and a path of `l` vertices
attached at vertex `3` of `P_{11}`. -/
abbrev Tree6Ext (t l : ℕ) : Type := Fin t ⊕ Fin l

/-- Tree built from `P_{11}` on `Fin 11` by attaching `t` pendant leaves and a path `P_l`
(via vertex `0`) at vertex `3`. -/
def tree6Graph (t l : ℕ) : SimpleGraph (Fin 11 ⊕ Tree6Ext t l) where
  Adj
    | .inl u, .inl v => (SimpleGraph.pathGraph 11).Adj u v
    | .inl u, .inr (.inl _) | .inr (.inl _), .inl u => u = 3
    | .inl u, .inr (.inr k) | .inr (.inr k), .inl u => u = 3 ∧ k.1 = 0
    | .inr (.inr k₁), .inr (.inr k₂) => (SimpleGraph.pathGraph l).Adj k₁ k₂
    | _, _ => False
  symm := ⟨by rintro (u | i₁ | k₁) (v | i₂ | k₂) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (u | _ | k) h <;>
    first | exact h | exact (SimpleGraph.pathGraph _).loopless.irrefl _ h⟩

theorem tree6Graph_adj (t l : ℕ) (p q : Fin 11 ⊕ Tree6Ext t l) :
    (tree6Graph t l).Adj p q ↔ match p, q with
      | .inl u, .inl v => (SimpleGraph.pathGraph 11).Adj u v
      | .inl u, .inr (.inl _) | .inr (.inl _), .inl u => u = 3
      | .inl u, .inr (.inr k) | .inr (.inr k), .inl u => u = 3 ∧ k.1 = 0
      | .inr (.inr k₁), .inr (.inr k₂) => (SimpleGraph.pathGraph l).Adj k₁ k₂
      | _, _ => False := by rfl

instance instDecidableRelTree6Graph (t l : ℕ) : DecidableRel (tree6Graph t l).Adj :=
  fun p q ↦ by rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;>
    exact decidable_of_iff _ (tree6Graph_adj t l _ _).symm

private lemma degree_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
  have h : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
    ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_filter]

private lemma pathGraph_degree_le (m : ℕ) (k : Fin m) : (SimpleGraph.pathGraph m).degree k ≤
    (if 0 < k.1 then 1 else 0) + (if k.1 + 1 < m then 1 else 0) := by
  classical
  let s₁ : Finset (Fin m) := if h : 0 < k.1 then {⟨k.1 - 1, by omega⟩} else ∅
  let s₂ : Finset (Fin m) := if h : k.1 + 1 < m then {⟨k.1 + 1, h⟩} else ∅
  have hsub : (SimpleGraph.pathGraph m).neighborFinset k ⊆ s₁ ∪ s₂ := by
    intro w hw; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
    rw [Finset.mem_union]; rcases hw with h | h
    · right; have : k.1 + 1 < m := by have := w.isLt; omega
      simp [s₂, h]
    · left; have : 0 < k.1 := by omega
      simp [s₁, this, Fin.ext_iff]; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card hsub).trans
    ((Finset.card_union_le s₁ s₂).trans (Nat.add_le_add ?_ ?_))
  · dsimp [s₁]; split_ifs <;> simp
  · dsimp [s₂]; split_ifs <;> simp

private lemma pathGraph_sum_degrees (n : ℕ) :
    ∑ v : Fin (n + 1), (SimpleGraph.pathGraph (n + 1)).degree v = 2 * n := by
  have := (SimpleGraph.pathGraph (n + 1)).sum_degrees_eq_twice_card_edges
  have hcard := (SimpleGraph.isTree_pathGraph_add_one n).card_edgeFinset
  rw [Fintype.card_fin] at hcard; omega

private lemma sum_ite_eq_const {α : Type*} [Fintype α] [DecidableEq α] (a : α) (P : Prop)
    [Decidable P] : (∑ x : α, if x = a ∧ P then 1 else 0) = if P then 1 else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma fin_val_eq_zero_iff {m : ℕ} (k : Fin (m + 1)) : k.1 = 0 ↔ k = 0 := by
  rw [Fin.ext_iff, Fin.val_zero]

private lemma fin_val_succ_eq_iff {m : ℕ} (k : Fin (m + 1)) :
    k.1 + 1 = m + 1 ↔ k = ⟨m, Nat.lt_succ_self m⟩ := by rw [Fin.ext_iff]; dsimp only; omega

private lemma fig6_split_end {N : ℕ} (u : Fin 11) (k : Fin (N + 1)) :
    (if (u = 3 ∧ k.1 = 0) ∨ (u = 7 ∧ k.1 + 1 = N + 1) then 1 else 0) =
      (if u = 3 ∧ k = 0 then 1 else 0) +
        (if u = 7 ∧ k = ⟨N, Nat.lt_succ_self N⟩ then 1 else 0) := by
  simp_rw [fin_val_eq_zero_iff, fin_val_succ_eq_iff]
  by_cases h3 : u = 3 <;> by_cases h7 : u = 7 <;>
    first | exact absurd (h3.symm.trans h7) (by decide) | simp [h3, h7]

private lemma tree6Graph_connected (t N : ℕ) : (tree6Graph t (N + 1)).Connected := by
  have : Nonempty (Fin 11 ⊕ Tree6Ext t (N + 1)) := ⟨.inl 3⟩
  have hto3 : ∀ p : Fin 11 ⊕ Tree6Ext t (N + 1), (tree6Graph t (N + 1)).Reachable p (.inl 3) := by
    rintro (u | _ | k)
    · exact ((SimpleGraph.connected_pathGraph_add_one 10) u 3).map
        ⟨Sum.inl, fun h ↦ (tree6Graph_adj t (N + 1) _ _).mpr h⟩
    · exact SimpleGraph.Adj.reachable ((tree6Graph_adj t (N + 1) _ _).mpr rfl)
    · exact (((SimpleGraph.connected_pathGraph_add_one N) k 0).map
        ⟨fun x ↦ .inr (.inr x), fun h ↦ (tree6Graph_adj t (N + 1) _ _).mpr h⟩).trans
        (SimpleGraph.Adj.reachable ((tree6Graph_adj t (N + 1) (.inr (.inr 0)) (.inl 3)).mpr
          ⟨rfl, rfl⟩))
  exact ⟨fun p q ↦ (hto3 p).trans (hto3 q).symm⟩

private lemma tree6Graph_degree_inl (t N : ℕ) (u : Fin 11) :
    (tree6Graph t (N + 1)).degree (.inl u) =
      (SimpleGraph.pathGraph 11).degree u + (if u = 3 then t + 1 else 0) := by
  rw [degree_eq_sum_ite, degree_eq_sum_ite, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [tree6Graph_adj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hk0 (k : Fin (N + 1)) : (u = 3 ∧ k.1 = 0) ↔ (k = 0 ∧ u = 3) := by
    rw [fin_val_eq_zero_iff, and_comm]
  simp_rw [hk0, sum_ite_eq_const]; by_cases hu : u = 3 <;> simp [hu]

private lemma tree6Graph_degree_leaf (t N : ℕ) (i : Fin t) :
    (tree6Graph t (N + 1)).degree (.inr (.inl i)) = 1 := by
  rw [degree_eq_sum_ite, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [tree6Graph_adj]

private lemma tree6Graph_degree_tail (t N : ℕ) (k : Fin (N + 1)) :
    (tree6Graph t (N + 1)).degree (.inr (.inr k)) =
      (SimpleGraph.pathGraph (N + 1)).degree k + (if k = 0 then 1 else 0) := by
  rw [degree_eq_sum_ite, degree_eq_sum_ite, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [tree6Graph_adj, ↓reduceIte, Finset.sum_const_zero, zero_add,
    sum_ite_eq_const (3 : Fin 11), fin_val_eq_zero_iff, add_comm]

theorem tree6Graph_isTree (t N : ℕ) : (tree6Graph t (N + 1)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨tree6Graph_connected t N, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have hhand := (tree6Graph t (N + 1)).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hhand
  simp only [tree6Graph_degree_inl, tree6Graph_degree_leaf, tree6Graph_degree_tail,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, pathGraph_sum_degrees] at hhand
  simp [Fintype.card_sum]; omega

theorem tree6Graph_maxDegree {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    (tree6Graph (k - 3) (N + 1)).maxDegree = k := by
  have hdeg3 : (SimpleGraph.pathGraph 11).degree 3 = 2 := by decide
  have hle11 : ∀ u : Fin 11, (SimpleGraph.pathGraph 11).degree u ≤ 2 := by decide
  have h3 : (tree6Graph (k - 3) (N + 1)).degree (.inl 3) = k := by
    rw [tree6Graph_degree_inl]; simp [hdeg3]; omega
  refine le_antisymm ?_
    (h3.symm.trans_le ((tree6Graph (k - 3) (N + 1)).degree_le_maxDegree (.inl 3)))
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ k ?_; rintro (u | _ | m)
  · rw [tree6Graph_degree_inl]; by_cases hu : u = 3
    · subst hu; simp [hdeg3]; omega
    · have := hle11 u; simp [hu]; omega
  · rw [tree6Graph_degree_leaf]; omega
  · rw [tree6Graph_degree_tail]; have hle := pathGraph_degree_le (N + 1) m
    have hm0 : 0 < m.1 ↔ m ≠ 0 := by rw [ne_eq, ← fin_val_eq_zero_iff]; omega
    by_cases hm : m = 0 <;> simp_all <;> split_ifs at hle <;> omega

theorem tree6Graph_hasRealPSTAt_adj (t l : ℕ) :
    HasRealPSTAt (graphMatrix (tree6Graph t l) .adj)
      (Sum.elim (mLState threeHalfSqrtTuple ![0, 6, 8]) 0)
      (Sum.elim (mLState threeHalfSqrtTuple ![2, 4, 10]) 0) (Real.pi / Real.sqrt 2) := by
  refine p11_ext_hasRealPSTAt_adj (tree6Graph t l) false (fun u v ↦ ?_) ?_
  · rw [tree6Graph_adj, p11Graph_adj]; simp
  · rintro u ⟨_ | _, h⟩ <;> rw [tree6Graph_adj] at h <;>
      exact Or.inl (by first | exact h | exact h.1)

private lemma fig6Graph_connected (t N : ℕ) : (fig6Graph t 0 (N + 1)).Connected := by
  have : Nonempty (Fin 11 ⊕ Fig6Ext t 0 (N + 1)) := ⟨.inl 3⟩
  have hto3 : ∀ p : Fin 11 ⊕ Fig6Ext t 0 (N + 1), (fig6Graph t 0 (N + 1)).Reachable p (.inl 3) := by
    rintro (u | ⟨i, x⟩ | ⟨j, _⟩ | k)
    · exact ((SimpleGraph.connected_pathGraph_add_one 10) u 3).map
        ⟨Sum.inl, fun h ↦ (fig6Graph_adj t 0 (N + 1) _ _).mpr (Or.inl h)⟩
    · exact (((SimpleGraph.connected_pathGraph_add_one 2) x 0).map
        ⟨fun a ↦ Sum.inr (Sum.inl (i, a)), fun {a b} h ↦
          (fig6Graph_adj t 0 (N + 1) (Sum.inr (Sum.inl (i, a)))
            (Sum.inr (Sum.inl (i, b)))).mpr ⟨rfl, h⟩⟩).trans
        (SimpleGraph.Adj.reachable ((fig6Graph_adj t 0 (N + 1) (Sum.inr (Sum.inl (i, 0)))
          (.inl 3)).mpr ⟨rfl, rfl⟩))
    · exact Fin.elim0 j
    · exact (((SimpleGraph.connected_pathGraph_add_one N) k 0).map
        ⟨fun a ↦ Sum.inr (Sum.inr (Sum.inr a)),
          fun h ↦ (fig6Graph_adj t 0 (N + 1) _ _).mpr h⟩).trans
        (SimpleGraph.Adj.reachable ((fig6Graph_adj t 0 (N + 1) (Sum.inr (Sum.inr (Sum.inr 0)))
          (.inl 3)).mpr (Or.inl ⟨rfl, rfl⟩)))
  exact ⟨fun p q ↦ (hto3 p).trans (hto3 q).symm⟩

private lemma fig6Graph_degree_inl (t N : ℕ) (u : Fin 11) :
    (fig6Graph t 0 (N + 1)).degree (.inl u) = (SimpleGraph.pathGraph 11).degree u +
      (if u = 3 then t + 1 else 0) + (if u = 7 then 1 else 0) := by
  rw [degree_eq_sum_ite, degree_eq_sum_ite, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [fig6Graph_adj, Fintype.sum_empty, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, false_and, or_false, fig6_split_end]
  have hsum {α : Type} [Fintype α] [DecidableEq α] (v₀ : Fin 11) (a₀ : α) :
      (∑ a : α, if u = v₀ ∧ a = a₀ then 1 else 0) = if u = v₀ then 1 else 0 := by
    by_cases hu : u = v₀ <;> simp [hu]
  simp_rw [Finset.sum_add_distrib, hsum 3 (0 : Fin 3), hsum 3 (0 : Fin (N + 1)),
    hsum 7 (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))]
  by_cases h3 : u = 3 <;> by_cases h7 : u = 7 <;>
    first | exact absurd (h3.symm.trans h7) (by decide) | simp [h3, h7]

private lemma fig6Graph_degree_p1 (t N : ℕ) (p : Fin t × Fin 3) :
    (fig6Graph t 0 (N + 1)).degree (.inr (.inl p)) =
      (SimpleGraph.pathGraph 3).degree p.2 + (if p.2 = 0 then 1 else 0) := by
  rcases p with ⟨i, x⟩
  rw [degree_eq_sum_ite, degree_eq_sum_ite, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [fig6Graph_adj, ↓reduceIte, Finset.sum_const_zero, add_zero,
    sum_ite_eq_const (3 : Fin 11)]
  rw [Finset.sum_comm, add_comm]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [eq_comm (a := i)]; exact sum_ite_eq_const i _

private lemma fig6Graph_degree_path (t N : ℕ) (k : Fin (N + 1)) :
    (fig6Graph t 0 (N + 1)).degree (.inr (.inr (.inr k))) =
      (SimpleGraph.pathGraph (N + 1)).degree k +
        (if k = 0 then 1 else 0) + (if k = ⟨N, Nat.lt_succ_self N⟩ then 1 else 0) := by
  rw [degree_eq_sum_ite, degree_eq_sum_ite, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [fig6Graph_adj, ↓reduceIte, Finset.sum_const_zero, fig6_split_end,
    Finset.sum_add_distrib, sum_ite_eq_const]; omega

theorem fig6Graph_isUnicyclic (t N : ℕ) : (fig6Graph t 0 (N + 1)).IsUnicyclic := by
  rw [SimpleGraph.isUnicyclic_iff]; refine ⟨fig6Graph_connected t N, ?_⟩
  have hhand := (fig6Graph t 0 (N + 1)).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hhand
  simp only [fig6Graph_degree_inl, fig6Graph_degree_p1, fig6Graph_degree_path,
    Fintype.sum_empty, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    pathGraph_sum_degrees] at hhand
  have hp : (∑ p : Fin t × Fin 3, (SimpleGraph.pathGraph 3).degree p.2) +
      ∑ p : Fin t × Fin 3, (if p.2 = 0 then 1 else 0) = 5 * t := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; dsimp only
    simp only [pathGraph_sum_degrees 2]; simp; ring
  rw [hp] at hhand
  have hcardV : Fintype.card (Fin 11 ⊕ Fig6Ext t 0 (N + 1)) = 11 + (t * 3 + (N + 1)) := by
    simp [Fintype.card_sum, Fintype.card_prod]
  rw [hcardV]; omega

theorem fig6Graph_maxDegree {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    (fig6Graph (k - 3) 0 (N + 1)).maxDegree = k := by
  have hdeg3 : (SimpleGraph.pathGraph 11).degree 3 = 2 := by decide
  have hdeg7 : (SimpleGraph.pathGraph 11).degree 7 = 2 := by decide
  have hle11 : ∀ u : Fin 11, (SimpleGraph.pathGraph 11).degree u ≤ 2 := by decide
  have hle3 : ∀ x : Fin 3, (SimpleGraph.pathGraph 3).degree x ≤ 2 := by decide
  have h3 : (fig6Graph (k - 3) 0 (N + 1)).degree (.inl 3) = k := by
    rw [fig6Graph_degree_inl]; simp [hdeg3]; omega
  refine le_antisymm ?_
    (h3.symm.trans_le ((fig6Graph (k - 3) 0 (N + 1)).degree_le_maxDegree (.inl 3)))
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ k ?_; rintro (u | ⟨_, x⟩ | ⟨j, _⟩ | m)
  · rw [fig6Graph_degree_inl]; by_cases hu3 : u = 3
    · subst hu3; simp [hdeg3]; omega
    · by_cases hu7 : u = 7
      · subst hu7; simp [hdeg7]; omega
      · have := hle11 u; simp [hu3, hu7]; omega
  · rw [fig6Graph_degree_p1]; dsimp only; have := hle3 x; split_ifs <;> omega
  · exact Fin.elim0 j
  · rw [fig6Graph_degree_path]; have hle := pathGraph_degree_le (N + 1) m
    have hm0 : 0 < m.1 ↔ m ≠ 0 := by rw [ne_eq, ← fin_val_eq_zero_iff]; omega
    have hmN : m.1 + 1 < N + 1 ↔ m ≠ ⟨N, Nat.lt_succ_self N⟩ := by
      rw [ne_eq, ← fin_val_succ_eq_iff]; have := m.isLt; omega
    by_cases h0 : m = 0 <;> by_cases hN : m = ⟨N, Nat.lt_succ_self N⟩ <;> simp_all <;> omega

private lemma exists_reindex_p11_pst {E : Type} [Fintype E] [DecidableEq E]
    (X : SimpleGraph (Fin 11 ⊕ E)) [DecidableRel X.Adj]
    (hpst : HasRealPSTAt (graphMatrix X .adj)
      (Sum.elim (mLState threeHalfSqrtTuple ![0, 6, 8]) 0)
      (Sum.elim (mLState threeHalfSqrtTuple ![2, 4, 10]) 0) (Real.pi / Real.sqrt 2)) :
    let n := Fintype.card (Fin 11 ⊕ E)
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (_ : X ≃g G) (j₁ j₂ : Fin 3 ↪ Fin n),
      Disjoint (Set.range j₁) (Set.range j₂) ∧ HasRealPST (graphMatrix G .adj)
        (mLState threeHalfSqrtTuple j₁) (mLState threeHalfSqrtTuple j₂) := by
  let n := Fintype.card (Fin 11 ⊕ E); let e : (Fin 11 ⊕ E) ≃ Fin n := Fintype.equivFin _
  let G : SimpleGraph (Fin n) := X.comap e.symm
  let eIso : X ≃g G := { toEquiv := e, map_rel_iff' := by intro x y; simp [G] }
  let inj (f : Fin 3 → Fin 11) (hf : Function.Injective f) : Fin 3 ↪ Fin n :=
    ⟨e ∘ Sum.inl ∘ f, e.injective.comp (Sum.inl_injective.comp hf)⟩
  let j₁ := inj ![0, 6, 8] (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all)
  let j₂ := inj ![2, 4, 10] (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all)
  have hdisj : Disjoint (Set.range j₁) (Set.range j₂) := by
    rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    have h' := Sum.inl_injective (e.injective h); fin_cases a <;> fin_cases b <;> simp at h'
  have h0 : HasRealPST (graphMatrix G .adj)
      ((Sum.elim (mLState threeHalfSqrtTuple ![0, 6, 8]) (0 : E → ℝ)) ∘ eIso.symm)
      ((Sum.elim (mLState threeHalfSqrtTuple ![2, 4, 10]) (0 : E → ℝ)) ∘ eIso.symm) := by
    rw [hasRealPST_def]
    exact ⟨Real.pi / Real.sqrt 2, (iso_hasRealPSTAt_iff eIso .adj _ _ _).mp hpst⟩
  have hst (f : Fin 3 → Fin 11) : (Sum.elim (mLState threeHalfSqrtTuple f) (0 : E → ℝ)) ∘
      eIso.symm = mLState threeHalfSqrtTuple (e ∘ Sum.inl ∘ f) := by
    change _ ∘ eIso.toEquiv.symm = _; rw [← mLState_comp_inl, mLState_comp_symm]
  rw [hst ![0, 6, 8], hst ![2, 4, 10]] at h0; exact ⟨G, inferInstance, eIso, j₁, j₂, hdisj, h0⟩

/-- **Infinite-family corollary (trees)**: for every `k ≥ 3`, there exist arbitrarily large finite
trees of maximum degree `k` exhibiting perfect `(3, L)`-state transfer (`L = (1/√3, -1/√3, 1/√3)`)
with respect to the adjacency matrix. -/
theorem exists_tree_maxDegree_hasMLStatePST {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsTree ∧ G.maxDegree = k ∧
      ∃ j₁ j₂ : Fin 3 ↪ Fin n, Disjoint (Set.range j₁) (Set.range j₂) ∧
        HasRealPST (graphMatrix G .adj) (mLState threeHalfSqrtTuple j₁)
          (mLState threeHalfSqrtTuple j₂) := by
  obtain ⟨G, _, eIso, j₁, j₂, hdisj, hpst⟩ := exists_reindex_p11_pst
    (tree6Graph (k - 3) (N + 1)) (tree6Graph_hasRealPSTAt_adj (k - 3) (N + 1))
  have hn : N ≤ Fintype.card (Fin 11 ⊕ Tree6Ext (k - 3) (N + 1)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  exact ⟨_, hn, G, _, (eIso.isTree_iff).mp (tree6Graph_isTree (k - 3) N),
    (eIso.maxDegree_eq).symm.trans (tree6Graph_maxDegree hk N), j₁, j₂, hdisj, hpst⟩

/-- **Infinite-family corollary (unicyclic graphs)**: for every `k ≥ 3`, there exist arbitrarily
large finite unicyclic graphs of maximum degree `k` exhibiting perfect `(3, L)`-state transfer
(`L = (1/√3, -1/√3, 1/√3)`) with respect to the adjacency matrix. -/
theorem exists_unicyclic_maxDegree_hasMLStatePST {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsUnicyclic ∧ G.maxDegree = k ∧
      ∃ j₁ j₂ : Fin 3 ↪ Fin n, Disjoint (Set.range j₁) (Set.range j₂) ∧
        HasRealPST (graphMatrix G .adj) (mLState threeHalfSqrtTuple j₁)
          (mLState threeHalfSqrtTuple j₂) := by
  obtain ⟨G, _, eIso, j₁, j₂, hdisj, hpst⟩ := exists_reindex_p11_pst
    (fig6Graph (k - 3) 0 (N + 1)) (fig6Graph_hasRealPSTAt_adj (k - 3) 0 (N + 1))
  have hn : N ≤ Fintype.card (Fin 11 ⊕ Fig6Ext (k - 3) 0 (N + 1)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  exact ⟨_, hn, G, _, (eIso.isUnicyclic_iff).mp (fig6Graph_isUnicyclic (k - 3) N),
    (eIso.maxDegree_eq).symm.trans (fig6Graph_maxDegree hk N), j₁, j₂, hdisj, hpst⟩

/-- **Infinite-family corollary (connected graphs)**: for every `k ≥ 3`, there exist arbitrarily
large finite connected graphs of maximum degree `k` exhibiting perfect `(3, L)`-state transfer
(`L = (1/√3, -1/√3, 1/√3)`) with respect to the adjacency matrix. -/
theorem exists_connected_maxDegree_hasMLStatePST {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.maxDegree = k ∧
      ∃ j₁ j₂ : Fin 3 ↪ Fin n, Disjoint (Set.range j₁) (Set.range j₂) ∧
        HasRealPST (graphMatrix G .adj) (mLState threeHalfSqrtTuple j₁)
          (mLState threeHalfSqrtTuple j₂) := by
  obtain ⟨n, hn, G, _, hTree, hMax, j₁, j₂, hdisj, hpst⟩ :=
    exists_tree_maxDegree_hasMLStatePST hk N
  exact ⟨n, hn, G, _, hTree.connected, hMax, j₁, j₂, hdisj, hpst⟩

end InfiniteFamilies

end Papers.arxiv_2609_12725
