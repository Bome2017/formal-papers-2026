module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15531.GraphMatrices

/-!
# Graph-Based Forward-Backward Iteration Operator and Conical Averagedness

Formalization of the graph-based forward-backward resolvent, iteration operator, change-of-variables
correspondence, conical averagedness, and fixed-point consensus properties in Section 5.1
(`\label{s:graph-FB}`, Lemma 5.2 `\label{l:construction}`, `final-arxiv.tex` L753–767) of Atenas,
Dao, and Tam (`arXiv:2601.15531v2`, *Variable Stepsize Distributed Forward-Backward Splitting
Methods as Relocated Fixed-Point Iterations*):

1. **General matrix-parameterized graph resolvent and operator
   (`\eqref{e:graph-FB-operator}`–`\eqref{e:graph-resolvents}`, Lemma 5.2
   `\label{l:construction}`)**: `graphFBResolventStep`, `graphFBResolventOfMatrix`, and
   `graphFBOpOfMatrix` for an arbitrary matrix $S \in \mathbb{R}^{n \times m}$ (in particular any
   onto Laplacian decomposition `IsOntoLapDecomp G' S` of any connected spanning subdigraph
   $G' \le G$), together with their spanning-tree incidence specializations `graphFBResolvent` and
   `graphFBOp`.
2. **Change-of-variables bridge (`\eqref{e:graph-change-of-variables}`)**:
   `graphFBResolventOfMatrix_eq_fbResolvent_half` ($\mathbf{x}^\gamma(\mathbf{z})$ at half-degrees
   $d_i = \kappa_i / 2$, stepsize $\gamma / 2$, and $\frac{1}{2}\mathbf{z}$) and
   `graphFBOpOfMatrix_eq_two_smul_fbOp_half` ($T_{\theta, \gamma}(\mathbf{z}) =
   2\,T_{\theta/2, \gamma/2}(\frac{1}{2}\mathbf{z})$), together with their spanning-tree
   specializations `graphFBResolvent_eq_fbResolvent_half` and `graphFBOp_eq_two_smul_fbOp_half`
   (see `Papers/arxiv_2601_15531/README.md`, `## Formalization Notes`, for the scaling direction in
   `\eqref{e:graph-change-of-variables}`).
3. **Conical averagedness and fixed-point consensus**: `graphCocoConstantOfMatrix`,
   `graphFBOpOfMatrix_isConicallyAveraged` with modulus $\frac{2\theta}{4 - \gamma \mu}$ for
   $\gamma \mu < 4$, `mem_fixedPoints_graphFBOpOfMatrix_iff_const`, and
   `nonempty_fixedPoints_graphFBOpOfMatrix_iff_nonempty_zeroSet` for any connected spanning
   subdigraph $G' \le G$ and onto Laplacian decomposition $S$ of $G'$, together with the
   spanning-tree specializations `graphCocoConstant`, `graphFBOp_isConicallyAveraged`,
   `mem_fixedPoints_graphFBOp_iff_const`, and
   `nonempty_fixedPoints_graphFBOp_iff_nonempty_zeroSet`.

## Main declarations

- `graphFBResolventStep`, `graphFBResolventOfMatrix`, `graphFBResolventOfMatrix_apply`,
  `graphFBOpOfMatrix`, `graphFBOpOfMatrix_apply`, `graphCocoConstantOfMatrix`,
  `graphCocoConstantOfMatrix_nonneg`
- `graphFBResolventOfMatrix_eq_fbResolvent_half`, `graphFBOpOfMatrix_eq_two_smul_fbOp_half`,
  `mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp`,
  `mem_fixedPoints_graphFBOpOfMatrix_iff_const`, `graphFBOpOfMatrix_isConicallyAveraged`,
  `nonempty_fixedPoints_graphFBOpOfMatrix_iff_nonempty_zeroSet`
- `graphFBResolvent`, `graphFBResolvent_apply`, `graphFBOp`, `graphFBOp_apply`,
  `graphCocoConstant`, `graphFBResolvent_eq_fbResolvent_half`, `graphFBOp_eq_two_smul_fbOp_half`,
  `mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp`, `mem_fixedPoints_graphFBOp_iff_const`,
  `graphFBOp_isConicallyAveraged`, `nonempty_fixedPoints_graphFBOp_iff_nonempty_zeroSet`

## Source correspondence

- Section 5.1, Lemma 5.2 (`\label{l:construction}`, `final-arxiv.tex`
  L753–767): `\eqref{e:graph-FB-operator}` (`graphFBOpOfMatrix`, `graphFBOp`),
  `\eqref{e:graph-resolvents}` (`graphFBResolventOfMatrix`, `graphFBResolvent`),
  `\eqref{e:graph-change-of-variables}` (`graphFBResolventOfMatrix_eq_fbResolvent_half`,
  `graphFBOpOfMatrix_eq_two_smul_fbOp_half`, `graphFBResolvent_eq_fbResolvent_half`,
  `graphFBOp_eq_two_smul_fbOp_half`), and conical averagedness / consensus characterizations of
  `graphFBOpOfMatrix` and `graphFBOp` (see `Papers/arxiv_2601_15531/README.md`,
  `## Formalization Notes`, for the change-of-variables scaling direction).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_15531

open MonotoneOperator

section GraphOperator

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Coordinatewise causal resolvent step (`\eqref{e:graph-resolvents}`, Lemma 5.2
`\label{l:construction}`) for an arbitrary matrix $M \in \mathbb{R}^{n \times m}$. -/
@[expose]
noncomputable def graphFBResolventStep {m : ℕ} (G : Digraph (Fin n)) (M : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin n) (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) (x : Fin n → X) : X := by
  classical
  exact if hi : (i : ℕ) = 0 then
    resolvent (A i) (γ / digraphDegree G i) ((digraphDegree G i)⁻¹ • kroneckerActLp M z i)
  else
    resolvent (A i) (γ / digraphDegree G i)
      ((digraphDegree G i)⁻¹ •
        ((2 : ℝ) • ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ G.Adj j i), x j -
          γ • B ⟨(i : ℕ) - 1, by omega⟩ (x (h i)) + kroneckerActLp M z i))

/-- Definitional unfolding of `graphFBResolventStep`. -/
theorem graphFBResolventStep_def {m : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (M : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (γ : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X))
    (i : Fin n) (x : Fin n → X) :
    graphFBResolventStep G M h A B γ z i x =
      if hi : (i : ℕ) = 0 then
        resolvent (A i) (γ / digraphDegree G i) ((digraphDegree G i)⁻¹ • kroneckerActLp M z i)
      else
        resolvent (A i) (γ / digraphDegree G i)
          ((digraphDegree G i)⁻¹ •
            ((2 : ℝ) • ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ G.Adj j i), x j -
              γ • B ⟨(i : ℕ) - 1, by omega⟩ (x (h i)) + kroneckerActLp M z i)) := by
  classical
  dsimp only [graphFBResolventStep]
  split_ifs <;> congr!

private lemma graphFBResolventStep_causal {m : ℕ} (G : Digraph (Fin n))
    (hG : IsOrderedDigraph G) (M : Matrix (Fin n) (Fin m) ℝ) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) (x y : Fin n → X)
    (hxy : ∀ t < i, x t = y t) :
    graphFBResolventStep G M h A B γ z i x = graphFBResolventStep G M h A B γ z i y := by
  classical
  rw [graphFBResolventStep_def, graphFBResolventStep_def]
  by_cases hi : (i : ℕ) = 0
  · simp [hi]
  · simp only [hi, ↓reduceDIte]
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ G.Adj j i), x j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ G.Adj j i), y j :=
      Finset.sum_congr rfl fun j hj ↦ hxy j (hG.lt (Finset.mem_filter.mp hj).2)
    have hhi : h i < i := Fin.lt_def.mpr (hh i (Nat.pos_of_ne_zero hi))
    rw [hsum, hxy (h i) hhi]

/-- Graph-based forward-backward resolvent mapping $\mathbf{x}^\gamma(\mathbf{z}) \in X^n$
parameterized by an arbitrary matrix $S \in \mathbb{R}^{n \times m}$
(`\eqref{e:graph-resolvents}`, Lemma 5.2 `\label{l:construction}`). -/
@[expose] noncomputable def graphFBResolventOfMatrix {m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (γ : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    PiLp 2 (fun _ : Fin n ↦ X) :=
  WithLp.toLp 2 (causalFixedPt (graphFBResolventStep G S h A B γ z))

/-- Definitional unfolding of `graphFBResolventOfMatrix`. -/
theorem graphFBResolventOfMatrix_def {m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (γ : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    graphFBResolventOfMatrix G S h A B γ z =
      WithLp.toLp 2 (causalFixedPt (graphFBResolventStep G S h A B γ z)) :=
  rfl

/-- Coordinatewise fixed-point evaluation of `graphFBResolventOfMatrix`. -/
theorem graphFBResolventOfMatrix_apply {m : ℕ} (G : Digraph (Fin n)) (hG : IsOrderedDigraph G)
    (S : Matrix (Fin n) (Fin m) ℝ) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) :
    graphFBResolventOfMatrix G S h A B γ z i =
      graphFBResolventStep G S h A B γ z i
        (WithLp.ofLp (graphFBResolventOfMatrix G S h A B γ z)) :=
  causalFixedPt_eq (graphFBResolventStep_causal G hG S hh A B γ z) i

/-- Graph-based forward-backward iteration operator
$T_{\theta,\gamma}(\mathbf{z}) =
\mathbf{z} - \theta\,\mathbf{S}^\top \mathbf{x}^\gamma(\mathbf{z})$
for an arbitrary matrix $S \in \mathbb{R}^{n \times m}$
(`\eqref{e:graph-FB-operator}`, Lemma 5.2 `\label{l:construction}`). -/
@[expose] noncomputable def graphFBOpOfMatrix {m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (θ γ : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    PiLp 2 (fun _ : Fin m ↦ X) :=
  z - θ • kroneckerActLp Sᵀ (graphFBResolventOfMatrix G S h A B γ z)

/-- Definitional unfolding of `graphFBOpOfMatrix`. -/
theorem graphFBOpOfMatrix_def {m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (θ γ : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    graphFBOpOfMatrix G S h A B θ γ z =
      z - θ • kroneckerActLp Sᵀ (graphFBResolventOfMatrix G S h A B γ z) :=
  rfl

/-- Coordinatewise evaluation of `graphFBOpOfMatrix`. -/
@[simp, grind =]
theorem graphFBOpOfMatrix_apply {m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (θ γ : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) (j : Fin m) :
    graphFBOpOfMatrix G S h A B θ γ z j =
      z j - θ • ∑ i : Fin n, S i j • graphFBResolventOfMatrix G S h A B γ z i := by
  simp [graphFBOpOfMatrix_def, kroneckerActLp_apply, Matrix.transpose_apply]

/-- Spectral cocoercivity constant $\mu = \beta \|(P^\top - R)(S^\top)^\dagger\|^2$ for the
graph-based distributed forward-backward operator parameterized by an arbitrary matrix `S`. -/
@[expose] noncomputable def graphCocoConstantOfMatrix {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin n) (β : ℝ) : ℝ :=
  fbCocoConstant (graphMatrixP n) (graphMatrixR n h) S β

/-- Definitional unfolding of `graphCocoConstantOfMatrix`. -/
theorem graphCocoConstantOfMatrix_def {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin n) (β : ℝ) :
    graphCocoConstantOfMatrix S h β =
      fbCocoConstant (graphMatrixP n) (graphMatrixR n h) S β :=
  rfl

/-- Nonnegativity of `graphCocoConstantOfMatrix` for `0 ≤ β`. -/
theorem graphCocoConstantOfMatrix_nonneg {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin n) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ graphCocoConstantOfMatrix S h β :=
  fbCocoConstant_nonneg _ _ _ hβ

/-- **Change-of-variables identity (`\eqref{e:graph-change-of-variables}`, Lemma 5.2
`\label{l:construction}`)**: for any matrix $S \in \mathbb{R}^{n \times m}$, the graph resolvent
at `(γ, z)` equals the general distributed forward-backward resolvent at half-degrees
`d_i = κ_i / 2`, stepsize `γ / 2`, and vector `(1 / 2) • z`. -/
theorem graphFBResolventOfMatrix_eq_fbResolvent_half {m : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (S : Matrix (Fin n) (Fin m) ℝ) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    graphFBResolventOfMatrix G S h A B γ z =
      fbResolvent (digraphHalfDegree G) S (digraphInAdjMatrix G)
        (graphMatrixP n) (graphMatrixR n h) A B (γ / 2) ((1 / 2 : ℝ) • z) := by
  classical
  ext i
  refine (wellFounded_lt (α := Fin n)).induction (C := fun k ↦
    graphFBResolventOfMatrix G S h A B γ z k =
      fbResolvent (digraphHalfDegree G) S (digraphInAdjMatrix G)
        (graphMatrixP n) (graphMatrixR n h) A B (γ / 2) ((1 / 2 : ℝ) • z) k) i fun k ih ↦ ?_
  rw [graphFBResolventOfMatrix_apply G hG S hh, graphFBResolventStep_def, fbResolvent_apply,
    fbResolventStep_def]
  have hstep : (γ / 2) / digraphHalfDegree G k = γ / digraphDegree G k := by
    rw [digraphHalfDegree_def]; ring
  have hinv_d : (digraphHalfDegree G k)⁻¹ = 2 * (digraphDegree G k)⁻¹ := by
    rw [digraphHalfDegree_def, inv_div]; ring
  have hM_half : kroneckerActLp S ((1 / 2 : ℝ) • z) k =
      (1 / 2 : ℝ) • kroneckerActLp S z k := by
    rw [kroneckerActLp_smul]; rfl
  rw [hstep, hinv_d, hM_half]
  by_cases hk0 : (k : ℕ) = 0
  · simp only [hk0, ↓reduceDIte]
    have hIio0 : Finset.Iio k = ∅ := by
      ext j; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
      exact Fin.le_def.mpr (by omega)
    have hP0 : fbStepP (graphMatrixP n) (graphMatrixR n h) B k
        (WithLp.ofLp (fbResolvent (digraphHalfDegree G) S
          (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) A B (γ / 2)
          ((1 / 2 : ℝ) • z))) = 0 := by
      rw [fbStepP_def]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exfalso; have := (Finset.mem_filter.mp hj).2; omega
    rw [hIio0, Finset.sum_empty, hP0, smul_zero, sub_zero, add_zero, mul_smul, smul_smul,
      smul_smul]
    congr 2
    ring
  · simp only [hk0, ↓reduceDIte]
    have hN_eq : ∑ j ∈ Finset.Iio k, digraphInAdjMatrix G k j •
        fbResolvent (digraphHalfDegree G) S (digraphInAdjMatrix G)
          (graphMatrixP n) (graphMatrixR n h) A B (γ / 2) ((1 / 2 : ℝ) • z) j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ G.Adj j k),
          WithLp.ofLp (graphFBResolventOfMatrix G S h A B γ z) j := by
      have hsub : ∀ j ∈ Finset.Iio k, digraphInAdjMatrix G k j •
          fbResolvent (digraphHalfDegree G) S (digraphInAdjMatrix G)
            (graphMatrixP n) (graphMatrixR n h) A B (γ / 2) ((1 / 2 : ℝ) • z) j =
          if G.Adj j k then WithLp.ofLp (graphFBResolventOfMatrix G S h A B γ z) j else 0 := by
        intro j hj
        rw [digraphInAdjMatrix_apply, ← ih j (Finset.mem_Iio.mp hj)]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hG.lt h, h⟩⟩
    have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk0
    have hP_eq : fbStepP (graphMatrixP n) (graphMatrixR n h) B k
        (WithLp.ofLp (fbResolvent (digraphHalfDegree G) S
          (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) A B (γ / 2)
          ((1 / 2 : ℝ) • z))) =
        B ⟨(k : ℕ) - 1, by omega⟩ (graphFBResolventOfMatrix G S h A B γ z (h k)) := by
      rw [fbStepP_def]
      let j₀ : Fin (n - 1) := ⟨(k : ℕ) - 1, by omega⟩
      have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ (j : ℕ) < (k : ℕ)) := by
        simp [j₀, hk_pos]
      rw [Finset.sum_eq_single j₀]
      · have hPk : graphMatrixP n k j₀ = 1 := by simp [graphMatrixP_apply, j₀]; omega
        have hR_sum : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j₀ : ℕ)),
            graphMatrixR n h j₀ t • fbResolvent (digraphHalfDegree G) S
              (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) A B (γ / 2)
              ((1 / 2 : ℝ) • z) t =
            graphFBResolventOfMatrix G S h A B γ z (h k) := by
          have hk_eq : (⟨(j₀ : ℕ) + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp [j₀]; omega)
          have hhk_mem : h k ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j₀ : ℕ)) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀]
            have := hh k hk_pos
            omega
          rw [Finset.sum_eq_single (h k)]
          · simp only [graphMatrixR_apply, hk_eq, ↓reduceIte, one_smul]
            exact (ih (h k) (Fin.lt_def.mpr (hh k hk_pos))).symm
          · intro t _ hth
            simp [graphMatrixR_apply, hk_eq, hth]
          · intro habs; exact absurd hhk_mem habs
        rw [hPk, one_smul, hR_sum]
      · intro j _ hjj₀
        have hj_ne : (k : ℕ) ≠ (j : ℕ) + 1 := by
          intro heq
          apply hjj₀
          ext
          dsimp [j₀]
          omega
        simp [graphMatrixP_apply, hj_ne]
      · intro habs; exact absurd hj₀_mem habs
    rw [hN_eq, hP_eq]
    congr 1
    simp only [smul_sub, smul_add, smul_smul]
    rw [show (digraphDegree G k)⁻¹ * (2 : ℝ) = 2 * (digraphDegree G k)⁻¹ by ring,
      show (2 : ℝ) * (digraphDegree G k)⁻¹ * (1 / 2 : ℝ) = (digraphDegree G k)⁻¹ by ring,
      show (2 : ℝ) * (digraphDegree G k)⁻¹ * (γ / 2) = (digraphDegree G k)⁻¹ * γ by ring]
    module

/-- **Change-of-variables operator identity (`\eqref{e:graph-change-of-variables}`, Lemma 5.2
`\label{l:construction}`)**: for any matrix $S \in \mathbb{R}^{n \times m}$,
`graphFBOpOfMatrix ... θ γ z = 2 • fbOp ... (θ / 2) (γ / 2) ((1 / 2) • z)`. -/
theorem graphFBOpOfMatrix_eq_two_smul_fbOp_half {m : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (S : Matrix (Fin n) (Fin m) ℝ) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (θ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    graphFBOpOfMatrix G S h A B θ γ z =
      (2 : ℝ) • fbOp (digraphHalfDegree G) S (digraphInAdjMatrix G)
        (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2) ((1 / 2 : ℝ) • z) := by
  rw [graphFBOpOfMatrix_def, fbOp_def, graphFBResolventOfMatrix_eq_fbResolvent_half hG S hh]
  rw [smul_sub, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, smul_smul,
    show (2 : ℝ) * (θ / 2) = θ by ring]

/-- Fixed-point equivalence under `z ↦ (1/2) • z` between `graphFBOpOfMatrix` and `fbOp`. -/
theorem mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp {m : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (S : Matrix (Fin n) (Fin m) ℝ) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (θ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    z ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θ γ) ↔
      (1 / 2 : ℝ) • z ∈ Function.fixedPoints (fbOp (digraphHalfDegree G) S
        (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2)) := by
  simp only [Function.mem_fixedPoints_iff]
  rw [graphFBOpOfMatrix_eq_two_smul_fbOp_half hG S hh]
  constructor
  · intro hz
    have h1 := congrArg (fun u : PiLp 2 (fun _ : Fin m ↦ X) ↦ (1 / 2 : ℝ) • u) hz
    simpa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num] using h1
  · intro hz
    have h1 := congrArg (fun u : PiLp 2 (fun _ : Fin m ↦ X) ↦ (2 : ℝ) • u) hz
    simpa [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using h1

/-- Consensus characterization of fixed points of `graphFBOpOfMatrix` (`\label{l:known-e-ii}`,
Lemma 5.2 `\label{l:construction}`) for any connected spanning subdigraph `G' ≤ G` and any onto
Laplacian decomposition `S` of `G'`. -/
theorem mem_fixedPoints_graphFBOpOfMatrix_iff_const [NeZero n] {G G' : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G) (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    {S : Matrix (Fin n) (Fin (n - 1)) ℝ} (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) {θ γ : ℝ} (hθ : 0 < θ)
    {z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)} :
    z ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θ γ) ↔
      ∃ xBar : X, ∀ i : Fin n, graphFBResolventOfMatrix G S h A B γ z i = xBar := by
  classical
  have hker := ker_transpose_eq_span_of_mul_transpose_eq_lapMatrix (hG.mono hG'_le).isOriented
    hG'_conn hS.mul_transpose_eq_lapMatrix
  rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh]
  simp_rw [graphFBResolventOfMatrix_eq_fbResolvent_half hG S hh]
  exact mem_fixedPoints_fbOp_iff_const hker _ _ _ _ A B (half_pos hθ)

/-- Conical `(2 * θ / (4 - γ * μ))`-averagedness of `graphFBOpOfMatrix ... θ γ` when `γ * μ < 4`,
for any connected spanning subdigraph `G' ≤ G` and any onto Laplacian decomposition `S` of `G'`
(Lemma 5.2 `\label{l:construction}` + Lemma `\label{l:con-ave}`). -/
theorem graphFBOpOfMatrix_isConicallyAveraged (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β θ γ : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hγ : 0 < γ) (hγμ : γ * graphCocoConstantOfMatrix S h β < 4) :
    IsConicallyAveraged (2 * θ / (4 - γ * graphCocoConstantOfMatrix S h β))
      (graphFBOpOfMatrix G S h A B θ γ) := by
  have : NeZero n := ⟨by omega⟩
  have hStand := graphFB_isDistFBStand_of_ontoDecomp hG hG'_le hG'_conn hS hh
  have hγ2_lt : (γ / 2) * fbCocoConstant (graphMatrixP n) (graphMatrixR n h) S β < 2 := by
    rw [← graphCocoConstantOfMatrix_def]; linarith
  have hca := fbOp_isConicallyAveraged_of_stand hn hStand hA hβ hB (half_pos hθ) (half_pos hγ)
    hγ2_lt
  have heta : 2 * (θ / 2) / (2 - (γ / 2) * fbCocoConstant (graphMatrixP n) (graphMatrixR n h)
      S β) = 2 * θ / (4 - γ * graphCocoConstantOfMatrix S h β) := by
    rw [← graphCocoConstantOfMatrix_def, show 2 - γ / 2 * graphCocoConstantOfMatrix S h β =
      (4 - γ * graphCocoConstantOfMatrix S h β) / 2 by ring, div_div_eq_mul_div]
    ring
  rw [heta] at hca
  refine ⟨hca.1, fun z w ↦ ?_⟩
  have hineq := hca.2 ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • w)
  have hmul := mul_le_mul_of_nonneg_left hineq (by positivity : (0 : ℝ) ≤ 4)
  have hT_scale : ∀ u v : PiLp 2 (fun _ : Fin (n - 1) ↦ X),
      ‖graphFBOpOfMatrix G S h A B θ γ u - graphFBOpOfMatrix G S h A B θ γ v‖ ^ 2 =
        4 * ‖fbOp (digraphHalfDegree G) S (digraphInAdjMatrix G)
          (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2) ((1 / 2 : ℝ) • u) -
          fbOp (digraphHalfDegree G) S (digraphInAdjMatrix G)
            (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2) ((1 / 2 : ℝ) • v)‖ ^ 2 := by
    intro u v
    rw [graphFBOpOfMatrix_eq_two_smul_fbOp_half hG S hh,
      graphFBOpOfMatrix_eq_two_smul_fbOp_half hG S hh, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), mul_pow]
    norm_num
  have hR_scale : ∀ u v : PiLp 2 (fun _ : Fin (n - 1) ↦ X),
      ‖(u - graphFBOpOfMatrix G S h A B θ γ u) - (v - graphFBOpOfMatrix G S h A B θ γ v)‖ ^ 2 =
        4 * ‖((1 / 2 : ℝ) • u - fbOp (digraphHalfDegree G) S (digraphInAdjMatrix G)
            (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2) ((1 / 2 : ℝ) • u)) -
          ((1 / 2 : ℝ) • v - fbOp (digraphHalfDegree G) S (digraphInAdjMatrix G)
            (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2) ((1 / 2 : ℝ) • v))‖ ^ 2 := by
    intro u v
    rw [graphFBOpOfMatrix_eq_two_smul_fbOp_half hG S hh,
      graphFBOpOfMatrix_eq_two_smul_fbOp_half hG S hh]
    have heq : (u - (2 : ℝ) • fbOp (digraphHalfDegree G) S (digraphInAdjMatrix G)
            (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2) ((1 / 2 : ℝ) • u)) -
        (v - (2 : ℝ) • fbOp (digraphHalfDegree G) S (digraphInAdjMatrix G)
          (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2) ((1 / 2 : ℝ) • v)) =
        (2 : ℝ) • (((1 / 2 : ℝ) • u - fbOp (digraphHalfDegree G) S (digraphInAdjMatrix G)
            (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2) ((1 / 2 : ℝ) • u)) -
          ((1 / 2 : ℝ) • v - fbOp (digraphHalfDegree G) S (digraphInAdjMatrix G)
            (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2) ((1 / 2 : ℝ) • v))) := by
      rw [smul_sub, smul_sub, smul_sub, smul_smul, smul_smul]
      norm_num
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), mul_pow]
    norm_num
  have hD_scale : ‖z - w‖ ^ 2 = 4 * ‖(1 / 2 : ℝ) • z - (1 / 2 : ℝ) • w‖ ^ 2 := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow]
    ring
  rw [hT_scale z w, hR_scale z w, hD_scale]
  linarith

/-- Nonempty fixed-point set equivalence for `graphFBOpOfMatrix`, for any connected spanning
subdigraph `G' ≤ G` and any onto Laplacian decomposition `S` of `G'`
(Lemma 5.2 `\label{l:construction}` + Proposition `\label{l:known-e}`). -/
theorem nonempty_fixedPoints_graphFBOpOfMatrix_iff_nonempty_zeroSet (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X}
    (hA : ∀ i, IsMaximalMonotone (A i)) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) :
    (Function.fixedPoints (graphFBOpOfMatrix G S h A B θ γ)).Nonempty ↔
      (zeroSet (opAdd (opSum Finset.univ A)
        (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty := by
  have : NeZero n := ⟨by omega⟩
  have hStand := graphFB_isDistFBStand_of_ontoDecomp hG hG'_le hG'_conn hS hh
  have heq : (Function.fixedPoints (graphFBOpOfMatrix G S h A B θ γ)).Nonempty ↔
      (Function.fixedPoints (fbOp (digraphHalfDegree G) S
        (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h)
        A B (θ / 2) (γ / 2))).Nonempty := by
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨(1 / 2 : ℝ) • z,
      (mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh A B θ γ z).mp hz⟩,
      fun ⟨z', hz'⟩ ↦ ⟨(2 : ℝ) • z', ?_⟩⟩
    rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh, smul_smul]
    simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hz'
  rw [heq]
  exact nonempty_fixedPoints_fbOp_iff_nonempty_zeroSet_of_stand hn hStand hA
    (half_pos hθ) (half_pos hγ)

/-! ### Spanning-Tree Incidence Specializations -/

/-- Graph-based forward-backward resolvent mapping $\mathbf{x}^\gamma(\mathbf{z}) \in X^n$
specialized to the incidence matrix $S = \mathrm{Inc}(G')$ of a spanning tree $G' \le G$
(`\eqref{e:graph-resolvents}`, Lemma 5.2 `\label{l:construction}`). -/
@[expose] noncomputable def graphFBResolvent (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) : PiLp 2 (fun _ : Fin n ↦ X) :=
  graphFBResolventOfMatrix G (digraphIncMatrix G' e) h A B γ z

/-- Definitional unfolding of `graphFBResolvent`. -/
theorem graphFBResolvent_def (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBResolvent G G' e h A B γ z =
      WithLp.toLp 2 (causalFixedPt (graphFBResolventStep G (digraphIncMatrix G' e) h A B γ z)) :=
  rfl

/-- Coordinatewise fixed-point evaluation of `graphFBResolvent`. -/
theorem graphFBResolvent_apply (G G' : Digraph (Fin n)) (hG : IsOrderedDigraph G)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (i : Fin n) :
    graphFBResolvent G G' e h A B γ z i =
      graphFBResolventStep G (digraphIncMatrix G' e) h A B γ z i
        (WithLp.ofLp (graphFBResolvent G G' e h A B γ z)) :=
  graphFBResolventOfMatrix_apply G hG (digraphIncMatrix G' e) hh A B γ z i

/-- Graph-based forward-backward iteration operator
$T_{\theta,\gamma}(\mathbf{z}) =
\mathbf{z} - \theta\,\mathrm{Inc}(G')^\top \mathbf{x}^\gamma(\mathbf{z})$
(`\eqref{e:graph-FB-operator}`). -/
@[expose] noncomputable def graphFBOp (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (θ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) : PiLp 2 (fun _ : Fin (n - 1) ↦ X) :=
  graphFBOpOfMatrix G (digraphIncMatrix G' e) h A B θ γ z

/-- Definitional unfolding of `graphFBOp`. -/
theorem graphFBOp_def (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (θ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBOp G G' e h A B θ γ z =
      z - θ • kroneckerActLp (digraphIncMatrix G' e)ᵀ (graphFBResolvent G G' e h A B γ z) :=
  rfl

/-- Coordinatewise evaluation of `graphFBOp`. -/
@[simp, grind =]
theorem graphFBOp_apply (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (θ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (j : Fin (n - 1)) :
    graphFBOp G G' e h A B θ γ z j =
      z j - θ • ∑ i : Fin n, digraphIncMatrix G' e i j • graphFBResolvent G G' e h A B γ z i :=
  graphFBOpOfMatrix_apply G (digraphIncMatrix G' e) h A B θ γ z j

/-- Spectral cocoercivity constant $\mu = \beta \|(P^\top - R)(M^\top)^\dagger\|^2$ for the
graph-based distributed forward-backward operator. -/
@[expose] noncomputable def graphCocoConstant {n : ℕ} (G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (β : ℝ) : ℝ :=
  graphCocoConstantOfMatrix (digraphIncMatrix G' e) h β

/-- Definitional unfolding of `graphCocoConstant`. -/
theorem graphCocoConstant_def {n : ℕ} (G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (β : ℝ) :
    graphCocoConstant G' e h β =
      fbCocoConstant (graphMatrixP n) (graphMatrixR n h) (digraphIncMatrix G' e) β :=
  rfl

theorem graphCocoConstant_nonneg {n : ℕ} (G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ graphCocoConstant G' e h β :=
  graphCocoConstantOfMatrix_nonneg (digraphIncMatrix G' e) h hβ

/-- **Change-of-variables identity (`\eqref{e:graph-change-of-variables}`)**:
the graph resolvent at `(γ, z)` equals the general distributed forward-backward resolvent at
half-degrees `d_i = κ_i / 2`, stepsize `γ / 2`, and vector `(1 / 2) • z`. -/
theorem graphFBResolvent_eq_fbResolvent_half {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBResolvent G G' e h A B γ z =
      fbResolvent (digraphHalfDegree G) (digraphIncMatrix G' e) (digraphInAdjMatrix G)
        (graphMatrixP n) (graphMatrixR n h) A B (γ / 2) ((1 / 2 : ℝ) • z) :=
  graphFBResolventOfMatrix_eq_fbResolvent_half hG (digraphIncMatrix G' e) hh A B γ z

/-- **Change-of-variables operator identity (`\eqref{e:graph-change-of-variables}`)**:
`graphFBOp ... θ γ z = 2 • fbOp ... (θ / 2) (γ / 2) ((1 / 2) • z)`. -/
theorem graphFBOp_eq_two_smul_fbOp_half {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (θ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBOp G G' e h A B θ γ z =
      (2 : ℝ) • fbOp (digraphHalfDegree G) (digraphIncMatrix G' e) (digraphInAdjMatrix G)
        (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2) ((1 / 2 : ℝ) • z) :=
  graphFBOpOfMatrix_eq_two_smul_fbOp_half hG (digraphIncMatrix G' e) hh A B θ γ z

/-- Fixed-point equivalence under `z ↦ (1/2) • z` between `graphFBOp` and `fbOp`. -/
theorem mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp {G G' : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2})
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (θ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    z ∈ Function.fixedPoints (graphFBOp G G' e h A B θ γ) ↔
      (1 / 2 : ℝ) • z ∈ Function.fixedPoints (fbOp (digraphHalfDegree G) (digraphIncMatrix G' e)
        (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2)) :=
  mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG (digraphIncMatrix G' e) hh A B θ γ z

/-- Consensus characterization of fixed points of `graphFBOp`. -/
theorem mem_fixedPoints_graphFBOp_iff_const [NeZero n] {G G' : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G) (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) {θ γ : ℝ} (hθ : 0 < θ)
    {z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)} :
    z ∈ Function.fixedPoints (graphFBOp G G' e h A B θ γ) ↔
      ∃ xBar : X, ∀ i : Fin n, graphFBResolvent G G' e h A B γ z i = xBar := by
  have hker := ker_transpose_digraphIncMatrix_eq_span (hG.mono hG'_le).isLoopless hG'_conn e
  rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh]
  simp_rw [graphFBResolvent_eq_fbResolvent_half hG e hh]
  exact mem_fixedPoints_fbOp_iff_const hker _ _ _ _ A B (half_pos hθ)

/-- Conical `(2 * θ / (4 - γ * μ))`-averagedness of `graphFBOp ... θ γ` when `γ * μ < 4`. -/
theorem graphFBOp_isConicallyAveraged (hn : 2 ≤ n) [CompleteSpace X] {G G' : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G) (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β θ γ : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hγ : 0 < γ) (hγμ : γ * graphCocoConstant G' e h β < 4) :
    IsConicallyAveraged (2 * θ / (4 - γ * graphCocoConstant G' e h β))
      (graphFBOp G G' e h A B θ γ) :=
  graphFBOpOfMatrix_isConicallyAveraged hn hG hG'_le hG'_conn
    (digraphIncMatrix_isOntoLapDecomp hn (hG.mono hG'_le).isOriented hG'_conn e)
    hh hA hβ hB hθ hγ hγμ

/-- Nonempty fixed-point set equivalence for `graphFBOp`. -/
theorem nonempty_fixedPoints_graphFBOp_iff_nonempty_zeroSet (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X}
    (hA : ∀ i, IsMaximalMonotone (A i)) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) :
    (Function.fixedPoints (graphFBOp G G' e h A B θ γ)).Nonempty ↔
      (zeroSet (opAdd (opSum Finset.univ A)
        (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty :=
  nonempty_fixedPoints_graphFBOpOfMatrix_iff_nonempty_zeroSet hn hG hG'_le hG'_conn
    (digraphIncMatrix_isOntoLapDecomp hn (hG.mono hG'_le).isOriented hG'_conn e)
    hh hA hθ hγ

end GraphOperator

end Papers.arxiv_2601_15531
