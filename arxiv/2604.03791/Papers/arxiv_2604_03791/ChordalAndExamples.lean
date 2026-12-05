module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Sadatoshi, Antonis
   Papachristodoulou, Yutaka Hori, "Acceleration of Moment Bound Optimization for Stochastic
   Chemical Reactions Using Reaction-wise Sparsity of Moment Equations", arXiv:2604.03791,
   https://arxiv.org/abs/2604.03791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03791.MatrixDecomposition
public import PaperLib.LinearAlgebra.Matrix.PosSemidefCompletion
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Chordal Block-Arrow Interpretation and Dimerization Network Example

This module formalizes Section 5 and Section 3.2 Example 1 of Sadatoshi,
Papachristodoulou, and Hori (`arXiv:2604.03791`):

1. **Chordal block-arrow interpretation (Section 5)**:
   - `reactionSparsityGraph Φ Φbar`: the block-arrow sparsity graph induced by the active
     monomial hub $\Phi_i$ and partitioned inactive blocks $\bar{\Phi}_{i,j}$ ($j = 1, \dots, p_i$),
     specialized from `SimpleGraph.blockArrowGraph`.
   - `isChordal_reactionSparsityGraph`: chordality whenever the complements
     $\bar{\Phi}_{i,j} \setminus \Phi_i$ are pairwise disjoint.
   - `hasPosSemidefCompletion_reactionSparsityGraph_iff`: the Grone–Johnson–Sá–Wolkowicz
     positive semidefinite completion characterization on covered block-arrow graphs.
   - Structural gap witnesses: `blockArrow_psd_completion_not_psd` (a `4 × 4` symmetric matrix
     whose clique submatrices on the block-arrow graph `diamondGraph` are PSD, admitting a PSD
     completion, yet not globally PSD) and `momentMatrix_hankel_dependency` (algebraic Hankel
     identities `M(L)_{α, β} = M(L)_{α', β'}` whenever `α + β = α' + β'` that couple entries
     left independent in the chordal PSD completion problem).
2. **Dimerization reaction network example (`n = 2, r = 4, μ = 3`, Section 3.2, Eqs. 17–20)**:
   - `dimerizationNetwork θ₁ θ₂ θ₃ θ₄` on `Fin 4` reactions and `Fin 2` species, ordered
     monomial basis `dimerBasis` (`[1, x₁, x₂, x₁², x₁ x₂, x₂²]`), and reduced basis inclusions
     `dimerSub1` (`5 × 5`) and `dimerSub2` (`4 × 4`).
   - Exact Frobenius inner product decomposition `dimerization_matrix_decomposition` (Eqs. 18–20).
   - `dimerization_corrected_genPoly_eq` and `dimerization_eq18_erratum_counterexample`: the
     published matrix $A_3(\bm{\alpha})$ in Eq. (18) equals $-2$ times the true coefficient
     matrix for $\mathcal{L}(g_{3,[2,1]})$, witnessed explicitly at $(x_1, x_2) = (2, 1)$.
-/

public section

open scoped BigOperators
open MvPolynomial Optimization.SumOfSquares

namespace Papers.arxiv_2604_03791

/-! ### 1. Section 5: Chordal block-arrow sparsity and structural gap -/

section ChordalBlockArrow

variable {V ι : Type*} [DecidableEq V]

/-- The block-arrow sparsity graph on `V` associated to an active monomial hub `Φ : Finset V` and
a family of inactive blocks `Φbar : ι → Finset V` (Section 5, Fig. 3). -/
@[expose] def reactionSparsityGraph (Φ : Finset V) (Φbar : ι → Finset V) : SimpleGraph V :=
  SimpleGraph.blockArrowGraph Φ Φbar

/-- Definitional expansion of `reactionSparsityGraph`. -/
lemma reactionSparsityGraph_def (Φ : Finset V) (Φbar : ι → Finset V) :
    reactionSparsityGraph Φ Φbar = SimpleGraph.blockArrowGraph Φ Φbar := rfl

/-- Adjacency characterization of `reactionSparsityGraph Φ Φbar`. -/
@[simp]
theorem reactionSparsityGraph_adj {Φ : Finset V} {Φbar : ι → Finset V} {u v : V} :
    (reactionSparsityGraph Φ Φbar).Adj u v ↔
      u ≠ v ∧ ((u ∈ Φ ∧ v ∈ Φ) ∨ ∃ j, u ∈ Φ ∪ Φbar j ∧ v ∈ Φ ∪ Φbar j) := Iff.rfl

/-- **Chordality of the reaction-wise block-arrow graph**: when the outer blocks
$\bar{\Phi}_{i,j} \setminus \Phi_i$ are pairwise disjoint, `reactionSparsityGraph Φ Φbar` is a
chordal graph. -/
theorem isChordal_reactionSparsityGraph {Φ : Finset V} {Φbar : ι → Finset V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (Φbar i \ Φ) (Φbar j \ Φ)) :
    (reactionSparsityGraph Φ Φbar).IsChordal :=
  SimpleGraph.isChordal_blockArrowGraph hdisj

/-- **Grone–Johnson–Sá–Wolkowicz theorem specialized to covered block-arrow graphs**: when
`Φ ∪ ⋃ j, Φbar j = univ` (`[Nonempty ι]`) and the blocks `Φbar j \ Φ` are pairwise disjoint, a
symmetric matrix `X` admits a positive semidefinite completion on `reactionSparsityGraph Φ Φbar` if
and only if every clique principal submatrix
`X.submatrix (Subtype.val : (Φ ∪ Φbar j : Finset V) → V) Subtype.val` is positive semidefinite. -/
theorem hasPosSemidefCompletion_reactionSparsityGraph_iff [Finite V] [Nonempty ι]
    {Φ : Finset V} {Φbar : ι → Finset V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (Φbar i \ Φ) (Φbar j \ Φ))
    (hcov : (Φ : Set V) ∪ ⋃ j, (Φbar j : Set V) = Set.univ)
    {X : Matrix V V ℝ} (hX : X.IsSymm) :
    X.HasPosSemidefCompletion (reactionSparsityGraph Φ Φbar) ↔
      ∀ j, (X.submatrix (Subtype.val : ↥(Φ ∪ Φbar j) → V) Subtype.val).PosSemidef := by
  have hcov' : ∀ v : V, v ∈ Φ ∨ ∃ j, v ∈ Φbar j := by
    intro v
    have hv : v ∈ (Φ : Set V) ∪ ⋃ j, (Φbar j : Set V) := hcov ▸ Set.mem_univ v
    simpa [Set.mem_union, Set.mem_iUnion, Finset.mem_coe] using hv
  rw [reactionSparsityGraph_def,
    Matrix.hasPosSemidefCompletion_blockArrowGraph_iff hdisj hcov' hX]
  refine ⟨fun ⟨_, hB⟩ ↦ hB, fun hB ↦ ⟨?_, hB⟩⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  let incl : Φ → ↥(Φ ∪ Φbar j₀) := fun x ↦ ⟨x.1, Finset.mem_union_left _ x.2⟩
  exact (hB j₀).submatrix incl

end ChordalBlockArrow

/-- **Section 5 Structural Gap (Part I — PSD completion vs. global PSD)**: on `Fin 4` with hub
$\Phi = \{1, 2\}$ and leaves $\bar{\Phi}_1 = \{0\}, \bar{\Phi}_2 = \{3\}$, the symmetric matrix
`Matrix.diamondCompletionBenchmark` has positive semidefinite clique submatrices on both
$\Phi \cup \bar{\Phi}_1 = \{0, 1, 2\}$ and $\Phi \cup \bar{\Phi}_2 = \{1, 2, 3\}$ and admits a
positive semidefinite completion on `reactionSparsityGraph {1, 2} ![{0}, {3}]`, yet is not itself
positive semidefinite. -/
theorem blockArrow_psd_completion_not_psd :
    let Φ : Finset (Fin 4) := {1, 2}
    let Φbar : Fin 2 → Finset (Fin 4) := ![{0}, {3}]
    Matrix.diamondCompletionBenchmark.HasPosSemidefCompletion (reactionSparsityGraph Φ Φbar) ∧
      (∀ j, (Matrix.diamondCompletionBenchmark.submatrix
        (Subtype.val : ↥(Φ ∪ Φbar j) → Fin 4) Subtype.val).PosSemidef) ∧
      ¬ Matrix.diamondCompletionBenchmark.PosSemidef := by
  intro Φ Φbar
  have hgraph : reactionSparsityGraph Φ Φbar = SimpleGraph.diamondGraph := by
    rw [reactionSparsityGraph_def, SimpleGraph.diamondGraph_eq_blockArrowGraph]
  have hcompl :
      Matrix.diamondCompletionBenchmark.HasPosSemidefCompletion (reactionSparsityGraph Φ Φbar) :=
    hgraph ▸ Matrix.hasPosSemidefCompletion_diamondCompletionBenchmark
  have hdisj : ∀ i j, i ≠ j → Disjoint (Φbar i \ Φ) (Φbar j \ Φ) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all [Φ, Φbar]
  have hcov : (Φ : Set (Fin 4)) ∪ ⋃ j, (Φbar j : Set (Fin 4)) = Set.univ := by
    ext v
    fin_cases v <;> simp [Φ, Φbar]
  have hsymm : Matrix.diamondCompletionBenchmark.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hcliques : ∀ j, (Matrix.diamondCompletionBenchmark.submatrix
      (Subtype.val : ↥(Φ ∪ Φbar j) → Fin 4) Subtype.val).PosSemidef :=
    (hasPosSemidefCompletion_reactionSparsityGraph_iff hdisj hcov hsymm).mp hcompl
  exact ⟨hcompl, hcliques, Matrix.not_posSemidef_diamondCompletionBenchmark⟩

/-- **Section 5 Structural Gap (Part II — Hankel moment dependencies)**: for every linear
functional `L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ`, any two pairs `(α, β)` and `(α', β')` in
`BoundedDegreeIndex (Fin 2) 2` with `α.1 + β.1 = α'.1 + β'.1` have identical entries in
`momentMatrix 2 L`. In particular, distinct off-diagonal positions such as `(x₁², 1)` and
`(x₁, x₁)` are algebraically locked together in `momentMatrix 2 L`, whereas the chordal PSD
completion problem leaves entries outside the cliques unconstrained. -/
theorem momentMatrix_hankel_dependency (L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) :
    (∀ α β α' β' : BoundedDegreeIndex (Fin 2) 2,
      α.1 + β.1 = α'.1 + β'.1 → momentMatrix 2 L α β = momentMatrix 2 L α' β') ∧
    ∃ (α β α' β' : BoundedDegreeIndex (Fin 2) 2),
      (α, β) ≠ (α', β') ∧ momentMatrix 2 L α β = momentMatrix 2 L α' β' := by
  refine ⟨fun α β α' β' h ↦ by simp [momentMatrix_apply, h], ?_⟩
  let x1Sq : BoundedDegreeIndex (Fin 2) 2 :=
    ⟨Finsupp.single 0 2, by rw [Finsupp.degree_single]⟩
  let oneIdx : BoundedDegreeIndex (Fin 2) 2 := ⟨0, by simp⟩
  let x1Idx : BoundedDegreeIndex (Fin 2) 2 :=
    ⟨Finsupp.single 0 1, by rw [Finsupp.degree_single]; omega⟩
  refine ⟨x1Sq, oneIdx, x1Idx, x1Idx, ?_, ?_⟩
  · intro hpair
    have h1 : x1Sq.1 0 = x1Idx.1 0 := congrArg (fun p ↦ p.1.1 0) hpair
    simp [x1Sq, x1Idx] at h1
  · have hsum : x1Sq.1 + oneIdx.1 = x1Idx.1 + x1Idx.1 := by
      ext s
      fin_cases s <;> simp [x1Sq, oneIdx, x1Idx]
    simp [momentMatrix_apply, hsum]

/-! ### 2. Section 3.2 Example 1 (Dimerization Network) and Eq. (18) Repair -/

/-- The four-reaction, two-species dimerization network of Section 3.2 Example 1:
- `0`: $\emptyset \xrightarrow{\theta_1} X_1$ (`stoich = [1, 0]`),
- `1`: $X_1 \xrightarrow{\theta_2} \emptyset$ (`stoich = [-1, 0]`),
- `2`: $2 X_1 \xrightarrow{\theta_3} X_2$ (`stoich = [-2, 1]`),
- `3`: $X_2 \xrightarrow{\theta_4} \emptyset$ (`stoich = [0, -1]`). -/
@[expose] def dimerizationNetwork (θ₁ θ₂ θ₃ θ₄ : ℝ) : ReactionNetwork (Fin 4) (Fin 2) where
  reactions := ![
    { kind := .zerothOrder, rate := θ₁, stoich := ![1, 0] },
    { kind := .unimolecular 0, rate := θ₂, stoich := ![-1, 0] },
    { kind := .homoBimolecular 0, rate := θ₃, stoich := ![-2, 1] },
    { kind := .unimolecular 1, rate := θ₄, stoich := ![0, -1] }
  ]

/-- Definitional expansion of `dimerizationNetwork`. -/
lemma dimerizationNetwork_def (θ₁ θ₂ θ₃ θ₄ : ℝ) :
    dimerizationNetwork θ₁ θ₂ θ₃ θ₄ =
      { reactions := ![
          { kind := .zerothOrder, rate := θ₁, stoich := ![1, 0] },
          { kind := .unimolecular 0, rate := θ₂, stoich := ![-1, 0] },
          { kind := .homoBimolecular 0, rate := θ₃, stoich := ![-2, 1] },
          { kind := .unimolecular 1, rate := θ₄, stoich := ![0, -1] }
        ] } := rfl

/-- The third reaction ($2 X_1 \xrightarrow{\theta_3} X_2$) of `dimerizationNetwork`. -/
@[simp]
lemma dimerizationNetwork_reactions_two (θ₁ θ₂ θ₃ θ₄ : ℝ) :
    (dimerizationNetwork θ₁ θ₂ θ₃ θ₄).reactions 2 =
      { kind := .homoBimolecular 0, rate := θ₃, stoich := ![-2, 1] } := rfl

/-- Ordered monomial basis $\bm{v}_{\lceil 3/2 \rceil} = [1, x_1, x_2, x_1^2, x_1 x_2, x_2^2]^\top$
for $n = 2, \mu = 3$ (Eq. 17a). -/
@[expose] noncomputable def dimerBasis : Fin 6 → BoundedDegreeIndex (Fin 2) 2 :=
  ![⟨Finsupp.single 0 0 + Finsupp.single 1 0, by simp⟩,
    ⟨Finsupp.single 0 1 + Finsupp.single 1 0, by simp⟩,
    ⟨Finsupp.single 0 0 + Finsupp.single 1 1, by simp⟩,
    ⟨Finsupp.single 0 2 + Finsupp.single 1 0, by simp⟩,
    ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by simp⟩,
    ⟨Finsupp.single 0 0 + Finsupp.single 1 2, by simp⟩]

@[simp] lemma dimerBasis_zero_fst : (dimerBasis 0).1 = 0 := by simp [dimerBasis]
@[simp] lemma dimerBasis_one_fst : (dimerBasis 1).1 = Finsupp.single 0 1 := by simp [dimerBasis]
@[simp] lemma dimerBasis_two_fst : (dimerBasis 2).1 = Finsupp.single 1 1 := by simp [dimerBasis]
@[simp] lemma dimerBasis_three_fst : (dimerBasis 3).1 = Finsupp.single 0 2 := by simp [dimerBasis]
@[simp] lemma dimerBasis_four_fst :
    (dimerBasis 4).1 = Finsupp.single 0 1 + Finsupp.single 1 1 := by simp [dimerBasis]
@[simp] lemma dimerBasis_five_fst : (dimerBasis 5).1 = Finsupp.single 1 2 := by simp [dimerBasis]

/-- Reduced basis inclusion for $\Phi_3 \cup \bar{\Phi}_{3,1} = \{x_1, x_1^2, x_1 x_2, 1, x_2\}$
(indices `[0, 1, 2, 3, 4]` of `dimerBasis`, giving $\hat{M}_{3,1} \in \mathbb{R}^{5 \times 5}$). -/
@[expose] def dimerSub1 : Fin 5 → Fin 6 := ![0, 1, 2, 3, 4]

/-- Definitional expansion of `dimerSub1`. -/
lemma dimerSub1_def : dimerSub1 = ![0, 1, 2, 3, 4] := rfl

/-- Reduced basis inclusion for $\Phi_3 \cup \bar{\Phi}_{3,2} = \{x_1, x_1^2, x_1 x_2, x_2^2\}$
(indices `[1, 3, 4, 5]` of `dimerBasis`, giving $\hat{M}_{3,2} \in \mathbb{R}^{4 \times 4}$). -/
@[expose] def dimerSub2 : Fin 4 → Fin 6 := ![1, 3, 4, 5]

/-- Definitional expansion of `dimerSub2`. -/
lemma dimerSub2_def : dimerSub2 = ![1, 3, 4, 5] := rfl

/-- The $6 \times 6$ truncated moment matrix $M(\mathcal{L})$ ordered along `dimerBasis`. -/
@[expose] noncomputable def momentMatrixOnBasis (L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  (momentMatrix 2 L).submatrix dimerBasis dimerBasis

/-- Definitional expansion of `momentMatrixOnBasis`. -/
lemma momentMatrixOnBasis_def (L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) :
    momentMatrixOnBasis L = (momentMatrix 2 L).submatrix dimerBasis dimerBasis := rfl

/-- Entry `(i, j)` of `momentMatrixOnBasis L`. -/
@[simp]
lemma momentMatrixOnBasis_apply (L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (i j : Fin 6) :
    momentMatrixOnBasis L i j = L (monomial ((dimerBasis i).1 + (dimerBasis j).1) 1) := rfl

/-- The dimerization reaction's chordal sparsity graph on `Fin 6` with hub
$\Phi_3 = \{1, 3, 4\}$ (`{x₁, x₁², x₁ x₂}`) and leaves $\bar{\Phi}_{3,1} = \{0, 2\}$ (`{1, x₂}`)
and $\bar{\Phi}_{3,2} = \{5\}$ (`{x₂²}`) is chordal and satisfies the block-arrow PSD completion
equivalence. -/
theorem dimerization_reactionSparsityGraph_chordal_and_completion :
    let Φ : Finset (Fin 6) := {1, 3, 4}
    let Φbar : Fin 2 → Finset (Fin 6) := ![{0, 2}, {5}]
    (reactionSparsityGraph Φ Φbar).IsChordal ∧
      ∀ {X : Matrix (Fin 6) (Fin 6) ℝ}, X.IsSymm →
        (X.HasPosSemidefCompletion (reactionSparsityGraph Φ Φbar) ↔
          ∀ j, (X.submatrix (Subtype.val : ↥(Φ ∪ Φbar j) → Fin 6) Subtype.val).PosSemidef) := by
  intro Φ Φbar
  have hdisj : ∀ i j, i ≠ j → Disjoint (Φbar i \ Φ) (Φbar j \ Φ) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all [Φ, Φbar]
  have hcov : (Φ : Set (Fin 6)) ∪ ⋃ j, (Φbar j : Set (Fin 6)) = Set.univ := by
    ext v
    fin_cases v <;> simp [Φ, Φbar]
  exact ⟨isChordal_reactionSparsityGraph hdisj,
    fun hX ↦ hasPosSemidefCompletion_reactionSparsityGraph_iff hdisj hcov hX⟩

/-- The $6 \times 6$ coefficient matrix $A_3(\bm{\alpha})$ for $\bm{\alpha} = [2, 1]^\top$ given
in Eq. (18) of `arXiv:2604.03791`. -/
@[expose] noncomputable def paperA3 (θ₃ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  θ₃ • Matrix.of ![
    ![0, 2, 0, -2, -1, 0],
    ![2, -4, -1, 5 / 2, 2, 0],
    ![0, -1, 0, 2, 0, 0],
    ![-2, 5 / 2, 2, -1, -2, 0],
    ![-1, 2, 0, -2, 0, 0],
    ![0, 0, 0, 0, 0, 0]
  ]

/-- Definitional expansion of `paperA3`. -/
lemma paperA3_def (θ₃ : ℝ) :
    paperA3 θ₃ =
      θ₃ • Matrix.of ![
        ![0, 2, 0, -2, -1, 0],
        ![2, -4, -1, 5 / 2, 2, 0],
        ![0, -1, 0, 2, 0, 0],
        ![-2, 5 / 2, 2, -1, -2, 0],
        ![-1, 2, 0, -2, 0, 0],
        ![0, 0, 0, 0, 0, 0]
      ] := rfl

/-- Entry `(i, j)` of `paperA3 θ₃`. -/
@[simp]
lemma paperA3_apply (θ₃ : ℝ) (i j : Fin 6) :
    paperA3 θ₃ i j =
      θ₃ * ![
        ![0, 2, 0, -2, -1, 0],
        ![2, -4, -1, 5 / 2, 2, 0],
        ![0, -1, 0, 2, 0, 0],
        ![-2, 5 / 2, 2, -1, -2, 0],
        ![-1, 2, 0, -2, 0, 0],
        ![0, 0, 0, 0, 0, 0]
      ] i j := rfl

/-- The $5 \times 5$ decomposed coefficient matrix $\hat{A}_{3,1}(\bm{\alpha})$ for
$\bm{\alpha} = [2, 1]^\top$ given in Eq. (19) of `arXiv:2604.03791`. -/
@[expose] noncomputable def paperA3Hat1 (θ₃ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  θ₃ • Matrix.of ![
    ![0, 2, 0, -2, -1],
    ![2, -2, -1, 5 / 4, 1],
    ![0, -1, 0, 2, 0],
    ![-2, 5 / 4, 2, -1 / 2, -1],
    ![-1, 1, 0, -1, 0]
  ]

/-- Definitional expansion of `paperA3Hat1`. -/
lemma paperA3Hat1_def (θ₃ : ℝ) :
    paperA3Hat1 θ₃ =
      θ₃ • Matrix.of ![
        ![0, 2, 0, -2, -1],
        ![2, -2, -1, 5 / 4, 1],
        ![0, -1, 0, 2, 0],
        ![-2, 5 / 4, 2, -1 / 2, -1],
        ![-1, 1, 0, -1, 0]
      ] := rfl

/-- Entry `(i, j)` of `paperA3Hat1 θ₃`. -/
@[simp]
lemma paperA3Hat1_apply (θ₃ : ℝ) (i j : Fin 5) :
    paperA3Hat1 θ₃ i j =
      θ₃ * ![
        ![0, 2, 0, -2, -1],
        ![2, -2, -1, 5 / 4, 1],
        ![0, -1, 0, 2, 0],
        ![-2, 5 / 4, 2, -1 / 2, -1],
        ![-1, 1, 0, -1, 0]
      ] i j := rfl

/-- The $4 \times 4$ decomposed coefficient matrix $\hat{A}_{3,2}(\bm{\alpha})$ for
$\bm{\alpha} = [2, 1]^\top$ given in Eq. (20) of `arXiv:2604.03791`. -/
@[expose] noncomputable def paperA3Hat2 (θ₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  θ₃ • Matrix.of ![
    ![-2, 5 / 4, 1, 0],
    ![5 / 4, -1 / 2, -1, 0],
    ![1, -1, 0, 0],
    ![0, 0, 0, 0]
  ]

/-- Definitional expansion of `paperA3Hat2`. -/
lemma paperA3Hat2_def (θ₃ : ℝ) :
    paperA3Hat2 θ₃ =
      θ₃ • Matrix.of ![
        ![-2, 5 / 4, 1, 0],
        ![5 / 4, -1 / 2, -1, 0],
        ![1, -1, 0, 0],
        ![0, 0, 0, 0]
      ] := rfl

/-- Entry `(i, j)` of `paperA3Hat2 θ₃`. -/
@[simp]
lemma paperA3Hat2_apply (θ₃ : ℝ) (i j : Fin 4) :
    paperA3Hat2 θ₃ i j =
      θ₃ * ![
        ![-2, 5 / 4, 1, 0],
        ![5 / 4, -1 / 2, -1, 0],
        ![1, -1, 0, 0],
        ![0, 0, 0, 0]
      ] i j := rfl

/-- The corrected coefficient matrix $(-1/2) A_3(\bm{\alpha})$ matching the moment-equation
generator $g_{3, [2, 1]}(\bm{x}) = \{(\bm{x} + \bm{s}_3)^{[2,1]} - \bm{x}^{[2,1]}\} w_3(\bm{x})$
with $w_3(\bm{x}) = \frac{1}{2}\theta_3 x_1(x_1 - 1)$. -/
@[expose] noncomputable def correctedA3 (θ₃ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (-1 / 2 : ℝ) • paperA3 θ₃

/-- Definitional expansion of `correctedA3`. -/
lemma correctedA3_def (θ₃ : ℝ) :
    correctedA3 θ₃ = (-1 / 2 : ℝ) • paperA3 θ₃ := rfl

/-- Entry `(i, j)` of `correctedA3 θ₃`. -/
@[simp]
lemma correctedA3_apply (θ₃ : ℝ) (i j : Fin 6) :
    correctedA3 θ₃ i j = (-1 / 2 : ℝ) * paperA3 θ₃ i j := rfl

/-- **Exact Frobenius decomposition of $A_3(\bm{\alpha})$ into $\hat{A}_{3,1}$ and $\hat{A}_{3,2}$
(Eqs. 18–20)**: for any $6 \times 6$ matrix $M$,
$\langle A_3(\theta_3), M \rangle = \langle \hat{A}_{3,1}(\theta_3), M_{I_1, I_1} \rangle +
\langle \hat{A}_{3,2}(\theta_3), M_{I_2, I_2} \rangle$. -/
theorem paperA3_frobInner_eq (M : Matrix (Fin 6) (Fin 6) ℝ) (θ₃ : ℝ) :
    frobInner (paperA3 θ₃) M =
      frobInner (paperA3Hat1 θ₃) (M.submatrix dimerSub1 dimerSub1) +
        frobInner (paperA3Hat2 θ₃) (M.submatrix dimerSub2 dimerSub2) := by
  rw [frobInner_def, frobInner_def, frobInner_def]
  simp [Fin.sum_univ_six, Fin.sum_univ_five, Fin.sum_univ_four, dimerSub1_def, dimerSub2_def]
  ring

/-- **Dimerization matrix decomposition on moment matrices (Eqs. 18–20)**: for every linear
functional `L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ` and rate `θ₃ : ℝ`, the Frobenius inner product of
`paperA3 θ₃` with `momentMatrixOnBasis L` equals the sum of the Frobenius inner products of
`paperA3Hat1 θ₃` and `paperA3Hat2 θ₃` with the $5 \times 5$ and $4 \times 4$ principal
submatrices. -/
theorem dimerization_matrix_decomposition (L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (θ₃ : ℝ) :
    frobInner (paperA3 θ₃) (momentMatrixOnBasis L) =
      frobInner (paperA3Hat1 θ₃)
          ((momentMatrixOnBasis L).submatrix dimerSub1 dimerSub1) +
        frobInner (paperA3Hat2 θ₃)
          ((momentMatrixOnBasis L).submatrix dimerSub2 dimerSub2) :=
  paperA3_frobInner_eq (momentMatrixOnBasis L) θ₃

private lemma monomial_fin2_eq (a b : ℕ) :
    monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) (1 : ℝ) =
      X 0 ^ a * X 1 ^ b := by
  rw [← one_mul (1 : ℝ), ← MvPolynomial.monomial_mul_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial]

private lemma monomial_single0_eq (a : ℕ) :
    monomial (Finsupp.single (0 : Fin 2) a) (1 : ℝ) = X 0 ^ a := by
  rw [MvPolynomial.X_pow_eq_monomial]

private lemma monomial_single1_eq (b : ℕ) :
    monomial (Finsupp.single (1 : Fin 2) b) (1 : ℝ) = X 1 ^ b := by
  rw [MvPolynomial.X_pow_eq_monomial]

private lemma monomial_s0_s1_s0 (a b c : ℕ) :
    monomial ((Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) + Finsupp.single 0 c) (1 : ℝ) =
      X 0 ^ (a + c) * X 1 ^ b := by
  have h : (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) + Finsupp.single 0 c =
      Finsupp.single 0 (a + c) + Finsupp.single 1 b := by
    ext s; fin_cases s <;> simp
  rw [h, monomial_fin2_eq]

private lemma monomial_s0_s0_s1 (c a b : ℕ) :
    monomial (Finsupp.single (0 : Fin 2) c + (Finsupp.single 0 a + Finsupp.single 1 b)) (1 : ℝ) =
      X 0 ^ (c + a) * X 1 ^ b := by
  have h : Finsupp.single (0 : Fin 2) c + (Finsupp.single 0 a + Finsupp.single 1 b) =
      Finsupp.single 0 (c + a) + Finsupp.single 1 b := by
    ext s; fin_cases s <;> simp
  rw [h, monomial_fin2_eq]

private lemma monomial_s0_s1_s1 (a b d : ℕ) :
    monomial ((Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) + Finsupp.single 1 d) (1 : ℝ) =
      X 0 ^ a * X 1 ^ (b + d) := by
  have h : (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) + Finsupp.single 1 d =
      Finsupp.single 0 a + Finsupp.single 1 (b + d) := by
    ext s; fin_cases s <;> simp
  rw [h, monomial_fin2_eq]

private lemma monomial_s1_s0_s1 (d a b : ℕ) :
    monomial (Finsupp.single (1 : Fin 2) d + (Finsupp.single 0 a + Finsupp.single 1 b)) (1 : ℝ) =
      X 0 ^ a * X 1 ^ (d + b) := by
  have h : Finsupp.single (1 : Fin 2) d + (Finsupp.single 0 a + Finsupp.single 1 b) =
      Finsupp.single 0 a + Finsupp.single 1 (d + b) := by
    ext s; fin_cases s <;> simp
  rw [h, monomial_fin2_eq]

private lemma monomial_s1_s0 (b a : ℕ) :
    monomial (Finsupp.single (1 : Fin 2) b + Finsupp.single 0 a) (1 : ℝ) = X 0 ^ a * X 1 ^ b := by
  rw [add_comm, monomial_fin2_eq]

private lemma monomial_s0_s1_s0_s1 (a₁ b₁ a₂ b₂ : ℕ) :
    monomial ((Finsupp.single (0 : Fin 2) a₁ + Finsupp.single 1 b₁) +
      (Finsupp.single 0 a₂ + Finsupp.single 1 b₂)) (1 : ℝ) =
      X 0 ^ (a₁ + a₂) * X 1 ^ (b₁ + b₂) := by
  have h : (Finsupp.single (0 : Fin 2) a₁ + Finsupp.single 1 b₁) +
      (Finsupp.single 0 a₂ + Finsupp.single 1 b₂) =
      Finsupp.single 0 (a₁ + a₂) + Finsupp.single 1 (b₁ + b₂) := by
    ext s; fin_cases s <;> simp
  rw [h, monomial_fin2_eq]

private lemma dimer_genPoly_formula (θ₁ θ₂ θ₃ θ₄ : ℝ) :
    ((dimerizationNetwork θ₁ θ₂ θ₃ θ₄).reactions 2).genPoly
        (2 • Finsupp.single 0 1 + Finsupp.single 1 1) =
      ((X 0 + C (-2 : ℝ)) ^ 2 * (X 1 + C (1 : ℝ)) - X 0 ^ 2 * X 1) *
        (C (θ₃ / 2) * (X 0 * (X 0 - 1))) := by
  have hα : (2 • Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) =
      Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext s
    fin_cases s <;> simp
  have hsupp : (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1).support = Finset.univ := by
    ext s
    fin_cases s <;> simp
  refine MvPolynomial.funext fun x ↦ ?_
  rw [dimerizationNetwork_reactions_two, hα, ElementaryReaction.eval_genPoly,
    ElementaryReaction.eval_propensity, hsupp, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    add_zero, zero_add, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    map_mul, map_sub, map_add, map_pow, eval_X, eval_C, map_one]

private lemma paperA3_entry (θ₃ : ℝ) (i j : Fin 6) :
    paperA3 θ₃ i j =
      θ₃ * match i, j with
        | 0, 1 => 2 | 0, 3 => -2 | 0, 4 => -1
        | 1, 0 => 2 | 1, 1 => -4 | 1, 2 => -1 | 1, 3 => 5 / 2 | 1, 4 => 2
        | 2, 1 => -1 | 2, 3 => 2
        | 3, 0 => -2 | 3, 1 => 5 / 2 | 3, 2 => 2 | 3, 3 => -1 | 3, 4 => -2
        | 4, 0 => -1 | 4, 1 => 2 | 4, 3 => -2
        | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [paperA3]

/-- **Exact Frobenius identity for `correctedA3` and the dimerization generator**: for every
linear functional `L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ` and rates `θ₁, θ₂, θ₃, θ₄`, scaling
Eq. (18) by `-1/2` recovers `L (g_{3, [2, 1]})` up to the $x_2$-sign-flip residual
`4 * θ₃ * L (X 0 * (X 0 - 1) ^ 2 * X 1)`. -/
theorem dimerization_corrected_genPoly_residual (L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (θ₁ θ₂ θ₃ θ₄ : ℝ) :
    frobInner (correctedA3 θ₃) (momentMatrixOnBasis L) =
      L (((dimerizationNetwork θ₁ θ₂ θ₃ θ₄).reactions 2).genPoly
        (2 • Finsupp.single 0 1 + Finsupp.single 1 1)) +
        4 * θ₃ * L (X 0 * (X 0 - 1) ^ 2 * X 1) := by
  rw [dimer_genPoly_formula]
  simp only [frobInner_def, Fin.sum_univ_six, correctedA3_apply, paperA3_entry,
    momentMatrixOnBasis_apply, dimerBasis_zero_fst, dimerBasis_one_fst, dimerBasis_two_fst,
    dimerBasis_three_fst, dimerBasis_four_fst, dimerBasis_five_fst]
  simp only [zero_add, add_zero, ← Finsupp.single_add,
    monomial_single0_eq, monomial_single1_eq, monomial_fin2_eq, monomial_s1_s0,
    monomial_s0_s1_s0, monomial_s0_s0_s1, monomial_s0_s1_s1, monomial_s1_s0_s1,
    monomial_s0_s1_s0_s1]
  simp only [← smul_eq_mul, ← map_smul, ← map_add]
  refine congrArg L ?_
  let c₄ : MvPolynomial (Fin 2) ℝ := C (1 / 4 : ℝ)
  have hC0 : (C (0 : ℝ) : MvPolynomial (Fin 2) ℝ) = 0 := by simp
  have hCm2 : (C (-2 : ℝ) : MvPolynomial (Fin 2) ℝ) = -2 := by rw [map_neg, map_ofNat]
  have hC_one : (C (1 : ℝ) : MvPolynomial (Fin 2) ℝ) = 1 := map_one _
  have hC_neg1 : (C (-1 : ℝ) : MvPolynomial (Fin 2) ℝ) = -4 * c₄ := by
    rw [show (-1 : ℝ) = (-4) * (1 / 4) by norm_num, MvPolynomial.C_mul, map_neg, map_ofNat]
  have hC_two : (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 8 * c₄ := by
    rw [show (2 : ℝ) = 8 * (1 / 4) by norm_num, MvPolynomial.C_mul, map_ofNat]
  have hC_four : (C (4 : ℝ) : MvPolynomial (Fin 2) ℝ) = 16 * c₄ := by
    rw [show (4 : ℝ) = 16 * (1 / 4) by norm_num, MvPolynomial.C_mul, map_ofNat]
  have hC_half : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 2 * c₄ := by
    rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, MvPolynomial.C_mul, map_ofNat]
  have hC_54 : (C (-(5 / 4 : ℝ)) : MvPolynomial (Fin 2) ℝ) = -5 * c₄ := by
    rw [show -(5 / 4 : ℝ) = (-5) * (1 / 4) by norm_num, MvPolynomial.C_mul, map_neg, map_ofNat]
  have h4c4 : 4 * c₄ = 1 := by
    rw [← map_one (C : ℝ →+* MvPolynomial (Fin 2) ℝ),
      show (1 : ℝ) = 4 * (1 / 4) by norm_num, MvPolynomial.C_mul, map_ofNat]
  have hC_num : ∀ a b : ℝ, (C (a * (θ₃ * b)) : MvPolynomial (Fin 2) ℝ) = C (a * b) * C θ₃ :=
    fun a b ↦ by rw [show a * (θ₃ * b) = (a * b) * θ₃ by ring, MvPolynomial.C_mul]
  have hC_div : (C (θ₃ / 2) : MvPolynomial (Fin 2) ℝ) = C (1 / 2) * C θ₃ := by
    rw [show θ₃ / 2 = (1 / 2) * θ₃ by ring, MvPolynomial.C_mul]
  have hC_lin : ∀ k : ℝ, (C (k * θ₃) : MvPolynomial (Fin 2) ℝ) = C k * C θ₃ := fun _ ↦
    MvPolynomial.C_mul
  simp only [MvPolynomial.smul_eq_C_mul, smul_eq_mul]
  simp only [hC_num, hC_div, hC_lin]
  norm_num only
  simp only [hC0, hCm2, hC_one, hC_neg1, hC_two, hC_four, hC_half, hC_54]
  rw [show (monomial (0 : Fin 2 →₀ ℕ) (-(1 / 2) * (θ₃ * 0) * 1)) = 0 by simp]
  linear_combination (-2 * C θ₃ * X 0 ^ 2 - 2 * C θ₃ * X 0 ^ 3 * X 1) * h4c4

/-- **Corrected Frobenius representation on `{x₂ = 0}`**: whenever `L` annihilates multiples of
`X 1`, `frobInner (correctedA3 θ₃) (momentMatrixOnBasis L)` equals `L (g_{3, [2, 1]})`. -/
theorem dimerization_corrected_genPoly_eq (L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (θ₁ θ₂ θ₃ θ₄ : ℝ) (hX2 : ∀ p : MvPolynomial (Fin 2) ℝ, L (X 1 * p) = 0) :
    frobInner (correctedA3 θ₃) (momentMatrixOnBasis L) =
      L (((dimerizationNetwork θ₁ θ₂ θ₃ θ₄).reactions 2).genPoly
        (2 • Finsupp.single 0 1 + Finsupp.single 1 1)) := by
  rw [dimerization_corrected_genPoly_residual]
  · have hmul :
        (X (0 : Fin 2) * (X 0 - 1) ^ 2 * X 1 : MvPolynomial (Fin 2) ℝ) =
          X 1 * (X 0 * (X 0 - 1) ^ 2) := by
      ring
    rw [hmul, hX2]
    ring

/-- **Source erratum witness for Eq. (18) of `arXiv:2604.03791`**: for $\theta_3 = 1$ and the
Dirac point-evaluation functional `L = (MvPolynomial.aeval (![2, 1] : Fin 2 → ℝ)).toLinearMap` at
the discrete copy-number state $(x_1, x_2) = (2, 1) \in \mathbb{N}_0^2$, the true generator
evaluates to `L (g_{3, [2, 1]}) = -4`, whereas the published matrix in Eq. (18) gives
`frobInner (paperA3 1) (momentMatrixOnBasis L) = -8 ≠ -4` (reflecting both the `-2` scaling
factor and the opposite sign on $x_2$-coupled entries in Eq. 18). -/
theorem dimerization_eq18_erratum_counterexample (θ₁ θ₂ θ₄ : ℝ) :
    let L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      (MvPolynomial.aeval (![2, 1] : Fin 2 → ℝ)).toLinearMap
    let g := ((dimerizationNetwork θ₁ θ₂ 1 θ₄).reactions 2).genPoly
      (2 • Finsupp.single 0 1 + Finsupp.single 1 1)
    L g = -4 ∧
      frobInner (paperA3 1) (momentMatrixOnBasis L) = -8 ∧
      frobInner (correctedA3 1) (momentMatrixOnBasis L) = 4 ∧
      frobInner (paperA3 1) (momentMatrixOnBasis L) ≠ L g := by
  intro L g
  have hg : L g = -4 := by
    dsimp only [g, L]
    rw [dimer_genPoly_formula]
    simp only [AlgHom.toLinearMap_apply, map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hres : L (X (0 : Fin 2) * (X 0 - 1) ^ 2 * X 1) = 2 := by
    dsimp only [L]
    simp only [AlgHom.toLinearMap_apply, map_mul, map_sub, map_pow, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcorr := dimerization_corrected_genPoly_residual L θ₁ θ₂ 1 θ₄
  rw [hg, hres] at hcorr
  have hcorr_val : frobInner (correctedA3 1) (momentMatrixOnBasis L) = 4 := by linarith
  have hpaper : frobInner (paperA3 1) (momentMatrixOnBasis L) = -8 := by
    have hsum : frobInner (correctedA3 1) (momentMatrixOnBasis L) =
        (-1 / 2 : ℝ) * frobInner (paperA3 1) (momentMatrixOnBasis L) := by
      simp only [frobInner_def, correctedA3_apply, Fin.sum_univ_six]
      ring
    linarith
  exact ⟨hg, hpaper, hcorr_val, by rw [hg, hpaper]; norm_num⟩

/-- The exact symmetric coefficient matrix $A_3^{\mathrm{exact}}(\bm{\alpha})$ for
$\bm{\alpha} = [2, 1]^\top$ satisfying
$\langle A_3^{\mathrm{exact}}(\theta_3), M(\mathcal{L}) \rangle = \mathcal{L}(g_{3, [2, 1]})$
for every linear functional $\mathcal{L}$ (fixing both the `-2` scaling factor and the sign on
$x_2$-coupled entries in Eq. 18 of `arXiv:2604.03791`). -/
@[expose] noncomputable def exactA3 (θ₃ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  θ₃ • Matrix.of ![
    ![0, -1, 0, 1, -1 / 2, 0],
    ![-1, 2, -1 / 2, -5 / 4, 1, 0],
    ![0, -1 / 2, 0, 1, 0, 0],
    ![1, -5 / 4, 1, 1 / 2, -1, 0],
    ![-1 / 2, 1, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0]
  ]

/-- Entry `(i, j)` of `exactA3 θ₃`. -/
@[simp]
lemma exactA3_apply (θ₃ : ℝ) (i j : Fin 6) :
    exactA3 θ₃ i j =
      θ₃ * ![
        ![0, -1, 0, 1, -1 / 2, 0],
        ![-1, 2, -1 / 2, -5 / 4, 1, 0],
        ![0, -1 / 2, 0, 1, 0, 0],
        ![1, -5 / 4, 1, 1 / 2, -1, 0],
        ![-1 / 2, 1, 0, -1, 0, 0],
        ![0, 0, 0, 0, 0, 0]
      ] i j := rfl

/-- Exact $5 \times 5$ decomposed block $\hat{A}_{3,1}^{\mathrm{exact}}(\theta_3)$ for Eq. (19). -/
@[expose] noncomputable def exactA3Hat1 (θ₃ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  θ₃ • Matrix.of ![
    ![0, -1, 0, 1, -1 / 2],
    ![-1, 1, -1 / 2, -5 / 8, 1 / 2],
    ![0, -1 / 2, 0, 1, 0],
    ![1, -5 / 8, 1, 1 / 4, -1 / 2],
    ![-1 / 2, 1 / 2, 0, -1 / 2, 0]
  ]

/-- Entry `(i, j)` of `exactA3Hat1 θ₃`. -/
@[simp]
lemma exactA3Hat1_apply (θ₃ : ℝ) (i j : Fin 5) :
    exactA3Hat1 θ₃ i j =
      θ₃ * ![
        ![0, -1, 0, 1, -1 / 2],
        ![-1, 1, -1 / 2, -5 / 8, 1 / 2],
        ![0, -1 / 2, 0, 1, 0],
        ![1, -5 / 8, 1, 1 / 4, -1 / 2],
        ![-1 / 2, 1 / 2, 0, -1 / 2, 0]
      ] i j := rfl

/-- Exact $4 \times 4$ decomposed block $\hat{A}_{3,2}^{\mathrm{exact}}(\theta_3)$ for Eq. (20). -/
@[expose] noncomputable def exactA3Hat2 (θ₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  θ₃ • Matrix.of ![
    ![1, -5 / 8, 1 / 2, 0],
    ![-5 / 8, 1 / 4, -1 / 2, 0],
    ![1 / 2, -1 / 2, 0, 0],
    ![0, 0, 0, 0]
  ]

/-- Entry `(i, j)` of `exactA3Hat2 θ₃`. -/
@[simp]
lemma exactA3Hat2_apply (θ₃ : ℝ) (i j : Fin 4) :
    exactA3Hat2 θ₃ i j =
      θ₃ * ![
        ![1, -5 / 8, 1 / 2, 0],
        ![-5 / 8, 1 / 4, -1 / 2, 0],
        ![1 / 2, -1 / 2, 0, 0],
        ![0, 0, 0, 0]
      ] i j := rfl

/-- Exact block decomposition of `exactA3 θ₃` into `exactA3Hat1 θ₃` and `exactA3Hat2 θ₃`. -/
theorem dimerization_exact_matrix_decomposition (L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (θ₃ : ℝ) :
    frobInner (exactA3 θ₃) (momentMatrixOnBasis L) =
      frobInner (exactA3Hat1 θ₃)
          ((momentMatrixOnBasis L).submatrix dimerSub1 dimerSub1) +
        frobInner (exactA3Hat2 θ₃)
          ((momentMatrixOnBasis L).submatrix dimerSub2 dimerSub2) := by
  rw [frobInner_def, frobInner_def, frobInner_def]
  simp [Fin.sum_univ_six, Fin.sum_univ_five, Fin.sum_univ_four, dimerSub1_def, dimerSub2_def]
  ring

private lemma exactA3_entry (θ₃ : ℝ) (i j : Fin 6) :
    exactA3 θ₃ i j =
      θ₃ * match i, j with
        | 0, 1 => -1 | 0, 3 => 1 | 0, 4 => -1 / 2
        | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => -1 / 2 | 1, 3 => -5 / 4 | 1, 4 => 1
        | 2, 1 => -1 / 2 | 2, 3 => 1
        | 3, 0 => 1 | 3, 1 => -5 / 4 | 3, 2 => 1 | 3, 3 => 1 / 2 | 3, 4 => -1
        | 4, 0 => -1 / 2 | 4, 1 => 1 | 4, 3 => -1
        | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [exactA3]

/-- **Exact universal identity for `exactA3` and `g_{3, [2, 1]}`**: for every linear functional
`L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ` and all reaction rates `θ₁, θ₂, θ₃, θ₄`,
$\langle A_3^{\mathrm{exact}}(\theta_3), M(\mathcal{L}) \rangle = \mathcal{L}(g_{3, [2, 1]})$. -/
theorem dimerization_exactA3_genPoly_eq (L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (θ₁ θ₂ θ₃ θ₄ : ℝ) :
    frobInner (exactA3 θ₃) (momentMatrixOnBasis L) =
      L (((dimerizationNetwork θ₁ θ₂ θ₃ θ₄).reactions 2).genPoly
        (2 • Finsupp.single 0 1 + Finsupp.single 1 1)) := by
  have hdiff :
      frobInner (exactA3 θ₃) (momentMatrixOnBasis L) -
        frobInner (correctedA3 θ₃) (momentMatrixOnBasis L) =
        -(4 * θ₃ * L (X 0 * (X 0 - 1) ^ 2 * X 1)) := by
    simp only [frobInner_def, Fin.sum_univ_six, exactA3_entry, correctedA3_apply, paperA3_entry,
      momentMatrixOnBasis_apply, dimerBasis_zero_fst, dimerBasis_one_fst, dimerBasis_two_fst,
      dimerBasis_three_fst, dimerBasis_four_fst, dimerBasis_five_fst]
    simp only [zero_add, add_zero, ← Finsupp.single_add,
      monomial_single0_eq, monomial_single1_eq, monomial_fin2_eq, monomial_s1_s0,
      monomial_s0_s1_s0, monomial_s0_s0_s1, monomial_s0_s1_s1, monomial_s1_s0_s1,
      monomial_s0_s1_s0_s1]
    simp only [← smul_eq_mul, ← map_smul, ← map_add, ← map_sub]
    rw [← map_neg]
    refine congrArg L (MvPolynomial.funext fun x ↦ ?_)
    simp only [MvPolynomial.smul_eq_C_mul, smul_eq_mul, map_add, map_sub, map_mul, map_neg,
      map_pow, map_one, map_ofNat, eval_C, eval_X, eval_monomial]
    ring
  linarith [dimerization_corrected_genPoly_residual L θ₁ θ₂ θ₃ θ₄]

end Papers.arxiv_2604_03791
