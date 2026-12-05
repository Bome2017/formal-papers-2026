module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Orinda, Geoffrey Mboya, Arvince
   Ogendi, "Hom--Lie Algebras and Explicit MSS Partition Bounds for $(6,3)$ Biangular Frames",
   arXiv:2609.00215, https://arxiv.org/abs/2609.00215. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2609_00215.Defs

/-!
# Lie Algebra and Hom--Lie Algebra Results for `arxiv-2609.00215`

Formalization of the Lie-algebra and Hom--Lie algebra claims of Abraham Orinda, Geoffrey Mboya,
and Arvince Ogendi, *Hom--Lie Algebras and Explicit MSS Partition Bounds for $(6,3)$ Biangular
Frames* (`arXiv:2609.00215`), covering:

1. General algebraic identities for the commutator `[A₁, A₂]` of complementary graph adjacency
   matrices and the dimension bound `finrank (lieCandidateSpan A₁ A₂) ≤ 2` for commuting or
   regular graphs (including the Figure 1 6-cycle).
2. Complete refutation of the claimed 3-dimensional Lie algebra `span {A₁, A₂, [A₁, A₂]}` for all
   simple graphs on `Fin n` (in particular `Fin 6`): no simple graph generates a 3-dimensional
   subspace closed under the matrix commutator (`HomLieMSS.tex:213-214`).
3. Refutation of the explicit structure-constant formula (`thm:structure`, `HomLieMSS.tex:226-232`):
   the claimed constants fail the Jacobi identity abstractly and fail for any commuting pair
   `(A₁, A₂)`, together with the corrected anticommutator identity from `G² = 2G`.
4. Hom--Lie algebra results (`sec:hom-lie`, `HomLieMSS.tex:244-290`): valid invariance and
   `HomLieAlgebra` structure (from `PaperLib.Algebra.HomLie.Basic`) in the commuting regime,
   and counterexamples refuting both the general `ad_G` Hom--Jacobi claim and the explicit `[α]`
   matrix representation with the claimed bracket.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2609_00215

open PaperLib (HomLieAlgebra)

/-! ### Commutator Identities and Dimension Bounds -/

/-- If `A₁² = 2I + A₂`, then `A₁` and `A₂` commute (`[A₁, A₂] = 0`). -/
theorem matComm_comm_of_eq_poly {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : A₁ ^ 2 = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + A₂) :
    matComm A₁ A₂ = 0 := by
  have hA₂ : A₂ = A₁ ^ 2 - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [h]
    abel
  rw [matComm_apply, hA₂]
  simp only [mul_sub, sub_mul, pow_two, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
    Matrix.mul_assoc, sub_self]

/-- Whenever `[A₁, A₂] = 0`, the candidate span `span {A₁, A₂, [A₁, A₂]}` has dimension at most
`2`. -/
theorem finrank_lieCandidateSpan_le_two_of_comm {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : matComm A₁ A₂ = 0) :
    Module.finrank ℝ (lieCandidateSpan A₁ A₂) ≤ 2 := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun v => v 0 • A₁ + v 1 • A₂
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hle : lieCandidateSpan A₁ A₂ ≤ LinearMap.range f := by
    rw [lieCandidateSpan_def, Submodule.span_le]
    intro X hX
    rcases hX with rfl | rfl | rfl
    · refine ⟨![1, 0], ?_⟩
      simp [f]
    · refine ⟨![0, 1], ?_⟩
      simp [f]
    · refine ⟨![0, 0], ?_⟩
      rw [hcomm]
      simp [f]
  have h1 : Module.finrank ℝ (lieCandidateSpan A₁ A₂) ≤ Module.finrank ℝ (LinearMap.range f) :=
    Submodule.finrank_mono hle
  have h2 : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
    LinearMap.finrank_range_le f
  have h3 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  omega

/-- Any pair `(A₁, A₂)` satisfying `A₁² = 2I + A₂` yields `finrank (lieCandidateSpan A₁ A₂) ≤ 2`,
contradicting 3-dimensionality. -/
theorem not_three_dim_of_srgId {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : A₁ ^ 2 = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + A₂) :
    Module.finrank ℝ (lieCandidateSpan A₁ A₂) ≤ 2 :=
  finrank_lieCandidateSpan_le_two_of_comm (matComm_comm_of_eq_poly h)

private theorem adjMatrix_add_compl_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.adjMatrix ℝ + Gᶜ.adjMatrix ℝ =
      Matrix.of (fun (_ _ : Fin n) => (1 : ℝ)) - (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [SimpleGraph.adjMatrix_apply]
  · by_cases hadj : G.Adj i j
    · simp [SimpleGraph.adjMatrix_apply, hadj, hij]
    · simp [SimpleGraph.adjMatrix_apply, hadj, hij]

/-- For any simple graph `G` on `Fin n`, the `(i, j)` entry of `[A₁, A₂]` equals
`deg(i) - deg(j)`. -/
theorem adjMatrix_comm_compl_eq_degree_sub {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i j : Fin n) :
    matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ) i j = (G.degree i : ℝ) - (G.degree j : ℝ) := by
  set A₁ : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  set A₂ : Matrix (Fin n) (Fin n) ℝ := Gᶜ.adjMatrix ℝ
  set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have hA₂ : A₂ = J - 1 - A₁ := by
    have hsum := adjMatrix_add_compl_eq G
    change A₁ + A₂ = J - 1 at hsum
    rw [← hsum]
    abel
  have hcomm : matComm A₁ A₂ = A₁ * J - J * A₁ := by
    rw [matComm_apply, hA₂]
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel
  rw [hcomm, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hrow : ∑ k : Fin n, A₁ i k * J k j = (G.degree i : ℝ) := by
    simp only [J, Matrix.of_apply, mul_one, A₁, SimpleGraph.adjMatrix_apply]
    rw [Finset.sum_boole]
    congr 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext k
    simp [SimpleGraph.mem_neighborFinset]
  have hcol : ∑ k : Fin n, J i k * A₁ k j = (G.degree j : ℝ) := by
    simp only [J, Matrix.of_apply, one_mul, A₁, SimpleGraph.adjMatrix_apply, G.adj_comm _ j]
    rw [Finset.sum_boole]
    congr 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext k
    simp [SimpleGraph.mem_neighborFinset]
  rw [hrow, hcol]

/-- The adjacency matrix and complementary adjacency matrix of any regular graph commute. -/
theorem matComm_eq_zero_of_isRegular {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) :
    matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ) = 0 := by
  ext i j
  rw [adjMatrix_comm_compl_eq_degree_sub, hreg i, hreg j, sub_self, Matrix.zero_apply]

/-- For any regular graph `G`, `lieCandidateSpan (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)` has dimension
at most `2`. -/
theorem not_three_dim_of_regular {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) :
    Module.finrank ℝ (lieCandidateSpan (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)) ≤ 2 :=
  finrank_lieCandidateSpan_le_two_of_comm (matComm_eq_zero_of_isRegular G hreg)

/-- Figure 1's graph (`figSrgGraph`) is 2-regular. -/
theorem figSrgGraph_isRegularOfDegree_two : figSrgGraph.IsRegularOfDegree 2 := by
  intro v
  revert v
  decide

/-- Figure 1's adjacency matrices `figA₁` and `figA₂` commute. -/
theorem figA₁_matComm_figA₂_eq_zero : matComm figA₁ figA₂ = 0 := by
  rw [figA₁_def, figA₂_def]
  exact matComm_eq_zero_of_isRegular figSrgGraph figSrgGraph_isRegularOfDegree_two

/-- Figure 1's candidate Lie algebra span has dimension at most `2`. -/
theorem finrank_lieCandidateSpan_fig_le_two :
    Module.finrank ℝ (lieCandidateSpan figA₁ figA₂) ≤ 2 :=
  finrank_lieCandidateSpan_le_two_of_comm figA₁_matComm_figA₂_eq_zero

/-! ### Refutation of the Claimed 3-Dimensional Lie Algebra for All Simple Graphs -/

private theorem diag_eq_zero_of_mem_lieCandidateSpan {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (h1 : ∀ i, A₁ i i = 0) (h2 : ∀ i, A₂ i i = 0) (h3 : ∀ i, matComm A₁ A₂ i i = 0)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ lieCandidateSpan A₁ A₂) (i : Fin n) :
    X i i = 0 := by
  rw [lieCandidateSpan_def] at hX
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · intro M hM
    rcases hM with rfl | rfl | rfl
    · exact h1 i
    · exact h2 i
    · exact h3 i
  · simp
  · intro M N _ _ hM hN
    simp [hM, hN]
  · intro r M _ hM
    simp [hM]

private theorem adj_eq_of_diag_matComm_eq_zero {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (d : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ i j, C i j = d i - d j)
    (hdiag : ∀ i, matComm (H.adjMatrix ℝ) C i i = 0) :
    ∀ i j : Fin n, H.Adj i j → d i = d j := by
  set A : Matrix (Fin n) (Fin n) ℝ := H.adjMatrix ℝ
  have hsym : ∀ i k : Fin n, A k i = A i k := fun i k => by
    simp only [A, SimpleGraph.adjMatrix_apply, H.adj_comm]
  have hrow : ∀ i : Fin n, ∑ k : Fin n, A i k * (d i - d k) = 0 := by
    intro i
    have hi := hdiag i
    rw [matComm_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply] at hi
    have hEq :
        (∑ k : Fin n, A i k * C k i) - (∑ k : Fin n, C i k * A k i) =
          -(2 : ℝ) * ∑ k : Fin n, A i k * (d i - d k) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hC k i, hC i k, hsym i k]
      ring
    rw [hEq] at hi
    linarith
  have hsq_sum : ∑ i : Fin n, ∑ k : Fin n, A i k * (d i - d k) ^ 2 = 0 := by
    have hfirst :
        ∑ i : Fin n, d i * ∑ k : Fin n, A i k * (d i - d k) =
          ∑ i : Fin n, ∑ k : Fin n, A i k * (d i * (d i - d k)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hswap :
        ∑ k : Fin n, d k * ∑ i : Fin n, A k i * (d k - d i) =
          ∑ i : Fin n, ∑ k : Fin n, A i k * (d k * (d k - d i)) := by
      calc
        ∑ k : Fin n, d k * ∑ i : Fin n, A k i * (d k - d i)
            = ∑ k : Fin n, ∑ i : Fin n, A i k * (d k * (d k - d i)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hsym i k]
              ring
        _ = ∑ i : Fin n, ∑ k : Fin n, A i k * (d k * (d k - d i)) := Finset.sum_comm
    have hzero :
        (∑ i : Fin n, d i * ∑ k : Fin n, A i k * (d i - d k)) +
          (∑ k : Fin n, d k * ∑ i : Fin n, A k i * (d k - d i)) = 0 := by
      simp [hrow]
    calc
      ∑ i : Fin n, ∑ k : Fin n, A i k * (d i - d k) ^ 2
          = (∑ i : Fin n, ∑ k : Fin n, A i k * (d i * (d i - d k))) +
              (∑ i : Fin n, ∑ k : Fin n, A i k * (d k * (d k - d i))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ i : Fin n, d i * ∑ k : Fin n, A i k * (d i - d k)) +
            (∑ k : Fin n, d k * ∑ i : Fin n, A k i * (d k - d i)) := by
          rw [← hfirst, ← hswap]
      _ = 0 := hzero
  have hnonneg : ∀ i k : Fin n, 0 ≤ A i k * (d i - d k) ^ 2 := by
    intro i k
    have hA0 : 0 ≤ A i k := by
      simp only [A, SimpleGraph.adjMatrix_apply]
      split_ifs <;> norm_num
    exact mul_nonneg hA0 (sq_nonneg _)
  have hterm : ∀ i k : Fin n, A i k * (d i - d k) ^ 2 = 0 := by
    intro i k
    have houter :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
        Finset.sum_nonneg (fun y _ => hnonneg x y))).mp hsq_sum i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnonneg i y)).mp
      houter k (Finset.mem_univ k)
  intro i j hij
  have h0 := hterm i j
  have hAij : A i j = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hij]
  rw [hAij, one_mul] at h0
  have hdiff : d i - d j = 0 := sq_eq_zero_iff.mp h0
  linarith

/-- Refutation of the claimed 3-dimensional Lie algebra (`HomLieMSS.tex:213-214`) for every
simple graph on `Fin n`: `lieCandidateSpan A₁ A₂` can never be a 3-dimensional Lie algebra closed
under the matrix commutator (requiring both `[A₁, [A₁, A₂]]` and `[A₂, [A₁, A₂]]` in the span).
-/
theorem not_exists_graph_three_dim_lieAlgebra {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ¬ (Module.finrank ℝ (lieCandidateSpan (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)) = 3 ∧
        matComm (G.adjMatrix ℝ) (matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)) ∈
          lieCandidateSpan (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ) ∧
        matComm (Gᶜ.adjMatrix ℝ) (matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)) ∈
          lieCandidateSpan (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)) := by
  rintro ⟨hdim, hmem1, hmem2⟩
  set A₁ := G.adjMatrix ℝ
  set A₂ := Gᶜ.adjMatrix ℝ
  set C := matComm A₁ A₂
  have h1 : ∀ i, A₁ i i = 0 := fun i => by simp [A₁, SimpleGraph.adjMatrix_apply]
  have h2 : ∀ i, A₂ i i = 0 := fun i => by simp [A₂, SimpleGraph.adjMatrix_apply]
  have h3 : ∀ i, C i i = 0 := fun i => by
    change matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ) i i = 0
    rw [adjMatrix_comm_compl_eq_degree_sub, sub_self]
  have hdiag1 : ∀ i, matComm A₁ C i i = 0 :=
    diag_eq_zero_of_mem_lieCandidateSpan h1 h2 h3 hmem1
  have hdiag2 : ∀ i, matComm A₂ C i i = 0 :=
    diag_eq_zero_of_mem_lieCandidateSpan h1 h2 h3 hmem2
  have hC : ∀ i j, C i j = (G.degree i : ℝ) - (G.degree j : ℝ) :=
    adjMatrix_comm_compl_eq_degree_sub G
  have hedg1 := adj_eq_of_diag_matComm_eq_zero G (fun i => (G.degree i : ℝ)) C hC hdiag1
  have hedg2 := adj_eq_of_diag_matComm_eq_zero Gᶜ (fun i => (G.degree i : ℝ)) C hC hdiag2
  have hCzero : C = 0 := by
    ext i j
    rw [hC, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      exact sub_self _
    · by_cases hadj : G.Adj i j
      · rw [hedg1 i j hadj, sub_self]
      · have hcompl : Gᶜ.Adj i j := ⟨hij, hadj⟩
        rw [hedg2 i j hcompl, sub_self]
  have hle : Module.finrank ℝ (lieCandidateSpan A₁ A₂) ≤ 2 :=
    finrank_lieCandidateSpan_le_two_of_comm hCzero
  omega

/-- Refutation of the claimed 3-dimensional Lie algebra (`HomLieMSS.tex:213-214`) for all
simple graphs on `Fin 6`. -/
theorem not_exists_graph6_three_dim_lieAlgebra (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    ¬ (Module.finrank ℝ (lieCandidateSpan (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)) = 3 ∧
        matComm (G.adjMatrix ℝ) (matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)) ∈
          lieCandidateSpan (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ) ∧
        matComm (Gᶜ.adjMatrix ℝ) (matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)) ∈
          lieCandidateSpan (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)) :=
  not_exists_graph_three_dim_lieAlgebra G

/-- Refutation of the claimed 3-dimensional Lie algebra (`HomLieMSS.tex:213-214`) under the
standing `BiangularRealGram63` hypotheses: `(𝔤, [·,·])` can never be a 3-dimensional Lie algebra
closed under `[·,·]`. -/
theorem not_three_dim_lieAlgebra_of_biangularRealGram63 (Φ : BiangularRealGram63)
    [DecidableRel Φ.graph₁.Adj] :
    ¬ (Module.finrank ℝ (lieCandidateSpan Φ.adjMat₁ Φ.adjMat₂) = 3 ∧
        matComm Φ.adjMat₁ (matComm Φ.adjMat₁ Φ.adjMat₂) ∈
          lieCandidateSpan Φ.adjMat₁ Φ.adjMat₂ ∧
        matComm Φ.adjMat₂ (matComm Φ.adjMat₁ Φ.adjMat₂) ∈
          lieCandidateSpan Φ.adjMat₁ Φ.adjMat₂) := by
  rw [Φ.adjMat₁_def, Φ.adjMat₂_def]
  exact not_exists_graph6_three_dim_lieAlgebra Φ.graph₁

/-! ### Explicit Structure-Constant Refutations (`thm:structure`) -/

/-- Bilinear bracket on `ℝ³` defined by the claimed structure constants (`thm:structure`,
`HomLieMSS.tex:226-232`):
`[e₁, e₂] = e₃`, `[e₁, e₃] = (-16/7)e₁ + e₃`, `[e₂, e₃] = (1/2)e₁ + (16/7)e₂ - (1/4)e₃`. -/
@[expose] def paperBracketLinear : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun x y =>
      ![(-(16 / 7 : ℝ)) * (x 0 * y 2 - x 2 * y 0) + (1 / 2 : ℝ) * (x 1 * y 2 - x 2 * y 1),
        (16 / 7 : ℝ) * (x 1 * y 2 - x 2 * y 1),
        (x 0 * y 1 - x 1 * y 0) + (x 0 * y 2 - x 2 * y 0) -
          (1 / 4 : ℝ) * (x 1 * y 2 - x 2 * y 1)])
    (fun x₁ x₂ y => by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y => by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ => by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y => by ext i; fin_cases i <;> simp <;> ring)

@[simp]
theorem paperBracketLinear_apply (x y : Fin 3 → ℝ) :
    paperBracketLinear x y =
      ![(-(16 / 7 : ℝ)) * (x 0 * y 2 - x 2 * y 0) + (1 / 2 : ℝ) * (x 1 * y 2 - x 2 * y 1),
        (16 / 7 : ℝ) * (x 1 * y 2 - x 2 * y 1),
        (x 0 * y 1 - x 1 * y 0) + (x 0 * y 2 - x 2 * y 0) -
          (1 / 4 : ℝ) * (x 1 * y 2 - x 2 * y 1)] :=
  rfl

/-- `paperBracketLinear` reproduces the three claimed basis brackets (`thm:structure`,
`HomLieMSS.tex:226-232`). -/
theorem paperBracketLinear_basis :
    let e₁ : Fin 3 → ℝ := ![1, 0, 0]
    let e₂ : Fin 3 → ℝ := ![0, 1, 0]
    let e₃ : Fin 3 → ℝ := ![0, 0, 1]
    paperBracketLinear e₁ e₂ = e₃ ∧
      paperBracketLinear e₁ e₃ = (-(16 / 7 : ℝ)) • e₁ + (1 : ℝ) • e₃ ∧
      paperBracketLinear e₂ e₃ =
        (1 / 2 : ℝ) • e₁ + (16 / 7 : ℝ) • e₂ + (-(1 / 4 : ℝ)) • e₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> norm_num)

/-- `paperBracketLinear` is skew-symmetric. -/
theorem paperBracket_skew (x y : Fin 3 → ℝ) :
    paperBracketLinear x y + paperBracketLinear y x = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Exact Jacobiator evaluation showing that the claimed structure constants (`thm:structure`,
`HomLieMSS.tex:226-232`) fail the Jacobi identity on `(e₁, e₂, e₃)` with value
`(1/14, -16/7, 0) ≠ 0`. -/
theorem paperBracket_not_jacobi :
    let e₁ : Fin 3 → ℝ := ![1, 0, 0]
    let e₂ : Fin 3 → ℝ := ![0, 1, 0]
    let e₃ : Fin 3 → ℝ := ![0, 0, 1]
    paperBracketLinear e₁ (paperBracketLinear e₂ e₃) +
      paperBracketLinear e₂ (paperBracketLinear e₃ e₁) +
      paperBracketLinear e₃ (paperBracketLinear e₁ e₂) ≠ 0 := by
  intro e₁ e₂ e₃ h
  have h0 := congr_fun h 0
  norm_num [e₁, e₂, e₃, paperBracketLinear_apply] at h0

/-- For any commuting matrices `(A₁, A₂)` with `A₁ ≠ 0`, the claimed structure-constant relation
`[A₁, [A₁, A₂]] = -(16/7) A₁ + [A₁, A₂]` (`thm:structure`, `HomLieMSS.tex:226-232`) fails. -/
theorem not_structureConstants_of_commuting {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : matComm A₁ A₂ = 0) (hA₁ : A₁ ≠ 0) :
    matComm A₁ (matComm A₁ A₂) ≠
      (-(16 / 7 : ℝ)) • A₁ + (1 : ℝ) • matComm A₁ A₂ := by
  rw [hcomm]
  simp only [matComm_apply, mul_zero, zero_mul, sub_self, smul_zero, add_zero]
  intro h
  have hzero : (-(16 / 7 : ℝ)) • A₁ = 0 := h.symm
  rcases smul_eq_zero.mp hzero with hc | hA
  · norm_num at hc
  · exact hA₁ hA

/-- Unconditional expansion identity for `G = I + (1/2)A₁ + (1/4)A₂` (`HomLieMSS.tex:237`):
under the relations `A₁² = 2I + A₂`, `A₂² = 3I + A₂ + A₁`, and `G² = 2G`, the anticommutator
constant term is `+(5/2)I` (`A₁A₂ + A₂A₁ = (5/2)I - (1/2)A₁ - (5/2)A₂`) rather than `-(1/2)I`.
Stated as an unconditional polynomial identity holding for all matrices `A₁, A₂` because those
three matrix equations are jointly inconsistent for `n ≥ 1`. -/
theorem antiprod_correction_note {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    let G : Matrix (Fin n) (Fin n) ℝ := 1 + (1 / 2 : ℝ) • A₁ + (1 / 4 : ℝ) • A₂
    G ^ 2 - (2 : ℝ) • G =
      (1 / 4 : ℝ) • (A₁ ^ 2 - ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + A₂)) +
        (1 / 16 : ℝ) • (A₂ ^ 2 - ((3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + A₂ + A₁)) +
        (1 / 8 : ℝ) •
          (A₁ * A₂ + A₂ * A₁ -
            ((5 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
              (1 / 2 : ℝ) • A₁ - (5 / 2 : ℝ) • A₂)) := by
  intro G
  dsimp only [G]
  simp only [pow_two, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_add, smul_sub]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### Hom--Lie Algebra Valid Cases and Refutations (`sec:hom-lie`) -/

/-- Commutator with `G = I + c₁ A₁ + c₂ A₂` reduces to `c₁ [A₁, X] + c₂ [A₂, X]`. -/
theorem matComm_gram_eq {n : ℕ} (c₁ c₂ : ℝ) (A₁ A₂ X : Matrix (Fin n) (Fin n) ℝ) :
    matComm (1 + c₁ • A₁ + c₂ • A₂) X = c₁ • matComm A₁ X + c₂ • matComm A₂ X := by
  simp only [matComm_apply, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub]
  abel

section MatrixLieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Valid invariance formulation (`HomLieMSS.tex:258`): if `L` is any matrix Lie subalgebra
containing `A₁` and `A₂`, then `X ↦ [1 + c₁ A₁ + c₂ A₂, X]` preserves `L`. -/
theorem adTwist_mem_of_closed {n : ℕ} (L : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ))
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} (h1 : A₁ ∈ L) (h2 : A₂ ∈ L) (c₁ c₂ : ℝ) :
    ∀ X ∈ L, matComm (1 + c₁ • A₁ + c₂ • A₂) X ∈ L := by
  intro X hX
  rw [matComm_gram_eq]
  have h1X : matComm A₁ X ∈ L := L.lie_mem h1 hX
  have h2X : matComm A₂ X ∈ L := L.lie_mem h2 hX
  exact L.add_mem (L.smul_mem c₁ h1X) (L.smul_mem c₂ h2X)

end MatrixLieSubalgebra

/-- When `[A₁, A₂] = 0`, any two matrices in `lieCandidateSpan A₁ A₂` commute. -/
theorem matComm_eq_zero_of_mem_lieCandidateSpan {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : matComm A₁ A₂ = 0) {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ lieCandidateSpan A₁ A₂) (hY : Y ∈ lieCandidateSpan A₁ A₂) :
    matComm X Y = 0 := by
  have h12 : A₁ * A₂ = A₂ * A₁ := sub_eq_zero.mp hcomm
  have hleft : ∀ M ∈ lieCandidateSpan A₁ A₂, matComm A₁ M = 0 ∧ matComm A₂ M = 0 := by
    intro M hM
    rw [lieCandidateSpan_def] at hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · intro Z hZ
      rcases hZ with rfl | rfl | rfl
      · exact ⟨by simp [matComm_apply], by simp [matComm_apply, h12]⟩
      · exact ⟨hcomm, by simp [matComm_apply]⟩
      · rw [hcomm]
        simp [matComm_apply]
    · simp [matComm_apply]
    · intro U V _ _ hU hV
      have hU1 : A₁ * U = U * A₁ := sub_eq_zero.mp hU.1
      have hV1 : A₁ * V = V * A₁ := sub_eq_zero.mp hV.1
      have hU2 : A₂ * U = U * A₂ := sub_eq_zero.mp hU.2
      have hV2 : A₂ * V = V * A₂ := sub_eq_zero.mp hV.2
      exact ⟨by rw [matComm_apply, mul_add, add_mul, hU1, hV1, sub_self],
        by rw [matComm_apply, mul_add, add_mul, hU2, hV2, sub_self]⟩
    · intro r U _ hU
      constructor
      · have hU1 : A₁ * U = U * A₁ := sub_eq_zero.mp hU.1
        simp [matComm_apply, hU1]
      · have hU2 : A₂ * U = U * A₂ := sub_eq_zero.mp hU.2
        simp [matComm_apply, hU2]
  rw [lieCandidateSpan_def] at hX
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · intro Z hZ
    rcases hZ with rfl | rfl | rfl
    · exact (hleft Y hY).1
    · exact (hleft Y hY).2
    · rw [hcomm]; simp [matComm_apply]
  · simp [matComm_apply]
  · intro U V _ _ hU hV
    have hU' : U * Y = Y * U := sub_eq_zero.mp hU
    have hV' : V * Y = Y * V := sub_eq_zero.mp hV
    simp [matComm_apply, add_mul, mul_add, hU', hV']
  · intro r U _ hU
    have hU' : U * Y = Y * U := sub_eq_zero.mp hU
    simp [matComm_apply, hU']

/-- In the commuting case `[A₁, A₂] = 0`, `X ↦ [1 + c₁ A₁ + c₂ A₂, X]` vanishes identically on
`lieCandidateSpan A₁ A₂`, hence preserves it (`HomLieMSS.tex:258`). -/
theorem adTwist_eq_zero_of_commuting {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : matComm A₁ A₂ = 0) (c₁ c₂ : ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ lieCandidateSpan A₁ A₂) :
    matComm (1 + c₁ • A₁ + c₂ • A₂) X = 0 := by
  have h1 : A₁ ∈ lieCandidateSpan A₁ A₂ := by
    rw [lieCandidateSpan_def]
    exact Submodule.subset_span (by simp)
  have h2 : A₂ ∈ lieCandidateSpan A₁ A₂ := by
    rw [lieCandidateSpan_def]
    exact Submodule.subset_span (by simp)
  rw [matComm_gram_eq, matComm_eq_zero_of_mem_lieCandidateSpan hcomm h1 hX,
    matComm_eq_zero_of_mem_lieCandidateSpan hcomm h2 hX]
  simp

/-- Valid Hom--Lie algebra structure on `lieCandidateSpan A₁ A₂` with commutator bracket and twist
`X ↦ [1 + c₁ A₁ + c₂ A₂, X]` whenever `[A₁, A₂] = 0` (covering Figure 1 and every regular
two-distance graph). -/
@[expose] def homLieAlg_of_commuting {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : matComm A₁ A₂ = 0) (c₁ c₂ : ℝ) :
    HomLieAlgebra ℝ (lieCandidateSpan A₁ A₂) where
  twist :=
    { toFun := fun X =>
        ⟨matComm (1 + c₁ • A₁ + c₂ • A₂) X.1, by
          rw [adTwist_eq_zero_of_commuting hcomm c₁ c₂ X.2]
          exact Submodule.zero_mem _⟩
      map_add' := fun X Y => Subtype.ext <| by
        change matComm (1 + c₁ • A₁ + c₂ • A₂) (X.1 + Y.1) =
          matComm (1 + c₁ • A₁ + c₂ • A₂) X.1 + matComm (1 + c₁ • A₁ + c₂ • A₂) Y.1
        rw [adTwist_eq_zero_of_commuting hcomm c₁ c₂ (Submodule.add_mem _ X.2 Y.2),
          adTwist_eq_zero_of_commuting hcomm c₁ c₂ X.2,
          adTwist_eq_zero_of_commuting hcomm c₁ c₂ Y.2, add_zero]
      map_smul' := fun r X => Subtype.ext <| by
        change matComm (1 + c₁ • A₁ + c₂ • A₂) (r • X.1) =
          r • matComm (1 + c₁ • A₁ + c₂ • A₂) X.1
        rw [adTwist_eq_zero_of_commuting hcomm c₁ c₂ (Submodule.smul_mem _ r X.2),
          adTwist_eq_zero_of_commuting hcomm c₁ c₂ X.2, smul_zero] }
  bracket :=
    LinearMap.mk₂ ℝ
      (fun X Y =>
        ⟨matComm X.1 Y.1, by
          rw [matComm_eq_zero_of_mem_lieCandidateSpan hcomm X.2 Y.2]
          exact Submodule.zero_mem _⟩)
      (fun X₁ X₂ Y => Subtype.ext <| by
        change matComm (X₁.1 + X₂.1) Y.1 = matComm X₁.1 Y.1 + matComm X₂.1 Y.1
        rw [matComm_eq_zero_of_mem_lieCandidateSpan hcomm (Submodule.add_mem _ X₁.2 X₂.2) Y.2,
          matComm_eq_zero_of_mem_lieCandidateSpan hcomm X₁.2 Y.2,
          matComm_eq_zero_of_mem_lieCandidateSpan hcomm X₂.2 Y.2, add_zero])
      (fun r X Y => Subtype.ext <| by
        change matComm (r • X.1) Y.1 = r • matComm X.1 Y.1
        rw [matComm_eq_zero_of_mem_lieCandidateSpan hcomm (Submodule.smul_mem _ r X.2) Y.2,
          matComm_eq_zero_of_mem_lieCandidateSpan hcomm X.2 Y.2, smul_zero])
      (fun X Y₁ Y₂ => Subtype.ext <| by
        change matComm X.1 (Y₁.1 + Y₂.1) = matComm X.1 Y₁.1 + matComm X.1 Y₂.1
        rw [matComm_eq_zero_of_mem_lieCandidateSpan hcomm X.2 (Submodule.add_mem _ Y₁.2 Y₂.2),
          matComm_eq_zero_of_mem_lieCandidateSpan hcomm X.2 Y₁.2,
          matComm_eq_zero_of_mem_lieCandidateSpan hcomm X.2 Y₂.2, add_zero])
      (fun r X Y => Subtype.ext <| by
        change matComm X.1 (r • Y.1) = r • matComm X.1 Y.1
        rw [matComm_eq_zero_of_mem_lieCandidateSpan hcomm X.2 (Submodule.smul_mem _ r Y.2),
          matComm_eq_zero_of_mem_lieCandidateSpan hcomm X.2 Y.2, smul_zero])
  bracket_skew' X Y := Subtype.ext <| by
    change matComm X.1 Y.1 = -matComm Y.1 X.1
    rw [matComm_eq_zero_of_mem_lieCandidateSpan hcomm X.2 Y.2,
      matComm_eq_zero_of_mem_lieCandidateSpan hcomm Y.2 X.2, neg_zero]
  hom_jacobi' X Y Z := Subtype.ext <| by
    have hmem : ∀ W : lieCandidateSpan A₁ A₂,
        matComm (1 + c₁ • A₁ + c₂ • A₂) W.1 ∈ lieCandidateSpan A₁ A₂ := fun W => by
      rw [adTwist_eq_zero_of_commuting hcomm c₁ c₂ W.2]
      exact Submodule.zero_mem _
    have hbr : ∀ U V : lieCandidateSpan A₁ A₂, matComm U.1 V.1 ∈ lieCandidateSpan A₁ A₂ :=
      fun U V => by
        rw [matComm_eq_zero_of_mem_lieCandidateSpan hcomm U.2 V.2]
        exact Submodule.zero_mem _
    change matComm (matComm (1 + c₁ • A₁ + c₂ • A₂) X.1) (matComm Y.1 Z.1) +
        matComm (matComm (1 + c₁ • A₁ + c₂ • A₂) Y.1) (matComm Z.1 X.1) +
        matComm (matComm (1 + c₁ • A₁ + c₂ • A₂) Z.1) (matComm X.1 Y.1) = 0
    rw [matComm_eq_zero_of_mem_lieCandidateSpan hcomm (hmem X) (hbr Y Z),
      matComm_eq_zero_of_mem_lieCandidateSpan hcomm (hmem Y) (hbr Z X),
      matComm_eq_zero_of_mem_lieCandidateSpan hcomm (hmem Z) (hbr X Y), add_zero, add_zero]

/-- Valid Hom--Lie algebra structure on `lieCandidateSpan figA₁ figA₂` induced by
`G = I + c₁ A₁ + c₂ A₂` in the commuting regime (`HomLieMSS.tex:258-272`). -/
@[expose] def homLieAlg_fig (c₁ c₂ : ℝ) : HomLieAlgebra ℝ (lieCandidateSpan figA₁ figA₂) :=
  homLieAlg_of_commuting figA₁_matComm_figA₂_eq_zero c₁ c₂

/-- Disproof of the general `ad_G` Hom--Jacobi claim (`HomLieMSS.tex:267-272`):
for `2 × 2` matrices `G = diag(1, -1)`, `x = G`, `y = E₁₂`, `z = E₂₁`, the cyclic sum
`[[G, x], [y, z]] + [[G, y], [z, x]] + [[G, z], [x, y]]` equals `8 G ≠ 0`. -/
theorem not_adTwist_homJacobi_general :
    ∃ G x y z : Matrix (Fin 2) (Fin 2) ℝ,
      matComm (matComm G x) (matComm y z) +
        matComm (matComm G y) (matComm z x) +
        matComm (matComm G z) (matComm x y) ≠ 0 := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  let y : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let z : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  refine ⟨G, G, y, z, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  norm_num [G, y, z, matComm_apply, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit `3 × 3` matrix representation `[α]` (`subsec:alpha-matrix`,
`HomLieMSS.tex:285-290`). -/
@[expose] def paperAlphaMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, (71 / 56 : ℝ);
     0, 0, (4 / 7 : ℝ);
     -(1 / 4 : ℝ), (1 / 2 : ℝ), -(9 / 16 : ℝ)]

/-- Action of `paperAlphaMatrix` on the three basis vectors matches `HomLieMSS.tex:279-281`. -/
theorem paperAlphaMatrix_mulVec_basis :
    let e₁ : Fin 3 → ℝ := ![1, 0, 0]
    let e₂ : Fin 3 → ℝ := ![0, 1, 0]
    let e₃ : Fin 3 → ℝ := ![0, 0, 1]
    paperAlphaMatrix.mulVec e₁ = (-(1 / 4 : ℝ)) • e₃ ∧
      paperAlphaMatrix.mulVec e₂ = (1 / 2 : ℝ) • e₃ ∧
      paperAlphaMatrix.mulVec e₃ =
        (71 / 56 : ℝ) • e₁ + (4 / 7 : ℝ) • e₂ + (-(9 / 16 : ℝ)) • e₃ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;>
      norm_num [paperAlphaMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three])

/-- Refutation of the explicit `[α]` Hom--Lie claim (`subsec:alpha-matrix`,
`HomLieMSS.tex:265-290`): the explicit twist matrix `paperAlphaMatrix` with `paperBracketLinear`
violates the Hom--Jacobi identity on `(e₁, e₂, e₃)` (evaluating to `(0, 128/49, -1/28) ≠ 0`). -/
theorem paperAlpha_not_homJacobi :
    let e₁ : Fin 3 → ℝ := ![1, 0, 0]
    let e₂ : Fin 3 → ℝ := ![0, 1, 0]
    let e₃ : Fin 3 → ℝ := ![0, 0, 1]
    paperBracketLinear (paperAlphaMatrix.mulVec e₁) (paperBracketLinear e₂ e₃) +
      paperBracketLinear (paperAlphaMatrix.mulVec e₂) (paperBracketLinear e₃ e₁) +
      paperBracketLinear (paperAlphaMatrix.mulVec e₃) (paperBracketLinear e₁ e₂) ≠ 0 := by
  intro e₁ e₂ e₃ h
  have h1 := congr_fun h 1
  norm_num [e₁, e₂, e₃, paperAlphaMatrix, paperBracketLinear_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] at h1

end Papers.arxiv_2609_00215
end
end
