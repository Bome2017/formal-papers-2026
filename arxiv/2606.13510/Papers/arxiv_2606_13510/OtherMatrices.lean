module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Hong-Jun Ge, "Wang-Qiu-Hu
   switching and isomorphism", arXiv:2606.13510, https://arxiv.org/abs/2606.13510. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Papers.arxiv_2606_13510.Preliminaries

/-!
# Wang-Qiu-Hu Switching for Other Graph Matrices

Four-parameter generalized graph matrices $M_{\alpha,\beta,\gamma,\delta}(G)$ and spectral
invariance under Wang-Qiu-Hu (WQH) switching for generalized adjacency matrices, Laplacian
matrices, and signless Laplacian matrices under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_13510.genGraphMatrix`, `Papers.arxiv_2606_13510.genGraphMatrix_def`,
  `Papers.arxiv_2606_13510.genGraphMatrix_apply`,
  `Papers.arxiv_2606_13510.isSymm_genGraphMatrix`,
  `Papers.arxiv_2606_13510.genGraphMatrix_adjMatrix`,
  `Papers.arxiv_2606_13510.genGraphMatrix_compl_adjMatrix`,
  `Papers.arxiv_2606_13510.genGraphMatrix_lapMatrix`,
  `Papers.arxiv_2606_13510.genGraphMatrix_signlessLapMatrix`.
* `Papers.arxiv_2606_13510.IsWQHType.genGraphMatrix_zero_wqhSwitch`,
  `Papers.arxiv_2606_13510.IsWQHType.charpoly_genGraphMatrix_zero_wqhSwitch`,
  `Papers.arxiv_2606_13510.IsWQHType.areGeneralizedCospectral_wqhSwitch`.
* `Papers.arxiv_2606_13510.IsWQHType.genGraphMatrix_wqhSwitch_of_degMatrix`,
  `Papers.arxiv_2606_13510.IsWQHType.charpoly_genGraphMatrix_wqhSwitch_of_degMatrix`,
  `Papers.arxiv_2606_13510.IsWQHType.lapMatrix_wqhSwitch_of_degMatrix`,
  `Papers.arxiv_2606_13510.IsWQHType.charpoly_lapMatrix_wqhSwitch_of_degMatrix`,
  `Papers.arxiv_2606_13510.IsWQHType.signlessLapMatrix_wqhSwitch_of_degMatrix`,
  `Papers.arxiv_2606_13510.IsWQHType.charpoly_signlessLapMatrix_wqhSwitch_of_degMatrix`.
* `Papers.arxiv_2606_13510.wqhMatrix_comm_degMatrix_of_const_degree_on_S`,
  `Papers.arxiv_2606_13510.IsWQHType.degMatrix_wqhSwitch_eq_degMatrix_of_const_degree_on_S`,
  `Papers.arxiv_2606_13510.IsWQHType.degMatrix_wqhSwitch_conj_of_const_degree_on_S`,
  `Papers.arxiv_2606_13510.IsWQHType.charpoly_lapMatrix_wqhSwitch_of_const_degree_on_S`,
  `Papers.arxiv_2606_13510.IsWQHType.charpoly_signlessLapMatrix_wqhSwitch_of_const_degree_on_S`
  (together with their existential-degree `..._of_exists_degree_on_S` variants).

## Source correspondence

Section 5 of `arXiv:2606.13510`:
* Four-parameter matrix $M_{\alpha,\beta,\gamma,\delta}(G)$ (lines 1053–1060):
  `genGraphMatrix` and canonical matrix specializations.
* `\label{prp:wqh-other-matrices}` (a), (b), (c) (lines 1062–1134).

## Formalization Notes

None.
-/

public section
open scoped Matrix

namespace Papers.arxiv_2606_13510

section FourParameterMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The four-parameter graph matrix
$M_{\alpha,\beta,\gamma,\delta}(G) = \alpha A_G + \beta J + \gamma I + \delta D_G$
over `ℝ`. -/
def genGraphMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α β γ δ : ℝ) : Matrix V V ℝ :=
  α • G.adjMatrix ℝ + β • AssociationScheme.allOnes V ℝ + γ • (1 : Matrix V V ℝ) +
    δ • G.degMatrix ℝ

/-- Definitional expansion of `genGraphMatrix`. -/
lemma genGraphMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (α β γ δ : ℝ) :
    genGraphMatrix G α β γ δ =
      α • G.adjMatrix ℝ + β • AssociationScheme.allOnes V ℝ + γ • (1 : Matrix V V ℝ) +
        δ • G.degMatrix ℝ := by rfl

/-- Entrywise evaluation of `genGraphMatrix`. -/
@[simp] lemma genGraphMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β γ δ : ℝ) (u v : V) :
    genGraphMatrix G α β γ δ u v =
      (if G.Adj u v then α else 0) + β +
        (if u = v then γ + δ * (G.degree u : ℝ) else 0) := by
  rw [genGraphMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply,
    AssociationScheme.allOnes_apply, mul_one, SimpleGraph.degMatrix, Matrix.diagonal_apply]
  by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;>
    simp [Matrix.one_apply, huv, hadj] <;> ring

/-- Diagonal `(v, v)` entry of `genGraphMatrix G α β γ δ`. -/
lemma genGraphMatrix_apply_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β γ δ : ℝ) (v : V) :
    genGraphMatrix G α β γ δ v v = β + γ + δ * (G.degree v : ℝ) := by
  simp [add_assoc]

/-- Off-diagonal `(u, v)` entry (`u ≠ v`) of `genGraphMatrix G α β γ δ`. -/
lemma genGraphMatrix_apply_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β γ δ : ℝ) {u v : V} (huv : u ≠ v) :
    genGraphMatrix G α β γ δ u v = (if G.Adj u v then α else 0) + β := by
  simp [huv]

/-- Every four-parameter graph matrix `genGraphMatrix G α β γ δ` is symmetric. -/
lemma isSymm_genGraphMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α β γ δ : ℝ) :
    (genGraphMatrix G α β γ δ).IsSymm := by
  rw [Matrix.IsSymm, genGraphMatrix_def, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_smul, G.transpose_adjMatrix, AssociationScheme.transpose_allOnes,
    Matrix.transpose_one, (G.isSymm_degMatrix ℝ).eq]

/-- Specialization `(1, 0, 0, 0)` gives the adjacency matrix `G.adjMatrix ℝ`. -/
@[simp] lemma genGraphMatrix_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    genGraphMatrix G 1 0 0 0 = G.adjMatrix ℝ := by
  rw [genGraphMatrix_def]
  simp

/-- Specialization `(-1, 1, -1, 0)` gives the complement adjacency matrix `Gᶜ.adjMatrix ℝ`. -/
lemma genGraphMatrix_compl_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    genGraphMatrix G (-1) 1 (-1) 0 = Gᶜ.adjMatrix ℝ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v <;> simp [huv, hadj, SimpleGraph.compl_adj]

/-- Specialization `(-1, 0, 0, 1)` gives the Laplacian matrix `G.lapMatrix ℝ`. -/
@[simp] lemma genGraphMatrix_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    genGraphMatrix G (-1) 0 0 1 = G.lapMatrix ℝ := by
  rw [genGraphMatrix_def, SimpleGraph.lapMatrix]
  simp [sub_eq_add_neg, add_comm]

/-- Specialization `(1, 0, 0, 1)` gives the signless Laplacian matrix `G.signlessLapMatrix ℝ`. -/
@[simp] lemma genGraphMatrix_signlessLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    genGraphMatrix G 1 0 0 1 = G.signlessLapMatrix ℝ := by
  rw [genGraphMatrix_def, SimpleGraph.signlessLapMatrix_def]
  simp [add_comm]

end FourParameterMatrix

section WQHOtherMatrices

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma charpoly_wqhMatrix_conj {P : WQHPartition V} (hcard : P.C₁.card = P.C₂.card)
    (M : Matrix V V ℝ) :
    (wqhMatrix P * M * wqhMatrix P).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, wqhMatrix_mul_self hcard, one_mul]

private lemma degMatrix_apply (X : SimpleGraph V) [DecidableRel X.Adj] (u v : V) :
    X.degMatrix ℝ u v = if u = v then (X.degree u : ℝ) else 0 := by
  rw [SimpleGraph.degMatrix, Matrix.diagonal_apply]

private lemma degMatrix_mulVec_one (X : SimpleGraph V) [DecidableRel X.Adj] :
    X.degMatrix ℝ *ᵥ (1 : V → ℝ) = fun v ↦ (X.degree v : ℝ) := by
  ext v
  rw [SimpleGraph.degMatrix_mulVec_apply, Pi.one_apply, mul_one]

private lemma adjMatrix_mulVec_one (X : SimpleGraph V) [DecidableRel X.Adj] :
    X.adjMatrix ℝ *ᵥ (1 : V → ℝ) = X.degMatrix ℝ *ᵥ (1 : V → ℝ) := by
  ext v
  simp [SimpleGraph.adjMatrix_mulVec_apply, SimpleGraph.degMatrix_mulVec_apply,
    SimpleGraph.card_neighborFinset_eq_degree]

/-! ### Part (a): Generalized Adjacency Matrices ($\delta = 0$) -/

/-- WQH-switching conjugates every generalized adjacency matrix $M_{\alpha,\beta,\gamma,0}(G)$
by `wqhMatrix P`. -/
theorem IsWQHType.genGraphMatrix_zero_wqhSwitch
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (α β γ : ℝ) :
    genGraphMatrix (Papers.arxiv_2606_13510.wqhSwitch G P) α β γ 0 =
      wqhMatrix P * genGraphMatrix G α β γ 0 * wqhMatrix P := by
  rw [genGraphMatrix_def, genGraphMatrix_def]
  simp only [zero_smul, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  rw [← hG.adjMatrix_wqhSwitch, wqhMatrix_conj_allOnes hG.card_C₁_eq_card_C₂,
    Matrix.mul_one, wqhMatrix_mul_self hG.card_C₁_eq_card_C₂]

/-- WQH-switching preserves the characteristic polynomial of every generalized adjacency matrix
$M_{\alpha,\beta,\gamma,0}(G)$. -/
theorem IsWQHType.charpoly_genGraphMatrix_zero_wqhSwitch
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (α β γ : ℝ) :
    (genGraphMatrix (Papers.arxiv_2606_13510.wqhSwitch G P) α β γ 0).charpoly =
      (genGraphMatrix G α β γ 0).charpoly := by
  rw [hG.genGraphMatrix_zero_wqhSwitch α β γ]
  exact charpoly_wqhMatrix_conj hG.card_C₁_eq_card_C₂ _

/-- Every WQH-type graph `G` is generalized cospectral with its WQH-switched graph
`wqhSwitch G P`. -/
theorem IsWQHType.areGeneralizedCospectral_wqhSwitch
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) :
    G.AreGeneralizedCospectral (Papers.arxiv_2606_13510.wqhSwitch G P) := by
  rw [SimpleGraph.areGeneralizedCospectral_def]
  refine ⟨hG.areCospectral_wqhSwitch, ?_⟩
  rw [SimpleGraph.areCospectral_def, ← genGraphMatrix_compl_adjMatrix,
    ← genGraphMatrix_compl_adjMatrix]
  exact (hG.charpoly_genGraphMatrix_zero_wqhSwitch (-1) 1 (-1)).symm

/-! ### Part (b): Four-Parameter Matrices under Degree-Matrix Conjugation -/

/-- When WQH-switching conjugates the degree matrix via $D_{G'} = Q D_G Q$, it conjugates every
four-parameter graph matrix $M_{\alpha,\beta,\gamma,\delta}(G)$ by `wqhMatrix P`. -/
theorem IsWQHType.genGraphMatrix_wqhSwitch_of_degMatrix
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hDeg : (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ =
      wqhMatrix P * G.degMatrix ℝ * wqhMatrix P)
    (α β γ δ : ℝ) :
    genGraphMatrix (Papers.arxiv_2606_13510.wqhSwitch G P) α β γ δ =
      wqhMatrix P * genGraphMatrix G α β γ δ * wqhMatrix P := by
  rw [genGraphMatrix_def, genGraphMatrix_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  rw [← hG.adjMatrix_wqhSwitch, wqhMatrix_conj_allOnes hG.card_C₁_eq_card_C₂,
    Matrix.mul_one, wqhMatrix_mul_self hG.card_C₁_eq_card_C₂, ← hDeg]

/-- When $D_{G'} = Q D_G Q$, WQH-switching preserves the characteristic polynomial of
$M_{\alpha,\beta,\gamma,\delta}(G)$ for all real parameters $\alpha, \beta, \gamma, \delta$. -/
theorem IsWQHType.charpoly_genGraphMatrix_wqhSwitch_of_degMatrix
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hDeg : (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ =
      wqhMatrix P * G.degMatrix ℝ * wqhMatrix P)
    (α β γ δ : ℝ) :
    (genGraphMatrix (Papers.arxiv_2606_13510.wqhSwitch G P) α β γ δ).charpoly =
      (genGraphMatrix G α β γ δ).charpoly := by
  rw [hG.genGraphMatrix_wqhSwitch_of_degMatrix hDeg α β γ δ]
  exact charpoly_wqhMatrix_conj hG.card_C₁_eq_card_C₂ _

/-- When $D_{G'} = Q D_G Q$, WQH-switching conjugates the Laplacian matrix via
$L_{G'} = Q L_G Q$. -/
theorem IsWQHType.lapMatrix_wqhSwitch_of_degMatrix
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hDeg : (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ =
      wqhMatrix P * G.degMatrix ℝ * wqhMatrix P) :
    (Papers.arxiv_2606_13510.wqhSwitch G P).lapMatrix ℝ =
      wqhMatrix P * G.lapMatrix ℝ * wqhMatrix P := by
  rw [← genGraphMatrix_lapMatrix, ← genGraphMatrix_lapMatrix]
  exact hG.genGraphMatrix_wqhSwitch_of_degMatrix hDeg (-1) 0 0 1

/-- When $D_{G'} = Q D_G Q$, WQH-switching preserves the Laplacian characteristic polynomial. -/
theorem IsWQHType.charpoly_lapMatrix_wqhSwitch_of_degMatrix
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hDeg : (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ =
      wqhMatrix P * G.degMatrix ℝ * wqhMatrix P) :
    ((Papers.arxiv_2606_13510.wqhSwitch G P).lapMatrix ℝ).charpoly =
      (G.lapMatrix ℝ).charpoly := by
  rw [hG.lapMatrix_wqhSwitch_of_degMatrix hDeg]
  exact charpoly_wqhMatrix_conj hG.card_C₁_eq_card_C₂ _

/-- When $D_{G'} = Q D_G Q$, WQH-switching conjugates the signless Laplacian matrix via
$L_{G'}^+ = Q L_G^+ Q$. -/
theorem IsWQHType.signlessLapMatrix_wqhSwitch_of_degMatrix
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hDeg : (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ =
      wqhMatrix P * G.degMatrix ℝ * wqhMatrix P) :
    (Papers.arxiv_2606_13510.wqhSwitch G P).signlessLapMatrix ℝ =
      wqhMatrix P * G.signlessLapMatrix ℝ * wqhMatrix P := by
  rw [← genGraphMatrix_signlessLapMatrix, ← genGraphMatrix_signlessLapMatrix]
  exact hG.genGraphMatrix_wqhSwitch_of_degMatrix hDeg 1 0 0 1

/-- When $D_{G'} = Q D_G Q$, WQH-switching preserves the signless Laplacian characteristic
polynomial. -/
theorem IsWQHType.charpoly_signlessLapMatrix_wqhSwitch_of_degMatrix
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hDeg : (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ =
      wqhMatrix P * G.degMatrix ℝ * wqhMatrix P) :
    ((Papers.arxiv_2606_13510.wqhSwitch G P).signlessLapMatrix ℝ).charpoly =
      (G.signlessLapMatrix ℝ).charpoly := by
  rw [hG.signlessLapMatrix_wqhSwitch_of_degMatrix hDeg]
  exact charpoly_wqhMatrix_conj hG.card_C₁_eq_card_C₂ _

/-! ### Part (c): Constant Degree on $C_1 \cup C_2$ -/

/-- Pairwise constant degree on `P.S` is equivalent to existence of a common degree `d : ℕ` on
`P.S` (both hold vacuously when `P.S` is empty). -/
lemma const_degree_on_S_iff_exists (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : WQHPartition V) :
    (∀ u ∈ P.S, ∀ v ∈ P.S, G.degree u = G.degree v) ↔
      ∃ d : ℕ, ∀ u ∈ P.S, G.degree u = d := by
  constructor
  · intro hConst
    by_cases hS : P.S.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hS
      exact ⟨G.degree u₀, fun u hu ↦ hConst u hu u₀ hu₀⟩
    · refine ⟨0, fun u hu ↦ ?_⟩
      exact (hS ⟨u, hu⟩).elim
  · rintro ⟨d, hd⟩ u hu v hv
    exact (hd u hu).trans (hd v hv).symm

/-- If all vertices in $C_1 \cup C_2$ have the same degree in `G`, then `wqhMatrix P` commutes
with `G.degMatrix ℝ`. -/
theorem wqhMatrix_comm_degMatrix_of_const_degree_on_S
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hConst : ∀ u ∈ P.S, ∀ v ∈ P.S, G.degree u = G.degree v) :
    wqhMatrix P * G.degMatrix ℝ = G.degMatrix ℝ * wqhMatrix P := by
  ext u v
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ x : V, wqhMatrix P u x * G.degMatrix ℝ x v =
      wqhMatrix P u v * (G.degree v : ℝ) := by
    rw [Finset.sum_eq_single v]
    · simp [degMatrix_apply]
    · intro x _ hxv
      simp [degMatrix_apply, hxv]
    · intro hmem
      exact (hmem (Finset.mem_univ v)).elim
  have hR : ∑ x : V, G.degMatrix ℝ u x * wqhMatrix P x v =
      (G.degree u : ℝ) * wqhMatrix P u v := by
    rw [Finset.sum_eq_single u]
    · simp [degMatrix_apply]
    · intro x _ hxu
      simp [degMatrix_apply, hxu.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ u)).elim
  rw [hL, hR]
  by_cases huS : u ∈ P.S
  · by_cases hvS : v ∈ P.S
    · rw [hConst u huS v hvS, mul_comm]
    · have hvY : v ∈ P.Y := P.notMem_S_iff_mem_Y.mp hvS
      rw [wqhMatrix_apply_of_mem_Y_right P u hvY]
      split_ifs with huv
      · subst huv; ring
      · simp
  · have huY : u ∈ P.Y := P.notMem_S_iff_mem_Y.mp huS
    rw [wqhMatrix_apply_of_mem_Y_left P huY v]
    split_ifs with huv
    · subst huv; ring
    · simp

/-- Existential-degree variant of `wqhMatrix_comm_degMatrix_of_const_degree_on_S`. -/
theorem wqhMatrix_comm_degMatrix_of_exists_degree_on_S
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hConst : ∃ d : ℕ, ∀ u ∈ P.S, G.degree u = d) :
    wqhMatrix P * G.degMatrix ℝ = G.degMatrix ℝ * wqhMatrix P :=
  wqhMatrix_comm_degMatrix_of_const_degree_on_S ((const_degree_on_S_iff_exists G P).mpr hConst)

/-- If `G` is WQH-type and all vertices in $C_1 \cup C_2$ have the same degree in `G`, then
`wqhSwitch G P` has the same degree matrix as `G`. -/
theorem IsWQHType.degMatrix_wqhSwitch_eq_degMatrix_of_const_degree_on_S
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hConst : ∀ u ∈ P.S, ∀ v ∈ P.S, G.degree u = G.degree v) :
    (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ = G.degMatrix ℝ := by
  have hvec : (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ *ᵥ (1 : V → ℝ) =
      G.degMatrix ℝ *ᵥ (1 : V → ℝ) := by
    calc (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ *ᵥ (1 : V → ℝ)
        = (Papers.arxiv_2606_13510.wqhSwitch G P).adjMatrix ℝ *ᵥ (1 : V → ℝ) :=
            (adjMatrix_mulVec_one _).symm
      _ = (wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P) *ᵥ (1 : V → ℝ) := by
            rw [hG.adjMatrix_wqhSwitch]
      _ = (wqhMatrix P * (G.adjMatrix ℝ * wqhMatrix P)) *ᵥ (1 : V → ℝ) := by
            rw [Matrix.mul_assoc]
      _ = wqhMatrix P *ᵥ (G.adjMatrix ℝ *ᵥ (wqhMatrix P *ᵥ (1 : V → ℝ))) := by
            simp only [Matrix.mulVec_mulVec]
      _ = wqhMatrix P *ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) := by
            rw [wqhMatrix_mulVec_ones hG.card_C₁_eq_card_C₂]
      _ = wqhMatrix P *ᵥ (G.degMatrix ℝ *ᵥ (1 : V → ℝ)) := by
            rw [adjMatrix_mulVec_one G]
      _ = (wqhMatrix P * G.degMatrix ℝ) *ᵥ (1 : V → ℝ) := by
            rw [Matrix.mulVec_mulVec]
      _ = (G.degMatrix ℝ * wqhMatrix P) *ᵥ (1 : V → ℝ) := by
            rw [wqhMatrix_comm_degMatrix_of_const_degree_on_S hConst]
      _ = G.degMatrix ℝ *ᵥ (wqhMatrix P *ᵥ (1 : V → ℝ)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = G.degMatrix ℝ *ᵥ (1 : V → ℝ) := by
            rw [wqhMatrix_mulVec_ones hG.card_C₁_eq_card_C₂]
  ext u v
  rw [degMatrix_apply, degMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hu := congrFun hvec u
    rw [degMatrix_mulVec_one, degMatrix_mulVec_one] at hu
    simp [hu]
  · simp [huv]

/-- Existential-degree variant of
`IsWQHType.degMatrix_wqhSwitch_eq_degMatrix_of_const_degree_on_S`. -/
theorem IsWQHType.degMatrix_wqhSwitch_eq_degMatrix_of_exists_degree_on_S
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hConst : ∃ d : ℕ, ∀ u ∈ P.S, G.degree u = d) :
    (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ = G.degMatrix ℝ :=
  hG.degMatrix_wqhSwitch_eq_degMatrix_of_const_degree_on_S
    ((const_degree_on_S_iff_exists G P).mpr hConst)

/-- If `G` is WQH-type and all vertices in $C_1 \cup C_2$ have the same degree in `G`, then
$D_{G'} = Q D_G Q$. -/
theorem IsWQHType.degMatrix_wqhSwitch_conj_of_const_degree_on_S
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hConst : ∀ u ∈ P.S, ∀ v ∈ P.S, G.degree u = G.degree v) :
    (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ =
      wqhMatrix P * G.degMatrix ℝ * wqhMatrix P := by
  rw [hG.degMatrix_wqhSwitch_eq_degMatrix_of_const_degree_on_S hConst,
    wqhMatrix_comm_degMatrix_of_const_degree_on_S hConst,
    Matrix.mul_assoc, wqhMatrix_mul_self hG.card_C₁_eq_card_C₂, Matrix.mul_one]

/-- Existential-degree variant of `IsWQHType.degMatrix_wqhSwitch_conj_of_const_degree_on_S`. -/
theorem IsWQHType.degMatrix_wqhSwitch_conj_of_exists_degree_on_S
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hConst : ∃ d : ℕ, ∀ u ∈ P.S, G.degree u = d) :
    (Papers.arxiv_2606_13510.wqhSwitch G P).degMatrix ℝ =
      wqhMatrix P * G.degMatrix ℝ * wqhMatrix P :=
  hG.degMatrix_wqhSwitch_conj_of_const_degree_on_S
    ((const_degree_on_S_iff_exists G P).mpr hConst)

/-- If `G` is WQH-type and all vertices in $C_1 \cup C_2$ have the same degree in `G`, then
`wqhSwitch G P` and `G` have equal Laplacian characteristic polynomials. -/
theorem IsWQHType.charpoly_lapMatrix_wqhSwitch_of_const_degree_on_S
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hConst : ∀ u ∈ P.S, ∀ v ∈ P.S, G.degree u = G.degree v) :
    ((Papers.arxiv_2606_13510.wqhSwitch G P).lapMatrix ℝ).charpoly =
      (G.lapMatrix ℝ).charpoly :=
  hG.charpoly_lapMatrix_wqhSwitch_of_degMatrix
    (hG.degMatrix_wqhSwitch_conj_of_const_degree_on_S hConst)

/-- Existential-degree variant of
`IsWQHType.charpoly_lapMatrix_wqhSwitch_of_const_degree_on_S`. -/
theorem IsWQHType.charpoly_lapMatrix_wqhSwitch_of_exists_degree_on_S
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hConst : ∃ d : ℕ, ∀ u ∈ P.S, G.degree u = d) :
    ((Papers.arxiv_2606_13510.wqhSwitch G P).lapMatrix ℝ).charpoly =
      (G.lapMatrix ℝ).charpoly :=
  hG.charpoly_lapMatrix_wqhSwitch_of_const_degree_on_S
    ((const_degree_on_S_iff_exists G P).mpr hConst)

/-- If `G` is WQH-type and all vertices in $C_1 \cup C_2$ have the same degree in `G`, then
`wqhSwitch G P` and `G` have equal signless Laplacian characteristic polynomials. -/
theorem IsWQHType.charpoly_signlessLapMatrix_wqhSwitch_of_const_degree_on_S
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hConst : ∀ u ∈ P.S, ∀ v ∈ P.S, G.degree u = G.degree v) :
    ((Papers.arxiv_2606_13510.wqhSwitch G P).signlessLapMatrix ℝ).charpoly =
      (G.signlessLapMatrix ℝ).charpoly :=
  hG.charpoly_signlessLapMatrix_wqhSwitch_of_degMatrix
    (hG.degMatrix_wqhSwitch_conj_of_const_degree_on_S hConst)

/-- Existential-degree variant of
`IsWQHType.charpoly_signlessLapMatrix_wqhSwitch_of_const_degree_on_S`. -/
theorem IsWQHType.charpoly_signlessLapMatrix_wqhSwitch_of_exists_degree_on_S
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hConst : ∃ d : ℕ, ∀ u ∈ P.S, G.degree u = d) :
    ((Papers.arxiv_2606_13510.wqhSwitch G P).signlessLapMatrix ℝ).charpoly =
      (G.signlessLapMatrix ℝ).charpoly :=
  hG.charpoly_signlessLapMatrix_wqhSwitch_of_const_degree_on_S
    ((const_degree_on_S_iff_exists G P).mpr hConst)

end WQHOtherMatrices

section ConcreteWitness

/-- Non-degenerate 9-vertex `WQHPartition` on `Fin 9` with `|C₁| = |C₂| = 3`, `|D₁| = |D₂| = 1`,
and `|D₃| = 1`. -/
def exampleConstDegPartition : WQHPartition (Fin 9) where
  C₁ := {0, 1, 2}
  C₂ := {3, 4, 5}
  D₁ := {6}
  D₂ := {7}
  D₃ := {8}
  disj_C₁_C₂ := by decide
  disj_C₁_D₁ := by decide
  disj_C₁_D₂ := by decide
  disj_C₁_D₃ := by decide
  disj_C₂_D₁ := by decide
  disj_C₂_D₂ := by decide
  disj_C₂_D₃ := by decide
  disj_D₁_D₂ := by decide
  disj_D₁_D₃ := by decide
  disj_D₂_D₃ := by decide
  union_eq_univ := by decide

/-- Boolean adjacency test for `exampleConstDegWQHGraph` on `Fin 9`. -/
def exampleConstDegAdjBool (u v : Fin 9) : Bool :=
  (u != v) &&
    ((decide (u.val < 6) && decide (v.val < 6)) ||
      ((u == 6) && decide (v.val < 3)) || ((v == 6) && decide (u.val < 3)) ||
      ((u == 7) && decide (3 ≤ v.val) && decide (v.val < 6)) ||
      ((v == 7) && decide (3 ≤ u.val) && decide (u.val < 6)) ||
      ((u == 8) && decide (v.val < 6)) || ((v == 8) && decide (u.val < 6)))

/-- Non-degenerate 9-vertex simple graph on `Fin 9` satisfying `IsWQHType` on
`exampleConstDegPartition` with constant degree `7` on `exampleConstDegPartition.S`. -/
def exampleConstDegWQHGraph : SimpleGraph (Fin 9) where
  Adj u v := exampleConstDegAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Computable `DecidableRel` instance on `exampleConstDegWQHGraph`. -/
instance instDecidableRelExampleConstDegWQHGraphAdj :
    DecidableRel exampleConstDegWQHGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable (exampleConstDegAdjBool u v = true)

/-- `exampleConstDegWQHGraph` satisfies both `IsWQHType` and constant degree on `P.S`, witnessing
joint satisfiability of the hypotheses in all three parts above. -/
lemma isWQHType_exampleConstDegWQHGraph :
    IsWQHType exampleConstDegWQHGraph exampleConstDegPartition ∧
      ∀ u ∈ exampleConstDegPartition.S, ∀ v ∈ exampleConstDegPartition.S,
        exampleConstDegWQHGraph.degree u = exampleConstDegWQHGraph.degree v := by
  rw [isWQHType_def, WQHPartition.S_def]
  simp_rw [setDegree_eq_card_filter]
  decide

/-- Laplacian and signless Laplacian cospectrality on the 9-vertex witness
`exampleConstDegWQHGraph`. -/
lemma charpoly_lapMatrix_and_signless_exampleConstDegWQHGraph :
    ((wqhSwitch exampleConstDegWQHGraph exampleConstDegPartition).lapMatrix ℝ).charpoly =
        (exampleConstDegWQHGraph.lapMatrix ℝ).charpoly ∧
      ((wqhSwitch exampleConstDegWQHGraph exampleConstDegPartition).signlessLapMatrix ℝ).charpoly =
        (exampleConstDegWQHGraph.signlessLapMatrix ℝ).charpoly :=
  ⟨isWQHType_exampleConstDegWQHGraph.1.charpoly_lapMatrix_wqhSwitch_of_const_degree_on_S
      isWQHType_exampleConstDegWQHGraph.2,
    isWQHType_exampleConstDegWQHGraph.1.charpoly_signlessLapMatrix_wqhSwitch_of_const_degree_on_S
      isWQHType_exampleConstDegWQHGraph.2⟩

end ConcreteWitness

end Papers.arxiv_2606_13510
