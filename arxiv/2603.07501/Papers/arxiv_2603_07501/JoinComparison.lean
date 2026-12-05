module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Hu, Jiang Zhou, Changjiang Bu,
   "Spectral bounds for the independence number of graphs and even uniform hypergraphs",
   arXiv:2603.07501 (v1), https://arxiv.org/abs/2603.07501. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
import PaperLib.LinearAlgebra.Matrix.GroupInverse
/-!
# Spectral Ratio Bounds and Complete-Join Strict Comparison

Formalizes the three Hoffman-type spectral ratio bounds on the independence number and Lovász
$\vartheta$-number for finite simple graphs and their strict asymptotic separation on complete
joins $G_1 \vee G_2$ of regular graphs:

1. **General spectral ratio bounds** (`lovaszRatioBound`, `haemersRatioBound`,
   `laplacianRatioBound`) bounding `G.indepNum` and `G.lovaszTheta`.
2. **Closed-form join formulas** (`betaOne`, `betaTwo`, `betaThree`), exact difference
   `betaThree_sub_betaTwo`, radical-free `betaOne_lt_betaTwo_iff`, and `joinStrictThreshold`.
3. **Complete joins of regular graphs** (`SimpleGraph.join`): degrees, minimum degree, edge count,
   maximum Laplacian eigenvalue, extreme adjacency eigenvalues, and closed-form ratio evaluations.
4. **Strict comparison chains & witnesses** (`join_ratio_bounds_strict_chain`,
   `join_ratio_bounds_strict_chain_uniform`, `cycleGraph_six_join_top_fin_two_strict_chain`,
   `top_fin_two_join_top_fin_two_equal_bounds`): asymptotic chain $\alpha \le \vartheta \le \beta_1
   < \beta_2 < \beta_3$, witness `C₆ ∨ K₂` (`3 < 40 / 13 < 4`), and sharpness `K₂ ∨ K₂` (`1`).

## Main declarations

In `namespace Papers.arxiv_2603_07501`:
* `lovaszRatioBound`, `lovaszRatioBound_def`, `lovaszRatioBound_isEmpty`, `lovaszRatioBound_bot`,
  `lovaszRatioBound_top`, `lovaszRatioBound_congr`, `lovaszTheta_le_lovaszRatioBound`,
  `indepNum_and_lovaszTheta_le_lovaszRatioBound`
* `haemersRatioBound`, `haemersRatioBound_def`, `haemersRatioBound_isEmpty`,
  `haemersRatioBound_bot`, `haemersRatioBound_top`, `haemersRatioBound_congr`,
  `indepNum_le_haemersRatioBound`
* `laplacianRatioBound`, `laplacianRatioBound_def`, `laplacianRatioBound_isEmpty`,
  `laplacianRatioBound_bot`, `laplacianRatioBound_top`, `laplacianRatioBound_congr`,
  `indepNum_le_laplacianRatioBound`
* `betaOne`, `betaOne_def`, `betaTwo`, `betaTwo_def`, `betaThree`, `betaThree_def`,
  `betaThree_apply`, `betaThree_sub_betaTwo`, `betaTwo_lt_betaThree_of_lt`,
  `betaOne_lt_betaTwo_iff`, `joinStrictThreshold`, `one_le_joinStrictThreshold`,
  `betaOne_lt_betaTwo_and_lt_betaThree_of_le`, `exists_nat_betaOne_lt_betaTwo_lt_betaThree`
* `degree_join_inl`, `degree_join_inr`, `minDegree_join_of_regular`, `card_edgeFinset_join`,
  `two_mul_card_edgeFinset_join_of_regular`, `indepNum_join`, `lapEigenvalues₀_zero_le_card`,
  `lapEigenvalues₀_zero_join`, `adjEigenvalues₀_zero_join_of_regular`,
  `adjEigenvalues₀_last_join_of_regular`, `lovaszRatioBound_join_eq_betaOne`,
  `haemersRatioBound_join_eq_betaTwo`, `laplacianRatioBound_join_eq_betaThree`
* `join_ratio_bounds_strict_chain`, `join_ratio_bounds_strict_chain_uniform`,
  `cycleGraph_six_join_top_fin_two_strict_chain`, `top_fin_two_join_top_fin_two_equal_bounds`

## Source correspondence

Anchored to
`Unified_bounds_for_the_independence_number_of_graphs.tex`:

* Theorem 1.2 (`\label{thm1.2}`, lines 120–125): `haemersRatioBound`, `haemersRatioBound_def`,
  `indepNum_le_haemersRatioBound`.
* Theorem 1.3 (`\label{thm1.3}`, lines 127–132): `laplacianRatioBound`, `laplacianRatioBound_def`,
  `indepNum_le_laplacianRatioBound`.
* Theorem 4.4 (`\label{theta1}`, lines 380–391): `lovaszRatioBound`, `lovaszRatioBound_def`,
  `lovaszTheta_le_lovaszRatioBound`, `indepNum_and_lovaszTheta_le_lovaszRatioBound`.
* Example 4.5 and proof (lines 393–434): `betaOne`, `betaTwo`, `betaThree`,
  `betaThree_sub_betaTwo`, `betaTwo_lt_betaThree_of_lt`, `betaOne_lt_betaTwo_iff`,
  `degree_join_inl`, `degree_join_inr`, `minDegree_join_of_regular`, `card_edgeFinset_join`,
  `two_mul_card_edgeFinset_join_of_regular`, `lapEigenvalues₀_zero_join`,
  `adjEigenvalues₀_zero_join_of_regular`, `adjEigenvalues₀_last_join_of_regular`,
  `lovaszRatioBound_join_eq_betaOne`, `haemersRatioBound_join_eq_betaTwo`,
  `laplacianRatioBound_join_eq_betaThree`, `join_ratio_bounds_strict_chain`,
  `join_ratio_bounds_strict_chain_uniform`, `cycleGraph_six_join_top_fin_two_strict_chain`,
  `top_fin_two_join_top_fin_two_equal_bounds`.
-/
@[expose] public section
open scoped Finset Matrix
namespace Papers.arxiv_2603_07501

section SpectralHelpers

private lemma rayleigh_bounds_isHermitian {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ); let y : V → ℝ := Uᵀ *ᵥ x
  have hA_eq : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hA.spectral_theorem
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h1 : x ⬝ᵥ (A *ᵥ x) = ∑ i : V, hA.eigenvalues i * (y i * y i) := by
    conv_lhs => rw [hA_eq]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal, y]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : x ⬝ᵥ x = ∑ i : V, y i * y i := by
    calc x ⬝ᵥ x = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [hUU, Matrix.one_mulVec]
      _ = ∑ i : V, y i * y i := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
      (hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.is_lt _))) (mul_self_nonneg _),
    Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
      (hA.eigenvalues₀_antitone (Nat.zero_le _)) (mul_self_nonneg _)⟩

private lemma exists_unit_eigenvector_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : Fin (Fintype.card V)) :
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ A *ᵥ u = hA.eigenvalues₀ k • u := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨(hA.eigenvectorBasis (e k)).ofLp, ?_, ?_⟩
  · have hsq := congrArg (· ^ 2) (hA.eigenvectorBasis.norm_eq_one (e k))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq; simpa only [dotProduct, sq] using hsq
  · have h := hA.mulVec_eigenvectorBasis (e k)
    have heig : hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
      simp only [Matrix.IsHermitian.eigenvalues, e]; rw [Equiv.symm_apply_apply]
    rwa [heig] at h

private lemma eigenvalues₀_zero_eq_of_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) {μ : ℝ}
    (hub : ∀ z : V → ℝ, z ⬝ᵥ (A *ᵥ z) ≤ μ * (z ⬝ᵥ z))
    (hwit : ∃ v : V → ℝ, 0 < v ⬝ᵥ v ∧ A *ᵥ v = μ • v) :
    hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = μ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu1, heig⟩ := exists_unit_eigenvector_eigenvalues₀ hA ⟨0, Fintype.card_pos⟩
    have h := hub u; rw [heig, dotProduct_smul, smul_eq_mul, hu1, mul_one, mul_one] at h; exact h
  · obtain ⟨v, hv, heig⟩ := hwit; have h := (rayleigh_bounds_isHermitian hA v).2
    rw [heig, dotProduct_smul, smul_eq_mul] at h; exact le_of_mul_le_mul_right h hv

private lemma eigenvalues₀_last_eq_of_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) {μ : ℝ}
    (hlb : ∀ z : V → ℝ, μ * (z ⬝ᵥ z) ≤ z ⬝ᵥ (A *ᵥ z))
    (hwit : ∃ v : V → ℝ, 0 < v ⬝ᵥ v ∧ A *ᵥ v = μ • v) :
    hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = μ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv, heig⟩ := hwit; have h := (rayleigh_bounds_isHermitian hA v).1
    rw [heig, dotProduct_smul, smul_eq_mul] at h; exact le_of_mul_le_mul_right h hv
  · obtain ⟨u, hu1, heig⟩ := exists_unit_eigenvector_eigenvalues₀ hA
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have h := hlb u; rw [heig, dotProduct_smul, smul_eq_mul, hu1, mul_one, mul_one] at h; exact h

private lemma eigenvalues₀_last_lt_zero_of_trace_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (htr : A.trace = 0) (hAne : A ≠ 0) :
    hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
  have hsum : (∑ i : V, hA.eigenvalues i) = 0 := by
    simpa [htr] using hA.trace_eq_sum_eigenvalues.symm
  by_contra! hnn
  exact hAne (hA.eigenvalues_eq_zero_iff.mp (funext fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hnn.trans
      (hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.is_lt _)))).mp hsum i
      (Finset.mem_univ i)))

private lemma eigenvalues₀_congr_reindex {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (e : V ≃ W)
    (hre : Matrix.reindex e e A = B) (i : Fin (Fintype.card W)) :
    hA.eigenvalues₀ ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Fintype.card_congr e).symm⟩ =
      hB.eigenvalues₀ i := by
  have hcp : A.charpoly = B.charpoly := by rw [← hre, Matrix.charpoly_reindex]
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hcp]
  have hiV : i.val < Fintype.card V := Nat.lt_of_lt_of_eq i.isLt (Fintype.card_congr e).symm
  simpa only [List.getElem?_ofFn, hiV, i.isLt, ↓reduceDIte, Option.some.injEq] using
    congrArg (fun l : List ℝ ↦ l[i.val]?) hlist

private lemma sum_if_adj_const {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (c : ℝ) : (∑ v : V, if G.Adj u v then c else 0) = (G.degree u : ℝ) * c := by
  rw [G.degree_eq_sum_if_adj (R := ℝ) u, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ ↦ by by_cases h : G.Adj u v <;> simp [h]

end SpectralHelpers

/-! ### 1. General Graph Spectral Ratio Bounds -/

section RatioBoundDefs

/-- The Lovász–Hoffman spectral ratio bound $\beta_1(G)$ on a finite simple graph `G`:
$-\lambda_{\min} |V| (\overline{d} - \lambda_{\min}) / (\delta - \lambda_{\min})^2$ on nonempty
vertex types (and `0` when `V` is empty). -/
noncomputable def lovaszRatioBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if h : 0 < Fintype.card V then
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian;
    let lamMin := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩;
    let dbar := (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ);
    (-lamMin) * (Fintype.card V : ℝ) * (dbar - lamMin) / ((G.minDegree : ℝ) - lamMin) ^ 2
  else 0

/-- Definitional formula for `lovaszRatioBound` on a nonempty finite simple graph. -/
theorem lovaszRatioBound_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lovaszRatioBound G =
      let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian;
      let lamMin := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩;
      let dbar := (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ);
      (-lamMin) * (Fintype.card V : ℝ) * (dbar - lamMin) / ((G.minDegree : ℝ) - lamMin) ^ 2 := by
  simp only [lovaszRatioBound, Fintype.card_pos, ↓reduceDIte]

/-- Haemers's spectral ratio bound $\beta_2(G)$ on a finite simple graph `G`:
$|V| (-\lambda_{\max} \lambda_{\min}) / (\delta^2 - \lambda_{\max} \lambda_{\min})$ on nonempty
vertex types (and `0` when `V` is empty). -/
noncomputable def haemersRatioBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if h : 0 < Fintype.card V then
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian;
    let lamMax := hA.eigenvalues₀ ⟨0, h⟩;
    let lamMin := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩;
    (Fintype.card V : ℝ) * (-lamMax * lamMin) / ((G.minDegree : ℝ) ^ 2 - lamMax * lamMin)
  else 0

/-- Definitional formula for `haemersRatioBound` on a nonempty finite simple graph. -/
theorem haemersRatioBound_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    haemersRatioBound G =
      let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian;
      let lamMax := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩;
      let lamMin := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩;
      (Fintype.card V : ℝ) * (-lamMax * lamMin) /
        ((G.minDegree : ℝ) ^ 2 - lamMax * lamMin) := by
  simp only [haemersRatioBound, Fintype.card_pos, ↓reduceDIte]

/-- The Godsil–Newman Laplacian ratio bound $\beta_3(G)$ on a finite simple graph `G`:
$|V| (\mu_{\max} - \delta) / \mu_{\max}$ on nonempty vertex types (and `0` when `V` is empty). -/
noncomputable def laplacianRatioBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if h : 0 < Fintype.card V then
    let muMax := (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, h⟩;
    (Fintype.card V : ℝ) * (muMax - (G.minDegree : ℝ)) / muMax
  else 0

/-- Definitional formula for `laplacianRatioBound` on a nonempty finite simple graph. -/
theorem laplacianRatioBound_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacianRatioBound G =
      let muMax := (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩;
      (Fintype.card V : ℝ) * (muMax - (G.minDegree : ℝ)) / muMax := by
  simp only [laplacianRatioBound, Fintype.card_pos, ↓reduceDIte]

@[simp] theorem lovaszRatioBound_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : lovaszRatioBound G = 0 := by
  simp [lovaszRatioBound, Fintype.card_eq_zero]

@[simp] theorem haemersRatioBound_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : haemersRatioBound G = 0 := by
  simp [haemersRatioBound, Fintype.card_eq_zero]

@[simp] theorem laplacianRatioBound_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : laplacianRatioBound G = 0 := by
  simp [laplacianRatioBound, Fintype.card_eq_zero]

private lemma adjEigenvalues₀_iso_eq {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        (H.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∧
      (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        (H.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
          ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have heig0 := eigenvalues₀_congr_reindex (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    (H.isSymm_adjMatrix (α := ℝ)).isHermitian e.toEquiv (e.reindex_adjMatrix ℝ)
    ⟨0, Fintype.card_pos⟩
  have heigN := eigenvalues₀_congr_reindex (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    (H.isSymm_adjMatrix (α := ℝ)).isHermitian e.toEquiv (e.reindex_adjMatrix ℝ)
    ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hidxN : (⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card V)) = ⟨Fintype.card W - 1,
        Nat.lt_of_lt_of_eq (Nat.sub_lt Fintype.card_pos Nat.one_pos) hcard.symm⟩ := by
    ext; simp [hcard]
  exact ⟨heig0, hidxN.symm ▸ heigN⟩

/-- Graph isomorphism invariance of `lovaszRatioBound`. -/
theorem lovaszRatioBound_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    lovaszRatioBound G = lovaszRatioBound H := by
  by_cases hV : Nonempty V
  · have : Nonempty W := ⟨e (Classical.choice hV)⟩
    rw [lovaszRatioBound_def, lovaszRatioBound_def]; dsimp only
    rw [(adjEigenvalues₀_iso_eq e).2, e.card_edgeFinset_eq, e.minDegree_eq,
      Nat.cast_inj.mpr (Fintype.card_congr e.toEquiv)]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty W := ⟨fun w ↦ IsEmpty.false (e.symm w)⟩; simp

/-- Graph isomorphism invariance of `haemersRatioBound`. -/
theorem haemersRatioBound_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    haemersRatioBound G = haemersRatioBound H := by
  by_cases hV : Nonempty V
  · have : Nonempty W := ⟨e (Classical.choice hV)⟩
    obtain ⟨heig0, heigN⟩ := adjEigenvalues₀_iso_eq e
    rw [haemersRatioBound_def, haemersRatioBound_def]; dsimp only
    rw [heig0, heigN, e.minDegree_eq, Nat.cast_inj.mpr (Fintype.card_congr e.toEquiv)]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty W := ⟨fun w ↦ IsEmpty.false (e.symm w)⟩; simp

/-- Graph isomorphism invariance of `laplacianRatioBound`. -/
theorem laplacianRatioBound_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    laplacianRatioBound G = laplacianRatioBound H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  by_cases hV : Nonempty V
  · have : Nonempty W := ⟨e (Classical.choice hV)⟩
    have hre : Matrix.reindex e.toEquiv e.toEquiv (G.lapMatrix ℝ) = H.lapMatrix ℝ := by
      ext w₁ w₂
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.lapMatrix,
        Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
      change (if e.symm w₁ = e.symm w₂ then (G.degree (e.symm w₁) : ℝ) else 0) -
          (if G.Adj (e.symm w₁) (e.symm w₂) then 1 else 0) =
        (if w₁ = w₂ then (H.degree w₁ : ℝ) else 0) - (if H.Adj w₁ w₂ then 1 else 0)
      rw [if_congr e.symm.injective.eq_iff rfl rfl, e.symm.degree_eq w₁,
        if_congr e.symm.map_adj_iff rfl rfl]
    have heig0 := eigenvalues₀_congr_reindex (G.isHermitian_lapMatrix ℝ)
      (H.isHermitian_lapMatrix ℝ) e.toEquiv hre ⟨0, Fintype.card_pos⟩
    rw [laplacianRatioBound_def, laplacianRatioBound_def]; dsimp only
    rw [show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) =
      ⟨0, Nat.lt_of_lt_of_eq Fintype.card_pos hcard.symm⟩ from rfl, heig0, e.minDegree_eq,
      Nat.cast_inj.mpr hcard]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty W := ⟨fun w ↦ IsEmpty.false (e.symm w)⟩; simp

private lemma zero_matrix_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (h0 : A = 0) (i : Fin (Fintype.card V)) :
    hA.eigenvalues₀ i = 0 := by
  let heqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have h1 := congrFun (hA.eigenvalues_eq_zero_iff.mpr h0) (heqv i)
  simp only [Matrix.IsHermitian.eigenvalues, Pi.zero_apply] at h1
  simpa only [heqv, Equiv.symm_apply_apply] using h1

@[simp] theorem lovaszRatioBound_bot {V : Type*} [Fintype V] [DecidableEq V] :
    lovaszRatioBound (⊥ : SimpleGraph V) = 0 := by
  by_cases hV : Nonempty V
  · rw [lovaszRatioBound_def]; dsimp only
    rw [zero_matrix_eigenvalues₀ ((⊥ : SimpleGraph V).isSymm_adjMatrix (α := ℝ)).isHermitian
      SimpleGraph.adjMatrix_bot ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩]
    simp only [neg_zero, zero_mul, zero_div]
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp

@[simp] theorem haemersRatioBound_bot {V : Type*} [Fintype V] [DecidableEq V] :
    haemersRatioBound (⊥ : SimpleGraph V) = 0 := by
  by_cases hV : Nonempty V
  · rw [haemersRatioBound_def]; dsimp only
    rw [zero_matrix_eigenvalues₀ ((⊥ : SimpleGraph V).isSymm_adjMatrix (α := ℝ)).isHermitian
      SimpleGraph.adjMatrix_bot ⟨0, Fintype.card_pos⟩]
    simp only [neg_zero, zero_mul, mul_zero, zero_div]
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp

@[simp] theorem laplacianRatioBound_bot {V : Type*} [Fintype V] [DecidableEq V] :
    laplacianRatioBound (⊥ : SimpleGraph V) = 0 := by
  by_cases hV : Nonempty V
  · rw [laplacianRatioBound_def]; dsimp only
    rw [zero_matrix_eigenvalues₀ ((⊥ : SimpleGraph V).isHermitian_lapMatrix ℝ)
      (SimpleGraph.lapMatrix_bot ℝ) ⟨0, Fintype.card_pos⟩, div_zero]
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp

/-- On any nonempty finite simple graph `G` on `V`, the maximum Laplacian eigenvalue is bounded
above by `Fintype.card V`. -/
theorem lapEigenvalues₀_zero_le_card {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ Fintype.card V := by
  obtain ⟨y, hy1, heig⟩ := exists_unit_eigenvector_eigenvalues₀ (G.isHermitian_lapMatrix ℝ)
    ⟨0, Fintype.card_pos⟩
  have hymax : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) =
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [heig, dotProduct_smul, smul_eq_mul, hy1, mul_one]
  have hquad : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) =
      (∑ u : V, ∑ v : V, if G.Adj u v then (y u - y v) ^ 2 else 0) / 2 := by
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ y]
  have hle_all : (∑ u : V, ∑ v : V, if G.Adj u v then (y u - y v) ^ 2 else 0) ≤
      ∑ u : V, ∑ v : V, (y u - y v) ^ 2 :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
      by_cases h : G.Adj u v <;> simp [h, sq_nonneg]
  have hall : (∑ u : V, ∑ v : V, (y u - y v) ^ 2) =
      2 * (Fintype.card V : ℝ) * (y ⬝ᵥ y) - 2 * (∑ u : V, y u) ^ 2 := by
    simp_rw [show ∀ u v : V, (y u - y v) ^ 2 = y u ^ 2 - 2 * (y u * y v) + y v ^ 2 from
      fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ u : V, ∑ _v : V, y u ^ 2) = (Fintype.card V : ℝ) * (y ⬝ᵥ y) := by
      simp [dotProduct, sq, Finset.mul_sum]
    have hs2 : (∑ _u : V, ∑ v : V, y v ^ 2) = (Fintype.card V : ℝ) * (y ⬝ᵥ y) := by
      simp [dotProduct, sq]
    have hs3 : (∑ u : V, ∑ v : V, 2 * (y u * y v)) = 2 * (∑ u : V, y u) ^ 2 := by
      simp_rw [← Finset.mul_sum]; rw [sq, Finset.sum_mul]
    rw [hs1, hs2, hs3]; ring
  nlinarith [sq_nonneg (∑ u : V, y u)]

private lemma top_extreme_spectra {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] :
    let hA := ((⊤ : SimpleGraph V).isSymm_adjMatrix (α := ℝ)).isHermitian
    hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (Fintype.card V : ℝ) - 1 ∧
      hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -1 ∧
      ((⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        Fintype.card V ∧
      ((⊤ : SimpleGraph V).minDegree : ℝ) = (Fintype.card V : ℝ) - 1 := by
  intro hA; obtain ⟨u₀, v₀, huv⟩ := exists_pair_ne V
  have hAz : ∀ x : V → ℝ, x ⬝ᵥ ((⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ x) =
      (∑ w : V, x w) ^ 2 - x ⬝ᵥ x := fun x ↦ by
    have hmat : (⊤ : SimpleGraph V).adjMatrix ℝ =
        Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) (fun _ ↦ 1) - 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.vecMulVec_apply]
      · simp [hij, Matrix.vecMulVec_apply, Matrix.one_apply_ne]
    rw [hmat, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, one_mul, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let z : V → ℝ := Pi.single u₀ 1 - Pi.single v₀ 1
  have hzz : 0 < z ⬝ᵥ z := lt_of_lt_of_le (by simp [z, huv])
    (Finset.single_le_sum (fun w _ ↦ mul_self_nonneg (z w)) (Finset.mem_univ u₀))
  have hz_sum : (∑ w : V, z w) = 0 := by simp [z]
  have hnb : ∀ w : V, (⊤ : SimpleGraph V).neighborFinset w = Finset.univ.erase w := fun w ↦ by
    ext x; simp [ne_comm]
  have hsum_nb : ∀ w : V, (∑ x ∈ (⊤ : SimpleGraph V).neighborFinset w, z x) = -z w := fun w ↦ by
    rw [hnb w]; linarith [Finset.add_sum_erase Finset.univ z (Finset.mem_univ w), hz_sum]
  have hmax : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (Fintype.card V : ℝ) - 1 := by
    refine eigenvalues₀_zero_eq_of_rayleigh hA (fun x ↦ ?_) ⟨fun _ ↦ 1, ?_, ?_⟩
    · have hcs : (∑ w : V, x w) ^ 2 ≤ (Fintype.card V : ℝ) * (x ⬝ᵥ x) := by
        simpa [dotProduct, sq] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V ↦ (1 : ℝ)) x
      rw [hAz x]; linarith
    · simp only [dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact Nat.cast_pos.mpr Fintype.card_pos
    · ext w; rw [SimpleGraph.adjMatrix_mulVec_apply]
      simp [hnb w, Finset.card_erase_of_mem (Finset.mem_univ w), Nat.cast_sub Fintype.card_pos]
  have hmin : hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      -1 := by
    refine eigenvalues₀_last_eq_of_rayleigh hA
      (fun x ↦ by rw [hAz x]; nlinarith [sq_nonneg (∑ w : V, x w)]) ⟨z, hzz, ?_⟩
    ext w; rw [SimpleGraph.adjMatrix_mulVec_apply, hsum_nb w, Pi.smul_apply, smul_eq_mul]; ring
  have hlap : ((⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      Fintype.card V := by
    refine le_antisymm (lapEigenvalues₀_zero_le_card _) ?_
    have hz_lap : (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ z = (Fintype.card V : ℝ) • z := by
      ext w; rw [SimpleGraph.lapMatrix_mulVec_apply,
        (SimpleGraph.IsRegularOfDegree.top (V := V)).degree_eq w,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one, hsum_nb w, Pi.smul_apply, smul_eq_mul]; ring
    have hray := (rayleigh_bounds_isHermitian ((⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ) z).2
    rw [hz_lap, dotProduct_smul, smul_eq_mul] at hray
    exact le_of_mul_le_mul_right hray hzz
  exact ⟨hmax, hmin, hlap,
    by rw [SimpleGraph.minDegree_top, Nat.cast_sub Fintype.card_pos, Nat.cast_one]⟩

@[simp] theorem lovaszRatioBound_top {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] :
    lovaszRatioBound (⊤ : SimpleGraph V) = 1 := by
  obtain ⟨_, hmin, _, hminDeg⟩ := top_extreme_spectra (V := V)
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h2e : 2 * (#(⊤ : SimpleGraph V).edgeFinset : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hcast := congrArg (Nat.cast (R := ℝ))
      (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges.symm
    push_cast at hcast; rw [hcast]
    simp only [(SimpleGraph.IsRegularOfDegree.top (V := V)).degree_eq, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [lovaszRatioBound_def]; dsimp only
  rw [hmin, hminDeg, h2e, mul_div_cancel_left₀ _ hcard_pos.ne']; field_simp [hcard_pos.ne']; ring

@[simp] theorem haemersRatioBound_top {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] :
    haemersRatioBound (⊤ : SimpleGraph V) = 1 := by
  obtain ⟨hmax, hmin, _, hminDeg⟩ := top_extreme_spectra (V := V)
  have hgt1 : 1 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := V)
  have hden : (((Fintype.card V : ℝ) - 1) ^ 2 - ((Fintype.card V : ℝ) - 1) * (-1)) ≠ 0 := by
    nlinarith
  rw [haemersRatioBound_def]; dsimp only; rw [hmax, hmin, hminDeg]; field_simp [hden]; ring

@[simp] theorem laplacianRatioBound_top {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] :
    laplacianRatioBound (⊤ : SimpleGraph V) = 1 := by
  obtain ⟨_, _, hlap, hminDeg⟩ := top_extreme_spectra (V := V)
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [laplacianRatioBound_def]; dsimp only; rw [hlap, hminDeg]; field_simp [hcard_pos.ne']; ring

end RatioBoundDefs

section GeneralRatioBoundProofs

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- On any nonempty finite simple graph `G` with at least one edge (`0 < #G.edgeFinset`), the
Lovász $\vartheta$-number is bounded above by `lovaszRatioBound G`. -/
theorem lovaszTheta_le_lovaszRatioBound (hm : 0 < #G.edgeFinset) :
    G.lovaszTheta ≤ lovaszRatioBound G := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hm
  have hA_ne : G.adjMatrix ℝ ≠ 0 := by
    induction e using Sym2.ind with | _ u v =>
      intro hzero; have hentry := congrFun (congrFun hzero u) v
      simp only [SimpleGraph.adjMatrix_apply, Matrix.zero_apply, ite_eq_right_iff,
        one_ne_zero, imp_false] at hentry
      exact hentry (G.mem_edgeFinset.mp he)
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  set lamMin := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    with hlam_def
  have hlam_lt : lamMin < 0 :=
    eigenvalues₀_last_lt_zero_of_trace_zero hA (by simp [SimpleGraph.trace_adjMatrix]) hA_ne
  set M : Matrix V V ℝ := G.adjMatrix ℝ - lamMin • (1 : Matrix V V ℝ) with hM_def
  have hM_psd : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))) fun z ↦ ?_
    have hray := (rayleigh_bounds_isHermitian hA z).1; rw [← hlam_def] at hray
    simp only [hM_def, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith
  let ones : V → ℝ := fun _ ↦ 1
  set x : V → ℝ := M *ᵥ ones with hx_def
  have hx_eq : ∀ u : V, x u = (G.degree u : ℝ) - lamMin := fun u ↦ by
    simp [hx_def, hM_def, Matrix.sub_mulVec, Matrix.smul_mulVec, SimpleGraph.adjMatrix_mulVec_apply,
      ones]
  have hδ_pos : 0 < (G.minDegree : ℝ) - lamMin := by
    linarith [Nat.cast_nonneg (α := ℝ) G.minDegree]
  have hx_ge : ∀ u : V, (G.minDegree : ℝ) - lamMin ≤ x u := fun u ↦ by
    rw [hx_eq u]; linarith [show (G.minDegree : ℝ) ≤ G.degree u from
      Nat.cast_le.mpr (G.minDegree_le_degree u)]
  have hx0 : ∀ u : V, x u ≠ 0 := fun u ↦ (hδ_pos.trans_le (hx_ge u)).ne'
  set D : Matrix V V ℝ := Matrix.diagonal (fun u ↦ (x u)⁻¹) with hD_def
  set c : ℝ := x ⬝ᵥ (drazinInverse M *ᵥ x)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hc_eq : c =
      (Fintype.card V : ℝ) * ((2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ) - lamMin) := by
    have hc1 : c = ones ⬝ᵥ (M *ᵥ ones) :=
      hM_psd.dotProduct_drazinInverse_mulVec_of_mulVec_eq hx_def
    have h2e : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [hc1, ← hx_def]; change (∑ u : V, 1 * x u) = _
    simp_rw [one_mul, hx_eq, Finset.sum_sub_distrib, h2e, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hc_nn : 0 ≤ c := by
    rw [hc_eq]; exact mul_nonneg hn_pos.le
      (by linarith [show (0 : ℝ) ≤ (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ) by positivity])
  have hdom : (c • (D * M * D) - Matrix.of (fun _ _ : V ↦ (1 : ℝ))).PosSemidef :=
    hM_psd.smul_diagonal_inv_mul_sub_ones_of_mem_range ⟨ones, hx_def.symm⟩ hx0
  rw [lovaszRatioBound_def]
  change G.lovaszTheta ≤ (-lamMin) * (Fintype.card V : ℝ) *
    ((2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ) - lamMin) / ((G.minDegree : ℝ) - lamMin) ^ 2
  refine SimpleGraph.lovaszTheta_le_of_dual_certificate (M := c • (D * M * D)) ?_ ?_ hdom
  · intro u
    have hdiag : (c • (D * M * D)) u u = c * (-lamMin / (x u) ^ 2) := by
      simp only [hD_def, hM_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        mul_ite, mul_zero, Finset.sum_ite_eq', Matrix.sub_apply, SimpleGraph.adjMatrix_apply,
        SimpleGraph.irrefl, Matrix.one_apply_eq]; ring
    rw [hdiag]
    have hdiv_le : -lamMin / (x u) ^ 2 ≤ -lamMin / ((G.minDegree : ℝ) - lamMin) ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hδ_pos)
        (pow_le_pow_left₀ hδ_pos.le (hx_ge u) 2)
    calc c * (-lamMin / (x u) ^ 2)
      _ ≤ c * (-lamMin / ((G.minDegree : ℝ) - lamMin) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv_le hc_nn
      _ = (-lamMin) * (Fintype.card V : ℝ) *
            ((2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ) - lamMin) /
            ((G.minDegree : ℝ) - lamMin) ^ 2 := by rw [hc_eq]; ring
  · intro u v huv hna
    simp only [hD_def, hM_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_zero, Finset.sum_ite_eq', Matrix.sub_apply, SimpleGraph.adjMatrix_apply, hna,
      Matrix.one_apply_ne huv]; ring

/-- Sandwich and Lovász–Hoffman ratio bound: if `0 < #G.edgeFinset`, then
`(G.indepNum : ℝ) ≤ G.lovaszTheta ∧ G.lovaszTheta ≤ lovaszRatioBound G`. -/
theorem indepNum_and_lovaszTheta_le_lovaszRatioBound (hm : 0 < #G.edgeFinset) :
    (G.indepNum : ℝ) ≤ G.lovaszTheta ∧ G.lovaszTheta ≤ lovaszRatioBound G :=
  ⟨G.indepNum_le_lovaszTheta, lovaszTheta_le_lovaszRatioBound G hm⟩

/-- Haemers's spectral ratio bound: if `0 < G.minDegree`, then
`(G.indepNum : ℝ) ≤ haemersRatioBound G`. -/
theorem indepNum_le_haemersRatioBound (hδ : 0 < G.minDegree) :
    (G.indepNum : ℝ) ≤ haemersRatioBound G := by
  rw [haemersRatioBound_def]; exact (G.indepNum_le_haemers_bound hδ).2.2.2

/-- The Godsil–Newman Laplacian ratio bound: if the maximum Laplacian eigenvalue is strictly
positive, then `(G.indepNum : ℝ) ≤ laplacianRatioBound G`. -/
theorem indepNum_le_laplacianRatioBound
    (hμ : 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩) :
    (G.indepNum : ℝ) ≤ laplacianRatioBound G := by
  set muMax := (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  let n : ℝ := Fintype.card V; let k : ℝ := S.card
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : 0 < k := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsing : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
    have h1 : 1 ≤ S.card := by simpa [hS.card_eq] using hsing.card_le_indepNum
    exact Nat.cast_pos.mpr (by omega)
  let y : V → ℝ := fun u ↦ if u ∈ S then n - k else -k
  have hyy : y ⬝ᵥ y = n * k * (n - k) := by
    have hpt : ∀ u : V, y u * y u = (if u ∈ S then (n - k) ^ 2 - k ^ 2 else 0) + k ^ 2 := fun u ↦ by
      by_cases hu : u ∈ S
      · simp only [y, hu, ↓reduceIte]; ring
      · simp [y, hu, sq]
    change (∑ u : V, y u * y u) = n * k * (n - k)
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; dsimp [n, k]; ring
  have hyLy_ge : k * (G.minDegree : ℝ) * n ^ 2 ≤ y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
    have hquad : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) =
        (∑ u : V, ∑ v : V, if G.Adj u v then (y u - y v) ^ 2 else 0) / 2 := by
      rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ y]
    have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then
          (if u ∈ S then n ^ 2 else 0) + (if v ∈ S then n ^ 2 else 0) else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then (y u - y v) ^ 2 else 0 :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
        by_cases hadj : G.Adj u v
        · simp only [hadj, ↓reduceIte]
          by_cases hu : u ∈ S
          · have hv : v ∉ S := fun hvS ↦ hS.isIndepSet hu hvS (G.ne_of_adj hadj) hadj
            simp only [y, hu, hv, ↓reduceIte, add_zero]; exact le_of_eq (by ring)
          · by_cases hv : v ∈ S
            · simp only [y, hu, hv, ↓reduceIte, zero_add]; exact le_of_eq (by ring)
            · simp [y, hu, hv]
        · simp [hadj]
    have hsplit : ∀ u v : V,
        (if G.Adj u v then (if u ∈ S then n ^ 2 else 0) + (if v ∈ S then n ^ 2 else 0) else 0) =
          (if u ∈ S then if G.Adj u v then n ^ 2 else 0 else 0) +
            (if v ∈ S then if G.Adj u v then n ^ 2 else 0 else 0) := fun u v ↦ by
      by_cases hadj : G.Adj u v <;> by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
        simp [hadj, hu, hv]
    simp_rw [hsplit, Finset.sum_add_distrib] at h1
    have hsymm : (∑ u : V, ∑ v : V, if v ∈ S then if G.Adj u v then n ^ 2 else 0 else 0) =
        ∑ v : V, ∑ u : V, if v ∈ S then if G.Adj v u then n ^ 2 else 0 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by simp [G.adj_comm]
    have hleft : (∑ u : V, ∑ v : V, if u ∈ S then if G.Adj u v then n ^ 2 else 0 else 0) =
        (∑ u ∈ S, (G.degree u : ℝ)) * n ^ 2 := by
      have hinner : ∀ u : V, (∑ v : V, if u ∈ S then if G.Adj u v then n ^ 2 else 0 else 0) =
          if u ∈ S then (G.degree u : ℝ) * n ^ 2 else 0 := fun u ↦ by
        by_cases hu : u ∈ S <;> simp [hu, sum_if_adj_const]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul]
    have hdeg_ge : k * (G.minDegree : ℝ) ≤ ∑ u ∈ S, (G.degree u : ℝ) := by
      have hnat : S.card * G.minDegree ≤ ∑ u ∈ S, G.degree u := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun u _ ↦ G.minDegree_le_degree u
      dsimp [k]; exact_mod_cast hnat
    rw [hsymm, hleft] at h1; linarith [mul_le_mul_of_nonneg_right hdeg_ge (sq_nonneg n)]
  have hray := (rayleigh_bounds_isHermitian (G.isHermitian_lapMatrix ℝ) y).2; rw [hyy] at hray
  have hineq := hyLy_ge.trans hray
  rw [show k * (G.minDegree : ℝ) * n ^ 2 = (G.minDegree : ℝ) * n * (k * n) by ring,
    show muMax * (n * k * (n - k)) = (muMax * (n - k)) * (k * n) by ring] at hineq
  have hlin := le_of_mul_le_mul_right hineq (mul_pos hk_pos hn_pos)
  rw [laplacianRatioBound_def]
  change (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) * (muMax - (G.minDegree : ℝ)) / muMax
  rw [le_div_iff₀ hμ, show (G.indepNum : ℝ) = k by dsimp [k]; exact_mod_cast hS.card_eq.symm]
  dsimp [n] at hlin; linarith

end GeneralRatioBoundProofs

/-! ### 2. Closed-Form Expressions `betaOne`, `betaTwo`, `betaThree` and Strict Inequalities -/

section BetaClosedForms

/-- Closed-form radical expression $\beta_1(n_1, n_2, r_1, r_2)$ for the Lovász–Hoffman ratio
bound on the complete join $G_1 \vee G_2$ of regular graphs. -/
noncomputable def betaOne (n₁ n₂ r₁ r₂ : ℕ) : ℝ :=
  let lamMin : ℝ := ((r₁ : ℝ) + (r₂ : ℝ) -
    Real.sqrt (((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ))) / 2;
  let dbar : ℝ := ((n₁ : ℝ) * ((r₁ : ℝ) + (n₂ : ℝ)) + (n₂ : ℝ) * ((r₂ : ℝ) + (n₁ : ℝ))) /
    ((n₁ : ℝ) + (n₂ : ℝ));
  (-lamMin) * ((n₁ : ℝ) + (n₂ : ℝ)) * (dbar - lamMin) / (((r₁ : ℝ) + (n₂ : ℝ)) - lamMin) ^ 2

/-- Definitional expansion of `betaOne`. -/
theorem betaOne_def (n₁ n₂ r₁ r₂ : ℕ) :
    betaOne n₁ n₂ r₁ r₂ =
      let lamMin : ℝ := ((r₁ : ℝ) + (r₂ : ℝ) -
        Real.sqrt (((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ))) / 2;
      let dbar : ℝ := ((n₁ : ℝ) * ((r₁ : ℝ) + (n₂ : ℝ)) + (n₂ : ℝ) * ((r₂ : ℝ) + (n₁ : ℝ))) /
        ((n₁ : ℝ) + (n₂ : ℝ));
      (-lamMin) * ((n₁ : ℝ) + (n₂ : ℝ)) * (dbar - lamMin) /
        (((r₁ : ℝ) + (n₂ : ℝ)) - lamMin) ^ 2 := rfl

/-- Closed-form rational expression $\beta_2(n_1, n_2, r_1, r_2)$ for Haemers's ratio bound on
$G_1 \vee G_2$: $(n_1 + n_2)(n_1 n_2 - r_1 r_2) / ((r_1 + n_2)^2 + n_1 n_2 - r_1 r_2)$. -/
noncomputable def betaTwo (n₁ n₂ r₁ r₂ : ℕ) : ℝ :=
  (((n₁ : ℝ) + (n₂ : ℝ)) * ((n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ))) /
    (((r₁ : ℝ) + (n₂ : ℝ)) ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ))

/-- Definitional expansion of `betaTwo`. -/
theorem betaTwo_def (n₁ n₂ r₁ r₂ : ℕ) :
    betaTwo n₁ n₂ r₁ r₂ =
      (((n₁ : ℝ) + (n₂ : ℝ)) * ((n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ))) /
        (((r₁ : ℝ) + (n₂ : ℝ)) ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ)) := rfl

/-- Closed-form expression $\beta_3(n_1, n_2, r_1, r_2) = n_1 - r_1$ for the Godsil–Newman
Laplacian ratio bound on $G_1 \vee G_2$. -/
noncomputable def betaThree : ℕ → ℕ → ℕ → ℕ → ℝ := fun n₁ _ r₁ _ ↦ (n₁ : ℝ) - (r₁ : ℝ)

/-- Definitional expansion of `betaThree`. -/
theorem betaThree_def : betaThree = fun n₁ _ r₁ _ : ℕ ↦ (n₁ : ℝ) - (r₁ : ℝ) := rfl

@[simp, grind =]
theorem betaThree_apply (n₁ n₂ r₁ r₂ : ℕ) : betaThree n₁ n₂ r₁ r₂ = (n₁ : ℝ) - (r₁ : ℝ) := rfl

/-- Exact algebraic factorization of $\beta_3 - \beta_2$ whenever the denominator of $\beta_2$ is
nonzero. -/
theorem betaThree_sub_betaTwo {n₁ n₂ r₁ r₂ : ℕ}
    (hden : ((r₁ : ℝ) + (n₂ : ℝ)) ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ) ≠ 0) :
    betaThree n₁ n₂ r₁ r₂ - betaTwo n₁ n₂ r₁ r₂ =
      ((r₁ : ℝ) + (n₂ : ℝ)) * (r₁ : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ) - (r₁ : ℝ) + (r₂ : ℝ)) /
        (((r₁ : ℝ) + (n₂ : ℝ)) ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ)) := by
  rw [betaThree_apply, betaTwo_def]; field_simp [hden]; ring

/-- Strict inequality `betaTwo n₁ n₂ r₁ r₂ < betaThree n₁ n₂ r₁ r₂` whenever `0 < r₁`,
`r₁ * r₂ < n₁ * n₂`, and `n₂ + r₁ < n₁ + r₂`. -/
theorem betaTwo_lt_betaThree_of_lt {n₁ n₂ r₁ r₂ : ℕ} (hr₁ : 0 < r₁)
    (hprod : r₁ * r₂ < n₁ * n₂) (hgap : n₂ + r₁ < n₁ + r₂) :
    betaTwo n₁ n₂ r₁ r₂ < betaThree n₁ n₂ r₁ r₂ := by
  have hr₁_r : (0 : ℝ) < r₁ := Nat.cast_pos.mpr hr₁
  have hprod_r : (r₁ : ℝ) * (r₂ : ℝ) < (n₁ : ℝ) * (n₂ : ℝ) := by exact_mod_cast hprod
  have hgap_r : (n₂ : ℝ) + (r₁ : ℝ) < (n₁ : ℝ) + (r₂ : ℝ) := by exact_mod_cast hgap
  have hden_pos : 0 < ((r₁ : ℝ) + (n₂ : ℝ)) ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ) := by
    nlinarith [sq_nonneg ((r₁ : ℝ) + (n₂ : ℝ))]
  have hpos : 0 < betaThree n₁ n₂ r₁ r₂ - betaTwo n₁ n₂ r₁ r₂ := by
    rw [betaThree_sub_betaTwo hden_pos.ne']
    exact div_pos (mul_pos (mul_pos (by positivity) hr₁_r) (by linarith)) hden_pos
  linarith

/-- Radical-free rational equivalence for `betaOne n₁ n₂ r₁ r₂ < betaTwo n₁ n₂ r₁ r₂` when
`r₁ * r₂ < n₁ * n₂`. -/
theorem betaOne_lt_betaTwo_iff {n₁ n₂ r₁ r₂ : ℕ} (hprod : r₁ * r₂ < n₁ * n₂) :
    betaOne n₁ n₂ r₁ r₂ < betaTwo n₁ n₂ r₁ r₂ ↔
      (((n₁ : ℝ) * ((r₁ : ℝ) + (n₂ : ℝ)) + (n₂ : ℝ) * ((r₂ : ℝ) + (n₁ : ℝ))) /
          ((n₁ : ℝ) + (n₂ : ℝ))) <
        (((r₁ : ℝ) + (n₂ : ℝ)) * (((r₁ : ℝ) + (r₂ : ℝ)) * ((r₁ : ℝ) + (n₂ : ℝ)) +
            2 * (n₁ : ℝ) * (n₂ : ℝ) - 2 * (r₁ : ℝ) * (r₂ : ℝ))) /
          (((r₁ : ℝ) + (n₂ : ℝ)) ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ)) := by
  have hn₁_pos : 0 < n₁ := by by_contra! h0; have := Nat.le_zero.mp h0; subst this; omega
  have hn₂_pos : 0 < n₂ := by by_contra! h0; have := Nat.le_zero.mp h0; subst this; omega
  have hprod_r : (r₁ : ℝ) * (r₂ : ℝ) < (n₁ : ℝ) * (n₂ : ℝ) := by exact_mod_cast hprod
  set disc : ℝ := Real.sqrt (((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ))
  set lamMax : ℝ := ((r₁ : ℝ) + (r₂ : ℝ) + disc) / 2
  set lamMin : ℝ := ((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2
  set δ : ℝ := (r₁ : ℝ) + (n₂ : ℝ)
  set dbar : ℝ := ((n₁ : ℝ) * δ + (n₂ : ℝ) * ((r₂ : ℝ) + (n₁ : ℝ))) / ((n₁ : ℝ) + (n₂ : ℝ))
  have hdisc_sq : disc ^ 2 = ((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hsum_lam : lamMax + lamMin = (r₁ : ℝ) + (r₂ : ℝ) := by
    change ((r₁ : ℝ) + (r₂ : ℝ) + disc) / 2 + ((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2 = _; ring
  have hprod_lam : lamMax * lamMin = (r₁ : ℝ) * (r₂ : ℝ) - (n₁ : ℝ) * (n₂ : ℝ) := by
    change (((r₁ : ℝ) + (r₂ : ℝ) + disc) / 2) * (((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2) = _
    nlinarith [hdisc_sq]
  have hdisc_gt : (r₁ : ℝ) + (r₂ : ℝ) < disc := by
    rw [← sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _), hdisc_sq]; nlinarith
  have hlamMin_lt : lamMin < 0 := by change ((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2 < 0; linarith
  have hn_pos : 0 < (n₁ : ℝ) + (n₂ : ℝ) :=
    add_pos (Nat.cast_pos.mpr hn₁_pos) (Nat.cast_pos.mpr hn₂_pos)
  have hsq_pos : 0 < (δ - lamMin) ^ 2 :=
    sq_pos_of_pos (by linarith [show (0 : ℝ) ≤ δ by positivity])
  have hden2_pos : 0 < δ ^ 2 - lamMax * lamMin := by rw [hprod_lam]; nlinarith [sq_nonneg δ]
  have hb1 : betaOne n₁ n₂ r₁ r₂ =
      (-lamMin * ((n₁ : ℝ) + (n₂ : ℝ))) * ((dbar - lamMin) / (δ - lamMin) ^ 2) := by
    change (-lamMin) * ((n₁ : ℝ) + (n₂ : ℝ)) * (dbar - lamMin) / (δ - lamMin) ^ 2 = _; ring
  have hb2 : betaTwo n₁ n₂ r₁ r₂ =
      (-lamMin * ((n₁ : ℝ) + (n₂ : ℝ))) * (lamMax / (δ ^ 2 - lamMax * lamMin)) := by
    rw [betaTwo_def,
      show (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ) = -lamMax * lamMin by linarith,
      show ((r₁ : ℝ) + (n₂ : ℝ)) ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ) =
        δ ^ 2 - lamMax * lamMin by change δ ^ 2 + _ - _ = _; linarith]; ring
  have hfac_pos : 0 < -lamMin * ((n₁ : ℝ) + (n₂ : ℝ)) := mul_pos (by linarith) hn_pos
  have hmul_iff : ∀ u v : ℝ,
      (-lamMin * ((n₁ : ℝ) + (n₂ : ℝ))) * u < (-lamMin * ((n₁ : ℝ) + (n₂ : ℝ))) * v ↔ u < v :=
    fun u v ↦ ⟨fun h ↦ lt_of_mul_lt_mul_left h hfac_pos.le,
      fun h ↦ mul_lt_mul_of_pos_left h hfac_pos⟩
  rw [hb1, hb2, hmul_iff, div_lt_div_iff₀ hsq_pos hden2_pos]
  have hpoly : (dbar - lamMin) * (δ ^ 2 - lamMax * lamMin) - lamMax * (δ - lamMin) ^ 2 =
      dbar * (δ ^ 2 - lamMax * lamMin) - δ * ((lamMax + lamMin) * δ - 2 * (lamMax * lamMin)) := by
    ring
  have hrhs_eq : δ * ((lamMax + lamMin) * δ - 2 * (lamMax * lamMin)) =
      δ * (((r₁ : ℝ) + (r₂ : ℝ)) * δ + 2 * (n₁ : ℝ) * (n₂ : ℝ) - 2 * (r₁ : ℝ) * (r₂ : ℝ)) := by
    rw [hsum_lam, hprod_lam]; ring
  have hden_eq : δ ^ 2 - lamMax * lamMin =
      δ ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ) := by rw [hprod_lam]; ring
  change (dbar - lamMin) * (δ ^ 2 - lamMax * lamMin) < lamMax * (δ - lamMin) ^ 2 ↔
    dbar < (δ * (((r₁ : ℝ) + (r₂ : ℝ)) * δ + 2 * (n₁ : ℝ) * (n₂ : ℝ) -
      2 * (r₁ : ℝ) * (r₂ : ℝ))) / (δ ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ))
  rw [← hden_eq, ← hrhs_eq, lt_div_iff₀ hden2_pos]
  constructor <;> intro h <;> linarith [hpoly]

/-- Explicit threshold above which `betaOne n₁ n₂ r₁ r₂ < betaTwo n₁ n₂ r₁ r₂` and
`betaTwo n₁ n₂ r₁ r₂ < betaThree n₁ n₂ r₁ r₂` hold simultaneously whenever `0 < r₁` and
`0 < n₂`. -/
def joinStrictThreshold (r₁ r₂ n₂ : ℕ) : ℕ :=
  2 * (r₁ + r₂) ^ 2 + r₁ * r₂ + n₂ + r₁ + r₂ +
    ((r₁ + n₂ + n₂) * (r₁ + n₂) ^ 2 + n₂ ^ 2 * r₂ + 2 * (r₁ + n₂) * r₁ * r₂ +
      n₂ * r₂ * (r₁ + n₂) ^ 2 + 2 * n₂ * (r₁ + n₂) * r₁ * r₂) + 2

/-- Positivity bound `1 ≤ joinStrictThreshold r₁ r₂ n₂`. -/
theorem one_le_joinStrictThreshold (r₁ r₂ n₂ : ℕ) : 1 ≤ joinStrictThreshold r₁ r₂ n₂ :=
  Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)

private lemma joinStrictThreshold_le_facts {n₁ n₂ r₁ r₂ : ℕ}
    (hn₁ : joinStrictThreshold r₁ r₂ n₂ ≤ n₁) :
    r₁ + n₂ ≤ r₂ + n₁ ∧ n₂ + r₁ < n₁ + r₂ ∧ r₁ * r₂ < n₁ ∧ 2 * (r₁ + r₂) ^ 2 ≤ n₁ ∧
      ((r₁ + n₂ + n₂) * (r₁ + n₂) ^ 2 + n₂ ^ 2 * r₂ + 2 * (r₁ + n₂) * r₁ * r₂ +
        n₂ * r₂ * (r₁ + n₂) ^ 2 + 2 * n₂ * (r₁ + n₂) * r₁ * r₂) + 2 ≤ n₁ := by
  unfold joinStrictThreshold at hn₁
  generalize (r₁ + n₂ + n₂) * (r₁ + n₂) ^ 2 + n₂ ^ 2 * r₂ + 2 * (r₁ + n₂) * r₁ * r₂ +
    n₂ * r₂ * (r₁ + n₂) ^ 2 + 2 * n₂ * (r₁ + n₂) * r₁ * r₂ = K at hn₁ ⊢
  generalize 2 * (r₁ + r₂) ^ 2 = Q at hn₁ ⊢; generalize r₁ * r₂ = P at hn₁ ⊢; omega

/-- For any `n₁ ≥ joinStrictThreshold r₁ r₂ n₂` with `0 < r₁` and `0 < n₂`, the closed-form
expressions satisfy `betaOne n₁ n₂ r₁ r₂ < betaTwo n₁ n₂ r₁ r₂` and
`betaTwo n₁ n₂ r₁ r₂ < betaThree n₁ n₂ r₁ r₂`. -/
theorem betaOne_lt_betaTwo_and_lt_betaThree_of_le {n₁ n₂ r₁ r₂ : ℕ}
    (hr₁ : 0 < r₁) (hn₂ : 0 < n₂) (hn₁ : joinStrictThreshold r₁ r₂ n₂ ≤ n₁) :
    betaOne n₁ n₂ r₁ r₂ < betaTwo n₁ n₂ r₁ r₂ ∧
      betaTwo n₁ n₂ r₁ r₂ < betaThree n₁ n₂ r₁ r₂ := by
  obtain ⟨_, hgap, hprod1, _, hCnat⟩ := joinStrictThreshold_le_facts hn₁
  have hn₁_gt_prod : r₁ * r₂ < n₁ * n₂ := lt_of_lt_of_le hprod1 (Nat.le_mul_of_pos_right n₁ hn₂)
  refine ⟨?_, betaTwo_lt_betaThree_of_lt hr₁ hn₁_gt_prod hgap⟩
  rw [betaOne_lt_betaTwo_iff hn₁_gt_prod]
  let δ : ℝ := (r₁ : ℝ) + (n₂ : ℝ)
  have hr₁_r : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  have hn₂_r : (1 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
  have hprod_r : (r₁ : ℝ) * (r₂ : ℝ) < (n₁ : ℝ) * (n₂ : ℝ) := by exact_mod_cast hn₁_gt_prod
  have hsum_pos : 0 < (n₁ : ℝ) + (n₂ : ℝ) := by positivity
  have hden_pos : 0 < δ ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ) := by
    nlinarith [sq_nonneg δ]
  change ((n₁ : ℝ) * δ + (n₂ : ℝ) * ((r₂ : ℝ) + (n₁ : ℝ))) / ((n₁ : ℝ) + (n₂ : ℝ)) <
    (δ * (((r₁ : ℝ) + (r₂ : ℝ)) * δ + 2 * (n₁ : ℝ) * (n₂ : ℝ) - 2 * (r₁ : ℝ) * (r₂ : ℝ))) /
      (δ ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ))
  rw [div_lt_div_iff₀ hsum_pos hden_pos]
  let C₁ : ℝ := (δ + (n₂ : ℝ)) * δ ^ 2 + (n₂ : ℝ) ^ 2 * (r₂ : ℝ) + 2 * δ * (r₁ : ℝ) * (r₂ : ℝ)
  let C₀ : ℝ := (n₂ : ℝ) * (r₂ : ℝ) * δ ^ 2 + 2 * (n₂ : ℝ) * δ * (r₁ : ℝ) * (r₂ : ℝ)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hn₁_ge_C : C₁ + C₀ + 2 ≤ (n₁ : ℝ) := by
    have hcast := Nat.cast_le (α := ℝ).mpr hCnat; push_cast at hcast; dsimp [C₁, C₀, δ]; linarith
  have hrem : 0 ≤ (((n₁ : ℝ) + (n₂ : ℝ)) * (δ * (((r₁ : ℝ) + (r₂ : ℝ)) * δ +
        2 * (n₁ : ℝ) * (n₂ : ℝ) - 2 * (r₁ : ℝ) * (r₂ : ℝ))) -
      ((n₁ : ℝ) * δ + (n₂ : ℝ) * ((r₂ : ℝ) + (n₁ : ℝ))) *
        (δ ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ))) -
      ((r₁ : ℝ) * (n₂ : ℝ) * (n₁ : ℝ) ^ 2 - C₁ * (n₁ : ℝ) - C₀) := by
    rw [show (((n₁ : ℝ) + (n₂ : ℝ)) * (δ * (((r₁ : ℝ) + (r₂ : ℝ)) * δ +
          2 * (n₁ : ℝ) * (n₂ : ℝ) - 2 * (r₁ : ℝ) * (r₂ : ℝ))) -
        ((n₁ : ℝ) * δ + (n₂ : ℝ) * ((r₂ : ℝ) + (n₁ : ℝ))) *
          (δ ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ))) -
        ((r₁ : ℝ) * (n₂ : ℝ) * (n₁ : ℝ) ^ 2 - C₁ * (n₁ : ℝ) - C₀) =
      (δ ^ 2 * ((r₁ : ℝ) + (r₂ : ℝ)) + 2 * (n₂ : ℝ) ^ 2 * δ +
          (δ + (n₂ : ℝ)) * (r₁ : ℝ) * (r₂ : ℝ)) * (n₁ : ℝ) +
        (n₂ : ℝ) * δ ^ 2 * ((r₁ : ℝ) + (r₂ : ℝ)) + (n₂ : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) ^ 2 by
      dsimp [C₁, C₀, δ]; ring]
    positivity
  have hlead : 1 ≤ (r₁ : ℝ) * (n₂ : ℝ) := by nlinarith
  have hsq : (C₁ + C₀ + 2) * (n₁ : ℝ) ≤ (n₁ : ℝ) ^ 2 := by nlinarith
  have hmul : (n₁ : ℝ) ^ 2 ≤ (r₁ : ℝ) * (n₂ : ℝ) * (n₁ : ℝ) ^ 2 := by nlinarith [sq_nonneg (n₁ : ℝ)]
  nlinarith

/-- Existence of a threshold `N₁ ≥ 1` above which `betaOne n₁ n₂ r₁ r₂ < betaTwo n₁ n₂ r₁ r₂` and
`betaTwo n₁ n₂ r₁ r₂ < betaThree n₁ n₂ r₁ r₂` hold for all `n₁ ≥ N₁`. -/
theorem exists_nat_betaOne_lt_betaTwo_lt_betaThree {r₁ r₂ n₂ : ℕ} (hr₁ : 0 < r₁) (hn₂ : 0 < n₂) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ ⦃n₁ : ℕ⦄, N₁ ≤ n₁ →
      betaOne n₁ n₂ r₁ r₂ < betaTwo n₁ n₂ r₁ r₂ ∧ betaTwo n₁ n₂ r₁ r₂ < betaThree n₁ n₂ r₁ r₂ :=
  ⟨joinStrictThreshold r₁ r₂ n₂, one_le_joinStrictThreshold r₁ r₂ n₂,
    fun _ hn₁ ↦ betaOne_lt_betaTwo_and_lt_betaThree_of_le hr₁ hn₂ hn₁⟩

end BetaClosedForms

/-! ### 3. Combinatorial Invariants and Exact Spectra of Complete Graph Joins -/

section JoinIndepNum

/-- Independence number of a complete join of finite simple graphs:
`(G₁.join G₂).indepNum = max G₁.indepNum G₂.indepNum`. -/
theorem indepNum_join {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁.join G₂).indepNum = max G₁.indepNum G₂.indepNum := by
  classical
  have := Fintype.ofFinite V₁; have := Fintype.ofFinite V₂
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨S, hS⟩ := (G₁.join G₂).exists_isNIndepSet_indepNum
    by_cases hleft : ∃ u : V₁, Sum.inl u ∈ S
    · obtain ⟨u₀, hu₀⟩ := hleft
      have hno_right : ∀ w : V₂, Sum.inr w ∉ S := fun w hw ↦
        hS.isIndepSet hu₀ hw (by simp) (by simp)
      let S₁ : Finset V₁ := S.preimage Sum.inl Sum.inl_injective.injOn
      have hS₁ : G₁.IsIndepSet (S₁ : Set V₁) := fun u hu v hv huv hadj ↦
        hS.isIndepSet (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)
          (Sum.inl_injective.ne huv) hadj
      have himg : S₁.image Sum.inl = S := by ext (u | w) <;> simp [S₁, hno_right]
      rw [← hS.card_eq, ← himg, Finset.card_image_of_injective _ Sum.inl_injective]
      exact hS₁.card_le_indepNum.trans (le_max_left _ _)
    · push Not at hleft
      let S₂ : Finset V₂ := S.preimage Sum.inr Sum.inr_injective.injOn
      have hS₂ : G₂.IsIndepSet (S₂ : Set V₂) := fun u hu v hv huv hadj ↦
        hS.isIndepSet (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)
          (Sum.inr_injective.ne huv) hadj
      have himg : S₂.image Sum.inr = S := by ext (u | w) <;> simp [S₂, hleft]
      rw [← hS.card_eq, ← himg, Finset.card_image_of_injective _ Sum.inr_injective]
      exact hS₂.card_le_indepNum.trans (le_max_right _ _)
  · obtain ⟨S₁, hS₁⟩ := G₁.exists_isNIndepSet_indepNum
    have hT₁ : (G₁.join G₂).IsIndepSet ((S₁.image Sum.inl : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂)) := by
      intro x hx y hy hxy; rw [Finset.mem_coe, Finset.mem_image] at hx hy
      rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
      exact hS₁.isIndepSet hu hv (fun h ↦ hxy (congrArg Sum.inl h))
    simpa [Finset.card_image_of_injective _ Sum.inl_injective, hS₁.card_eq] using
      hT₁.card_le_indepNum
  · obtain ⟨S₂, hS₂⟩ := G₂.exists_isNIndepSet_indepNum
    have hT₂ : (G₁.join G₂).IsIndepSet ((S₂.image Sum.inr : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂)) := by
      intro x hx y hy hxy; rw [Finset.mem_coe, Finset.mem_image] at hx hy
      rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
      exact hS₂.isIndepSet hu hv (fun h ↦ hxy (congrArg Sum.inr h))
    simpa [Finset.card_image_of_injective _ Sum.inr_injective, hS₂.card_eq] using
      hT₂.card_le_indepNum

end JoinIndepNum

section JoinCombinatorics

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)

/-- Vertex degree in `G₁.join G₂` on the left summand `Sum.inl u`. -/
@[simp] theorem degree_join_inl [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (u : V₁) :
    (G₁.join G₂).degree (Sum.inl u) = G₁.degree u + Fintype.card V₂ := by
  classical
  have h := (G₁.join G₂).degree_eq_sum_if_adj (R := ℕ) (Sum.inl u)
  have h₁ := G₁.degree_eq_sum_if_adj (R := ℕ) u
  rw [Nat.cast_id] at h h₁; rw [h, Fintype.sum_sum_type]; simp [← h₁]

/-- Vertex degree in `G₁.join G₂` on the right summand `Sum.inr w`. -/
@[simp] theorem degree_join_inr [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (w : V₂) :
    (G₁.join G₂).degree (Sum.inr w) = G₂.degree w + Fintype.card V₁ := by
  classical
  have h := (G₁.join G₂).degree_eq_sum_if_adj (R := ℕ) (Sum.inr w)
  have h₂ := G₂.degree_eq_sum_if_adj (R := ℕ) w
  rw [Nat.cast_id] at h h₂; rw [h, Fintype.sum_sum_type]; simp [← h₂, add_comm]

/-- Edge count of a complete join: `#(G₁.join G₂).edgeFinset = #G₁.edgeFinset + #G₂.edgeFinset +
|V₁| * |V₂|`. -/
theorem card_edgeFinset_join [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    #(G₁.join G₂).edgeFinset =
      #G₁.edgeFinset + #G₂.edgeFinset + Fintype.card V₁ * Fintype.card V₂ := by
  have hcast := congrArg (Nat.cast (R := ℝ)) (G₁.join G₂).sum_degrees_eq_twice_card_edges
  have h₁ := congrArg (Nat.cast (R := ℝ)) G₁.sum_degrees_eq_twice_card_edges
  have h₂ := congrArg (Nat.cast (R := ℝ)) G₂.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hcast
  simp only [degree_join_inl, degree_join_inr, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hcast
  push_cast at hcast h₁ h₂
  exact_mod_cast (show (#(G₁.join G₂).edgeFinset : ℝ) = (#G₁.edgeFinset : ℝ) +
    (#G₂.edgeFinset : ℝ) + (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) by linarith)

/-- Twice the edge count of `G₁.join G₂` when `G₁` is `r₁`-regular on `n₁` vertices and `G₂` is
`r₂`-regular on `n₂` vertices. -/
theorem two_mul_card_edgeFinset_join_of_regular [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {n₁ n₂ r₁ r₂ : ℕ} (hn₁ : Fintype.card V₁ = n₁) (hn₂ : Fintype.card V₂ = n₂)
    (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂) :
    2 * #(G₁.join G₂).edgeFinset = n₁ * (r₁ + n₂) + n₂ * (r₂ + n₁) := by
  have hsum := (G₁.join G₂).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [degree_join_inl, degree_join_inr, hreg₁.degree_eq, hreg₂.degree_eq, hn₁, hn₂,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  exact hsum.symm

/-- Minimum degree of `G₁.join G₂` when `G₁` is `r₁`-regular on `n₁ ≥ 1` vertices, `G₂` is
`r₂`-regular on `n₂ ≥ 1` vertices, and `r₁ + n₂ ≤ r₂ + n₁`. -/
theorem minDegree_join_of_regular [Nonempty V₁] [Nonempty V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {n₁ n₂ r₁ r₂ : ℕ} (hn₁ : Fintype.card V₁ = n₁) (hn₂ : Fintype.card V₂ = n₂)
    (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂)
    (hdeg : r₁ + n₂ ≤ r₂ + n₁) : (G₁.join G₂).minDegree = r₁ + n₂ := by
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  refine le_antisymm (by simpa [degree_join_inl, hreg₁.degree_eq u₀, hn₂] using
    (G₁.join G₂).minDegree_le_degree (Sum.inl u₀)) ?_
  obtain ⟨x, hx⟩ := (G₁.join G₂).exists_minimal_degree_vertex; rw [hx]; rcases x with u | w
  · simp [degree_join_inl, hreg₁.degree_eq u, hn₂]
  · simp only [degree_join_inr, hreg₂.degree_eq w, hn₁]; exact hdeg

/-- Exact maximum Laplacian eigenvalue of a complete join of nonempty finite simple graphs:
`((G₁.join G₂).isHermitian_lapMatrix ℝ).eigenvalues₀ 0 = |V₁| + |V₂|`. -/
theorem lapEigenvalues₀_zero_join [DecidableEq V₁] [Nonempty V₁] [DecidableEq V₂] [Nonempty V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl (Classical.choice ‹Nonempty V₁›)⟩
    ((G₁.join G₂).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) := by
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl (Classical.choice ‹Nonempty V₁›)⟩
  refine le_antisymm
    (by simpa [Fintype.card_sum] using lapEigenvalues₀_zero_le_card (G₁.join G₂)) ?_
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  let y : V₁ ⊕ V₂ → ℝ :=
    Sum.elim (fun _ ↦ (Fintype.card V₂ : ℝ)) (fun _ ↦ -(Fintype.card V₁ : ℝ))
  have hy_pos : 0 < y ⬝ᵥ y := by
    have : (0 : ℝ) < Fintype.card V₂ := Nat.cast_pos.mpr Fintype.card_pos
    exact lt_of_lt_of_le (by simp only [y, Sum.elim_inl]; positivity)
      (Finset.single_le_sum (fun x _ ↦ mul_self_nonneg (y x)) (Finset.mem_univ (Sum.inl u₀)))
  have hy_eig :
      (G₁.join G₂).lapMatrix ℝ *ᵥ y = ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) • y := by
    ext z; rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.neighborFinset_eq_filter,
      Finset.sum_filter, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul]
    rcases z with u | w
    · simp only [degree_join_inl, Nat.cast_add, SimpleGraph.join_adj_inl,
        SimpleGraph.join_adj_inl_inr, ↓reduceIte, y, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_if_adj_const]; ring
    · simp only [degree_join_inr, Nat.cast_add, SimpleGraph.join_adj_inr_inl,
        SimpleGraph.join_adj_inr, ↓reduceIte, y, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_if_adj_const]; ring
  have hray := (rayleigh_bounds_isHermitian ((G₁.join G₂).isHermitian_lapMatrix ℝ) y).2
  rw [hy_eig, dotProduct_smul, smul_eq_mul] at hray
  exact le_of_mul_le_mul_right hray hy_pos

end JoinCombinatorics

section JoinAdjacencySpectrum

private lemma regular_quadForm_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (x : V → ℝ) :
    -(r : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ∧
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ (r : ℝ) * (x ⬝ᵥ x) := by
  have hrow : ∀ u : V, (∑ v : V, G.adjMatrix ℝ u v) = (r : ℝ) := fun u ↦ by
    simpa [SimpleGraph.adjMatrix_apply, hreg.degree_eq u] using
      (G.degree_eq_sum_if_adj (R := ℝ) u).symm
  have hcol : ∀ v : V, (∑ u : V, G.adjMatrix ℝ u v) = (r : ℝ) := fun v ↦ by
    simpa [SimpleGraph.adj_comm] using hrow v
  have hadj_nn : ∀ u v : V, 0 ≤ G.adjMatrix ℝ u v := fun u v ↦ by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hdiff_nn : 0 ≤ ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (x u - x v) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hadj_nn u v) (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (x u + x v) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hadj_nn u v) (sq_nonneg _)
  have hs1 : (∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * x u ^ 2) = (r : ℝ) * (x ⬝ᵥ x) := by
    simp_rw [← Finset.sum_mul, hrow, ← Finset.mul_sum]; simp [dotProduct, sq]
  have hs2 : (∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * x v ^ 2) = (r : ℝ) * (x ⬝ᵥ x) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcol, ← Finset.mul_sum]; simp [dotProduct, sq]
  have hs3 : (∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (2 * (x u * x v))) =
      2 * (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp_sub : (∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (x u - x v) ^ 2) =
      2 * (r : ℝ) * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) := by
    simp_rw [show ∀ u v : V, G.adjMatrix ℝ u v * (x u - x v) ^ 2 = G.adjMatrix ℝ u v * x u ^ 2 -
        G.adjMatrix ℝ u v * (2 * (x u * x v)) + G.adjMatrix ℝ u v * x v ^ 2 from fun _ _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2, hs3]; ring
  have hexp_add : (∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (x u + x v) ^ 2) =
      2 * (r : ℝ) * (x ⬝ᵥ x) + 2 * (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) := by
    simp_rw [show ∀ u v : V, G.adjMatrix ℝ u v * (x u + x v) ^ 2 = G.adjMatrix ℝ u v * x u ^ 2 +
        G.adjMatrix ℝ u v * (2 * (x u * x v)) + G.adjMatrix ℝ u v * x v ^ 2 from fun _ _ ↦ by ring,
      Finset.sum_add_distrib, hs1, hs2, hs3]; ring
  exact ⟨by linarith, by linarith⟩

private lemma regular_ortho_decomp {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n r : ℕ} (hn : Fintype.card V = n) (hreg : G.IsRegularOfDegree r)
    (x : V → ℝ) :
    let a : ℝ := (∑ u : V, x u) / (n : ℝ)
    let x₀ : V → ℝ := fun u ↦ x u - a
    x ⬝ᵥ x = (n : ℝ) * a ^ 2 + x₀ ⬝ᵥ x₀ ∧
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = (r : ℝ) * (n : ℝ) * a ^ 2 + x₀ ⬝ᵥ (G.adjMatrix ℝ *ᵥ x₀) := by
  intro a x₀
  have hn_pos : 0 < (n : ℝ) := by rw [← hn]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hx_sum : (∑ u : V, x u) = (n : ℝ) * a := (mul_div_cancel₀ _ hn_pos.ne').symm
  have hx₀_sum : (∑ u : V, x₀ u) = 0 := by
    simp only [x₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul,
      hx_sum, sub_self]
  have hx_eq : x = Function.const V a + x₀ := funext fun u ↦ by simp [x₀]
  have hconst_dot : Function.const V a ⬝ᵥ x₀ = 0 := by
    simp [dotProduct, Function.const_apply, ← Finset.mul_sum, hx₀_sum]
  have hconst_norm : Function.const V a ⬝ᵥ Function.const V a = (n : ℝ) * a ^ 2 := by
    simp [dotProduct, Function.const_apply, hn, sq]
  have hA_const : G.adjMatrix ℝ *ᵥ Function.const V a = Function.const V ((r : ℝ) * a) := by
    ext u; simp [SimpleGraph.adjMatrix_mulVec_apply, Function.const_apply, hreg.degree_eq u]
  refine ⟨by conv_lhs => rw [hx_eq]
             rw [add_dotProduct, dotProduct_add, dotProduct_add, hconst_norm, hconst_dot,
               dotProduct_comm x₀ (Function.const V a), hconst_dot]; ring, ?_⟩
  conv_lhs => rw [hx_eq]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hA_const]
  have h1 : Function.const V a ⬝ᵥ Function.const V ((r : ℝ) * a) = (r : ℝ) * (n : ℝ) * a ^ 2 := by
    simp [dotProduct, Function.const_apply, hn, sq]; ring
  have h2 : x₀ ⬝ᵥ Function.const V ((r : ℝ) * a) = 0 := by
    simp [dotProduct, Function.const_apply, ← Finset.sum_mul, hx₀_sum]
  have hcomm := (G.isSymm_adjMatrix (α := ℝ)).isHermitian.star_dotProduct_mulVec_comm
    (Function.const V a) x₀
  simp only [star_trivial, hA_const] at hcomm
  rw [h1, h2, hcomm, h2]; ring

private lemma regular_join_eigenvector {V₁ V₂ : Type*} [Fintype V₁] [Nonempty V₁]
    [Fintype V₂] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {n₁ n₂ r₁ r₂ : ℕ} (hn₁ : Fintype.card V₁ = n₁) (hn₂ : Fintype.card V₂ = n₂)
    (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂)
    {lam : ℝ} (hquad : (lam - (r₁ : ℝ)) * (lam - (r₂ : ℝ)) = (n₁ : ℝ) * (n₂ : ℝ)) :
    ∃ v : V₁ ⊕ V₂ → ℝ, 0 < v ⬝ᵥ v ∧ (G₁.join G₂).adjMatrix ℝ *ᵥ v = lam • v := by
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  have hn₂_pos : (0 : ℝ) < n₂ := by rw [← hn₂]; exact Nat.cast_pos.mpr Fintype.card_pos
  let v : V₁ ⊕ V₂ → ℝ := Sum.elim (fun _ ↦ (n₂ : ℝ)) (fun _ ↦ lam - (r₁ : ℝ))
  refine ⟨v, lt_of_lt_of_le (by simp only [v, Sum.elim_inl]; positivity)
    (Finset.single_le_sum (fun x _ ↦ mul_self_nonneg (v x)) (Finset.mem_univ (Sum.inl u₀))), ?_⟩
  ext z; rw [SimpleGraph.adjMatrix_mulVec_apply, SimpleGraph.neighborFinset_eq_filter,
    Finset.sum_filter, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul]
  rcases z with u | w
  · simp only [SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inl_inr, ↓reduceIte, v,
      Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, hn₂, nsmul_eq_mul,
      sum_if_adj_const, hreg₁.degree_eq]; ring
  · simp only [SimpleGraph.join_adj_inr_inl, SimpleGraph.join_adj_inr, ↓reduceIte, v,
      Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, hn₁, nsmul_eq_mul,
      sum_if_adj_const, hreg₂.degree_eq]; linear_combination -hquad

private lemma regular_join_quadForm_decomp {V₁ V₂ : Type*} [Fintype V₁] [Nonempty V₁]
    [Fintype V₂] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {n₁ n₂ r₁ r₂ : ℕ} (hn₁ : Fintype.card V₁ = n₁) (hn₂ : Fintype.card V₂ = n₂)
    (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂) (z : V₁ ⊕ V₂ → ℝ) :
    ∃ (a b : ℝ) (x₀ : V₁ → ℝ) (y₀ : V₂ → ℝ), 0 ≤ x₀ ⬝ᵥ x₀ ∧ 0 ≤ y₀ ⬝ᵥ y₀ ∧
      z ⬝ᵥ z = ((n₁ : ℝ) * a ^ 2 + (n₂ : ℝ) * b ^ 2) + x₀ ⬝ᵥ x₀ + y₀ ⬝ᵥ y₀ ∧
      z ⬝ᵥ ((G₁.join G₂).adjMatrix ℝ *ᵥ z) =
        ((r₁ : ℝ) * (n₁ : ℝ) * a ^ 2 + 2 * (n₁ : ℝ) * (n₂ : ℝ) * a * b +
          (r₂ : ℝ) * (n₂ : ℝ) * b ^ 2) + x₀ ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x₀) +
          y₀ ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ y₀) ∧
      (-(r₁ : ℝ) * (x₀ ⬝ᵥ x₀) ≤ x₀ ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x₀) ∧
        x₀ ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x₀) ≤ (r₁ : ℝ) * (x₀ ⬝ᵥ x₀)) ∧
      (-(r₂ : ℝ) * (y₀ ⬝ᵥ y₀) ≤ y₀ ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ y₀) ∧
        y₀ ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ y₀) ≤ (r₂ : ℝ) * (y₀ ⬝ᵥ y₀)) := by
  let x : V₁ → ℝ := fun u ↦ z (Sum.inl u); let y : V₂ → ℝ := fun w ↦ z (Sum.inr w)
  let a : ℝ := (∑ u : V₁, x u) / (n₁ : ℝ); let b : ℝ := (∑ w : V₂, y w) / (n₂ : ℝ)
  let x₀ : V₁ → ℝ := fun u ↦ x u - a; let y₀ : V₂ → ℝ := fun w ↦ y w - b
  have hn₁_pos : 0 < (n₁ : ℝ) := by rw [← hn₁]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hn₂_pos : 0 < (n₂ : ℝ) := by rw [← hn₂]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hx_sum : (∑ u : V₁, x u) = (n₁ : ℝ) * a := (mul_div_cancel₀ _ hn₁_pos.ne').symm
  have hy_sum : (∑ w : V₂, y w) = (n₂ : ℝ) * b := (mul_div_cancel₀ _ hn₂_pos.ne').symm
  obtain ⟨hx_norm, hx_quad⟩ := regular_ortho_decomp hn₁ hreg₁ x
  obtain ⟨hy_norm, hy_quad⟩ := regular_ortho_decomp hn₂ hreg₂ y
  have hznorm : z ⬝ᵥ z = x ⬝ᵥ x + y ⬝ᵥ y := by simp [dotProduct, Fintype.sum_sum_type, x, y]
  have hzquad : z ⬝ᵥ ((G₁.join G₂).adjMatrix ℝ *ᵥ z) =
      x ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x) + 2 * (∑ u : V₁, x u) * (∑ w : V₂, y w) +
        y ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ y) := by
    change (∑ p : V₁ ⊕ V₂, z p * (∑ q : V₁ ⊕ V₂, (G₁.join G₂).adjMatrix ℝ p q * z q)) = _
    simp_rw [Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib]
    have h11 : (∑ u : V₁, z (Sum.inl u) *
        ∑ v : V₁, (G₁.join G₂).adjMatrix ℝ (Sum.inl u) (Sum.inl v) * z (Sum.inl v)) =
        x ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x) := by
      simp [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, x]
    have h12 : (∑ u : V₁, z (Sum.inl u) *
        ∑ w : V₂, (G₁.join G₂).adjMatrix ℝ (Sum.inl u) (Sum.inr w) * z (Sum.inr w)) =
        (∑ u : V₁, x u) * (∑ w : V₂, y w) := by
      simp [SimpleGraph.adjMatrix_apply, x, y, ← Finset.sum_mul]
    have h21 : (∑ w : V₂, z (Sum.inr w) *
        ∑ u : V₁, (G₁.join G₂).adjMatrix ℝ (Sum.inr w) (Sum.inl u) * z (Sum.inl u)) =
        (∑ w : V₂, y w) * (∑ u : V₁, x u) := by
      simp [SimpleGraph.adjMatrix_apply, x, y, ← Finset.sum_mul]
    have h22 : (∑ w : V₂, z (Sum.inr w) *
        ∑ v : V₂, (G₁.join G₂).adjMatrix ℝ (Sum.inr w) (Sum.inr v) * z (Sum.inr v)) =
        y ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ y) := by
      simp [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, y]
    rw [h11, h12, h21, h22]; ring
  refine ⟨a, b, x₀, y₀, Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (x₀ u),
    Finset.sum_nonneg fun w _ ↦ mul_self_nonneg (y₀ w), ?_, ?_,
    regular_quadForm_bounds hreg₁ x₀, regular_quadForm_bounds hreg₂ y₀⟩
  · change x ⬝ᵥ x = (n₁ : ℝ) * a ^ 2 + x₀ ⬝ᵥ x₀ at hx_norm
    change y ⬝ᵥ y = (n₂ : ℝ) * b ^ 2 + y₀ ⬝ᵥ y₀ at hy_norm
    rw [hznorm, hx_norm, hy_norm]; ring
  · change x ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x) =
      (r₁ : ℝ) * (n₁ : ℝ) * a ^ 2 + x₀ ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x₀) at hx_quad
    change y ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ y) =
      (r₂ : ℝ) * (n₂ : ℝ) * b ^ 2 + y₀ ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ y₀) at hy_quad
    rw [hzquad, hx_quad, hy_quad, hx_sum, hy_sum]; ring

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
  [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Exact maximum adjacency eigenvalue of the complete join `G₁.join G₂` of an `r₁`-regular
`n₁`-vertex graph (`n₁ ≥ 1`) and an `r₂`-regular `n₂`-vertex graph (`n₂ ≥ 1`):
$\lambda_{\max}(G_1 \vee G_2) = (r_1 + r_2 + \sqrt{(r_1 - r_2)^2 + 4 n_1 n_2}) / 2$. -/
theorem adjEigenvalues₀_zero_join_of_regular {n₁ n₂ r₁ r₂ : ℕ}
    (hn₁ : Fintype.card V₁ = n₁) (hn₂ : Fintype.card V₂ = n₂)
    (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂) :
    have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl (Classical.choice ‹Nonempty V₁›)⟩
    ((G₁.join G₂).isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      ((r₁ : ℝ) + (r₂ : ℝ) +
        Real.sqrt (((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ))) / 2 := by
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl (Classical.choice ‹Nonempty V₁›)⟩
  set disc : ℝ := Real.sqrt (((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ))
  set lamMax : ℝ := ((r₁ : ℝ) + (r₂ : ℝ) + disc) / 2
  have hn₁_pos : 0 < (n₁ : ℝ) := by rw [← hn₁]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hn₂_pos : 0 < (n₂ : ℝ) := by rw [← hn₂]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hdisc_sq : disc ^ 2 = ((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hquad : (lamMax - (r₁ : ℝ)) * (lamMax - (r₂ : ℝ)) = (n₁ : ℝ) * (n₂ : ℝ) := by
    change (((r₁ : ℝ) + (r₂ : ℝ) + disc) / 2 - (r₁ : ℝ)) *
      (((r₁ : ℝ) + (r₂ : ℝ) + disc) / 2 - (r₂ : ℝ)) = _; nlinarith [hdisc_sq]
  have hdisc_gt : |(r₁ : ℝ) - (r₂ : ℝ)| < disc := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, hdisc_sq]
    nlinarith [mul_pos hn₁_pos hn₂_pos]
  have hr₁_lt : (r₁ : ℝ) < lamMax := by
    change (r₁ : ℝ) < ((r₁ : ℝ) + (r₂ : ℝ) + disc) / 2
    linarith [le_abs_self ((r₁ : ℝ) - (r₂ : ℝ)), neg_abs_le ((r₁ : ℝ) - (r₂ : ℝ))]
  have hr₂_lt : (r₂ : ℝ) < lamMax := by
    change (r₂ : ℝ) < ((r₁ : ℝ) + (r₂ : ℝ) + disc) / 2
    linarith [le_abs_self ((r₁ : ℝ) - (r₂ : ℝ)), neg_abs_le ((r₁ : ℝ) - (r₂ : ℝ))]
  refine eigenvalues₀_zero_eq_of_rayleigh _ (fun z ↦ ?_)
    (regular_join_eigenvector G₁ G₂ hn₁ hn₂ hreg₁ hreg₂ hquad)
  obtain ⟨a, b, x₀, y₀, hx₀_nn, hy₀_nn, hzn, hzq, ⟨_, hx₀_ub⟩, ⟨_, hy₀_ub⟩⟩ :=
    regular_join_quadForm_decomp G₁ G₂ hn₁ hn₂ hreg₁ hreg₂ z
  have hx₀_le := hx₀_ub.trans (mul_le_mul_of_nonneg_right hr₁_lt.le hx₀_nn)
  have hy₀_le := hy₀_ub.trans (mul_le_mul_of_nonneg_right hr₂_lt.le hy₀_nn)
  have hsq : (lamMax - (r₁ : ℝ)) * (lamMax * ((n₁ : ℝ) * a ^ 2 + (n₂ : ℝ) * b ^ 2) -
        ((r₁ : ℝ) * (n₁ : ℝ) * a ^ 2 + 2 * (n₁ : ℝ) * (n₂ : ℝ) * a * b +
          (r₂ : ℝ) * (n₂ : ℝ) * b ^ 2)) =
      (n₁ : ℝ) * ((lamMax - (r₁ : ℝ)) * a - (n₂ : ℝ) * b) ^ 2 := by
    linear_combination (n₂ : ℝ) * b ^ 2 * hquad
  have hnn := mul_nonneg hn₁_pos.le (sq_nonneg ((lamMax - (r₁ : ℝ)) * a - (n₂ : ℝ) * b))
  rw [← hsq] at hnn
  have h2d_le := nonneg_of_mul_nonneg_right hnn (sub_pos.mpr hr₁_lt)
  rw [hzn, hzq, mul_add, mul_add]; linarith

/-- Exact minimum adjacency eigenvalue of the complete join `G₁.join G₂` of an `r₁`-regular
`n₁`-vertex graph (`n₁ ≥ 1`) and an `r₂`-regular `n₂`-vertex graph (`n₂ ≥ 1`) under the sharp
spectral domination condition `2 * max r₁ r₂ * (r₁ + r₂) ≤ n₁ * n₂`:
$\lambda_{\min}(G_1 \vee G_2) = (r_1 + r_2 - \sqrt{(r_1 - r_2)^2 + 4 n_1 n_2}) / 2$. -/
theorem adjEigenvalues₀_last_join_of_regular {n₁ n₂ r₁ r₂ : ℕ}
    (hn₁ : Fintype.card V₁ = n₁) (hn₂ : Fintype.card V₂ = n₂)
    (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂)
    (hdom : 2 * max r₁ r₂ * (r₁ + r₂) ≤ n₁ * n₂) :
    have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl (Classical.choice ‹Nonempty V₁›)⟩
    ((G₁.join G₂).isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card (V₁ ⊕ V₂) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      ((r₁ : ℝ) + (r₂ : ℝ) -
        Real.sqrt (((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ))) / 2 := by
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl (Classical.choice ‹Nonempty V₁›)⟩
  set disc : ℝ := Real.sqrt (((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ))
  set lamMin : ℝ := ((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2
  have hn₁_pos : 0 < (n₁ : ℝ) := by rw [← hn₁]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hn₂_pos : 0 < (n₂ : ℝ) := by rw [← hn₂]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hdisc_sq : disc ^ 2 = ((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hquad : (lamMin - (r₁ : ℝ)) * (lamMin - (r₂ : ℝ)) = (n₁ : ℝ) * (n₂ : ℝ) := by
    change (((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2 - (r₁ : ℝ)) *
      (((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2 - (r₂ : ℝ)) = _; nlinarith [hdisc_sq]
  have hdom₁_r : 2 * (r₁ : ℝ) * ((r₁ : ℝ) + (r₂ : ℝ)) ≤ (n₁ : ℝ) * (n₂ : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (le_max_left r₁ r₂))).trans hdom
  have hdom₂_r : 2 * (r₂ : ℝ) * ((r₁ : ℝ) + (r₂ : ℝ)) ≤ (n₁ : ℝ) * (n₂ : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (le_max_right r₁ r₂))).trans hdom
  have hlamMin_le_r₁ : lamMin ≤ -(r₁ : ℝ) := by
    have hle : 3 * (r₁ : ℝ) + (r₂ : ℝ) ≤ disc :=
      (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by rw [hdisc_sq]; nlinarith)
    change ((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2 ≤ -(r₁ : ℝ); linarith
  have hlamMin_le_r₂ : lamMin ≤ -(r₂ : ℝ) := by
    have hle : (r₁ : ℝ) + 3 * (r₂ : ℝ) ≤ disc :=
      (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by rw [hdisc_sq]; nlinarith)
    change ((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2 ≤ -(r₂ : ℝ); linarith
  have hdisc_gt : |(r₁ : ℝ) - (r₂ : ℝ)| < disc := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, hdisc_sq]
    nlinarith [mul_pos hn₁_pos hn₂_pos]
  have hlamMin_lt_r₁ : lamMin < (r₁ : ℝ) := by
    change ((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2 < (r₁ : ℝ)
    linarith [le_abs_self ((r₁ : ℝ) - (r₂ : ℝ)), neg_abs_le ((r₁ : ℝ) - (r₂ : ℝ))]
  refine eigenvalues₀_last_eq_of_rayleigh _ (fun z ↦ ?_)
    (regular_join_eigenvector G₁ G₂ hn₁ hn₂ hreg₁ hreg₂ hquad)
  obtain ⟨a, b, x₀, y₀, hx₀_nn, hy₀_nn, hzn, hzq, ⟨hx₀_lb, _⟩, ⟨hy₀_lb, _⟩⟩ :=
    regular_join_quadForm_decomp G₁ G₂ hn₁ hn₂ hreg₁ hreg₂ z
  have hx₀_ge := (mul_le_mul_of_nonneg_right hlamMin_le_r₁ hx₀_nn).trans hx₀_lb
  have hy₀_ge := (mul_le_mul_of_nonneg_right hlamMin_le_r₂ hy₀_nn).trans hy₀_lb
  have hsq : ((r₁ : ℝ) - lamMin) * (((r₁ : ℝ) * (n₁ : ℝ) * a ^ 2 +
        2 * (n₁ : ℝ) * (n₂ : ℝ) * a * b + (r₂ : ℝ) * (n₂ : ℝ) * b ^ 2) -
        lamMin * ((n₁ : ℝ) * a ^ 2 + (n₂ : ℝ) * b ^ 2)) =
      (n₁ : ℝ) * (((r₁ : ℝ) - lamMin) * a + (n₂ : ℝ) * b) ^ 2 := by
    linear_combination (n₂ : ℝ) * b ^ 2 * hquad
  have hnn := mul_nonneg hn₁_pos.le (sq_nonneg (((r₁ : ℝ) - lamMin) * a + (n₂ : ℝ) * b))
  rw [← hsq] at hnn
  have h2d_ge := nonneg_of_mul_nonneg_right hnn (sub_pos.mpr hlamMin_lt_r₁)
  rw [hzn, hzq, mul_add, mul_add]; linarith

/-- Exact closed-form evaluation `lovaszRatioBound (G₁.join G₂) = betaOne n₁ n₂ r₁ r₂` for the
complete join of regular graphs satisfying `r₁ + n₂ ≤ r₂ + n₁` and
`2 * max r₁ r₂ * (r₁ + r₂) ≤ n₁ * n₂`. -/
theorem lovaszRatioBound_join_eq_betaOne {n₁ n₂ r₁ r₂ : ℕ}
    (hn₁ : Fintype.card V₁ = n₁) (hn₂ : Fintype.card V₂ = n₂)
    (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂)
    (hdeg : r₁ + n₂ ≤ r₂ + n₁) (hdom : 2 * max r₁ r₂ * (r₁ + r₂) ≤ n₁ * n₂) :
    lovaszRatioBound (G₁.join G₂) = betaOne n₁ n₂ r₁ r₂ := by
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl (Classical.choice ‹Nonempty V₁›)⟩
  have h2e := congrArg (Nat.cast (R := ℝ))
    (two_mul_card_edgeFinset_join_of_regular G₁ G₂ hn₁ hn₂ hreg₁ hreg₂)
  push_cast at h2e; rw [lovaszRatioBound_def, betaOne_def]; dsimp only
  rw [adjEigenvalues₀_last_join_of_regular G₁ G₂ hn₁ hn₂ hreg₁ hreg₂ hdom,
    minDegree_join_of_regular G₁ G₂ hn₁ hn₂ hreg₁ hreg₂ hdeg, h2e]
  simp only [Fintype.card_sum, Nat.cast_add, hn₁, hn₂]

/-- Exact closed-form evaluation `haemersRatioBound (G₁.join G₂) = betaTwo n₁ n₂ r₁ r₂` for the
complete join of regular graphs satisfying `r₁ + n₂ ≤ r₂ + n₁` and
`2 * max r₁ r₂ * (r₁ + r₂) ≤ n₁ * n₂`. -/
theorem haemersRatioBound_join_eq_betaTwo {n₁ n₂ r₁ r₂ : ℕ}
    (hn₁ : Fintype.card V₁ = n₁) (hn₂ : Fintype.card V₂ = n₂)
    (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂)
    (hdeg : r₁ + n₂ ≤ r₂ + n₁) (hdom : 2 * max r₁ r₂ * (r₁ + r₂) ≤ n₁ * n₂) :
    haemersRatioBound (G₁.join G₂) = betaTwo n₁ n₂ r₁ r₂ := by
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl (Classical.choice ‹Nonempty V₁›)⟩
  rw [haemersRatioBound_def, betaTwo_def]; dsimp only
  rw [adjEigenvalues₀_zero_join_of_regular G₁ G₂ hn₁ hn₂ hreg₁ hreg₂,
    adjEigenvalues₀_last_join_of_regular G₁ G₂ hn₁ hn₂ hreg₁ hreg₂ hdom,
    minDegree_join_of_regular G₁ G₂ hn₁ hn₂ hreg₁ hreg₂ hdeg]
  set disc : ℝ := Real.sqrt (((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ))
  have hdisc_sq : disc ^ 2 = ((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 + 4 * (n₁ : ℝ) * (n₂ : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hprod : (((r₁ : ℝ) + (r₂ : ℝ) + disc) / 2) * (((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2) =
      (r₁ : ℝ) * (r₂ : ℝ) - (n₁ : ℝ) * (n₂ : ℝ) := by nlinarith [hdisc_sq]
  have hneg_prod : -(((r₁ : ℝ) + (r₂ : ℝ) + disc) / 2) * (((r₁ : ℝ) + (r₂ : ℝ) - disc) / 2) =
      (n₁ : ℝ) * (n₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ) := by linarith [hprod]
  simp only [Fintype.card_sum, Nat.cast_add, hn₁, hn₂]; rw [hneg_prod, hprod]; ring

/-- Exact closed-form evaluation `laplacianRatioBound (G₁.join G₂) = betaThree n₁ n₂ r₁ r₂` for
the complete join of regular graphs satisfying `r₁ + n₂ ≤ r₂ + n₁`. -/
theorem laplacianRatioBound_join_eq_betaThree {n₁ n₂ r₁ r₂ : ℕ}
    (hn₁ : Fintype.card V₁ = n₁) (hn₂ : Fintype.card V₂ = n₂)
    (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂)
    (hdeg : r₁ + n₂ ≤ r₂ + n₁) :
    laplacianRatioBound (G₁.join G₂) = betaThree n₁ n₂ r₁ r₂ := by
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl (Classical.choice ‹Nonempty V₁›)⟩
  have hn₁_pos : 0 < (n₁ : ℝ) := by rw [← hn₁]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hn₂_pos : 0 < (n₂ : ℝ) := by rw [← hn₂]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hsum_pos : 0 < (n₁ : ℝ) + (n₂ : ℝ) := by linarith
  rw [laplacianRatioBound_def]; dsimp only
  rw [lapEigenvalues₀_zero_join, minDegree_join_of_regular G₁ G₂ hn₁ hn₂ hreg₁ hreg₂ hdeg,
    betaThree_apply]
  simp only [Fintype.card_sum, Nat.cast_add, hn₁, hn₂]; field_simp [hsum_pos.ne']; ring

end JoinAdjacencySpectrum

/-! ### 4. Asymptotic Strict Comparison Chain on Complete Joins of Regular Graphs -/

section StrictChain

private lemma join_strict_chain_of_threshold {n₁ n₂ r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hn₂ : 0 < n₂)
    (hn₁ : joinStrictThreshold r₁ r₂ n₂ ≤ n₁)
    (G₁ : SimpleGraph (Fin n₁)) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph (Fin n₂)) [DecidableRel G₂.Adj]
    (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂) :
    ((G₁.join G₂).indepNum : ℝ) ≤ (G₁.join G₂).lovaszTheta ∧
      (G₁.join G₂).lovaszTheta ≤ lovaszRatioBound (G₁.join G₂) ∧
      lovaszRatioBound (G₁.join G₂) = betaOne n₁ n₂ r₁ r₂ ∧
      haemersRatioBound (G₁.join G₂) = betaTwo n₁ n₂ r₁ r₂ ∧
      laplacianRatioBound (G₁.join G₂) = betaThree n₁ n₂ r₁ r₂ ∧
      betaOne n₁ n₂ r₁ r₂ < betaTwo n₁ n₂ r₁ r₂ ∧
      betaTwo n₁ n₂ r₁ r₂ < betaThree n₁ n₂ r₁ r₂ := by
  have hn₁_pos : 0 < n₁ := (one_le_joinStrictThreshold r₁ r₂ n₂).trans hn₁
  have : Nonempty (Fin n₁) := ⟨⟨0, hn₁_pos⟩⟩; have : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  have : Nonempty (Fin n₁ ⊕ Fin n₂) := ⟨Sum.inl ⟨0, hn₁_pos⟩⟩
  obtain ⟨hdeg, _, _, hsq2, _⟩ := joinStrictThreshold_le_facts hn₁
  have hdom : 2 * max r₁ r₂ * (r₁ + r₂) ≤ n₁ * n₂ := by
    have hmax : max r₁ r₂ ≤ r₁ + r₂ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have h1 : 2 * max r₁ r₂ * (r₁ + r₂) ≤ 2 * (r₁ + r₂) ^ 2 := by
      rw [sq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hmax)
    exact (h1.trans hsq2).trans (Nat.le_mul_of_pos_right n₁ hn₂)
  have hm_pos : 0 < #(G₁.join G₂).edgeFinset := by
    rw [card_edgeFinset_join, Fintype.card_fin, Fintype.card_fin]
    exact Nat.add_pos_right _ (Nat.mul_pos hn₁_pos hn₂)
  obtain ⟨hb12, hb23⟩ := betaOne_lt_betaTwo_and_lt_betaThree_of_le hr₁ hn₂ hn₁
  exact ⟨(G₁.join G₂).indepNum_le_lovaszTheta,
    lovaszTheta_le_lovaszRatioBound (G₁.join G₂) hm_pos,
    lovaszRatioBound_join_eq_betaOne G₁ G₂ (Fintype.card_fin n₁) (Fintype.card_fin n₂)
      hreg₁ hreg₂ hdeg hdom,
    haemersRatioBound_join_eq_betaTwo G₁ G₂ (Fintype.card_fin n₁) (Fintype.card_fin n₂)
      hreg₁ hreg₂ hdeg hdom,
    laplacianRatioBound_join_eq_betaThree G₁ G₂ (Fintype.card_fin n₁) (Fintype.card_fin n₂)
      hreg₁ hreg₂ hdeg, hb12, hb23⟩

/-- **Complete-join strict ratio-bound comparison chain**: for any fixed `r₁ r₂ n₂ : ℕ` with
`0 < r₁` and `0 < n₂`, there exists `N₁ ≥ 1` such that for all `n₁ ≥ N₁`, all `r₁`-regular graphs
`G₁` on `Fin n₁`, and all `r₂`-regular graphs `G₂` on `Fin n₂`,
$\alpha(G_1 \vee G_2) \le \vartheta(G_1 \vee G_2) \le \beta_1 < \beta_2 < \beta_3$. -/
theorem join_ratio_bounds_strict_chain {r₁ r₂ n₂ : ℕ} (hr₁ : 0 < r₁) (hn₂ : 0 < n₂) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ ⦃n₁ : ℕ⦄, N₁ ≤ n₁ →
      ∀ (G₁ : SimpleGraph (Fin n₁)) [DecidableRel G₁.Adj]
        (G₂ : SimpleGraph (Fin n₂)) [DecidableRel G₂.Adj],
        G₁.IsRegularOfDegree r₁ → G₂.IsRegularOfDegree r₂ →
          ((G₁.join G₂).indepNum : ℝ) ≤ (G₁.join G₂).lovaszTheta ∧
            (G₁.join G₂).lovaszTheta ≤ lovaszRatioBound (G₁.join G₂) ∧
            lovaszRatioBound (G₁.join G₂) = betaOne n₁ n₂ r₁ r₂ ∧
            haemersRatioBound (G₁.join G₂) = betaTwo n₁ n₂ r₁ r₂ ∧
            laplacianRatioBound (G₁.join G₂) = betaThree n₁ n₂ r₁ r₂ ∧
            betaOne n₁ n₂ r₁ r₂ < betaTwo n₁ n₂ r₁ r₂ ∧
            betaTwo n₁ n₂ r₁ r₂ < betaThree n₁ n₂ r₁ r₂ :=
  ⟨joinStrictThreshold r₁ r₂ n₂, one_le_joinStrictThreshold r₁ r₂ n₂,
    fun _ hn₁ G₁ _ G₂ _ hreg₁ hreg₂ ↦
      join_strict_chain_of_threshold hr₁ hn₂ hn₁ G₁ G₂ hreg₁ hreg₂⟩

/-- Uniform `r₂`-independent form of `join_ratio_bounds_strict_chain`: a single threshold `N₁ ≥ 1`
depending only on `r₁` and `n₂` suffices uniformly across all degrees `r₂ : ℕ`. -/
theorem join_ratio_bounds_strict_chain_uniform {r₁ n₂ : ℕ} (hr₁ : 0 < r₁) (hn₂ : 0 < n₂) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ ⦃n₁ r₂ : ℕ⦄, N₁ ≤ n₁ →
      ∀ (G₁ : SimpleGraph (Fin n₁)) [DecidableRel G₁.Adj]
        (G₂ : SimpleGraph (Fin n₂)) [DecidableRel G₂.Adj],
        G₁.IsRegularOfDegree r₁ → G₂.IsRegularOfDegree r₂ →
          ((G₁.join G₂).indepNum : ℝ) ≤ (G₁.join G₂).lovaszTheta ∧
            (G₁.join G₂).lovaszTheta ≤ lovaszRatioBound (G₁.join G₂) ∧
            lovaszRatioBound (G₁.join G₂) = betaOne n₁ n₂ r₁ r₂ ∧
            haemersRatioBound (G₁.join G₂) = betaTwo n₁ n₂ r₁ r₂ ∧
            laplacianRatioBound (G₁.join G₂) = betaThree n₁ n₂ r₁ r₂ ∧
            betaOne n₁ n₂ r₁ r₂ < betaTwo n₁ n₂ r₁ r₂ ∧
            betaTwo n₁ n₂ r₁ r₂ < betaThree n₁ n₂ r₁ r₂ := by
  refine ⟨joinStrictThreshold r₁ n₂ n₂, one_le_joinStrictThreshold r₁ n₂ n₂, ?_⟩
  intro n₁ r₂ hn₁ G₁ _ G₂ _ hreg₁ hreg₂
  have hr₂_le : r₂ ≤ n₂ := by
    have hlt := G₂.degree_lt_card_verts ⟨0, hn₂⟩
    rw [hreg₂.degree_eq ⟨0, hn₂⟩, Fintype.card_fin] at hlt; exact hlt.le
  have hmono : joinStrictThreshold r₁ r₂ n₂ ≤ joinStrictThreshold r₁ n₂ n₂ := by
    unfold joinStrictThreshold; gcongr
  exact join_strict_chain_of_threshold hr₁ hn₂ (hmono.trans hn₁) G₁ G₂ hreg₁ hreg₂

end StrictChain

/-! ### 5. Concrete Graph Witnesses -/

section ConcreteWitnesses

/-- Concrete join witness $G = C_6 \vee K_2$ (`(SimpleGraph.cycleGraph 6).join (⊤ : SimpleGraph
(Fin 2))`, with $(n_1, n_2, r_1, r_2) = (6, 2, 2, 1)$):
$\alpha(C_6 \vee K_2) = \vartheta(C_6 \vee K_2) = \beta_1(6, 2, 2, 1) = 3
< \beta_2(6, 2, 2, 1) = 40 / 13 < \beta_3(6, 2, 2, 1) = 4$. -/
theorem cycleGraph_six_join_top_fin_two_strict_chain :
    let G₁ : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6
    let G₂ : SimpleGraph (Fin 2) := ⊤
    let G : SimpleGraph (Fin 6 ⊕ Fin 2) := G₁.join G₂
    (G.indepNum : ℝ) = 3 ∧ G.lovaszTheta = 3 ∧
      lovaszRatioBound G = betaOne 6 2 2 1 ∧ haemersRatioBound G = betaTwo 6 2 2 1 ∧
      laplacianRatioBound G = betaThree 6 2 2 1 ∧ betaOne 6 2 2 1 = 3 ∧
      betaTwo 6 2 2 1 = 40 / 13 ∧ betaThree 6 2 2 1 = 4 ∧
      betaOne 6 2 2 1 < betaTwo 6 2 2 1 ∧ betaTwo 6 2 2 1 < betaThree 6 2 2 1 := by
  intro G₁ G₂ G
  have hreg₁ : G₁.IsRegularOfDegree 2 := fun v ↦
    SimpleGraph.cycleGraph_degree_three_le (n := 3) (v := v)
  have hreg₂ : G₂.IsRegularOfDegree 1 := by
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))
  have hb1 : betaOne 6 2 2 1 = 3 := by
    rw [betaOne_def]; dsimp only; push_cast
    rw [show ((2 : ℝ) - (1 : ℝ)) ^ 2 + 4 * (6 : ℝ) * (2 : ℝ) = 7 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hb2 : betaTwo 6 2 2 1 = 40 / 13 := by rw [betaTwo_def]; norm_num
  have hb3 : betaThree 6 2 2 1 = 4 := by rw [betaThree_apply]; norm_num
  have hl1 : lovaszRatioBound G = betaOne 6 2 2 1 :=
    lovaszRatioBound_join_eq_betaOne G₁ G₂ (Fintype.card_fin 6) (Fintype.card_fin 2)
      hreg₁ hreg₂ (by decide) (by decide)
  have hl2 : haemersRatioBound G = betaTwo 6 2 2 1 :=
    haemersRatioBound_join_eq_betaTwo G₁ G₂ (Fintype.card_fin 6) (Fintype.card_fin 2)
      hreg₁ hreg₂ (by decide) (by decide)
  have hl3 : laplacianRatioBound G = betaThree 6 2 2 1 :=
    laplacianRatioBound_join_eq_betaThree G₁ G₂ (Fintype.card_fin 6) (Fintype.card_fin 2)
      hreg₁ hreg₂ (by decide)
  have hm_pos : 0 < #G.edgeFinset := by
    rw [card_edgeFinset_join, Fintype.card_fin, Fintype.card_fin]; omega
  have hind_ge : 3 ≤ G.indepNum := by
    let S : Finset (Fin 6 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 2, Sum.inl 4}
    have hdec : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y := by decide
    have hS_indep : G.IsIndepSet (S : Set (Fin 6 ⊕ Fin 2)) := fun x hx y hy hxy ↦ hdec x hx y hy hxy
    simpa [show S.card = 3 by decide] using hS_indep.card_le_indepNum
  obtain ⟨hle_theta, htheta_le⟩ := indepNum_and_lovaszTheta_le_lovaszRatioBound G hm_pos
  rw [hl1, hb1] at htheta_le
  have hind_eq : (G.indepNum : ℝ) = 3 :=
    le_antisymm (hle_theta.trans htheta_le) (by exact_mod_cast hind_ge)
  have htheta_eq : G.lovaszTheta = 3 := le_antisymm htheta_le (hind_eq ▸ hle_theta)
  exact ⟨hind_eq, htheta_eq, hl1, hl2, hl3, hb1, hb2, hb3,
    by rw [hb1, hb2]; norm_num, by rw [hb2, hb3]; norm_num⟩

/-- Small-$n_1$ sharpness witness on $K_2 \vee K_2 \simeq K_4$
(`(n₁, n₂, r₁, r₂) = (2, 2, 1, 1)`): all three closed-form ratio bounds coincide (`1`), showing
that the large-$n_1$ hypothesis in `join_ratio_bounds_strict_chain` is essential. -/
theorem top_fin_two_join_top_fin_two_equal_bounds :
    let G : SimpleGraph (Fin 2 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 2))
    lovaszRatioBound G = 1 ∧ haemersRatioBound G = 1 ∧ laplacianRatioBound G = 1 ∧
      betaOne 2 2 1 1 = 1 ∧ betaTwo 2 2 1 1 = 1 ∧ betaThree 2 2 1 1 = 1 := by
  intro G
  let iso : G ≃g (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)) :=
    ⟨Equiv.refl _, by rintro (u | u) (v | v) <;> simp [G]⟩
  have hb1 : betaOne 2 2 1 1 = 1 := by
    rw [betaOne_def]; dsimp only; push_cast
    rw [show ((1 : ℝ) - (1 : ℝ)) ^ 2 + 4 * (2 : ℝ) * (2 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hb2 : betaTwo 2 2 1 1 = 1 := by rw [betaTwo_def]; norm_num
  have hb3 : betaThree 2 2 1 1 = 1 := by rw [betaThree_apply]; norm_num
  rw [lovaszRatioBound_congr iso, haemersRatioBound_congr iso, laplacianRatioBound_congr iso]
  exact ⟨lovaszRatioBound_top, haemersRatioBound_top, laplacianRatioBound_top, hb1, hb2, hb3⟩

end ConcreteWitnesses

end Papers.arxiv_2603_07501
