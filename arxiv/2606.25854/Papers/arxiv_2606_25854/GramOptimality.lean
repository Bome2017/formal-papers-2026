module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplexTriangulation.General
public import Papers.arxiv_2606_25854.GramVariations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Gram Optimality Conditions, Boundary Counterexample, and Sphere Lifting

Gordan-lemma optimality conditions for simplex barycenter covering on the relative interior of
$\Delta_d$, a two-dimensional boundary counterexample showing necessity of $\lambda_i > 0$, and
lifting ball configurations in $(B^d)^{d+1}$ to spherical configurations in $(S^{d-1})^{d+1}$ for
`arXiv:2606.25854v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.minDistSq`, `Papers.arxiv_2606_25854.activeBarycenters`:
  minimum squared barycenter distance $\Phi(V, \lambda)$ and active barycenter set $A_0$.
- `Papers.arxiv_2606_25854.gram_optimality_conditions`,
  `Papers.arxiv_2606_25854.not_gram_optimality_first_moment_on_boundary`:
  zeroth-, first-, and second-moment optimality conditions and nonnegativity of $\tau_G$ for local
  maximizers on $U \cap \Delta_d$ with $\lambda_i > 0$, together with a global maximizer on
  $(S^1)^3 \times \Delta_2$ with $\lambda \in \partial \Delta_2$ refuting the first-moment
  identity without $\lambda_i > 0$.
- `Papers.arxiv_2606_25854.exists_spherical_configuration_minDistSq_ge`:
  lifting any configuration in $(B^d)^{d+1}$ to $(S^{d-1})^{d+1}$ without decreasing
  $\Phi(V, \lambda)$.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`):
  - `\label{lem:optimality_conditions}`: `minDistSq`, `activeBarycenters`,
    `gram_optimality_conditions`, `not_gram_optimality_first_moment_on_boundary`.
  - `\label{lem:sphere_to_ball}`: `exists_spherical_configuration_minDistSq_ge`.

## Formalization Notes

- `\label{lem:optimality_conditions}`: the literal statement assumes optimality over an open
  neighborhood of $\lambda$ in the subspace topology of $\Delta_d$ without excluding boundary
  points $\lambda \in \partial \Delta_d$. When $\lambda_i = 0$ for some $i$, variations
  $\lambda + t u \in \Delta_d$ require $u_i \ge 0$, so the first-moment identity
  $\sum_{\alpha \in A_0} w_\alpha (\lambda - \alpha) = 0$ can fail, as witnessed for $d = 2$ by
  `not_gram_optimality_first_moment_on_boundary`. Adding $\forall i,\, 0 < \lambda_i$ (which holds
  at the call site in Subcase 3c of `\label{lem:covering_without_repetitions}` where
  $0 < \lambda_i < 1/r$) restores the statement and proof; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter Topology
open scoped RealInnerProductSpace Matrix

/-! ### Minimum Squared Barycenter Distance and Active Barycenters -/

/-- Minimum squared Euclidean distance $\Phi(V, \lambda) = \min_{\alpha \in A}
\lVert V(\lambda - \alpha) \rVert^2$ from $V\lambda$ to the finite set $\{V\alpha : \alpha \in A\}$
of barycenters. -/
noncomputable def minDistSq {d : ℕ} (A : Finset (Fin (d + 1) → ℝ)) (hA : A.Nonempty)
    (v : Fin (d + 1) → EucSpace d) (lam : Fin (d + 1) → ℝ) : ℝ :=
  (A.image fun α ↦ ‖vertexComb v (lam - α)‖ ^ 2).min' (hA.image _)

theorem minDistSq_def {d : ℕ} (A : Finset (Fin (d + 1) → ℝ)) (hA : A.Nonempty)
    (v : Fin (d + 1) → EucSpace d) (lam : Fin (d + 1) → ℝ) :
    minDistSq A hA v lam =
      (A.image fun α ↦ ‖vertexComb v (lam - α)‖ ^ 2).min' (hA.image _) := by
  rfl

/-- Upper bound `minDistSq A hA v lam ≤ ‖vertexComb v (lam - α)‖ ^ 2` for every $\alpha \in A$. -/
theorem minDistSq_le {d : ℕ} {A : Finset (Fin (d + 1) → ℝ)} (hA : A.Nonempty)
    (v : Fin (d + 1) → EucSpace d) (lam : Fin (d + 1) → ℝ) {α : Fin (d + 1) → ℝ}
    (hα : α ∈ A) :
    minDistSq A hA v lam ≤ ‖vertexComb v (lam - α)‖ ^ 2 :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hα)

/-- Characterization of lower bounds on `minDistSq`. -/
theorem le_minDistSq_iff {d : ℕ} {A : Finset (Fin (d + 1) → ℝ)} (hA : A.Nonempty)
    (v : Fin (d + 1) → EucSpace d) (lam : Fin (d + 1) → ℝ) {c : ℝ} :
    c ≤ minDistSq A hA v lam ↔ ∀ α ∈ A, c ≤ ‖vertexComb v (lam - α)‖ ^ 2 := by
  rw [minDistSq_def, Finset.le_min'_iff]
  constructor
  · intro h α hα
    exact h _ (Finset.mem_image_of_mem _ hα)
  · intro h y hy
    rcases Finset.mem_image.mp hy with ⟨α, hα, rfl⟩
    exact h α hα

/-- Existence of a minimizer $\alpha \in A$ attaining `minDistSq A hA v lam`. -/
theorem exists_mem_eq_minDistSq {d : ℕ} (A : Finset (Fin (d + 1) → ℝ)) (hA : A.Nonempty)
    (v : Fin (d + 1) → EucSpace d) (lam : Fin (d + 1) → ℝ) :
    ∃ α ∈ A, ‖vertexComb v (lam - α)‖ ^ 2 = minDistSq A hA v lam := by
  have hmem := Finset.min'_mem (A.image fun α ↦ ‖vertexComb v (lam - α)‖ ^ 2) (hA.image _)
  rcases Finset.mem_image.mp hmem with ⟨α, hα, hval⟩
  exact ⟨α, hα, hval⟩

/-- Gram quadratic-form expression $\Phi(V, \lambda) = \min_{\alpha \in A}
(\lambda - \alpha)^\top G (\lambda - \alpha)$. -/
theorem minDistSq_eq_gram {d : ℕ} (A : Finset (Fin (d + 1) → ℝ)) (hA : A.Nonempty)
    (v : Fin (d + 1) → EucSpace d) (lam : Fin (d + 1) → ℝ) :
    minDistSq A hA v lam =
      (A.image fun α ↦ dotProduct (lam - α) (gramMatrix v *ᵥ (lam - α))).min' (hA.image _) := by
  simp_rw [minDistSq_def, norm_vertexComb_sq]

/-- Active barycenter coordinates $A_0 = \{\alpha \in A \mid \lVert V(\lambda - \alpha) \rVert^2
= \Phi(V, \lambda)\}$ attaining `minDistSq`. -/
noncomputable def activeBarycenters {d : ℕ} (A : Finset (Fin (d + 1) → ℝ)) (hA : A.Nonempty)
    (v : Fin (d + 1) → EucSpace d) (lam : Fin (d + 1) → ℝ) : Finset (Fin (d + 1) → ℝ) := by
  classical
  exact A.filter fun α ↦ ‖vertexComb v (lam - α)‖ ^ 2 = minDistSq A hA v lam

@[simp]
theorem mem_activeBarycenters_iff {d : ℕ} {A : Finset (Fin (d + 1) → ℝ)} {hA : A.Nonempty}
    {v : Fin (d + 1) → EucSpace d} {lam α : Fin (d + 1) → ℝ} :
    α ∈ activeBarycenters A hA v lam ↔
      α ∈ A ∧ ‖vertexComb v (lam - α)‖ ^ 2 = minDistSq A hA v lam := by
  classical
  change α ∈ A.filter (fun α ↦ ‖vertexComb v (lam - α)‖ ^ 2 = minDistSq A hA v lam) ↔ _
  exact Finset.mem_filter

/-- Every active barycenter belongs to $A$. -/
theorem activeBarycenters_subset {d : ℕ} (A : Finset (Fin (d + 1) → ℝ)) (hA : A.Nonempty)
    (v : Fin (d + 1) → EucSpace d) (lam : Fin (d + 1) → ℝ) :
    activeBarycenters A hA v lam ⊆ A := by
  intro α hα
  exact (mem_activeBarycenters_iff.mp hα).1

/-- The active barycenter set $A_0$ is nonempty whenever $A$ is nonempty. -/
theorem activeBarycenters_nonempty {d : ℕ} (A : Finset (Fin (d + 1) → ℝ)) (hA : A.Nonempty)
    (v : Fin (d + 1) → EucSpace d) (lam : Fin (d + 1) → ℝ) :
    (activeBarycenters A hA v lam).Nonempty := by
  obtain ⟨α, hα, heq⟩ := exists_mem_eq_minDistSq A hA v lam
  exact ⟨α, mem_activeBarycenters_iff.mpr ⟨hα, heq⟩⟩

/-! ### Gordan's Lemma and Moment Optimality Conditions -/

private theorem gordan_farkas {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {A₀ : Finset ι} (_hA₀ : A₀.Nonempty) (L : ι → E →ₗ[ℝ] ℝ)
    (hno : ¬ ∃ x : E, ∀ α ∈ A₀, 0 < L α x) :
    ∃ w : ι → ℝ,
      (∀ α ∈ A₀, 0 ≤ w α) ∧
      (∀ α ∉ A₀, w α = 0) ∧
      ∑ α ∈ A₀, w α = 1 ∧
      ∀ x : E, ∑ α ∈ A₀, w α * L α x = 0 := by
  classical
  let Φ : E →ₗ[ℝ] (A₀ → ℝ) := LinearMap.pi fun α : A₀ ↦ L α.1
  let U : Submodule ℝ (A₀ → ℝ) := LinearMap.range Φ
  let P : Set (A₀ → ℝ) := Set.pi Set.univ fun _ : A₀ ↦ Set.Ioi (0 : ℝ)
  have hP_conv : Convex ℝ P := convex_pi fun _ _ ↦ convex_Ioi 0
  have hP_open : IsOpen P := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  have hdisj : Disjoint P (U : Set (A₀ → ℝ)) := by
    rw [Set.disjoint_left]
    rintro y hyP ⟨x, rfl⟩
    exact hno ⟨x, fun α hα ↦ hyP ⟨α, hα⟩ trivial⟩
  obtain ⟨f, u, hfP, hfU⟩ := geometric_hahn_banach_open hP_conv hP_open U.convex hdisj
  have hu_le : u ≤ 0 := by
    simpa using hfU 0 U.zero_mem
  have hf_zero : ∀ y ∈ U, f y = 0 := by
    intro y hy
    by_contra hne
    let c : ℝ := (u - 1) / f y
    have hcy : u ≤ f (c • y) := hfU (c • y) (U.smul_mem c hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hcy
    linarith
  have hones_mem : (fun _ : A₀ ↦ (1 : ℝ)) ∈ P := fun _ _ ↦ zero_lt_one
  have hf_ones_neg : f (fun _ : A₀ ↦ (1 : ℝ)) < 0 := (hfP _ hones_mem).trans_le hu_le
  let g : A₀ → ℝ := fun α ↦ -f (Pi.single α 1)
  have hg_nonneg : ∀ α : A₀, 0 ≤ g α := by
    intro α
    simp only [g, Left.nonneg_neg_iff]
    by_contra hpos
    push Not at hpos
    let M : ℝ := (-f (fun _ : A₀ ↦ (1 : ℝ)) + 1) / f (Pi.single α 1)
    have hM_pos : 0 < M := div_pos (by linarith) hpos
    let z : A₀ → ℝ := (fun _ ↦ (1 : ℝ)) + M • Pi.single α 1
    have hzP : z ∈ P := by
      intro β _
      change 0 < z β
      simp only [z, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> linarith
    have hfz : f z < 0 := (hfP z hzP).trans_le hu_le
    have hfz_eq : f z = 1 := by
      simp only [z, map_add, map_smul, smul_eq_mul, M, div_mul_cancel₀ _ hpos.ne']
      ring
    linarith
  have hf_decomp : ∀ z : A₀ → ℝ, -f z = ∑ α : A₀, z α * g α := by
    intro z
    have hz_eq : z = ∑ α : A₀, z α • Pi.single α 1 := by
      ext β
      simp [Pi.single_apply]
    conv_lhs => rw [hz_eq, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [g, map_smul, smul_eq_mul]
  let S : ℝ := ∑ α : A₀, g α
  have hS_pos : 0 < S := by
    have h1 := hf_decomp (fun _ ↦ (1 : ℝ))
    simp only [one_mul] at h1
    change 0 < ∑ α : A₀, g α
    linarith
  let w : ι → ℝ := fun α ↦ if h : α ∈ A₀ then g ⟨α, h⟩ / S else 0
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro α hα
    simp only [w, hα, ↓reduceDIte]
    exact div_nonneg (hg_nonneg ⟨α, hα⟩) hS_pos.le
  · intro α hα
    simp [w, hα]
  · have hsum_w : ∑ α ∈ A₀, w α = (∑ α : A₀, g α) / S := by
      rw [← Finset.sum_coe_sort A₀, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [w, α.2]
    rw [hsum_w, div_self hS_pos.ne']
  · intro x
    have hx0 : ∑ α : A₀, L α.1 x * g α = 0 := by
      have h := hf_decomp (Φ x)
      simp only [Φ, LinearMap.pi_apply] at h
      rw [← h, hf_zero (Φ x) ⟨x, rfl⟩, neg_zero]
    have hsum_wx : ∑ α ∈ A₀, w α * L α x = (∑ α : A₀, L α.1 x * g α) / S := by
      rw [← Finset.sum_coe_sort A₀, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [w, α.2, ↓reduceDIte]
      ring
    rw [hsum_wx, hx0, zero_div]

private def offDiagBasis {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q ↦ if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then 1 else 0

private theorem isSymm_offDiagBasis {n : ℕ} (i j : Fin n) :
    (offDiagBasis i j).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, offDiagBasis, Matrix.of_apply]
  by_cases h : (q = i ∧ p = j) ∨ (q = j ∧ p = i)
  · have h' : (p = i ∧ q = j) ∨ (p = j ∧ q = i) := by tauto
    simp [h, h']
  · have h' : ¬ ((p = i ∧ q = j) ∨ (p = j ∧ q = i)) := by tauto
    simp [h, h']

private theorem diag_offDiagBasis {n : ℕ} {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    offDiagBasis i j k k = 0 := by
  simp only [offDiagBasis, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
  rintro (⟨rfl, hkj⟩ | ⟨rfl, hki⟩)
  · exact hij hkj
  · exact hij hki.symm

private theorem sum_offDiagBasis_mul_symm {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    (∑ p : Fin n, ∑ q : Fin n, offDiagBasis i j p q * M p q) = 2 * M i j := by
  have hp_eq : ∀ p : Fin n,
      (∑ q : Fin n, offDiagBasis i j p q * M p q) =
        (if p = i then M i j else 0) + (if p = j then M j i else 0) := by
    intro p
    by_cases hpi : p = i
    · subst hpi
      rw [Finset.sum_eq_single j]
      · simp [offDiagBasis, hij]
      · intro q _ hqj
        simp [offDiagBasis, hij, hqj]
      · intro hj'
        exact (hj' (Finset.mem_univ j)).elim
    · by_cases hpj : p = j
      · subst hpj
        rw [Finset.sum_eq_single i]
        · simp [offDiagBasis, hpi]
        · intro q _ hqi
          simp [offDiagBasis, hpi, hqi]
        · intro hi'
          exact (hi' (Finset.mem_univ i)).elim
      · rw [Finset.sum_eq_zero]
        · simp [hpi, hpj]
        · intro q _
          simp [offDiagBasis, hpi, hpj]
  simp_rw [hp_eq, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hji : M j i = M i j := by
    simpa [Matrix.transpose_apply] using congr_fun₂ hM i j
  linarith

private theorem dotProduct_offDiagBasis_mulVec {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → ℝ) :
    dotProduct x (offDiagBasis i j *ᵥ x) = 2 * x i * x j := by
  have hsymm : (Matrix.vecMulVec x x).IsSymm := by
    ext p q
    simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
  have heq :
      dotProduct x (offDiagBasis i j *ᵥ x) =
        ∑ p : Fin n, ∑ q : Fin n, offDiagBasis i j p q * Matrix.vecMulVec x x p q := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [heq, sum_offDiagBasis_mul_symm hij hsymm, Matrix.vecMulVec_apply]
  ring

/-- Let $A \subset \Delta_d$ be finite and nonempty, $v \in (S^{d-1})^{d+1}$ ($d \ge 1$) be
affinely independent, and $\lambda \in \Delta_d$ satisfy $\lambda_i > 0$ for all $i$. If
$(v, \lambda)$ maximizes $\Phi(v', \mu)$ over all $v' \in (S^{d-1})^{d+1}$ and all
$\mu \in U \cap \Delta_d$ for an open neighborhood $U$ of $\lambda$, with
$\Phi^* = \Phi(v, \lambda) > 0$, then there exist nonnegative weights $w$ supported on the active
set $A_0$ satisfying the zeroth-, first-, and second-moment identities, and $\tau_G$ has
nonnegative coordinates. -/
theorem gram_optimality_conditions {d : ℕ} (hd : 1 ≤ d)
    {A : Finset (Fin (d + 1) → ℝ)} (hA : A.Nonempty)
    (hA_simplex : (A : Set (Fin (d + 1) → ℝ)) ⊆ Geometry.stdSimplex d)
    {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1) (hv : AffineIndependent ℝ v)
    {lam : Fin (d + 1) → ℝ} (hlam : lam ∈ Geometry.stdSimplex d)
    (hlam_pos : ∀ i, 0 < lam i)
    {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U) (hlamU : lam ∈ U)
    (hmax : ∀ μ ∈ U ∩ Geometry.stdSimplex d,
      ∀ v' : Fin (d + 1) → EucSpace d, (∀ i, ‖v' i‖ = 1) →
        minDistSq A hA v' μ ≤ minDistSq A hA v lam)
    (hpos : 0 < minDistSq A hA v lam) :
    (∃ w : (Fin (d + 1) → ℝ) → ℝ,
      (∀ α ∈ activeBarycenters A hA v lam, 0 ≤ w α) ∧
      (∀ α ∉ activeBarycenters A hA v lam, w α = 0) ∧
      ∑ α ∈ activeBarycenters A hA v lam, w α = 1 ∧
      ∑ α ∈ activeBarycenters A hA v lam, w α • (lam - α) = 0 ∧
      ∑ α ∈ activeBarycenters A hA v lam, w α • Matrix.vecMulVec (lam - α) (lam - α) =
        minDistSq A hA v lam • (Matrix.diagonal (tauVec hv) -
          Matrix.vecMulVec (tauVec hv) (tauVec hv))) ∧
    (∀ i : Fin (d + 1), 0 ≤ tauVec hv i) := by
  have hlam_sum : ∑ i, lam i = 1 := (Geometry.mem_stdSimplex_iff.mp hlam).2
  let Φstar := minDistSq A hA v lam
  let A₀ := activeBarycenters A hA v lam
  let τ := tauVec hv
  let G := gramMatrix v
  have hG_symm : G.IsSymm := isSymm_gramMatrix v
  let ℋ : Submodule ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :=
    { carrier := {H | H.IsSymm ∧ (∀ i, H i i = 0) ∧ dotProduct τ (H *ᵥ τ) = 0}
      zero_mem' := ⟨Matrix.isSymm_zero, fun _ ↦ rfl, by simp⟩
      add_mem' := fun ⟨hs₁, hd₁, ht₁⟩ ⟨hs₂, hd₂, ht₂⟩ ↦
        ⟨hs₁.add hs₂, fun i ↦ by simp [hd₁ i, hd₂ i], by
          simp [Matrix.add_mulVec, dotProduct_add, ht₁, ht₂]⟩
      smul_mem' := fun c _ ⟨hs, hd, ht⟩ ↦
        ⟨hs.smul c, fun i ↦ by simp [hd i], by simp [Matrix.smul_mulVec, dotProduct_smul, ht]⟩ }
  let 𝒰 : Submodule ℝ (Fin (d + 1) → ℝ) :=
    { carrier := {u | ∑ i, u i = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} hu₁ hu₂ ↦ by
        change ∑ i, a i = 0 at hu₁
        change ∑ i, b i = 0 at hu₂
        change ∑ i, (a + b) i = 0
        simp [Finset.sum_add_distrib, hu₁, hu₂]
      smul_mem' := fun c {a} hu ↦ by
        change ∑ i, a i = 0 at hu
        change ∑ i, (c • a) i = 0
        simp [← Finset.mul_sum, hu] }
  let L : (Fin (d + 1) → ℝ) → (ℋ × 𝒰) →ₗ[ℝ] ℝ := fun α ↦
    { toFun := fun p ↦
        dotProduct (lam - α) (p.1.1 *ᵥ (lam - α)) + 2 * dotProduct p.2.1 (G *ᵥ (lam - α))
      map_add' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_add, Submodule.coe_add, Matrix.add_mulVec, dotProduct_add,
          Prod.snd_add, add_dotProduct]
        ring
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Submodule.coe_smul_of_tower, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, Prod.smul_snd, smul_dotProduct, RingHom.id_apply]
        ring }
  have hno_pos : ¬ ∃ p : ℋ × 𝒰, ∀ α ∈ A₀, 0 < L α p := by
    rintro ⟨⟨⟨H, hH_symm, hH_diag, hH_tau⟩, ⟨u, hu_sum⟩⟩, hL_pos⟩
    change ∑ i, u i = 0 at hu_sum
    obtain ⟨γ, _, hγ0, hγ_unit, hγ_deriv⟩ :=
      (gram_variations_iff hd hunit hv hH_symm).mpr ⟨hH_diag, hH_tau⟩
    have hγ_entry : ∀ i j, HasDerivAt (fun t ↦ gramMatrix (γ t) i j) (H i j) 0 := fun i j ↦
      (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hγ_deriv) i)) j
    let μ : ℝ → Fin (d + 1) → ℝ := fun t ↦ lam + t • u
    have hμ_simplex : ∀ᶠ t in nhds (0 : ℝ), μ t ∈ Geometry.stdSimplex d := by
      have hcoord : ∀ i : Fin (d + 1), ∀ᶠ t in nhds (0 : ℝ), 0 ≤ μ t i := by
        intro i
        have hcont : ContinuousAt (fun t : ℝ ↦ lam i + t * u i) 0 :=
          continuousAt_const.add (continuousAt_id.mul continuousAt_const)
        have h0 : 0 < lam i + (0 : ℝ) * u i := by simpa using hlam_pos i
        filter_upwards [hcont.eventually (eventually_gt_nhds h0)] with t ht
        exact ht.le
      rw [← Filter.eventually_all] at hcoord
      filter_upwards [hcoord] with t ht
      rw [Geometry.mem_stdSimplex_iff]
      refine ⟨ht, ?_⟩
      simp only [μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hlam_sum, hu_sum, mul_zero, add_zero]
    have hμ_U : ∀ᶠ t in nhds (0 : ℝ), μ t ∈ U := by
      have hcont : ContinuousAt μ 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : U ∈ nhds (μ 0) := by simpa [μ] using hU.mem_nhds hlamU
      exact hcont.eventually h0
    have hα_deriv : ∀ α : Fin (d + 1) → ℝ,
        HasDerivAt (fun t ↦ ‖vertexComb (γ t) (μ t - α)‖ ^ 2)
          (L α (⟨H, hH_symm, hH_diag, hH_tau⟩, ⟨u, hu_sum⟩)) 0 := by
      intro α
      let r := lam - α
      have hfn_eq :
          (fun t ↦ ‖vertexComb (γ t) (μ t - α)‖ ^ 2) =
            fun t ↦ ∑ i, ∑ j, (r i + t * u i) * gramMatrix (γ t) i j * (r j + t * u j) := by
        ext t
        rw [norm_vertexComb_sq]
        simp only [dotProduct, Matrix.mulVec, μ, r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfn_eq]
      have hterm : ∀ i j : Fin (d + 1),
          HasDerivAt (fun t ↦ (r i + t * u i) * gramMatrix (γ t) i j * (r j + t * u j))
            (u i * G i j * r j + r i * H i j * r j + r i * G i j * u j) 0 := by
        intro i j
        have hli := ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (r i)
        have hlj := ((hasDerivAt_id (0 : ℝ)).mul_const (u j)).const_add (r j)
        have hprod := (hli.mul (hγ_entry i j)).mul hlj
        have hGij : gramMatrix (γ 0) i j = G i j := by rw [hγ0]
        convert hprod using 1
        · rfl
        · change u i * G i j * r j + r i * H i j * r j + r i * G i j * u j =
            ((1 * u i) * gramMatrix (γ 0) i j + (r i + 0 * u i) * H i j) * (r j + 0 * u j) +
              ((r i + 0 * u i) * gramMatrix (γ 0) i j) * (1 * u j)
          rw [hGij]
          ring
      have hsum_deriv :
          HasDerivAt (fun t ↦ ∑ i, ∑ j, (r i + t * u i) * gramMatrix (γ t) i j * (r j + t * u j))
            (∑ i, ∑ j, (u i * G i j * r j + r i * H i j * r j + r i * G i j * u j)) 0 :=
        HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j
      have hval_eq :
          (∑ i, ∑ j, (u i * G i j * r j + r i * H i j * r j + r i * G i j * u j)) =
            L α (⟨H, hH_symm, hH_diag, hH_tau⟩, ⟨u, hu_sum⟩) := by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec, Finset.mul_sum,
          r, Pi.sub_apply]
        simp_rw [Finset.sum_add_distrib]
        have hsymm_sum :
            (∑ x, ∑ x_1, (lam x - α x) * G x x_1 * u x_1) =
              ∑ x, ∑ x_1, u x * (G x x_1 * (lam x_1 - α x_1)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hGji : G j i = G i j := by
            simpa [Matrix.transpose_apply] using congr_fun₂ hG_symm i j
          rw [hGji]
          ring
        rw [hsymm_sum]
        have h1 :
            (∑ x, ∑ x_1, u x * G x x_1 * (lam x_1 - α x_1)) =
              ∑ x, ∑ x_1, u x * (G x x_1 * (lam x_1 - α x_1)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 :
            (∑ x, ∑ x_1, (lam x - α x) * H x x_1 * (lam x_1 - α x_1)) =
              ∑ x, ∑ x_1, (lam x - α x) * (H x x_1 * (lam x_1 - α x_1)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, h2]
        have htwo :
            (∑ x, ∑ x_1, 2 * (u x * (G x x_1 * (lam x_1 - α x_1)))) =
              2 * ∑ x, ∑ x_1, u x * (G x x_1 * (lam x_1 - α x_1)) := by
          simp_rw [← Finset.mul_sum]
        rw [htwo]
        ring
      rwa [hval_eq] at hsum_deriv
    have hα_gt : ∀ α ∈ A, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Φstar < ‖vertexComb (γ t) (μ t - α)‖ ^ 2 := by
      intro α hα
      by_cases hact : α ∈ A₀
      · have hc_pos := hL_pos α hact
        have hf0 : ‖vertexComb (γ 0) (μ 0 - α)‖ ^ 2 = Φstar := by
          simpa [hγ0, μ, A₀, Φstar] using (mem_activeBarycenters_iff.mp hact).2
        have hslope := (hα_deriv α).tendsto_slope_zero_right
        have hev := hslope.eventually (eventually_gt_nhds hc_pos)
        filter_upwards [hev, self_mem_nhdsWithin] with t ht ht_pos
        simp only [smul_eq_mul, inv_mul_eq_div, zero_add] at ht
        rw [hf0] at ht
        have hnum : 0 < ‖vertexComb (γ t) (μ t - α)‖ ^ 2 - Φstar :=
          (div_pos_iff_of_pos_right ht_pos).mp ht
        linarith
      · have hle : Φstar ≤ ‖vertexComb v (lam - α)‖ ^ 2 := minDistSq_le hA v lam hα
        have hne : ‖vertexComb v (lam - α)‖ ^ 2 ≠ Φstar := fun heq ↦
          hact (mem_activeBarycenters_iff.mpr ⟨hα, heq⟩)
        have hlt0 : Φstar < ‖vertexComb (γ 0) (μ 0 - α)‖ ^ 2 := by
          simpa [hγ0, μ] using lt_of_le_of_ne hle hne.symm
        have hcont := (hα_deriv α).continuousAt.eventually (eventually_gt_nhds hlt0)
        exact nhdsWithin_le_nhds hcont
    rw [← Finset.eventually_all] at hα_gt
    have hall := hα_gt.and (nhdsWithin_le_nhds (hγ_unit.and (hμ_U.and hμ_simplex)))
    obtain ⟨t, ht_gt, ht_unit, ht_U, ht_simp⟩ := hall.exists
    obtain ⟨α_min, hα_min, hmin_eq⟩ := exists_mem_eq_minDistSq A hA (γ t) (μ t)
    have hlt_min : Φstar < minDistSq A hA (γ t) (μ t) := by
      rw [← hmin_eq]
      exact ht_gt α_min hα_min
    have hle_max : minDistSq A hA (γ t) (μ t) ≤ Φstar :=
      hmax (μ t) ⟨ht_U, ht_simp⟩ (γ t) ht_unit
    linarith
  obtain ⟨w, hw_nonneg, hw_supp, hw_sum, hw_orth⟩ :=
    gordan_farkas (activeBarycenters_nonempty A hA v lam) L hno_pos
  -- Step 2: First moment m₁ = 0
  let m₁ : Fin (d + 1) → ℝ := ∑ α ∈ A₀, w α • (lam - α)
  have hm₁_orth : ∀ u : Fin (d + 1) → ℝ, ∑ i, u i = 0 → dotProduct u (G *ᵥ m₁) = 0 := by
    intro u hu
    have h0 := hw_orth (0, ⟨u, hu⟩)
    have hexp :
        (∑ α ∈ A₀, w α * L α (0, ⟨u, hu⟩)) = 2 * dotProduct u (G *ᵥ m₁) := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, Matrix.zero_mulVec,
        dotProduct_zero, zero_add, m₁, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
        dotProduct_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    linarith
  have hGm₁_const : G *ᵥ m₁ = (G *ᵥ m₁) 0 • onesVec d := by
    ext i
    let u : Fin (d + 1) → ℝ := Pi.single i 1 - Pi.single 0 1
    have hu_sum : ∑ k, u k = 0 := by simp [u]
    have hdu := hm₁_orth u hu_sum
    have hdu_eval : (G *ᵥ m₁) i - (G *ᵥ m₁) 0 = 0 := by
      simpa [u, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply] using hdu
    rw [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
    linarith
  have hGm₁_zero : G *ᵥ m₁ = 0 := by
    have h1 : dotProduct τ (G *ᵥ m₁) = 0 := by
      have hsym : dotProduct τ (G *ᵥ m₁) = dotProduct (G *ᵥ τ) m₁ := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG_symm.eq]
      rw [hsym, gramMatrix_mulVec_tauVec hv, zero_dotProduct]
    rw [hGm₁_const] at h1
    simp only [dotProduct, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      ← Finset.sum_mul] at h1
    rw [sum_tauVec hv, one_mul] at h1
    rw [hGm₁_const, h1, zero_smul]
  have hm₁_sum : ∑ i, m₁ i = 0 := by
    simp only [m₁, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα_sum : ∑ i, α i = 1 :=
      (Geometry.mem_stdSimplex_iff.mp (hA_simplex (activeBarycenters_subset A hA v lam hα))).2
    simp [← Finset.mul_sum, Finset.sum_sub_distrib, hlam_sum, hα_sum]
  have hm₁_zero : m₁ = 0 := by
    have hmem := (ker_gramMatrix_eq_span_tauVec hv m₁).mp hGm₁_zero
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hcsum : c = 0 := by
      have hs := congr_arg (fun x : Fin (d + 1) → ℝ ↦ ∑ i, x i) hc
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_tauVec hv, mul_one,
        hm₁_sum] at hs
      exact hs
    rw [← hc, hcsum, zero_smul]
  -- Step 3: Second moment M₂ = Φstar • (diagonal τ - vecMulVec τ τ)
  let M₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    ∑ α ∈ A₀, w α • Matrix.vecMulVec (lam - α) (lam - α)
  have hM₂_apply : ∀ i j, M₂ i j = ∑ α ∈ A₀, w α * (lam i - α i) * (lam j - α j) := by
    intro i j
    simp only [M₂, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
      smul_eq_mul, mul_assoc]
  have hM₂_symm : M₂.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, hM₂_apply]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  have hM₂_orth : ∀ H ∈ ℋ, ∑ i, ∑ j, H i j * M₂ i j = 0 := by
    intro H hH
    have h0 := hw_orth (⟨H, hH⟩, 0)
    have hL_eval : ∀ α, L α (⟨H, hH⟩, 0) =
        ∑ i, ∑ j, (lam i - α i) * (H i j * (lam j - α j)) := by
      intro α
      change dotProduct (lam - α) (H *ᵥ (lam - α)) +
        2 * dotProduct (0 : Fin (d + 1) → ℝ) (G *ᵥ (lam - α)) = _
      rw [zero_dotProduct, mul_zero, add_zero]
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    have hexp :
        (∑ α ∈ A₀, w α * L α (⟨H, hH⟩, 0)) = ∑ i, ∑ j, H i j * M₂ i j := by
      simp_rw [hL_eval, hM₂_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
    linarith
  obtain ⟨i₀, j₀, hij₀, hτi₀, hτj₀⟩ := exists_two_tauVec_ne_zero hunit hv
  have hprod₀ : τ i₀ * τ j₀ ≠ 0 := mul_ne_zero hτi₀ hτj₀
  let μ_val : ℝ := M₂ i₀ j₀ / (τ i₀ * τ j₀)
  have hM₂_off : ∀ {i j : Fin (d + 1)}, i ≠ j → M₂ i j = μ_val * (τ i * τ j) := by
    intro i j hij
    let H_test : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      (τ i₀ * τ j₀) • offDiagBasis i j - (τ i * τ j) • offDiagBasis i₀ j₀
    have hH_mem : H_test ∈ ℋ := by
      refine ⟨((isSymm_offDiagBasis i j).smul _).sub ((isSymm_offDiagBasis i₀ j₀).smul _),
        fun k ↦ by simp [H_test, diag_offDiagBasis hij k, diag_offDiagBasis hij₀ k], ?_⟩
      simp only [H_test, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, dotProduct_offDiagBasis_mulVec hij, dotProduct_offDiagBasis_mulVec hij₀]
      ring
    have horth_test := hM₂_orth H_test hH_mem
    have hexp :
        (∑ p, ∑ q, H_test p q * M₂ p q) =
          (τ i₀ * τ j₀) * (2 * M₂ i j) - (τ i * τ j) * (2 * M₂ i₀ j₀) := by
      simp only [H_test, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [sum_offDiagBasis_mul_symm hij hM₂_symm, sum_offDiagBasis_mul_symm hij₀ hM₂_symm]
    rw [hexp] at horth_test
    have h1 : M₂ i j * (τ i₀ * τ j₀) = M₂ i₀ j₀ * (τ i * τ j) := by linarith
    calc
      M₂ i j = (M₂ i j * (τ i₀ * τ j₀)) / (τ i₀ * τ j₀) := (mul_div_cancel_right₀ _ hprod₀).symm
      _ = (M₂ i₀ j₀ * (τ i * τ j)) / (τ i₀ * τ j₀) := by rw [h1]
      _ = μ_val * (τ i * τ j) := mul_div_right_comm _ _ _
  have hM₂_row_sum : ∀ i, ∑ j, M₂ i j = 0 := by
    intro i
    simp_rw [hM₂_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα_sum : ∑ j, α j = 1 :=
      (Geometry.mem_stdSimplex_iff.mp (hA_simplex (activeBarycenters_subset A hA v lam hα))).2
    simp [← Finset.mul_sum, Finset.sum_sub_distrib, hlam_sum, hα_sum]
  have hM₂_diag_form : M₂ = (-μ_val) • (Matrix.diagonal τ - Matrix.vecMulVec τ τ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hrow := hM₂_row_sum i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
      have herase :
          (∑ j ∈ Finset.univ.erase i, M₂ i j) =
            ∑ j ∈ Finset.univ.erase i, μ_val * (τ i * τ j) :=
        Finset.sum_congr rfl fun j hj ↦ hM₂_off (Finset.ne_of_mem_erase hj).symm
      rw [herase, ← Finset.mul_sum, ← Finset.mul_sum] at hrow
      have hτ_erase : ∑ j ∈ Finset.univ.erase i, τ j = 1 - τ i := by
        have hs := sum_tauVec hv
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
        linarith
      rw [hτ_erase] at hrow
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.vecMulVec_apply, smul_eq_mul]
      linarith
    · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.vecMulVec_apply, smul_eq_mul]
      rw [hM₂_off hij]
      ring
  have hμ_eq : -μ_val = Φstar := by
    have htr_lhs : ∑ i, ∑ j, G i j * M₂ i j = Φstar := by
      simp_rw [hM₂_apply, Finset.mul_sum]
      have hswap :
          (∑ i, ∑ j, ∑ α ∈ A₀, G i j * (w α * (lam i - α i) * (lam j - α j))) =
            ∑ α ∈ A₀, w α * dotProduct (lam - α) (G *ᵥ (lam - α)) := by
        symm
        simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hswap]
      have hact_val : ∀ α ∈ A₀, dotProduct (lam - α) (G *ᵥ (lam - α)) = Φstar := by
        intro α hα
        rw [← norm_vertexComb_sq]
        exact (mem_activeBarycenters_iff.mp hα).2
      have hsum_act :
          (∑ α ∈ A₀, w α * dotProduct (lam - α) (G *ᵥ (lam - α))) =
            ∑ α ∈ A₀, w α * Φstar :=
        Finset.sum_congr rfl fun α hα ↦ by rw [hact_val α hα]
      rw [hsum_act, ← Finset.sum_mul, hw_sum, one_mul]
    have htr_rhs : ∑ i, ∑ j, G i j * M₂ i j = -μ_val := by
      rw [hM₂_diag_form]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      have hexp :
          (∑ i, ∑ j, G i j * (-μ_val * (Matrix.diagonal τ i j - τ i * τ j))) =
            (-μ_val) * ((∑ i, ∑ j, G i j * Matrix.diagonal τ i j) -
              dotProduct τ (G *ᵥ τ)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp, gramMatrix_mulVec_tauVec hv, dotProduct_zero, sub_zero]
      have hdiag_G : (∑ i, ∑ j, G i j * Matrix.diagonal τ i j) = 1 := by
        have h1 : ∀ i, (∑ j, G i j * Matrix.diagonal τ i j) = G i i * τ i := by
          intro i
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            simp [Matrix.diagonal_apply_ne _ hji.symm]
          · intro hi'
            exact (hi' (Finset.mem_univ i)).elim
        simp_rw [h1]
        have hGii : ∀ i, G i i = 1 := fun i ↦ by
          dsimp only [G]
          rw [gramMatrix_apply, real_inner_self_eq_norm_sq, hunit i, one_pow]
        simp_rw [hGii, one_mul]
        exact sum_tauVec hv
      rw [hdiag_G, mul_one]
    linarith
  have hM₂_final : M₂ = Φstar • (Matrix.diagonal τ - Matrix.vecMulVec τ τ) := by
    rw [hM₂_diag_form, hμ_eq]
  -- Step 4: Nonnegativity of τ
  have hτ_nonneg : ∀ i : Fin (d + 1), 0 ≤ τ i := by
    intro i
    have hdiag_nonneg : 0 ≤ M₂ i i := by
      rw [hM₂_apply]
      refine Finset.sum_nonneg fun α hα ↦ ?_
      have hwα := hw_nonneg α hα
      nlinarith [sq_nonneg (lam i - α i)]
    have hdiag_eq : M₂ i i = Φstar * (τ i * (1 - τ i)) := by
      have h := congr_fun₂ hM₂_final i i
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.vecMulVec_apply, smul_eq_mul] at h
      linarith
    rw [hdiag_eq] at hdiag_nonneg
    have hprod_nonneg : 0 ≤ τ i * (1 - τ i) :=
      nonneg_of_mul_nonneg_right hdiag_nonneg hpos
    by_contra hneg
    push Not at hneg
    nlinarith
  exact ⟨⟨w, hw_nonneg, hw_supp, hw_sum, hm₁_zero, hM₂_final⟩, hτ_nonneg⟩

/-! ### Two-Dimensional Boundary Counterexample -/

/-- On $S^1 \subset \mathbb{R}^2$, there exist an affinely independent configuration
$v = ((1, 0), (0, 1), (-1, 0))$, a singleton $A = \{(0, 0, 1)\} \subset \Delta_2$, and a boundary
point $\lambda = (1, 0, 0) \in \partial \Delta_2$ such that $(v, \lambda)$ globally maximizes
$\Phi(v', \mu)$ over all $v' \in (S^1)^3$ and all $\mu \in \Delta_2$ with
$\Phi(v, \lambda) = 4 > 0$, yet no weights $w$ on $A_0$ satisfy $\sum_{\alpha \in A_0} w_\alpha = 1$
and $\sum_{\alpha \in A_0} w_\alpha (\lambda - \alpha) = 0$. -/
theorem not_gram_optimality_first_moment_on_boundary :
    ∃ (A : Finset (Fin 3 → ℝ)) (hA : A.Nonempty) (v : Fin 3 → EucSpace 2) (lam : Fin 3 → ℝ),
      (A : Set (Fin 3 → ℝ)) ⊆ Geometry.stdSimplex 2 ∧
      (∀ i, ‖v i‖ = 1) ∧
      AffineIndependent ℝ v ∧
      lam ∈ Geometry.stdSimplex 2 ∧
      (∀ μ ∈ Geometry.stdSimplex 2, ∀ v' : Fin 3 → EucSpace 2, (∀ i, ‖v' i‖ = 1) →
        minDistSq A hA v' μ ≤ minDistSq A hA v lam) ∧
      0 < minDistSq A hA v lam ∧
      ¬ ∃ w : (Fin 3 → ℝ) → ℝ,
        ∑ α ∈ activeBarycenters A hA v lam, w α = 1 ∧
        ∑ α ∈ activeBarycenters A hA v lam, w α • (lam - α) = 0 := by
  let e₀ : EucSpace 2 := WithLp.toLp 2 (Pi.single 0 1)
  let e₁ : EucSpace 2 := WithLp.toLp 2 (Pi.single 1 1)
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [e₀, Pi.single_apply]
    nlinarith [norm_nonneg e₀]
  have he₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [e₁, Pi.single_apply]
    nlinarith [norm_nonneg e₁]
  let v : Fin 3 → EucSpace 2 := ![e₀, e₁, -e₀]
  let α₀ : Fin 3 → ℝ := ![0, 0, 1]
  let lam : Fin 3 → ℝ := ![1, 0, 0]
  let A : Finset (Fin 3 → ℝ) := {α₀}
  have hA : A.Nonempty := Finset.singleton_nonempty α₀
  have hv_unit : ∀ i : Fin 3, ‖v i‖ = 1 := by
    intro i
    fin_cases i <;> simp [v, he₀, he₁]
  have hv_aff : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_of_fintype]
    intro c hc_sum hc_vsub
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hc_sum (0 : EucSpace 2),
      Finset.weightedVSubOfPoint_apply] at hc_vsub
    simp only [vsub_eq_sub, sub_zero, Fin.sum_univ_three] at hc_sum hc_vsub
    have hc0_eq : c 0 + -c 2 = 0 := by
      simpa [v, e₀, e₁] using congr_arg (fun x : EucSpace 2 ↦ x.ofLp 0) hc_vsub
    have hc1_eq : c 1 = 0 := by
      simpa [v, e₀, e₁] using congr_arg (fun x : EucSpace 2 ↦ x.ofLp 1) hc_vsub
    have hc0 : c 0 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    intro i
    fin_cases i
    · exact hc0
    · exact hc1_eq
    · exact hc2
  have hA_simp : (A : Set (Fin 3 → ℝ)) ⊆ Geometry.stdSimplex 2 := by
    intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    rw [Geometry.mem_stdSimplex_iff]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [α₀]
    · simp [Fin.sum_univ_three, α₀]
  have hlam_simp : lam ∈ Geometry.stdSimplex 2 := by
    rw [Geometry.mem_stdSimplex_iff]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [lam]
    · simp [Fin.sum_univ_three, lam]
  have hval_opt : minDistSq A hA v lam = 4 := by
    simp only [minDistSq_def, A, Finset.image_singleton, Finset.min'_singleton]
    have hcomb : vertexComb v (lam - α₀) = (2 : ℝ) • e₀ := by
      ext k
      rw [vertexComb_apply, Fin.sum_univ_three]
      simp [lam, α₀, v]
      ring
    rw [hcomb, norm_smul, Real.norm_eq_abs, he₀]
    norm_num
  refine ⟨A, hA, v, lam, hA_simp, hv_unit, hv_aff, hlam_simp, ?_, by linarith, ?_⟩
  · intro μ hμ v' hv'
    rw [hval_opt]
    simp only [minDistSq_def, A, Finset.image_singleton, Finset.min'_singleton]
    obtain ⟨hμ_nonneg, hμ_sum'⟩ := Geometry.mem_stdSimplex_iff.mp hμ
    have hμ0 : 0 ≤ μ 0 := hμ_nonneg 0
    have hμ1 : 0 ≤ μ 1 := hμ_nonneg 1
    have hμ2 : 0 ≤ μ 2 := hμ_nonneg 2
    have hμ_sum : μ 0 + μ 1 + μ 2 = 1 := by simpa [Fin.sum_univ_three] using hμ_sum'
    have hnorm_le : ‖vertexComb v' (μ - α₀)‖ ≤ 2 := by
      calc
        ‖vertexComb v' (μ - α₀)‖ = ‖∑ i : Fin 3, (μ i - α₀ i) • v' i‖ := by
          rw [vertexComb_apply]
          rfl
        _ ≤ ∑ i : Fin 3, ‖(μ i - α₀ i) • v' i‖ := norm_sum_le _ _
        _ = ∑ i : Fin 3, |μ i - α₀ i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, hv' i, mul_one]
        _ = |μ 0 - 0| + |μ 1 - 0| + |μ 2 - 1| := by simp [Fin.sum_univ_three, α₀]
        _ ≤ 2 := by
          rw [sub_zero, sub_zero, abs_of_nonneg hμ0, abs_of_nonneg hμ1,
            abs_of_nonpos (by linarith)]
          linarith
    nlinarith [norm_nonneg (vertexComb v' (μ - α₀))]
  · rintro ⟨w, hw_sum, hw_first⟩
    have hcoord0 := congr_fun hw_first 0
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
      at hcoord0
    have heq_sum :
        (∑ α ∈ activeBarycenters A hA v lam, w α * (lam 0 - α 0)) =
          ∑ α ∈ activeBarycenters A hA v lam, w α := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hαA := activeBarycenters_subset A hA v lam hα
      rw [Finset.mem_singleton] at hαA
      subst hαA
      simp [lam, α₀]
    rw [heq_sum, hw_sum] at hcoord0
    norm_num at hcoord0

/-! ### Lifting Ball Configurations to Spherical Configurations -/

/-- For any $d \ge 1$, finite nonempty $A \subset \Delta_d$, ball configuration
$v \in (B^d)^{d+1}$ ($\lVert v_i \rVert \le 1$), and $\lambda \in \Delta_d$, there exists a
spherical configuration $u \in (S^{d-1})^{d+1}$ ($\lVert u_i \rVert = 1$) such that
$\Phi(v, \lambda) \le \Phi(u, \lambda)$. -/
theorem exists_spherical_configuration_minDistSq_ge {d : ℕ} (hd : 1 ≤ d)
    {A : Finset (Fin (d + 1) → ℝ)} (hA : A.Nonempty)
    (hA_simplex : (A : Set (Fin (d + 1) → ℝ)) ⊆ Geometry.stdSimplex d)
    (v : Fin (d + 1) → EucSpace d) (hv_ball : ∀ i, ‖v i‖ ≤ 1)
    {lam : Fin (d + 1) → ℝ} (hlam : lam ∈ Geometry.stdSimplex d) :
    ∃ u : Fin (d + 1) → EucSpace d,
      (∀ i, ‖u i‖ = 1) ∧ minDistSq A hA v lam ≤ minDistSq A hA u lam := by
  have hlam_sum : ∑ i, lam i = 1 := (Geometry.mem_stdSimplex_iff.mp hlam).2
  let t : Fin (d + 1) → ℝ := fun i ↦ Real.sqrt (1 - ‖v i‖ ^ 2)
  have ht_sq : ∀ i, t i ^ 2 = 1 - ‖v i‖ ^ 2 := by
    intro i
    apply Real.sq_sqrt
    nlinarith [hv_ball i, norm_nonneg (v i)]
  let vHat : Fin (d + 1) → EucSpace (d + 1) :=
    fun i ↦ WithLp.toLp 2 (Fin.snoc (v i).ofLp (t i))
  have hvHat_norm_sq : ∀ i, ‖vHat i‖ ^ 2 = 1 := by
    intro i
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [vHat, Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply,
      conj_trivial, ← sq]
    have hv_sq : (∑ k : Fin d, ((v i).ofLp k) ^ 2) = ‖v i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [sq]
    rw [hv_sq, ht_sq i]
    ring
  have hvHat_comb_ge : ∀ β : Fin (d + 1) → ℝ,
      ‖vertexComb v β‖ ^ 2 ≤ ‖vertexComb vHat β‖ ^ 2 := by
    intro β
    rw [← real_inner_self_eq_norm_sq (vertexComb vHat β), PiLp.inner_apply, Fin.sum_univ_castSucc]
    have hcast :
        ∀ k : Fin d, (vertexComb vHat β).ofLp (Fin.castSucc k) = (vertexComb v β).ofLp k := by
      intro k
      rw [vertexComb_apply, vertexComb_apply, WithLp.ofLp_sum, WithLp.ofLp_sum]
      simp [vHat, WithLp.ofLp_smul, Fin.snoc_castSucc]
    simp_rw [hcast]
    have hv_sq :
        (∑ k : Fin d, ⟪(vertexComb v β).ofLp k, (vertexComb v β).ofLp k⟫) =
          ‖vertexComb v β‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    rw [hv_sq]
    have hlast_nonneg :
        0 ≤ ⟪(vertexComb vHat β).ofLp (Fin.last d),
          (vertexComb vHat β).ofLp (Fin.last d)⟫ := real_inner_self_nonneg
    linarith
  let W : Submodule ℝ (EucSpace (d + 1)) := vectorSpan ℝ (Set.range vHat)
  let c : EucSpace (d + 1) := vHat 0 - W.starProjection (vHat 0)
  have hsub_mem : ∀ i, vHat i - c ∈ W := by
    intro i
    have hdiff : vHat i - vHat 0 ∈ W :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0)
    have hproj : W.starProjection (vHat 0) ∈ W := Submodule.starProjection_apply_mem W (vHat 0)
    have heq : vHat i - c = (vHat i - vHat 0) + W.starProjection (vHat 0) := by
      dsimp only [c]
      abel
    rw [heq]
    exact W.add_mem hdiff hproj
  have hc_orth : ∀ w ∈ W, ⟪c, w⟫ = 0 := fun w hw ↦
    Submodule.starProjection_inner_eq_zero (vHat 0) w hw
  have hrad_sq : ∀ i, ‖vHat i - c‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    intro i
    have hpyth : ‖c + (vHat i - c)‖ ^ 2 = ‖c‖ ^ 2 + 2 * ⟪c, vHat i - c⟫ + ‖vHat i - c‖ ^ 2 :=
      norm_add_sq_real c (vHat i - c)
    rw [add_sub_cancel, hvHat_norm_sq i, hc_orth _ (hsub_mem i)] at hpyth
    linarith
  let δ : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  have hδ_nonneg : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_le_one : δ ≤ 1 := by
    calc
      δ = Real.sqrt (1 - ‖c‖ ^ 2) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖c‖])
      _ = 1 := Real.sqrt_one
  have hrad_eq : ∀ i, ‖vHat i - c‖ = δ := by
    intro i
    rw [← Real.sqrt_sq (norm_nonneg _), hrad_sq i]
  by_cases hδ0 : δ = 0
  · let u₀ : EucSpace d := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1)
    have hu₀ : ‖u₀‖ = 1 := by
      have hsq : ‖u₀‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        simp [u₀, Pi.single_apply]
      nlinarith [norm_nonneg u₀]
    refine ⟨fun _ ↦ u₀, fun _ ↦ hu₀, ?_⟩
    rw [le_minDistSq_iff]
    intro α hα
    have hα_sum : ∑ i, α i = 1 := (Geometry.mem_stdSimplex_iff.mp (hA_simplex hα)).2
    have hβ_sum : ∑ i, (lam - α) i = 0 := by
      simp [Pi.sub_apply, Finset.sum_sub_distrib, hlam_sum, hα_sum]
    have hvHat_eq_c : ∀ i, vHat i = c := by
      intro i
      have hn : ‖vHat i - c‖ = 0 := by rw [hrad_eq i, hδ0]
      exact sub_eq_zero.mp (norm_eq_zero.mp hn)
    have hcomb_zero : vertexComb vHat (lam - α) = 0 := by
      simp only [vertexComb_apply, hvHat_eq_c, ← Finset.sum_smul, hβ_sum, zero_smul]
    have hv_zero : ‖vertexComb v (lam - α)‖ ^ 2 ≤ 0 := by
      calc
        ‖vertexComb v (lam - α)‖ ^ 2 ≤ ‖vertexComb vHat (lam - α)‖ ^ 2 := hvHat_comb_ge _
        _ = 0 := by rw [hcomb_zero, norm_zero, sq, mul_zero]
    exact (minDistSq_le hA v lam hα).trans (hv_zero.trans (sq_nonneg _))
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ0)
    have hdim_W : Module.finrank ℝ W ≤ d :=
      finrank_vectorSpan_range_le ℝ vHat (Fintype.card_fin (d + 1))
    let k := Module.finrank ℝ W
    let eW : W ≃ₗᵢ[ℝ] EucSpace k := (stdOrthonormalBasis ℝ W).repr
    let padFun : EucSpace k → EucSpace d :=
      fun x ↦ WithLp.toLp 2 fun j : Fin d ↦ if hj : (j : ℕ) < k then x.ofLp ⟨j, hj⟩ else 0
    let pad : EucSpace k →ₗᵢ[ℝ] EucSpace d :=
      { toFun := padFun
        map_add' := fun x y ↦ by
          ext j
          simp only [padFun, WithLp.ofLp_add, Pi.add_apply]
          split_ifs <;> simp
        map_smul' := fun r x ↦ by
          ext j
          simp only [padFun, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp
        norm_map' := fun x ↦ by
          change ‖padFun x‖ = ‖x‖
          have hsq : ‖padFun x‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq x, PiLp.inner_apply,
              PiLp.inner_apply]
            simp only [padFun, RCLike.inner_apply, conj_trivial]
            let g : Fin d → ℝ := fun j ↦
              (if hj : (j : ℕ) < k then x.ofLp ⟨j, hj⟩ else 0) *
                (if hj : (j : ℕ) < k then x.ofLp ⟨j, hj⟩ else 0)
            let emb : Fin k ↪ Fin d :=
              ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hdim_W⟩, fun a b hab ↦
                Fin.ext (Fin.mk.inj hab)⟩
            change ∑ j : Fin d, g j = ∑ i : Fin k, x.ofLp i * x.ofLp i
            have hrhs : (∑ i : Fin k, x.ofLp i * x.ofLp i) = ∑ i : Fin k, g (emb i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              change x.ofLp i * x.ofLp i =
                (if hj : (i : ℕ) < k then x.ofLp ⟨i, hj⟩ else 0) *
                  (if hj : (i : ℕ) < k then x.ofLp ⟨i, hj⟩ else 0)
              rw [dite_eq_left i.2]
            rw [hrhs, ← Finset.sum_map Finset.univ emb]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
            by_cases hjk : (j : ℕ) < k
            · exact False.elim (hj_not (Finset.mem_map.mpr ⟨⟨j, hjk⟩, Finset.mem_univ _, rfl⟩))
            · simp [g, hjk]
          nlinarith [norm_nonneg (padFun x), norm_nonneg x] }
    let ι : W →ₗᵢ[ℝ] EucSpace d := pad.comp eW.toLinearIsometry
    let u : Fin (d + 1) → EucSpace d := fun i ↦ ι (δ⁻¹ • ⟨vHat i - c, hsub_mem i⟩)
    refine ⟨u, ?_, ?_⟩
    · intro i
      dsimp only [u]
      rw [LinearIsometry.norm_map, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hδ_pos), ← Submodule.norm_coe, hrad_eq i,
        inv_mul_cancel₀ hδ_pos.ne']
    · rw [le_minDistSq_iff]
      intro α hα
      have hα_sum : ∑ i, α i = 1 := (Geometry.mem_stdSimplex_iff.mp (hA_simplex hα)).2
      let β := lam - α
      have hβ_sum : ∑ i, β i = 0 := by
        simp [β, Pi.sub_apply, Finset.sum_sub_distrib, hlam_sum, hα_sum]
      have hu_comb :
          vertexComb u β =
            ι (δ⁻¹ • ∑ i, β i • (⟨vHat i - c, hsub_mem i⟩ : W)) := by
        simp only [vertexComb_apply, u, ← map_smul, ← map_sum]
        congr 1
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
      have hu_norm_sq : ‖vertexComb u β‖ ^ 2 = (δ⁻¹) ^ 2 * ‖vertexComb vHat β‖ ^ 2 := by
        rw [hu_comb, LinearIsometry.norm_map, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hδ_pos), mul_pow, ← Submodule.norm_coe]
        congr 2
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_sub,
          Finset.sum_sub_distrib, ← Finset.sum_smul, hβ_sum, zero_smul, sub_zero,
          vertexComb_apply]
      have hinv_ge_one : 1 ≤ (δ⁻¹) ^ 2 := by
        have h1 : 1 ≤ δ⁻¹ := one_le_inv₀ hδ_pos |>.mpr hδ_le_one
        nlinarith
      have hge : ‖vertexComb v β‖ ^ 2 ≤ ‖vertexComb u β‖ ^ 2 := by
        calc
          ‖vertexComb v β‖ ^ 2 ≤ ‖vertexComb vHat β‖ ^ 2 := hvHat_comb_ge β
          _ = 1 * ‖vertexComb vHat β‖ ^ 2 := (one_mul _).symm
          _ ≤ (δ⁻¹) ^ 2 * ‖vertexComb vHat β‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hinv_ge_one (sq_nonneg _)
          _ = ‖vertexComb u β‖ ^ 2 := hu_norm_sq.symm
      exact (minDistSq_le hA v lam hα).trans hge

end Papers.arxiv_2606_25854
