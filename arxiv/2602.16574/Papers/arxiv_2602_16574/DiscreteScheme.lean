module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier de Frutos, Julia Novo, "Optimal
   bounds for numerical approximations of finite horizon problems based on dynamic programming
   approach", arXiv:2602.16574, https://arxiv.org/abs/2602.16574. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16574.Defs

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Discrete Dynamic Programming Principle and Attainment for the $P_1$ Finite-Element Scheme

This module develops boundedness, joint continuity, attainment of minimizers, and the discrete
dynamic programming principle (DPP) for the semi-Lagrangian $P_1$ finite element discretization
defined in `Papers/arxiv_2602_16574/Defs.lean`, proved under standard Lean axioms:

1. **Uniform discrete bounds**: `abs_interpCost_le`, `supNorm_interpDyn_le`, `norm_interpDyn_le`,
   `abs_interpFinal_le`, `abs_discreteCost_le_uncond`, `abs_discreteCost_le`,
   `bddBelow_discreteCost_image`, `nonempty_discreteCost_image`, `discreteValueW_le_discreteCost`,
   `abs_discreteValueW_le_uncond`, and `abs_discreteValueW_le`.
2. **Compact parameter domains and continuity**: `SNode`, `KNode`, `SArr`, `KArr`,
   `extendNodeCtrl`, `extendArrCtrl`, `continuousOn_discreteCost_prod`, `exists_min_discreteCost`,
   `uniformContinuousOn_discreteValueW`, and `continuousOn_discreteValueW`.
3. **Theorem 1 (Discrete DPP)**: `discreteValueW_dpp`, `discreteValueW_dpp_vertex`, and
   `exists_min_discreteValueW_vertex`.
4. **Theorem 2 (Nodewise optimal controls)**: `exists_nodewise_dpp_minimizers` and
   `exists_min_discreteCost_at_vertex_extending`.
5. **Fully discrete scheme (`\eqref{fully_discrete}`)**: `continuousOn_fullyDiscreteV` and
   `exists_min_fullyDiscreteV_vertex`.

## Source correspondence

* `finite_horizon_rev.tex`:
  * Section 2 (`\eqref{fully_discrete}`–`\eqref{eq:cha}`, Theorem 1, Theorem 2 `\label{th:acla}`).

## Source note

Theorem 1, vertex DPP, and vertex attainment hold for the geometrically consistent discrete cost
`discreteCost` (`discreteValueW`) from `Defs.lean`. Since `discreteValueW` need not lie in the
$P_1$ space `V^k` when `f` varies spatially and `g` is not affine, `continuousOn_fullyDiscreteV`
and `exists_min_fullyDiscreteV_vertex` are proved directly for `fullyDiscreteV`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16574

open FiniteElement MeasureTheory Metric Set
open scoped Topology Uniformity

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Pointwise and Trajectory Bounds for Discrete Functionals -/

section DiscreteBounds

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

private lemma exists_mem_meshVertices (hmesh : IsConformingMesh Ω mesh σ Q) :
    ∃ P : Euc[d], P ∈ meshVertices mesh :=
  let ⟨T, hT⟩ := hmesh.nonempty; ⟨T.points 0, mem_meshVertices_of_point hT 0⟩

private lemma hstep_nonneg {t₀ T : ℝ} (ht : t₀ ≤ T) (N : ℕ) : 0 ≤ hstep t₀ T N := by
  rw [hstep_def]; exact div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg N)

/-- Uniform bound `|I_k L(x, uNode, s)| ≤ M_L` everywhere on `Euc[d]`. -/
theorem abs_interpCost_le (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ} {U : Set Euc[m]} {t₀ T ML Mg : ℝ}
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) {uNode : Euc[d] → Euc[m]}
    (hu : ∀ P ∈ meshVertices mesh, uNode P ∈ U) {s : ℝ} (hs : s ∈ Set.Icc t₀ T)
    (x : Euc[d]) :
    |interpCost L hmesh htri uNode s x| ≤ ML := by
  obtain ⟨P₀, hP₀⟩ := exists_mem_meshVertices hmesh
  have hML : 0 ≤ ML := (abs_nonneg _).trans (hc_bdd.abs_L_le P₀ (hu P₀ hP₀) hs)
  rw [interpCost_def, ← Real.norm_eq_abs]
  exact norm_p1NodalInterp_le hML
    (fun P hP ↦ by simpa only [Real.norm_eq_abs] using hc_bdd.abs_L_le P (hu P hP) hs) x

/-- Uniform sup-norm bound `‖I_k f(x, uNode, s)‖_∞ ≤ M_f` everywhere on `Euc[d]`. -/
theorem supNorm_interpDyn_le (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]} {t₀ T Mf : ℝ}
    (hf_bdd : IsDynBounded f U t₀ T Mf) {uNode : Euc[d] → Euc[m]}
    (hu : ∀ P ∈ meshVertices mesh, uNode P ∈ U) {s : ℝ} (hs : s ∈ Set.Icc t₀ T)
    (x : Euc[d]) :
    supNorm (interpDyn f hmesh htri uNode s x) ≤ Mf := by
  obtain ⟨P₀, hP₀⟩ := exists_mem_meshVertices hmesh
  have hMf : 0 ≤ Mf := (supNorm_nonneg _).trans (hf_bdd.supNorm_le P₀ (hu P₀ hP₀) hs)
  by_cases hx : x ∈ closure Ω
  · have hconv : Convex ℝ {y : Euc[d] | supNorm y ≤ Mf} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      refine (supNorm_le_iff hMf).mpr fun i ↦ ?_
      have hi1 := (abs_ofLp_le_supNorm y₁ i).trans (by simpa only [Set.mem_ofPred_eq] using hy₁)
      have hi2 := (abs_ofLp_le_supNorm y₂ i).trans (by simpa only [Set.mem_ofPred_eq] using hy₂)
      calc |(a • y₁ + b • y₂).ofLp i|
          = |a * y₁.ofLp i + b * y₂.ofLp i| := by simp
        _ ≤ |a * y₁.ofLp i| + |b * y₂.ofLp i| := abs_add_le _ _
        _ = a * |y₁.ofLp i| + b * |y₂.ofLp i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * Mf + b * Mf := by gcongr
        _ = Mf := by rw [← add_mul, hab, one_mul]
    rw [interpDyn_def]
    exact p1NodalInterp_mem_convex hconv (fun P hP ↦ hf_bdd.supNorm_le P (hu P hP) hs) hx
  · rw [interpDyn_def, p1NodalInterp_eq_zero_of_notMem_closure _ hx]
    simpa [supNorm_def] using hMf

/-- Uniform Euclidean norm bound `‖I_k f(x, uNode, s)‖₂ ≤ √d * M_f` everywhere on `Euc[d]`. -/
theorem norm_interpDyn_le (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]} {t₀ T Mf : ℝ}
    (hf_bdd : IsDynBounded f U t₀ T Mf) {uNode : Euc[d] → Euc[m]}
    (hu : ∀ P ∈ meshVertices mesh, uNode P ∈ U) {s : ℝ} (hs : s ∈ Set.Icc t₀ T)
    (x : Euc[d]) :
    ‖interpDyn f hmesh htri uNode s x‖ ≤ Real.sqrt d * Mf :=
  (norm_le_sqrt_mul_supNorm _).trans
    (mul_le_mul_of_nonneg_left (supNorm_interpDyn_le hmesh htri hf_bdd hu hs x)
      (Real.sqrt_nonneg d))

/-- Uniform bound `|I_k g(x)| ≤ M_g` everywhere on `Euc[d]`. -/
theorem abs_interpFinal_le (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ} {U : Set Euc[m]} {t₀ T ML Mg : ℝ}
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (x : Euc[d]) :
    |interpFinal g hmesh htri x| ≤ Mg := by
  rw [interpFinal_def, ← Real.norm_eq_abs]
  exact norm_p1NodalInterp_le hc_bdd.Mg_nonneg
    (fun P _ ↦ by simpa only [Real.norm_eq_abs] using hc_bdd.abs_g_le P) x

/-- General bound on `|discreteCost|` for arbitrary `lam : ℝ` and `n : ℕ`. -/
theorem abs_discreteCost_le_uncond (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam ML Mg : ℝ}
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (ht : t₀ ≤ T) {N : ℕ} (hN : 0 < N)
    (n : ℕ) (x : Euc[d]) {uArr : ℕ → Euc[d] → Euc[m]}
    (hu : IsDiscreteCtrl mesh U n N uArr) :
    |discreteCost f L g hmesh htri t₀ T lam N n x uArr| ≤
      ((N - n : ℕ) : ℝ) * hstep t₀ T N * (max 1 |deltaH t₀ T N lam|) ^ N * ML +
        (max 1 |deltaH t₀ T N lam|) ^ N * Mg := by
  have hu' := isDiscreteCtrl_iff.mp hu
  set δ := deltaH t₀ T N lam
  set C := max 1 |δ|
  have hC1 : 1 ≤ C := le_max_left 1 |δ|
  have hpow_le : ∀ k ≤ N, |δ ^ k| ≤ C ^ N := fun k hk ↦ by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg δ) (le_max_right 1 |δ|) k).trans
      (pow_le_pow_right₀ hC1 hk)
  have hterm : |δ ^ (N - n) * interpFinal g hmesh htri
      (discreteTraj f hmesh htri t₀ T N n x uArr N)| ≤ C ^ N * Mg := by
    rw [abs_mul]
    exact mul_le_mul (hpow_le (N - n) (Nat.sub_le N n))
      (abs_interpFinal_le hmesh htri hc_bdd _) (abs_nonneg _)
      (pow_nonneg (zero_le_one.trans hC1) N)
  by_cases hn : n < N
  · have hsum_le : |∑ j ∈ Finset.Ico n N, δ ^ (j - n) * interpCost L hmesh htri (uArr j)
        (gridTime t₀ T N j) (discreteTraj f hmesh htri t₀ T N n x uArr j)| ≤
        ((N - n : ℕ) : ℝ) * (C ^ N * ML) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j ∈ Finset.Ico n N, |δ ^ (j - n) * interpCost L hmesh htri (uArr j)
              (gridTime t₀ T N j) (discreteTraj f hmesh htri t₀ T N n x uArr j)|
          ≤ ∑ _ ∈ Finset.Ico n N, C ^ N * ML := Finset.sum_le_sum fun j hj ↦ by
            obtain ⟨hnj, hjN⟩ := Finset.mem_Ico.mp hj
            rw [abs_mul]
            exact mul_le_mul (hpow_le (j - n) ((Nat.sub_le j n).trans hjN.le))
              (abs_interpCost_le hmesh htri hc_bdd (fun P hP ↦ hu' j hnj hjN P hP)
                (gridTime_mem_Icc ht hN hjN.le) _)
              (abs_nonneg _) (pow_nonneg (zero_le_one.trans hC1) N)
        _ = ((N - n : ℕ) : ℝ) * (C ^ N * ML) := by
            simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [discreteCost_def]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (hstep_nonneg ht N)]
    linarith [mul_le_mul_of_nonneg_left hsum_le (hstep_nonneg ht N)]
  · have hn_le : N ≤ n := le_of_not_gt hn
    have hsub0 : N - n = 0 := Nat.sub_eq_zero_of_le hn_le
    rw [discreteCost_def, Finset.Ico_eq_empty_of_le hn_le, hsub0, Finset.sum_empty, mul_zero,
      zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_mul, zero_add]
    simpa [hsub0] using hterm

/-- Uniform bound on `|discreteCost|` when `0 ≤ δ_h ≤ 1`. -/
theorem abs_discreteCost_le (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam ML Mg : ℝ}
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (ht : t₀ ≤ T) {N : ℕ} (hN : 0 < N)
    (n : ℕ) (hδ0 : 0 ≤ deltaH t₀ T N lam) (hδ1 : deltaH t₀ T N lam ≤ 1)
    (x : Euc[d]) {uArr : ℕ → Euc[d] → Euc[m]} (hu : IsDiscreteCtrl mesh U n N uArr) :
    |discreteCost f L g hmesh htri t₀ T lam N n x uArr| ≤
      ((N - n : ℕ) : ℝ) * hstep t₀ T N * ML + Mg := by
  simpa [max_eq_left ((abs_of_nonneg hδ0).symm ▸ hδ1)] using
    abs_discreteCost_le_uncond (f := f) (lam := lam) hmesh htri hc_bdd ht hN n x hu

/-- The image of `discreteCost` over admissible discrete control arrays is bounded below. -/
theorem bddBelow_discreteCost_image (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam ML Mg : ℝ}
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (ht : t₀ ≤ T) {N : ℕ} (hN : 0 < N)
    (n : ℕ) (x : Euc[d]) :
    BddBelow (discreteCost f L g hmesh htri t₀ T lam N n x ''
      {uArr | IsDiscreteCtrl mesh U n N uArr}) := by
  refine ⟨-(((N - n : ℕ) : ℝ) * hstep t₀ T N * (max 1 |deltaH t₀ T N lam|) ^ N * ML +
    (max 1 |deltaH t₀ T N lam|) ^ N * Mg), ?_⟩
  rintro _ ⟨uArr, hu, rfl⟩
  exact neg_le_of_abs_le (abs_discreteCost_le_uncond hmesh htri hc_bdd ht hN n x hu)

/-- The image of `discreteCost` over admissible discrete control arrays is nonempty whenever `U`
is nonempty. -/
theorem nonempty_discreteCost_image (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ) (g : Euc[d] → ℝ)
    {U : Set Euc[m]} (hU : U.Nonempty) (t₀ T lam : ℝ) (N n : ℕ) (x : Euc[d]) :
    (discreteCost f L g hmesh htri t₀ T lam N n x ''
      {uArr | IsDiscreteCtrl mesh U n N uArr}).Nonempty := by
  have ⟨u₀, hu₀⟩ := hU
  exact ⟨_, ⟨fun _ _ ↦ u₀, isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ hu₀, rfl⟩⟩

/-- `discreteValueW` is bounded above by `discreteCost` for every admissible control array. -/
theorem discreteValueW_le_discreteCost (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam ML Mg : ℝ}
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (ht : t₀ ≤ T) {N : ℕ} (hN : 0 < N)
    {n : ℕ} {x : Euc[d]} {uArr : ℕ → Euc[d] → Euc[m]}
    (hu : IsDiscreteCtrl mesh U n N uArr) :
    discreteValueW f L g hmesh htri U t₀ T lam N n x ≤
      discreteCost f L g hmesh htri t₀ T lam N n x uArr := by
  rw [discreteValueW_def]
  exact csInf_le (bddBelow_discreteCost_image hmesh htri hc_bdd ht hN n x) ⟨uArr, hu, rfl⟩

/-- Uniform unconditional bound on `|discreteValueW|` for arbitrary `lam : ℝ` and `n : ℕ`. -/
theorem abs_discreteValueW_le_uncond (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} (hU : U.Nonempty) {t₀ T lam ML Mg : ℝ}
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (ht : t₀ ≤ T) {N : ℕ} (hN : 0 < N)
    (n : ℕ) (x : Euc[d]) :
    |discreteValueW f L g hmesh htri U t₀ T lam N n x| ≤
      ((N - n : ℕ) : ℝ) * hstep t₀ T N * (max 1 |deltaH t₀ T N lam|) ^ N * ML +
        (max 1 |deltaH t₀ T N lam|) ^ N * Mg := by
  have ⟨u₀, hu₀⟩ := hU
  have hu : IsDiscreteCtrl mesh U n N (fun _ _ ↦ u₀) :=
    isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ hu₀
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [discreteValueW_def]
    refine le_csInf (nonempty_discreteCost_image hmesh htri f L g hU t₀ T lam N n x) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact neg_le_of_abs_le (abs_discreteCost_le_uncond hmesh htri hc_bdd ht hN n x hv)
  · exact (discreteValueW_le_discreteCost hmesh htri hc_bdd ht hN hu).trans
      (le_of_abs_le (abs_discreteCost_le_uncond hmesh htri hc_bdd ht hN n x hu))

/-- Uniform bound on `|discreteValueW|` when `0 ≤ δ_h ≤ 1`. -/
theorem abs_discreteValueW_le (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} (hU : U.Nonempty) {t₀ T lam ML Mg : ℝ}
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (ht : t₀ ≤ T) {N : ℕ} (hN : 0 < N)
    (n : ℕ) (hδ0 : 0 ≤ deltaH t₀ T N lam) (hδ1 : deltaH t₀ T N lam ≤ 1) (x : Euc[d]) :
    |discreteValueW f L g hmesh htri U t₀ T lam N n x| ≤
      ((N - n : ℕ) : ℝ) * hstep t₀ T N * ML + Mg := by
  simpa [max_eq_left ((abs_of_nonneg hδ0).symm ▸ hδ1)] using
    abs_discreteValueW_le_uncond (f := f) (lam := lam) hmesh htri hU hc_bdd ht hN n x

end DiscreteBounds

/-! ### 2. Compact Parameter Domains, Joint Continuity, and Minimizer Attainment -/

section ContinuityAndAttainment

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Single-step discrete nodal control vector indexed by vertices `P ∈ meshVertices mesh`. -/
abbrev SNode (mesh : Finset MeshSimplex[d]) (m : ℕ) : Type := meshVertices mesh → Euc[m]

/-- Finite-horizon discrete nodal control array indexed by step `j ∈ Finset.Ico n N` and mesh
vertex `P ∈ meshVertices mesh`. -/
abbrev SArr (mesh : Finset MeshSimplex[d]) (m n N : ℕ) : Type := Finset.Ico n N → SNode mesh m

/-- Compact set of admissible single-step nodal control vectors valued in `U`. -/
def KNode (mesh : Finset MeshSimplex[d]) (U : Set Euc[m]) : Set (SNode mesh m) :=
  Set.pi Set.univ fun _ ↦ U

theorem kNode_def (mesh : Finset MeshSimplex[d]) (U : Set Euc[m]) :
    KNode mesh U = Set.pi Set.univ fun _ ↦ U := by rfl

@[simp]
theorem mem_kNode_iff {mesh : Finset MeshSimplex[d]} {U : Set Euc[m]} {u : SNode mesh m} :
    u ∈ KNode mesh U ↔ ∀ P : meshVertices mesh, u P ∈ U := by simp [kNode_def]

/-- Compact set of admissible finite-horizon discrete nodal control arrays valued in `U`. -/
def KArr (mesh : Finset MeshSimplex[d]) (U : Set Euc[m]) (n N : ℕ) : Set (SArr mesh m n N) :=
  Set.pi Set.univ fun _ ↦ KNode mesh U

theorem kArr_def (mesh : Finset MeshSimplex[d]) (U : Set Euc[m]) (n N : ℕ) :
    KArr mesh U n N = Set.pi Set.univ fun _ ↦ KNode mesh U := by rfl

@[simp]
theorem mem_kArr_iff {mesh : Finset MeshSimplex[d]} {U : Set Euc[m]} {n N : ℕ}
    {uArr : SArr mesh m n N} :
    uArr ∈ KArr mesh U n N ↔ ∀ j : Finset.Ico n N, ∀ P : meshVertices mesh, uArr j P ∈ U := by
  simp [kArr_def]

theorem isCompact_kNode {U : Set Euc[m]} (hU : IsCompact U) : IsCompact (KNode mesh U) := by
  rw [kNode_def]; exact isCompact_univ_pi fun _ ↦ hU

theorem nonempty_kNode {U : Set Euc[m]} (hU : U.Nonempty) : (KNode mesh U).Nonempty :=
  let ⟨u₀, hu₀⟩ := hU; ⟨fun _ ↦ u₀, mem_kNode_iff.mpr fun _ ↦ hu₀⟩

theorem isCompact_kArr {U : Set Euc[m]} (hU : IsCompact U) (n N : ℕ) :
    IsCompact (KArr mesh U n N) := by
  rw [kArr_def]; exact isCompact_univ_pi fun _ ↦ isCompact_kNode hU

theorem nonempty_kArr {U : Set Euc[m]} (hU : U.Nonempty) (n N : ℕ) :
    (KArr mesh U n N).Nonempty :=
  let ⟨u₀, hu₀⟩ := hU; ⟨fun _ _ ↦ u₀, mem_kArr_iff.mpr fun _ _ ↦ hu₀⟩

/-- Extends a nodal control vector `u : SNode mesh m` to `Euc[d] → Euc[m]` by `u₀` outside
`meshVertices mesh`. -/
def extendNodeCtrl (mesh : Finset MeshSimplex[d]) (u₀ : Euc[m]) (u : SNode mesh m)
    (P : Euc[d]) : Euc[m] :=
  if hP : P ∈ meshVertices mesh then u ⟨P, hP⟩ else u₀

theorem extendNodeCtrl_def (mesh : Finset MeshSimplex[d]) (u₀ : Euc[m]) (u : SNode mesh m)
    (P : Euc[d]) :
    extendNodeCtrl mesh u₀ u P = if hP : P ∈ meshVertices mesh then u ⟨P, hP⟩ else u₀ := by rfl

theorem extendNodeCtrl_apply_mem (mesh : Finset MeshSimplex[d]) (u₀ : Euc[m]) (u : SNode mesh m)
    {P : Euc[d]} (hP : P ∈ meshVertices mesh) :
    extendNodeCtrl mesh u₀ u P = u ⟨P, hP⟩ := by
  rw [extendNodeCtrl_def]; split_ifs; rfl

/-- Extends a finite-horizon control array `uArr : SArr mesh m n N` to `ℕ → Euc[d] → Euc[m]`
by `u₀` outside `Finset.Ico n N × meshVertices mesh`. -/
def extendArrCtrl (mesh : Finset MeshSimplex[d]) (n N : ℕ) (u₀ : Euc[m])
    (uArr : SArr mesh m n N) (j : ℕ) (P : Euc[d]) : Euc[m] :=
  if hj : j ∈ Finset.Ico n N then extendNodeCtrl mesh u₀ (uArr ⟨j, hj⟩) P else u₀

theorem extendArrCtrl_def (mesh : Finset MeshSimplex[d]) (n N : ℕ) (u₀ : Euc[m])
    (uArr : SArr mesh m n N) (j : ℕ) (P : Euc[d]) :
    extendArrCtrl mesh n N u₀ uArr j P =
      if hj : j ∈ Finset.Ico n N then extendNodeCtrl mesh u₀ (uArr ⟨j, hj⟩) P else u₀ := by rfl

theorem extendArrCtrl_apply_mem (mesh : Finset MeshSimplex[d]) {n N : ℕ} (u₀ : Euc[m])
    (uArr : SArr mesh m n N) {j : ℕ} (hj : j ∈ Finset.Ico n N)
    {P : Euc[d]} (hP : P ∈ meshVertices mesh) :
    extendArrCtrl mesh n N u₀ uArr j P = uArr ⟨j, hj⟩ ⟨P, hP⟩ := by
  rw [extendArrCtrl_def]; split_ifs; exact extendNodeCtrl_apply_mem mesh u₀ (uArr ⟨j, hj⟩) hP

theorem isDiscreteCtrl_extendArrCtrl {mesh : Finset MeshSimplex[d]} {U : Set Euc[m]}
    {n N : ℕ} (u₀ : Euc[m]) {uArr : SArr mesh m n N} (hu : uArr ∈ KArr mesh U n N) :
    IsDiscreteCtrl mesh U n N (extendArrCtrl mesh n N u₀ uArr) := by
  refine isDiscreteCtrl_iff.mpr fun j hnj hjN P hP ↦ ?_
  rw [extendArrCtrl_apply_mem mesh u₀ uArr (Finset.mem_Ico.mpr ⟨hnj, hjN⟩) hP]
  exact mem_kArr_iff.mp hu ⟨j, Finset.mem_Ico.mpr ⟨hnj, hjN⟩⟩ ⟨P, hP⟩

theorem discreteValueW_eq_sInf_kArr (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ) (g : Euc[d] → ℝ)
    (U : Set Euc[m]) (u₀ : Euc[m]) (t₀ T lam : ℝ) (N n : ℕ) (x : Euc[d]) :
    discreteValueW f L g hmesh htri U t₀ T lam N n x =
      sInf ((fun uArr : SArr mesh m n N ↦
        discreteCost f L g hmesh htri t₀ T lam N n x (extendArrCtrl mesh n N u₀ uArr)) ''
        KArr mesh U n N) := by
  rw [discreteValueW_def]; congr 1; ext y; constructor
  · rintro ⟨uArr, huArr, rfl⟩
    have huArr' := isDiscreteCtrl_iff.mp huArr
    let uRestr : SArr mesh m n N := fun j P ↦ uArr j.1 P.1
    refine ⟨uRestr, mem_kArr_iff.mpr fun j P ↦ ?_, discreteCost_congr fun j hnj hjN P hP ↦ ?_⟩
    · obtain ⟨hnj, hjN⟩ := Finset.mem_Ico.mp j.2; exact huArr' j.1 hnj hjN P.1 P.2
    · exact extendArrCtrl_apply_mem mesh u₀ uRestr (Finset.mem_Ico.mpr ⟨hnj, hjN⟩) hP
  · rintro ⟨uArr, huArr, rfl⟩
    exact ⟨extendArrCtrl mesh n N u₀ uArr, isDiscreteCtrl_extendArrCtrl u₀ huArr, rfl⟩

private lemma continuousOn_finset_sum_local {ι X G : Type*} [TopologicalSpace X]
    [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G] (s : Finset ι) (F : ι → X → G)
    (S : Set X) (hF : ∀ i ∈ s, ContinuousOn (F i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, F i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s his ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert i s, F j x) = fun x ↦ F i x + ∑ j ∈ s, F j x :=
      funext fun x ↦ Finset.sum_insert his
    rw [hsum]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_p1NodalInterp_prod {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {Φ : Euc[d] → Euc[m] → ℝ → G} {U : Set Euc[m]} {t₀ T : ℝ}
    (hΦ : ContinuousOn (fun q : Euc[d] × Euc[m] × ℝ ↦ Φ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ U ×ˢ Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) (u₀ : Euc[m]) :
    ContinuousOn
      (fun p : Euc[d] × SNode mesh m ↦
        p1NodalInterp hmesh htri (fun P ↦ Φ P (extendNodeCtrl mesh u₀ p.2 P) t) p.1)
      ((closure Ω) ×ˢ KNode mesh U) := by
  let F : {P : Euc[d] // P ∈ meshVertices mesh} → Euc[d] × SNode mesh m → G :=
    fun P p ↦ p1NodalHat hmesh htri P.1 p.1 • Φ P.1 (p.2 P) t
  have heq : (fun p : Euc[d] × SNode mesh m ↦
      p1NodalInterp hmesh htri (fun P ↦ Φ P (extendNodeCtrl mesh u₀ p.2 P) t) p.1) =
      fun p ↦ ∑ P ∈ (meshVertices mesh).attach, F P p := by
    ext p; rw [p1NodalInterp_def, ← Finset.sum_attach (meshVertices mesh)]
    exact Finset.sum_congr rfl fun P _ ↦ by rw [extendNodeCtrl_apply_mem mesh u₀ p.2 P.2]
  rw [heq]
  refine continuousOn_finset_sum_local ((meshVertices mesh).attach) F
    ((closure Ω) ×ˢ KNode mesh U) fun P _ ↦ ?_
  have h1 : ContinuousOn (fun p : Euc[d] × SNode mesh m ↦ p1NodalHat hmesh htri P.1 p.1)
      ((closure Ω) ×ˢ KNode mesh U) :=
    (p1NodalHat hmesh htri P.1).continuousOn_closure.comp continuousOn_fst fun _ hp ↦ hp.1
  have h2 : ContinuousOn (fun p : Euc[d] × SNode mesh m ↦ Φ P.1 (p.2 P) t)
      ((closure Ω) ×ˢ KNode mesh U) := by
    refine ContinuousOn.comp hΦ (f := fun p : Euc[d] × SNode mesh m ↦ (P.1, p.2 P, t))
      (s := (closure Ω) ×ˢ KNode mesh U) ?_ ?_
    · exact (continuous_const.prodMk (((continuous_apply P).comp continuous_snd).prodMk
        continuous_const)).continuousOn
    · exact fun p hp ↦ ⟨Set.mem_univ _, mem_kNode_iff.mp hp.2 P, ht⟩
  exact h1.smul h2

private lemma continuousOn_discreteTraj_prod (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]} {t₀ T Mf : ℝ}
    (hf_bdd : IsDynBounded f U t₀ T Mf) (ht : t₀ ≤ T) {N n : ℕ} (hN : 0 < N)
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (u₀ : Euc[m]) :
    ∀ k : ℕ, n + k ≤ N →
      ContinuousOn
        (fun p : Euc[d] × SArr mesh m n N ↦
          discreteTraj f hmesh htri t₀ T N n p.1 (extendArrCtrl mesh n N u₀ p.2) (n + k))
        ((closure Ω) ×ˢ KArr mesh U n N) := by
  intro k hkN
  induction k with
  | zero => simpa only [add_zero, discreteTraj_self] using continuousOn_fst
  | succ k ih =>
    have hk_le : n + k ≤ N := by omega
    have hnk_ico : n + k ∈ Finset.Ico n N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    let idx : Finset.Ico n N := ⟨n + k, hnk_ico⟩
    have hstep_eq : (fun p : Euc[d] × SArr mesh m n N ↦
        discreteTraj f hmesh htri t₀ T N n p.1 (extendArrCtrl mesh n N u₀ p.2) (n + (k + 1))) =
        fun p ↦ discreteTraj f hmesh htri t₀ T N n p.1 (extendArrCtrl mesh n N u₀ p.2) (n + k) +
          hstep t₀ T N • interpDyn f hmesh htri (extendNodeCtrl mesh u₀ (p.2 idx))
            (gridTime t₀ T N (n + k))
            (discreteTraj f hmesh htri t₀ T N n p.1 (extendArrCtrl mesh n N u₀ p.2) (n + k)) := by
      funext p
      rw [show n + (k + 1) = (n + k) + 1 by omega, discreteTraj_succ _ _ _ _ _ _ (by omega)]
      congr 2; simp only [interpDyn_def]
      exact p1NodalInterp_congr (fun P hP ↦ by
        rw [extendArrCtrl_apply_mem mesh u₀ p.2 hnk_ico hP,
          extendNodeCtrl_apply_mem mesh u₀ _ hP]) _
    rw [hstep_eq]
    have hy_cont := ih hk_le
    have hdyn_cont : ContinuousOn
        (fun p : Euc[d] × SArr mesh m n N ↦
          interpDyn f hmesh htri (extendNodeCtrl mesh u₀ (p.2 idx)) (gridTime t₀ T N (n + k))
            (discreteTraj f hmesh htri t₀ T N n p.1 (extendArrCtrl mesh n N u₀ p.2) (n + k)))
        ((closure Ω) ×ˢ KArr mesh U n N) := by
      simp only [interpDyn_def]
      refine (continuousOn_p1NodalInterp_prod hmesh htri hf_bdd.continuousOn
        (gridTime_mem_Icc ht hN hk_le) u₀).comp
        (hy_cont.prodMk ((continuous_apply idx).comp continuous_snd).continuousOn) fun p hp ↦ ?_
      exact ⟨discreteTraj_mem_closure hmesh htri ht hN hconv hinw hp.1
        (isDiscreteCtrl_extendArrCtrl u₀ hp.2) (n + k) (by omega) hk_le,
        mem_kNode_iff.mpr fun P ↦ mem_kArr_iff.mp hp.2 idx P⟩
    exact hy_cont.add (hdyn_cont.const_smul (hstep t₀ T N))

/-- Joint continuity of `(x, uArr) ↦ discreteCost ... x (extendArrCtrl ... uArr)` on the
compact domain `(closure Ω) ×ˢ KArr mesh U n N`. -/
theorem continuousOn_discreteCost_prod (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf ML Mg : ℝ}
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (ht : t₀ ≤ T) {N n : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (u₀ : Euc[m]) :
    ContinuousOn
      (fun p : Euc[d] × SArr mesh m n N ↦
        discreteCost f L g hmesh htri t₀ T lam N n p.1 (extendArrCtrl mesh n N u₀ p.2))
      ((closure Ω) ×ˢ KArr mesh U n N) := by
  let S : {j : ℕ // j ∈ Finset.Ico n N} → Euc[d] × SArr mesh m n N → ℝ := fun j p ↦
    (deltaH t₀ T N lam) ^ (j.1 - n) *
      interpCost L hmesh htri (extendNodeCtrl mesh u₀ (p.2 j)) (gridTime t₀ T N j.1)
        (discreteTraj f hmesh htri t₀ T N n p.1 (extendArrCtrl mesh n N u₀ p.2) j.1)
  have heq : (fun p : Euc[d] × SArr mesh m n N ↦
      discreteCost f L g hmesh htri t₀ T lam N n p.1 (extendArrCtrl mesh n N u₀ p.2)) =
      fun p ↦ hstep t₀ T N * ∑ j ∈ (Finset.Ico n N).attach, S j p +
        (deltaH t₀ T N lam) ^ (N - n) * interpFinal g hmesh htri
          (discreteTraj f hmesh htri t₀ T N n p.1 (extendArrCtrl mesh n N u₀ p.2) N) := by
    ext p; rw [discreteCost_def, ← Finset.sum_attach (Finset.Ico n N)]; congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; simp only [interpCost_def]
    exact p1NodalInterp_congr (fun P hP ↦ by
      rw [extendArrCtrl_apply_mem mesh u₀ p.2 j.2 hP, extendNodeCtrl_apply_mem mesh u₀ _ hP]) _
  rw [heq]
  have htraj : ∀ j ≤ N, n ≤ j → ContinuousOn (fun p : Euc[d] × SArr mesh m n N ↦
        discreteTraj f hmesh htri t₀ T N n p.1 (extendArrCtrl mesh n N u₀ p.2) j)
      ((closure Ω) ×ˢ KArr mesh U n N) := fun j hjN hnj ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnj
    exact continuousOn_discreteTraj_prod hmesh htri hf_bdd ht hN hconv hinw u₀ k hjN
  have hsum_cont : ContinuousOn (fun p ↦ ∑ j ∈ (Finset.Ico n N).attach, S j p)
      ((closure Ω) ×ˢ KArr mesh U n N) := by
    refine continuousOn_finset_sum_local ((Finset.Ico n N).attach) S
      ((closure Ω) ×ˢ KArr mesh U n N) fun j _ ↦ ?_
    obtain ⟨hnj, hjN⟩ := Finset.mem_Ico.mp j.2
    have hcost_cont : ContinuousOn
        (fun p : Euc[d] × SArr mesh m n N ↦
          interpCost L hmesh htri (extendNodeCtrl mesh u₀ (p.2 j)) (gridTime t₀ T N j.1)
            (discreteTraj f hmesh htri t₀ T N n p.1 (extendArrCtrl mesh n N u₀ p.2) j.1))
        ((closure Ω) ×ˢ KArr mesh U n N) := by
      simp only [interpCost_def]
      refine (continuousOn_p1NodalInterp_prod hmesh htri hc_bdd.continuousOn_L
        (gridTime_mem_Icc ht hN hjN.le) u₀).comp
        ((htraj j.1 hjN.le hnj).prodMk ((continuous_apply j).comp continuous_snd).continuousOn)
        fun p hp ↦ ?_
      exact ⟨discreteTraj_mem_closure hmesh htri ht hN hconv hinw hp.1
        (isDiscreteCtrl_extendArrCtrl u₀ hp.2) j.1 hnj hjN.le,
        mem_kNode_iff.mpr fun P ↦ mem_kArr_iff.mp hp.2 j P⟩
    exact hcost_cont.const_mul ((deltaH t₀ T N lam) ^ (j.1 - n))
  have hfin_cont : ContinuousOn (interpFinal g hmesh htri) (closure Ω) := by
    have hfun : interpFinal g hmesh htri = p1NodalInterp hmesh htri g :=
      funext fun y ↦ interpFinal_def g hmesh htri y
    rw [hfun]; exact continuousOn_p1NodalInterp g
  refine (hsum_cont.const_mul (hstep t₀ T N)).add ((hfin_cont.comp (htraj N le_rfl hn)
    fun p hp ↦ discreteTraj_mem_closure hmesh htri ht hN hconv hinw hp.1
      (isDiscreteCtrl_extendArrCtrl u₀ hp.2) N hn le_rfl).const_mul
        ((deltaH t₀ T N lam) ^ (N - n)))

private lemma discreteCost_eq_zero_of_notMem_closure (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ) (g : Euc[d] → ℝ)
    (t₀ T lam : ℝ) {N n : ℕ} (hn : n ≤ N) {x : Euc[d]} (hx : x ∉ closure Ω)
    (uArr : ℕ → Euc[d] → Euc[m]) :
    discreteCost f L g hmesh htri t₀ T lam N n x uArr = 0 := by
  have htraj : ∀ k : ℕ, discreteTraj f hmesh htri t₀ T N n x uArr (n + k) = x := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega, discreteTraj_succ _ _ _ _ _ _ (by omega), ih,
        interpDyn_def, p1NodalInterp_eq_zero_of_notMem_closure _ hx, smul_zero, add_zero]
  rw [discreteCost_def]
  have hsum0 : ∑ j ∈ Finset.Ico n N, (deltaH t₀ T N lam) ^ (j - n) *
      interpCost L hmesh htri (uArr j) (gridTime t₀ T N j)
        (discreteTraj f hmesh htri t₀ T N n x uArr j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hj).1
      rw [htraj k, interpCost_def, p1NodalInterp_eq_zero_of_notMem_closure _ hx, mul_zero]
  have hyN : discreteTraj f hmesh htri t₀ T N n x uArr N = x := by
    simpa [Nat.add_sub_of_le hn] using htraj (N - n)
  rw [hsum0, mul_zero, zero_add, hyN, interpFinal_def,
    p1NodalInterp_eq_zero_of_notMem_closure _ hx, mul_zero]

/-- Existence of an optimal discrete control array attaining `discreteValueW` for any `x`. -/
theorem exists_min_discreteCost (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf ML Mg : ℝ}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (ht : t₀ ≤ T) {N n : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (x : Euc[d]) :
    ∃ uArr, IsDiscreteCtrl mesh U n N uArr ∧
      discreteCost f L g hmesh htri t₀ T lam N n x uArr =
        discreteValueW f L g hmesh htri U t₀ T lam N n x := by
  have ⟨u₀, hu₀⟩ := hU_ne
  by_cases hx : x ∈ closure Ω
  · let J : SArr mesh m n N → ℝ := fun uArr ↦
      discreteCost f L g hmesh htri t₀ T lam N n x (extendArrCtrl mesh n N u₀ uArr)
    have hJ_cont : ContinuousOn J (KArr mesh U n N) :=
      (continuousOn_discreteCost_prod hmesh htri hf_bdd hc_bdd ht hN hn hconv hinw u₀).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ huArr ↦ ⟨hx, huArr⟩)
    obtain ⟨uStar, huStar, huStar_eq⟩ :=
      ((isCompact_kArr hU_comp n N).image_of_continuousOn hJ_cont).sInf_mem
        ((nonempty_kArr hU_ne n N).image J)
    refine ⟨extendArrCtrl mesh n N u₀ uStar, isDiscreteCtrl_extendArrCtrl u₀ huStar, ?_⟩
    rw [discreteValueW_eq_sInf_kArr hmesh htri f L g U u₀ t₀ T lam N n x]; exact huStar_eq
  · have hz : ∀ uArr, discreteCost f L g hmesh htri t₀ T lam N n x uArr = 0 :=
      discreteCost_eq_zero_of_notMem_closure hmesh htri f L g t₀ T lam hn hx
    have himg : discreteCost f L g hmesh htri t₀ T lam N n x ''
        {uArr | IsDiscreteCtrl mesh U n N uArr} = {0} := by
      ext y; exact ⟨by rintro ⟨u, _, rfl⟩; exact hz u,
        by rintro rfl; exact ⟨fun _ _ ↦ u₀, isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ hu₀, hz _⟩⟩
    refine ⟨fun _ _ ↦ u₀, isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ hu₀, ?_⟩
    rw [discreteValueW_def, himg, csInf_singleton, hz]

/-- Uniform continuity (hence `ContinuousOn`) of `discreteValueW ... n` on `closure Ω`. -/
theorem uniformContinuousOn_discreteValueW (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf ML Mg : ℝ}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (ht : t₀ ≤ T) {N n : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N)) :
    UniformContinuousOn (discreteValueW f L g hmesh htri U t₀ T lam N n) (closure Ω) := by
  have ⟨u₀, hu₀⟩ := hU_ne
  let K := KArr mesh U n N
  let J : Euc[d] × SArr mesh m n N → ℝ := fun p ↦
    discreteCost f L g hmesh htri t₀ T lam N n p.1 (extendArrCtrl mesh n N u₀ p.2)
  have hJ_uc : UniformContinuousOn J ((closure Ω) ×ˢ K) :=
    (hmesh.isCompact_closure.prod (isCompact_kArr hU_comp n N)).uniformContinuousOn_of_continuous
      (continuousOn_discreteCost_prod hmesh htri hf_bdd hc_bdd ht hN hn hconv hinw u₀)
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_
  have hball : {r : ℝ × ℝ | dist r.1 r.2 < ε / 2} ∈ 𝓤 ℝ :=
    Metric.mem_uniformity_dist.mpr ⟨ε / 2, half_pos hε, fun _ _ h ↦ h⟩
  have hpull := hJ_uc hball
  rw [Filter.mem_map, Filter.mem_inf_principal, uniformity_prod_eq_comap_prod,
    Filter.mem_comap] at hpull
  obtain ⟨S, hS, hS_sub⟩ := hpull
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := Filter.mem_prod_iff.mp hS
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_uniformity_dist.mp hU₁
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hdiff : ∀ u ∈ K, |J (x, u) - J (y, u)| ≤ ε / 2 := fun u hu ↦ by
    have hdist := @hS_sub ((x, u), (y, u))
      (hU_sub ⟨hδ_sub hxy, refl_mem_uniformity hU₂⟩) ⟨⟨hx, hu⟩, ⟨hy, hu⟩⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Real.dist_eq] using hdist.le
  have hw_le : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω,
      (∀ u ∈ K, |J (a, u) - J (b, u)| ≤ ε / 2) →
      discreteValueW f L g hmesh htri U t₀ T lam N n a ≤
        discreteValueW f L g hmesh htri U t₀ T lam N n b + ε / 2 := fun a _ b _ hab ↦ by
    rw [discreteValueW_eq_sInf_kArr hmesh htri f L g U u₀ t₀ T lam N n b]
    have hle : discreteValueW f L g hmesh htri U t₀ T lam N n a - ε / 2 ≤
        sInf ((fun u ↦ J (b, u)) '' K) := by
      refine le_csInf ((nonempty_kArr hU_ne n N).image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have ha_le : discreteValueW f L g hmesh htri U t₀ T lam N n a ≤ J (a, u) :=
        discreteValueW_le_discreteCost hmesh htri hc_bdd ht hN
          (isDiscreteCtrl_extendArrCtrl u₀ hu)
      have hab_u := (abs_le.mp (hab u hu)).2; linarith
    linarith
  have hxy_le := hw_le x hx y hy hdiff
  have hyx_le := hw_le y hy x hx fun u hu ↦ by rw [abs_sub_comm]; exact hdiff u hu
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Continuity of `discreteValueW ... n` on `closure Ω`. -/
theorem continuousOn_discreteValueW (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf ML Mg : ℝ}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (ht : t₀ ≤ T) {N n : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N)) :
    ContinuousOn (discreteValueW f L g hmesh htri U t₀ T lam N n) (closure Ω) :=
  (uniformContinuousOn_discreteValueW hmesh htri hU_comp hU_ne hf_bdd hc_bdd ht hN hn hconv
    hinw).continuousOn

end ContinuityAndAttainment

/-! ### 3. Theorem 1: Discrete Dynamic Programming Principle for `w_{h,k}^n` -/

section DiscreteDPP

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Theorem 1 (`finite_horizon_rev.tex:201-209`): One-step dynamic programming principle for
`discreteValueW` on `closure Ω`. -/
theorem discreteValueW_dpp (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf ML Mg : ℝ}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (ht : t₀ ≤ T) {N n : ℕ} (hn : n < N) (hδ : 0 ≤ deltaH t₀ T N lam)
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (x : Euc[d]) :
    discreteValueW f L g hmesh htri U t₀ T lam N n x =
      sInf ((fun uNode : Euc[d] → Euc[m] ↦
        hstep t₀ T N * interpCost L hmesh htri uNode (gridTime t₀ T N n) x +
          deltaH t₀ T N lam * discreteValueW f L g hmesh htri U t₀ T lam N (n + 1)
            (x + hstep t₀ T N • interpDyn f hmesh htri uNode (gridTime t₀ T N n) x)) ''
        {uNode | ∀ P ∈ meshVertices mesh, uNode P ∈ U}) := by
  have hN : 0 < N := Nat.zero_lt_of_lt hn
  have ⟨u₀, hu₀⟩ := hU_ne
  let F : (Euc[d] → Euc[m]) → ℝ := fun uNode ↦
    hstep t₀ T N * interpCost L hmesh htri uNode (gridTime t₀ T N n) x +
      deltaH t₀ T N lam * discreteValueW f L g hmesh htri U t₀ T lam N (n + 1)
        (x + hstep t₀ T N • interpDyn f hmesh htri uNode (gridTime t₀ T N n) x)
  let SNodeAdm : Set (Euc[d] → Euc[m]) := {uNode | ∀ P ∈ meshVertices mesh, uNode P ∈ U}
  have hSNode_bdd : BddBelow (F '' SNodeAdm) := by
    let Bw := ((N - (n + 1) : ℕ) : ℝ) * hstep t₀ T N *
      (max 1 |deltaH t₀ T N lam|) ^ N * ML + (max 1 |deltaH t₀ T N lam|) ^ N * Mg
    refine ⟨-(hstep t₀ T N * ML + deltaH t₀ T N lam * Bw), ?_⟩
    rintro _ ⟨uNode, huNode, rfl⟩
    have hL_le := abs_interpCost_le hmesh htri hc_bdd huNode (gridTime_mem_Icc ht hN hn.le) x
    have hw_le := abs_discreteValueW_le_uncond (f := f) (lam := lam) hmesh htri hU_ne hc_bdd ht
      hN (n + 1) (x + hstep t₀ T N • interpDyn f hmesh htri uNode (gridTime t₀ T N n) x)
    linarith [mul_le_mul_of_nonneg_left (neg_le_of_abs_le hL_le) (hstep_nonneg ht N),
      mul_le_mul_of_nonneg_left (neg_le_of_abs_le hw_le) hδ]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨F (fun _ ↦ u₀), ⟨fun _ ↦ u₀, fun _ _ ↦ hu₀, rfl⟩⟩ ?_
    rintro _ ⟨uNode, huNode, rfl⟩
    let x' := x + hstep t₀ T N • interpDyn f hmesh htri uNode (gridTime t₀ T N n) x
    obtain ⟨uNext, huNext, huNext_eq⟩ := exists_min_discreteCost (lam := lam) hmesh htri hU_comp
      hU_ne hf_bdd hc_bdd ht hN hn hconv hinw x'
    have huNext' := isDiscreteCtrl_iff.mp huNext
    let uPatched : ℕ → Euc[d] → Euc[m] := fun j P ↦ if j = n then uNode P else uNext j P
    have huPatched : IsDiscreteCtrl mesh U n N uPatched :=
      isDiscreteCtrl_iff.mpr fun j hnj hjN P hP ↦ by
        dsimp only [uPatched]
        split_ifs <;> first | exact huNode P hP | exact huNext' j (by omega) hjN P hP
    have hcost_step := discreteCost_step f L g hmesh htri t₀ T lam hn x uPatched
    have hcost_next : discreteCost f L g hmesh htri t₀ T lam N (n + 1) x' uPatched =
        discreteCost f L g hmesh htri t₀ T lam N (n + 1) x' uNext :=
      discreteCost_congr fun j hnj _ P _ ↦ by
        dsimp only [uPatched]; split_ifs with h <;> first | exact absurd h (by omega) | rfl
    refine (discreteValueW_le_discreteCost hmesh htri hc_bdd ht hN huPatched).trans_eq ?_
    rw [hcost_step, (funext fun P ↦ by simp [uPatched] : uPatched n = uNode)]
    change hstep t₀ T N * interpCost L hmesh htri uNode (gridTime t₀ T N n) x +
      deltaH t₀ T N lam * discreteCost f L g hmesh htri t₀ T lam N (n + 1) x' uPatched = _
    rw [hcost_next, huNext_eq]
  · rw [discreteValueW_def]
    refine le_csInf (nonempty_discreteCost_image hmesh htri f L g hU_ne t₀ T lam N n x) ?_
    rintro _ ⟨uArr, huArr, rfl⟩
    have huArr' := isDiscreteCtrl_iff.mp huArr
    let x' := x + hstep t₀ T N • interpDyn f hmesh htri (uArr n) (gridTime t₀ T N n) x
    have hw_next := discreteValueW_le_discreteCost (f := f) (lam := lam) hmesh htri hc_bdd ht
      hN (n := n + 1) (x := x')
      (isDiscreteCtrl_iff.mpr fun j hnj hjN P hP ↦ huArr' j (by omega) hjN P hP)
    calc sInf (F '' SNodeAdm)
        ≤ F (uArr n) := csInf_le hSNode_bdd ⟨uArr n, fun P hP ↦ huArr' n le_rfl hn P hP, rfl⟩
      _ ≤ hstep t₀ T N * interpCost L hmesh htri (uArr n) (gridTime t₀ T N n) x +
            deltaH t₀ T N lam * discreteCost f L g hmesh htri t₀ T lam N (n + 1) x' uArr := by
          dsimp only [F]; gcongr
      _ = discreteCost f L g hmesh htri t₀ T lam N n x uArr :=
          (discreteCost_step f L g hmesh htri t₀ T lam hn x uArr).symm

/-- Vertex specialization of Theorem 1 (`finite_horizon_rev.tex:205-207`) for every mesh node
`P ∈ meshVertices mesh`. -/
theorem discreteValueW_dpp_vertex (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf ML Mg : ℝ}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (ht : t₀ ≤ T) {N n : ℕ} (hn : n < N) (hδ : 0 ≤ deltaH t₀ T N lam)
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    {P : Euc[d]} (hP : P ∈ meshVertices mesh) :
    discreteValueW f L g hmesh htri U t₀ T lam N n P =
      sInf ((fun u : Euc[m] ↦
        hstep t₀ T N * L P u (gridTime t₀ T N n) +
          deltaH t₀ T N lam * discreteValueW f L g hmesh htri U t₀ T lam N (n + 1)
            (P + hstep t₀ T N • f P u (gridTime t₀ T N n))) '' U) := by
  rw [discreteValueW_dpp hmesh htri hU_comp hU_ne hf_bdd hc_bdd ht hn hδ hconv hinw P]
  congr 1; ext y; constructor
  · rintro ⟨uNode, huNode, rfl⟩; refine ⟨uNode P, huNode P hP, ?_⟩; dsimp only
    rw [interpCost_def, p1NodalInterp_apply_vertex _ hP,
      interpDyn_def, p1NodalInterp_apply_vertex _ hP]
  · rintro ⟨u, hu, rfl⟩; refine ⟨fun _ ↦ u, fun _ _ ↦ hu, ?_⟩; dsimp only
    rw [interpCost_def, p1NodalInterp_apply_vertex _ hP,
      interpDyn_def, p1NodalInterp_apply_vertex _ hP]

private lemma exists_min_vertex_bellman (hmesh : IsConformingMesh Ω mesh σ Q)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf ML Mg : ℝ}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (ht : t₀ ≤ T) {N n : ℕ} (hn : n < N)
    (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    {V : Euc[d] → ℝ} (hV : ContinuousOn V (closure Ω))
    {P : Euc[d]} (hP : P ∈ meshVertices mesh) :
    ∃ uOpt ∈ U,
      hstep t₀ T N * L P uOpt (gridTime t₀ T N n) +
        deltaH t₀ T N lam * V (P + hstep t₀ T N • f P uOpt (gridTime t₀ T N n)) =
      sInf ((fun u : Euc[m] ↦
        hstep t₀ T N * L P u (gridTime t₀ T N n) +
          deltaH t₀ T N lam * V (P + hstep t₀ T N • f P u (gridTime t₀ T N n))) '' U) := by
  have htn : gridTime t₀ T N n ∈ Set.Icc t₀ T := gridTime_mem_Icc ht (Nat.zero_lt_of_lt hn) hn.le
  let Φ : Euc[m] → ℝ := fun u ↦
    hstep t₀ T N * L P u (gridTime t₀ T N n) +
      deltaH t₀ T N lam * V (P + hstep t₀ T N • f P u (gridTime t₀ T N n))
  have hL_cont : ContinuousOn (fun u ↦ L P u (gridTime t₀ T N n)) U :=
    hc_bdd.continuousOn_L.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      fun u hu ↦ ⟨Set.mem_univ P, hu, htn⟩
  have hf_cont : ContinuousOn (fun u ↦ P + hstep t₀ T N • f P u (gridTime t₀ T N n)) U :=
    continuousOn_const.add ((hf_bdd.continuousOn.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      fun u hu ↦ ⟨Set.mem_univ P, hu, htn⟩).const_smul (hstep t₀ T N))
  have hf_maps : MapsTo (fun u ↦ P + hstep t₀ T N • f P u (gridTime t₀ T N n)) U (closure Ω) :=
    fun u hu ↦ isInwardDyn_iff.mp hinw P
      (meshVertices_subset_closure hmesh hP) u hu (gridTime t₀ T N n) htn
  have hΦ_cont : ContinuousOn Φ U :=
    (hL_cont.const_mul (hstep t₀ T N)).add
      ((hV.comp hf_cont hf_maps).const_mul (deltaH t₀ T N lam))
  exact (hU_comp.image_of_continuousOn hΦ_cont).sInf_mem (hU_ne.image Φ)

/-- Attainment of the vertex-level Bellman minimum for `discreteValueW` on compact nonempty
`U`. -/
theorem exists_min_discreteValueW_vertex (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf ML Mg : ℝ}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (ht : t₀ ≤ T) {N n : ℕ} (hn : n < N) (hδ : 0 ≤ deltaH t₀ T N lam)
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    {P : Euc[d]} (hP : P ∈ meshVertices mesh) :
    ∃ uOpt ∈ U,
      hstep t₀ T N * L P uOpt (gridTime t₀ T N n) +
        deltaH t₀ T N lam * discreteValueW f L g hmesh htri U t₀ T lam N (n + 1)
          (P + hstep t₀ T N • f P uOpt (gridTime t₀ T N n)) =
        discreteValueW f L g hmesh htri U t₀ T lam N n P := by
  have hw_cont := continuousOn_discreteValueW hmesh htri hU_comp hU_ne hf_bdd hc_bdd ht
    (Nat.zero_lt_of_lt hn) hn hconv hinw (lam := lam)
  obtain ⟨uOpt, huOpt, huOpt_eq⟩ := exists_min_vertex_bellman hmesh hU_comp hU_ne hf_bdd hc_bdd
    ht hn hinw hw_cont hP (lam := lam)
  refine ⟨uOpt, huOpt, (discreteValueW_dpp_vertex hmesh htri hU_comp hU_ne hf_bdd hc_bdd
    ht hn hδ hconv hinw hP).symm ▸ huOpt_eq⟩

end DiscreteDPP

/-! ### 4. Theorem 2: Nodewise DPP Minimizers and Vertex Optimal Extensions -/

section NodewiseMinimizers

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Existence of a global nodewise DPP minimizer family `uNodeOpt j P ∈ U` for all steps `j < N`
and all mesh nodes `P ∈ meshVertices mesh`. -/
theorem exists_nodewise_dpp_minimizers (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf ML Mg : ℝ}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (ht : t₀ ≤ T) {N : ℕ} (hδ : 0 ≤ deltaH t₀ T N lam)
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N)) :
    ∃ uNodeOpt : ℕ → Euc[d] → Euc[m],
      (∀ j < N, ∀ P ∈ meshVertices mesh, uNodeOpt j P ∈ U) ∧
      (∀ j < N, ∀ P ∈ meshVertices mesh,
        hstep t₀ T N * L P (uNodeOpt j P) (gridTime t₀ T N j) +
          deltaH t₀ T N lam * discreteValueW f L g hmesh htri U t₀ T lam N (j + 1)
            (P + hstep t₀ T N • f P (uNodeOpt j P) (gridTime t₀ T N j)) =
          discreteValueW f L g hmesh htri U t₀ T lam N j P) := by
  classical
  have ⟨u₀, hu₀⟩ := hU_ne
  choose uOpt huOpt_mem huOpt_eq using
    fun (j : ℕ) (hj : j < N) (P : Euc[d]) (hP : P ∈ meshVertices mesh) ↦
      exists_min_discreteValueW_vertex hmesh htri hU_comp hU_ne hf_bdd hc_bdd ht hj hδ hconv
        hinw hP
  refine ⟨fun j P ↦ if h : j < N ∧ P ∈ meshVertices mesh then uOpt j h.1 P h.2 else u₀,
    fun j hj P hP ↦ ?_, fun j hj P hP ↦ ?_⟩
  · simp [hj, hP, huOpt_mem]
  · simp only [hj, hP, and_self, ↓reduceDIte]; exact huOpt_eq j hj P hP

/-- Theorem 2 at mesh vertices: extending a nodewise DPP minimizer
`uNodeOpt n` at step `n` with an `(n + 1)`-optimal control array for
`P' := P + h • f P (uNodeOpt n P) t_n` produces an optimal control array `uArr` for
`discreteValueW ... n P` satisfying `uArr n P = uNodeOpt n P`. -/
theorem exists_min_discreteCost_at_vertex_extending (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf ML Mg : ℝ}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (ht : t₀ ≤ T) {N n : ℕ} (hn : n < N)
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    {uNodeOpt : ℕ → Euc[d] → Euc[m]}
    (hu_mem : ∀ j < N, ∀ Q ∈ meshVertices mesh, uNodeOpt j Q ∈ U)
    (hu_opt : ∀ j < N, ∀ Q ∈ meshVertices mesh,
      hstep t₀ T N * L Q (uNodeOpt j Q) (gridTime t₀ T N j) +
        deltaH t₀ T N lam * discreteValueW f L g hmesh htri U t₀ T lam N (j + 1)
          (Q + hstep t₀ T N • f Q (uNodeOpt j Q) (gridTime t₀ T N j)) =
        discreteValueW f L g hmesh htri U t₀ T lam N j Q)
    {P : Euc[d]} (hP : P ∈ meshVertices mesh) :
    ∃ uArr, IsDiscreteCtrl mesh U n N uArr ∧ uArr n P = uNodeOpt n P ∧
      discreteCost f L g hmesh htri t₀ T lam N n P uArr =
        discreteValueW f L g hmesh htri U t₀ T lam N n P := by
  let P' := P + hstep t₀ T N • f P (uNodeOpt n P) (gridTime t₀ T N n)
  obtain ⟨uNext, huNext, huNext_eq⟩ := exists_min_discreteCost (lam := lam) hmesh htri hU_comp
    hU_ne hf_bdd hc_bdd ht (Nat.zero_lt_of_lt hn) hn hconv hinw P'
  have huNext' := isDiscreteCtrl_iff.mp huNext
  let uArr : ℕ → Euc[d] → Euc[m] := fun j Q ↦ if j = n then uNodeOpt n Q else uNext j Q
  refine ⟨uArr, isDiscreteCtrl_iff.mpr fun j hnj hjN Q hQ ↦ ?_, by simp [uArr], ?_⟩
  · dsimp only [uArr]
    split_ifs <;> first | exact hu_mem n hn Q hQ | exact huNext' j (by omega) hjN Q hQ
  · have hcost_next : discreteCost f L g hmesh htri t₀ T lam N (n + 1) P' uArr =
        discreteCost f L g hmesh htri t₀ T lam N (n + 1) P' uNext :=
      discreteCost_congr fun j hnj _ Q _ ↦ by
        dsimp only [uArr]; split_ifs with h <;> first | exact absurd h (by omega) | rfl
    rw [discreteCost_step f L g hmesh htri t₀ T lam hn P uArr,
      (funext fun Q ↦ by simp [uArr] : uArr n = uNodeOpt n),
      interpCost_def, p1NodalInterp_apply_vertex _ hP,
      interpDyn_def, p1NodalInterp_apply_vertex _ hP]
    change hstep t₀ T N * L P (uNodeOpt n P) (gridTime t₀ T N n) +
      deltaH t₀ T N lam * discreteCost f L g hmesh htri t₀ T lam N (n + 1) P' uArr = _
    rw [hcost_next, huNext_eq]; exact hu_opt n hn P hP

end NodewiseMinimizers

/-! ### 5. Fully Discrete Scheme (`\eqref{fully_discrete}`): Continuity and Vertex Attainment -/

section FullyDiscreteScheme

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Continuity of the fully discrete $P_1$ finite element value function `fullyDiscreteV ... n`
on `closure Ω`. -/
theorem continuousOn_fullyDiscreteV (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ) (g : Euc[d] → ℝ)
    (U : Set Euc[m]) (t₀ T lam : ℝ) (N n : ℕ) :
    ContinuousOn (fullyDiscreteV f L g hmesh htri U t₀ T lam N n) (closure Ω) :=
  (fullyDiscreteV f L g hmesh htri U t₀ T lam N n).continuousOn_closure

/-- Attainment of the vertex-level Bellman minimum in the fully discrete scheme
`\eqref{fully_discrete}` on compact nonempty `U`. -/
theorem exists_min_fullyDiscreteV_vertex (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf ML Mg : ℝ}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (ht : t₀ ≤ T) {N n : ℕ} (hn : n < N)
    (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    {P : Euc[d]} (hP : P ∈ meshVertices mesh) :
    ∃ uOpt ∈ U,
      hstep t₀ T N * L P uOpt (gridTime t₀ T N n) +
        deltaH t₀ T N lam * fullyDiscreteV f L g hmesh htri U t₀ T lam N (n + 1)
          (P + hstep t₀ T N • f P uOpt (gridTime t₀ T N n)) =
        fullyDiscreteV f L g hmesh htri U t₀ T lam N n P := by
  have hv_cont := continuousOn_fullyDiscreteV hmesh htri f L g U t₀ T lam N (n + 1)
  obtain ⟨uOpt, huOpt, huOpt_eq⟩ := exists_min_vertex_bellman hmesh hU_comp hU_ne hf_bdd hc_bdd
    ht hn hinw hv_cont hP (lam := lam)
  refine ⟨uOpt, huOpt,
    (fullyDiscreteV_step_vertex f L g hmesh htri U t₀ T lam hn hP).symm ▸ huOpt_eq⟩

end FullyDiscreteScheme

end Papers.arxiv_2602_16574

end
