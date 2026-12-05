module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Triloki Nath, Manohar Choudhary, Ram K.
   Pandey, "A Generalized $(k,m)$ Heron Problem:Optimality Conditions and Algorithm",
   arXiv:2601.11555, https://arxiv.org/abs/2601.11555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11555.Defs
public import Papers.arxiv_2601_11555.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# First-Order Optimality Conditions for the Generalized `(k, m)`-Heron Problem

Section 3.4 (`eq:UnconstrainedObjective`, `thm:optimality`) and Section 3.3 (`Borish-Condition`)
of `km-Heron-Manuscript-upload.tex` (`arXiv:2601.11555v1`), proved under standard Lean axioms.

## Main declarations

- `heronAugmentedObjective`, `isHeronSolution_iff_zero_mem_erealSubdifferential`,
  `erealSubdifferential_heronAugmentedObjective_eq`,
  `mem_erealSubdifferential_heronAugmentedObjective_iff`, `heronGrad`, `norm_sq_heronGrad_le`,
  `norm_heronGrad_le`, `heronPairCost`, `hilbertSubdiff_heronPairCost`,
  `hasGradientAt_heronPairCost`, `hasGradientAt_heronObjective`,
  `hilbertSubdiff_heronObjective_eq_singleton`, `normal_xPart_eq_of_optimality`,
  `normal_yPart_eq_of_optimality`, `sum_normalCone_eq_zero_of_optimality`,
  `isHeronSolution_iff_neg_heronGrad_mem_normalCone`, `isHeronSolution_iff_normalCone_of_ne`,
  `isHeronSolution_iff_normalCone`, `isHeronSolution_one_iff_normalCone`,
  `isMinOn_heronReducedObjective_iff_normalCone`, `optimality_halfplane_witness`.

## Source correspondence

Section 3.4 (`eq:UnconstrainedObjective`, `thm:optimality`, `(O1)`–`(O3)`) and Section 3.3
(`Borish-Condition`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_11555

open Filter Set Topology
open scoped BigOperators InnerProductSpace Pointwise

/-! ### 1. Unconstrained indicator reformulation -/

section IndicatorReformulation

/-- Unconstrained augmented objective `(heronObjective k m Z : EReal) + δ_A(Z)`
(`eq:UnconstrainedObjective`). -/
noncomputable def heronAugmentedObjective {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) (Z : HeronVec n k m) : EReal :=
  (heronObjective k m Z : EReal) + Optimization.erealIndicator (heronFeasibleSet S C) Z

theorem heronAugmentedObjective_def {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n))) (C : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (Z : HeronVec n k m) : heronAugmentedObjective S C Z =
      (heronObjective k m Z : EReal) + Optimization.erealIndicator (heronFeasibleSet S C) Z := rfl

@[simp, grind =] theorem heronAugmentedObjective_of_mem {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {Z : HeronVec n k m} (hZ : Z ∈ heronFeasibleSet S C) :
    heronAugmentedObjective S C Z = (heronObjective k m Z : EReal) := by
  rw [heronAugmentedObjective_def, Optimization.erealIndicator_of_mem hZ, add_zero]

@[simp, grind =] theorem heronAugmentedObjective_of_notMem {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {Z : HeronVec n k m} (hZ : Z ∉ heronFeasibleSet S C) :
    heronAugmentedObjective S C Z = ⊤ := by
  rw [heronAugmentedObjective_def, Optimization.erealIndicator_of_notMem hZ,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

@[simp] theorem heronAugmentedObjective_ne_bot {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n))) (C : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (Z : HeronVec n k m) : heronAugmentedObjective S C Z ≠ ⊥ := by
  by_cases hZ : Z ∈ heronFeasibleSet S C <;> simp [hZ]

@[simp, grind =] theorem heronAugmentedObjective_eq_top_iff {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {Z : HeronVec n k m} : heronAugmentedObjective S C Z = ⊤ ↔ Z ∉ heronFeasibleSet S C := by
  by_cases hZ : Z ∈ heronFeasibleSet S C <;> simp [hZ]

/-- `Z` solves the generalized `(k, m)`-Heron problem iff `0` lies in the extended-real
subdifferential of `heronAugmentedObjective S C` at `Z` (`eq:UnconstrainedObjective`). -/
theorem isHeronSolution_iff_zero_mem_erealSubdifferential {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {Z : HeronVec n k m} : IsHeronSolution S C Z ↔
      (0 : HeronVec n k m) ∈ Optimization.erealSubdifferential (heronAugmentedObjective S C) Z := by
  rw [isHeronSolution_iff, isMinOn_iff, Optimization.mem_erealSubdifferential_iff]
  simp only [heronAugmentedObjective_ne_bot, ne_eq, not_false_eq_true,
    heronAugmentedObjective_eq_top_iff, not_not, inner_zero_left, EReal.coe_zero, add_zero,
    true_and]
  refine ⟨fun ⟨hZ, hmin⟩ ↦ ⟨hZ, fun W ↦ ?_⟩, fun ⟨hZ, hsub⟩ ↦ ⟨hZ, fun W hW ↦ ?_⟩⟩
  · by_cases hW : W ∈ heronFeasibleSet S C
    · simpa [heronAugmentedObjective_of_mem hZ, heronAugmentedObjective_of_mem hW] using hmin W hW
    · simp [hW]
  · simpa [heronAugmentedObjective_of_mem hZ, heronAugmentedObjective_of_mem hW] using hsub W

private lemma convex_epigraph_erealIndicator {H : Type*} [AddCommGroup H] [Module ℝ H]
    {Ω : Set H} (hΩ : Convex ℝ Ω) :
    Convex ℝ {p : H × ℝ | Optimization.erealIndicator Ω p.1 ≤ p.2} := by
  have heq : {p : H × ℝ | Optimization.erealIndicator Ω p.1 ≤ p.2} = Ω ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨x, r⟩; by_cases hx : x ∈ Ω <;> simp [hx]
  exact heq ▸ hΩ.prod (convex_Ici 0)

/-- Moreau–Rockafellar subdifferential splitting of `heronAugmentedObjective S C` at a feasible
point `Z` when all sets `S i` and `C j` are convex. -/
theorem erealSubdifferential_heronAugmentedObjective_eq {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS_cv : ∀ i : Fin k, Convex ℝ (S i)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    {Z : HeronVec n k m} (hZ : Z ∈ heronFeasibleSet S C) :
    Optimization.erealSubdifferential (heronAugmentedObjective S C) Z =
      Optimization.hilbertSubdiff (heronObjective k m) Z +
        Optimization.normalCone (heronFeasibleSet S C) Z := by
  have hobj_conv : Convex ℝ {q : HeronVec n k m × ℝ | (heronObjective k m q.1 : EReal) ≤ q.2} := by
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set (HeronVec n k m)))
      (u := heronObjective k m)).1 (convexOn_heronObjective k m)
  have hqual : ∃ x₀ : HeronVec n k m, Optimization.erealIndicator (heronFeasibleSet S C) x₀ ≠ ⊤ ∧
      (heronObjective k m x₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (heronObjective k m w : EReal) ≤ M :=
    ⟨Z, by rw [Optimization.erealIndicator_of_mem hZ]; exact EReal.zero_ne_top,
      EReal.coe_ne_top _, heronObjective k m Z + 1,
      ((continuous_heronObjective k m).continuousAt.eventually
        (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
  have hadd := TauCeti.subdifferential_innerₗ_add_eq (H₁ := HeronVec n k m)
    (convex_epigraph_erealIndicator (convex_heronFeasibleSet hS_cv hC_cv)) hobj_conv
    (Optimization.erealIndicator_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual Z
  have hfun : Optimization.erealIndicator (heronFeasibleSet S C) +
      (fun z ↦ (heronObjective k m z : EReal)) = heronAugmentedObjective S C :=
    funext fun _ ↦ add_comm _ _
  rwa [hfun, ← Optimization.erealSubdifferential_def, ← Optimization.erealSubdifferential_def,
    erealSubdifferential_erealIndicator_eq_normalCone (heronFeasibleSet S C) Z,
    ← Optimization.hilbertSubdiff_def, add_comm] at hadd

theorem mem_erealSubdifferential_heronAugmentedObjective_iff {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS_cv : ∀ i : Fin k, Convex ℝ (S i)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    {Z w : HeronVec n k m} (hZ : Z ∈ heronFeasibleSet S C) :
    w ∈ Optimization.erealSubdifferential (heronAugmentedObjective S C) Z ↔
      ∃ v ∈ Optimization.hilbertSubdiff (heronObjective k m) Z,
        ∃ n ∈ Optimization.normalCone (heronFeasibleSet S C) Z, v + n = w := by
  rw [erealSubdifferential_heronAugmentedObjective_eq hS_cv hC_cv hZ, Set.mem_add]

end IndicatorReformulation

/-! ### 2. Gradient and singleton subdifferential of `heronObjective` -/

section GradientAndSubdifferential

/-- Gradient vector of `heronObjective k m` at `Z` (totalized via `0⁻¹ = 0` on coincident
pairs). -/
noncomputable def heronGrad {n k m : ℕ} (Z : HeronVec n k m) : HeronVec n k m :=
  mkHeronVec
    (fun i ↦ ∑ j : Fin m, (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j))
    (fun j ↦ ∑ i : Fin k, (‖yPart Z j - xPart Z i‖⁻¹) • (yPart Z j - xPart Z i))

theorem heronGrad_def {n k m : ℕ} (Z : HeronVec n k m) :
    heronGrad Z = mkHeronVec
      (fun i ↦ ∑ j : Fin m, (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j))
      (fun j ↦ ∑ i : Fin k, (‖yPart Z j - xPart Z i‖⁻¹) • (yPart Z j - xPart Z i)) := rfl

@[simp, grind =] theorem xPart_heronGrad {n k m : ℕ} (Z : HeronVec n k m) (i : Fin k) :
    xPart (heronGrad Z) i =
      ∑ j : Fin m, (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j) := rfl

@[simp, grind =] theorem yPart_heronGrad {n k m : ℕ} (Z : HeronVec n k m) (j : Fin m) :
    yPart (heronGrad Z) j =
      ∑ i : Fin k, (‖yPart Z j - xPart Z i‖⁻¹) • (yPart Z j - xPart Z i) := rfl

private lemma norm_inv_norm_smul_le_one {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖(‖w‖⁻¹) • w‖ ≤ 1 := by
  by_cases hw : w = 0 <;> [simp [hw];
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]]

/-- Explicit squared-norm bound `‖heronGrad Z‖ ^ 2 ≤ k * m * (m + k)`. -/
theorem norm_sq_heronGrad_le {n k m : ℕ} (Z : HeronVec n k m) :
    ‖heronGrad Z‖ ^ 2 ≤ (k : ℝ) * m * (m + k) := by
  have hx_i (i : Fin k) : ‖xPart (heronGrad Z) i‖ ≤ m := by
    rw [xPart_heronGrad]; exact (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ norm_inv_norm_smul_le_one _).trans (by simp)
  have hy_j (j : Fin m) : ‖yPart (heronGrad Z) j‖ ≤ k := by
    rw [yPart_heronGrad]; exact (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ norm_inv_norm_smul_le_one _).trans (by simp)
  rw [norm_sq_heronVec]
  calc (∑ i : Fin k, ‖xPart (heronGrad Z) i‖ ^ 2) + ∑ j : Fin m, ‖yPart (heronGrad Z) j‖ ^ 2
      ≤ (k : ℝ) * (m : ℝ) ^ 2 + (m : ℝ) * (k : ℝ) ^ 2 := add_le_add
        ((Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hx_i i) 2).trans (by simp))
        ((Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hy_j j) 2).trans (by simp))
    _ = (k : ℝ) * m * (m + k) := by ring

/-- Explicit norm bound `‖heronGrad Z‖ ≤ Real.sqrt (k * m * (m + k))`. -/
theorem norm_heronGrad_le {n k m : ℕ} (Z : HeronVec n k m) :
    ‖heronGrad Z‖ ≤ Real.sqrt (k * m * (m + k)) :=
  le_of_sq_le_sq ((norm_sq_heronGrad_le Z).trans_eq (Real.sq_sqrt (by positivity)).symm)
    (Real.sqrt_nonneg _)

/-- Pairwise Euclidean distance term `‖xPart Z i - yPart Z j‖` in `heronObjective k m Z`. -/
noncomputable def heronPairCost {n k m : ℕ} (i : Fin k) (j : Fin m)
    (Z : HeronVec n k m) : ℝ := ‖xPart Z i - yPart Z j‖

theorem heronPairCost_def {n k m : ℕ} (i : Fin k) (j : Fin m) (Z : HeronVec n k m) :
    heronPairCost i j Z = ‖xPart Z i - yPart Z j‖ := rfl

@[simp, grind =] theorem heronPairCost_mkHeronVec {n k m : ℕ} (i : Fin k) (j : Fin m)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin n)) :
    heronPairCost i j (mkHeronVec x y) = ‖x i - y j‖ := rfl

private lemma convexOn_heronPairCost {n k m : ℕ} (i : Fin k) (j : Fin m) :
    ConvexOn ℝ Set.univ (heronPairCost (n := n) i j) := by
  refine ⟨convex_univ, fun Z _ W _ a b ha hb _ ↦ ?_⟩
  simp only [heronPairCost_def, smul_eq_mul, xPart_add, xPart_smul, yPart_add, yPart_smul]
  rw [show (a • xPart Z i + b • xPart W i) - (a • yPart Z j + b • yPart W j) =
      a • (xPart Z i - yPart Z j) + b • (xPart W i - yPart W j) by rw [smul_sub, smul_sub]; abel]
  exact (norm_add_le _ _).trans <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private noncomputable def heronPairGrad {n k m : ℕ} (i : Fin k) (j : Fin m)
    (Z : HeronVec n k m) : HeronVec n k m :=
  let u := (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j)
  mkHeronVec (fun i' ↦ if i' = i then u else 0) (fun j' ↦ if j' = j then -u else 0)

private lemma sum_heronPairGrad {n k m : ℕ} (Z : HeronVec n k m) :
    ∑ p : Fin k × Fin m, heronPairGrad p.1 p.2 Z = heronGrad Z := by
  rw [heronVec_eq_iff]; refine ⟨fun i₀ ↦ ?_, fun j₀ ↦ ?_⟩
  · change PiLp.proj (𝕜 := ℝ) 2 _ (Sum.inl i₀) (∑ p : Fin k × Fin m, heronPairGrad p.1 p.2 Z) = _
    rw [map_sum, Fintype.sum_prod_type, xPart_heronGrad, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [PiLp.proj_apply, ← xPart_def, heronPairGrad, eq_comm]
  · change PiLp.proj (𝕜 := ℝ) 2 _ (Sum.inr j₀) (∑ p : Fin k × Fin m, heronPairGrad p.1 p.2 Z) = _
    rw [map_sum, Fintype.sum_prod_type, yPart_heronGrad]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [PiLp.proj_apply, ← yPart_def, heronPairGrad, eq_comm, norm_sub_rev, ← smul_neg, neg_sub]

/-- Subdifferential of `heronPairCost i j` at `Z` when `xPart Z i ≠ yPart Z j`. -/
theorem hilbertSubdiff_heronPairCost {n k m : ℕ} {i : Fin k} {j : Fin m} {Z : HeronVec n k m}
    (hne : xPart Z i ≠ yPart Z j) : Optimization.hilbertSubdiff (heronPairCost i j) Z =
      {mkHeronVec
        (fun i' ↦ if i' = i then (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j) else 0)
        (fun j' ↦ if j' = j then -((‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j))
          else 0)} := by
  have heq : heronPairCost i j = fun W : HeronVec n k m ↦ ‖W (Sum.inl i) - W (Sum.inr j)‖ := rfl
  rw [heq, hilbertSubdiff_pairDist Sum.inl_ne_inr hne]; congr 1
  refine PiLp.ext fun idx ↦ ?_; rcases idx with i' | j'
  · simp [← xPart_def, ← yPart_def]
  · simp [← xPart_def, ← yPart_def, ← smul_neg]

/-- Gradient of `heronPairCost i j` at `Z` when `xPart Z i ≠ yPart Z j`. -/
theorem hasGradientAt_heronPairCost {n k m : ℕ} {i : Fin k} {j : Fin m} {Z : HeronVec n k m}
    (hne : xPart Z i ≠ yPart Z j) : HasGradientAt (heronPairCost i j)
      (mkHeronVec
        (fun i' ↦ if i' = i then (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j) else 0)
        (fun j' ↦ if j' = j then -((‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j))
          else 0)) Z := by
  let L : HeronVec n k m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ⊕ Fin m ↦ EuclideanSpace ℝ (Fin n)) (Sum.inl i) -
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ⊕ Fin m ↦ EuclideanSpace ℝ (Fin n)) (Sum.inr j)
  have hnorm0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖)
      (InnerProductSpace.toDual ℝ _ ((‖L Z‖⁻¹) • L Z)) (L Z) := by
    simpa only [sub_zero] using
      (hasGradientAt_norm_sub (x₀ := L Z) (b := 0) (sub_ne_zero.2 hne)).hasFDerivAt
  refine hasGradientAt_iff_hasFDerivAt.2 ((hnorm0.comp Z L.hasFDerivAt).congr_fderiv ?_)
  ext V
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply, inner_heronVec,
    xPart_mkHeronVec, yPart_mkHeronVec]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp),
    Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (by simp)]
  simp only [↓reduceIte, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right]; rfl

/-- Gradient of `heronObjective k m` at `Z` whenever `xPart Z i ≠ yPart Z j` for all `i, j`. -/
theorem hasGradientAt_heronObjective {n k m : ℕ} {Z : HeronVec n k m}
    (hne : ∀ (i : Fin k) (j : Fin m), xPart Z i ≠ yPart Z j) :
    HasGradientAt (heronObjective k m) (heronGrad Z) Z := by
  have hsum : HasFDerivAt (fun W : HeronVec n k m ↦ ∑ p : Fin k × Fin m, heronPairCost p.1 p.2 W)
      (∑ p : Fin k × Fin m, InnerProductSpace.toDual ℝ (HeronVec n k m) (heronPairGrad p.1 p.2 Z))
      Z := HasFDerivAt.fun_sum fun p _ ↦ (hasGradientAt_heronPairCost (hne p.1 p.2)).hasFDerivAt
  have hfun : (fun W : HeronVec n k m ↦ ∑ p : Fin k × Fin m, heronPairCost p.1 p.2 W) =
      heronObjective k m := by ext W; rw [Fintype.sum_prod_type]; rfl
  rw [hfun, ← map_sum (InnerProductSpace.toDual ℝ (HeronVec n k m)), sum_heronPairGrad] at hsum
  exact hasGradientAt_iff_hasFDerivAt.2 hsum

private lemma finset_sum_singleton {H ι : Type*} [AddCommMonoid H] (s : Finset ι) (g : ι → H) :
    ∑ i ∈ s, ({g i} : Set H) = {∑ i ∈ s, g i} := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Subdifferential of `heronObjective k m` at `Z` reduces to `{heronGrad Z}` whenever
`xPart Z i ≠ yPart Z j` for all `i, j`. -/
theorem hilbertSubdiff_heronObjective_eq_singleton {n k m : ℕ} {Z : HeronVec n k m}
    (hne : ∀ (i : Fin k) (j : Fin m), xPart Z i ≠ yPart Z j) :
    Optimization.hilbertSubdiff (heronObjective k m) Z = {heronGrad Z} := by
  have hfun : heronObjective k m =
      fun W : HeronVec n k m ↦ ∑ p : Fin k × Fin m, heronPairCost p.1 p.2 W := by
    ext W; rw [Fintype.sum_prod_type]; rfl
  rw [hfun, hilbertSubdiff_sum_eq_of_continuous Finset.univ
    (fun p : Fin k × Fin m ↦ heronPairCost p.1 p.2) (fun p _ ↦ convexOn_heronPairCost p.1 p.2)
    (fun p _ ↦ ((continuous_xPart p.1).sub (continuous_yPart p.2)).norm)]
  calc ∑ p : Fin k × Fin m, Optimization.hilbertSubdiff (heronPairCost p.1 p.2) Z
      = ∑ p : Fin k × Fin m, {heronPairGrad p.1 p.2 Z} :=
        Finset.sum_congr rfl fun p _ ↦ hilbertSubdiff_heronPairCost (hne p.1 p.2)
    _ = {∑ p : Fin k × Fin m, heronPairGrad p.1 p.2 Z} := finset_sum_singleton _ _
    _ = {heronGrad Z} := by rw [sum_heronPairGrad]

end GradientAndSubdifferential

/-! ### 3. First-order optimality conditions and `k = 1` specialization -/

section OptimalityConditions

/-- Rearranged normal-cone formula `(O1)` for `x`-blocks. -/
theorem normal_xPart_eq_of_optimality {n k m : ℕ} {Z : HeronVec n k m} {i : Fin k}
    {v : EuclideanSpace ℝ (Fin n)}
    (hO1 : (∑ j : Fin m, (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j)) + v = 0) :
    v = -(∑ j : Fin m, (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j)) ∧
      v = ∑ j : Fin m, (‖xPart Z i - yPart Z j‖⁻¹) • (yPart Z j - xPart Z i) := by
  have hv := eq_neg_of_add_eq_zero_right hO1; refine ⟨hv, ?_⟩
  rw [hv, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_neg, neg_sub]

/-- Rearranged normal-cone formula `(O2)` for `y`-blocks. -/
theorem normal_yPart_eq_of_optimality {n k m : ℕ} {Z : HeronVec n k m} {j : Fin m}
    {v : EuclideanSpace ℝ (Fin n)}
    (hO2 : (∑ i : Fin k, (‖yPart Z j - xPart Z i‖⁻¹) • (yPart Z j - xPart Z i)) + v = 0) :
    v = -(∑ i : Fin k, (‖yPart Z j - xPart Z i‖⁻¹) • (yPart Z j - xPart Z i)) ∧
      v = ∑ i : Fin k, (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j) := by
  have hv := eq_neg_of_add_eq_zero_right hO2; refine ⟨hv, ?_⟩
  rw [hv, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_neg, neg_sub, norm_sub_rev]

/-- Global equilibrium `(O3)`: summing `(O1)` over `i` and `(O2)` over `j` yields
`∑ i, nS i + ∑ j, nC j = 0`. -/
theorem sum_normalCone_eq_zero_of_optimality {n k m : ℕ} {Z : HeronVec n k m}
    {nS : Fin k → EuclideanSpace ℝ (Fin n)} {nC : Fin m → EuclideanSpace ℝ (Fin n)}
    (hO1 : ∀ i : Fin k,
      (∑ j : Fin m, (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j)) + nS i = 0)
    (hO2 : ∀ j : Fin m,
      (∑ i : Fin k, (‖yPart Z j - xPart Z i‖⁻¹) • (yPart Z j - xPart Z i)) + nC j = 0) :
    ∑ i : Fin k, nS i + ∑ j : Fin m, nC j = 0 := by
  rw [Finset.sum_congr rfl (fun i _ ↦ (normal_xPart_eq_of_optimality (hO1 i)).2),
    Finset.sum_congr rfl (fun j _ ↦ (normal_yPart_eq_of_optimality (hO2 j)).2),
    Finset.sum_comm (f := fun j i ↦ (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← smul_add, sub_add_sub_cancel', sub_self, smul_zero]

/-- Compact normal-cone characterization of optimality (`thm:optimality`) at
`Z ∈ heronFeasibleSet S C` with `∀ i j, xPart Z i ≠ yPart Z j`:
`IsHeronSolution S C Z ↔ -heronGrad Z ∈ normalCone A Z`. -/
theorem isHeronSolution_iff_neg_heronGrad_mem_normalCone {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS_cv : ∀ i : Fin k, Convex ℝ (S i)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    {Z : HeronVec n k m} (hZ : Z ∈ heronFeasibleSet S C)
    (hne : ∀ (i : Fin k) (j : Fin m), xPart Z i ≠ yPart Z j) :
    IsHeronSolution S C Z ↔ -heronGrad Z ∈ Optimization.normalCone (heronFeasibleSet S C) Z := by
  rw [isHeronSolution_iff_zero_mem_erealSubdifferential,
    mem_erealSubdifferential_heronAugmentedObjective_iff hS_cv hC_cv hZ,
    hilbertSubdiff_heronObjective_eq_singleton hne]
  refine ⟨?_, fun h ↦ ⟨heronGrad Z, Set.mem_singleton _, -heronGrad Z, h, add_neg_cancel _⟩⟩
  rintro ⟨v, hv, n, hn, hsum⟩; rw [Set.mem_singleton_iff] at hv; subst hv
  rwa [show -heronGrad Z = n from (eq_neg_of_add_eq_zero_right hsum).symm]

/-- First-order optimality conditions `(O1)`–`(O3)` (`thm:optimality`) for a feasible point `Z`
satisfying `∀ i j, xPart Z i ≠ yPart Z j` when all sets `S i` and `C j` are convex. -/
theorem isHeronSolution_iff_normalCone_of_ne {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS_cv : ∀ i : Fin k, Convex ℝ (S i)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    {Z : HeronVec n k m} (hZ : Z ∈ heronFeasibleSet S C)
    (hne : ∀ (i : Fin k) (j : Fin m), xPart Z i ≠ yPart Z j) : IsHeronSolution S C Z ↔
      ∃ (nS : Fin k → EuclideanSpace ℝ (Fin n)) (nC : Fin m → EuclideanSpace ℝ (Fin n)),
        (∀ i : Fin k, nS i ∈ Optimization.normalCone (S i) (xPart Z i)) ∧
        (∀ j : Fin m, nC j ∈ Optimization.normalCone (C j) (yPart Z j)) ∧
        (∀ i : Fin k,
          (∑ j : Fin m, (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j)) + nS i = 0) ∧
        (∀ j : Fin m,
          (∑ i : Fin k, (‖yPart Z j - xPart Z i‖⁻¹) • (yPart Z j - xPart Z i)) + nC j = 0) ∧
        (∑ i : Fin k, nS i + ∑ j : Fin m, nC j = 0) := by
  rw [isHeronSolution_iff_neg_heronGrad_mem_normalCone hS_cv hC_cv hZ hne,
    normalCone_heronFeasibleSet_iff]
  refine ⟨fun ⟨hS_nc, hC_nc⟩ ↦ ?_, fun ⟨nS, nC, hS_nc, hC_nc, hO1, hO2, _⟩ ↦ ⟨fun i ↦ ?_,
    fun j ↦ ?_⟩⟩
  · have h1 : ∀ i, (∑ j : Fin m, (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j)) +
        xPart (-heronGrad Z) i = 0 := fun i ↦ by rw [xPart_neg, xPart_heronGrad, add_neg_cancel]
    have h2 : ∀ j, (∑ i : Fin k, (‖yPart Z j - xPart Z i‖⁻¹) • (yPart Z j - xPart Z i)) +
        yPart (-heronGrad Z) j = 0 := fun j ↦ by rw [yPart_neg, yPart_heronGrad, add_neg_cancel]
    exact ⟨_, _, hS_nc, hC_nc, h1, h2, sum_normalCone_eq_zero_of_optimality h1 h2⟩
  · rw [xPart_neg, xPart_heronGrad, ← (normal_xPart_eq_of_optimality (hO1 i)).1]; exact hS_nc i
  · rw [yPart_neg, yPart_heronGrad, ← (normal_yPart_eq_of_optimality (hO2 j)).1]; exact hC_nc j

/-- **First-Order Optimality Conditions** (`thm:optimality`): for convex families `S i` and `C j`
with pairwise disjoint `S i` and `C j`, a feasible point `Z` solves the generalized `(k, m)`-Heron
problem if and only if there exist `nS i ∈ N_{S_i}(x_i)` and `nC j ∈ N_{C_j}(y_j)` satisfying
`(O1)`–`(O3)`. -/
theorem isHeronSolution_iff_normalCone {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS_cv : ∀ i : Fin k, Convex ℝ (S i)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hdisj : ∀ (i : Fin k) (j : Fin m), Disjoint (S i) (C j))
    {Z : HeronVec n k m} (hZ : Z ∈ heronFeasibleSet S C) : IsHeronSolution S C Z ↔
      ∃ (nS : Fin k → EuclideanSpace ℝ (Fin n)) (nC : Fin m → EuclideanSpace ℝ (Fin n)),
        (∀ i : Fin k, nS i ∈ Optimization.normalCone (S i) (xPart Z i)) ∧
        (∀ j : Fin m, nC j ∈ Optimization.normalCone (C j) (yPart Z j)) ∧
        (∀ i : Fin k,
          (∑ j : Fin m, (‖xPart Z i - yPart Z j‖⁻¹) • (xPart Z i - yPart Z j)) + nS i = 0) ∧
        (∀ j : Fin m,
          (∑ i : Fin k, (‖yPart Z j - xPart Z i‖⁻¹) • (yPart Z j - xPart Z i)) + nC j = 0) ∧
        (∑ i : Fin k, nS i + ∑ j : Fin m, nC j = 0) :=
  isHeronSolution_iff_normalCone_of_ne hS_cv hC_cv hZ fun i j heq ↦
    (hdisj i j).notMem_of_mem_left ((mem_heronFeasibleSet_iff.mp hZ).1 i)
      (heq ▸ (mem_heronFeasibleSet_iff.mp hZ).2 j)

/-- `k = 1` specialization of `isHeronSolution_iff_normalCone` (`thm:optimality`,
`Borish-Condition`) at `x₀ ∈ S₁` paired with `Optimization.metricProj (C j) x₀`. -/
theorem isHeronSolution_one_iff_normalCone {n m : ℕ}
    {S₁ : Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS₁_cv : Convex ℝ S₁) (hC_ne : ∀ j : Fin m, (C j).Nonempty)
    (hC_cl : ∀ j : Fin m, IsClosed (C j)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hdisj : ∀ j : Fin m, Disjoint S₁ (C j)) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S₁) :
    IsHeronSolution (fun _ : Fin 1 ↦ S₁) C
        (mkHeronVec (fun _ ↦ x₀) (fun j ↦ Optimization.metricProj (C j) x₀)) ↔
      -∑ j : Fin m, ((‖x₀ - Optimization.metricProj (C j) x₀‖⁻¹) •
            (x₀ - Optimization.metricProj (C j) x₀)) ∈ Optimization.normalCone S₁ x₀ := by
  let p : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ Optimization.metricProj (C j) x₀
  let Z₀ : HeronVec n 1 m := mkHeronVec (fun _ ↦ x₀) p
  have hZ₀ : Z₀ ∈ heronFeasibleSet (fun _ : Fin 1 ↦ S₁) C := mem_heronFeasibleSet_iff.2
    ⟨fun _ ↦ hx₀, fun j ↦ Optimization.metricProj_mem (hC_ne j) (hC_cl j) (hC_cv j) x₀⟩
  rw [isHeronSolution_iff_normalCone (fun _ ↦ hS₁_cv) hC_cv (fun _ j ↦ hdisj j) hZ₀]
  refine ⟨fun ⟨nS, _, hS_nc, _, hO1, _, _⟩ ↦ by
    simpa [Z₀, p, (normal_xPart_eq_of_optimality (hO1 0)).1] using hS_nc 0, fun hN ↦ ?_⟩
  let nS : Fin 1 → EuclideanSpace ℝ (Fin n) := fun _ ↦ -∑ j : Fin m, (‖x₀ - p j‖⁻¹) • (x₀ - p j)
  let nC : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ (‖x₀ - p j‖⁻¹) • (x₀ - p j)
  have hO1 : ∀ i, (∑ j, (‖xPart Z₀ i - yPart Z₀ j‖⁻¹) • (xPart Z₀ i - yPart Z₀ j)) + nS i = 0 :=
    fun _ ↦ by simp [Z₀, p, nS, add_neg_cancel]
  have hO2 : ∀ j, (∑ i, (‖yPart Z₀ j - xPart Z₀ i‖⁻¹) • (yPart Z₀ j - xPart Z₀ i)) + nC j = 0 :=
    fun j ↦ by simp only [Fin.sum_univ_one, Z₀, xPart_mkHeronVec, yPart_mkHeronVec, nC,
      norm_sub_rev (p j) x₀, ← smul_add, sub_add_sub_cancel', sub_self, smul_zero]
  refine ⟨nS, nC, fun _ ↦ hN, fun j ↦ Optimization.mem_normalCone_iff.2
    ⟨Optimization.metricProj_mem (hC_ne j) (hC_cl j) (hC_cv j) x₀, fun y hy ↦ ?_⟩, hO1, hO2,
    sum_normalCone_eq_zero_of_optimality hO1 hO2⟩
  change ⟪(‖x₀ - p j‖⁻¹) • (x₀ - p j), y - p j⟫_ℝ ≤ 0; rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _))
    (Optimization.inner_sub_metricProj_le_zero (hC_ne j) (hC_cl j) (hC_cv j) x₀ hy)

/-- First-order optimality condition for the reduced `k = 1` generalized Heron problem
(`Borish-Condition`): `x₀ ∈ S₁` minimizes `heronReducedObjective C` over `S₁` iff
`-∑ j, (Metric.infDist x₀ (C j))⁻¹ • (x₀ - metricProj (C j) x₀) ∈ normalCone S₁ x₀`. -/
theorem isMinOn_heronReducedObjective_iff_normalCone {n m : ℕ}
    {S₁ : Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS₁_cv : Convex ℝ S₁) (hC_ne : ∀ j : Fin m, (C j).Nonempty)
    (hC_cl : ∀ j : Fin m, IsClosed (C j)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hdisj : ∀ j : Fin m, Disjoint S₁ (C j)) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S₁) :
    IsMinOn (heronReducedObjective C) S₁ x₀ ↔
      -∑ j : Fin m, ((Metric.infDist x₀ (C j))⁻¹ • (x₀ - Optimization.metricProj (C j) x₀)) ∈
        Optimization.normalCone S₁ x₀ := by
  rw [show IsMinOn (heronReducedObjective C) S₁ x₀ ↔ IsHeronSolution (fun _ : Fin 1 ↦ S₁) C
      (mkHeronVec (fun _ ↦ x₀) (fun j ↦ Optimization.metricProj (C j) x₀)) from
    Iff.trans ⟨fun h ↦ ⟨hx₀, h⟩, fun h ↦ h.2⟩
      (isMinOn_heronReducedObjective_iff hC_ne hC_cl hC_cv x₀),
    isHeronSolution_one_iff_normalCone hS₁_cv hC_ne hC_cl hC_cv hdisj hx₀]
  have hdist : (∑ j : Fin m, (‖x₀ - Optimization.metricProj (C j) x₀‖⁻¹) •
      (x₀ - Optimization.metricProj (C j) x₀)) =
      ∑ j : Fin m, (Metric.infDist x₀ (C j))⁻¹ • (x₀ - Optimization.metricProj (C j) x₀) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [norm_sub_metricProj_eq_infDist (hC_ne j) (hC_cl j) (hC_cv j) x₀]
  rw [hdist]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`k = 2, m = 2`): separated closed half-planes
`S i = {x | x 0 ≤ -1}` and `C j = {y | 1 ≤ y 0}` admit `xPart Z i = (-1, 0)`,
`yPart Z j = (1, 0)`. -/
theorem optimality_halfplane_witness :
    let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {x | x 0 ≤ -1}
    let C : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {y | 1 ≤ y 0}
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let Z : HeronVec 2 2 2 := mkHeronVec (fun _ ↦ xStar) (fun _ ↦ yStar)
    (∀ i, Convex ℝ (S i)) ∧ (∀ j, Convex ℝ (C j)) ∧ (∀ i j, Disjoint (S i) (C j)) ∧
      Z ∈ heronFeasibleSet S C ∧ IsHeronSolution S C Z := by
  intro S C xStar yStar Z
  have hS_cv : ∀ i, Convex ℝ (S i) := fun _ x hx y hy a b ha hb _ ↦ by
    change a * x 0 + b * y 0 ≤ -1; change x 0 ≤ -1 at hx; change y 0 ≤ -1 at hy; nlinarith
  have hC_cv : ∀ j, Convex ℝ (C j) := fun _ x hx y hy a b ha hb _ ↦ by
    change 1 ≤ a * x 0 + b * y 0; change 1 ≤ x 0 at hx; change 1 ≤ y 0 at hy; nlinarith
  have hdisj : ∀ i j, Disjoint (S i) (C j) := fun _ _ ↦ Set.disjoint_left.2 fun x hxS hxC ↦ by
    change x 0 ≤ -1 at hxS; change 1 ≤ x 0 at hxC; linarith
  have hZ : Z ∈ heronFeasibleSet S C := mem_heronFeasibleSet_iff.2
    ⟨fun _ ↦ by change (-1 : ℝ) ≤ -1; rfl, fun _ ↦ by change (1 : ℝ) ≤ 1; rfl⟩
  have hnorm : ‖xStar - yStar‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue]
    have h4 : (xStar.ofLp 0 - yStar.ofLp 0) ^ 2 + (xStar.ofLp 1 - yStar.ofLp 1) ^ 2 = 2 ^ 2 := by
      dsimp [xStar, yStar]; norm_num
    rw [h4, Real.sqrt_sq zero_le_two]
  have hunit : (‖xStar - yStar‖⁻¹) • (xStar - yStar) = xStar := by
    rw [hnorm]; ext idx; fin_cases idx <;> simp [xStar, yStar]; norm_num
  have hunit' : (‖yStar - xStar‖⁻¹) • (yStar - xStar) = yStar := by
    rw [norm_sub_rev, ← neg_sub xStar yStar, smul_neg, hunit]
    ext idx; fin_cases idx <;> simp [xStar, yStar]
  refine ⟨hS_cv, hC_cv, hdisj, hZ, (isHeronSolution_iff_normalCone hS_cv hC_cv hdisj hZ).2
    ⟨fun _ ↦ (2 : ℝ) • yStar, fun _ ↦ (2 : ℝ) • xStar,
      fun _ ↦ Optimization.mem_normalCone_iff.2 ⟨by change (-1 : ℝ) ≤ -1; rfl, fun w hw ↦ by
        simp only [Z, xPart_mkHeronVec, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
          conj_trivial]
        change (w 0 - -1) * (2 * 1) + (w 1 - 0) * (2 * 0) ≤ 0; change w 0 ≤ -1 at hw; linarith⟩,
      fun _ ↦ Optimization.mem_normalCone_iff.2 ⟨by change (1 : ℝ) ≤ 1; rfl, fun w hw ↦ by
        simp only [Z, yPart_mkHeronVec, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
          conj_trivial]
        change (w 0 - 1) * (2 * -1) + (w 1 - 0) * (2 * 0) ≤ 0; change 1 ≤ w 0 at hw; linarith⟩,
      fun _ ↦ by simp only [Z, xPart_mkHeronVec, yPart_mkHeronVec, hunit, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]; ext idx; fin_cases idx <;> simp [xStar, yStar],
      fun _ ↦ by simp only [Z, xPart_mkHeronVec, yPart_mkHeronVec, hunit', Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]; ext idx; fin_cases idx <;> simp [xStar, yStar],
      by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
         ext idx; fin_cases idx <;> simp [xStar, yStar]⟩⟩

end OptimalityConditions

end Papers.arxiv_2601_11555
