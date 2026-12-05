module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanchun Wang, Ronojoy Adhikari, Michael E.
   Cates, "Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy
   Minimization and Dynamics", arXiv:2602.22977 (v2), https://arxiv.org/abs/2602.22977, DOI:
   https://doi.org/10.1063/5.0331589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22977.ArcConcatenation
public import PaperLib.Dynamics.Flow.SubmanifoldChart

import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Local Submanifold Structure, $N = 4$ Isolation, and $N \ge 6$ Families of Closed Minimizers

This module formalizes the local manifold analysis of closed two-phase sharp-interface minimizers
for even interface counts $N = 2M \ge 4$ from H. Wang, R. Adhikari, and M. E. Cates, *Coupling
between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy Minimization and
Dynamics* (`arXiv:2602.22977v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.22977».admissibleTangentSubspace`,
  `Papers.«arxiv-2602.22977».finrank_admissibleTangentSubspace`,
  `Papers.«arxiv-2602.22977».admissibleClosureMap`,
  `Papers.«arxiv-2602.22977».hasStrictFDerivAt_admissibleClosureMap`,
  `Papers.«arxiv-2602.22977».surjective_admissibleClosureDeriv`: $(2M - 2)$-dimensional admissible
  subspace, closure map $\Phi$, strict derivative, and generic rank-$2$ surjectivity ($M \ge 2$).
* `Papers.«arxiv-2602.22977».submanifoldChart_of_surjective`,
  `Papers.«arxiv-2602.22977».admissibleClosureMap_submanifoldChart`,
  `Papers.«arxiv-2602.22977».admissibleClosureMap_four_locally_isolated`,
  `Papers.«arxiv-2602.22977».exists_nonEqualSplit_closed_of_three_le`,
  `Papers.«arxiv-2602.22977».admissibleClosure_benchmark_four`,
  `Papers.«arxiv-2602.22977».admissibleClosure_benchmark_six`: smooth $(2M - 4)$-dimensional
  `Dynamics.SubmanifoldChart`, $N = 4$ isolation, $N \ge 6$ families, and $N = 4, 6$ benchmarks.

## Source correspondence

* Section III.B (`sec: analysis`, lines 529–531) and Appendix C (`secapp: sharp`, lines 1336–1364;
  Proposition C.5, `prop:local_manifold_closure`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_22977

open Real Complex Filter Topology

/-! ### Section 1: Admissible Perturbation Subspace of Dimension $d = 2M - 2 = N - 2$ -/

/-- Linear constraint map $(\delta_0, \dots, \delta_{2M-1}) \mapsto
(\sum_{r < M} \delta_{2r}, \sum_{r < M} \delta_{2r+1})$. -/
def phaseConstraintLinearMap (M : ℕ) : (Fin (2 * M) → ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun δ := (∑ r : Fin M, δ ⟨2 * r.1, by omega⟩, ∑ r : Fin M, δ ⟨2 * r.1 + 1, by omega⟩)
  map_add' _ _ := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext <;> simp [← Finset.mul_sum]

/-- Pointwise evaluation of `phaseConstraintLinearMap`. -/
theorem phaseConstraintLinearMap_apply (M : ℕ) (δ : Fin (2 * M) → ℝ) :
    phaseConstraintLinearMap M δ =
      (∑ r : Fin M, δ ⟨2 * r.1, by omega⟩, ∑ r : Fin M, δ ⟨2 * r.1 + 1, by omega⟩) := by rfl

/-- Admissible tangent subspace of perturbations with vanishing even and odd phase sums. -/
def admissibleTangentSubspace (M : ℕ) : Submodule ℝ (Fin (2 * M) → ℝ) :=
  LinearMap.ker (phaseConstraintLinearMap M)

/-- Membership characterization for `admissibleTangentSubspace`. -/
theorem mem_admissibleTangentSubspace_iff {M : ℕ} (δ : Fin (2 * M) → ℝ) :
    δ ∈ admissibleTangentSubspace M ↔ (∑ r : Fin M, δ ⟨2 * r.1, by omega⟩ = 0) ∧
      (∑ r : Fin M, δ ⟨2 * r.1 + 1, by omega⟩ = 0) := by
  simp [admissibleTangentSubspace, phaseConstraintLinearMap_apply, Prod.ext_iff]

/-- Surjectivity of `phaseConstraintLinearMap` for $M \ge 1$. -/
theorem surjective_phaseConstraintLinearMap {M : ℕ} (hM : 1 ≤ M) :
    Function.Surjective (phaseConstraintLinearMap M) := by
  rintro ⟨a, b⟩; let r₀ : Fin M := ⟨0, hM⟩
  refine ⟨fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else 0, ?_⟩
  ext <;> simp only [phaseConstraintLinearMap_apply] <;> rw [Finset.sum_eq_single r₀]
  · simp [r₀]
  · intro r _ hr; simp [show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h), show 2 * r.1 ≠ 1 by omega]
  · intro hnotmem; exact (hnotmem (Finset.mem_univ r₀)).elim
  · simp [r₀]
  · intro r _ hr; simp [show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]
  · intro hnotmem; exact (hnotmem (Finset.mem_univ r₀)).elim

/-- Real dimension $2M - 2$ of `admissibleTangentSubspace M` for $M \ge 1$. -/
theorem finrank_admissibleTangentSubspace {M : ℕ} (hM : 1 ≤ M) :
    Module.finrank ℝ (admissibleTangentSubspace M) = 2 * M - 2 := by
  have h_rn := LinearMap.finrank_range_add_finrank_ker (phaseConstraintLinearMap M)
  have h_top : Module.finrank ℝ (LinearMap.range (phaseConstraintLinearMap M)) = 2 := by
    rw [LinearMap.range_eq_top.mpr (surjective_phaseConstraintLinearMap hM), finrank_top,
      Module.finrank_prod, Module.finrank_self]
  rw [h_top, Module.finrank_pi, Fintype.card_fin] at h_rn
  change 2 + Module.finrank ℝ (admissibleTangentSubspace M) = 2 * M at h_rn; omega

/-- A linear map into $\mathbb{R}^2$ has range of dimension $2$ if and only if it is
surjective. -/
theorem finrank_range_eq_two_iff_surjective {M : ℕ}
    (DΦ : admissibleTangentSubspace M →ₗ[ℝ] (ℝ × ℝ)) :
    Module.finrank ℝ (LinearMap.range DΦ) = 2 ↔ Function.Surjective DΦ := by
  have hfin2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  rw [← LinearMap.range_eq_top]
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans hfin2.symm),
    fun h ↦ by rw [h, finrank_top, hfin2]⟩

/-- Kernel dimension $2M - 4$ for a full-rank linear map on `admissibleTangentSubspace M`
($M \ge 1$). -/
theorem finrank_ker_eq_sub_four {M : ℕ} (hM : 1 ≤ M)
    (DΦ : admissibleTangentSubspace M →ₗ[ℝ] (ℝ × ℝ))
    (hDΦ : Module.finrank ℝ (LinearMap.range DΦ) = 2) :
    Module.finrank ℝ (LinearMap.ker DΦ) = 2 * M - 4 := by
  have h_rn := LinearMap.finrank_range_add_finrank_ker DΦ
  rw [hDΦ, finrank_admissibleTangentSubspace hM] at h_rn; omega

/-- Trivial kernel for a full-rank linear map on `admissibleTangentSubspace 2`. -/
theorem ker_eq_bot_of_two (DΦ : admissibleTangentSubspace 2 →ₗ[ℝ] (ℝ × ℝ))
    (hDΦ : Module.finrank ℝ (LinearMap.range DΦ) = 2) : LinearMap.ker DΦ = ⊥ :=
  Submodule.finrank_eq_zero.mp (finrank_ker_eq_sub_four (by decide : 1 ≤ 2) DΦ hDΦ)

/-- At least two kernel dimensions for a full-rank linear map on `admissibleTangentSubspace M`
($M \ge 3$). -/
theorem two_le_finrank_ker_of_three_le {M : ℕ} (hM : 3 ≤ M)
    (DΦ : admissibleTangentSubspace M →ₗ[ℝ] (ℝ × ℝ))
    (hDΦ : Module.finrank ℝ (LinearMap.range DΦ) = 2) :
    2 ≤ Module.finrank ℝ (LinearMap.ker DΦ) := by
  have h := finrank_ker_eq_sub_four (by omega : 1 ≤ M) DΦ hDΦ; omega

/-! ### Section 2: Concrete $2M$-Arc Closure Map on `admissibleTangentSubspace M` -/

/-- Equal-split reference turning angles $\theta_+$ (even $i$) and $\theta_-$ (odd $i$). -/
def equalSplitTurningAngle (θPlus θMinus : ℝ) (M : ℕ) (i : Fin (2 * M)) : ℝ :=
  if i.1 % 2 = 0 then θPlus else θMinus

/-- Even-indexed components of `equalSplitTurningAngle` equal $\theta_+$. -/
@[simp, grind =]
theorem equalSplitTurningAngle_even (θPlus θMinus : ℝ) (M : ℕ) {r : ℕ}
    (hr : 2 * r < 2 * M) : equalSplitTurningAngle θPlus θMinus M ⟨2 * r, hr⟩ = θPlus := by
  simp [equalSplitTurningAngle]

/-- Odd-indexed components of `equalSplitTurningAngle` equal $\theta_-$. -/
@[simp, grind =]
theorem equalSplitTurningAngle_odd (θPlus θMinus : ℝ) (M : ℕ) {r : ℕ}
    (hr : 2 * r + 1 < 2 * M) : equalSplitTurningAngle θPlus θMinus M ⟨2 * r + 1, hr⟩ = θMinus :=
  by simp [equalSplitTurningAngle, Nat.add_mod]

private theorem cumTurningAngle_equalSplitTurningAngle_even (θPlus θMinus : ℝ) (M : ℕ) {r : ℕ}
    (hr : r ≤ M) : cumTurningAngle (equalSplitTurningAngle θPlus θMinus M) (2 * r) =
      (r : ℝ) * (θPlus + θMinus) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
      cumTurningAngle_succ_nat _ (by omega : 2 * r + 1 < 2 * M),
      cumTurningAngle_succ_nat _ (by omega : 2 * r < 2 * M), ih (Nat.le_of_succ_le hr)]
    simp only [equalSplitTurningAngle_even, equalSplitTurningAngle_odd, Nat.cast_add,
      Nat.cast_one]; ring

private theorem cumTurningAngle_equalSplitTurningAngle_odd (θPlus θMinus : ℝ) (M : ℕ) {r : ℕ}
    (hr : r < M) : cumTurningAngle (equalSplitTurningAngle θPlus θMinus M) (2 * r + 1) =
      (r : ℝ) * (θPlus + θMinus) + θPlus := by
  rw [cumTurningAngle_succ_nat _ (by omega : 2 * r < 2 * M),
    cumTurningAngle_equalSplitTurningAngle_even _ _ _ hr.le, equalSplitTurningAngle_even]

/-- Perturbed arc lengths $l_i(\delta) = (\Delta\theta^{\mathrm{eq}}_i + \delta_i) / \kappa_i$. -/
noncomputable def perturbedArcLength (κPlus κMinus θPlus θMinus : ℝ) (M : ℕ)
    (δ : admissibleTangentSubspace M) (i : Fin (2 * M)) : ℝ :=
  (equalSplitTurningAngle θPlus θMinus M i + δ.1 i) / altCurvature κPlus κMinus M i

/-- Pointwise evaluation of `perturbedArcLength`. -/
theorem perturbedArcLength_apply (κPlus κMinus θPlus θMinus : ℝ) (M : ℕ)
    (δ : admissibleTangentSubspace M) (i : Fin (2 * M)) :
    perturbedArcLength κPlus κMinus θPlus θMinus M δ i =
      (equalSplitTurningAngle θPlus θMinus M i + δ.1 i) / altCurvature κPlus κMinus M i := by rfl

/-- Turning angle of the $i$-th perturbed arc equals $\Delta\theta^{\mathrm{eq}}_i + \delta_i$. -/
theorem arcTurningAngle_perturbedArcLength {κPlus κMinus : ℝ} (θPlus θMinus : ℝ) {M : ℕ}
    (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0) (δ : admissibleTangentSubspace M) (i : Fin (2 * M)) :
    arcTurningAngle (altCurvature κPlus κMinus M)
      (perturbedArcLength κPlus κMinus θPlus θMinus M δ) i =
      equalSplitTurningAngle θPlus θMinus M i + δ.1 i := by
  rw [funext (perturbedArcLength_apply κPlus κMinus θPlus θMinus M δ)]
  exact arcTurningAngle_div_eq (altCurvature_ne_zero hκP hκM M) i

/-- Complex closure map $\Phi_{\mathbb{C}}(\delta) = \sum_{i=0}^{2M-1} v_i(\delta)$. -/
noncomputable def admissibleClosureComplex (κPlus κMinus θPlus θMinus : ℝ) (M : ℕ)
    (δ : admissibleTangentSubspace M) : ℂ :=
  totalArcDisplacement (altCurvature κPlus κMinus M)
    (perturbedArcLength κPlus κMinus θPlus θMinus M δ)

/-- Real $\mathbb{R}^2$-valued closure map $\Phi(\delta)$ on `admissibleTangentSubspace M`. -/
noncomputable def admissibleClosureMap (κPlus κMinus θPlus θMinus : ℝ) (M : ℕ)
    (δ : admissibleTangentSubspace M) : ℝ × ℝ :=
  ((admissibleClosureComplex κPlus κMinus θPlus θMinus M δ).re,
   (admissibleClosureComplex κPlus κMinus θPlus θMinus M δ).im)

/-- Pointwise evaluation of `admissibleClosureMap`. -/
theorem admissibleClosureMap_apply (κPlus κMinus θPlus θMinus : ℝ) (M : ℕ)
    (δ : admissibleTangentSubspace M) : admissibleClosureMap κPlus κMinus θPlus θMinus M δ =
      ((admissibleClosureComplex κPlus κMinus θPlus θMinus M δ).re,
       (admissibleClosureComplex κPlus κMinus θPlus θMinus M δ).im) := by rfl

/-- Vanishing of `admissibleClosureMap` is equivalent to vanishing of
`admissibleClosureComplex`. -/
theorem admissibleClosureMap_eq_zero_iff_complex (κPlus κMinus θPlus θMinus : ℝ) (M : ℕ)
    (δ : admissibleTangentSubspace M) : admissibleClosureMap κPlus κMinus θPlus θMinus M δ =
      (0, 0) ↔ admissibleClosureComplex κPlus κMinus θPlus θMinus M δ = 0 := by
  rw [admissibleClosureMap_apply, Prod.ext_iff, Complex.ext_iff]; simp

/-- At zero perturbation $\delta = 0$, `perturbedArcLength` recovers `equalSplitLength`. -/
theorem perturbedArcLength_zero_eq_equalSplitLength {κPlus κMinus θPlus θMinus LPlus LMinus : ℝ}
    {M : ℕ} (hM : 1 ≤ M) (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0)
    (hθP : (M : ℝ) * θPlus = κPlus * LPlus) (hθM : (M : ℝ) * θMinus = κMinus * LMinus) :
    perturbedArcLength κPlus κMinus θPlus θMinus M 0 = equalSplitLength LPlus LMinus M := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext ⟨k, hk⟩; rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hk_eq : (⟨r + r, hk⟩ : Fin (2 * M)) = ⟨2 * r, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk_eq, perturbedArcLength_apply, equalSplitTurningAngle_even, altCurvature_even,
      equalSplitLength_even, Submodule.coe_zero, Pi.zero_apply, add_zero,
      div_eq_div_iff hκP hM_ne]; linarith
  · rw [perturbedArcLength_apply, equalSplitTurningAngle_odd, altCurvature_odd,
      equalSplitLength_odd, Submodule.coe_zero, Pi.zero_apply, add_zero,
      div_eq_div_iff hκM hM_ne]; linarith

/-- The equal-split reference configuration ($\delta = 0$) satisfies geometric closure when
$M \nmid m$. -/
theorem admissibleClosureMap_zero {κPlus κMinus θPlus θMinus : ℝ} {M : ℕ} (m : ℤ)
    (hM : 1 ≤ M) (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0) (hndvd : ¬ ((M : ℤ) ∣ m))
    (hturn : (M : ℝ) * (θPlus + θMinus) = 2 * Real.pi * (m : ℝ)) :
    admissibleClosureMap κPlus κMinus θPlus θMinus M 0 = (0, 0) := by
  rw [admissibleClosureMap_eq_zero_iff_complex]
  unfold admissibleClosureComplex
  let LP := (M : ℝ) * θPlus / κPlus; let LM := (M : ℝ) * θMinus / κMinus
  have hLP : (M : ℝ) * θPlus = κPlus * LP := by dsimp [LP]; field_simp [hκP]
  have hLM : (M : ℝ) * θMinus = κMinus * LM := by dsimp [LM]; field_simp [hκM]
  rw [perturbedArcLength_zero_eq_equalSplitLength (LPlus := LP) (LMinus := LM) hM hκP hκM hLP hLM]
  exact totalArcDisplacement_equalSplit_eq_zero m (by omega) hndvd (by linarith)

/-- Total turning angle of `perturbedArcLength` equals $M(\theta_+ + \theta_-)$ independently of
$\delta \in \mathcal{A}_M$. -/
theorem totalArcTurning_perturbedArcLength {κPlus κMinus : ℝ} (θPlus θMinus : ℝ) {M : ℕ}
    (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0) (δ : admissibleTangentSubspace M) :
    totalArcTurning (altCurvature κPlus κMinus M)
      (perturbedArcLength κPlus κMinus θPlus θMinus M δ) = (M : ℝ) * (θPlus + θMinus) := by
  rw [totalArcTurning_eq_sum_even_add_odd]
  rcases (mem_admissibleTangentSubspace_iff δ.1).mp δ.2 with ⟨heven, hodd⟩
  simp only [arcTurningAngle_perturbedArcLength θPlus θMinus hκP hκM δ,
    equalSplitTurningAngle_even, equalSplitTurningAngle_odd, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, heven, hodd, add_zero]
  ring

/-- Total perturbed arc lengths of the dense and dilute phases remain fixed at
$M\theta_+ / \kappa_+$ and $M\theta_- / \kappa_-$ when $\kappa_\pm \neq 0$. -/
theorem sum_phase_perturbedArcLength (κPlus κMinus θPlus θMinus : ℝ) (M : ℕ)
    (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0) (δ : admissibleTangentSubspace M) :
    (∑ r : Fin M, perturbedArcLength κPlus κMinus θPlus θMinus M δ ⟨2 * r.1, by omega⟩ =
      (M : ℝ) * θPlus / κPlus) ∧
    (∑ r : Fin M, perturbedArcLength κPlus κMinus θPlus θMinus M δ ⟨2 * r.1 + 1, by omega⟩ =
      (M : ℝ) * θMinus / κMinus) := by
  rcases (mem_admissibleTangentSubspace_iff δ.1).mp δ.2 with ⟨heven, hodd⟩
  constructor
  · refine mul_left_cancel₀ hκP ?_
    rw [Finset.mul_sum, mul_div_cancel₀ _ hκP]
    calc ∑ r : Fin M,
            κPlus * perturbedArcLength κPlus κMinus θPlus θMinus M δ ⟨2 * r.1, by omega⟩
        = ∑ r : Fin M, (equalSplitTurningAngle θPlus θMinus M ⟨2 * r.1, by omega⟩ +
            δ.1 ⟨2 * r.1, by omega⟩) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [perturbedArcLength_apply, altCurvature_even, mul_div_cancel₀ _ hκP]
      _ = (M : ℝ) * θPlus := by
          simp only [equalSplitTurningAngle_even, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, heven, add_zero]
  · refine mul_left_cancel₀ hκM ?_
    rw [Finset.mul_sum, mul_div_cancel₀ _ hκM]
    calc ∑ r : Fin M,
            κMinus * perturbedArcLength κPlus κMinus θPlus θMinus M δ ⟨2 * r.1 + 1, by omega⟩
        = ∑ r : Fin M, (equalSplitTurningAngle θPlus θMinus M ⟨2 * r.1 + 1, by omega⟩ +
            δ.1 ⟨2 * r.1 + 1, by omega⟩) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [perturbedArcLength_apply, altCurvature_odd, mul_div_cancel₀ _ hκM]
      _ = (M : ℝ) * θMinus := by
          simp only [equalSplitTurningAngle_odd, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hodd, add_zero]

/-- Vanishing of `admissibleClosureMap` characterizes geometric closure
`IsClosedArcConfiguration`. -/
theorem admissibleClosureMap_eq_zero_iff_isClosed {κPlus κMinus θPlus θMinus : ℝ} {M : ℕ} (m : ℤ)
    (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0)
    (hturn : (M : ℝ) * (θPlus + θMinus) = 2 * Real.pi * (m : ℝ))
    (δ : admissibleTangentSubspace M) : admissibleClosureMap κPlus κMinus θPlus θMinus M δ =
      (0, 0) ↔ IsClosedArcConfiguration m (altCurvature κPlus κMinus M)
        (perturbedArcLength κPlus κMinus θPlus θMinus M δ) := by
  rw [admissibleClosureMap_eq_zero_iff_complex, isClosedArcConfiguration_iff,
    totalArcTurning_perturbedArcLength θPlus θMinus hκP hκM δ]
  unfold admissibleClosureComplex
  exact ⟨fun h ↦ ⟨hturn, h⟩, fun h ↦ h.2⟩

/-- Telescoping representation of `admissibleClosureComplex` over the $M$ dense/dilute pairs. -/
theorem admissibleClosureComplex_eq_telescoped {κPlus κMinus θPlus θMinus : ℝ} {M : ℕ} (m : ℤ)
    (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0)
    (hturn : (M : ℝ) * (θPlus + θMinus) = 2 * Real.pi * (m : ℝ))
    (δ : admissibleTangentSubspace M) :
    let S := cumTurningAngle (arcTurningAngle (altCurvature κPlus κMinus M)
      (perturbedArcLength κPlus κMinus θPlus θMinus M δ))
    admissibleClosureComplex κPlus κMinus θPlus θMinus M δ =
      (((1 / κPlus - 1 / κMinus : ℝ) : ℂ) / Complex.I) *
        ∑ r : Fin M, (Complex.exp (Complex.I * (S (2 * r.1 + 1) : ℂ)) -
          Complex.exp (Complex.I * (S (2 * r.1) : ℂ))) := by
  intro S
  unfold admissibleClosureComplex
  rw [totalArcDisplacement_eq_sum_even_add_odd]
  have heven : (∑ r : Fin M, arcDisplacement (altCurvature κPlus κMinus M)
      (perturbedArcLength κPlus κMinus θPlus θMinus M δ) ⟨2 * r.1, by omega⟩) =
      (1 / (Complex.I * (κPlus : ℂ))) * ∑ r : Fin M,
        (Complex.exp (Complex.I * (S (2 * r.1 + 1) : ℂ)) -
          Complex.exp (Complex.I * (S (2 * r.1) : ℂ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [arcDisplacement_of_ne_zero _ _ (by simpa using hκP), altCurvature_even]; dsimp [S]; ring
  have htel : (∑ r : Fin M, (Complex.exp (Complex.I * (S (2 * r.1 + 2) : ℂ)) -
      Complex.exp (Complex.I * (S (2 * r.1) : ℂ)))) = 0 := by
    let f : ℕ → ℂ := fun k ↦ Complex.exp (Complex.I * (S (2 * k) : ℂ))
    have hSM : S (2 * M) = 2 * Real.pi * (m : ℝ) := by
      dsimp [S]
      rw [cumTurningAngle_arcTurningAngle_last,
        totalArcTurning_perturbedArcLength θPlus θMinus hκP hκM δ, hturn]
    rw [show (∑ r : Fin M, (Complex.exp (Complex.I * (S (2 * r.1 + 2) : ℂ)) -
        Complex.exp (Complex.I * (S (2 * r.1) : ℂ)))) = ∑ k ∈ Finset.range M, (f (k + 1) - f k) by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp [f]; rw [Nat.mul_succ],
      Finset.sum_range_sub f M]
    dsimp [f]; rw [hSM, cexp_I_mul_two_pi_int, show S 0 = 0 from cumTurningAngle_zero _]; simp
  have hodd : (∑ r : Fin M, arcDisplacement (altCurvature κPlus κMinus M)
      (perturbedArcLength κPlus κMinus θPlus θMinus M δ) ⟨2 * r.1 + 1, by omega⟩) =
      -(1 / (Complex.I * (κMinus : ℂ))) * ∑ r : Fin M,
        (Complex.exp (Complex.I * (S (2 * r.1 + 1) : ℂ)) -
          Complex.exp (Complex.I * (S (2 * r.1) : ℂ))) := by
    have h1 : (∑ r : Fin M, arcDisplacement (altCurvature κPlus κMinus M)
        (perturbedArcLength κPlus κMinus θPlus θMinus M δ) ⟨2 * r.1 + 1, by omega⟩) =
        (1 / (Complex.I * (κMinus : ℂ))) * ∑ r : Fin M,
          (Complex.exp (Complex.I * (S (2 * r.1 + 2) : ℂ)) -
            Complex.exp (Complex.I * (S (2 * r.1 + 1) : ℂ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [arcDisplacement_of_ne_zero _ _ (by simpa using hκM), altCurvature_odd]; dsimp [S]; ring
    have hsplit : (∑ r : Fin M, (Complex.exp (Complex.I * (S (2 * r.1 + 2) : ℂ)) -
        Complex.exp (Complex.I * (S (2 * r.1 + 1) : ℂ)))) =
        (∑ r : Fin M, (Complex.exp (Complex.I * (S (2 * r.1 + 2) : ℂ)) -
          Complex.exp (Complex.I * (S (2 * r.1) : ℂ)))) -
        ∑ r : Fin M, (Complex.exp (Complex.I * (S (2 * r.1 + 1) : ℂ)) -
          Complex.exp (Complex.I * (S (2 * r.1) : ℂ))) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hsplit, htel, zero_sub]; ring
  rw [heven, hodd]; push_cast
  field_simp [I_ne_zero, ofReal_ne_zero.mpr hκP, ofReal_ne_zero.mpr hκM]; ring

/-! ### Section 3: Smoothness, Strict Fréchet Derivative, and Generic Rank-$2$ Surjectivity -/

/-- Continuous linear functional $\delta \mapsto \sum_{j < k} \delta_j$ on $\mathcal{A}_M$. -/
noncomputable def cumPerturbationCLM (M : ℕ) (k : ℕ) : admissibleTangentSubspace M →L[ℝ] ℝ :=
  ∑ j : Fin (2 * M) with j.1 < k,
    (ContinuousLinearMap.proj j).comp (admissibleTangentSubspace M).subtypeL

private theorem cumPerturbationCLM_eq_sum (M : ℕ) (k : ℕ) (δ : admissibleTangentSubspace M) :
    cumPerturbationCLM M k δ = ∑ j : Fin (2 * M) with j.1 < k, δ.1 j := by
  simp [cumPerturbationCLM]

/-- Evaluation of `cumPerturbationCLM` as `cumTurningAngle` of the perturbation vector. -/
theorem cumPerturbationCLM_apply (M : ℕ) (k : ℕ)
    (δ : admissibleTangentSubspace M) : cumPerturbationCLM M k δ = cumTurningAngle δ.1 k := by
  induction k with
  | zero => simp [cumPerturbationCLM_eq_sum]
  | succ k ih =>
    by_cases hk : k < 2 * M
    · have hfilt : Finset.filter (fun j : Fin (2 * M) ↦ j.1 < k + 1) Finset.univ =
          insert (⟨k, hk⟩ : Fin (2 * M))
            (Finset.filter (fun j : Fin (2 * M) ↦ j.1 < k) Finset.univ) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [cumPerturbationCLM_eq_sum, hfilt, Finset.sum_insert (by simp), add_comm,
        ← cumPerturbationCLM_eq_sum, ih, cumTurningAngle_succ_nat _ hk]
    · have hfilt : Finset.filter (fun j : Fin (2 * M) ↦ j.1 < k + 1) Finset.univ =
          Finset.filter (fun j : Fin (2 * M) ↦ j.1 < k) Finset.univ := by
        ext j
        have hj : j.1 < 2 * M := j.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [cumPerturbationCLM_eq_sum, hfilt, ← cumPerturbationCLM_eq_sum, ih,
        cumTurningAngle_succ_eq_self (by omega)]

private theorem cumTurningAngle_perturbed_eq {κPlus κMinus : ℝ} (θPlus θMinus : ℝ) {M : ℕ}
    (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0) (δ : admissibleTangentSubspace M) (k : ℕ) :
    cumTurningAngle (arcTurningAngle (altCurvature κPlus κMinus M)
      (perturbedArcLength κPlus κMinus θPlus θMinus M δ)) k =
      cumTurningAngle (equalSplitTurningAngle θPlus θMinus M) k + cumPerturbationCLM M k δ := by
  rw [show arcTurningAngle (altCurvature κPlus κMinus M)
      (perturbedArcLength κPlus κMinus θPlus θMinus M δ) =
      fun i ↦ equalSplitTurningAngle θPlus θMinus M i + δ.1 i from
      funext (arcTurningAngle_perturbedArcLength θPlus θMinus hκP hκM δ),
    cumTurningAngle_add, cumPerturbationCLM_apply]

private theorem cexp_sub_div_I_re_im (a b : ℝ) :
    ((Complex.exp (Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (a : ℂ))) / Complex.I).re =
      Real.sin b - Real.sin a ∧
    ((Complex.exp (Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (a : ℂ))) / Complex.I).im =
      Real.cos a - Real.cos b := by
  have hdivI : ∀ z : ℂ, z / Complex.I = -z * Complex.I := fun z ↦ by
    rw [div_eq_iff Complex.I_ne_zero]
    calc z = -z * (-1) := by ring
      _ = -z * (Complex.I * Complex.I) := by rw [Complex.I_mul_I]
      _ = -z * Complex.I * Complex.I := by ring
  rw [hdivI, mul_comm Complex.I (b : ℂ), mul_comm Complex.I (a : ℂ), Complex.exp_mul_I,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; constructor <;> ring

private theorem admissibleClosureMap_eq_real_sum {κPlus κMinus : ℝ} (θPlus θMinus : ℝ) {M : ℕ}
    (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0) (δ : admissibleTangentSubspace M) :
    let S0 := cumTurningAngle (equalSplitTurningAngle θPlus θMinus M)
    admissibleClosureMap κPlus κMinus θPlus θMinus M δ =
      (∑ i : Fin (2 * M), (Real.sin (S0 (i.1 + 1) + cumPerturbationCLM M (i.1 + 1) δ) -
          Real.sin (S0 i.1 + cumPerturbationCLM M i.1 δ)) / altCurvature κPlus κMinus M i,
       ∑ i : Fin (2 * M), (Real.cos (S0 i.1 + cumPerturbationCLM M i.1 δ) -
          Real.cos (S0 (i.1 + 1) + cumPerturbationCLM M (i.1 + 1) δ)) /
          altCurvature κPlus κMinus M i) := by
  intro S0
  rw [admissibleClosureMap_apply]
  unfold admissibleClosureComplex
  rcases totalArcDisplacement_re_im (altCurvature κPlus κMinus M)
      (perturbedArcLength κPlus κMinus θPlus θMinus M δ) with ⟨hre_sum, him_sum⟩
  have hterm : ∀ i : Fin (2 * M),
      let z := arcDisplacement (altCurvature κPlus κMinus M)
        (perturbedArcLength κPlus κMinus θPlus θMinus M δ) i
      z.re = (Real.sin (S0 (i.1 + 1) + cumPerturbationCLM M (i.1 + 1) δ) -
          Real.sin (S0 i.1 + cumPerturbationCLM M i.1 δ)) / altCurvature κPlus κMinus M i ∧
      z.im = (Real.cos (S0 i.1 + cumPerturbationCLM M i.1 δ) -
          Real.cos (S0 (i.1 + 1) + cumPerturbationCLM M (i.1 + 1) δ)) /
          altCurvature κPlus κMinus M i := fun i ↦ by
    intro z
    have hz : z = ((Complex.exp (Complex.I *
          ((S0 (i.1 + 1) + cumPerturbationCLM M (i.1 + 1) δ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((S0 i.1 + cumPerturbationCLM M i.1 δ : ℝ) : ℂ))) /
        Complex.I) / (altCurvature κPlus κMinus M i : ℂ) := by
      dsimp [z, S0]
      rw [arcDisplacement_of_ne_zero _ _ (altCurvature_ne_zero hκP hκM M i),
        cumTurningAngle_perturbed_eq θPlus θMinus hκP hκM δ (i.1 + 1),
        cumTurningAngle_perturbed_eq θPlus θMinus hκP hκM δ i.1, div_div]
    rcases cexp_sub_div_I_re_im (S0 i.1 + cumPerturbationCLM M i.1 δ)
      (S0 (i.1 + 1) + cumPerturbationCLM M (i.1 + 1) δ) with ⟨hre, him⟩
    rw [hz, Complex.div_ofReal_re, Complex.div_ofReal_im, hre, him]
    exact ⟨rfl, rfl⟩
  rw [hre_sum, him_sum]
  ext
  · dsimp only
    exact Finset.sum_congr rfl fun i _ ↦ (hterm i).1
  · dsimp only
    exact Finset.sum_congr rfl fun i _ ↦ (hterm i).2

/-- Smoothness ($C^n$ for all $n \le \omega$) of `admissibleClosureMap` for nonzero phase
curvatures. -/
@[fun_prop]
theorem contDiff_admissibleClosureMap {n : WithTop ℕ∞} {κPlus κMinus : ℝ} (θPlus θMinus : ℝ)
    (M : ℕ) (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0) :
    ContDiff ℝ n (admissibleClosureMap κPlus κMinus θPlus θMinus M) := by
  rw [funext (admissibleClosureMap_eq_real_sum θPlus θMinus hκP hκM)]
  have hθ : ∀ k : ℕ, ContDiff ℝ n (fun δ : admissibleTangentSubspace M ↦
      cumTurningAngle (equalSplitTurningAngle θPlus θMinus M) k + cumPerturbationCLM M k δ) :=
    fun k ↦ contDiff_const.add (cumPerturbationCLM M k).contDiff
  refine ContDiff.prodMk (ContDiff.sum fun i _ ↦ ?_) (ContDiff.sum fun i _ ↦ ?_)
  · exact ((Real.contDiff_sin.comp (hθ (i.1 + 1))).sub
      (Real.contDiff_sin.comp (hθ i.1))).div_const _
  · exact ((Real.contDiff_cos.comp (hθ i.1)).sub
      (Real.contDiff_cos.comp (hθ (i.1 + 1)))).div_const _

/-- Linearized closure Jacobian $D\Phi(0) : \mathcal{A}_M \toL[\mathbb{R}] \mathbb{R}^2$. -/
noncomputable def admissibleClosureDeriv (κPlus κMinus θPlus θMinus : ℝ) (M : ℕ) :
    admissibleTangentSubspace M →L[ℝ] (ℝ × ℝ) :=
  let μ := 1 / κPlus - 1 / κMinus
  ((μ • ∑ r : Fin M, (Real.cos ((r.1 : ℝ) * (θPlus + θMinus) + θPlus) •
      cumPerturbationCLM M (2 * r.1 + 1) - Real.cos ((r.1 : ℝ) * (θPlus + θMinus)) •
      cumPerturbationCLM M (2 * r.1))).prod
   (μ • ∑ r : Fin M, (Real.sin ((r.1 : ℝ) * (θPlus + θMinus) + θPlus) •
      cumPerturbationCLM M (2 * r.1 + 1) - Real.sin ((r.1 : ℝ) * (θPlus + θMinus)) •
      cumPerturbationCLM M (2 * r.1))))

/-- Pointwise evaluation of `admissibleClosureDeriv` at $\delta \in \mathcal{A}_M$. -/
theorem admissibleClosureDeriv_apply (κPlus κMinus θPlus θMinus : ℝ) (M : ℕ)
    (δ : admissibleTangentSubspace M) : admissibleClosureDeriv κPlus κMinus θPlus θMinus M δ =
      ((1 / κPlus - 1 / κMinus) * ∑ r : Fin M,
        (Real.cos ((r.1 : ℝ) * (θPlus + θMinus) + θPlus) * cumTurningAngle δ.1 (2 * r.1 + 1) -
          Real.cos ((r.1 : ℝ) * (θPlus + θMinus)) * cumTurningAngle δ.1 (2 * r.1)),
       (1 / κPlus - 1 / κMinus) * ∑ r : Fin M,
        (Real.sin ((r.1 : ℝ) * (θPlus + θMinus) + θPlus) * cumTurningAngle δ.1 (2 * r.1 + 1) -
          Real.sin ((r.1 : ℝ) * (θPlus + θMinus)) * cumTurningAngle δ.1 (2 * r.1))) := by
  ext <;> simp [admissibleClosureDeriv, cumPerturbationCLM_apply]

/-- Strict Fréchet derivative of `admissibleClosureMap` at the equal-split configuration
$\delta = 0$. -/
theorem hasStrictFDerivAt_admissibleClosureMap {κPlus κMinus θPlus θMinus : ℝ} {M : ℕ} (m : ℤ)
    (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0)
    (hturn : (M : ℝ) * (θPlus + θMinus) = 2 * Real.pi * (m : ℝ)) :
    HasStrictFDerivAt (admissibleClosureMap κPlus κMinus θPlus θMinus M)
      (admissibleClosureDeriv κPlus κMinus θPlus θMinus M) 0 := by
  let S0 := cumTurningAngle (equalSplitTurningAngle θPlus θMinus M)
  let μ := 1 / κPlus - 1 / κMinus
  have hmap : admissibleClosureMap κPlus κMinus θPlus θMinus M = fun δ ↦
      (μ * ∑ r : Fin M, (Real.sin (S0 (2 * r.1 + 1) + cumPerturbationCLM M (2 * r.1 + 1) δ) -
          Real.sin (S0 (2 * r.1) + cumPerturbationCLM M (2 * r.1) δ)),
       μ * ∑ r : Fin M, (Real.cos (S0 (2 * r.1) + cumPerturbationCLM M (2 * r.1) δ) -
          Real.cos (S0 (2 * r.1 + 1) + cumPerturbationCLM M (2 * r.1 + 1) δ))) := by
    ext δ : 1
    have hc : admissibleClosureComplex κPlus κMinus θPlus θMinus M δ = (μ : ℂ) * ∑ r : Fin M,
        (Complex.exp (Complex.I *
            ((S0 (2 * r.1 + 1) + cumPerturbationCLM M (2 * r.1 + 1) δ : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((S0 (2 * r.1) + cumPerturbationCLM M (2 * r.1) δ : ℝ) : ℂ))) /
          Complex.I := by
      rw [admissibleClosureComplex_eq_telescoped m hκP hκM hturn δ, ← Finset.sum_div]
      have hcongr : (∑ r : Fin M, (Complex.exp (Complex.I * (cumTurningAngle
            (arcTurningAngle (altCurvature κPlus κMinus M)
              (perturbedArcLength κPlus κMinus θPlus θMinus M δ)) (2 * r.1 + 1) : ℂ)) -
          Complex.exp (Complex.I * (cumTurningAngle
            (arcTurningAngle (altCurvature κPlus κMinus M)
              (perturbedArcLength κPlus κMinus θPlus θMinus M δ)) (2 * r.1) : ℂ)))) =
          ∑ r : Fin M, (Complex.exp (Complex.I *
              ((S0 (2 * r.1 + 1) + cumPerturbationCLM M (2 * r.1 + 1) δ : ℝ) : ℂ)) -
            Complex.exp (Complex.I *
              ((S0 (2 * r.1) + cumPerturbationCLM M (2 * r.1) δ : ℝ) : ℂ))) :=
        Finset.sum_congr rfl fun r _ ↦ by
          dsimp [S0]; rw [cumTurningAngle_perturbed_eq θPlus θMinus hκP hκM δ (2 * r.1 + 1),
            cumTurningAngle_perturbed_eq θPlus θMinus hκP hκM δ (2 * r.1)]
      rw [hcongr]; dsimp [μ]; ring
    ext
    · rw [admissibleClosureMap_apply, hc, Complex.re_ofReal_mul, Complex.re_sum]
      exact congr_arg (μ * ·) (Finset.sum_congr rfl fun r _ ↦
        (cexp_sub_div_I_re_im (S0 (2 * r.1) + cumPerturbationCLM M (2 * r.1) δ)
          (S0 (2 * r.1 + 1) + cumPerturbationCLM M (2 * r.1 + 1) δ)).1)
    · rw [admissibleClosureMap_apply, hc, Complex.im_ofReal_mul, Complex.im_sum]
      exact congr_arg (μ * ·) (Finset.sum_congr rfl fun r _ ↦
        (cexp_sub_div_I_re_im (S0 (2 * r.1) + cumPerturbationCLM M (2 * r.1) δ)
          (S0 (2 * r.1 + 1) + cumPerturbationCLM M (2 * r.1 + 1) δ)).2)
  rw [hmap]; have hlin : ∀ k : ℕ, HasStrictFDerivAt
      (fun δ : admissibleTangentSubspace M ↦ S0 k + cumPerturbationCLM M k δ)
      (cumPerturbationCLM M k) 0 := fun k ↦
    ((hasStrictFDerivAt_const (S0 k) (0 : admissibleTangentSubspace M)).add
      (cumPerturbationCLM M k).hasStrictFDerivAt).congr_fderiv (zero_add _)
  have hre := (HasStrictFDerivAt.sum (u := Finset.univ) fun (r : Fin M) _ ↦
    (hlin (2 * r.1 + 1)).sin.sub (hlin (2 * r.1)).sin).const_mul μ
  have him := (HasStrictFDerivAt.sum (u := Finset.univ) fun (r : Fin M) _ ↦
    (hlin (2 * r.1)).cos.sub (hlin (2 * r.1 + 1)).cos).const_mul μ
  convert (hre.prodMk him).congr_fderiv ?_ using 2
  · ext <;> simp [Finset.sum_apply]
  · ext δ
    · simp only [ContinuousLinearMap.prod_apply, smul_apply, sum_apply, sub_apply, map_zero,
        add_zero, admissibleClosureDeriv_apply, cumPerturbationCLM_apply, smul_eq_mul]
      exact congr_arg (μ * ·) (Finset.sum_congr rfl fun r _ ↦ by
        dsimp [S0]; rw [cumTurningAngle_equalSplitTurningAngle_odd _ _ _ r.2,
          cumTurningAngle_equalSplitTurningAngle_even _ _ _ r.2.le])
    · simp only [ContinuousLinearMap.prod_apply, smul_apply, sum_apply, sub_apply, map_zero,
        add_zero, admissibleClosureDeriv_apply, cumPerturbationCLM_apply, smul_eq_mul]
      exact congr_arg (μ * ·) (Finset.sum_congr rfl fun r _ ↦ by
        dsimp [S0]; rw [cumTurningAngle_equalSplitTurningAngle_odd _ _ _ r.2,
          cumTurningAngle_equalSplitTurningAngle_even _ _ _ r.2.le]; ring)

private theorem sum_fin_eq_first_two {α : Type*} [AddCommMonoid α] {M : ℕ} (hM : 2 ≤ M)
    (f : Fin M → α) (hf : ∀ r : Fin M, 2 ≤ r.1 → f r = 0) :
    ∑ r : Fin M, f r = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let r₀ : Fin M := ⟨0, by omega⟩; let r₁ : Fin M := ⟨1, by omega⟩
  have hne : r₁ ≠ r₀ := Fin.ne_of_val_ne (by dsimp [r₀, r₁]; omega)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₁⟩),
    Finset.sum_eq_zero fun r hr ↦ hf r (by
      rcases Finset.mem_erase.mp hr with ⟨hr1, hr0⟩
      have h0 : r.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr0).1 (Fin.ext h)
      have h1 : r.1 ≠ 1 := fun h ↦ hr1 (Fin.ext h)
      omega), add_zero]

private def fourModeVec (M : ℕ) (p : ℝ × ℝ) (i : Fin (2 * M)) : ℝ :=
  if i.1 = 0 then p.1 else if i.1 = 1 then p.2 else if i.1 = 2 then -p.1
  else if i.1 = 3 then -p.2 else 0

private theorem fourModeVec_eq_zero {M : ℕ} (p : ℝ × ℝ) {i : Fin (2 * M)} (hi : 4 ≤ i.1) :
    fourModeVec M p i = 0 := by rw [fourModeVec]; split_ifs <;> first | rfl | omega

private def fourModeEmbed {M : ℕ} (hM : 2 ≤ M) (p : ℝ × ℝ) : admissibleTangentSubspace M :=
  ⟨fourModeVec M p, by
    rw [mem_admissibleTangentSubspace_iff]; constructor <;>
    · rw [sum_fin_eq_first_two hM _ fun _ hr ↦ fourModeVec_eq_zero p (by dsimp; omega)]
      simp [fourModeVec]⟩

private theorem cumTurningAngle_fourModeVec {M : ℕ} (hM : 2 ≤ M) (p : ℝ × ℝ) :
    cumTurningAngle (fourModeVec M p) 0 = 0 ∧ cumTurningAngle (fourModeVec M p) 1 = p.1 ∧
    cumTurningAngle (fourModeVec M p) 2 = p.1 + p.2 ∧ cumTurningAngle (fourModeVec M p) 3 = p.2 ∧
    ∀ k : ℕ, 4 ≤ k → cumTurningAngle (fourModeVec M p) k = 0 := by
  have h0 : cumTurningAngle (fourModeVec M p) 0 = 0 := cumTurningAngle_zero _
  have h1 : cumTurningAngle (fourModeVec M p) 1 = p.1 := by
    rw [cumTurningAngle_succ_nat _ (by omega : 0 < 2 * M), h0, zero_add]; rfl
  have h2 : cumTurningAngle (fourModeVec M p) 2 = p.1 + p.2 := by
    rw [cumTurningAngle_succ_nat _ (by omega : 1 < 2 * M), h1]; rfl
  have h3 : cumTurningAngle (fourModeVec M p) 3 = p.2 := by
    rw [cumTurningAngle_succ_nat _ (by omega), h2]; change p.1 + p.2 + -p.1 = p.2; ring
  have h4 : cumTurningAngle (fourModeVec M p) 4 = 0 := by
    rw [cumTurningAngle_succ_nat _ (by omega : 3 < 2 * M), h3]; change p.2 + -p.2 = 0; ring
  have hge : ∀ d : ℕ, cumTurningAngle (fourModeVec M p) (4 + d) = 0 := fun d ↦ by
    induction d with
    | zero => exact h4
    | succ d ih =>
      by_cases hlt : 4 + d < 2 * M
      · rw [show 4 + (d + 1) = (4 + d) + 1 by omega, cumTurningAngle_succ_nat _ hlt, ih, zero_add]
        exact fourModeVec_eq_zero p (by dsimp; omega)
      · rw [show 4 + (d + 1) = (4 + d) + 1 by omega,
          cumTurningAngle_succ_eq_self (by omega), ih]
  refine ⟨h0, h1, h2, h3, fun k h ↦ by obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact hge d⟩

private theorem det_two_mode_block (θPlus θMinus : ℝ) :
    (Real.cos θPlus - Real.cos (θPlus + θMinus)) *
        (Real.sin (θPlus + θMinus + θPlus) - Real.sin (θPlus + θMinus)) -
      (Real.cos (θPlus + θMinus + θPlus) - Real.cos (θPlus + θMinus)) *
        (Real.sin θPlus - Real.sin (θPlus + θMinus)) =
      -4 * Real.sin (θPlus / 2) * Real.sin (θMinus / 2) * Real.sin ((θPlus + θMinus) / 2) := by
  have hcs : ∀ a b : ℝ, Real.cos (a - b) - Real.cos (a + b) = 2 * Real.sin a * Real.sin b :=
    fun a b ↦ by rw [Real.cos_sub, Real.cos_add]; ring
  have hss : ∀ a b : ℝ, Real.sin (a + b) - Real.sin (a - b) = 2 * Real.cos a * Real.sin b :=
    fun a b ↦ by rw [Real.sin_add, Real.sin_sub]; ring
  let A₁ := θPlus + θMinus / 2; let B₁ := θMinus / 2
  let A₂ := 3 * θPlus / 2 + θMinus; let B₂ := θPlus / 2
  have hc1 : Real.cos θPlus - Real.cos (θPlus + θMinus) = 2 * Real.sin A₁ * Real.sin B₁ := by
    rw [show θPlus + θMinus = A₁ + B₁ by dsimp [A₁, B₁]; ring,
      show θPlus = A₁ - B₁ by dsimp [A₁, B₁]; ring, hcs]
  have hs1 : Real.sin θPlus - Real.sin (θPlus + θMinus) = -2 * Real.cos A₁ * Real.sin B₁ := by
    rw [show θPlus + θMinus = A₁ + B₁ by dsimp [A₁, B₁]; ring,
      show θPlus = A₁ - B₁ by dsimp [A₁, B₁]; ring]; linarith [hss A₁ B₁]
  have hc2 : Real.cos (θPlus + θMinus + θPlus) - Real.cos (θPlus + θMinus) =
      -2 * Real.sin A₂ * Real.sin B₂ := by
    rw [show θPlus + θMinus + θPlus = A₂ + B₂ by dsimp [A₂, B₂]; ring,
      show θPlus + θMinus = A₂ - B₂ by dsimp [A₂, B₂]; ring]; linarith [hcs A₂ B₂]
  have hs2 : Real.sin (θPlus + θMinus + θPlus) - Real.sin (θPlus + θMinus) =
      2 * Real.cos A₂ * Real.sin B₂ := by
    rw [show θPlus + θMinus + θPlus = A₂ + B₂ by dsimp [A₂, B₂]; ring,
      show θPlus + θMinus = A₂ - B₂ by dsimp [A₂, B₂]; ring, hss]
  have hdiff : Real.sin A₁ * Real.cos A₂ - Real.cos A₁ * Real.sin A₂ =
      -Real.sin ((θPlus + θMinus) / 2) := by
    rw [← Real.sin_sub, show A₁ - A₂ = -((θPlus + θMinus) / 2) by dsimp [A₁, A₂]; ring,
      Real.sin_neg]
  rw [hc1, hs1, hc2, hs2]
  calc (2 * Real.sin A₁ * Real.sin B₁) * (2 * Real.cos A₂ * Real.sin B₂) -
        (-2 * Real.sin A₂ * Real.sin B₂) * (-2 * Real.cos A₁ * Real.sin B₁) =
        4 * Real.sin B₂ * Real.sin B₁ * (Real.sin A₁ * Real.cos A₂ - Real.cos A₁ * Real.sin A₂) :=
          by ring
    _ = -4 * Real.sin B₂ * Real.sin B₁ * Real.sin ((θPlus + θMinus) / 2) := by rw [hdiff]; ring

/-- Generic rank-$2$ surjectivity of `admissibleClosureDeriv` for all $M \ge 2$. -/
theorem surjective_admissibleClosureDeriv {κPlus κMinus θPlus θMinus : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0) (hne : κPlus ≠ κMinus)
    (hsinP : Real.sin (θPlus / 2) ≠ 0) (hsinM : Real.sin (θMinus / 2) ≠ 0)
    (hsinPM : Real.sin ((θPlus + θMinus) / 2) ≠ 0) :
    Function.Surjective (admissibleClosureDeriv κPlus κMinus θPlus θMinus M) := by
  let μ := 1 / κPlus - 1 / κMinus; have hμ : μ ≠ 0 := by
    rw [show μ = (κMinus - κPlus) / (κPlus * κMinus) by dsimp [μ]; field_simp [hκP, hκM]]
    exact div_ne_zero (sub_ne_zero.mpr hne.symm) (mul_ne_zero hκP hκM)
  let c₁ := Real.cos θPlus - Real.cos (θPlus + θMinus)
  let s₁ := Real.sin θPlus - Real.sin (θPlus + θMinus)
  let c₂ := Real.cos (θPlus + θMinus + θPlus) - Real.cos (θPlus + θMinus)
  let s₂ := Real.sin (θPlus + θMinus + θPlus) - Real.sin (θPlus + θMinus)
  have heval : ∀ p : ℝ × ℝ, admissibleClosureDeriv κPlus κMinus θPlus θMinus M
      (fourModeEmbed hM p) = (μ * (c₁ * p.1 + c₂ * p.2), μ * (s₁ * p.1 + s₂ * p.2)) := fun p ↦ by
    rcases cumTurningAngle_fourModeVec hM p with ⟨hu0, hu1, hu2, hu3, hu4⟩
    have hcoe : (fourModeEmbed hM p).1 = fourModeVec M p := rfl
    rw [admissibleClosureDeriv_apply, hcoe]; ext
    · dsimp only; rw [sum_fin_eq_first_two hM _ fun r hr ↦ by
        rw [hu4 (2 * r.1 + 1) (by omega), hu4 (2 * r.1) (by omega)]; ring]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, hu0, hu1, hu2, hu3]
      dsimp [μ, c₁, c₂]; ring
    · dsimp only; rw [sum_fin_eq_first_two hM _ fun r hr ↦ by
        rw [hu4 (2 * r.1 + 1) (by omega), hu4 (2 * r.1) (by omega)]; ring]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, hu0, hu1, hu2, hu3]
      dsimp [μ, s₁, s₂]; ring
  set det := c₁ * s₂ - c₂ * s₁; have hdet : det ≠ 0 := by
    dsimp [det, c₁, s₁, c₂, s₂]; rw [det_two_mode_block]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsinP) hsinM) hsinPM
  rintro ⟨u, v⟩
  refine ⟨fourModeEmbed hM ((s₂ * u - c₂ * v) / (μ * det), (-s₁ * u + c₁ * v) / (μ * det)), ?_⟩
  rw [heval]; ext <;> (dsimp only; field_simp [hμ, hdet]; dsimp [det]; ring)

/-! ### Section 4: Smooth Submanifold Charts, $N = 4$ Isolation, and $N \ge 6$ Families -/

/-- Smooth implicit-function `Dynamics.SubmanifoldChart` (`k = ⊤`) of dimension $2M - 4$. -/
noncomputable def submanifoldChart_of_surjective {M : ℕ} (hM : 2 ≤ M)
    {Φ : admissibleTangentSubspace M → ℝ × ℝ} {DΦ : admissibleTangentSubspace M →L[ℝ] (ℝ × ℝ)}
    (hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ) (hzero : Φ 0 = 0)
    (hΦ_deriv : HasStrictFDerivAt Φ DΦ 0) (hsurj : Function.Surjective DΦ) :
    Dynamics.SubmanifoldChart (⊤ : ℕ∞) Set.univ (Φ ⁻¹' {0}) (2 * M - 4) 0 :=
  let hf' : DΦ.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  let hker : DΦ.ker.ClosedComplemented := DΦ.ker_closedComplemented_of_finiteDimensional_range
  let q : admissibleTangentSubspace M →L[ℝ] DΦ.ker := Classical.choose hker
  let F : admissibleTangentSubspace M → (ℝ × ℝ) × DΦ.ker := fun x ↦ (Φ x, q x)
  let L : admissibleTangentSubspace M ≃L[ℝ] (ℝ × ℝ) × DΦ.ker :=
    DΦ.equivProdOfSurjectiveOfIsCompl q hf'
      (LinearMap.range_eq_of_proj (Classical.choose_spec hker))
      (LinearMap.isCompl_of_proj (Classical.choose_spec hker))
  have hf_F : HasStrictFDerivAt F (L : admissibleTangentSubspace M →L[ℝ] (ℝ × ℝ) × DΦ.ker) 0 :=
    hΦ_deriv.prodMk q.hasStrictFDerivAt
  let Θ := hf_F.toOpenPartialHomeomorph F
  have hΘ_apply : ∀ x, Θ x = (Φ x, q x) := congr_fun hf_F.toOpenPartialHomeomorph_coe
  have hfin_ker : Module.finrank ℝ DΦ.ker = 2 * M - 4 :=
    finrank_ker_eq_sub_four (by omega) DΦ.toLinearMap
      ((finrank_range_eq_two_iff_surjective DΦ.toLinearMap).mpr hsurj)
  let e : DΦ.ker ≃L[ℝ] (Fin (2 * M - 4) → ℝ) :=
    (LinearEquiv.ofFinrankEq DΦ.ker (Fin (2 * M - 4) → ℝ)
      (by simp [hfin_ker])).toContinuousLinearEquiv
  let ι : (Fin (2 * M - 4) → ℝ) → (ℝ × ℝ) × DΦ.ker := fun u ↦ (0, e.symm u)
  have hι_cd : ContDiff ℝ (⊤ : ℕ∞) ι := contDiff_const.prodMk e.symm.contDiff
  have hsymm_cd : ContDiffOn ℝ (⊤ : ℕ∞) Θ.symm Θ.target :=
    hf_F.contDiffOn_toOpenPartialHomeomorph_symm (hΦ_smooth.prodMk q.contDiff).contDiffOn
  have hΘ0 : Θ 0 = (0, 0) := by rw [hΘ_apply, hzero, map_zero]
  have h0_src : (0 : admissibleTangentSubspace M) ∈ Θ.source :=
    hf_F.mem_toOpenPartialHomeomorph_source
  { U := ι ⁻¹' Θ.target, W := Θ.source, φ := fun u ↦ Θ.symm (ι u), ψ := fun y ↦ e (q y)
    isOpen_U := Θ.open_target.preimage hι_cd.continuous
    zero_mem_U := by have hmem := Θ.map_source h0_src; rw [hΘ0] at hmem; simpa [ι] using hmem
    isOpen_W := Θ.open_source, center_mem_W := h0_src, W_subset := Set.subset_univ _
    contDiffOn_φ := hsymm_cd.comp hι_cd.contDiffOn fun _ hu ↦ hu
    φ_zero := by have hinv := Θ.left_inv h0_src; rw [hΘ0] at hinv; simpa [ι] using hinv
    contDiffOn_ψ := (e.contDiff.comp q.contDiff).contDiffOn, ψ_center := by simp
    image_φ := by
      ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩; have hrinv := Θ.right_inv hu; rw [hΘ_apply] at hrinv
        exact ⟨congr_arg Prod.fst hrinv, Θ.map_target hu⟩
      · rintro ⟨hy0, hyW⟩; have hΘy : ι (e (q y)) = Θ y := by rw [hΘ_apply, hy0]; simp [ι]
        exact ⟨e (q y), hΘy.symm ▸ Θ.map_source hyW, hΘy.symm ▸ Θ.left_inv hyW⟩
    left_inv := fun u hu ↦ by
      have hrinv := Θ.right_inv hu; rw [hΘ_apply] at hrinv
      have hsnd : q (Θ.symm (ι u)) = e.symm u := congr_arg Prod.snd hrinv
      change e (q (Θ.symm (ι u))) = u; rw [hsnd, e.apply_symm_apply]
    right_inv := fun y ⟨hy0, hyW⟩ ↦ by
      have hΘy : ι (e (q y)) = Θ y := by rw [hΘ_apply, hy0]; simp [ι]
      change Θ.symm (ι (e (q y))) = y; rw [hΘy]; exact Θ.left_inv hyW }

/-- Existence of a smooth submanifold chart and geometric tangent dimension $2M - 4$ under
surjectivity of $D\Phi(0)$. -/
theorem exists_submanifoldChart_and_finrank_of_surjective {M : ℕ} (hM : 2 ≤ M)
    {Φ : admissibleTangentSubspace M → ℝ × ℝ} {DΦ : admissibleTangentSubspace M →L[ℝ] (ℝ × ℝ)}
    (hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ) (hzero : Φ 0 = 0)
    (hΦ_deriv : HasStrictFDerivAt Φ DΦ 0) (hsurj : Function.Surjective DΦ) :
    Nonempty (Dynamics.SubmanifoldChart (⊤ : ℕ∞) Set.univ (Φ ⁻¹' {0}) (2 * M - 4) 0) ∧
      Module.finrank ℝ (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (Φ ⁻¹' {0}) 0) =
        2 * M - 4 := by
  let c := submanifoldChart_of_surjective hM hΦ_smooth hzero hΦ_deriv hsurj
  exact ⟨⟨c⟩, c.finrank_geomTangentSubspace (by decide : (1 : ℕ∞) ≤ ⊤)⟩

/-- Smooth $(2M - 4)$-dimensional submanifold structure of `admissibleClosureMap ⁻¹' {(0, 0)}`. -/
theorem admissibleClosureMap_submanifoldChart {κPlus κMinus θPlus θMinus : ℝ} {M : ℕ} (m : ℤ)
    (hM : 2 ≤ M) (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0) (hne : κPlus ≠ κMinus)
    (hndvd : ¬ ((M : ℤ) ∣ m)) (hturn : (M : ℝ) * (θPlus + θMinus) = 2 * Real.pi * (m : ℝ))
    (hsinP : Real.sin (θPlus / 2) ≠ 0) (hsinM : Real.sin (θMinus / 2) ≠ 0)
    (hsinPM : Real.sin ((θPlus + θMinus) / 2) ≠ 0) :
    Nonempty (Dynamics.SubmanifoldChart (⊤ : ℕ∞) Set.univ
        (admissibleClosureMap κPlus κMinus θPlus θMinus M ⁻¹' {(0, 0)}) (2 * M - 4) 0) ∧
      Module.finrank ℝ (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞)
        (admissibleClosureMap κPlus κMinus θPlus θMinus M ⁻¹' {(0, 0)}) 0) = 2 * M - 4 :=
  exists_submanifoldChart_and_finrank_of_surjective hM
    (contDiff_admissibleClosureMap θPlus θMinus M hκP hκM)
    (admissibleClosureMap_zero m (by omega) hκP hκM hndvd hturn)
    (hasStrictFDerivAt_admissibleClosureMap m hκP hκM hturn)
    (surjective_admissibleClosureDeriv hM hκP hκM hne hsinP hsinM hsinPM)

/-- Local isolation of the equal-split closed configuration for $N = 4$ ($M = 2$). -/
theorem admissibleClosureMap_four_locally_isolated {κPlus κMinus θPlus θMinus : ℝ} (m : ℤ)
    (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0) (hne : κPlus ≠ κMinus) (hndvd : ¬ ((2 : ℤ) ∣ m))
    (hturn : (2 : ℝ) * (θPlus + θMinus) = 2 * Real.pi * (m : ℝ))
    (hsinP : Real.sin (θPlus / 2) ≠ 0) (hsinM : Real.sin (θMinus / 2) ≠ 0)
    (hsinPM : Real.sin ((θPlus + θMinus) / 2) ≠ 0) :
    ∀ᶠ δ in 𝓝 (0 : admissibleTangentSubspace 2),
      admissibleClosureMap κPlus κMinus θPlus θMinus 2 δ = (0, 0) ↔ δ = 0 := by
  have hzero := admissibleClosureMap_zero (M := 2) m (by decide) hκP hκM hndvd hturn
  let c := submanifoldChart_of_surjective (M := 2) (by decide)
    (contDiff_admissibleClosureMap θPlus θMinus 2 hκP hκM) hzero
    (hasStrictFDerivAt_admissibleClosureMap m hκP hκM hturn)
    (surjective_admissibleClosureDeriv (by decide) hκP hκM hne hsinP hsinM hsinPM)
  filter_upwards [c.isOpen_W.mem_nhds c.center_mem_W] with δ hδW
  refine ⟨fun hΦ ↦ ?_, fun h0 ↦ h0 ▸ hzero⟩; have hrinv := c.right_inv δ ⟨hΦ, hδW⟩
  have hψ0 : c.ψ δ = (0 : Fin (2 * 2 - 4) → ℝ) := funext fun i ↦ Fin.elim0 i
  rw [hψ0, c.φ_zero] at hrinv; exact hrinv.symm

/-- For even $N = 2M \ge 6$ ($M \ge 3$) with positive reference arc lengths, nearby
non-equal-split closed configurations with strictly positive arc lengths exist. -/
theorem exists_nonEqualSplit_closed_of_three_le {κPlus κMinus θPlus θMinus : ℝ} {M : ℕ} (m : ℤ)
    (hM : 3 ≤ M) (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0) (hne : κPlus ≠ κMinus)
    (hndvd : ¬ ((M : ℤ) ∣ m)) (hturn : (M : ℝ) * (θPlus + θMinus) = 2 * Real.pi * (m : ℝ))
    (hsinP : Real.sin (θPlus / 2) ≠ 0) (hsinM : Real.sin (θMinus / 2) ≠ 0)
    (hsinPM : Real.sin ((θPlus + θMinus) / 2) ≠ 0)
    (hlP : 0 < θPlus / κPlus) (hlM : 0 < θMinus / κMinus) :
    Nonempty (Dynamics.SubmanifoldChart (⊤ : ℕ∞) Set.univ
        (admissibleClosureMap κPlus κMinus θPlus θMinus M ⁻¹' {(0, 0)}) (2 * M - 4) 0) ∧
      ∃ δ : admissibleTangentSubspace M, δ ≠ 0 ∧
        perturbedArcLength κPlus κMinus θPlus θMinus M δ ≠
          perturbedArcLength κPlus κMinus θPlus θMinus M 0 ∧
        (∀ i : Fin (2 * M), 0 < perturbedArcLength κPlus κMinus θPlus θMinus M δ i) ∧
        IsClosedArcConfiguration m (altCurvature κPlus κMinus M)
          (perturbedArcLength κPlus κMinus θPlus θMinus M δ) := by
  let c := submanifoldChart_of_surjective (by omega : 2 ≤ M)
    (contDiff_admissibleClosureMap θPlus θMinus M hκP hκM)
    (admissibleClosureMap_zero m (by omega) hκP hκM hndvd hturn)
    (hasStrictFDerivAt_admissibleClosureMap m hκP hκM hturn)
    (surjective_admissibleClosureDeriv (by omega) hκP hκM hne hsinP hsinM hsinPM)
  let P : Set (admissibleTangentSubspace M) :=
    ⋂ i : Fin (2 * M), {δ | 0 < perturbedArcLength κPlus κMinus θPlus θMinus M δ i}
  have hP_open : IsOpen P := isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage
    (((continuous_const.add ((continuous_apply i).comp continuous_subtype_val)).div_const _))
  have h0_P : (0 : admissibleTangentSubspace M) ∈ P := Set.mem_iInter.mpr fun ⟨k, hk⟩ ↦ by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hk_eq : (⟨r + r, hk⟩ : Fin (2 * M)) = ⟨2 * r, by omega⟩ := Fin.ext (by dsimp; omega)
      simpa [hk_eq, perturbedArcLength_apply] using hlP
    · simpa [perturbedArcLength_apply] using hlM
  have hφ_cont : ContinuousAt c.φ 0 :=
    c.contDiffOn_φ.continuousOn.continuousAt (c.isOpen_U.mem_nhds c.zero_mem_U)
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (c.isOpen_U.mem_nhds c.zero_mem_U)
    (hφ_cont.preimage_mem_nhds (c.φ_zero.symm ▸ hP_open.mem_nhds h0_P)))
  let u : Fin (2 * M - 4) → ℝ := fun _ ↦ r / 2
  have hu_ball : u ∈ Metric.ball (0 : Fin (2 * M - 4) → ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_pos]
    intro _; dsimp [u]; rw [abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos
  rcases hball hu_ball with ⟨huU, hφP⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hu0 := congr_fun h0 ⟨0, by omega⟩; dsimp [u] at hu0; linarith
  let δ := c.φ u; have hδ_ne : δ ≠ 0 := fun h0 ↦ hu_ne (by
    have h1 := c.left_inv u huU; change c.ψ δ = u at h1; rw [h0, c.ψ_center] at h1; exact h1.symm)
  have hlen_ne : perturbedArcLength κPlus κMinus θPlus θMinus M δ ≠
      perturbedArcLength κPlus κMinus θPlus θMinus M 0 := fun heq ↦ hδ_ne <| Subtype.ext <| by
    ext i; have hteq := congr_arg (fun l ↦ arcTurningAngle (altCurvature κPlus κMinus M) l i) heq
    rw [arcTurningAngle_perturbedArcLength θPlus θMinus hκP hκM δ i,
      arcTurningAngle_perturbedArcLength θPlus θMinus hκP hκM 0 i] at hteq
    simp only [Submodule.coe_zero, Pi.zero_apply, add_zero] at hteq ⊢; exact add_eq_left.mp hteq
  have hmem_img : δ ∈ c.φ '' c.U := ⟨u, huU, rfl⟩; rw [c.image_φ] at hmem_img
  exact ⟨⟨c⟩, δ, hδ_ne, hlen_ne, Set.mem_iInter.mp hφP,
    (admissibleClosureMap_eq_zero_iff_isClosed m hκP hκM hturn δ).mp hmem_img.1⟩

private theorem benchmark_hypotheses {M : ℝ} (hM : 2 ≤ M) :
    let L := 2 * Real.pi; let C₀ := (43 / 100 : ℝ) * L
    let κP := kappaPlus L L 3 C₀; let κM := kappaMinus L L 3 C₀
    let θP := κP * (C₀ / M); let θM := κM * ((L - C₀) / M)
    κP ≠ 0 ∧ κM ≠ 0 ∧ κP ≠ κM ∧ M * (θP + θM) = 2 * Real.pi * ((1 : ℤ) : ℝ) ∧
      Real.sin (θP / 2) ≠ 0 ∧ Real.sin (θM / 2) ≠ 0 ∧ Real.sin ((θP + θM) / 2) ≠ 0 ∧
      0 < θP / κP ∧ 0 < θM / κM := by
  intro L C₀ κP κM θP θM
  have hκP_eq : κP = 271 / 100 := by
    dsimp [κP, C₀, L]
    rw [kappaPlus_two_pi_self]
    norm_num
  have hκM_eq : κM = -29 / 100 := by
    dsimp [κM, C₀, L]
    rw [kappaMinus_two_pi_self]
    norm_num
  have hκP : κP ≠ 0 := by rw [hκP_eq]; norm_num
  have hκM : κM ≠ 0 := by rw [hκM_eq]; norm_num
  have hM_pos : 0 < M := by linarith
  have hsin_div : ∀ a : ℝ, 0 < a → a < 10000 * M →
      Real.sin ((a / (10000 * M)) * Real.pi) ≠ 0 := fun a ha hlt ↦ by
    have hden : 0 < 10000 * M := by linarith
    have hlt_pi : (a / (10000 * M)) * Real.pi < Real.pi := by
      simpa [one_mul] using mul_lt_mul_of_pos_right ((div_lt_one hden).mpr hlt) Real.pi_pos
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos (div_pos ha hden) Real.pi_pos) hlt_pi).ne'
  refine ⟨hκP, hκM, by rw [hκP_eq, hκM_eq]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [θP, θM, C₀, L]; rw [hκP_eq, hκM_eq]; push_cast; field_simp [hM_pos.ne']; ring
  · rw [show θP / 2 = (11653 / (10000 * M)) * Real.pi by
      dsimp [θP, C₀, L]; rw [hκP_eq]; field_simp [hM_pos.ne']; ring]
    exact hsin_div 11653 (by norm_num) (by linarith)
  · rw [show θM / 2 = -((1653 / (10000 * M)) * Real.pi) by
      dsimp [θM, C₀, L]; rw [hκM_eq]; field_simp [hM_pos.ne']; ring, Real.sin_neg, neg_ne_zero]
    exact hsin_div 1653 (by norm_num) (by linarith)
  · rw [show (θP + θM) / 2 = (10000 / (10000 * M)) * Real.pi by
      dsimp [θP, θM, C₀, L]; rw [hκP_eq, hκM_eq]; field_simp [hM_pos.ne']; ring]
    exact hsin_div 10000 (by norm_num) (by linarith)
  · rw [show θP / κP = C₀ / M from mul_div_cancel_left₀ _ hκP]; dsimp [C₀, L]; positivity
  · rw [show θM / κM = (L - C₀) / M from mul_div_cancel_left₀ _ hκM]
    exact div_pos (by dsimp [C₀, L]; linarith [Real.pi_pos]) hM_pos

/-- Benchmark verification for $N = 4$ ($M = 2$) at $L = 2\pi, m = 1, \kappa_0 = 3, C = 0.43$. -/
theorem admissibleClosure_benchmark_four :
    let L := 2 * Real.pi; let C₀ := (43 / 100 : ℝ) * L
    let κP := kappaPlus L L 3 C₀; let κM := kappaMinus L L 3 C₀
    let θP := κP * (C₀ / 2); let θM := κM * ((L - C₀) / 2)
    Function.Surjective (admissibleClosureDeriv κP κM θP θM 2) ∧
      (∀ᶠ δ in 𝓝 (0 : admissibleTangentSubspace 2),
        admissibleClosureMap κP κM θP θM 2 δ = (0, 0) ↔ δ = 0) := by
  intro L C₀ κP κM θP θM; rcases benchmark_hypotheses (M := 2) (by norm_num) with
    ⟨hκP, hκM, hne, hturn, hsinP, hsinM, hsinPM, _, _⟩
  exact ⟨surjective_admissibleClosureDeriv (by decide) hκP hκM hne hsinP hsinM hsinPM,
    admissibleClosureMap_four_locally_isolated 1 hκP hκM hne (by decide) hturn hsinP hsinM hsinPM⟩

/-- Benchmark verification for $N = 6$ ($M = 3$) at $L = 2\pi, m = 1, \kappa_0 = 3, C = 0.43$. -/
theorem admissibleClosure_benchmark_six :
    let L := 2 * Real.pi; let C₀ := (43 / 100 : ℝ) * L
    let κP := kappaPlus L L 3 C₀; let κM := kappaMinus L L 3 C₀
    let θP := κP * (C₀ / 3); let θM := κM * ((L - C₀) / 3)
    Function.Surjective (admissibleClosureDeriv κP κM θP θM 3) ∧
      Nonempty (Dynamics.SubmanifoldChart (⊤ : ℕ∞) Set.univ
        (admissibleClosureMap κP κM θP θM 3 ⁻¹' {(0, 0)}) 2 0) ∧
      ∃ δ : admissibleTangentSubspace 3, δ ≠ 0 ∧
        perturbedArcLength κP κM θP θM 3 δ ≠ equalSplitLength C₀ (L - C₀) 3 ∧
        (∀ i : Fin 6, 0 < perturbedArcLength κP κM θP θM 3 δ i) ∧
        IsClosedArcConfiguration 1 (altCurvature κP κM 3)
          (perturbedArcLength κP κM θP θM 3 δ) := by
  intro L C₀ κP κM θP θM; rcases benchmark_hypotheses (M := 3) (by norm_num) with
    ⟨hκP, hκM, hne, hturn, hsinP, hsinM, hsinPM, hlP, hlM⟩
  have hturn' : ((3 : ℕ) : ℝ) * (θP + θM) = 2 * Real.pi * ((1 : ℤ) : ℝ) := by
    norm_cast at hturn ⊢
  rcases exists_nonEqualSplit_closed_of_three_le (M := 3) 1 (by decide) hκP hκM hne (by decide)
    hturn' hsinP hsinM hsinPM hlP hlM with ⟨hchart, δ, hδ, hlen_ne, hpos, hclosed⟩
  rw [perturbedArcLength_zero_eq_equalSplitLength (LPlus := C₀) (LMinus := L - C₀)
    (by decide) hκP hκM (by dsimp [θP]; ring) (by dsimp [θM]; ring)] at hlen_ne
  exact ⟨surjective_admissibleClosureDeriv (by decide) hκP hκM hne hsinP hsinM hsinPM,
    hchart, δ, hδ, hlen_ne, hpos, hclosed⟩

end Papers.arxiv_2602_22977
