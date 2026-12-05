module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.Basic

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Hornik Compact $C^r$ MLP Density and Symplectic Ridge Hamiltonian Factorizations

Compact-set $C^r(K)$ universal approximation theorems for scalar and vector multilayer perceptrons
(`MlpScalarSpace`, `MlpSpace`), exact Lagrange-d'Alembert-Euler (`ldeMap`, `augLdeMap`) and
Hénon-like (`henonLikeMap`) factorizations of ridge Hamiltonian flows (`ridgeHamStep`,
`augRidgeHamStep`), and shallow $\tanh$ ridge approximations of smooth Hamiltonians.

## Main declarations

- **Hornik $C^r(K)$ MLP density**: `exists_mlpScalarSpace_crNormOn_sub_lt_of_contDiffOn`,
  `exists_mlpScalarSpace_crNormOn_sub_lt`, `shallowVecEval_mem_mlpSpace`,
  `exists_mlpSpace_crNormOn_sub_lt_of_contDiffOn`, `exists_mlpSpace_crNormOn_sub_lt`,
  `exists_contDiff_infty_scalar_crNormOn_sub_lt_of_contDiffOn`,
  `exists_contDiff_infty_vec_crNormOn_sub_lt_of_contDiffOn`.
- **Ridge Hamiltonian flows & exact factorizations**: `ridgeHamStep`,
  `hasDerivAt_ridgeHamStep_traj`, `ridgeShearOp`, `ridgeHamStep_eq_ldeMap_of_eq_zero`,
  `ridgeHamStep_eq_comp_ldeMap`, `exists_ldeMapSet_chainComp_eq_ridgeHamStep`,
  `ldeMap_zero_U_eq_comp_henonLikeMap`, `ldeMap_T_zero_eq_comp_henonLikeMap`,
  `exists_henonLikeMap_chainComp_eq_ridgeHamStep`, `augRidgeHamStep`,
  `exists_paramLdeMapSet_chainComp_eq_augRidgeHamStep`, `hasDerivAt_augRidgeHamStep_traj`.
- **Shallow $\tanh$ Hamiltonian decomposition**: `exists_tanh_ridge_sum_hamiltonian_approx`,
  `exists_tanh_ridge_sum_param_hamiltonian_approx`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`):
- Section 3.3: Hornik $C^r(K)$ density of `MlpScalarSpace`
  and `MlpSpace` (`exists_mlpScalarSpace_crNormOn_sub_lt_of_contDiffOn`,
  `exists_mlpSpace_crNormOn_sub_lt_of_contDiffOn`).
- Section 3.3 & Section 4.3: exact
  shear-conjugated 3-LDE and Hénon-like factorizations of ridge Hamiltonian flows (`ridgeHamStep`,
  `exists_ldeMapSet_chainComp_eq_ridgeHamStep`, `exists_henonLikeMap_chainComp_eq_ridgeHamStep`,
  `exists_paramLdeMapSet_chainComp_eq_augRidgeHamStep`) and shallow $\tanh$ ridge decomposition
  of smooth Hamiltonians (`exists_tanh_ridge_sum_hamiltonian_approx`,
  `exists_tanh_ridge_sum_param_hamiltonian_approx`).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2608_19688

/-! ### 1. Hornik Compact $C^r(K)$ Universal Approximation for `MlpScalarSpace` and `MlpSpace` -/

section MlpDensity

private lemma continuousOn_norm_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma crNormOn_lt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {K U : Set E} {h : E → F}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U)
    {ε : ℝ} (hε : 0 < ε) (hpt : ∀ l ≤ r, ∀ x ∈ K, ‖iteratedFDeriv ℝ l h x‖ < ε) :
    crNormOn r K h < ε :=
  (crNormOn_lt_iff hK (fun _ hl ↦ continuousOn_norm_iteratedFDeriv hU hKU hh hl) hε).mpr hpt

private lemma norm_iteratedFDeriv_sub_symm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (l : ℕ) (f g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ l (fun y ↦ f y - g y) x‖ = ‖iteratedFDeriv ℝ l (fun y ↦ g y - f y) x‖ := by
  have heq : (fun y ↦ f y - g y) = -(fun y ↦ g y - f y) := funext fun _ ↦ (neg_sub _ _).symm
  rw [heq, iteratedFDeriv_neg_apply, norm_neg]

/-- **Hornik $C^r(K)$ universal approximation for scalar MLPs on open sets.** -/
theorem exists_mlpScalarSpace_crNormOn_sub_lt_of_contDiffOn {r d : ℕ} {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass r) {U K : Set (ConfigSpace d)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : ConfigSpace d → ℝ} (hψ : ContDiffOn ℝ (r : ℕ∞) ψ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ MlpScalarSpace r d σ, crNormOn r K (fun x ↦ ψ x - g x) < ε := by
  obtain ⟨hσ_cd, hσ_bdd, hσ_nc⟩ := mem_activationClass.mp hσ
  obtain ⟨N, P, hP⟩ := ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn
    hσ_cd hσ_bdd hσ_nc hU hK hKU hψ hε
  refine ⟨ShallowNetwork.eval σ P, shallowEval_mem_mlpScalarSpace hσ P, ?_⟩
  have hg_cd : ContDiff ℝ (r : ℕ∞) (ShallowNetwork.eval σ P) :=
    ShallowNetwork.contDiff_eval hσ_cd P
  exact crNormOn_lt_of_contDiffOn hU hK hKU (hψ.sub hg_cd.contDiffOn) hε fun l hl x hx ↦ by
    rw [norm_iteratedFDeriv_sub_symm]; exact hP l hl x hx

/-- **Hornik $C^r(K)$ universal approximation for globally $C^r$ scalar functions.** -/
theorem exists_mlpScalarSpace_crNormOn_sub_lt {r d : ℕ} {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass r) {K : Set (ConfigSpace d)} (hK : IsCompact K)
    {ψ : ConfigSpace d → ℝ} (hψ : ContDiff ℝ (r : ℕ∞) ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ MlpScalarSpace r d σ, crNormOn r K (fun x ↦ ψ x - g x) < ε :=
  exists_mlpScalarSpace_crNormOn_sub_lt_of_contDiffOn hσ isOpen_univ hK (Set.subset_univ K)
    hψ.contDiffOn hε

/-- Stacking `m` shallow scalar networks `ShallowNetwork.eval σ (P j)` into a single hidden layer
of width `∑ j : Fin m, N j` yields an element of `MlpSpace r d m σ`. -/
theorem shallowVecEval_mem_mlpSpace {r d m : ℕ} {σ : ℝ → ℝ} (hσ : σ ∈ ActivationClass r)
    (N : Fin m → ℕ) (P : (j : Fin m) → ShallowNetwork.Params d (N j)) :
    (fun x : ConfigSpace d ↦ WithLp.toLp 2 (fun j : Fin m ↦ ShallowNetwork.eval σ (P j) x)) ∈
      MlpSpace r d m σ := by
  let H := ∑ j : Fin m, N j
  let e : (Σ j : Fin m, Fin (N j)) ≃ Fin H := finSigmaFinEquiv
  let head : NeuralNetwork.AffineLayer d H :=
    ⟨Matrix.of fun k l ↦ ((P (e.symm k).1).dirs (e.symm k).2).ofLp l,
      fun k ↦ (P (e.symm k).1).biases (e.symm k).2⟩
  let out : NeuralNetwork.AffineLayer H m :=
    ⟨Matrix.of fun j k ↦ if h : (e.symm k).1 = j then (P j).weights (h ▸ (e.symm k).2) else 0, 0⟩
  refine ⟨hσ, NeuralNetwork.ANNChain.cons head (NeuralNetwork.ANNChain.single out), ?_⟩
  funext x; ext j
  simp only [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
    add_zero, NeuralNetwork.multidimAct_apply, head, out, ShallowNetwork.eval_def,
    ShallowNetwork.ridgeAtom_def]
  rw [← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    generalize hs : e.symm (e ⟨j, i⟩) = s
    have hs' : s = ⟨j, i⟩ := hs.symm.trans (e.symm_apply_apply _)
    subst hs'
    simp [PiLp.inner_apply, mul_comm]
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [e.symm_apply_apply]
    split_ifs with h
    · exact absurd h hj'
    · ring
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma norm_iteratedFDeriv_configSpace_le_sum {d m l : ℕ}
    {h : ConfigSpace d → ConfigSpace m} {x : ConfigSpace d} (hh : ContDiffAt ℝ l h x) :
    ‖iteratedFDeriv ℝ l h x‖ ≤
      ∑ j : Fin m, ‖iteratedFDeriv ℝ l (fun y ↦ (h y).ofLp j) x‖ := by
  let inc (j : Fin m) : ℝ →L[ℝ] ConfigSpace m :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))
  have hinc_norm (j : Fin m) : ‖inc j‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_le_iff zero_le_one).mpr fun t ↦ ?_
    have hs : ‖(EuclideanSpace.single j (1 : ℝ) : ConfigSpace m)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp
    simp [inc, norm_smul, hs]
  have hdecomp : h = fun y ↦ ∑ j : Fin m, (inc j ∘ fun z ↦ (h z).ofLp j) y := by
    funext y; ext i
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (h y) =
      (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ j : Fin m, inc j ((h y).ofLp j))
    rw [map_sum]
    simp only [inc, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, map_smul,
      EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcomp_cd (j : Fin m) : ContDiffAt ℝ l (inc j ∘ fun y ↦ (h y).ofLp j) x :=
    (inc j).contDiff.contDiffAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hh)
  conv_lhs => rw [hdecomp]
  rw [iteratedFDeriv_fun_sum_apply fun j _ ↦ hcomp_cd j]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hj_cd : ContDiffAt ℝ l (fun y ↦ (h y).ofLp j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hh
  rw [(inc j).iteratedFDeriv_comp_left hj_cd le_rfl]
  calc ‖(inc j).compContinuousMultilinearMap (iteratedFDeriv ℝ l (fun y ↦ (h y).ofLp j) x)‖
      ≤ ‖inc j‖ * ‖iteratedFDeriv ℝ l (fun y ↦ (h y).ofLp j) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖iteratedFDeriv ℝ l (fun y ↦ (h y).ofLp j) x‖ :=
        mul_le_mul_of_nonneg_right (hinc_norm j) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ l (fun y ↦ (h y).ofLp j) x‖ := one_mul _

/-- **Hornik $C^r(K)$ universal approximation for vector MLPs on open sets.** -/
theorem exists_mlpSpace_crNormOn_sub_lt_of_contDiffOn {r d m : ℕ} {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass r) {U K : Set (ConfigSpace d)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : ConfigSpace d → ConfigSpace m} (hf : ContDiffOn ℝ (r : ℕ∞) f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ MlpSpace r d m σ, crNormOn r K (fun x ↦ f x - g x) < ε := by
  obtain ⟨hσ_cd, hσ_bdd, hσ_nc⟩ := mem_activationClass.mp hσ
  let η : ℝ := ε / ((m : ℝ) + 1)
  have hη : 0 < η := div_pos hε (Nat.cast_add_one_pos m)
  have hcoord (j : Fin m) : ∃ (Nj : ℕ) (Pj : ShallowNetwork.Params d Nj),
      ∀ l ≤ r, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ l (fun y ↦ ShallowNetwork.eval σ Pj y - (f y).ofLp j) x‖ < η :=
    ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn hσ_cd hσ_bdd hσ_nc hU hK hKU
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hf) hη
  choose N P hP using hcoord
  let g : ConfigSpace d → ConfigSpace m :=
    fun x ↦ WithLp.toLp 2 (fun j : Fin m ↦ ShallowNetwork.eval σ (P j) x)
  have hg_mem : g ∈ MlpSpace r d m σ := shallowVecEval_mem_mlpSpace hσ N P
  have hg_cd : ContDiff ℝ (r : ℕ∞) g := contDiff_of_mem_mlpSpace hg_mem
  refine ⟨g, hg_mem, crNormOn_lt_of_contDiffOn hU hK hKU (hf.sub hg_cd.contDiffOn) hε ?_⟩
  intro l hl x hx
  have hfg_at : ContDiffAt ℝ l (fun y ↦ f y - g y) x :=
    ((hf.sub hg_cd.contDiffOn).of_le (by exact_mod_cast hl)).contDiffAt (hU.mem_nhds (hKU hx))
  calc ‖iteratedFDeriv ℝ l (fun y ↦ f y - g y) x‖
      ≤ ∑ j : Fin m, ‖iteratedFDeriv ℝ l (fun y ↦ ((f y - g y)).ofLp j) x‖ :=
        norm_iteratedFDeriv_configSpace_le_sum hfg_at
    _ ≤ ∑ _j : Fin m, η := Finset.sum_le_sum fun j _ ↦ by
        have hcj : (fun y ↦ (f y - g y).ofLp j) =
            fun y ↦ (f y).ofLp j - ShallowNetwork.eval σ (P j) y :=
          funext fun y ↦ by simp [g]
        rw [hcj, norm_iteratedFDeriv_sub_symm]
        exact (hP j l hl x hx).le
    _ = (m : ℝ) * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < ((m : ℝ) + 1) * η := mul_lt_mul_of_pos_right (lt_add_one _) hη
    _ = ε := mul_div_cancel₀ ε (Nat.cast_add_one_pos m).ne'

/-- **Hornik $C^r(K)$ universal approximation for globally $C^r$ vector functions.** -/
theorem exists_mlpSpace_crNormOn_sub_lt {r d m : ℕ} {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass r) {K : Set (ConfigSpace d)} (hK : IsCompact K)
    {f : ConfigSpace d → ConfigSpace m} (hf : ContDiff ℝ (r : ℕ∞) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ MlpSpace r d m σ, crNormOn r K (fun x ↦ f x - g x) < ε :=
  exists_mlpSpace_crNormOn_sub_lt_of_contDiffOn hσ isOpen_univ hK (Set.subset_univ K)
    hf.contDiffOn hε

/-- Smooth $C^\infty$ scalar approximation in $C^r(K)$ on compact subsets of open sets. -/
theorem exists_contDiff_infty_scalar_crNormOn_sub_lt_of_contDiffOn {r d : ℕ}
    {U K : Set (ConfigSpace d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : ConfigSpace d → ℝ} (hψ : ContDiffOn ℝ (r : ℕ∞) ψ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ConfigSpace d → ℝ, ContDiff ℝ ∞ p ∧ crNormOn r K (fun x ↦ ψ x - p x) < ε := by
  obtain ⟨N, P, hP⟩ := ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn
    (ShallowNetwork.contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top))
    ⟨1, ShallowNetwork.abs_tanh_le_one⟩ ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩ hU hK hKU hψ hε
  let p := ShallowNetwork.eval Real.tanh P
  have hp_cd : ContDiff ℝ ∞ p := ShallowNetwork.contDiff_eval ShallowNetwork.contDiff_tanh P
  refine ⟨p, hp_cd, crNormOn_lt_of_contDiffOn hU hK hKU
    (hψ.sub (hp_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn) hε fun l hl x hx ↦ ?_⟩
  rw [norm_iteratedFDeriv_sub_symm]; exact hP l hl x hx

/-- Smooth $C^\infty$ vector approximation in $C^r(K)$ on compact subsets of open sets. -/
theorem exists_contDiff_infty_vec_crNormOn_sub_lt_of_contDiffOn {r d m : ℕ}
    {U K : Set (ConfigSpace d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : ConfigSpace d → ConfigSpace m} (hf : ContDiffOn ℝ (r : ℕ∞) f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ConfigSpace d → ConfigSpace m, ContDiff ℝ ∞ p ∧ crNormOn r K (fun x ↦ f x - p x) < ε := by
  let η : ℝ := ε / ((m : ℝ) + 1)
  have hη : 0 < η := div_pos hε (Nat.cast_add_one_pos m)
  have hcoord (j : Fin m) : ∃ pj : ConfigSpace d → ℝ, ContDiff ℝ ∞ pj ∧
      crNormOn r K (fun x ↦ (f x).ofLp j - pj x) < η :=
    exists_contDiff_infty_scalar_crNormOn_sub_lt_of_contDiffOn hU hK hKU
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hf) hη
  choose pj hpj_cd hpj_approx using hcoord
  let p : ConfigSpace d → ConfigSpace m := fun x ↦ WithLp.toLp 2 (fun j : Fin m ↦ pj j x)
  have hp_cd : ContDiff ℝ ∞ p :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.mpr hpj_cd)
  have hp_r : ContDiff ℝ (r : ℕ∞) p := hp_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨p, hp_cd, crNormOn_lt_of_contDiffOn hU hK hKU (hf.sub hp_r.contDiffOn) hε ?_⟩
  intro l hl x hx
  have hfp_at : ContDiffAt ℝ l (fun y ↦ f y - p y) x :=
    ((hf.sub hp_r.contDiffOn).of_le (by exact_mod_cast hl)).contDiffAt (hU.mem_nhds (hKU hx))
  calc ‖iteratedFDeriv ℝ l (fun y ↦ f y - p y) x‖
      ≤ ∑ j : Fin m, ‖iteratedFDeriv ℝ l (fun y ↦ (f y - p y).ofLp j) x‖ :=
        norm_iteratedFDeriv_configSpace_le_sum hfp_at
    _ ≤ ∑ _j : Fin m, η := Finset.sum_le_sum fun j _ ↦ by
        have hcj : (fun y ↦ (f y - p y).ofLp j) = fun y ↦ (f y).ofLp j - pj j y :=
          funext fun y ↦ by simp [p]
        have hcdj : ContDiffOn ℝ (r : ℕ∞) (fun y ↦ (f y).ofLp j - pj j y) U :=
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hf).sub
            ((hpj_cd j).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
        rw [hcj]
        exact (norm_iteratedFDeriv_le_crNormOn hK hU hKU hcdj hl hx).trans (hpj_approx j).le
    _ = (m : ℝ) * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < ((m : ℝ) + 1) * η := mul_lt_mul_of_pos_right (lt_add_one _) hη
    _ = ε := mul_div_cancel₀ ε (Nat.cast_add_one_pos m).ne'

end MlpDensity

/-! ### 2. Exact 3-LDE & Hénon-Like Factorizations of Ridge Hamiltonian Flows -/

section RidgeFactorizations

private lemma contDiff_deriv_of_contDiff_succ {k : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) ψ) : ContDiff ℝ (k : ℕ∞) (deriv ψ) := by
  have heq : deriv ψ = fun u ↦ fderiv ℝ ψ u 1 := funext fun u ↦ rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hψ.fderiv_right (by norm_cast))

private lemma gradVec_ridge {n : ℕ} {ψ : ℝ → ℝ} (a w : ConfigSpace n) (d : ℝ)
    (hψ : DifferentiableAt ℝ ψ (⟪a, w⟫_ℝ + d)) :
    gradVec (fun u : ConfigSpace n ↦ ψ (⟪a, u⟫_ℝ + d)) w =
      deriv ψ (⟪a, w⟫_ℝ + d) • a := by
  have hlin : HasFDerivAt (fun u : ConfigSpace n ↦ ⟪a, u⟫_ℝ + d) (innerSL ℝ a) w :=
    (innerSL ℝ a).hasFDerivAt.add_const d
  have hcomp : HasFDerivAt (fun u : ConfigSpace n ↦ ψ (⟪a, u⟫_ℝ + d))
      ((deriv ψ (⟪a, w⟫_ℝ + d)) • innerSL ℝ a) w :=
    hψ.hasDerivAt.comp_hasFDerivAt w hlin
  rw [gradVec_def, hcomp.fderiv]
  apply (InnerProductSpace.toDual ℝ (ConfigSpace n)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext v; simp

/-- Exact time-1 flow step of the autonomous ridge Hamiltonian
$H(q, p) = \psi(\langle a, q \rangle + \langle b, p \rangle + d)$ on `PhaseSpace n`. -/
@[expose] noncomputable def ridgeHamStep {n : ℕ} (ψ : ℝ → ℝ) (a b : ConfigSpace n) (d : ℝ)
    (z : PhaseSpace n) : PhaseSpace n :=
  (z.1 + deriv ψ (⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d) • b,
    z.2 - deriv ψ (⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d) • a)

section RidgeHamApi
variable {n : ℕ} (ψ : ℝ → ℝ) (a b : ConfigSpace n) (d : ℝ) (z : PhaseSpace n)

theorem ridgeHamStep_def : ridgeHamStep ψ a b d z =
    (z.1 + deriv ψ (⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d) • b,
      z.2 - deriv ψ (⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d) • a) := rfl

@[simp, grind =] theorem ridgeHamStep_fst :
    (ridgeHamStep ψ a b d z).1 = z.1 + deriv ψ (⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d) • b := rfl

@[simp, grind =] theorem ridgeHamStep_snd :
    (ridgeHamStep ψ a b d z).2 = z.2 - deriv ψ (⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d) • a := rfl

end RidgeHamApi

/-- If $\psi \in C^{r+1}(\mathbb{R})$, then `ridgeHamStep ψ a b d` is $C^r$ smooth. -/
theorem contDiff_ridgeHamStep {n r : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) ψ) (a b : ConfigSpace n) (d : ℝ) :
    ContDiff ℝ (r : ℕ∞) (ridgeHamStep ψ a b d) := by
  have harg : ContDiff ℝ (r : ℕ∞) (fun z : PhaseSpace n ↦ ⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d) :=
    (((contDiff_const.inner ℝ contDiff_fst).add
      (contDiff_const.inner ℝ contDiff_snd)).add contDiff_const).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hd : ContDiff ℝ (r : ℕ∞) (fun z : PhaseSpace n ↦
      deriv ψ (⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d)) :=
    (contDiff_deriv_of_contDiff_succ hψ).comp harg
  exact (contDiff_fst.add (hd.smul contDiff_const)).prodMk
    (contDiff_snd.sub (hd.smul contDiff_const))

/-- **Exact Hamiltonian ODE trajectory property of `ridgeHamStep`**: for differentiable `ψ`,
`t ↦ ridgeHamStep (fun s ↦ t * ψ s) a b d z` solves the unforced autonomous Hamiltonian system
for $H(q, p) = \psi(\langle a, q \rangle + \langle b, p \rangle + d)$. -/
theorem hasDerivAt_ridgeHamStep_traj {n : ℕ} {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (a b : ConfigSpace n) (d : ℝ) (z : PhaseSpace n) (t : ℝ) :
    HasDerivAt (fun s ↦ ridgeHamStep (fun u ↦ s * ψ u) a b d z)
      (forcedHamiltonianVecField
        (fun x ↦ ψ (⟪a, x.1.1⟫_ℝ + ⟪b, x.1.2⟫_ℝ + d)) 0
        (ridgeHamStep (fun u ↦ t * ψ u) a b d z) t) t := by
  let u₀ : ℝ := ⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d
  have hmul_deriv (s : ℝ) : deriv (fun u ↦ s * ψ u) u₀ = s * deriv ψ u₀ :=
    ((hψ u₀).hasDerivAt.const_mul s).deriv
  have htraj : (fun s ↦ ridgeHamStep (fun u ↦ s * ψ u) a b d z) =
      fun s : ℝ ↦ (z.1 + (s * deriv ψ u₀) • b, z.2 - (s * deriv ψ u₀) • a) :=
    funext fun s ↦ by simp [ridgeHamStep_def, u₀, hmul_deriv]
  have hd_lin : HasDerivAt (fun s : ℝ ↦ s * deriv ψ u₀) (deriv ψ u₀) t := by
    simpa using (hasDerivAt_id t).mul_const (deriv ψ u₀)
  have hd1 : HasDerivAt (fun s : ℝ ↦ z.1 + (s * deriv ψ u₀) • b) (deriv ψ u₀ • b) t :=
    (hd_lin.smul_const b).const_add z.1
  have hd2 : HasDerivAt (fun s : ℝ ↦ z.2 - (s * deriv ψ u₀) • a) (-(deriv ψ u₀ • a)) t :=
    (hd_lin.smul_const a).const_sub z.2
  have hinv : ⟪a, (ridgeHamStep (fun u ↦ t * ψ u) a b d z).1⟫_ℝ +
      ⟪b, (ridgeHamStep (fun u ↦ t * ψ u) a b d z).2⟫_ℝ + d = u₀ := by
    simp only [ridgeHamStep_fst, ridgeHamStep_snd, inner_add_right, inner_sub_right,
      inner_smul_right, real_inner_comm a b, u₀]
    ring
  rw [htraj]
  convert hd1.prodMk hd2 using 1
  refine Prod.ext ?_ ?_
  · simp only [forcedHamiltonianVecField_fst]
    have h1 : (fun p : ConfigSpace n ↦
        ψ (⟪a, (ridgeHamStep (fun u ↦ t * ψ u) a b d z).1⟫_ℝ + ⟪b, p⟫_ℝ + d)) =
        fun p ↦ ψ (⟪b, p⟫_ℝ + (⟪a, (ridgeHamStep (fun u ↦ t * ψ u) a b d z).1⟫_ℝ + d)) :=
      funext fun p ↦ by ring_nf
    rw [h1, gradVec_ridge b _ _ (hψ _)]
    have harg : ⟪b, (ridgeHamStep (fun u ↦ t * ψ u) a b d z).2⟫_ℝ +
        (⟪a, (ridgeHamStep (fun u ↦ t * ψ u) a b d z).1⟫_ℝ + d) = u₀ := by linarith [hinv]
    rw [harg]
  · simp only [forcedHamiltonianVecField_snd, Pi.zero_apply, add_zero]
    have h2 : (fun q : ConfigSpace n ↦
        ψ (⟪a, q⟫_ℝ + ⟪b, (ridgeHamStep (fun u ↦ t * ψ u) a b d z).2⟫_ℝ + d)) =
        fun q ↦ ψ (⟪a, q⟫_ℝ + (⟪b, (ridgeHamStep (fun u ↦ t * ψ u) a b d z).2⟫_ℝ + d)) :=
      funext fun q ↦ by ring_nf
    rw [h2, gradVec_ridge a _ _ (hψ _)]
    have harg : ⟪a, (ridgeHamStep (fun u ↦ t * ψ u) a b d z).1⟫_ℝ +
        (⟪b, (ridgeHamStep (fun u ↦ t * ψ u) a b d z).2⟫_ℝ + d) = u₀ := by linarith [hinv]
    rw [harg]

/-- Self-adjoint continuous linear shear operator on `ConfigSpace n` mapping `b ↦ a` when
`b ≠ 0`. -/
@[expose] noncomputable def ridgeShearOp {n : ℕ} (a b : ConfigSpace n) :
    ConfigSpace n →L[ℝ] ConfigSpace n :=
  ((1 / ‖b‖ ^ 2 : ℝ) • ((innerSL ℝ b).smulRight a)) +
    ((1 / ‖b‖ ^ 2 : ℝ) • ((innerSL ℝ a).smulRight b)) -
    ((⟪a, b⟫_ℝ / ‖b‖ ^ 4 : ℝ) • ((innerSL ℝ b).smulRight b))

theorem ridgeShearOp_def {n : ℕ} (a b : ConfigSpace n) :
    ridgeShearOp a b =
      ((1 / ‖b‖ ^ 2 : ℝ) • ((innerSL ℝ b).smulRight a)) +
        ((1 / ‖b‖ ^ 2 : ℝ) • ((innerSL ℝ a).smulRight b)) -
        ((⟪a, b⟫_ℝ / ‖b‖ ^ 4 : ℝ) • ((innerSL ℝ b).smulRight b)) := rfl

@[simp, grind =] theorem ridgeShearOp_apply {n : ℕ} (a b x : ConfigSpace n) :
    ridgeShearOp a b x =
      (⟪b, x⟫_ℝ / ‖b‖ ^ 2) • a + (⟪a, x⟫_ℝ / ‖b‖ ^ 2) • b -
        ((⟪a, b⟫_ℝ * ⟪b, x⟫_ℝ) / ‖b‖ ^ 4) • b := by
  simp only [ridgeShearOp_def, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  congr 1
  · congr 1 <;> ring_nf
  · ring_nf

/-- `ridgeShearOp a b` is self-adjoint with respect to the Euclidean inner product. -/
theorem ridgeShearOp_symm {n : ℕ} (a b x y : ConfigSpace n) :
    ⟪ridgeShearOp a b x, y⟫_ℝ = ⟪x, ridgeShearOp a b y⟫_ℝ := by
  simp only [ridgeShearOp_apply, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [(real_inner_comm b x).symm, (real_inner_comm a y).symm,
    (real_inner_comm a x).symm, (real_inner_comm b y).symm]
  ring

/-- For `b ≠ 0`, `ridgeShearOp a b` maps `b` to `a`. -/
theorem ridgeShearOp_self {n : ℕ} (a b : ConfigSpace n) (hb : b ≠ 0) :
    ridgeShearOp a b b = a := by
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 hbn
  have hb4 : ‖b‖ ^ 4 ≠ 0 := pow_ne_zero 4 hbn
  simp only [ridgeShearOp_apply, real_inner_self_eq_norm_sq]
  rw [div_self hb2, one_smul, add_sub_assoc, ← sub_smul]
  have hzero : ⟪a, b⟫_ℝ / ‖b‖ ^ 2 - ⟪a, b⟫_ℝ * ‖b‖ ^ 2 / ‖b‖ ^ 4 = 0 := by
    field_simp [hb2, hb4]; ring
  rw [hzero, zero_smul, add_zero]

/-- Gradient of the negative quadratic form `q ↦ -(1 / 2) * ⟪S q, q⟫_ℝ` for self-adjoint `S`. -/
theorem gradVec_ridgeShearQuad {n : ℕ} (a b q : ConfigSpace n) :
    gradVec (fun u : ConfigSpace n ↦ -(1 / 2 : ℝ) * ⟪ridgeShearOp a b u, u⟫_ℝ) q =
      -ridgeShearOp a b q := by
  let S := ridgeShearOp a b
  have hfd_inner : HasFDerivAt (fun u : ConfigSpace n ↦ ⟪S u, u⟫_ℝ)
      (fderivInnerCLM ℝ (S q, q) ∘SL (S.prod (ContinuousLinearMap.id ℝ (ConfigSpace n)))) q :=
    (S.hasFDerivAt).inner ℝ (hasFDerivAt_id q)
  have hfd : HasFDerivAt (fun u : ConfigSpace n ↦ -(1 / 2 : ℝ) * ⟪S u, u⟫_ℝ)
      (-(1 / 2 : ℝ) •
        (fderivInnerCLM ℝ (S q, q) ∘SL (S.prod (ContinuousLinearMap.id ℝ (ConfigSpace n))))) q :=
    hfd_inner.const_mul (-(1 / 2 : ℝ))
  rw [gradVec_def, hfd.fderiv]
  apply (InnerProductSpace.toDual ℝ (ConfigSpace n)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    inner_neg_left, smul_eq_mul, S]
  rw [real_inner_comm q ((ridgeShearOp a b) v), ridgeShearOp_symm a b q v]; ring

/-- When `b = 0`, `ridgeHamStep ψ a 0 d` equals a single pure-potential LDE step. -/
theorem ridgeHamStep_eq_ldeMap_of_eq_zero {n : ℕ} (ψ : ℝ → ℝ) (a : ConfigSpace n) (d : ℝ)
    (hψ : Differentiable ℝ ψ) :
    ridgeHamStep ψ a 0 d = ldeMap 0 (fun q ↦ ψ (⟪a, q⟫_ℝ + d)) 0 := by
  funext z; ext <;> simp [ridgeHamStep_def, ldeMap_def, gradVec_ridge a _ d (hψ _)]

/-- **Exact 3-LDE shear-conjugated factorization of `ridgeHamStep`** for `b ≠ 0`. -/
theorem ridgeHamStep_eq_comp_ldeMap {n : ℕ} {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (a b : ConfigSpace n) (d : ℝ) (hb : b ≠ 0) :
    ridgeHamStep ψ a b d =
      ldeMap 0 (fun q ↦ -(-(1 / 2 : ℝ) * ⟪ridgeShearOp a b q, q⟫_ℝ)) 0 ∘
        ldeMap (fun p ↦ ψ (⟪b, p⟫_ℝ + d)) 0 0 ∘
        ldeMap 0 (fun q ↦ -(1 / 2 : ℝ) * ⟪ridgeShearOp a b q, q⟫_ℝ) 0 := by
  let S := ridgeShearOp a b
  let U_S : ConfigSpace n → ℝ := fun q ↦ -(1 / 2 : ℝ) * ⟪S q, q⟫_ℝ
  have hU1 (q : ConfigSpace n) : gradVec U_S q = -S q := gradVec_ridgeShearQuad a b q
  have hU2 (q : ConfigSpace n) : gradVec (fun u ↦ -U_S u) q = S q := by
    rw [gradVec_neg, hU1, neg_neg]
  funext z
  obtain ⟨q, p⟩ := z
  have harg : ⟪b, p + S q⟫_ℝ + d = ⟪a, q⟫_ℝ + ⟪b, p⟫_ℝ + d := by
    rw [inner_add_right, ← ridgeShearOp_symm a b b q, ridgeShearOp_self a b hb]
    ring
  have hT : gradVec (fun u ↦ ψ (⟪b, u⟫_ℝ + d)) (p + S q) =
      deriv ψ (⟪a, q⟫_ℝ + ⟪b, p⟫_ℝ + d) • b := by
    rw [gradVec_ridge b (p + S q) d (hψ _), harg]
  change ridgeHamStep ψ a b d (q, p) =
    ldeMap 0 (fun u ↦ -U_S u) 0 (ldeMap (fun u ↦ ψ (⟪b, u⟫_ℝ + d)) 0 0 (ldeMap 0 U_S 0 (q, p)))
  simp only [ridgeHamStep_def, ldeMap_def, gradVec_zero, Pi.zero_apply, add_zero, sub_zero,
    hU1, sub_neg_eq_add, hT, hU2]
  refine Prod.ext rfl ?_
  rw [map_add, map_smul, ridgeShearOp_self a b hb]
  abel

/-- Every `C^{r+2}` ridge Hamiltonian step factors as a finite composition (1 or 3 stages) of
conservative maps in `LdeMapSet n (r + 1)`. -/
theorem exists_ldeMapSet_chainComp_eq_ridgeHamStep {n r : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) ψ) (a b : ConfigSpace n) (d : ℝ) :
    ∃ (m : ℕ) (blocks : Fin m → PhaseSpace n → PhaseSpace n),
      (∀ i : Fin m, blocks i ∈ LdeMapSet n (r + 1)) ∧
      chainComp blocks = ridgeHamStep ψ a b d := by
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hquad_cd : ContDiff ℝ (((r + 1) + 1 : ℕ) : ℕ∞)
      (fun q : ConfigSpace n ↦ -(1 / 2 : ℝ) * ⟪ridgeShearOp a b q, q⟫_ℝ) :=
    (contDiff_const.mul ((ridgeShearOp a b).contDiff.inner ℝ contDiff_id)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  rcases eq_or_ne b 0 with rfl | hb
  · refine ⟨1, ![ldeMap 0 (fun q ↦ ψ (⟪a, q⟫_ℝ + d)) 0], fun i ↦ ?_, ?_⟩
    · fin_cases i
      refine ⟨0, fun q ↦ ψ (⟪a, q⟫_ℝ + d), 0, contDiff_const, ?_, contDiff_const, rfl⟩
      exact hψ.comp (((contDiff_const.inner ℝ contDiff_id).add contDiff_const).of_le
        (WithTop.coe_le_coe.mpr le_top))
    · funext z
      rw [chainComp_one, Matrix.cons_val_zero, ridgeHamStep_eq_ldeMap_of_eq_zero ψ a d hψ_diff]
  · refine ⟨3, ![ldeMap 0 (fun q ↦ -(1 / 2 : ℝ) * ⟪ridgeShearOp a b q, q⟫_ℝ) 0,
        ldeMap (fun p ↦ ψ (⟪b, p⟫_ℝ + d)) 0 0,
        ldeMap 0 (fun q ↦ -(-(1 / 2 : ℝ) * ⟪ridgeShearOp a b q, q⟫_ℝ)) 0], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact ⟨0, _, 0, contDiff_const, hquad_cd, contDiff_const, rfl⟩
      · refine ⟨_, 0, 0, ?_, contDiff_const, contDiff_const, rfl⟩
        exact hψ.comp (((contDiff_const.inner ℝ contDiff_id).add contDiff_const).of_le
          (WithTop.coe_le_coe.mpr le_top))
      · exact ⟨0, _, 0, contDiff_const, hquad_cd.neg, contDiff_const, rfl⟩
    · funext z
      exact congrFun (ridgeHamStep_eq_comp_ldeMap hψ_diff a b d hb).symm z

/-- Exact 4-stage Hénon-like representation of a pure-potential conservative LDE map
`ldeMap 0 V 0`. -/
theorem ldeMap_zero_U_eq_comp_henonLikeMap {n : ℕ} (V : ConfigSpace n → ℝ) :
    ldeMap 0 V 0 =
      henonLikeMap 0 ∘ henonLikeMap 0 ∘ henonLikeMap 0 ∘ henonLikeMap V := by
  funext z; apply Prod.ext <;> simp; abel

private lemma gradVec_comp_neg {n : ℕ} (T : ConfigSpace n → ℝ) (p : ConfigSpace n) :
    gradVec (fun u ↦ T (-u)) (-p) = -gradVec T p := by
  let negCLE : ConfigSpace n ≃L[ℝ] ConfigSpace n := ContinuousLinearEquiv.neg ℝ
  have hcomp : fderiv ℝ (fun u ↦ T (-u)) (-p) =
      (fderiv ℝ T p).comp (negCLE : ConfigSpace n →L[ℝ] ConfigSpace n) := by
    by_cases hT : DifferentiableAt ℝ T p
    · have hTp : DifferentiableAt ℝ T (negCLE (-p)) := by simpa [negCLE] using hT
      have hfd := (hTp.hasFDerivAt.comp (-p) negCLE.hasFDerivAt).fderiv
      change fderiv ℝ (T ∘ negCLE) (-p) = _
      rw [hfd]
      congr 1; simp [negCLE]
    · have hnot : ¬ DifferentiableAt ℝ (fun u ↦ T (-u)) (-p) := fun h ↦ hT <| by
        have h2 : DifferentiableAt ℝ ((fun u ↦ T (-u)) ∘ fun x ↦ -x) p :=
          h.comp p differentiableAt_id.neg
        convert h2 using 1; funext u; simp
      rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hT,
        ContinuousLinearMap.zero_comp]
  rw [gradVec_def, gradVec_def, hcomp, ← map_neg]
  apply (InnerProductSpace.toDual ℝ (ConfigSpace n)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  ext v; simp [negCLE]

/-- Exact 4-stage Hénon-like representation of a pure-kinetic conservative LDE map
`ldeMap T 0 0`. -/
theorem ldeMap_T_zero_eq_comp_henonLikeMap {n : ℕ} (T : ConfigSpace n → ℝ) :
    ldeMap T 0 0 =
      henonLikeMap 0 ∘ henonLikeMap 0 ∘ henonLikeMap (fun u ↦ T (-u)) ∘ henonLikeMap 0 := by
  funext z; apply Prod.ext <;> simp [gradVec_comp_neg]; abel

private lemma chainComp_four {α : Type*} (f₁ f₂ f₃ f₄ : α → α) :
    chainComp ![f₁, f₂, f₃, f₄] = f₄ ∘ f₃ ∘ f₂ ∘ f₁ := rfl

/-- Every `C^{r+2}` ridge Hamiltonian step factors as a finite composition (4 or 12 stages) of
$C^{r+2}$ Hénon-like maps `henonLikeMap (V i)`. -/
theorem exists_henonLikeMap_chainComp_eq_ridgeHamStep {n r : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) ψ) (a b : ConfigSpace n) (d : ℝ) :
    ∃ (m : ℕ) (V : Fin m → ConfigSpace n → ℝ),
      (∀ i : Fin m, ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (V i)) ∧
      chainComp (fun i ↦ henonLikeMap (V i)) = ridgeHamStep ψ a b d := by
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hquad_cd : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞)
      (fun q : ConfigSpace n ↦ -(1 / 2 : ℝ) * ⟪ridgeShearOp a b q, q⟫_ℝ) :=
    (contDiff_const.mul ((ridgeShearOp a b).contDiff.inner ℝ contDiff_id)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  rcases eq_or_ne b 0 with rfl | hb
  · let U₀ : ConfigSpace n → ℝ := fun q ↦ ψ (⟪a, q⟫_ℝ + d)
    have hU₀ : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) U₀ :=
      hψ.comp (((contDiff_const.inner ℝ contDiff_id).add contDiff_const).of_le
        (WithTop.coe_le_coe.mpr le_top))
    refine ⟨4, ![U₀, 0, 0, 0], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> first | exact hU₀ | exact contDiff_const
    · have hfn : (fun i : Fin 4 ↦ henonLikeMap (![U₀, 0, 0, 0] i)) =
          ![henonLikeMap U₀, henonLikeMap 0, henonLikeMap 0, henonLikeMap 0] := by
        funext i; fin_cases i <;> rfl
      rw [hfn, chainComp_four, ← ldeMap_zero_U_eq_comp_henonLikeMap U₀,
        ← ridgeHamStep_eq_ldeMap_of_eq_zero ψ a d hψ_diff]
  · let U_S : ConfigSpace n → ℝ := fun q ↦ -(1 / 2 : ℝ) * ⟪ridgeShearOp a b q, q⟫_ℝ
    let T_ψ : ConfigSpace n → ℝ := fun p ↦ ψ (⟪b, p⟫_ℝ + d)
    have hT_ψ : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) T_ψ :=
      hψ.comp (((contDiff_const.inner ℝ contDiff_id).add contDiff_const).of_le
        (WithTop.coe_le_coe.mpr le_top))
    let V₁ : Fin 4 → ConfigSpace n → ℝ := ![U_S, 0, 0, 0]
    let V₂ : Fin 4 → ConfigSpace n → ℝ := ![0, fun u ↦ T_ψ (-u), 0, 0]
    let V₃ : Fin 4 → ConfigSpace n → ℝ := ![fun q ↦ -U_S q, 0, 0, 0]
    refine ⟨(4 + 4) + 4, Fin.append (Fin.append V₁ V₂) V₃, fun i ↦ ?_, ?_⟩
    · refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
      · rw [Fin.append_left]
        refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) j
        · rw [Fin.append_left]; fin_cases i₁ <;> first | exact hquad_cd | exact contDiff_const
        · rw [Fin.append_right]; fin_cases i₂ <;>
            first | exact hT_ψ.comp contDiff_neg | exact contDiff_const
      · rw [Fin.append_right]; fin_cases k <;> first | exact hquad_cd.neg | exact contDiff_const
    · funext z
      have hfn : (fun i ↦ henonLikeMap (Fin.append (Fin.append V₁ V₂) V₃ i)) =
          Fin.append (Fin.append (fun i ↦ henonLikeMap (V₁ i)) (fun i ↦ henonLikeMap (V₂ i)))
            (fun i ↦ henonLikeMap (V₃ i)) := by
        funext i
        refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
        · simp only [Fin.append_left]
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) j
          · simp only [Fin.append_left]
          · simp only [Fin.append_right]
        · simp only [Fin.append_right]
      have hc1 : chainComp (fun i ↦ henonLikeMap (V₁ i)) = ldeMap 0 U_S 0 := by
        have h1 : (fun i ↦ henonLikeMap (V₁ i)) =
            ![henonLikeMap U_S, henonLikeMap 0, henonLikeMap 0, henonLikeMap 0] := by
          funext i; fin_cases i <;> rfl
        rw [h1, chainComp_four, ← ldeMap_zero_U_eq_comp_henonLikeMap]
      have hc2 : chainComp (fun i ↦ henonLikeMap (V₂ i)) = ldeMap T_ψ 0 0 := by
        have h2 : (fun i ↦ henonLikeMap (V₂ i)) =
            ![henonLikeMap 0, henonLikeMap (fun u ↦ T_ψ (-u)), henonLikeMap 0, henonLikeMap 0] := by
          funext i; fin_cases i <;> rfl
        rw [h2, chainComp_four, ← ldeMap_T_zero_eq_comp_henonLikeMap]
      have hc3 : chainComp (fun i ↦ henonLikeMap (V₃ i)) = ldeMap 0 (fun q ↦ -U_S q) 0 := by
        have h3 : (fun i ↦ henonLikeMap (V₃ i)) =
            ![henonLikeMap (fun q ↦ -U_S q), henonLikeMap 0, henonLikeMap 0, henonLikeMap 0] := by
          funext i; fin_cases i <;> rfl
        rw [h3, chainComp_four, ← ldeMap_zero_U_eq_comp_henonLikeMap]
      rw [hfn, chainComp_append, chainComp_append, hc1, hc2, hc3,
        ridgeHamStep_eq_comp_ldeMap hψ_diff a b d hb, Function.comp_apply, Function.comp_apply]

/-- Augmented parametric ridge Hamiltonian flow step on `PhaseSpace n × ConfigSpace l`,
leaving the parameter `x.2` fixed. -/
@[expose] noncomputable def augRidgeHamStep {n l : ℕ} (ψ : ℝ → ℝ) (a b : ConfigSpace n)
    (wμ : ConfigSpace l) (d : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    PhaseSpace n × ConfigSpace l :=
  (ridgeHamStep ψ a b (⟪wμ, x.2⟫_ℝ + d) x.1, x.2)

section AugRidgeApi
variable {n l : ℕ} (ψ : ℝ → ℝ) (a b : ConfigSpace n) (wμ : ConfigSpace l)
  (d : ℝ) (x : PhaseSpace n × ConfigSpace l)

theorem augRidgeHamStep_def : augRidgeHamStep ψ a b wμ d x =
    (ridgeHamStep ψ a b (⟪wμ, x.2⟫_ℝ + d) x.1, x.2) := rfl

@[simp, grind =] theorem augRidgeHamStep_fst :
    (augRidgeHamStep ψ a b wμ d x).1 = ridgeHamStep ψ a b (⟪wμ, x.2⟫_ℝ + d) x.1 := rfl

@[simp, grind =] theorem augRidgeHamStep_snd :
    (augRidgeHamStep ψ a b wμ d x).2 = x.2 := rfl

end AugRidgeApi

/-- If $\psi \in C^{r+1}(\mathbb{R})$, then `augRidgeHamStep ψ a b wμ d` is $C^r$ smooth. -/
theorem contDiff_augRidgeHamStep {n l r : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) ψ) (a b : ConfigSpace n)
    (wμ : ConfigSpace l) (d : ℝ) :
    ContDiff ℝ (r : ℕ∞) (augRidgeHamStep ψ a b wμ d) := by
  have harg : ContDiff ℝ (r : ℕ∞)
      (fun x : PhaseSpace n × ConfigSpace l ↦ ⟪a, x.1.1⟫_ℝ + ⟪b, x.1.2⟫_ℝ + (⟪wμ, x.2⟫_ℝ + d)) :=
    ((((contDiff_const.inner ℝ (contDiff_fst.comp contDiff_fst)).add
      (contDiff_const.inner ℝ (contDiff_snd.comp contDiff_fst))).add
      ((contDiff_const.inner ℝ contDiff_snd).add contDiff_const))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hd : ContDiff ℝ (r : ℕ∞) (fun x : PhaseSpace n × ConfigSpace l ↦
      deriv ψ (⟪a, x.1.1⟫_ℝ + ⟪b, x.1.2⟫_ℝ + (⟪wμ, x.2⟫_ℝ + d))) :=
    (contDiff_deriv_of_contDiff_succ hψ).comp harg
  exact (((contDiff_fst.comp contDiff_fst).add (hd.smul contDiff_const)).prodMk
    ((contDiff_snd.comp contDiff_fst).sub (hd.smul contDiff_const))).prodMk contDiff_snd

/-- Every `C^{r+2}` augmented parametric ridge Hamiltonian step factors as a finite composition
(1 or 3 stages) of conservative maps in `ParamLdeMapSet n l (r + 1) I`. -/
theorem exists_paramLdeMapSet_chainComp_eq_augRidgeHamStep {n l r : ℕ}
    (I : Set (ConfigSpace l)) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) ψ) (a b : ConfigSpace n)
    (wμ : ConfigSpace l) (d : ℝ) :
    ∃ (m : ℕ) (blocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l),
      (∀ i : Fin m, blocks i ∈ ParamLdeMapSet n l (r + 1) I) ∧
      chainComp blocks = augRidgeHamStep ψ a b wμ d := by
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hquad_cd : ContDiff ℝ (((r + 1) + 1 : ℕ) : ℕ∞)
      (fun y : ConfigSpace n × ConfigSpace l ↦ -(1 / 2 : ℝ) * ⟪ridgeShearOp a b y.1, y.1⟫_ℝ) :=
    (contDiff_const.mul
      (((ridgeShearOp a b).contDiff.comp contDiff_fst).inner ℝ contDiff_fst)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  rcases eq_or_ne b 0 with rfl | hb
  · let U₀ : ConfigSpace n × ConfigSpace l → ℝ :=
      fun y ↦ ψ (⟪a, y.1⟫_ℝ + ⟪wμ, y.2⟫_ℝ + d)
    have hU₀ : ContDiffOn ℝ (((r + 1) + 1 : ℕ) : ℕ∞) U₀ (Set.univ ×ˢ I) :=
      (hψ.comp ((((contDiff_const.inner ℝ contDiff_fst).add
        (contDiff_const.inner ℝ contDiff_snd)).add contDiff_const).of_le
        (WithTop.coe_le_coe.mpr le_top))).contDiffOn
    refine ⟨1, ![augLdeMap 0 U₀ 0], fun i ↦ ?_, ?_⟩
    · fin_cases i
      exact ⟨0, U₀, 0, contDiffOn_const, hU₀, contDiffOn_const, rfl⟩
    · funext x
      rw [chainComp_one, Matrix.cons_val_zero]
      refine Prod.ext ?_ rfl
      simp only [augLdeMap_fst, augRidgeHamStep_fst,
        ridgeHamStep_eq_ldeMap_of_eq_zero ψ a (⟪wμ, x.2⟫_ℝ + d) hψ_diff, U₀]
      congr 1; funext q; ring_nf
  · let U_S : ConfigSpace n × ConfigSpace l → ℝ :=
      fun y ↦ -(1 / 2 : ℝ) * ⟪ridgeShearOp a b y.1, y.1⟫_ℝ
    let T_ψ : ConfigSpace n × ConfigSpace l → ℝ :=
      fun y ↦ ψ (⟪b, y.1⟫_ℝ + ⟪wμ, y.2⟫_ℝ + d)
    have hT_ψ : ContDiffOn ℝ (((r + 1) + 1 : ℕ) : ℕ∞) T_ψ (Set.univ ×ˢ I) :=
      (hψ.comp ((((contDiff_const.inner ℝ contDiff_fst).add
        (contDiff_const.inner ℝ contDiff_snd)).add contDiff_const).of_le
        (WithTop.coe_le_coe.mpr le_top))).contDiffOn
    refine ⟨3, ![augLdeMap 0 U_S 0, augLdeMap T_ψ 0 0, augLdeMap 0 (fun y ↦ -U_S y) 0],
      fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact ⟨0, U_S, 0, contDiffOn_const, hquad_cd.contDiffOn, contDiffOn_const, rfl⟩
      · exact ⟨T_ψ, 0, 0, hT_ψ, contDiffOn_const, contDiffOn_const, rfl⟩
      · exact ⟨0, fun y ↦ -U_S y, 0, contDiffOn_const, hquad_cd.neg.contDiffOn,
          contDiffOn_const, rfl⟩
    · funext x
      change augLdeMap 0 (fun y ↦ -U_S y) 0 (augLdeMap T_ψ 0 0 (augLdeMap 0 U_S 0 x)) =
        augRidgeHamStep ψ a b wμ d x
      refine Prod.ext ?_ rfl
      simp only [augLdeMap_fst, augLdeMap_snd, augRidgeHamStep_fst,
        ridgeHamStep_eq_comp_ldeMap hψ_diff a b (⟪wμ, x.2⟫_ℝ + d) hb, Function.comp_apply,
        U_S, T_ψ]
      congr 2; funext p; ring_nf

/-- **Exact parametric Hamiltonian ODE trajectory property of `augRidgeHamStep`**:
for differentiable `ψ`, `t ↦ augRidgeHamStep (fun s ↦ t * ψ s) a b wμ d x` solves the unforced
parametric autonomous Hamiltonian system for
$H(q, p, \mu) = \psi(\langle a, q \rangle + \langle b, p \rangle +
\langle w_\mu, \mu \rangle + d)$. -/
theorem hasDerivAt_augRidgeHamStep_traj {n l : ℕ} {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (a b : ConfigSpace n) (wμ : ConfigSpace l) (d : ℝ)
    (x : PhaseSpace n × ConfigSpace l) (t : ℝ) :
    HasDerivAt (fun s ↦ augRidgeHamStep (fun u ↦ s * ψ u) a b wμ d x)
      (paramForcedHamiltonianVecField
        (fun y ↦ ψ (⟪a, y.1.1⟫_ℝ + ⟪b, y.1.2⟫_ℝ + ⟪wμ, y.2.2⟫_ℝ + d)) 0
        (augRidgeHamStep (fun u ↦ t * ψ u) a b wμ d x).1 t x.2, 0) t := by
  have h1 := (hasDerivAt_ridgeHamStep_traj hψ a b (⟪wμ, x.2⟫_ℝ + d) x.1 t).prodMk
    (hasDerivAt_const t x.2)
  have hv : paramForcedHamiltonianVecField
      (fun y ↦ ψ (⟪a, y.1.1⟫_ℝ + ⟪b, y.1.2⟫_ℝ + ⟪wμ, y.2.2⟫_ℝ + d)) 0
      (augRidgeHamStep (fun u ↦ t * ψ u) a b wμ d x).1 t x.2 =
      forcedHamiltonianVecField
        (fun z ↦ ψ (⟪a, z.1.1⟫_ℝ + ⟪b, z.1.2⟫_ℝ + (⟪wμ, x.2⟫_ℝ + d))) 0
        (ridgeHamStep (fun u ↦ t * ψ u) a b (⟪wμ, x.2⟫_ℝ + d) x.1) t := by
    refine Prod.ext ?_ ?_
    · simp only [paramForcedHamiltonianVecField_fst, forcedHamiltonianVecField_fst,
        augRidgeHamStep_fst]
      congr 1; funext p; ring_nf
    · simp only [paramForcedHamiltonianVecField_snd, forcedHamiltonianVecField_snd,
        augRidgeHamStep_fst, Pi.zero_apply, add_zero]
      congr 2; funext q; ring_nf
  rw [hv]; exact h1

end RidgeFactorizations

/-! ### 3. Shallow $\tanh$ Ridge Decomposition of Smooth Hamiltonians -/

section ShallowTanhHamiltonian

private lemma crNormOn_comp_cle_lt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {k : ℕ}
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {g : F → ℝ} (hg : ContDiffOn ℝ (k : ℕ∞) g (e.symm ⁻¹' U))
    {ε : ℝ} (hε : 0 < ε)
    (happrox : ∀ j ≤ k, ∀ w ∈ e '' K,
      ‖iteratedFDeriv ℝ j g w‖ < ε / (max 1 ‖(e : E →L[ℝ] F)‖) ^ k) :
    crNormOn k K (fun x ↦ g (e x)) < ε := by
  let L : E →L[ℝ] F := (e : E →L[ℝ] F)
  let CL : ℝ := (max 1 ‖L‖) ^ k
  have hCL : 0 < CL := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖L‖)) k
  have hcomp_on : ContDiffOn ℝ (k : ℕ∞) (fun x ↦ g (e x)) U :=
    hg.comp e.contDiff.contDiffOn fun x hx ↦ by simpa using hx
  refine crNormOn_lt_of_contDiffOn hU hK hKU hcomp_on hε fun j hj x hx ↦ ?_
  have hbound : ‖iteratedFDeriv ℝ j (g ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j g (L x)‖ * ‖L‖ ^ j := by
    rw [L.iteratedFDeriv_comp_right_of_rightInverse (e.symm : F →L[ℝ] E)
      (fun w ↦ e.apply_symm_apply w) g x]
    exact ((iteratedFDeriv ℝ j g (L x)).norm_compContinuousLinearMap_le _).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hpow : ‖L‖ ^ j ≤ CL :=
    (pow_le_pow_left₀ (norm_nonneg L) (le_max_right 1 ‖L‖) j).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖L‖) hj)
  change ‖iteratedFDeriv ℝ j (g ∘ L) x‖ < ε
  calc ‖iteratedFDeriv ℝ j (g ∘ L) x‖
      ≤ ‖iteratedFDeriv ℝ j g (L x)‖ * ‖L‖ ^ j := hbound
    _ ≤ ‖iteratedFDeriv ℝ j g (e x)‖ * CL := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ < (ε / CL) * CL := mul_lt_mul_of_pos_right (happrox j hj (e x) ⟨x, hx, rfl⟩) hCL
    _ = ε := div_mul_cancel₀ ε hCL.ne'

private lemma inner_concatConfigEquiv_left {m l : ℕ}
    (w : ConfigSpace (m + l)) (p : ConfigSpace m × ConfigSpace l) :
    ⟪w, concatConfigEquiv m l p⟫_ℝ =
      ⟪((concatConfigEquiv m l).symm w).1, p.1⟫_ℝ +
        ⟪((concatConfigEquiv m l).symm w).2, p.2⟫_ℝ := by
  simp only [PiLp.inner_apply]
  rw [Fin.sum_univ_add]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [concatConfigEquiv_apply_castAdd, concatConfigEquiv_symm_apply_fst]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [concatConfigEquiv_apply_natAdd, concatConfigEquiv_symm_apply_snd]

private lemma inner_phaseToConfigEquiv_left {n : ℕ}
    (w : ConfigSpace (n + n)) (z : PhaseSpace n) :
    ⟪w, phaseToConfigEquiv n z⟫_ℝ =
      ⟪((phaseToConfigEquiv n).symm w).1, z.1⟫_ℝ +
        ⟪((phaseToConfigEquiv n).symm w).2, z.2⟫_ℝ :=
  inner_concatConfigEquiv_left w z

private lemma inner_phaseParamToConfigEquiv_left {n l : ℕ}
    (w : ConfigSpace ((n + n) + l)) (x : PhaseSpace n × ConfigSpace l) :
    ⟪w, phaseParamToConfigEquiv n l x⟫_ℝ =
      ⟪((phaseParamToConfigEquiv n l).symm w).1.1, x.1.1⟫_ℝ +
        ⟪((phaseParamToConfigEquiv n l).symm w).1.2, x.1.2⟫_ℝ +
        ⟪((phaseParamToConfigEquiv n l).symm w).2, x.2⟫_ℝ := by
  rw [phaseParamToConfigEquiv_apply, inner_concatConfigEquiv_left,
    inner_phaseToConfigEquiv_left]
  rfl

/-- **Shallow $\tanh$ ridge decomposition of smooth Hamiltonians** on compact subsets of open
neighborhoods in `PhaseSpace n`. -/
theorem exists_tanh_ridge_sum_hamiltonian_approx {n r : ℕ}
    {U K : Set (PhaseSpace n)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {H₀ : PhaseSpace n → ℝ} (hH₀ : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H₀ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c d : Fin M → ℝ) (a b : Fin M → ConfigSpace n),
      crNormOn (r + 2) K
        (fun z ↦ H₀ z - ∑ i : Fin M, c i * Real.tanh (⟪a i, z.1⟫_ℝ + ⟪b i, z.2⟫_ℝ + d i)) < ε := by
  let e := phaseToConfigEquiv n
  let CL : ℝ := (max 1 ‖(e : PhaseSpace n →L[ℝ] ConfigSpace (n + n))‖) ^ (r + 2)
  have hCL : 0 < CL := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (r + 2)
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hK' : IsCompact (e '' K) := hK.image e.continuous
  have hKU' : e '' K ⊆ e.symm ⁻¹' U := by
    rintro _ ⟨z, hz, rfl⟩; simpa using hKU hz
  have hH₀' : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) (H₀ ∘ e.symm) (e.symm ⁻¹' U) :=
    hH₀.comp e.symm.contDiff.contDiffOn fun _ hx ↦ hx
  obtain ⟨M, P, hP⟩ := ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn
    (ShallowNetwork.contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top))
    ⟨1, ShallowNetwork.abs_tanh_le_one⟩ ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩
    hU' hK' hKU' hH₀' (div_pos hε hCL)
  refine ⟨M, P.weights, P.biases, fun i ↦ (e.symm (P.dirs i)).1,
    fun i ↦ (e.symm (P.dirs i)).2, ?_⟩
  let g : ConfigSpace (n + n) → ℝ := fun w ↦ (H₀ ∘ e.symm) w - ShallowNetwork.eval Real.tanh P w
  have hg_on : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) g (e.symm ⁻¹' U) :=
    hH₀'.sub ((ShallowNetwork.contDiff_eval ShallowNetwork.contDiff_tanh P).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have heq : (fun z ↦ H₀ z - ∑ i : Fin M, P.weights i *
        Real.tanh (⟪(e.symm (P.dirs i)).1, z.1⟫_ℝ + ⟪(e.symm (P.dirs i)).2, z.2⟫_ℝ + P.biases i)) =
      fun z ↦ g (e z) := funext fun z ↦ by
    dsimp only [g, e, Function.comp_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply, ShallowNetwork.eval_def]
    simp only [ShallowNetwork.ridgeAtom_def, inner_phaseToConfigEquiv_left]
  rw [heq]
  exact crNormOn_comp_cle_lt e hU hK hKU hg_on hε fun j hj w hw ↦ by
    rw [norm_iteratedFDeriv_sub_symm]; exact hP j hj w hw

/-- **Parametric shallow $\tanh$ ridge decomposition of smooth Hamiltonians** on compact subsets
of open neighborhoods in `PhaseSpace n × ConfigSpace l`. -/
theorem exists_tanh_ridge_sum_param_hamiltonian_approx {n l r : ℕ}
    {W K : Set (PhaseSpace n × ConfigSpace l)} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {H₀ : PhaseSpace n × ConfigSpace l → ℝ} (hH₀ : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H₀ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c d : Fin M → ℝ) (a b : Fin M → ConfigSpace n) (wμ : Fin M → ConfigSpace l),
      crNormOn (r + 2) K (fun x ↦ H₀ x - ∑ i : Fin M,
        c i * Real.tanh (⟪a i, x.1.1⟫_ℝ + ⟪b i, x.1.2⟫_ℝ + ⟪wμ i, x.2⟫_ℝ + d i)) < ε := by
  let e := phaseParamToConfigEquiv n l
  let CL : ℝ := (max 1 ‖(e : (PhaseSpace n × ConfigSpace l) →L[ℝ] ConfigSpace ((n + n) + l))‖) ^
    (r + 2)
  have hCL : 0 < CL := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (r + 2)
  have hW' : IsOpen (e.symm ⁻¹' W) := hW.preimage e.symm.continuous
  have hK' : IsCompact (e '' K) := hK.image e.continuous
  have hKW' : e '' K ⊆ e.symm ⁻¹' W := by
    rintro _ ⟨x, hx, rfl⟩; simpa using hKW hx
  have hH₀' : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) (H₀ ∘ e.symm) (e.symm ⁻¹' W) :=
    hH₀.comp e.symm.contDiff.contDiffOn fun _ hx ↦ hx
  obtain ⟨M, P, hP⟩ := ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn
    (ShallowNetwork.contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top))
    ⟨1, ShallowNetwork.abs_tanh_le_one⟩ ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩
    hW' hK' hKW' hH₀' (div_pos hε hCL)
  refine ⟨M, P.weights, P.biases, fun i ↦ (e.symm (P.dirs i)).1.1,
    fun i ↦ (e.symm (P.dirs i)).1.2, fun i ↦ (e.symm (P.dirs i)).2, ?_⟩
  let g : ConfigSpace ((n + n) + l) → ℝ :=
    fun w ↦ (H₀ ∘ e.symm) w - ShallowNetwork.eval Real.tanh P w
  have hg_on : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) g (e.symm ⁻¹' W) :=
    hH₀'.sub ((ShallowNetwork.contDiff_eval ShallowNetwork.contDiff_tanh P).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have heq : (fun x ↦ H₀ x - ∑ i : Fin M, P.weights i *
        Real.tanh (⟪(e.symm (P.dirs i)).1.1, x.1.1⟫_ℝ + ⟪(e.symm (P.dirs i)).1.2, x.1.2⟫_ℝ +
          ⟪(e.symm (P.dirs i)).2, x.2⟫_ℝ + P.biases i)) =
      fun x ↦ g (e x) := funext fun x ↦ by
    dsimp only [g, e, Function.comp_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply, ShallowNetwork.eval_def]
    simp only [ShallowNetwork.ridgeAtom_def, inner_phaseParamToConfigEquiv_left]
  rw [heq]
  exact crNormOn_comp_cle_lt e hW hK hKW hg_on hε fun j hj w hw ↦ by
    rw [norm_iteratedFDeriv_sub_symm]; exact hP j hj w hw

end ShallowTanhHamiltonian

end Papers.arxiv_2608_19688

end
end
