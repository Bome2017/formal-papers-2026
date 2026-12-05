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
public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Forced Hamiltonian Systems, Lagrange-d'Alembert-Euler Maps, and GFHNN Foundations

Foundational spaces, Euclidean gradients, compact-set $C^r$ seminorms, standing regularity
hypotheses, explicit Lagrange-d'Alembert-Euler (LDE) and Hénon-like building blocks, symplectic
preservation theorems, and multilayer perceptron (MLP) realizations for Generalized Forced
Hamiltonian Neural Networks (GFHNNs) and Parametric Generalized Forced Hamiltonian Neural Networks
(PGFHNNs).

## Main declarations

- **Spaces and gradients**: `ConfigSpace`, `PhaseSpace`, `concatConfigEquiv`, `phaseToConfigEquiv`,
  `phaseParamToConfigEquiv`, `gradVec`, `norm_iteratedFDeriv_gradVec`, `gradVec_half_norm_sq`,
  `gradVec_neg_half_norm_sq`.
- **Compact-set $C^r(K)$ seminorms**: `derivSupOn`, `crNormOn`, `norm_iteratedFDeriv_le_crNormOn`,
  `crNormOn_le_iff`, `crNormOn_lt_iff`, `crNormOn_add_le`, `crNormOn_sub_triangle`.
- **Forced Hamiltonian systems**: `IsCrDiffeomorph`, `forcedHamiltonianVecField`, `fiberDeriv`,
  `IsRegularForcedHamiltonianSystem`, `contDiffOn_forcedHamiltonianVecField`,
  `paramForcedHamiltonianVecField`, `paramFiberDeriv`, `IsRegularParamForcedHamiltonianSystem`,
  `contDiffOn_paramForcedHamiltonianVecField`.
- **LDE & Hénon-like maps and symplecticity**: `ldeMap`, `LdeMapSet`, `ldeMap_eq_comp`,
  `exists_ldeMap_ne_swapped_comp`, `henonLikeMap`, `henonLikeMap_eq_comp_ldeMap`,
  `stdSymplecticForm_fderiv_henonLikeMap`, `stdSymplecticForm_fderiv_ldeMap_conservative`,
  `augLdeMap`, `ParamLdeMapSet`, `contDiffOn_of_mem_paramLdeMapSet`.
- **MLPs and GFHNN / PGFHNN architectures**: `ActivationClass`, `tanh_mem_activationClass`,
  `MlpSpace`, `MlpScalarSpace`, `contDiff_annChain_realize`, `NeuralLdeMapSet`,
  `neuralLdeMapSet_subset_ldeMapSet`, `NeuralParamLdeMapSet`,
  `neuralParamLdeMapSet_subset_paramLdeMapSet`, `chainComp`, `snd_chainComp_augLde`, `gfhnnLoss`,
  `pgfhnnLoss`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`):
- `\label{eq: Time-dependent forced Hamiltonian system}`,
  `\label{ass:standing parametric}`: `forcedHamiltonianVecField`, `fiberDeriv`,
  `IsRegularForcedHamiltonianSystem`, `paramForcedHamiltonianVecField`, `paramFiberDeriv`,
  `IsRegularParamForcedHamiltonianSystem`.
- `\label{eq: Explicit Lagrange-d'Alembert Euler scheme}`,
  `\label{eq: Definition of parametric LDE^r maps}`: `ldeMap`, `LdeMapSet`, `henonLikeMap`,
  `augLdeMap`, `ParamLdeMapSet`.
- `\label{eq:Multilayer perceptrons}`, `\label{eq:Loss function for PGFHNN}`:
  `ActivationClass`, `MlpSpace`, `MlpScalarSpace`, `NeuralLdeMapSet`, `NeuralParamLdeMapSet`,
  `chainComp`, `gfhnnLoss`, `pgfhnnLoss`.

## Formalization Notes

- **Composition order in the factorization of $LDE_{T,U,f}$ (`main.tex` line 840, proof of
  `\label{thm:Proposition on approximating LDE by neural networks}`, `arXiv:2608.19688v1`)**:
  The displayed identity writes $LDE_{T,U,f} = LDE_{T,0,0} \circ LDE_{0,U,f}$. Because $\nabla U$
  and $f$ are evaluated at $q' = q + \nabla T(p)$, the drift $LDE_{T,0,0}$ must precede the kick
  $LDE_{0,U,f}$: $LDE_{T,U,f} = LDE_{0,U,f} \circ LDE_{T,0,0}$ (`ldeMap_eq_comp`), while the
  swapped composition fails on $n = 1$, $T(p) = \frac{1}{2}\|p\|^2$, $U(q) = \frac{1}{2}\|q\|^2$,
  $f = 0$ at $(1, 0)$ (`exists_ldeMap_ne_swapped_comp`).
-/
@[expose] public section
noncomputable section
open scoped ContDiff InnerProductSpace
namespace Papers.arxiv_2608_19688
/-! ### 1. Configuration, Phase, and Flattened Coordinate Equivalences & Euclidean Gradients -/
section CoordinatesAndGradient

/-- Configuration space $Q \simeq \mathbb{R}^n$ equipped with the Euclidean $L^2$ inner product. -/
abbrev ConfigSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
/-- Cotangent phase space $T^*Q \simeq \mathbb{R}^n \times \mathbb{R}^n$ of pairs $(q, p)$. -/
abbrev PhaseSpace (n : ℕ) : Type := ConfigSpace n × ConfigSpace n
/-- Continuous linear equivalence concatenating `ConfigSpace m × ConfigSpace l`. -/
noncomputable def concatConfigEquiv (m l : ℕ) :
    (ConfigSpace m × ConfigSpace l) ≃L[ℝ] ConfigSpace (m + l) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := l)).symm
theorem concatConfigEquiv_def (m l : ℕ) :
    concatConfigEquiv m l = (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := l)).symm := rfl
@[simp, grind =] theorem concatConfigEquiv_apply_castAdd {m l : ℕ}
    (p : ConfigSpace m × ConfigSpace l) (i : Fin m) :
    concatConfigEquiv m l p (Fin.castAdd l i) = p.1 i := by
  simp [concatConfigEquiv, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd,
    LinearIsometryEquiv.piLpCongrLeft_symm]
@[simp, grind =] theorem concatConfigEquiv_apply_natAdd {m l : ℕ}
    (p : ConfigSpace m × ConfigSpace l) (j : Fin l) :
    concatConfigEquiv m l p (Fin.natAdd m j) = p.2 j := by
  simp [concatConfigEquiv, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd,
    LinearIsometryEquiv.piLpCongrLeft_symm]
@[simp, grind =] theorem concatConfigEquiv_symm_apply_fst {m l : ℕ} (z : ConfigSpace (m + l))
    (i : Fin m) : ((concatConfigEquiv m l).symm z).1 i = z (Fin.castAdd l i) := by
  simp [concatConfigEquiv, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]
@[simp, grind =] theorem concatConfigEquiv_symm_apply_snd {m l : ℕ} (z : ConfigSpace (m + l))
    (j : Fin l) : ((concatConfigEquiv m l).symm z).2 j = z (Fin.natAdd m j) := by
  simp [concatConfigEquiv, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]
/-- Squared Euclidean norm of `concatConfigEquiv m l p` equals `‖p.1‖ ^ 2 + ‖p.2‖ ^ 2`. -/
theorem norm_sq_concatConfigEquiv {m l : ℕ} (p : ConfigSpace m × ConfigSpace l) :
    ‖concatConfigEquiv m l p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; rw [Fin.sum_univ_add]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [concatConfigEquiv_apply_castAdd]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [concatConfigEquiv_apply_natAdd]
/-- Continuous linear equivalence flattening `PhaseSpace n` into `ConfigSpace (n + n)`. -/
noncomputable def phaseToConfigEquiv (n : ℕ) : PhaseSpace n ≃L[ℝ] ConfigSpace (n + n) :=
  concatConfigEquiv n n
theorem phaseToConfigEquiv_def (n : ℕ) : phaseToConfigEquiv n = concatConfigEquiv n n := rfl
@[simp, grind =] theorem phaseToConfigEquiv_apply_castAdd {n : ℕ} (z : PhaseSpace n) (i : Fin n) :
    phaseToConfigEquiv n z (Fin.castAdd n i) = z.1 i := concatConfigEquiv_apply_castAdd z i
@[simp, grind =] theorem phaseToConfigEquiv_apply_addNat {n : ℕ} (z : PhaseSpace n) (j : Fin n) :
    phaseToConfigEquiv n z (j.addNat n) = z.2 j := by
  rw [← Fin.natAdd_eq_addNat]; exact concatConfigEquiv_apply_natAdd z j
@[simp, grind =] theorem phaseToConfigEquiv_symm_apply_fst {n : ℕ} (w : ConfigSpace (n + n))
    (i : Fin n) : ((phaseToConfigEquiv n).symm w).1 i = w (Fin.castAdd n i) :=
  concatConfigEquiv_symm_apply_fst w i
@[simp, grind =] theorem phaseToConfigEquiv_symm_apply_snd {n : ℕ} (w : ConfigSpace (n + n))
    (j : Fin n) : ((phaseToConfigEquiv n).symm w).2 j = w (Fin.natAdd n j) :=
  concatConfigEquiv_symm_apply_snd w j
/-- Squared Euclidean norm of `phaseToConfigEquiv n z` equals `‖z.1‖ ^ 2 + ‖z.2‖ ^ 2`. -/
theorem norm_sq_phaseToConfigEquiv {n : ℕ} (z : PhaseSpace n) :
    ‖phaseToConfigEquiv n z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := norm_sq_concatConfigEquiv z
/-- Continuous linear equivalence flattening `PhaseSpace n × ConfigSpace l`. -/
noncomputable def phaseParamToConfigEquiv (n l : ℕ) :
    (PhaseSpace n × ConfigSpace l) ≃L[ℝ] ConfigSpace ((n + n) + l) :=
  ((phaseToConfigEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ (ConfigSpace l))).trans
    (concatConfigEquiv (n + n) l)
theorem phaseParamToConfigEquiv_def (n l : ℕ) : phaseParamToConfigEquiv n l =
    ((phaseToConfigEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ (ConfigSpace l))).trans
      (concatConfigEquiv (n + n) l) := rfl
@[simp, grind =] theorem phaseParamToConfigEquiv_apply {n l : ℕ}
    (x : PhaseSpace n × ConfigSpace l) :
    phaseParamToConfigEquiv n l x =
      concatConfigEquiv (n + n) l (phaseToConfigEquiv n x.1, x.2) := rfl
@[simp, grind =] theorem phaseParamToConfigEquiv_symm_apply {n l : ℕ}
    (w : ConfigSpace ((n + n) + l)) : (phaseParamToConfigEquiv n l).symm w =
      ((phaseToConfigEquiv n).symm ((concatConfigEquiv (n + n) l).symm w).1,
        ((concatConfigEquiv (n + n) l).symm w).2) := rfl
/-- Squared Euclidean norm of `phaseParamToConfigEquiv n l x` equals
`‖x.1.1‖ ^ 2 + ‖x.1.2‖ ^ 2 + ‖x.2‖ ^ 2`. -/
theorem norm_sq_phaseParamToConfigEquiv {n l : ℕ} (x : PhaseSpace n × ConfigSpace l) :
    ‖phaseParamToConfigEquiv n l x‖ ^ 2 = ‖x.1.1‖ ^ 2 + ‖x.1.2‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [phaseParamToConfigEquiv_apply, norm_sq_concatConfigEquiv, norm_sq_phaseToConfigEquiv]
/-- Euclidean gradient vector of `φ : ConfigSpace n → ℝ` at `x` via `InnerProductSpace.toDual`. -/
noncomputable def gradVec {n : ℕ} (φ : ConfigSpace n → ℝ) (x : ConfigSpace n) : ConfigSpace n :=
  (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm (fderiv ℝ φ x)
section GradApi
variable {n : ℕ} (φ : ConfigSpace n → ℝ) (x v : ConfigSpace n)
theorem gradVec_def :
    gradVec φ x = (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm (fderiv ℝ φ x) := rfl
@[simp, grind =] theorem inner_gradVec_left : ⟪gradVec φ x, v⟫_ℝ = fderiv ℝ φ x v :=
  InnerProductSpace.toDual_symm_apply
@[simp, grind =] theorem inner_gradVec_right : ⟪v, gradVec φ x⟫_ℝ = fderiv ℝ φ x v := by
  rw [real_inner_comm, inner_gradVec_left]
@[simp, grind =] theorem norm_gradVec : ‖gradVec φ x‖ = ‖fderiv ℝ φ x‖ :=
  LinearIsometryEquiv.norm_map _ _
@[simp, grind =] theorem gradVec_zero : gradVec (0 : ConfigSpace n → ℝ) x = 0 := by simp [gradVec]
@[simp] theorem gradVec_const (c : ℝ) : gradVec (fun _ : ConfigSpace n ↦ c) x = 0 := by
  simp [gradVec]
@[simp] theorem gradVec_neg : gradVec (fun y ↦ -φ y) x = -gradVec φ x := by
  change gradVec (-φ) x = -gradVec φ x; rw [gradVec_def, fderiv_neg, map_neg, ← gradVec_def]
end GradApi
/-- Norm equality `‖iteratedFDeriv ℝ k (gradVec φ) x‖ = ‖iteratedFDeriv ℝ (k + 1) φ x‖`. -/
theorem norm_iteratedFDeriv_gradVec {n k : ℕ} {φ : ConfigSpace n → ℝ} {x : ConfigSpace n}
    (hφ : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞) φ x) :
    ‖iteratedFDeriv ℝ k (gradVec φ) x‖ = ‖iteratedFDeriv ℝ (k + 1) φ x‖ := by
  have hdf : ContDiffAt ℝ (k : ℕ∞) (fderiv ℝ φ) x := hφ.fderiv_right (by norm_cast)
  change ‖iteratedFDeriv ℝ k
      ((InnerProductSpace.toDual ℝ (ConfigSpace n)).symm.toLinearIsometry ∘ fderiv ℝ φ) x‖ = _
  rw [LinearIsometry.norm_iteratedFDeriv_comp_left _ hdf le_rfl, norm_iteratedFDeriv_fderiv]
/-- If `φ : ConfigSpace n → ℝ` is $C^{k+1}$, then `gradVec φ` is $C^k$. -/
theorem contDiff_gradVec {n k : ℕ} {φ : ConfigSpace n → ℝ}
    (hφ : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) φ) : ContDiff ℝ (k : ℕ∞) (gradVec φ) :=
  (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm.contDiff.comp (hφ.fderiv_right (by norm_cast))
/-- If `φ : ConfigSpace n → ℝ` is $C^{k+1}$ on an open set `U`, then `gradVec φ` is $C^k$ on `U`. -/
theorem contDiffOn_gradVec {n k : ℕ} {φ : ConfigSpace n → ℝ} {U : Set (ConfigSpace n)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) φ U) :
    ContDiffOn ℝ (k : ℕ∞) (gradVec φ) U := fun x hx ↦
  ((InnerProductSpace.toDual ℝ (ConfigSpace n)).symm.contDiff.contDiffAt.comp x
    ((hφ.contDiffAt (hU.mem_nhds hx)).fderiv_right (by norm_cast))).contDiffWithinAt
/-- Additivity of `gradVec` at a point where both potentials are differentiable. -/
theorem gradVec_add {n : ℕ} {φ ψ : ConfigSpace n → ℝ} {x : ConfigSpace n}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    gradVec (fun y ↦ φ y + ψ y) x = gradVec φ x + gradVec ψ x := by
  rw [gradVec_def, fderiv_fun_add hφ hψ, map_add, ← gradVec_def, ← gradVec_def]
/-- Subtraction rule for `gradVec` at a point where both potentials are differentiable. -/
theorem gradVec_sub {n : ℕ} {φ ψ : ConfigSpace n → ℝ} {x : ConfigSpace n}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    gradVec (fun y ↦ φ y - ψ y) x = gradVec φ x - gradVec ψ x := by
  rw [gradVec_def, fderiv_fun_sub hφ hψ, map_sub, ← gradVec_def, ← gradVec_def]
/-- Scalar-multiple rule for `gradVec`. -/
theorem gradVec_const_smul {n : ℕ} (c : ℝ) {φ : ConfigSpace n → ℝ} {x : ConfigSpace n}
    (hφ : DifferentiableAt ℝ φ x) : gradVec (fun y ↦ c * φ y) x = c • gradVec φ x := by
  rw [gradVec_def, fderiv_const_mul hφ, map_smul, ← gradVec_def]
@[simp] private theorem gradVec_inv_two_mul_norm_sq {n : ℕ} (x : ConfigSpace n) :
    gradVec (fun y : ConfigSpace n ↦ (2 : ℝ)⁻¹ * ‖y‖ ^ 2) x = x := by
  have hraw := ((hasFDerivAt_id x).norm_sq).const_mul (2 : ℝ)⁻¹
  change gradVec (fun y : ConfigSpace n ↦ (2 : ℝ)⁻¹ * ‖id y‖ ^ 2) x = x
  rw [gradVec_def, hraw.fderiv]; apply (InnerProductSpace.toDual ℝ (ConfigSpace n)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext v; simp
/-- The Euclidean gradient of `x ↦ (1 / 2) * ‖x‖ ^ 2` is `x`. -/
theorem gradVec_half_norm_sq {n : ℕ} (x : ConfigSpace n) :
    gradVec (fun y : ConfigSpace n ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
  simpa only [one_div] using gradVec_inv_two_mul_norm_sq x
private theorem gradVec_neg_inv_two_mul_norm_sq {n : ℕ} (x : ConfigSpace n) :
    gradVec (fun y : ConfigSpace n ↦ -(2 : ℝ)⁻¹ * ‖y‖ ^ 2) x = -x := by
  rw [show (fun y : ConfigSpace n ↦ -(2 : ℝ)⁻¹ * ‖y‖ ^ 2) =
    fun y ↦ -((2 : ℝ)⁻¹ * ‖y‖ ^ 2) from funext fun _ ↦ by ring, gradVec_neg,
    gradVec_inv_two_mul_norm_sq]
/-- The Euclidean gradient of `x ↦ -(1 / 2) * ‖x‖ ^ 2` is `-x`. -/
theorem gradVec_neg_half_norm_sq {n : ℕ} (x : ConfigSpace n) :
    gradVec (fun y : ConfigSpace n ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) x = -x := by
  simpa only [one_div] using gradVec_neg_inv_two_mul_norm_sq x
end CoordinatesAndGradient
/-! ### 2. Compact-Set $C^r(K)$ Seminorms (`derivSupOn`, `crNormOn`) -/
section CrSeminorm
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Order-`l` derivative supremum `sup_{x ∈ K} ‖D^l h(x)‖` of `h : E → F` over `K : Set E`. -/
noncomputable def derivSupOn (l : ℕ) (K : Set E) (h : E → F) : ℝ :=
  sSup ((fun x ↦ ‖iteratedFDeriv ℝ l h x‖) '' K)
/-- Compact-set $C^r(K)$ seminorm `max_{0 ≤ l ≤ r} sup_{x ∈ K} ‖D^l h(x)‖`. -/
noncomputable def crNormOn (r : ℕ) (K : Set E) (h : E → F) : ℝ :=
  (Finset.range (r + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩ (fun l ↦ derivSupOn l K h)
theorem derivSupOn_def (l : ℕ) (K : Set E) (h : E → F) :
    derivSupOn l K h = sSup ((fun x ↦ ‖iteratedFDeriv ℝ l h x‖) '' K) := rfl
theorem crNormOn_def (r : ℕ) (K : Set E) (h : E → F) :
    crNormOn r K h = (Finset.range (r + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
      (fun l ↦ derivSupOn l K h) := rfl
@[simp] theorem derivSupOn_empty (l : ℕ) (h : E → F) : derivSupOn l (∅ : Set E) h = 0 := by
  simp [derivSupOn]
@[simp] theorem crNormOn_empty (r : ℕ) (h : E → F) : crNormOn r (∅ : Set E) h = 0 := by
  unfold crNormOn; simpa using Finset.sup'_const ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩ (0 : ℝ)
/-- `derivSupOn` is nonnegative for every set `K` and function `h`. -/
theorem derivSupOn_nonneg (l : ℕ) (K : Set E) (h : E → F) : 0 ≤ derivSupOn l K h := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _
/-- `crNormOn` is nonnegative for every order `r`, set `K`, and function `h`. -/
theorem crNormOn_nonneg (r : ℕ) (K : Set E) (h : E → F) : 0 ≤ crNormOn r K h :=
  (derivSupOn_nonneg 0 K h).trans
    (Finset.le_sup' (fun l ↦ derivSupOn l K h) (Finset.mem_range.mpr (Nat.succ_pos r)))
@[simp] theorem derivSupOn_zero (l : ℕ) (K : Set E) : derivSupOn l K (0 : E → F) = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne; · simp
  rw [derivSupOn_def, show ((fun x ↦ ‖iteratedFDeriv ℝ l (0 : E → F) x‖) '' K) = {0} from by
    simpa using hne.image_const (0 : ℝ), csSup_singleton]
@[simp] theorem crNormOn_zero (r : ℕ) (K : Set E) : crNormOn r K (0 : E → F) = 0 := by
  unfold crNormOn; simpa using Finset.sup'_const ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩ (0 : ℝ)
/-- Every derivative supremum of order `l ≤ r` is bounded by `crNormOn r K h`. -/
theorem derivSupOn_le_crNormOn {l r : ℕ} (hl : l ≤ r) (K : Set E) (h : E → F) :
    derivSupOn l K h ≤ crNormOn r K h :=
  Finset.le_sup' (fun j ↦ derivSupOn j K h) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
private lemma contOn_norm_iteratedFDeriv {l r : ℕ} {K U : Set E} {h : E → F}
    (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU
/-- Pointwise bound `‖iteratedFDeriv ℝ l h x‖ ≤ derivSupOn l K h` on compact `K ⊆ U`. -/
theorem norm_iteratedFDeriv_le_derivSupOn {l r : ℕ} {K U : Set E} {h : E → F}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U)
    (hl : l ≤ r) {x : E} (hx : x ∈ K) : ‖iteratedFDeriv ℝ l h x‖ ≤ derivSupOn l K h :=
  le_csSup (hK.image_of_continuousOn (contOn_norm_iteratedFDeriv hU hKU hh hl)).bddAbove
    (Set.mem_image_of_mem _ hx)
/-- Pointwise bound `‖iteratedFDeriv ℝ l h x‖ ≤ derivSupOn l K h` on compact `K` for $C^r$ `h`. -/
theorem norm_iteratedFDeriv_le_derivSupOn_of_contDiff {l r : ℕ} {K : Set E} {h : E → F}
    (hK : IsCompact K) (hh : ContDiff ℝ (r : ℕ∞) h) (hl : l ≤ r) {x : E} (hx : x ∈ K) :
    ‖iteratedFDeriv ℝ l h x‖ ≤ derivSupOn l K h :=
  norm_iteratedFDeriv_le_derivSupOn hK isOpen_univ (Set.subset_univ K) hh.contDiffOn hl hx
/-- Pointwise bound `‖iteratedFDeriv ℝ l h x‖ ≤ crNormOn r K h` on compact `K ⊆ U`. -/
theorem norm_iteratedFDeriv_le_crNormOn {l r : ℕ} {K U : Set E} {h : E → F}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U)
    (hl : l ≤ r) {x : E} (hx : x ∈ K) : ‖iteratedFDeriv ℝ l h x‖ ≤ crNormOn r K h :=
  (norm_iteratedFDeriv_le_derivSupOn hK hU hKU hh hl hx).trans (derivSupOn_le_crNormOn hl K h)
/-- Pointwise bound `‖iteratedFDeriv ℝ l h x‖ ≤ crNormOn r K h` on compact `K` for $C^r$ `h`. -/
theorem norm_iteratedFDeriv_le_crNormOn_of_contDiff {l r : ℕ} {K : Set E} {h : E → F}
    (hK : IsCompact K) (hh : ContDiff ℝ (r : ℕ∞) h) (hl : l ≤ r) {x : E} (hx : x ∈ K) :
    ‖iteratedFDeriv ℝ l h x‖ ≤ crNormOn r K h :=
  norm_iteratedFDeriv_le_crNormOn hK isOpen_univ (Set.subset_univ K) hh.contDiffOn hl hx
/-- Exact upper-bound characterization of `derivSupOn l K h ≤ B` (`0 ≤ B`, `IsCompact K`). -/
theorem derivSupOn_le_iff {l : ℕ} {K : Set E} {h : E → F} {B : ℝ}
    (hK : IsCompact K) (hcont : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K)
    (hB : 0 ≤ B) : derivSupOn l K h ≤ B ↔ ∀ x ∈ K, ‖iteratedFDeriv ℝ l h x‖ ≤ B := by
  refine ⟨fun hle x hx ↦ (le_csSup (hK.image_of_continuousOn hcont).bddAbove
      (Set.mem_image_of_mem _ hx)).trans hle, fun hpt ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa using hB
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨x, hx, rfl⟩; exact hpt x hx
/-- Exact non-strict bound characterization of `crNormOn r K h ≤ B` (`0 ≤ B`, `IsCompact K`). -/
theorem crNormOn_le_iff {r : ℕ} {K : Set E} {h : E → F} {B : ℝ}
    (hK : IsCompact K) (hcont : ∀ l ≤ r, ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K)
    (hB : 0 ≤ B) : crNormOn r K h ≤ B ↔ ∀ l ≤ r, ∀ x ∈ K, ‖iteratedFDeriv ℝ l h x‖ ≤ B := by
  refine (Finset.sup'_le_iff ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
    (fun l ↦ derivSupOn l K h)).trans ⟨fun H l hl ↦
      (derivSupOn_le_iff hK (hcont l hl) hB).mp
        (H l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))), fun H l hl ↦ ?_⟩
  have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  exact (derivSupOn_le_iff hK (hcont l hlr) hB).mpr (H l hlr)
/-- Exact strict bound characterization of `crNormOn r K h < ε` (`0 < ε`, `IsCompact K`). -/
theorem crNormOn_lt_iff {r : ℕ} {K : Set E} {h : E → F} {ε : ℝ}
    (hK : IsCompact K) (hcont : ∀ l ≤ r, ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K)
    (hε : 0 < ε) : crNormOn r K h < ε ↔ ∀ l ≤ r, ∀ x ∈ K, ‖iteratedFDeriv ℝ l h x‖ < ε := by
  refine (Finset.sup'_lt_iff ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩).trans
    ⟨fun H l hl x hx ↦ (le_csSup (hK.image_of_continuousOn (hcont l hl)).bddAbove
        (Set.mem_image_of_mem _ hx)).trans_lt
        (H l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))), fun H l hl ↦ ?_⟩
  have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa using hε
  · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne (hcont l hlr)
    exact ((derivSupOn_le_iff hK (hcont l hlr) (norm_nonneg _)).mpr
      fun x hx ↦ isMaxOn_iff.mp hmax x hx).trans_lt (H l hlr x₀ hx₀)
/-- Set monotonicity `crNormOn r K₁ h ≤ crNormOn r K₂ h` when `K₁ ⊆ K₂` and `K₂` is compact. -/
theorem crNormOn_mono_set {r : ℕ} {K₁ K₂ : Set E} {h : E → F}
    (hK₂ : IsCompact K₂) (hcont : ∀ l ≤ r, ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K₂)
    (hsub : K₁ ⊆ K₂) : crNormOn r K₁ h ≤ crNormOn r K₂ h := by
  refine Finset.sup'_le ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩ _ fun l hl ↦ ?_
  have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rcases K₁.eq_empty_or_nonempty with rfl | hne
  · simpa using crNormOn_nonneg r K₂ h
  · exact (csSup_le_csSup (hK₂.image_of_continuousOn (hcont l hlr)).bddAbove
      (hne.image _) (Set.image_mono hsub)).trans (derivSupOn_le_crNormOn hlr K₂ h)
/-- Order monotonicity `crNormOn r₁ K h ≤ crNormOn r₂ K h` for `r₁ ≤ r₂`. -/
theorem crNormOn_mono_order {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (K : Set E) (h : E → F) :
    crNormOn r₁ K h ≤ crNormOn r₂ K h :=
  Finset.sup'_mono (fun l ↦ derivSupOn l K h) (Finset.range_mono (Nat.succ_le_succ hr))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos r₁)⟩
@[simp] theorem crNormOn_neg (r : ℕ) (K : Set E) (h : E → F) :
    crNormOn r K (fun x ↦ -h x) = crNormOn r K h := by
  unfold crNormOn
  refine Finset.sup'_congr ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩ rfl fun l _ ↦ ?_
  change derivSupOn l K (-h) = derivSupOn l K h; simp [derivSupOn_def, iteratedFDeriv_neg_apply]
/-- Subadditivity of `crNormOn` on compact `K ⊆ U` (`IsOpen U`) for $C^r$ `f, g` on `U`. -/
theorem crNormOn_add_le {r : ℕ} {K U : Set E} {f g : E → F}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ (r : ℕ∞) f U) (hg : ContDiffOn ℝ (r : ℕ∞) g U) :
    crNormOn r K (fun x ↦ f x + g x) ≤ crNormOn r K f + crNormOn r K g := by
  rw [crNormOn_le_iff hK (fun _ hl ↦ contOn_norm_iteratedFDeriv hU hKU (hf.add hg) hl)
    (add_nonneg (crNormOn_nonneg r K f) (crNormOn_nonneg r K g))]
  intro l hl x hx
  have hfx : ContDiffAt ℝ (l : ℕ∞) f x :=
    (hf.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hl)
  have hgx : ContDiffAt ℝ (l : ℕ∞) g x :=
    (hg.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hl)
  change ‖iteratedFDeriv ℝ l (f + g) x‖ ≤ _; rw [iteratedFDeriv_add_apply hfx hgx]
  exact (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_le_crNormOn hK hU hKU hf hl hx)
    (norm_iteratedFDeriv_le_crNormOn hK hU hKU hg hl hx))
/-- Subadditivity of `crNormOn` on compact `K` for globally $C^r$ `f, g`. -/
theorem crNormOn_add_le_of_contDiff {r : ℕ} {K : Set E} {f g : E → F}
    (hK : IsCompact K) (hf : ContDiff ℝ (r : ℕ∞) f) (hg : ContDiff ℝ (r : ℕ∞) g) :
    crNormOn r K (fun x ↦ f x + g x) ≤ crNormOn r K f + crNormOn r K g :=
  crNormOn_add_le hK isOpen_univ (Set.subset_univ K) hf.contDiffOn hg.contDiffOn
/-- Triangle inequality for `crNormOn` differences on compact `K ⊆ U` (`IsOpen U`). -/
theorem crNormOn_sub_triangle {r : ℕ} {K U : Set E} {f g h : E → F}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ (r : ℕ∞) f U)
    (hg : ContDiffOn ℝ (r : ℕ∞) g U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) :
    crNormOn r K (fun x ↦ f x - h x) ≤
      crNormOn r K (fun x ↦ f x - g x) + crNormOn r K (fun x ↦ g x - h x) := by
  have heq : (fun x ↦ f x - h x) = fun x ↦ (f x - g x) + (g x - h x) := funext fun _ ↦ by abel
  rw [heq]; exact crNormOn_add_le hK hU hKU (hf.sub hg) (hg.sub hh)
/-- Triangle inequality for `crNormOn` differences of globally $C^r$ functions on compact `K`. -/
theorem crNormOn_sub_triangle_of_contDiff {r : ℕ} {K : Set E} {f g h : E → F}
    (hK : IsCompact K) (hf : ContDiff ℝ (r : ℕ∞) f) (hg : ContDiff ℝ (r : ℕ∞) g)
    (hh : ContDiff ℝ (r : ℕ∞) h) : crNormOn r K (fun x ↦ f x - h x) ≤
      crNormOn r K (fun x ↦ f x - g x) + crNormOn r K (fun x ↦ g x - h x) :=
  crNormOn_sub_triangle hK isOpen_univ (Set.subset_univ K)
    hf.contDiffOn hg.contDiffOn hh.contDiffOn
end CrSeminorm
/-! ### 3. Standing Assumptions on Forced & Parametric Forced Hamiltonian Systems -/
section CrDiffeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Predicate that `φ : E → E` is a global $C^k$ diffeomorphism of a real normed space `E`. -/
def IsCrDiffeomorph (k : ℕ) (φ : E → E) : Prop :=
  ContDiff ℝ (k : ℕ∞) φ ∧
    ∃ ψ : E → E, ContDiff ℝ (k : ℕ∞) ψ ∧ Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ
theorem isCrDiffeomorph_iff {k : ℕ} {φ : E → E} : IsCrDiffeomorph k φ ↔ ContDiff ℝ (k : ℕ∞) φ ∧
    ∃ ψ : E → E, ContDiff ℝ (k : ℕ∞) ψ ∧ Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ :=
  Iff.rfl
/-- The identity map on any real normed space is a $C^k$ diffeomorphism. -/
theorem IsCrDiffeomorph.id (k : ℕ) : IsCrDiffeomorph k (_root_.id : E → E) :=
  ⟨contDiff_id, _root_.id, contDiff_id, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Composition of global $C^k$ diffeomorphisms is a global $C^k$ diffeomorphism. -/
theorem IsCrDiffeomorph.comp {k : ℕ} {φ₂ φ₁ : E → E}
    (h₂ : IsCrDiffeomorph k φ₂) (h₁ : IsCrDiffeomorph k φ₁) : IsCrDiffeomorph k (φ₂ ∘ φ₁) := by
  rcases h₂ with ⟨hc₂, ψ₂, hψ₂, hL₂, hR₂⟩; rcases h₁ with ⟨hc₁, ψ₁, hψ₁, hL₁, hR₁⟩
  exact ⟨hc₂.comp hc₁, ψ₁ ∘ ψ₂, hψ₁.comp hψ₂,
    fun x ↦ by dsimp; rw [hL₂, hL₁], fun x ↦ by dsimp; rw [hR₁, hR₂]⟩
/-- Every $C^k$ diffeomorphism is bijective. -/
theorem IsCrDiffeomorph.bijective {k : ℕ} {φ : E → E} (h : IsCrDiffeomorph k φ) :
    Function.Bijective φ := by rcases h with ⟨_, _, _, hL, hR⟩; exact ⟨hL.injective, hR.surjective⟩
/-- Every $C^k$ diffeomorphism is $C^k$ smooth. -/
theorem IsCrDiffeomorph.contDiff {k : ℕ} {φ : E → E} (h : IsCrDiffeomorph k φ) :
    ContDiff ℝ (k : ℕ∞) φ := h.1
/-- Lowering smoothness order preserves `IsCrDiffeomorph`. -/
theorem IsCrDiffeomorph.of_le {k₁ k₂ : ℕ} {φ : E → E} (hk : k₁ ≤ k₂) (h : IsCrDiffeomorph k₂ φ) :
    IsCrDiffeomorph k₁ φ := by
  rcases h with ⟨hc, ψ, hψ, hL, hR⟩
  exact ⟨hc.of_le (by exact_mod_cast hk), ψ, hψ.of_le (by exact_mod_cast hk), hL, hR⟩
end CrDiffeomorph
section ForcedHamiltonianSystems
/-- Time-dependent forced Hamiltonian vector field on `PhaseSpace n`. -/
noncomputable def forcedHamiltonianVecField {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (z : PhaseSpace n) (t : ℝ) : PhaseSpace n :=
  (gradVec (fun p ↦ H ((z.1, p), t)) z.2, -gradVec (fun q ↦ H ((q, z.2), t)) z.1 + f (z, t))
/-- Fiber derivative `(q, p) ↦ (q, ∇_p H(q, p, t))` of a time-dependent Hamiltonian `H`. -/
noncomputable def fiberDeriv {n : ℕ}
    (H : PhaseSpace n × ℝ → ℝ) (t : ℝ) (z : PhaseSpace n) : PhaseSpace n :=
  (z.1, gradVec (fun p ↦ H ((z.1, p), t)) z.2)
section VecApi
variable {n : ℕ} (H : PhaseSpace n × ℝ → ℝ) (f : PhaseSpace n × ℝ → ConfigSpace n)
  (z : PhaseSpace n) (t : ℝ)
theorem forcedHamiltonianVecField_def : forcedHamiltonianVecField H f z t =
    (gradVec (fun p ↦ H ((z.1, p), t)) z.2, -gradVec (fun q ↦ H ((q, z.2), t)) z.1 + f (z, t)) :=
  rfl
@[simp, grind =] theorem forcedHamiltonianVecField_fst :
    (forcedHamiltonianVecField H f z t).1 = gradVec (fun p ↦ H ((z.1, p), t)) z.2 := rfl
@[simp, grind =] theorem forcedHamiltonianVecField_snd :
    (forcedHamiltonianVecField H f z t).2 = -gradVec (fun q ↦ H ((q, z.2), t)) z.1 + f (z, t) := rfl
theorem fiberDeriv_def : fiberDeriv H t z = (z.1, gradVec (fun p ↦ H ((z.1, p), t)) z.2) := rfl
@[simp, grind =] theorem fiberDeriv_fst : (fiberDeriv H t z).1 = z.1 := rfl
@[simp, grind =] theorem fiberDeriv_snd :
    (fiberDeriv H t z).2 = gradVec (fun p ↦ H ((z.1, p), t)) z.2 := rfl
end VecApi
/-- Standing regularity, hyperregularity, and global-flow existence assumptions on `[0, T]`. -/
def IsRegularForcedHamiltonianSystem {n : ℕ} (r : ℕ) (T : ℝ)
    (H : PhaseSpace n × ℝ → ℝ) (f : PhaseSpace n × ℝ → ConfigSpace n) : Prop :=
  0 < T ∧ ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ Set.Icc 0 T) ∧
    ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, IsCrDiffeomorph (r + 1) (fiberDeriv H t)) ∧
    (∀ z₀ : PhaseSpace n, ∀ t₀ ∈ Set.Icc 0 T, ∃ γ : ℝ → PhaseSpace n,
      ContinuousOn γ (Set.Icc 0 T) ∧ γ t₀ = z₀ ∧ ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt γ (forcedHamiltonianVecField H f (γ t) t) (Set.Icc 0 T) t)
theorem isRegularForcedHamiltonianSystem_iff {n r : ℕ} {T : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n} :
    IsRegularForcedHamiltonianSystem r T H f ↔
      0 < T ∧ ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ Set.Icc 0 T) ∧
        ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, IsCrDiffeomorph (r + 1) (fiberDeriv H t)) ∧
        (∀ z₀ : PhaseSpace n, ∀ t₀ ∈ Set.Icc 0 T, ∃ γ : ℝ → PhaseSpace n,
          ContinuousOn γ (Set.Icc 0 T) ∧ γ t₀ = z₀ ∧ ∀ t ∈ Set.Icc 0 T,
            HasDerivWithinAt γ (forcedHamiltonianVecField H f (γ t) t) (Set.Icc 0 T) t) := Iff.rfl
private lemma contDiffOn_partial_gradVec {m k : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {W : Set P} (hW : UniqueDiffOn ℝ W)
    {Φ : ConfigSpace m × P → ℝ} (hΦ : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) Φ (Set.univ ×ˢ W)) :
    ContDiffOn ℝ (k : ℕ∞) (fun y : ConfigSpace m × P ↦ gradVec (fun u ↦ Φ (u, y.2)) y.1)
      (Set.univ ×ˢ W) := by
  let S : Set (ConfigSpace m × P) := Set.univ ×ˢ W
  let ι : ConfigSpace m →L[ℝ] ConfigSpace m × P := ContinuousLinearMap.inl ℝ (ConfigSpace m) P
  let projDual : ((ConfigSpace m × P) →L[ℝ] ℝ) →L[ℝ] ConfigSpace m :=
    ((InnerProductSpace.toDual ℝ (ConfigSpace m)).symm.toLinearIsometry.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ (ConfigSpace m) (ConfigSpace m × P) ℝ).flip ι)
  refine (projDual.contDiff.comp_contDiffOn
    (hΦ.fderivWithin (uniqueDiffOn_univ.prod hW) (by norm_cast))).congr fun y hy ↦ ?_
  have hinj : HasFDerivAt (fun u : ConfigSpace m ↦ (u, y.2)) ι y.1 :=
    (hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1)
  have hcomp : HasFDerivAt (Φ ∘ fun u : ConfigSpace m ↦ (u, y.2))
      ((fderivWithin ℝ Φ S y).comp ι) y.1 :=
    ((hΦ y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasFDerivAt y.1 hinj
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_prod.mpr ⟨trivial, hy.2⟩)
  change gradVec (Φ ∘ fun u : ConfigSpace m ↦ (u, y.2)) y.1 = projDual (fderivWithin ℝ Φ S y)
  simp [gradVec_def, projDual, hcomp.fderiv]
private lemma contDiffOn_forcedVecFieldAux {n r : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {W : Set P} (hW : UniqueDiffOn ℝ W)
    {H : PhaseSpace n × P → ℝ} {f : PhaseSpace n × P → ConfigSpace n}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ W))
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ W)) :
    ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (fun x : PhaseSpace n × P ↦
      (gradVec (fun p ↦ H ((x.1.1, p), x.2)) x.1.2,
        -gradVec (fun q ↦ H ((q, x.1.2), x.2)) x.1.1 + f x)) (Set.univ ×ˢ W) := by
  have hW' : UniqueDiffOn ℝ (Set.univ ×ˢ W : Set (ConfigSpace n × P)) := uniqueDiffOn_univ.prod hW
  have hp_in : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞)
      (fun y : ConfigSpace n × (ConfigSpace n × P) ↦ ((y.2.1, y.1), y.2.2)) := by fun_prop
  have hp_out : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun x : PhaseSpace n × P ↦ (x.1.2, (x.1.1, x.2))) := by fun_prop
  have hfst := (contDiffOn_partial_gradVec (k := r + 1) hW'
    (hH.comp hp_in.contDiffOn fun _ (hy : _ ∈ Set.univ ×ˢ (Set.univ ×ˢ W)) ↦
      ⟨trivial, hy.2.2⟩)).comp
      hp_out.contDiffOn fun _ (hx : _ ∈ Set.univ ×ˢ W) ↦ ⟨trivial, trivial, hx.2⟩
  have hq_in : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞)
      (fun y : ConfigSpace n × (ConfigSpace n × P) ↦ ((y.1, y.2.1), y.2.2)) := by fun_prop
  have hq_out : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun x : PhaseSpace n × P ↦ (x.1.1, (x.1.2, x.2))) := by fun_prop
  have hsnd := (contDiffOn_partial_gradVec (k := r + 1) hW'
    (hH.comp hq_in.contDiffOn fun _ (hy : _ ∈ Set.univ ×ˢ (Set.univ ×ˢ W)) ↦
      ⟨trivial, hy.2.2⟩)).comp
      hq_out.contDiffOn fun _ (hx : _ ∈ Set.univ ×ˢ W) ↦ ⟨trivial, trivial, hx.2⟩
  exact hfst.prodMk (hsnd.neg.add hf)

/-- Under `0 < T`, $H \in C^{r+2}(T^*Q \times [0, T])$, and $f \in C^{r+1}(T^*Q \times [0, T])$,
`(z, t) ↦ forcedHamiltonianVecField H f z t` is $C^{r+1}$ on `Set.univ ×ˢ Set.Icc 0 T`. -/
theorem contDiffOn_forcedHamiltonianVecField {n r : ℕ} {T : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n} (hT : 0 < T)
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ Set.Icc 0 T))
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ Set.Icc 0 T)) :
    ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun x : PhaseSpace n × ℝ ↦ forcedHamiltonianVecField H f x.1 x.2)
      (Set.univ ×ˢ Set.Icc 0 T) :=
  contDiffOn_forcedVecFieldAux (uniqueDiffOn_Icc hT) hH hf
/-- Parameter-dependent forced Hamiltonian vector field on `PhaseSpace n`. -/
noncomputable def paramForcedHamiltonianVecField {n l : ℕ}
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (z : PhaseSpace n) (t : ℝ) (μ : ConfigSpace l) : PhaseSpace n :=
  (gradVec (fun p ↦ H ((z.1, p), t, μ)) z.2,
    -gradVec (fun q ↦ H ((q, z.2), t, μ)) z.1 + f (z, t, μ))
/-- Parameter-dependent fiber derivative `(q, p) ↦ (q, ∇_p H((q, p), t, μ))`. -/
noncomputable def paramFiberDeriv {n l : ℕ} (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (t : ℝ) (μ : ConfigSpace l) (z : PhaseSpace n) : PhaseSpace n :=
  (z.1, gradVec (fun p ↦ H ((z.1, p), t, μ)) z.2)
section ParamApi
variable {n l : ℕ} (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
  (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
  (z : PhaseSpace n) (t : ℝ) (μ : ConfigSpace l)
theorem paramForcedHamiltonianVecField_def : paramForcedHamiltonianVecField H f z t μ =
    (gradVec (fun p ↦ H ((z.1, p), t, μ)) z.2,
      -gradVec (fun q ↦ H ((q, z.2), t, μ)) z.1 + f (z, t, μ)) := rfl
@[simp, grind =] theorem paramForcedHamiltonianVecField_fst :
    (paramForcedHamiltonianVecField H f z t μ).1 = gradVec (fun p ↦ H ((z.1, p), t, μ)) z.2 := rfl
@[simp, grind =] theorem paramForcedHamiltonianVecField_snd :
    (paramForcedHamiltonianVecField H f z t μ).2 =
      -gradVec (fun q ↦ H ((q, z.2), t, μ)) z.1 + f (z, t, μ) := rfl
theorem paramFiberDeriv_def :
    paramFiberDeriv H t μ z = (z.1, gradVec (fun p ↦ H ((z.1, p), t, μ)) z.2) := rfl
@[simp, grind =] theorem paramFiberDeriv_fst : (paramFiberDeriv H t μ z).1 = z.1 := rfl
@[simp, grind =] theorem paramFiberDeriv_snd :
    (paramFiberDeriv H t μ z).2 = gradVec (fun p ↦ H ((z.1, p), t, μ)) z.2 := rfl
end ParamApi
/-- Standing regularity, hyperregularity, and global-flow existence assumptions on `[0, T] × I`. -/
def IsRegularParamForcedHamiltonianSystem {n l : ℕ} (r : ℕ) (T : ℝ) (I : Set (ConfigSpace l))
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n) : Prop :=
  0 < T ∧ IsOpen I ∧ ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)) ∧
    ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ μ ∈ I, IsCrDiffeomorph (r + 1) (paramFiberDeriv H t μ)) ∧
    (∀ z₀ : PhaseSpace n, ∀ μ ∈ I, ∀ t₀ ∈ Set.Icc 0 T, ∃ γ : ℝ → PhaseSpace n,
      ContinuousOn γ (Set.Icc 0 T) ∧ γ t₀ = z₀ ∧ ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt γ (paramForcedHamiltonianVecField H f (γ t) t μ) (Set.Icc 0 T) t)
theorem isRegularParamForcedHamiltonianSystem_iff {n l r : ℕ} {T : ℝ} {I : Set (ConfigSpace l)}
    {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n} :
    IsRegularParamForcedHamiltonianSystem r T I H f ↔
      0 < T ∧ IsOpen I ∧ ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)) ∧
        ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ μ ∈ I, IsCrDiffeomorph (r + 1) (paramFiberDeriv H t μ)) ∧
        (∀ z₀ : PhaseSpace n, ∀ μ ∈ I, ∀ t₀ ∈ Set.Icc 0 T, ∃ γ : ℝ → PhaseSpace n,
          ContinuousOn γ (Set.Icc 0 T) ∧ γ t₀ = z₀ ∧ ∀ t ∈ Set.Icc 0 T,
            HasDerivWithinAt γ (paramForcedHamiltonianVecField H f (γ t) t μ)
              (Set.Icc 0 T) t) := Iff.rfl
/-- Joint $C^{r+1}$ regularity of `paramForcedHamiltonianVecField` on `univ ×ˢ (Icc 0 T ×ˢ I)`. -/
theorem contDiffOn_paramForcedHamiltonianVecField {n l r : ℕ} {T : ℝ} {I : Set (ConfigSpace l)}
    {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n} (hT : 0 < T) (hI : IsOpen I)
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)))
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I))) :
    ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun x : PhaseSpace n × ℝ × ConfigSpace l ↦
        paramForcedHamiltonianVecField H f x.1 x.2.1 x.2.2) (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)) :=
  contDiffOn_forcedVecFieldAux ((uniqueDiffOn_Icc hT).prod hI.uniqueDiffOn) hH hf
end ForcedHamiltonianSystems

/-! ### 4. Explicit LDE Maps, Hénon-like Maps & Symplecticity -/
section LdeAndHenonMaps
/-- Explicit Lagrange-d'Alembert-Euler map $LDE_{T,U,f}$: `q' = q + ∇T(p)`,
`p' = p - ∇U(q') + f(q', p)`. -/
noncomputable def ldeMap {n : ℕ} (T U : ConfigSpace n → ℝ)
    (f : PhaseSpace n → ConfigSpace n) (z : PhaseSpace n) : PhaseSpace n :=
  let q' := z.1 + gradVec T z.2; (q', z.2 - gradVec U q' + f (q', z.2))
section LdeApi
variable {n : ℕ} (T U : ConfigSpace n → ℝ) (f : PhaseSpace n → ConfigSpace n) (z : PhaseSpace n)
theorem ldeMap_def : ldeMap T U f z = (z.1 + gradVec T z.2,
    z.2 - gradVec U (z.1 + gradVec T z.2) + f (z.1 + gradVec T z.2, z.2)) := rfl
@[simp, grind =] theorem ldeMap_fst : (ldeMap T U f z).1 = z.1 + gradVec T z.2 := rfl
@[simp, grind =] theorem ldeMap_snd : (ldeMap T U f z).2 =
    z.2 - gradVec U (z.1 + gradVec T z.2) + f (z.1 + gradVec T z.2, z.2) := rfl
@[simp] theorem ldeMap_zero : ldeMap (0 : ConfigSpace n → ℝ) 0 0 z = z := by ext <;> simp
end LdeApi
/-- Class $LDE^r(T^*Q)$ of explicit Lagrange-d'Alembert-Euler maps of class $C^r$. -/
def LdeMapSet (n r : ℕ) : Set (PhaseSpace n → PhaseSpace n) :=
  { φ | ∃ (T U : ConfigSpace n → ℝ) (f : PhaseSpace n → ConfigSpace n),
    ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) T ∧ ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) U ∧
    ContDiff ℝ (r : ℕ∞) f ∧ φ = ldeMap T U f }
@[simp, grind =] theorem mem_ldeMapSet {n r : ℕ} {φ : PhaseSpace n → PhaseSpace n} :
    φ ∈ LdeMapSet n r ↔ ∃ (T U : ConfigSpace n → ℝ) (f : PhaseSpace n → ConfigSpace n),
      ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) T ∧ ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) U ∧
      ContDiff ℝ (r : ℕ∞) f ∧ φ = ldeMap T U f := Iff.rfl
/-- Every `ldeMap T U f` with $T, U \in C^{r+1}$ and $f \in C^r$ is $C^r$ smooth. -/
theorem contDiff_ldeMap {n r : ℕ} {T U : ConfigSpace n → ℝ} {f : PhaseSpace n → ConfigSpace n}
    (hT : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) T) (hU : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) U)
    (hf : ContDiff ℝ (r : ℕ∞) f) : ContDiff ℝ (r : ℕ∞) (ldeMap T U f) := by
  have hq' : ContDiff ℝ (r : ℕ∞) (fun z : PhaseSpace n ↦ z.1 + gradVec T z.2) :=
    contDiff_fst.add ((contDiff_gradVec hT).comp contDiff_snd)
  exact hq'.prodMk
    ((contDiff_snd.sub ((contDiff_gradVec hU).comp hq')).add (hf.comp (hq'.prodMk contDiff_snd)))
/-- Every map in `LdeMapSet n r` is $C^r$ smooth. -/
theorem contDiff_of_mem_ldeMapSet {n r : ℕ} {φ : PhaseSpace n → PhaseSpace n}
    (hφ : φ ∈ LdeMapSet n r) : ContDiff ℝ (r : ℕ∞) φ := by
  rcases hφ with ⟨T, U, f, hT, hU, hf, rfl⟩; exact contDiff_ldeMap hT hU hf
/-- Antitonicity `LdeMapSet n r₂ ⊆ LdeMapSet n r₁` for `r₁ ≤ r₂`. -/
theorem ldeMapSet_anti {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : LdeMapSet n r₂ ⊆ LdeMapSet n r₁ := by
  rintro _ ⟨T, U, f, hT, hU, hf, rfl⟩
  exact ⟨T, U, f, hT.of_le (by exact_mod_cast Nat.add_le_add_right hr 1),
    hU.of_le (by exact_mod_cast Nat.add_le_add_right hr 1), hf.of_le (by exact_mod_cast hr), rfl⟩
/-- Every conservative LDE map `ldeMap T U 0` with $T, U \in C^{r+1}$ is a $C^r$ diffeomorphism. -/
theorem isCrDiffeomorph_ldeMap_conservative {n r : ℕ} {T U : ConfigSpace n → ℝ}
    (hT : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) T) (hU : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) U) :
    IsCrDiffeomorph r (ldeMap T U 0) := by
  refine ⟨contDiff_ldeMap hT hU contDiff_const,
    fun z ↦ let p := z.2 + gradVec U z.1; (z.1 - gradVec T p, p), ?_,
    fun z ↦ by apply Prod.ext <;> simp, fun z ↦ by apply Prod.ext <;> simp⟩
  have hp : ContDiff ℝ (r : ℕ∞) (fun z : PhaseSpace n ↦ z.2 + gradVec U z.1) :=
    contDiff_snd.add ((contDiff_gradVec hU).comp contDiff_fst)
  exact (contDiff_fst.sub ((contDiff_gradVec hT).comp hp)).prodMk hp
/-- **Exact drift-then-kick factorization**: `ldeMap T U f = ldeMap 0 U f ∘ ldeMap T 0 0`. -/
theorem ldeMap_eq_comp {n : ℕ} (T U : ConfigSpace n → ℝ) (f : PhaseSpace n → ConfigSpace n) :
    ldeMap T U f = ldeMap 0 U f ∘ ldeMap T 0 0 := by funext z; apply Prod.ext <;> simp
/-- **Counterexample to swapped LDE composition order** on `n = 1` with quadratic energies. -/
theorem exists_ldeMap_ne_swapped_comp :
    let T : ConfigSpace 1 → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let U : ConfigSpace 1 → ℝ := fun q ↦ (1 / 2 : ℝ) * ‖q‖ ^ 2
    ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ U ∧ (ldeMap T 0 0 ∘ ldeMap 0 U 0) (WithLp.toLp 2 ![1], 0) ≠
      ldeMap T U 0 (WithLp.toLp 2 ![1], 0) := by
  refine ⟨contDiff_const.mul (contDiff_norm_sq ℝ), contDiff_const.mul (contDiff_norm_sq ℝ), ?_⟩
  intro h; have h1 := congrArg (fun z : PhaseSpace 1 ↦ z.1 0) h
  simp only [Function.comp_apply, ldeMap_fst, ldeMap_snd, gradVec_zero, gradVec_half_norm_sq,
    Pi.zero_apply, add_zero, zero_sub] at h1; norm_num at h1
/-- Explicit Hénon-like map $\mathcal{H}_V(q, p) = (-p + \nabla V(q), q)$ on `PhaseSpace n`. -/
noncomputable def henonLikeMap {n : ℕ} (V : ConfigSpace n → ℝ) (z : PhaseSpace n) : PhaseSpace n :=
  (-z.2 + gradVec V z.1, z.1)
section HenonApi
variable {n : ℕ} (V : ConfigSpace n → ℝ) (z : PhaseSpace n)
theorem henonLikeMap_def : henonLikeMap V z = (-z.2 + gradVec V z.1, z.1) := rfl
@[simp, grind =] theorem henonLikeMap_fst : (henonLikeMap V z).1 = -z.2 + gradVec V z.1 := rfl
@[simp, grind =] theorem henonLikeMap_snd : (henonLikeMap V z).2 = z.1 := rfl
end HenonApi
/-- For $V \in C^{r+1}$, `henonLikeMap V` is $C^r$ smooth. -/
theorem contDiff_henonLikeMap {n r : ℕ} {V : ConfigSpace n → ℝ}
    (hV : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) V) : ContDiff ℝ (r : ℕ∞) (henonLikeMap V) :=
  (contDiff_snd.neg.add ((contDiff_gradVec hV).comp contDiff_fst)).prodMk contDiff_fst
/-- Every Hénon-like map with $V \in C^{r+1}$ is a global $C^r$ diffeomorphism of `PhaseSpace n`. -/
theorem isCrDiffeomorph_henonLikeMap {n r : ℕ} {V : ConfigSpace n → ℝ}
    (hV : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) V) : IsCrDiffeomorph r (henonLikeMap V) :=
  ⟨contDiff_henonLikeMap hV, fun z ↦ (z.2, -z.1 + gradVec V z.2),
    contDiff_snd.prodMk (contDiff_fst.neg.add ((contDiff_gradVec hV).comp contDiff_snd)),
    fun z ↦ Prod.ext (by simp) (by simp), fun z ↦ Prod.ext (by simp) (by simp)⟩
/-- **Exact 4-stage LDE decomposition of `henonLikeMap`** via quadratic shear potentials. -/
theorem henonLikeMap_eq_comp_ldeMap {n : ℕ} (V : ConfigSpace n → ℝ) :
    henonLikeMap V = ldeMap V 0 0 ∘ ldeMap 0 (fun q ↦ -(1 / 2 : ℝ) * ‖q‖ ^ 2) 0 ∘
      ldeMap (fun p ↦ -(1 / 2 : ℝ) * ‖p‖ ^ 2) 0 0 ∘
      ldeMap 0 (fun q ↦ -(1 / 2 : ℝ) * ‖q‖ ^ 2) 0 := by funext z; apply Prod.ext <;> simp

private lemma inner_fderiv_gradVec_symm {n : ℕ} {φ : ConfigSpace n → ℝ} {x : ConfigSpace n}
    (hφ : ContDiffAt ℝ 2 φ x) (u w : ConfigSpace n) :
    ⟪fderiv ℝ (gradVec φ) x u, w⟫_ℝ = ⟪u, fderiv ℝ (gradVec φ) x w⟫_ℝ := by
  let L : StrongDual ℝ (ConfigSpace n) →L[ℝ] ConfigSpace n :=
    (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm.toLinearIsometry.toContinuousLinearMap
  have hdf := (hφ.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfg : fderiv ℝ (gradVec φ) x = L.comp (fderiv ℝ (fderiv ℝ φ) x) :=
    (L.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
  rw [hfg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ (ConfigSpace n)).symm (fderiv ℝ (fderiv ℝ φ) x u), w⟫_ℝ =
    ⟪u, (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm (fderiv ℝ (fderiv ℝ φ) x w)⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply, real_inner_comm _ u, InnerProductSpace.toDual_symm_apply]
  exact hφ.isSymmSndFDerivAt (by norm_num) u w

/-- **Symplecticity of Hénon-like maps** wrt `TauCeti.stdSymplecticForm` for $C^2$ `V`. -/
theorem stdSymplecticForm_fderiv_henonLikeMap {n : ℕ} {V : ConfigSpace n → ℝ}
    (hV : ContDiff ℝ 2 V) (z u w : PhaseSpace n) :
    TauCeti.stdSymplecticForm (fderiv ℝ (henonLikeMap V) z u) (fderiv ℝ (henonLikeMap V) z w) =
      TauCeti.stdSymplecticForm u w := by
  have hgV := (contDiff_gradVec (k := 1) (by simpa using hV)).differentiable one_ne_zero
  have hfd : HasFDerivAt (henonLikeMap V) _ z :=
    (hasFDerivAt_snd.neg.add ((hgV z.1).hasFDerivAt.comp z hasFDerivAt_fst)).prodMk hasFDerivAt_fst
  rw [hfd.fderiv]
  simp only [TauCeti.stdSymplecticForm_apply, ContinuousLinearMap.prod_apply, add_apply,
    neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', inner_add_left, inner_add_right, inner_neg_left, inner_neg_right]
  linarith [inner_fderiv_gradVec_symm (hV.contDiffAt (x := z.1)) u.1 w.1]

/-- **Symplecticity of conservative LDE maps** wrt `TauCeti.stdSymplecticForm` for $C^2$ `T, U`. -/
theorem stdSymplecticForm_fderiv_ldeMap_conservative {n : ℕ} {T U : ConfigSpace n → ℝ}
    (hT : ContDiff ℝ 2 T) (hU : ContDiff ℝ 2 U) (z u w : PhaseSpace n) :
    TauCeti.stdSymplecticForm (fderiv ℝ (ldeMap T U 0) z u) (fderiv ℝ (ldeMap T U 0) z w) =
      TauCeti.stdSymplecticForm u w := by
  have hgT := (contDiff_gradVec (k := 1) (by simpa using hT)).differentiable one_ne_zero
  have hgU := (contDiff_gradVec (k := 1) (by simpa using hU)).differentiable one_ne_zero
  let q' := z.1 + gradVec T z.2
  have hq' : HasFDerivAt (fun y : PhaseSpace n ↦ y.1 + gradVec T y.2) _ z :=
    hasFDerivAt_fst.add ((hgT z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  have hfd : HasFDerivAt (fun y : PhaseSpace n ↦
      (y.1 + gradVec T y.2, y.2 - ((gradVec U) ∘ (fun x ↦ x.1 + gradVec T x.2)) y)) _ z :=
    hq'.prodMk (hasFDerivAt_snd.sub ((hgU q').hasFDerivAt.comp z hq'))
  have heq : ldeMap T U 0 = fun y : PhaseSpace n ↦
      (y.1 + gradVec T y.2, y.2 - ((gradVec U) ∘ (fun x ↦ x.1 + gradVec T x.2)) y) := by
    funext y; simp [ldeMap_def]
  rw [heq, hfd.fderiv]
  simp only [TauCeti.stdSymplecticForm_apply, ContinuousLinearMap.prod_apply, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    inner_sub_left, inner_sub_right]
  have hU_sym := inner_fderiv_gradVec_symm (hU.contDiffAt (x := q'))
    (u.1 + fderiv ℝ (gradVec T) z.2 u.2) (w.1 + fderiv ℝ (gradVec T) z.2 w.2)
  have hT_sym := inner_fderiv_gradVec_symm (hT.contDiffAt (x := z.2)) u.2 w.2
  simp only [inner_add_left, inner_add_right] at hU_sym ⊢; linarith [hU_sym, hT_sym]
/-- Augmented parameter-dependent Lagrange-d'Alembert-Euler map $LDE^{\mathrm{aug}}_{T,U,f}$. -/
noncomputable def augLdeMap {n l : ℕ} (T U : ConfigSpace n × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ConfigSpace l → ConfigSpace n)
    (x : PhaseSpace n × ConfigSpace l) : PhaseSpace n × ConfigSpace l :=
  (ldeMap (fun p ↦ T (p, x.2)) (fun q ↦ U (q, x.2)) (fun z ↦ f (z, x.2)) x.1, x.2)
section AugApi
variable {n l : ℕ} (T U : ConfigSpace n × ConfigSpace l → ℝ)
  (f : PhaseSpace n × ConfigSpace l → ConfigSpace n) (x : PhaseSpace n × ConfigSpace l)
theorem augLdeMap_def : augLdeMap T U f x =
    (ldeMap (fun p ↦ T (p, x.2)) (fun q ↦ U (q, x.2)) (fun z ↦ f (z, x.2)) x.1, x.2) := rfl
@[simp, grind =] theorem augLdeMap_fst : (augLdeMap T U f x).1 =
    ldeMap (fun p ↦ T (p, x.2)) (fun q ↦ U (q, x.2)) (fun z ↦ f (z, x.2)) x.1 := rfl
@[simp, grind =] theorem augLdeMap_snd : (augLdeMap T U f x).2 = x.2 := rfl
end AugApi
/-- Exact drift-then-kick factorization `augLdeMap T U f = augLdeMap 0 U f ∘ augLdeMap T 0 0`. -/
theorem augLdeMap_eq_comp {n l : ℕ} (T U : ConfigSpace n × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ConfigSpace l → ConfigSpace n) :
    augLdeMap T U f = augLdeMap 0 U f ∘ augLdeMap T 0 0 := by
  funext x; refine Prod.ext ?_ rfl
  simp only [Function.comp_apply, augLdeMap_fst, augLdeMap_snd]
  exact congrFun (ldeMap_eq_comp _ _ _) x.1
/-- Class $LDE^r(T^*Q, I)$ of augmented parametric Lagrange-d'Alembert-Euler maps over `I`. -/
def ParamLdeMapSet (n l r : ℕ) (I : Set (ConfigSpace l)) :
    Set (PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l) :=
  { Φ | ∃ (T U : ConfigSpace n × ConfigSpace l → ℝ)
      (f : PhaseSpace n × ConfigSpace l → ConfigSpace n),
    ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) T (Set.univ ×ˢ I) ∧
    ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) U (Set.univ ×ˢ I) ∧
    ContDiffOn ℝ (r : ℕ∞) f (Set.univ ×ˢ I) ∧ Φ = augLdeMap T U f }
@[simp, grind =] theorem mem_paramLdeMapSet {n l r : ℕ} {I : Set (ConfigSpace l)}
    {Φ : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l} :
    Φ ∈ ParamLdeMapSet n l r I ↔ ∃ (T U : ConfigSpace n × ConfigSpace l → ℝ)
        (f : PhaseSpace n × ConfigSpace l → ConfigSpace n),
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) T (Set.univ ×ˢ I) ∧
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) U (Set.univ ×ˢ I) ∧
      ContDiffOn ℝ (r : ℕ∞) f (Set.univ ×ˢ I) ∧ Φ = augLdeMap T U f := Iff.rfl
/-- Every map in `ParamLdeMapSet n l r I` over an open set `I` is $C^r$ on `Set.univ ×ˢ I`. -/
theorem contDiffOn_of_mem_paramLdeMapSet {n l r : ℕ} {I : Set (ConfigSpace l)}
    {Φ : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l}
    (hI : IsOpen I) (hΦ : Φ ∈ ParamLdeMapSet n l r I) :
    ContDiffOn ℝ (r : ℕ∞) Φ (Set.univ ×ˢ I) := by
  rcases hΦ with ⟨T, U, f, hT, hU, hf, rfl⟩
  have hgT := contDiffOn_partial_gradVec hI.uniqueDiffOn hT
  have hgU := contDiffOn_partial_gradVec hI.uniqueDiffOn hU
  have hpProj : ContDiff ℝ (r : ℕ∞)
      (fun x : PhaseSpace n × ConfigSpace l ↦ (x.1.2, x.2)) := by fun_prop
  have hq' : ContDiffOn ℝ (r : ℕ∞)
      (fun x : PhaseSpace n × ConfigSpace l ↦ x.1.1 + gradVec (fun p ↦ T (p, x.2)) x.1.2)
      (Set.univ ×ˢ I) := (contDiff_fst.comp contDiff_fst).contDiffOn.add
        (hgT.comp hpProj.contDiffOn fun _ hx ↦ ⟨trivial, hx.2⟩)
  have hgradU := hgU.comp (hq'.prodMk contDiff_snd.contDiffOn) fun _ hx ↦ ⟨trivial, hx.2⟩
  have hf_comp := hf.comp ((hq'.prodMk (contDiff_snd.comp contDiff_fst).contDiffOn).prodMk
      contDiff_snd.contDiffOn) fun _ hx ↦ ⟨trivial, hx.2⟩
  exact (hq'.prodMk (((contDiff_snd.comp contDiff_fst).contDiffOn.sub hgradU).add hf_comp)).prodMk
    contDiff_snd.contDiffOn
/-- Antitonicity `ParamLdeMapSet n l r₂ I ⊆ ParamLdeMapSet n l r₁ I` for `r₁ ≤ r₂`. -/
theorem paramLdeMapSet_anti {n l r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (I : Set (ConfigSpace l)) :
    ParamLdeMapSet n l r₂ I ⊆ ParamLdeMapSet n l r₁ I := by
  rintro _ ⟨T, U, f, hT, hU, hf, rfl⟩
  exact ⟨T, U, f, hT.of_le (by exact_mod_cast Nat.add_le_add_right hr 1),
    hU.of_le (by exact_mod_cast Nat.add_le_add_right hr 1), hf.of_le (by exact_mod_cast hr), rfl⟩
end LdeAndHenonMaps
/-! ### 5. Multilayer Perceptrons & GFHNN / PGFHNN Architectures -/
section NeuralArchitectures
/-- Class $\mathcal{A}^r$ of $C^r$, bounded, non-constant scalar activations `σ : ℝ → ℝ`. -/
def ActivationClass (r : ℕ) : Set (ℝ → ℝ) :=
  { σ | ContDiff ℝ (r : ℕ∞) σ ∧ (∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) ∧ (∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) }
@[simp, grind =] theorem mem_activationClass {r : ℕ} {σ : ℝ → ℝ} :
    σ ∈ ActivationClass r ↔ ContDiff ℝ (r : ℕ∞) σ ∧
      (∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) ∧ (∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) := Iff.rfl
/-- Antitonicity `ActivationClass r₂ ⊆ ActivationClass r₁` for `r₁ ≤ r₂`. -/
theorem activationClass_anti {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    ActivationClass r₂ ⊆ ActivationClass r₁ := fun _ ⟨hc, hbdd, hnc⟩ ↦
  ⟨hc.of_le (by exact_mod_cast hr), hbdd, hnc⟩
/-- Hyperbolic tangent `Real.tanh` belongs to `ActivationClass r` for every `r : ℕ`. -/
theorem tanh_mem_activationClass (r : ℕ) : Real.tanh ∈ ActivationClass r :=
  ⟨ShallowNetwork.contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top),
    ⟨1, ShallowNetwork.abs_tanh_le_one⟩, 0, 1, ShallowNetwork.tanh_nonconstant⟩
/-- Set $\mathcal{N}^r_\sigma(\mathbb{R}^d, \mathbb{R}^m)$ of vector-valued MLPs. -/
def MlpSpace (r d m : ℕ) (σ : ℝ → ℝ) : Set (ConfigSpace d → ConfigSpace m) :=
  { g | σ ∈ ActivationClass r ∧
    ∃ c : NeuralNetwork.ANNChain d m, g = fun x ↦ WithLp.toLp 2 (c.realize σ x.ofLp) }
/-- Set $\mathcal{N}^r_\sigma(\mathbb{R}^d, \mathbb{R})$ of scalar-valued MLPs. -/
def MlpScalarSpace (r d : ℕ) (σ : ℝ → ℝ) : Set (ConfigSpace d → ℝ) :=
  { g | σ ∈ ActivationClass r ∧ ∃ c : NeuralNetwork.ANNChain d 1, g = fun x ↦ c.realize σ x.ofLp 0 }
@[simp, grind =] theorem mem_mlpSpace {r d m : ℕ} {σ : ℝ → ℝ} {g : ConfigSpace d → ConfigSpace m} :
    g ∈ MlpSpace r d m σ ↔ σ ∈ ActivationClass r ∧
      ∃ c : NeuralNetwork.ANNChain d m, g = fun x ↦ WithLp.toLp 2 (c.realize σ x.ofLp) := Iff.rfl
@[simp, grind =] theorem mem_mlpScalarSpace {r d : ℕ} {σ : ℝ → ℝ} {g : ConfigSpace d → ℝ} :
    g ∈ MlpScalarSpace r d σ ↔ σ ∈ ActivationClass r ∧
      ∃ c : NeuralNetwork.ANNChain d 1, g = fun x ↦ c.realize σ x.ofLp 0 := Iff.rfl
private lemma contDiff_affineLayer_eval {d m : ℕ} (L : NeuralNetwork.AffineLayer d m) :
    ContDiff ℝ ∞ L.eval := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ (∑ j : Fin d, L.weight i j * x j) + L.bias i
  exact (ContDiff.sum fun j _ ↦
    contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).contDiff).add
      contDiff_const
/-- For every $C^r$ activation `σ : ℝ → ℝ`, `c.realize σ` is $C^r$ smooth for any `ANNChain`. -/
theorem contDiff_annChain_realize {d m r : ℕ} (c : NeuralNetwork.ANNChain d m)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ (r : ℕ∞) σ) : ContDiff ℝ (r : ℕ∞) (c.realize σ) := by
  induction c with
  | single L => exact (contDiff_affineLayer_eval L).of_le (WithTop.coe_le_coe.mpr le_top)
  | @cons _ k _ head tail ih =>
    have hhead : ContDiff ℝ (r : ℕ∞) head.eval :=
      (contDiff_affineLayer_eval head).of_le (WithTop.coe_le_coe.mpr le_top)
    have hact : ContDiff ℝ (r : ℕ∞) (NeuralNetwork.multidimAct σ (d := k)) :=
      contDiff_pi.mpr fun i ↦
        hσ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).contDiff
    exact ih.comp (hact.comp hhead)
/-- Every multilayer perceptron in `MlpSpace r d m σ` is $C^r$ smooth. -/
theorem contDiff_of_mem_mlpSpace {r d m : ℕ} {σ : ℝ → ℝ} {g : ConfigSpace d → ConfigSpace m}
    (hg : g ∈ MlpSpace r d m σ) : ContDiff ℝ (r : ℕ∞) g := by
  rcases hg with ⟨⟨hσ, _, _⟩, c, rfl⟩
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.contDiff.comp
    ((contDiff_annChain_realize c hσ).comp (EuclideanSpace.equiv (Fin d) ℝ).contDiff)
/-- Every scalar multilayer perceptron in `MlpScalarSpace r d σ` is $C^r$ smooth. -/
theorem contDiff_of_mem_mlpScalarSpace {r d : ℕ} {σ : ℝ → ℝ} {g : ConfigSpace d → ℝ}
    (hg : g ∈ MlpScalarSpace r d σ) : ContDiff ℝ (r : ℕ∞) g := by
  rcases hg with ⟨⟨hσ, _, _⟩, c, rfl⟩
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 1)).contDiff.comp
    ((contDiff_annChain_realize c hσ).comp (EuclideanSpace.equiv (Fin d) ℝ).contDiff)
/-- The zero map belongs to `MlpSpace r d m σ` whenever `σ ∈ ActivationClass r`. -/
theorem zero_mem_mlpSpace {r d m : ℕ} {σ : ℝ → ℝ} (hσ : σ ∈ ActivationClass r) :
    (0 : ConfigSpace d → ConfigSpace m) ∈ MlpSpace r d m σ :=
  ⟨hσ, NeuralNetwork.ANNChain.single ⟨0, 0⟩, by funext x; ext i; simp⟩
/-- The zero function belongs to `MlpScalarSpace r d σ` whenever `σ ∈ ActivationClass r`. -/
theorem zero_mem_mlpScalarSpace {r d : ℕ} {σ : ℝ → ℝ} (hσ : σ ∈ ActivationClass r) :
    (0 : ConfigSpace d → ℝ) ∈ MlpScalarSpace r d σ :=
  ⟨hσ, NeuralNetwork.ANNChain.single ⟨0, 0⟩, by funext x; simp⟩
/-- Every shallow network `ShallowNetwork.eval σ P` belongs to `MlpScalarSpace r d σ`. -/
theorem shallowEval_mem_mlpScalarSpace {r d N : ℕ} {σ : ℝ → ℝ} (hσ : σ ∈ ActivationClass r)
    (P : ShallowNetwork.Params d N) : ShallowNetwork.eval σ P ∈ MlpScalarSpace r d σ := by
  let head : NeuralNetwork.AffineLayer d N := ⟨Matrix.of (fun i j ↦ (P.dirs i).ofLp j), P.biases⟩
  let out : NeuralNetwork.AffineLayer N 1 := ⟨Matrix.of (fun _ i ↦ P.weights i), 0⟩
  refine ⟨hσ, NeuralNetwork.ANNChain.cons head (NeuralNetwork.ANNChain.single out), ?_⟩
  funext x; simp only [ShallowNetwork.eval_def, ShallowNetwork.ridgeAtom_def,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.zero_apply, add_zero, NeuralNetwork.multidimAct_apply, head, out]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [PiLp.inner_apply]; simp [mul_comm]
/-- Neural Lagrange-d'Alembert-Euler block set $LDE^r_{\mathcal{N}_\sigma}(T^*Q)$. -/
def NeuralLdeMapSet (n r : ℕ) (σ : ℝ → ℝ) : Set (PhaseSpace n → PhaseSpace n) :=
  { φ | ∃ (T U : ConfigSpace n → ℝ) (f : ConfigSpace (n + n) → ConfigSpace n),
    T ∈ MlpScalarSpace (r + 1) n σ ∧ U ∈ MlpScalarSpace (r + 1) n σ ∧
    f ∈ MlpSpace r (n + n) n σ ∧ φ = ldeMap T U (fun z ↦ f (phaseToConfigEquiv n z)) }
@[simp, grind =] theorem mem_neuralLdeMapSet {n r : ℕ} {σ : ℝ → ℝ}
    {φ : PhaseSpace n → PhaseSpace n} : φ ∈ NeuralLdeMapSet n r σ ↔
      ∃ (T U : ConfigSpace n → ℝ) (f : ConfigSpace (n + n) → ConfigSpace n),
        T ∈ MlpScalarSpace (r + 1) n σ ∧ U ∈ MlpScalarSpace (r + 1) n σ ∧
        f ∈ MlpSpace r (n + n) n σ ∧ φ = ldeMap T U (fun z ↦ f (phaseToConfigEquiv n z)) := Iff.rfl
/-- Every neural LDE block in `NeuralLdeMapSet n r σ` belongs to `LdeMapSet n r`. -/
theorem neuralLdeMapSet_subset_ldeMapSet (n r : ℕ) (σ : ℝ → ℝ) :
    NeuralLdeMapSet n r σ ⊆ LdeMapSet n r := by
  rintro _ ⟨T, U, f, hT, hU, hf, rfl⟩
  exact ⟨T, U, fun z ↦ f (phaseToConfigEquiv n z), contDiff_of_mem_mlpScalarSpace hT,
    contDiff_of_mem_mlpScalarSpace hU,
    (contDiff_of_mem_mlpSpace hf).comp (phaseToConfigEquiv n).contDiff, rfl⟩
/-- Parametric neural augmented LDE block set $LDE^r_{\mathcal{N}_\sigma}(T^*Q, I)$ over `I`. -/
def NeuralParamLdeMapSet (n l r : ℕ) (I : Set (ConfigSpace l)) (σ : ℝ → ℝ) :
    Set (PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l) :=
  { Φ | ∃ (T U : ConfigSpace n × ConfigSpace l → ℝ)
      (f : PhaseSpace n × ConfigSpace l → ConfigSpace n) (T_mlp U_mlp : ConfigSpace (n + l) → ℝ)
      (f_mlp : ConfigSpace ((n + n) + l) → ConfigSpace n),
    T_mlp ∈ MlpScalarSpace (r + 1) (n + l) σ ∧ U_mlp ∈ MlpScalarSpace (r + 1) (n + l) σ ∧
    f_mlp ∈ MlpSpace r ((n + n) + l) n σ ∧
    Set.EqOn T (fun x ↦ T_mlp (concatConfigEquiv n l x)) (Set.univ ×ˢ I) ∧
    Set.EqOn U (fun x ↦ U_mlp (concatConfigEquiv n l x)) (Set.univ ×ˢ I) ∧
    Set.EqOn f (fun x ↦ f_mlp (phaseParamToConfigEquiv n l x)) (Set.univ ×ˢ I) ∧
    Φ = augLdeMap T U f }
/-- Direct MLP constructor for `NeuralParamLdeMapSet n l r I σ`. -/
theorem augLdeMap_mlp_mem_neuralParamLdeMapSet {n l r : ℕ} (I : Set (ConfigSpace l))
    {σ : ℝ → ℝ} {T U : ConfigSpace (n + l) → ℝ} {f : ConfigSpace ((n + n) + l) → ConfigSpace n}
    (hT : T ∈ MlpScalarSpace (r + 1) (n + l) σ) (hU : U ∈ MlpScalarSpace (r + 1) (n + l) σ)
    (hf : f ∈ MlpSpace r ((n + n) + l) n σ) :
    augLdeMap (fun x ↦ T (concatConfigEquiv n l x)) (fun x ↦ U (concatConfigEquiv n l x))
      (fun x ↦ f (phaseParamToConfigEquiv n l x)) ∈ NeuralParamLdeMapSet n l r I σ :=
  ⟨_, _, _, T, U, f, hT, hU, hf, Set.eqOn_refl _ _, Set.eqOn_refl _ _, Set.eqOn_refl _ _, rfl⟩
/-- Every parametric neural augmented LDE block belongs to `ParamLdeMapSet n l r I`. -/
theorem neuralParamLdeMapSet_subset_paramLdeMapSet (n l r : ℕ) (I : Set (ConfigSpace l))
    (σ : ℝ → ℝ) : NeuralParamLdeMapSet n l r I σ ⊆ ParamLdeMapSet n l r I := by
  rintro _ ⟨T, U, f, Tm, Um, fm, hTm, hUm, hfm, hTeq, hUeq, hfeq, rfl⟩
  exact ⟨T, U, f,
    (((contDiff_of_mem_mlpScalarSpace hTm).comp (concatConfigEquiv n l).contDiff).contDiffOn).congr
      hTeq,
    (((contDiff_of_mem_mlpScalarSpace hUm).comp (concatConfigEquiv n l).contDiff).contDiffOn).congr
      hUeq,
    (((contDiff_of_mem_mlpSpace hfm).comp (phaseParamToConfigEquiv n l).contDiff).contDiffOn).congr
      hfeq, rfl⟩
/-- Sequential forward composition `blocks_{m-1} ∘ ⋯ ∘ blocks_0` of an `m`-stage architecture. -/
def chainComp {α : Type*} : ∀ {m : ℕ}, (Fin m → α → α) → α → α
  | 0, _, x => x
  | _ + 1, blocks, x => blocks (Fin.last _) (chainComp (Fin.init blocks) x)
@[simp] theorem chainComp_zero {α : Type*} (blocks : Fin 0 → α → α) (x : α) :
    chainComp blocks x = x := rfl
@[simp] theorem chainComp_succ {α : Type*} {m : ℕ} (blocks : Fin (m + 1) → α → α) (x : α) :
    chainComp blocks x = blocks (Fin.last m) (chainComp (Fin.init blocks) x) := rfl
/-- Single-stage evaluation `chainComp blocks x = blocks 0 x`. -/
theorem chainComp_one {α : Type*} (blocks : Fin 1 → α → α) (x : α) :
    chainComp blocks x = blocks 0 x := rfl
@[simp] theorem chainComp_append {α : Type*} {m₁ m₂ : ℕ}
    (blocks₁ : Fin m₁ → α → α) (blocks₂ : Fin m₂ → α → α) (x : α) :
    chainComp (Fin.append blocks₁ blocks₂) x = chainComp blocks₂ (chainComp blocks₁ x) := by
  induction m₂ with
  | zero =>
    rw [show Fin.append blocks₁ blocks₂ = blocks₁ from funext fun ⟨v, hv⟩ ↦
      Fin.append_left blocks₁ blocks₂ ⟨v, hv⟩]; rfl
  | succ m₂ ih =>
    let app : Fin ((m₁ + m₂) + 1) → α → α := @Fin.append m₁ (m₂ + 1) (α → α) blocks₁ blocks₂
    have hlast : app (Fin.last (m₁ + m₂)) = blocks₂ (Fin.last m₂) :=
      (congrArg app (Fin.ext (by simp))).trans (Fin.append_right blocks₁ blocks₂ (Fin.last m₂))
    have hinit : Fin.init app = Fin.append blocks₁ (Fin.init blocks₂) := funext fun k ↦
      Fin.addCases (fun i ↦ ((congrArg app (Fin.ext (by simp))).trans
          (Fin.append_left blocks₁ blocks₂ i)).trans
          (Fin.append_left blocks₁ (Fin.init blocks₂) i).symm)
        (fun j ↦ ((congrArg app (Fin.ext (by simp))).trans
          (Fin.append_right blocks₁ blocks₂ j.castSucc)).trans
          (Fin.append_right blocks₁ (Fin.init blocks₂) j).symm) k
    change app (Fin.last (m₁ + m₂)) (chainComp (Fin.init app) x) = _
    rw [hlast, hinit, ih, chainComp_succ]
private lemma snd_chainComp_of_forall_snd {β γ : Type*} {m : ℕ}
    (blocks : Fin m → β × γ → β × γ) (h : ∀ i, ∀ x, (blocks i x).2 = x.2) (x : β × γ) :
    (chainComp blocks x).2 = x.2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chainComp_succ, h (Fin.last m)]; exact ih _ (fun i y ↦ h i.castSucc y)
@[simp] theorem snd_chainComp_augLde {n l m : ℕ}
    (T U : Fin m → ConfigSpace n × ConfigSpace l → ℝ)
    (f : Fin m → PhaseSpace n × ConfigSpace l → ConfigSpace n)
    (x : PhaseSpace n × ConfigSpace l) :
    (chainComp (fun i ↦ augLdeMap (T i) (U i) (f i)) x).2 = x.2 :=
  snd_chainComp_of_forall_snd (fun i ↦ augLdeMap (T i) (U i) (f i)) (fun _ _ ↦ rfl) x
private lemma scaledSqSum_eq_zero_iff {n d : ℕ} [NeZero n] [NeZero d] {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : E ≃L[ℝ] W) (u v : Fin d → E) :
    (1 / (2 * (n : ℝ) * (d : ℝ))) * ∑ i : Fin d, ‖e (v i - u i)‖ ^ 2 = 0 ↔
      ∀ i : Fin d, u i = v i := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hcoef : (1 / (2 * (n : ℝ) * (d : ℝ))) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hcoef, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  exact (sub_eq_zero.mp (e.map_eq_zero_iff.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))))).symm
/-- Mean squared training loss for a GFHNN candidate flow map `Φ`. -/
noncomputable def gfhnnLoss {n d : ℕ}
    (zA zB : Fin d → PhaseSpace n) (Φ : PhaseSpace n → PhaseSpace n) : ℝ :=
  (1 / (2 * (n : ℝ) * (d : ℝ))) * ∑ i : Fin d, ‖phaseToConfigEquiv n (zB i - Φ (zA i))‖ ^ 2
/-- Mean squared training loss for a PGFHNN candidate augmented flow map `Ψ`. -/
noncomputable def pgfhnnLoss {n l d : ℕ}
    (zA zB : Fin d → PhaseSpace n) (μ : Fin d → ConfigSpace l)
    (Ψ : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l) : ℝ :=
  (1 / (2 * (n : ℝ) * (d : ℝ))) *
    ∑ i : Fin d, ‖phaseParamToConfigEquiv n l ((zB i, μ i) - Ψ (zA i, μ i))‖ ^ 2
section LossApi
variable {n l d : ℕ} (zA zB : Fin d → PhaseSpace n)
  (μ : Fin d → ConfigSpace l) (Φ : PhaseSpace n → PhaseSpace n)
  (Ψ : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l)
theorem gfhnnLoss_def : gfhnnLoss zA zB Φ = (1 / (2 * (n : ℝ) * (d : ℝ))) *
    ∑ i : Fin d, ‖phaseToConfigEquiv n (zB i - Φ (zA i))‖ ^ 2 := rfl
/-- `gfhnnLoss` is always nonnegative. -/
theorem gfhnnLoss_nonneg : 0 ≤ gfhnnLoss zA zB Φ := by
  rw [gfhnnLoss_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- `gfhnnLoss` vanishes if and only if `Φ` interpolates every sample `Φ (zA i) = zB i`. -/
theorem gfhnnLoss_eq_zero_iff [NeZero n] [NeZero d] :
    gfhnnLoss zA zB Φ = 0 ↔ ∀ i : Fin d, Φ (zA i) = zB i :=
  scaledSqSum_eq_zero_iff (n := n) (phaseToConfigEquiv n) (fun i ↦ Φ (zA i)) zB
theorem pgfhnnLoss_def : pgfhnnLoss zA zB μ Ψ = (1 / (2 * (n : ℝ) * (d : ℝ))) *
    ∑ i : Fin d, ‖phaseParamToConfigEquiv n l ((zB i, μ i) - Ψ (zA i, μ i))‖ ^ 2 := rfl
/-- `pgfhnnLoss` is always nonnegative. -/
theorem pgfhnnLoss_nonneg : 0 ≤ pgfhnnLoss zA zB μ Ψ := by
  rw [pgfhnnLoss_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- `pgfhnnLoss` vanishes iff `Ψ` interpolates every sample `Ψ (zA i, μ i) = (zB i, μ i)`. -/
theorem pgfhnnLoss_eq_zero_iff [NeZero n] [NeZero d] :
    pgfhnnLoss zA zB μ Ψ = 0 ↔ ∀ i : Fin d, Ψ (zA i, μ i) = (zB i, μ i) :=
  scaledSqSum_eq_zero_iff (n := n) (phaseParamToConfigEquiv n l) (fun i ↦ Ψ (zA i, μ i))
    (fun i ↦ (zB i, μ i))
end LossApi
end NeuralArchitectures
end Papers.arxiv_2608_19688
end
end
