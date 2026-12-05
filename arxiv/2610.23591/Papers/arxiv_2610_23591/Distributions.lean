module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.TorusCalculus
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Vector Distributions and Distributional Fourier Embedding on the Torus

This module formalizes smooth periodic vector test fields $C^\infty(\mathbb{T}^d; \mathbb{R}^d)$,
coordinatewise $C^N$ derivative bounds, the periodic vector distribution space
$\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ equipped with its weak-$*$ topology and Borel
$\sigma$-algebra, distributional Fourier coefficients $\hat{T}(n) \in \mathbb{C}^d$, the Borel
measurable embedding of $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ into $(\mathbb{Z}^d \to
\mathbb{C}^d)$, and divergence-free periodic vector distributions from Section 1.2 and Section
5.2 of
Niko Nikov and Leonardo Tolomeo, *"Gaussian measures under the Navier-Stokes and heat flows are
mutually singular"*, `arXiv:2610.23591`.

## Main declarations

* `smoothVecSubmodule`, `SmoothVec`, `VecDerivBound`: real submodule of smooth periodic vector test
  fields $C^\infty(\mathbb{T}^d; \mathbb{R}^d)$, trigonometric test modes, and coordinatewise $C^N$
  derivative bounds.
* `PeriodicVecDist`, `PeriodicVecDist.ofSmooth`, `PeriodicVecDist.ofTemperedModes`: periodic vector
  distributions $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ with weak-$*$ topology and Borel
  $\sigma$-algebra, regular distributions of smooth vector fields, and synthesis from polynomially
  bounded Fourier mode sequences.
* `distFourierCoeff`, `measurableEmbedding_distFourierCoeff`,
  `measurable_into_periodicVecDist_iff`: distributional Fourier transform $T \mapsto \hat{T}$, its
  Borel measurable embedding into mode space, and modewise characterization of Borel measurability.
* `IsDivFreeDist`, `isDivFreeDist_iff_fourier`, `measurableSet_isDivFreeDist`: divergence-free
  periodic vector distributions, their Fourier-orthogonality characterization $\hat{T}(n) \cdot n =
  0$, and Borel measurability of the divergence-free locus.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 1.2 (`\label{subsec:notation}`, lines 250–303) and Section 5.2 (`\label{subsec:pf
  pf}`, lines 1206–1208).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped Real InnerProductSpace ComplexConjugate Topology ENNReal ContDiff

private theorem norm_euclidean_le_sum {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (v : EuclideanSpace 𝕜 ι) : ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  have hsq : ∀ s : Finset ι, ∑ i ∈ s, ‖v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      have h1 : 0 ≤ ‖v a‖ := norm_nonneg _
      have h2 : 0 ≤ ∑ i ∈ s, ‖v i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      nlinarith
  exact hsq Finset.univ

/-! ### 1. Smooth Test Fields & Periodic Vector Distributions $\mathscr{D}'(\mathbb{T}^d)$ -/

/-- Real submodule $C^\infty(\mathbb{T}^d; \mathbb{R}^d)$ of smooth periodic vector fields. -/
def smoothVecSubmodule (d : ℕ) : Submodule ℝ (Torus d → Vec d) where
  carrier := { φ | IsSmoothVec φ }
  zero_mem' := isSmoothVec_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_smoothVecSubmodule {d : ℕ} {φ : Torus d → Vec d} :
    φ ∈ smoothVecSubmodule d ↔ IsSmoothVec φ := by rfl

/-- Space $C^\infty(\mathbb{T}^d; \mathbb{R}^d)$ of smooth periodic vector test fields. -/
abbrev SmoothVec (d : ℕ) : Type := smoothVecSubmodule d

/-- Underlying vector field of an element of `SmoothVec d` is smooth. -/
theorem SmoothVec.isSmooth {d : ℕ} (φ : SmoothVec d) : IsSmoothVec φ.1 := φ.2

/-- Smooth cosine test vector mode $\mathrm{Re}(\mathrm{e}^{-\mathrm{i} n \cdot x}) e_i$. -/
def SmoothVec.cosMode {d : ℕ} (n : Fin d → ℤ) (i : Fin d) : SmoothVec d :=
  ⟨fun z ↦ (mFourier (-n) z).re • EuclideanSpace.single i (1 : ℝ), by
    rw [mem_smoothVecSubmodule, isSmoothVec_def]
    intro j
    have heq : (fun z : Torus d ↦ ((mFourier (-n) z).re • EuclideanSpace.single i (1 : ℝ)) j) =
        if j = i then fun z ↦ (mFourier (-n) z).re else 0 := by
      funext z; by_cases hji : j = i <;> simp [hji]
    rw [heq]
    split_ifs
    · exact isSmoothScalar_mFourier_re (-n)
    · exact isSmoothScalar_zero⟩

/-- Smooth sine test vector mode $\mathrm{Im}(\mathrm{e}^{-\mathrm{i} n \cdot x}) e_i$. -/
def SmoothVec.sinMode {d : ℕ} (n : Fin d → ℤ) (i : Fin d) : SmoothVec d :=
  ⟨fun z ↦ (mFourier (-n) z).im • EuclideanSpace.single i (1 : ℝ), by
    rw [mem_smoothVecSubmodule, isSmoothVec_def]
    intro j
    have heq : (fun z : Torus d ↦ ((mFourier (-n) z).im • EuclideanSpace.single i (1 : ℝ)) j) =
        if j = i then fun z ↦ (mFourier (-n) z).im else 0 := by
      funext z; by_cases hji : j = i <;> simp [hji]
    rw [heq]
    split_ifs
    · exact isSmoothScalar_mFourier_im (-n)
    · exact isSmoothScalar_zero⟩

@[simp]
theorem SmoothVec.cosMode_val {d : ℕ} (n : Fin d → ℤ) (i : Fin d) (z : Torus d) :
    (SmoothVec.cosMode n i).1 z = (mFourier (-n) z).re • EuclideanSpace.single i (1 : ℝ) := by rfl

@[simp]
theorem SmoothVec.sinMode_val {d : ℕ} (n : Fin d → ℤ) (i : Fin d) (z : Torus d) :
    (SmoothVec.sinMode n i).1 z = (mFourier (-n) z).im • EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Coordinatewise $C^N$ derivative bound on a periodic vector field. -/
def VecDerivBound {d : ℕ} (N : ℕ) (M : ℝ) (φ : Torus d → Vec d) : Prop :=
  ∀ i : Fin d, TauCeti.UnitAddTorus.DerivBound N M (fun z ↦ (φ z i : ℂ))

/-- Unfolding characterization of `VecDerivBound`. -/
theorem vecDerivBound_def {d : ℕ} (N : ℕ) (M : ℝ) (φ : Torus d → Vec d) :
    VecDerivBound N M φ ↔
      ∀ i : Fin d, TauCeti.UnitAddTorus.DerivBound N M (fun z ↦ (φ z i : ℂ)) := by rfl

/-- Monotonicity of `VecDerivBound` in the bound constant $M$. -/
theorem VecDerivBound.mono {d : ℕ} {N : ℕ} {M M' : ℝ} {φ : Torus d → Vec d}
    (h : VecDerivBound N M φ) (hM : M ≤ M') : VecDerivBound N M' φ :=
  fun i ↦ (h i).mono hM

/-- Monotonicity of `VecDerivBound` in the differentiation order $N$. -/
theorem VecDerivBound.of_le {d : ℕ} {N N' : ℕ} {M : ℝ} {φ : Torus d → Vec d}
    (h : VecDerivBound N M φ) (hN : N' ≤ N) : VecDerivBound N' M φ :=
  fun i ↦ (h i).of_le hN

@[simp]
theorem vecDerivBound_zero {d : ℕ} (N : ℕ) : VecDerivBound N 0 (0 : Torus d → Vec d) :=
  fun _ ↦ TauCeti.UnitAddTorus.derivBound_zero N

private theorem derivBound_re_of_smooth {d : ℕ} {N : ℕ} {M : ℝ} {f : Torus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d))
    (h : TauCeti.UnitAddTorus.DerivBound N M f) :
    TauCeti.UnitAddTorus.DerivBound N M (fun z ↦ ((f z).re : ℂ)) := by
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [L] using Complex.abs_re_le_norm z
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj x
  have hcd : ContDiffAt ℝ j (fun y : Fin d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) x :=
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.mp hf).of_le (mod_cast le_top)).contDiffAt
  have heq : (fun y : Fin d → ℝ ↦ (((f fun i ↦ (y i : UnitAddCircle)).re : ℝ) : ℂ)) =
      L ∘ (fun y : Fin d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) := rfl
  rw [heq, L.iteratedFDeriv_comp_left hcd le_rfl]
  calc ‖L.compContinuousMultilinearMap _‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (fun y : Fin d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) x‖ :=
        L.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * M := mul_le_mul hL (h.norm_iteratedFDeriv_le hj x) (norm_nonneg _) zero_le_one
    _ = M := one_mul M

private theorem derivBound_im_of_smooth {d : ℕ} {N : ℕ} {M : ℝ} {f : Torus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d))
    (h : TauCeti.UnitAddTorus.DerivBound N M f) :
    TauCeti.UnitAddTorus.DerivBound N M (fun z ↦ ((f z).im : ℂ)) := by
  have hmul : (-I) • f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
    Submodule.smul_mem _ (-I) hf
  have hdb : TauCeti.UnitAddTorus.DerivBound N M ((-I) • f) := by
    simpa using TauCeti.UnitAddTorus.DerivBound.const_smul
      ((TauCeti.UnitAddTorus.mem_smoothFunctions.mp hf).of_le (mod_cast le_top)) h (-I)
  have heq : (fun z : Torus d ↦ ((f z).im : ℂ)) = fun z ↦ ((((-I) • f) z).re : ℂ) := by
    funext z; simp
  rw [heq]
  exact derivBound_re_of_smooth hmul hdb

private theorem vecDerivBound_cosMode {d : ℕ} (n : Fin d → ℤ) (i : Fin d) (N : ℕ) :
    VecDerivBound N ((1 + 2 * Real.pi * d * ‖n‖) ^ N) (SmoothVec.cosMode n i).1 := by
  intro j
  have hM : 0 ≤ (1 + 2 * Real.pi * d * ‖n‖) ^ N := by positivity
  by_cases hji : j = i
  · subst hji
    have heq : (fun z : Torus d ↦ (((SmoothVec.cosMode n j).1 z j : ℝ) : ℂ)) =
        fun z ↦ ((mFourier (-n) z).re : ℂ) := by
      funext z; simp
    rw [heq]
    have hdb := TauCeti.UnitAddTorus.derivBound_mFourier (-n) N
    simp only [Fintype.card_fin, norm_neg] at hdb
    exact derivBound_re_of_smooth (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions (-n)) hdb
  · have heq : (fun z : Torus d ↦ (((SmoothVec.cosMode n i).1 z j : ℝ) : ℂ)) = 0 := by
      funext z; simp [hji]
    rw [heq]
    exact (TauCeti.UnitAddTorus.derivBound_zero N).mono hM

private theorem vecDerivBound_sinMode {d : ℕ} (n : Fin d → ℤ) (i : Fin d) (N : ℕ) :
    VecDerivBound N ((1 + 2 * Real.pi * d * ‖n‖) ^ N) (SmoothVec.sinMode n i).1 := by
  intro j
  have hM : 0 ≤ (1 + 2 * Real.pi * d * ‖n‖) ^ N := by positivity
  by_cases hji : j = i
  · subst hji
    have heq : (fun z : Torus d ↦ (((SmoothVec.sinMode n j).1 z j : ℝ) : ℂ)) =
        fun z ↦ ((mFourier (-n) z).im : ℂ) := by
      funext z; simp
    rw [heq]
    have hdb := TauCeti.UnitAddTorus.derivBound_mFourier (-n) N
    simp only [Fintype.card_fin, norm_neg] at hdb
    exact derivBound_im_of_smooth (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions (-n)) hdb
  · have heq : (fun z : Torus d ↦ (((SmoothVec.sinMode n i).1 z j : ℝ) : ℂ)) = 0 := by
      funext z; simp [hji]
    rw [heq]
    exact (TauCeti.UnitAddTorus.derivBound_zero N).mono hM

/-- Periodic vector distributions $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$, realized as genuine
continuous $\mathbb{R}$-linear functionals on `SmoothVec d` bounded with respect to some finite
$C^N$ seminorm. -/
@[ext]
structure PeriodicVecDist (d : ℕ) where
  /-- Underlying $\mathbb{R}$-linear functional on smooth periodic vector fields. -/
  toLinearMap : SmoothVec d →ₗ[ℝ] ℝ
  /-- Continuity with respect to a finite-order $C^N$ seminorm. -/
  bound : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (φ : SmoothVec d) (M : ℝ), VecDerivBound N M φ.1 → |toLinearMap φ| ≤ C * M

namespace PeriodicVecDist

/-- Coercion of a periodic vector distribution to its testing functional on `SmoothVec d`. -/
instance instFunLike {d : ℕ} : FunLike (PeriodicVecDist d) (SmoothVec d) ℝ where
  coe T := T.toLinearMap
  coe_injective := fun _ _ h ↦ PeriodicVecDist.ext (LinearMap.ext (congrFun h))

/-- `PeriodicVecDist d` forms an $\mathbb{R}$-linear map class on `SmoothVec d`. -/
instance instLinearMapClass {d : ℕ} : LinearMapClass (PeriodicVecDist d) ℝ (SmoothVec d) ℝ where
  map_add T := T.toLinearMap.map_add
  map_smulₛₗ T := T.toLinearMap.map_smul

@[simp]
theorem toLinearMap_apply {d : ℕ} (T : PeriodicVecDist d) (φ : SmoothVec d) :
    T.toLinearMap φ = T φ := by rfl

private theorem bound_of_subsingleton {d : ℕ} (hd : d = 0) (L : SmoothVec d →ₗ[ℝ] ℝ) :
    L = 0 ∧ (∀ (φ : SmoothVec d) (M : ℝ), VecDerivBound 0 M φ.1 → |L φ| ≤ 0 * M) := by
  subst hd
  have hsub : ∀ φ : SmoothVec 0, φ = 0 := fun φ ↦ by
    apply Subtype.ext; funext z; ext i; exact Fin.elim0 i
  refine ⟨LinearMap.ext fun φ ↦ by rw [hsub φ, map_zero, LinearMap.zero_apply], fun φ M _ ↦ ?_⟩
  rw [hsub φ, map_zero, abs_zero, zero_mul]

/-- Strengthened seminorm bound with a natural-number constant $C \in \mathbb{N}$. -/
theorem exists_nat_bound {d : ℕ} (T : PeriodicVecDist d) :
    ∃ (N C : ℕ), ∀ (φ : SmoothVec d) (M : ℝ), VecDerivBound N M φ.1 → |T φ| ≤ (C : ℝ) * M := by
  by_cases hd : d = 0
  · exact ⟨0, 0, by simpa using (bound_of_subsingleton hd T.toLinearMap).2⟩
  · have hd' : 0 < d := Nat.pos_of_ne_zero hd
    obtain ⟨N, C, _, hT⟩ := T.bound
    refine ⟨N, ⌈C⌉₊, fun φ M hM ↦ (hT φ M hM).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (hM ⟨0, hd'⟩).nonneg

/-- Zero periodic vector distribution. -/
instance instZero {d : ℕ} : Zero (PeriodicVecDist d) where
  zero := ⟨0, 0, 0, le_rfl, fun _ _ _ ↦ by simp⟩

/-- Pointwise sum of periodic vector distributions. -/
instance instAdd {d : ℕ} : Add (PeriodicVecDist d) where
  add T₁ T₂ := ⟨T₁.toLinearMap + T₂.toLinearMap, by
    by_cases hd : d = 0
    · exact ⟨0, 0, le_rfl, (bound_of_subsingleton hd _).2⟩
    · obtain ⟨N₁, C₁, hC₁, h₁⟩ := T₁.bound
      obtain ⟨N₂, C₂, hC₂, h₂⟩ := T₂.bound
      refine ⟨max N₁ N₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun φ M hM ↦ ?_⟩
      calc |T₁ φ + T₂ φ| ≤ |T₁ φ| + |T₂ φ| := abs_add_le _ _
        _ ≤ C₁ * M + C₂ * M := add_le_add
          (h₁ φ M (hM.of_le (le_max_left _ _))) (h₂ φ M (hM.of_le (le_max_right _ _)))
        _ = (C₁ + C₂) * M := by ring⟩

/-- Pointwise negation of a periodic vector distribution. -/
instance instNeg {d : ℕ} : Neg (PeriodicVecDist d) where
  neg T := ⟨-T.toLinearMap, by
    obtain ⟨N, C, hC, hT⟩ := T.bound
    exact ⟨N, C, hC, fun φ M hM ↦ by simpa using hT φ M hM⟩⟩

/-- Real scalar multiplication on periodic vector distributions. -/
instance instSMulReal {d : ℕ} : SMul ℝ (PeriodicVecDist d) where
  smul r T := ⟨r • T.toLinearMap, by
    obtain ⟨N, C, hC, hT⟩ := T.bound
    refine ⟨N, |r| * C, mul_nonneg (abs_nonneg r) hC, fun φ M hM ↦ ?_⟩
    simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_left (hT φ M hM) (abs_nonneg r)⟩

@[simp] theorem zero_apply {d : ℕ} (φ : SmoothVec d) : (0 : PeriodicVecDist d) φ = 0 := by rfl
@[simp] theorem add_apply {d : ℕ} (T₁ T₂ : PeriodicVecDist d) (φ : SmoothVec d) :
    (T₁ + T₂) φ = T₁ φ + T₂ φ := by rfl
@[simp] theorem neg_apply {d : ℕ} (T : PeriodicVecDist d) (φ : SmoothVec d) :
    (-T) φ = -T φ := by rfl
@[simp] theorem smul_apply {d : ℕ} (r : ℝ) (T : PeriodicVecDist d) (φ : SmoothVec d) :
    (r • T) φ = r * T φ := by rfl

/-- Pointwise additive group structure on periodic vector distributions. -/
instance instAddCommGroup {d : ℕ} : AddCommGroup (PeriodicVecDist d) where
  add_assoc _ _ _ := PeriodicVecDist.ext (LinearMap.ext fun _ ↦ add_assoc _ _ _)
  zero_add _ := PeriodicVecDist.ext (LinearMap.ext fun _ ↦ zero_add _)
  add_zero _ := PeriodicVecDist.ext (LinearMap.ext fun _ ↦ add_zero _)
  neg_add_cancel _ := PeriodicVecDist.ext (LinearMap.ext fun _ ↦ neg_add_cancel _)
  add_comm _ _ := PeriodicVecDist.ext (LinearMap.ext fun _ ↦ add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sub_apply {d : ℕ} (T₁ T₂ : PeriodicVecDist d) (φ : SmoothVec d) :
    (T₁ - T₂) φ = T₁ φ - T₂ φ := by
  rw [sub_eq_add_neg, add_apply, neg_apply, ← sub_eq_add_neg]

/-- Pointwise $\mathbb{R}$-module structure on periodic vector distributions. -/
instance instModuleReal {d : ℕ} : Module ℝ (PeriodicVecDist d) where
  one_smul _ := PeriodicVecDist.ext (LinearMap.ext fun _ ↦ one_mul _)
  mul_smul _ _ _ := PeriodicVecDist.ext (LinearMap.ext fun _ ↦ mul_assoc _ _ _)
  smul_zero _ := PeriodicVecDist.ext (LinearMap.ext fun _ ↦ mul_zero _)
  smul_add _ _ _ := PeriodicVecDist.ext (LinearMap.ext fun _ ↦ mul_add _ _ _)
  add_smul _ _ _ := PeriodicVecDist.ext (LinearMap.ext fun _ ↦ add_mul _ _ _)
  zero_smul _ := PeriodicVecDist.ext (LinearMap.ext fun _ ↦ zero_mul _)

/-- Weak-$*$ topology on $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ induced by testing against all
smooth periodic vector fields. -/
instance instTopologicalSpace {d : ℕ} : TopologicalSpace (PeriodicVecDist d) :=
  TopologicalSpace.induced
    (fun (T : PeriodicVecDist d) (φ : SmoothVec d) ↦ T φ) Pi.topologicalSpace

/-- Evaluation at any fixed smooth periodic vector field is weak-$*$ continuous. -/
theorem continuous_eval {d : ℕ} (φ : SmoothVec d) :
    Continuous (fun T : PeriodicVecDist d ↦ T φ) :=
  (continuous_apply φ).comp continuous_induced_dom

/-- The weak-$*$ topology on $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ is Hausdorff. -/
instance instT2Space {d : ℕ} : T2Space (PeriodicVecDist d) :=
  T2Space.of_injective_continuous DFunLike.coe_injective continuous_induced_dom

/-- Borel $\sigma$-algebra on $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ generated by the
weak-$*$ topology. -/
instance instMeasurableSpace {d : ℕ} : MeasurableSpace (PeriodicVecDist d) :=
  borel (PeriodicVecDist d)

/-- `PeriodicVecDist d` is a Borel space with respect to its weak-$*$ topology. -/
instance instBorelSpace {d : ℕ} : BorelSpace (PeriodicVecDist d) := ⟨rfl⟩

/-- Regular periodic vector distribution associated with a smooth periodic vector field
$f \in C^\infty(\mathbb{T}^d; \mathbb{R}^d)$ via $\langle f, \varphi \rangle =
\int_{\mathbb{T}^d} \langle f(z), \varphi(z) \rangle_{\mathbb{R}} \,\mathrm{d}z$. -/
def ofSmooth {d : ℕ} (f : Torus d → Vec d) (hf : IsSmoothVec f) : PeriodicVecDist d where
  toLinearMap :=
    { toFun := fun φ ↦ ∫ z : Torus d, ⟪f z, φ.1 z⟫_ℝ
      map_add' := fun φ ψ ↦ by
        have h1 : Integrable (fun z ↦ ⟪f z, φ.1 z⟫_ℝ) :=
          (hf.continuous.inner φ.isSmooth.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h2 : Integrable (fun z ↦ ⟪f z, ψ.1 z⟫_ℝ) :=
          (hf.continuous.inner ψ.isSmooth.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simpa [inner_add_right] using integral_add h1 h2
      map_smul' := fun r φ ↦ by
        simp [inner_smul_right, integral_const_mul] }
  bound := by
    by_cases hd : d = 0
    · exact ⟨0, 0, le_rfl, (bound_of_subsingleton hd _).2⟩
    · obtain ⟨C₀, hC₀⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
        hf.continuous.continuousOn
      refine ⟨0, max C₀ 0 * d, by positivity, fun φ M hM ↦ ?_⟩
      have hpt : ∀ z : Torus d, ‖⟪f z, φ.1 z⟫_ℝ‖ ≤ (max C₀ 0 * d) * M := by
        intro z
        choose x hx using fun j : Fin d ↦ QuotientAddGroup.mk_surjective (z j)
        have hz : z = fun j ↦ (x j : UnitAddCircle) := funext fun j ↦ (hx j).symm
        have hφz : ‖φ.1 z‖ ≤ d * M := by
          calc ‖φ.1 z‖ ≤ ∑ i : Fin d, ‖φ.1 z i‖ := norm_euclidean_le_sum (φ.1 z)
            _ ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ ↦ by
                have hi := (hM i).norm_iteratedFDeriv_le (Nat.zero_le 0) x
                simpa [norm_iteratedFDeriv_zero, ← hz] using hi
            _ = d * M := by simp
        have hfz : ‖f z‖ ≤ max C₀ 0 := (hC₀ z (Set.mem_univ z)).trans (le_max_left _ _)
        calc ‖⟪f z, φ.1 z⟫_ℝ‖ ≤ ‖f z‖ * ‖φ.1 z‖ := norm_inner_le_norm (f z) (φ.1 z)
          _ ≤ max C₀ 0 * (d * M) := mul_le_mul hfz hφz (norm_nonneg _) (le_max_right _ _)
          _ = (max C₀ 0 * d) * M := by ring
      rw [← Real.norm_eq_abs]
      calc ‖∫ z : Torus d, ⟪f z, φ.1 z⟫_ℝ‖
          ≤ ∫ z : Torus d, ‖⟪f z, φ.1 z⟫_ℝ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _z : Torus d, (max C₀ 0 * d) * M := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Eventually.of_forall hpt)
        _ = (max C₀ 0 * d) * M := by simp

@[simp]
theorem ofSmooth_apply {d : ℕ} (f : Torus d → Vec d) (hf : IsSmoothVec f) (φ : SmoothVec d) :
    ofSmooth f hf φ = ∫ z : Torus d, ⟪f z, φ.1 z⟫_ℝ := by rfl

end PeriodicVecDist

/-! ### 2. Distributional Fourier Coefficients & Borel Measurable Embedding -/

/-- Distributional Fourier coefficient $\hat{T}(n) \in \mathbb{C}^d$ of a periodic vector
distribution $T \in \mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$, defined coordinatewise by testing
against $\mathrm{Re}(\mathrm{e}^{-\mathrm{i} n \cdot x}) e_i$ and
$\mathrm{Im}(\mathrm{e}^{-\mathrm{i} n \cdot x}) e_i$. -/
def distFourierCoeff {d : ℕ} (T : PeriodicVecDist d) (n : Fin d → ℤ) : CVec d :=
  WithLp.toLp 2 fun i ↦ (T (SmoothVec.cosMode n i) : ℂ) + I * (T (SmoothVec.sinMode n i) : ℂ)

/-- Unfolding definition of `distFourierCoeff`. -/
theorem distFourierCoeff_def {d : ℕ} (T : PeriodicVecDist d) (n : Fin d → ℤ) :
    distFourierCoeff T n =
      WithLp.toLp 2 fun i ↦
        (T (SmoothVec.cosMode n i) : ℂ) + I * (T (SmoothVec.sinMode n i) : ℂ) := by rfl

@[simp]
theorem distFourierCoeff_apply {d : ℕ} (T : PeriodicVecDist d) (n : Fin d → ℤ) (i : Fin d) :
    distFourierCoeff T n i =
      (T (SmoothVec.cosMode n i) : ℂ) + I * (T (SmoothVec.sinMode n i) : ℂ) := by rfl

/-- Real part of the $i$-th coordinate of $\hat{T}(n)$ equals $T$ tested on `cosMode n i`. -/
theorem distFourierCoeff_re {d : ℕ} (T : PeriodicVecDist d) (n : Fin d → ℤ) (i : Fin d) :
    (distFourierCoeff T n i).re = T (SmoothVec.cosMode n i) := by
  simp

/-- Imaginary part of the $i$-th coordinate of $\hat{T}(n)$ equals $T$ tested on `sinMode n i`. -/
theorem distFourierCoeff_im {d : ℕ} (T : PeriodicVecDist d) (n : Fin d → ℤ) (i : Fin d) :
    (distFourierCoeff T n i).im = T (SmoothVec.sinMode n i) := by
  simp

@[simp]
theorem distFourierCoeff_zero_dist {d : ℕ} (n : Fin d → ℤ) :
    distFourierCoeff (0 : PeriodicVecDist d) n = 0 := by
  ext i; simp [distFourierCoeff]

/-- Distributional Fourier coefficients preserve addition. -/
theorem distFourierCoeff_add {d : ℕ} (T₁ T₂ : PeriodicVecDist d) (n : Fin d → ℤ) :
    distFourierCoeff (T₁ + T₂) n = distFourierCoeff T₁ n + distFourierCoeff T₂ n := by
  ext i; simp only [distFourierCoeff_apply, PeriodicVecDist.add_apply, PiLp.add_apply,
    Complex.ofReal_add]; ring

/-- Distributional Fourier coefficients preserve negation. -/
theorem distFourierCoeff_neg {d : ℕ} (T : PeriodicVecDist d) (n : Fin d → ℤ) :
    distFourierCoeff (-T) n = -distFourierCoeff T n := by
  ext i; simp only [distFourierCoeff_apply, PeriodicVecDist.neg_apply, PiLp.neg_apply,
    Complex.ofReal_neg]; ring

/-- Distributional Fourier coefficients preserve subtraction. -/
theorem distFourierCoeff_sub {d : ℕ} (T₁ T₂ : PeriodicVecDist d) (n : Fin d → ℤ) :
    distFourierCoeff (T₁ - T₂) n = distFourierCoeff T₁ n - distFourierCoeff T₂ n := by
  ext i; simp only [distFourierCoeff_apply, PeriodicVecDist.sub_apply, PiLp.sub_apply,
    Complex.ofReal_sub]; ring

/-- Distributional Fourier coefficients commute with real scalar multiplication. -/
theorem distFourierCoeff_smul {d : ℕ} (r : ℝ) (T : PeriodicVecDist d) (n : Fin d → ℤ) :
    distFourierCoeff (r • T) n = r • distFourierCoeff T n := by
  ext i; simp only [distFourierCoeff_apply, PeriodicVecDist.smul_apply, PiLp.smul_apply,
    Complex.real_smul, Complex.ofReal_mul]; ring

/-- Reality symmetry $\overline{\hat{T}(n)} = \hat{T}(-n)$ of distributional Fourier coefficients of
any real periodic vector distribution. -/
theorem cvecConj_distFourierCoeff {d : ℕ} (T : PeriodicVecDist d) (n : Fin d → ℤ) :
    cvecConj (distFourierCoeff T n) = distFourierCoeff T (-n) := by
  have hcos : ∀ i : Fin d, SmoothVec.cosMode (-n) i = SmoothVec.cosMode n i := fun i ↦ by
    apply Subtype.ext; funext z; simp [SmoothVec.cosMode, UnitAddTorus.mFourier_neg]
  have hsin : ∀ i : Fin d, SmoothVec.sinMode (-n) i = -SmoothVec.sinMode n i := fun i ↦ by
    apply Subtype.ext; funext z; ext j
    simp [SmoothVec.sinMode, UnitAddTorus.mFourier_neg]
  ext i
  simp [distFourierCoeff, hcos i, hsin i, map_neg]

@[simp]
theorem distFourierCoeff_ofSmooth {d : ℕ} (f : Torus d → Vec d) (hf : IsSmoothVec f)
    (n : Fin d → ℤ) :
    distFourierCoeff (PeriodicVecDist.ofSmooth f hf) n = vecFourierCoeff f n := by
  ext i
  have hfi : IsSmoothScalar (fun z ↦ f z i) := (isSmoothVec_def _).mp hf i
  have hint : Integrable (fun z : Torus d ↦ mFourier (-n) z • (f z i : ℂ)) :=
    ((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions (-n))).mul
      (Complex.continuous_ofReal.comp hfi.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcos : (PeriodicVecDist.ofSmooth f hf) (SmoothVec.cosMode n i) =
      (vecFourierCoeff f n i).re := by
    have hfun : (fun z : Torus d ↦ ⟪f z, (SmoothVec.cosMode n i).1 z⟫_ℝ) =
        fun z ↦ (mFourier (-n) z • (f z i : ℂ)).re := by
      funext z; simp [PiLp.inner_apply, mul_comm]
    rw [PeriodicVecDist.ofSmooth_apply, hfun, vecFourierCoeff_apply,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simpa using Complex.reCLM.integral_comp_comm hint
  have hsin : (PeriodicVecDist.ofSmooth f hf) (SmoothVec.sinMode n i) =
      (vecFourierCoeff f n i).im := by
    have hfun : (fun z : Torus d ↦ ⟪f z, (SmoothVec.sinMode n i).1 z⟫_ℝ) =
        fun z ↦ (mFourier (-n) z • (f z i : ℂ)).im := by
      funext z; simp [PiLp.inner_apply, mul_comm]
    rw [PeriodicVecDist.ofSmooth_apply, hfun, vecFourierCoeff_apply,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simpa using Complex.imCLM.integral_comp_comm hint
  apply Complex.ext
  · simpa using hcos
  · simpa using hsin

/-- Every periodic vector distribution has Fourier coefficients of at most polynomial growth in
$1 + |n|^2$. -/
theorem exists_norm_distFourierCoeff_le {d : ℕ} (T : PeriodicVecDist d) :
    ∃ (N B : ℕ), ∀ n : Fin d → ℤ,
      ‖distFourierCoeff T n‖ ≤ (B : ℝ) * (1 + (freqSq n : ℝ)) ^ N := by
  obtain ⟨N, C, hT⟩ := T.exists_nat_bound
  set K : ℝ := (2 : ℝ) * d * C * (1 + 2 * Real.pi * d) ^ N
  refine ⟨N, ⌈K⌉₊, fun n ↦ ?_⟩
  have hsqrt : ‖n‖ ≤ 1 + (freqSq n : ℝ) := by
    have h1 := norm_pi_le_sqrt_freqSq n
    have h2 : Real.sqrt (freqSq n : ℝ) ≤ 1 + (freqSq n : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (freqSq n)),
        sq_nonneg (Real.sqrt (freqSq n : ℝ) - 1)]
    exact h1.trans h2
  have hpow : (1 + 2 * Real.pi * d * ‖n‖) ^ N ≤
      (1 + 2 * Real.pi * d) ^ N * (1 + (freqSq n : ℝ)) ^ N := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have hpi : 0 ≤ 2 * Real.pi * (d : ℝ) := by positivity
    nlinarith
  have hcoord : ∀ i : Fin d, ‖distFourierCoeff T n i‖ ≤
      (2 : ℝ) * C * (1 + 2 * Real.pi * d) ^ N * (1 + (freqSq n : ℝ)) ^ N := by
    intro i
    have hc := hT (SmoothVec.cosMode n i) _ (vecDerivBound_cosMode n i N)
    have hs := hT (SmoothVec.sinMode n i) _ (vecDerivBound_sinMode n i N)
    have hcs : ‖distFourierCoeff T n i‖ ≤
        |T (SmoothVec.cosMode n i)| + |T (SmoothVec.sinMode n i)| := by
      calc ‖(T (SmoothVec.cosMode n i) : ℂ) + I * (T (SmoothVec.sinMode n i) : ℂ)‖
          ≤ ‖(T (SmoothVec.cosMode n i) : ℂ)‖ + ‖I * (T (SmoothVec.sinMode n i) : ℂ)‖ :=
            norm_add_le _ _
        _ = |T (SmoothVec.cosMode n i)| + |T (SmoothVec.sinMode n i)| := by simp
    calc ‖distFourierCoeff T n i‖
        ≤ |T (SmoothVec.cosMode n i)| + |T (SmoothVec.sinMode n i)| := hcs
      _ ≤ (C : ℝ) * (1 + 2 * Real.pi * d * ‖n‖) ^ N +
            (C : ℝ) * (1 + 2 * Real.pi * d * ‖n‖) ^ N := add_le_add hc hs
      _ = (2 : ℝ) * C * (1 + 2 * Real.pi * d * ‖n‖) ^ N := by ring
      _ ≤ (2 : ℝ) * C * ((1 + 2 * Real.pi * d) ^ N * (1 + (freqSq n : ℝ)) ^ N) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 : ℝ) * C * (1 + 2 * Real.pi * d) ^ N * (1 + (freqSq n : ℝ)) ^ N := by ring
  calc ‖distFourierCoeff T n‖ ≤ ∑ i : Fin d, ‖distFourierCoeff T n i‖ := norm_euclidean_le_sum _
    _ ≤ ∑ _i : Fin d, (2 : ℝ) * C * (1 + 2 * Real.pi * d) ^ N * (1 + (freqSq n : ℝ)) ^ N :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = K * (1 + (freqSq n : ℝ)) ^ N := by simp [K]; ring
    _ ≤ (⌈K⌉₊ : ℝ) * (1 + (freqSq n : ℝ)) ^ N :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil K) (by positivity)

/-- Fourier series expansion of any periodic vector distribution tested against a smooth periodic
vector field: $\langle T, \varphi \rangle = \sum_{n \in \mathbb{Z}^d}
\mathrm{Re}\langle \hat{T}(n), \hat{\varphi}(n) \rangle_{\mathbb{C}}$. -/
theorem PeriodicVecDist.hasSum_fourierCoeff {d : ℕ} (T : PeriodicVecDist d) (φ : SmoothVec d) :
    HasSum (fun n : Fin d → ℤ ↦ (⟪distFourierCoeff T n, vecFourierCoeff φ.1 n⟫_ℂ).re) (T φ) := by
  obtain ⟨N, C, hT⟩ := T.exists_nat_bound
  let modeTerm (n : Fin d → ℤ) : SmoothVec d :=
    ∑ i : Fin d, ((vecFourierCoeff φ.1 n i).re • SmoothVec.cosMode n i +
      (vecFourierCoeff φ.1 n i).im • SmoothVec.sinMode n i)
  have happly : ∀ n : Fin d → ℤ,
      T (modeTerm n) = (⟪distFourierCoeff T n, vecFourierCoeff φ.1 n⟫_ℂ).re := by
    intro n
    simp only [modeTerm, map_sum, map_add, map_smul, smul_eq_mul, PiLp.inner_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.mul_re]
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_nhds]
  intro δ hδ
  have hε : 0 < δ / ((C : ℝ) + 1) := by positivity
  have hev : ∀ᶠ s : Finset (Fin d → ℤ) in atTop,
      VecDerivBound N (δ / ((C : ℝ) + 1)) (φ - ∑ n ∈ s, modeTerm n).1 := by
    simp only [vecDerivBound_def, Filter.eventually_all]
    intro i
    have hφi : (fun z ↦ (φ.1 z i : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
      (isSmoothScalar_def _).mp ((isSmoothVec_def _).mp φ.isSmooth i)
    filter_upwards [TauCeti.UnitAddTorus.eventually_derivBound_sub_sum hφi N hε] with s hs
    have hrem : (fun z : Torus d ↦ (((φ - ∑ n ∈ s, modeTerm n).1 z i : ℝ) : ℂ)) =
        fun z ↦ ((((fun w ↦ (φ.1 w i : ℂ)) -
          ∑ n ∈ s, mFourierCoeff (fun w ↦ (φ.1 w i : ℂ)) n • ⇑(mFourier n)) z).re : ℂ) := by
      funext z
      congr 1
      rw [Submodule.coe_sub, Submodule.coe_sum]
      simp only [Pi.sub_apply, Finset.sum_apply, PiLp.sub_apply, WithLp.ofLp_sum, Complex.sub_re,
        Complex.ofReal_re, Complex.re_sum, Pi.smul_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hcoord : (modeTerm n).1 z i =
          (vecFourierCoeff φ.1 n i).re * (mFourier (-n) z).re +
          (vecFourierCoeff φ.1 n i).im * (mFourier (-n) z).im := by
        simp only [modeTerm]
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Finset.sum_apply,
          WithLp.ofLp_sum, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have hmf : mFourier n z = conj (mFourier (-n) z) := by
        simp [UnitAddTorus.mFourier_neg]
      rw [hcoord, hmf, ← vecFourierCoeff_apply]
      simp [Complex.mul_re]
    rw [hrem]
    have hsm : ((fun w ↦ (φ.1 w i : ℂ)) -
        ∑ n ∈ s, mFourierCoeff (fun w ↦ (φ.1 w i : ℂ)) n • ⇑(mFourier n)) ∈
        TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
      Submodule.sub_mem _ hφi (Submodule.sum_mem _ fun n _ ↦
        Submodule.smul_mem _ _ (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n))
    exact derivBound_re_of_smooth hsm hs
  filter_upwards [hev] with s hs
  have hbound := hT (φ - ∑ n ∈ s, modeTerm n) _ hs
  rw [map_sub, map_sum] at hbound
  simp only [happly] at hbound
  rw [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm]
  calc |T φ - ∑ n ∈ s, (⟪distFourierCoeff T n, vecFourierCoeff φ.1 n⟫_ℂ).re|
      ≤ (C : ℝ) * (δ / ((C : ℝ) + 1)) := hbound
    _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith

/-- Pairing of a periodic vector distribution with a smooth periodic vector field expressed as an
unconditional Fourier series. -/
theorem PeriodicVecDist.apply_eq_tsum {d : ℕ} (T : PeriodicVecDist d) (φ : SmoothVec d) :
    T φ = ∑' n : Fin d → ℤ, (⟪distFourierCoeff T n, vecFourierCoeff φ.1 n⟫_ℂ).re :=
  (T.hasSum_fourierCoeff φ).tsum_eq.symm

/-- Two periodic vector distributions with identical Fourier coefficients are equal. -/
theorem PeriodicVecDist.ext_fourierCoeff {d : ℕ} {T₁ T₂ : PeriodicVecDist d}
    (h : ∀ n : Fin d → ℤ, distFourierCoeff T₁ n = distFourierCoeff T₂ n) : T₁ = T₂ := by
  ext φ
  rw [PeriodicVecDist.toLinearMap_apply, PeriodicVecDist.toLinearMap_apply,
    T₁.apply_eq_tsum φ, T₂.apply_eq_tsum φ]
  simp only [h]

private theorem freqSq_pow_le_norm_pow {d : ℕ} (k : ℕ) (n : Fin d → ℤ) :
    (1 + (freqSq n : ℝ)) ^ k ≤ (2 + (d : ℝ)) ^ k * (1 + ‖n‖) ^ (2 * k) := by
  have hfreq : 1 + (freqSq n : ℝ) ≤ (2 + (d : ℝ)) * (1 + ‖n‖) ^ 2 := by
    have h1 := freqSq_le_card_mul_norm_pi_sq n
    nlinarith [norm_nonneg n, sq_nonneg ‖n‖]
  calc (1 + (freqSq n : ℝ)) ^ k ≤ ((2 + (d : ℝ)) * (1 + ‖n‖) ^ 2) ^ k :=
        pow_le_pow_left₀ (by positivity) hfreq k
    _ = (2 + (d : ℝ)) ^ k * (1 + ‖n‖) ^ (2 * k) := by rw [mul_pow, ← pow_mul]

private theorem summable_poly_mul_norm_vecFourierCoeff {d : ℕ} (k : ℕ) (B : ℝ) (φ : SmoothVec d) :
    Summable fun n : Fin d → ℤ ↦ |B| * (1 + (freqSq n : ℝ)) ^ k * ‖vecFourierCoeff φ.1 n‖ := by
  have hdom : ∀ i : Fin d, Summable fun n : Fin d → ℤ ↦
      ‖mFourierCoeff (fun z ↦ (φ.1 z i : ℂ)) n‖ * (1 + 1 * ‖n‖) ^ (2 * k) := fun i ↦
    TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
      ((isSmoothScalar_def _).mp ((isSmoothVec_def _).mp φ.isSmooth i)) zero_le_one (2 * k)
  have hsum : Summable fun n : Fin d → ℤ ↦
      |B| * (2 + (d : ℝ)) ^ k *
        ∑ i : Fin d, ‖mFourierCoeff (fun z ↦ (φ.1 z i : ℂ)) n‖ * (1 + 1 * ‖n‖) ^ (2 * k) :=
    (summable_sum fun i _ ↦ hdom i).mul_left (|B| * (2 + (d : ℝ)) ^ k)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
  have hpow : (1 + (freqSq n : ℝ)) ^ k ≤ (2 + (d : ℝ)) ^ k * (1 + 1 * ‖n‖) ^ (2 * k) := by
    simpa using freqSq_pow_le_norm_pow k n
  have hv : ‖vecFourierCoeff φ.1 n‖ ≤ ∑ i : Fin d, ‖mFourierCoeff (fun z ↦ (φ.1 z i : ℂ)) n‖ := by
    simpa [vecFourierCoeff_apply] using norm_euclidean_le_sum (vecFourierCoeff φ.1 n)
  calc |B| * (1 + (freqSq n : ℝ)) ^ k * ‖vecFourierCoeff φ.1 n‖
      ≤ |B| * ((2 + (d : ℝ)) ^ k * (1 + 1 * ‖n‖) ^ (2 * k)) *
          ∑ i : Fin d, ‖mFourierCoeff (fun z ↦ (φ.1 z i : ℂ)) n‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg B)) hv (norm_nonneg _)
          (by positivity)
    _ = |B| * (2 + (d : ℝ)) ^ k *
          ((∑ i : Fin d, ‖mFourierCoeff (fun z ↦ (φ.1 z i : ℂ)) n‖) *
            (1 + 1 * ‖n‖) ^ (2 * k)) := by ring
    _ = _ := by rw [Finset.sum_mul]

/-- Construct a periodic vector distribution from any mode sequence $c : \mathbb{Z}^d \to
\mathbb{C}^d$ of polynomial growth via $\varphi \mapsto \sum_n \mathrm{Re}\langle c(n),
\hat{\varphi}(n) \rangle_{\mathbb{C}}$. -/
def PeriodicVecDist.ofTemperedModes {d : ℕ} (c : (Fin d → ℤ) → CVec d)
    (hc_growth : ∃ (k : ℕ) (B : ℝ), ∀ n : Fin d → ℤ, ‖c n‖ ≤ B * (1 + (freqSq n : ℝ)) ^ k) :
    PeriodicVecDist d where
  toLinearMap :=
    { toFun := fun φ ↦ ∑' n : Fin d → ℤ, (⟪c n, vecFourierCoeff φ.1 n⟫_ℂ).re
      map_add' := fun φ ψ ↦ by
        obtain ⟨k, B, hB⟩ := hc_growth
        have hsum : ∀ η : SmoothVec d,
            Summable fun n : Fin d → ℤ ↦ (⟪c n, vecFourierCoeff η.1 n⟫_ℂ).re := fun η ↦
          Summable.of_norm_bounded (summable_poly_mul_norm_vecFourierCoeff k B η) fun n ↦ by
            rw [Real.norm_eq_abs]
            calc |(⟪c n, vecFourierCoeff η.1 n⟫_ℂ).re|
                ≤ ‖⟪c n, vecFourierCoeff η.1 n⟫_ℂ‖ := Complex.abs_re_le_norm _
              _ ≤ ‖c n‖ * ‖vecFourierCoeff η.1 n‖ := norm_inner_le_norm _ _
              _ ≤ (|B| * (1 + (freqSq n : ℝ)) ^ k) * ‖vecFourierCoeff η.1 n‖ :=
                  mul_le_mul_of_nonneg_right ((hB n).trans
                    (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))) (norm_nonneg _)
        have hterm : (fun n : Fin d → ℤ ↦ (⟪c n, vecFourierCoeff (φ + ψ).1 n⟫_ℂ).re) =
            fun n ↦ (⟪c n, vecFourierCoeff φ.1 n⟫_ℂ).re +
              (⟪c n, vecFourierCoeff ψ.1 n⟫_ℂ).re := by
          funext n
          rw [Submodule.coe_add, vecFourierCoeff_add φ.isSmooth.integrable ψ.isSmooth.integrable n,
            inner_add_right, Complex.add_re]
        rw [hterm, Summable.tsum_add (hsum φ) (hsum ψ)]
      map_smul' := fun r φ ↦ by
        have hterm : (fun n : Fin d → ℤ ↦ (⟪c n, vecFourierCoeff (r • φ).1 n⟫_ℂ).re) =
            fun n ↦ r * (⟪c n, vecFourierCoeff φ.1 n⟫_ℂ).re := by
          funext n
          have hsmul : (r • vecFourierCoeff φ.1 n : CVec d) = (r : ℂ) • vecFourierCoeff φ.1 n := by
            ext i; simp [Complex.real_smul]
          rw [Submodule.coe_smul_of_tower, vecFourierCoeff_smul, hsmul, inner_smul_right]
          simp [Complex.mul_re]
        rw [RingHom.id_apply, hterm, tsum_mul_left, smul_eq_mul] }
  bound := by
    by_cases hd : d = 0
    · exact ⟨0, 0, le_rfl, (PeriodicVecDist.bound_of_subsingleton hd _).2⟩
    · obtain ⟨k, B, hB⟩ := hc_growth
      set S : ℝ := ∑' n : Fin d → ℤ, ((1 + ‖n‖) ^ (d + 1))⁻¹
      have hS_sum : Summable fun n : Fin d → ℤ ↦ ((1 + ‖n‖) ^ (d + 1))⁻¹ := by
        simpa using (TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin d))
      have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
      set K : ℝ := |B| * (2 + (d : ℝ)) ^ k * d * (2 : ℝ) ^ (2 * k + d + 2) * S
      refine ⟨2 * k + d + 1, K, by positivity, fun φ M hM ↦ ?_⟩
      have hM0 : 0 ≤ M := (hM ⟨0, Nat.pos_of_ne_zero hd⟩).nonneg
      have hterm : ∀ n : Fin d → ℤ,
          ‖(⟪c n, vecFourierCoeff φ.1 n⟫_ℂ).re‖ ≤
            (|B| * (2 + (d : ℝ)) ^ k * d * (2 : ℝ) ^ (2 * k + d + 2) * M) *
              ((1 + ‖n‖) ^ (d + 1))⁻¹ := by
        intro n
        have hcoord : ∀ i : Fin d, (1 + ‖n‖) ^ (2 * k) * ‖vecFourierCoeff φ.1 n i‖ ≤
            (2 : ℝ) ^ (2 * k + d + 2) * M * ((1 + ‖n‖) ^ (d + 1))⁻¹ := by
          intro i
          have hMi : TauCeti.UnitAddTorus.DerivBound (2 * k + Fintype.card (Fin d) + 1) M
              (fun z ↦ (φ.1 z i : ℂ)) := by simpa using hM i
          simpa using TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le_mul_inv
            ((TauCeti.UnitAddTorus.mem_smoothFunctions.mp
              ((isSmoothScalar_def _).mp ((isSmoothVec_def _).mp φ.isSmooth i))).of_le
                (by exact WithTop.coe_le_coe.mpr le_top)) hMi n
        have hv : (1 + ‖n‖) ^ (2 * k) * ‖vecFourierCoeff φ.1 n‖ ≤
            d * (2 : ℝ) ^ (2 * k + d + 2) * M * ((1 + ‖n‖) ^ (d + 1))⁻¹ := by
          calc (1 + ‖n‖) ^ (2 * k) * ‖vecFourierCoeff φ.1 n‖
              ≤ (1 + ‖n‖) ^ (2 * k) * ∑ i : Fin d, ‖vecFourierCoeff φ.1 n i‖ :=
                mul_le_mul_of_nonneg_left (norm_euclidean_le_sum _) (by positivity)
            _ = ∑ i : Fin d, (1 + ‖n‖) ^ (2 * k) * ‖vecFourierCoeff φ.1 n i‖ :=
                Finset.mul_sum _ _ _
            _ ≤ ∑ _i : Fin d, (2 : ℝ) ^ (2 * k + d + 2) * M * ((1 + ‖n‖) ^ (d + 1))⁻¹ :=
                Finset.sum_le_sum fun i _ ↦ hcoord i
            _ = d * (2 : ℝ) ^ (2 * k + d + 2) * M * ((1 + ‖n‖) ^ (d + 1))⁻¹ := by simp; ring
        have hcn : ‖c n‖ ≤ |B| * (2 + (d : ℝ)) ^ k * (1 + ‖n‖) ^ (2 * k) := by
          calc ‖c n‖ ≤ B * (1 + (freqSq n : ℝ)) ^ k := hB n
            _ ≤ |B| * ((2 + (d : ℝ)) ^ k * (1 + ‖n‖) ^ (2 * k)) :=
                mul_le_mul (le_abs_self B) (freqSq_pow_le_norm_pow k n) (by positivity)
                  (abs_nonneg B)
            _ = _ := by ring
        rw [Real.norm_eq_abs]
        calc |(⟪c n, vecFourierCoeff φ.1 n⟫_ℂ).re|
            ≤ ‖c n‖ * ‖vecFourierCoeff φ.1 n‖ :=
              (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ (|B| * (2 + (d : ℝ)) ^ k * (1 + ‖n‖) ^ (2 * k)) * ‖vecFourierCoeff φ.1 n‖ :=
              mul_le_mul_of_nonneg_right hcn (norm_nonneg _)
          _ = |B| * (2 + (d : ℝ)) ^ k * ((1 + ‖n‖) ^ (2 * k) * ‖vecFourierCoeff φ.1 n‖) := by ring
          _ ≤ |B| * (2 + (d : ℝ)) ^ k *
                (d * (2 : ℝ) ^ (2 * k + d + 2) * M * ((1 + ‖n‖) ^ (d + 1))⁻¹) :=
              mul_le_mul_of_nonneg_left hv (by positivity)
          _ = _ := by ring
      have hdom := hS_sum.mul_left (|B| * (2 + (d : ℝ)) ^ k * d * (2 : ℝ) ^ (2 * k + d + 2) * M)
      have hsum_norm : Summable fun n : Fin d → ℤ ↦ ‖(⟪c n, vecFourierCoeff φ.1 n⟫_ℂ).re‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom
      rw [← Real.norm_eq_abs]
      calc ‖∑' n : Fin d → ℤ, (⟪c n, vecFourierCoeff φ.1 n⟫_ℂ).re‖
          ≤ ∑' n : Fin d → ℤ, ‖(⟪c n, vecFourierCoeff φ.1 n⟫_ℂ).re‖ :=
            norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' n : Fin d → ℤ,
              (|B| * (2 + (d : ℝ)) ^ k * d * (2 : ℝ) ^ (2 * k + d + 2) * M) *
                ((1 + ‖n‖) ^ (d + 1))⁻¹ :=
            Summable.tsum_le_tsum hterm hsum_norm hdom
        _ = K * M := by rw [tsum_mul_left]; simp [K, S]; ring

@[simp]
theorem PeriodicVecDist.ofTemperedModes_apply {d : ℕ} (c : (Fin d → ℤ) → CVec d)
    (hc_growth : ∃ (k : ℕ) (B : ℝ), ∀ n : Fin d → ℤ, ‖c n‖ ≤ B * (1 + (freqSq n : ℝ)) ^ k)
    (φ : SmoothVec d) :
    PeriodicVecDist.ofTemperedModes c hc_growth φ =
      ∑' n : Fin d → ℤ, (⟪c n, vecFourierCoeff φ.1 n⟫_ℂ).re := by rfl

private theorem inner_single_one_right {d : ℕ} (v : CVec d) (i : Fin d) :
    ⟪v, EuclideanSpace.single i (1 : ℂ)⟫_ℂ = conj (v i) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private theorem ofReal_mFourier_re_eq {d : ℕ} (n : Fin d → ℤ) :
    (fun z : Torus d ↦ ((mFourier (-n) z).re : ℂ)) =
      (2 : ℂ)⁻¹ • ⇑(mFourier (-n)) + (2 : ℂ)⁻¹ • ⇑(mFourier n) := by
  funext z
  have hmf : mFourier n z = conj (mFourier (-n) z) := by simp [UnitAddTorus.mFourier_neg]
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hmf]
  apply Complex.ext
  · simp; ring
  · simp

private theorem ofReal_mFourier_im_eq {d : ℕ} (n : Fin d → ℤ) :
    (fun z : Torus d ↦ ((mFourier (-n) z).im : ℂ)) =
      (-I * (2 : ℂ)⁻¹) • ⇑(mFourier (-n)) + (I * (2 : ℂ)⁻¹) • ⇑(mFourier n) := by
  funext z
  have hmf : mFourier n z = conj (mFourier (-n) z) := by simp [UnitAddTorus.mFourier_neg]
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hmf]
  apply Complex.ext
  · simp; ring
  · simp

private theorem integrable_smul_mFourier {d : ℕ} (n : Fin d → ℤ) (a : ℂ) :
    Integrable (a • ⇑(mFourier n)) :=
  (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n)).smul a

@[simp]
theorem distFourierCoeff_ofTemperedModes {d : ℕ} (c : (Fin d → ℤ) → CVec d)
    (hc_growth : ∃ (k : ℕ) (B : ℝ), ∀ n : Fin d → ℤ, ‖c n‖ ≤ B * (1 + (freqSq n : ℝ)) ^ k)
    (hc_herm : ∀ n : Fin d → ℤ, cvecConj (c n) = c (-n)) (n₀ : Fin d → ℤ) :
    distFourierCoeff (PeriodicVecDist.ofTemperedModes c hc_growth) n₀ = c n₀ := by
  ext i₀
  have hconj : conj (c (-n₀) i₀) = c n₀ i₀ := by
    have := congrArg (fun v : CVec d ↦ conj (v i₀)) (hc_herm n₀)
    simpa using this.symm
  have hcos_coeff : ∀ n : Fin d → ℤ,
      (⟪c n, vecFourierCoeff (SmoothVec.cosMode n₀ i₀).1 n⟫_ℂ).re =
        (if n = -n₀ then 2⁻¹ * (c n₀ i₀).re else 0) +
        (if n = n₀ then 2⁻¹ * (c n₀ i₀).re else 0) := by
    intro n
    have hvn : vecFourierCoeff (SmoothVec.cosMode n₀ i₀).1 n =
        ((2 : ℂ)⁻¹ * mFourierCoeff (mFourier (-n₀)) n +
          (2 : ℂ)⁻¹ * mFourierCoeff (mFourier n₀) n) • EuclideanSpace.single i₀ (1 : ℂ) := by
      ext j
      by_cases hji : j = i₀
      · subst hji
        have hcj : (fun z : Torus d ↦ (((SmoothVec.cosMode n₀ j).1 z j : ℝ) : ℂ)) =
            fun z ↦ ((mFourier (-n₀) z).re : ℂ) := by funext z; simp
        rw [vecFourierCoeff_apply, hcj, ofReal_mFourier_re_eq n₀,
          UnitAddTorus.mFourierCoeff_add
            (integrable_smul_mFourier (-n₀) _) (integrable_smul_mFourier n₀ _),
          UnitAddTorus.mFourierCoeff_smul, UnitAddTorus.mFourierCoeff_smul]
        simp
      · simp [vecFourierCoeff_apply, mFourierCoeff, hji]
    rw [hvn, inner_smul_right, inner_single_one_right,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier, add_mul, Complex.add_re]
    congr 1
    · by_cases h1 : n = -n₀
      · subst h1; simp [hconj]
      · simp [h1]
    · by_cases h2 : n = n₀
      · subst h2; simp
      · simp [h2]
  have hsin_coeff : ∀ n : Fin d → ℤ,
      (⟪c n, vecFourierCoeff (SmoothVec.sinMode n₀ i₀).1 n⟫_ℂ).re =
        (if n = -n₀ then 2⁻¹ * (c n₀ i₀).im else 0) +
        (if n = n₀ then 2⁻¹ * (c n₀ i₀).im else 0) := by
    intro n
    have hvn : vecFourierCoeff (SmoothVec.sinMode n₀ i₀).1 n =
        ((-I * (2 : ℂ)⁻¹) * mFourierCoeff (mFourier (-n₀)) n +
          (I * (2 : ℂ)⁻¹) * mFourierCoeff (mFourier n₀) n) • EuclideanSpace.single i₀ (1 : ℂ) := by
      ext j
      by_cases hji : j = i₀
      · subst hji
        have hcj : (fun z : Torus d ↦ (((SmoothVec.sinMode n₀ j).1 z j : ℝ) : ℂ)) =
            fun z ↦ ((mFourier (-n₀) z).im : ℂ) := by funext z; simp
        rw [vecFourierCoeff_apply, hcj, ofReal_mFourier_im_eq n₀,
          UnitAddTorus.mFourierCoeff_add
            (integrable_smul_mFourier (-n₀) _) (integrable_smul_mFourier n₀ _),
          UnitAddTorus.mFourierCoeff_smul, UnitAddTorus.mFourierCoeff_smul]
        simp
      · simp [vecFourierCoeff_apply, mFourierCoeff, hji]
    rw [hvn, inner_smul_right, inner_single_one_right,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier, add_mul, Complex.add_re]
    congr 1
    · by_cases h1 : n = -n₀
      · subst h1; simp [hconj, Complex.mul_re]
      · simp [h1]
    · by_cases h2 : n = n₀
      · subst h2; simp [Complex.mul_re]
      · simp [h2]
  have hcos_sum : PeriodicVecDist.ofTemperedModes c hc_growth (SmoothVec.cosMode n₀ i₀) =
      (c n₀ i₀).re := by
    rw [PeriodicVecDist.ofTemperedModes_apply, funext hcos_coeff,
      Summable.tsum_add
        (summable_of_ne_finset_zero (s := {-n₀}) fun n hn ↦ by simp at hn; simp [hn])
        (summable_of_ne_finset_zero (s := {n₀}) fun n hn ↦ by simp at hn; simp [hn])]
    simp; ring
  have hsin_sum : PeriodicVecDist.ofTemperedModes c hc_growth (SmoothVec.sinMode n₀ i₀) =
      (c n₀ i₀).im := by
    rw [PeriodicVecDist.ofTemperedModes_apply, funext hsin_coeff,
      Summable.tsum_add
        (summable_of_ne_finset_zero (s := {-n₀}) fun n hn ↦ by simp at hn; simp [hn])
        (summable_of_ne_finset_zero (s := {n₀}) fun n hn ↦ by simp at hn; simp [hn])]
    simp; ring
  apply Complex.ext
  · simpa using hcos_sum
  · simpa using hsin_sum

private theorem continuous_cvecConj {d : ℕ} : Continuous (cvecConj (d := d)) := by
  have heq : (cvecConj (d := d)) =
      (EuclideanSpace.equiv (Fin d) ℂ).symm ∘
        (fun v : Fin d → ℂ ↦ fun i ↦ conj (v i)) ∘ (EuclideanSpace.equiv (Fin d) ℂ) := by
    funext v; ext i; simp
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℂ).symm.continuous.comp
    ((continuous_pi fun i ↦ Complex.continuous_conj.comp (continuous_apply i)).comp
      (EuclideanSpace.equiv (Fin d) ℂ).continuous)

/-- Distributional Fourier transform $T \mapsto \hat{T}$ is continuous from the weak-$*$ topology
on $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ to the product topology on
$(\mathbb{Z}^d \to \mathbb{C}^d)$. -/
theorem continuous_distFourierCoeff {d : ℕ} : Continuous (distFourierCoeff (d := d)) := by
  refine continuous_pi fun n ↦ ?_
  have heq : (fun T : PeriodicVecDist d ↦ distFourierCoeff T n) =
      (EuclideanSpace.equiv (Fin d) ℂ).symm ∘ fun T : PeriodicVecDist d ↦ fun i : Fin d ↦
        (T (SmoothVec.cosMode n i) : ℂ) + I * (T (SmoothVec.sinMode n i) : ℂ) := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin d) ℂ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  exact (Complex.continuous_ofReal.comp (PeriodicVecDist.continuous_eval _)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (PeriodicVecDist.continuous_eval _)))

private def temperedClosedSet (d N B : ℕ) : Set ((Fin d → ℤ) → CVec d) :=
  { c | (∀ n : Fin d → ℤ, cvecConj (c n) = c (-n)) ∧
        ∀ n : Fin d → ℤ, ‖c n‖ ≤ (B : ℝ) * (1 + (freqSq n : ℝ)) ^ N }

private theorem isClosed_temperedClosedSet (d N B : ℕ) : IsClosed (temperedClosedSet d N B) := by
  have heq : temperedClosedSet d N B =
      (⋂ n : Fin d → ℤ, { c | cvecConj (c n) = c (-n) }) ∩
      (⋂ n : Fin d → ℤ, { c | ‖c n‖ ≤ (B : ℝ) * (1 + (freqSq n : ℝ)) ^ N }) := by
    ext c; simp [temperedClosedSet]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun n ↦ ?_) (isClosed_iInter fun n ↦ ?_)
  · exact isClosed_eq (continuous_cvecConj.comp (continuous_apply n)) (continuous_apply (-n))
  · exact isClosed_le (continuous_apply n).norm continuous_const

private theorem range_distFourierCoeff_eq {d : ℕ} :
    Set.range (distFourierCoeff (d := d)) = ⋃ (N : ℕ) (B : ℕ), temperedClosedSet d N B := by
  ext c
  simp only [Set.mem_range, Set.mem_iUnion, temperedClosedSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨T, rfl⟩
    obtain ⟨N, B, hB⟩ := exists_norm_distFourierCoeff_le T
    exact ⟨N, B, cvecConj_distFourierCoeff T, hB⟩
  · rintro ⟨N, B, hherm, hB⟩
    exact ⟨PeriodicVecDist.ofTemperedModes c ⟨N, B, hB⟩,
      funext (distFourierCoeff_ofTemperedModes c ⟨N, B, hB⟩ hherm)⟩

private def invOnTempered {d N B : ℕ} (x : temperedClosedSet d N B) : PeriodicVecDist d :=
  PeriodicVecDist.ofTemperedModes x.1 ⟨N, B, x.2.2⟩

private theorem continuous_invOnTempered {d N B : ℕ} :
    Continuous (invOnTempered (d := d) (N := N) (B := B)) := by
  rw [PeriodicVecDist.instTopologicalSpace, continuous_induced_rng, continuous_pi_iff]
  intro φ
  change Continuous fun x : temperedClosedSet d N B ↦
    ∑' n : Fin d → ℤ, (⟪x.1 n, vecFourierCoeff φ.1 n⟫_ℂ).re
  refine continuous_tsum (fun n ↦ ?_)
    (summable_poly_mul_norm_vecFourierCoeff N (B : ℝ) φ) (fun n x ↦ ?_)
  · exact Complex.continuous_re.comp
      (((continuous_apply n).comp continuous_subtype_val).inner continuous_const)
  · rw [Real.norm_eq_abs, show |(B : ℝ)| = (B : ℝ) from abs_of_nonneg (Nat.cast_nonneg B)]
    calc |(⟪x.1 n, vecFourierCoeff φ.1 n⟫_ℂ).re|
        ≤ ‖x.1 n‖ * ‖vecFourierCoeff φ.1 n‖ :=
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ((B : ℝ) * (1 + (freqSq n : ℝ)) ^ N) * ‖vecFourierCoeff φ.1 n‖ :=
          mul_le_mul_of_nonneg_right (x.2.2 n) (norm_nonneg _)

/-- Distributional Fourier transform $T \mapsto \hat{T}$ is a Borel measurable embedding of
$\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ into $(\mathbb{Z}^d \to \mathbb{C}^d)$. -/
theorem measurableEmbedding_distFourierCoeff {d : ℕ} :
    MeasurableEmbedding (distFourierCoeff (d := d)) := by
  have hinj : Function.Injective (distFourierCoeff (d := d)) :=
    fun _ _ h ↦ PeriodicVecDist.ext_fourierCoeff (congrFun h)
  have hrange : MeasurableSet (Set.range (distFourierCoeff (d := d))) := by
    rw [range_distFourierCoeff_eq]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun B ↦
      (isClosed_temperedClosedSet d N B).measurableSet
  have hopen : ∀ U : Set (PeriodicVecDist d), IsOpen U →
      MeasurableSet (distFourierCoeff '' U) := by
    intro U hU
    have himg : distFourierCoeff '' U =
        ⋃ (N : ℕ) (B : ℕ),
          Subtype.val '' (invOnTempered (d := d) (N := N) (B := B) ⁻¹' U) := by
      ext c
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨T, hTU, rfl⟩
        obtain ⟨N, B, hTB⟩ := exists_norm_distFourierCoeff_le T
        have hmem : distFourierCoeff T ∈ temperedClosedSet d N B :=
          ⟨cvecConj_distFourierCoeff T, hTB⟩
        have hinv : invOnTempered ⟨distFourierCoeff T, hmem⟩ = T :=
          PeriodicVecDist.ext_fourierCoeff fun n ↦
            distFourierCoeff_ofTemperedModes _ _ (cvecConj_distFourierCoeff T) n
        exact ⟨N, B, ⟨distFourierCoeff T, hmem⟩, hinv.symm ▸ hTU, rfl⟩
      · rintro ⟨N, B, x, hxU, rfl⟩
        exact ⟨invOnTempered x, hxU,
          funext (distFourierCoeff_ofTemperedModes x.1 _ x.2.1)⟩
    rw [himg]
    refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun B ↦ ?_
    obtain ⟨V, hV, hpre⟩ := isOpen_induced_iff.mp (hU.preimage continuous_invOnTempered)
    rw [← hpre, Subtype.image_preimage_coe]
    exact (isClosed_temperedClosedSet d N B).measurableSet.inter hV.measurableSet
  refine ⟨hinj, continuous_distFourierCoeff.measurable, fun s hs ↦ ?_⟩
  exact MeasurableSpace.generateFrom_induction (C := { U : Set (PeriodicVecDist d) | IsOpen U })
    (p := fun t _ ↦ MeasurableSet (distFourierCoeff '' t))
    (fun t ht _ ↦ hopen t ht)
    (by simp)
    (fun t _ iht ↦ by
      have hcompl :
          distFourierCoeff '' tᶜ = Set.range distFourierCoeff \ distFourierCoeff '' t := by
        ext c
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_range]
        constructor
        · rintro ⟨T, hT, rfl⟩
          exact ⟨⟨T, rfl⟩, fun ⟨T', hT', hEq⟩ ↦ hT (hinj hEq ▸ hT')⟩
        · rintro ⟨⟨T, rfl⟩, hnot⟩
          exact ⟨T, fun hT ↦ hnot ⟨T, hT, rfl⟩, rfl⟩
      rw [hcompl]
      exact hrange.diff iht)
    (fun f _ ihf ↦ by rw [Set.image_iUnion]; exact MeasurableSet.iUnion ihf)
    s hs

/-- A map into $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ is Borel measurable if and only if all of
its distributional Fourier modes are measurable. -/
theorem measurable_into_periodicVecDist_iff {d : ℕ} {X : Type*} [MeasurableSpace X]
    {g : X → PeriodicVecDist d} :
    Measurable g ↔ ∀ n : Fin d → ℤ, Measurable (fun x ↦ distFourierCoeff (g x) n) := by
  rw [← measurableEmbedding_distFourierCoeff.measurable_comp_iff, measurable_pi_iff]
  rfl

/-- A periodic vector distribution $T \in \mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ is
divergence-free if $\langle T, \nabla \psi \rangle = 0$ for all smooth scalar fields
$\psi \in C^\infty(\mathbb{T}^d; \mathbb{R})$. -/
def IsDivFreeDist {d : ℕ} (T : PeriodicVecDist d) : Prop :=
  ∀ (ψ : Torus d → ℝ) (hψ : IsSmoothScalar ψ),
    T ⟨torusGrad ψ, mem_smoothVecSubmodule.mpr hψ.torusGrad⟩ = 0

/-- Unfolding characterization of `IsDivFreeDist`. -/
theorem isDivFreeDist_def {d : ℕ} (T : PeriodicVecDist d) :
    IsDivFreeDist T ↔
      ∀ (ψ : Torus d → ℝ) (hψ : IsSmoothScalar ψ),
        T ⟨torusGrad ψ, mem_smoothVecSubmodule.mpr hψ.torusGrad⟩ = 0 := by rfl

@[simp]
theorem isDivFreeDist_iff_fourier {d : ℕ} {T : PeriodicVecDist d} :
    IsDivFreeDist T ↔ ∀ n : Fin d → ℤ, cvecDot (distFourierCoeff T n) (freqCVec n) = 0 := by
  constructor
  · intro hT n
    have hcos_s : IsSmoothScalar (fun z : Torus d ↦ (mFourier (-n) z).re) :=
      isSmoothScalar_mFourier_re (-n)
    have hsin_s : IsSmoothScalar (fun z : Torus d ↦ (mFourier (-n) z).im) :=
      isSmoothScalar_mFourier_im (-n)
    have hgrad_cos :
        (⟨torusGrad (fun z ↦ (mFourier (-n) z).re),
          mem_smoothVecSubmodule.mpr hcos_s.torusGrad⟩ : SmoothVec d) =
          ∑ i : Fin d, (n i : ℝ) • SmoothVec.sinMode n i := by
      apply Subtype.ext
      have heq_f : ∀ i : Fin d,
          torusPartial i (fun z : Torus d ↦ (mFourier (-n) z).re) =
            fun z ↦ (n i : ℝ) * (mFourier (-n) z).im := by
        intro i
        have hlhs := (isSmoothScalar_def _).mp (hcos_s.torusPartial i)
        have hrhs := (isSmoothScalar_def _).mp (hsin_s.smul (n i : ℝ))
        have hceq := TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq hlhs hrhs fun m ↦ by
          have hrhs_eq :
              (fun z : Torus d ↦
                ((((n i : ℝ) • fun w : Torus d ↦ (mFourier (-n) w).im) z : ℝ) : ℂ)) =
                (n i : ℂ) • fun z : Torus d ↦ ((mFourier (-n) z).im : ℂ) := by
            funext z; simp
          rw [mFourierCoeff_torusPartial hcos_s, hrhs_eq, UnitAddTorus.mFourierCoeff_smul,
            ofReal_mFourier_re_eq n, ofReal_mFourier_im_eq n,
            UnitAddTorus.mFourierCoeff_add
              (integrable_smul_mFourier (-n) _) (integrable_smul_mFourier n _),
            UnitAddTorus.mFourierCoeff_add
              (integrable_smul_mFourier (-n) _) (integrable_smul_mFourier n _)]
          simp only [UnitAddTorus.mFourierCoeff_smul, smul_eq_mul,
            TauCeti.UnitAddTorus.mFourierCoeff_mFourier, mul_add]
          congr 1
          · by_cases hm1 : m = -n
            · subst hm1; simp; ring
            · simp [hm1]
          · by_cases hm2 : m = n
            · subst hm2; simp; ring
            · simp [hm2]
        funext z
        simpa using congrArg Complex.re (congrFun hceq z)
      funext z; ext i
      rw [torusGrad_apply, heq_f i, Submodule.coe_sum]
      simp only [Finset.sum_apply, WithLp.ofLp_sum, Submodule.coe_smul_of_tower, Pi.smul_apply,
        PiLp.smul_apply, SmoothVec.sinMode_val, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hgrad_sin :
        (⟨torusGrad (fun z ↦ (mFourier (-n) z).im),
          mem_smoothVecSubmodule.mpr hsin_s.torusGrad⟩ : SmoothVec d) =
          -∑ i : Fin d, (n i : ℝ) • SmoothVec.cosMode n i := by
      apply Subtype.ext
      have heq_f : ∀ i : Fin d,
          torusPartial i (fun z : Torus d ↦ (mFourier (-n) z).im) =
            fun z ↦ -(n i : ℝ) * (mFourier (-n) z).re := by
        intro i
        have hlhs := (isSmoothScalar_def _).mp (hsin_s.torusPartial i)
        have hrhs := (isSmoothScalar_def _).mp ((hcos_s.smul (n i : ℝ)).neg)
        have hceq := TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq hlhs hrhs fun m ↦ by
          have hrhs_eq :
              (fun z : Torus d ↦
                (((-((n i : ℝ) • fun w : Torus d ↦ (mFourier (-n) w).re)) z : ℝ) : ℂ)) =
                (-(n i : ℂ)) • fun z : Torus d ↦ ((mFourier (-n) z).re : ℂ) := by
            funext z; simp
          rw [mFourierCoeff_torusPartial hsin_s, hrhs_eq, UnitAddTorus.mFourierCoeff_smul,
            ofReal_mFourier_im_eq n, ofReal_mFourier_re_eq n,
            UnitAddTorus.mFourierCoeff_add
              (integrable_smul_mFourier (-n) _) (integrable_smul_mFourier n _),
            UnitAddTorus.mFourierCoeff_add
              (integrable_smul_mFourier (-n) _) (integrable_smul_mFourier n _)]
          simp only [UnitAddTorus.mFourierCoeff_smul, smul_eq_mul,
            TauCeti.UnitAddTorus.mFourierCoeff_mFourier, mul_add]
          congr 1
          · by_cases hm1 : m = -n
            · subst hm1; simp only [Pi.single_eq_same, Pi.neg_apply, Int.cast_neg, mul_one]
              linear_combination (n i : ℂ) * (2 : ℂ)⁻¹ * Complex.I_sq
            · simp [Pi.single_eq_of_ne hm1]
          · by_cases hm2 : m = n
            · rw [hm2]; simp only [Pi.single_eq_same, mul_one]
              linear_combination (n i : ℂ) * (2 : ℂ)⁻¹ * Complex.I_sq
            · simp [Pi.single_eq_of_ne hm2]
        funext z
        simpa using congrArg Complex.re (congrFun hceq z)
      funext z; ext i
      rw [torusGrad_apply, heq_f i, Submodule.coe_neg, Submodule.coe_sum]
      simp only [Pi.neg_apply, Finset.sum_apply, PiLp.neg_apply, WithLp.ofLp_sum,
        Submodule.coe_smul_of_tower, Pi.smul_apply, PiLp.smul_apply, SmoothVec.cosMode_val,
        smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have him0 := hT _ hcos_s
    rw [hgrad_cos, map_sum] at him0
    simp only [map_smul, smul_eq_mul] at him0
    have hre0 := hT _ hsin_s
    rw [hgrad_sin, map_neg, map_sum] at hre0
    simp only [map_smul, smul_eq_mul] at hre0
    have hre0' : ∑ x : Fin d, T (SmoothVec.cosMode n x) * (n x : ℝ) = 0 := by
      have h : ∑ x : Fin d, (n x : ℝ) * T (SmoothVec.cosMode n x) = 0 := neg_eq_zero.mp hre0
      simpa only [mul_comm] using h
    have him0' : ∑ x : Fin d, T (SmoothVec.sinMode n x) * (n x : ℝ) = 0 := by
      simpa only [mul_comm] using him0
    apply Complex.ext
    · simpa [cvecDot_def] using hre0'
    · simpa [cvecDot_def] using him0'
  · intro hdiv ψ hψ
    rw [T.apply_eq_tsum ⟨torusGrad ψ, mem_smoothVecSubmodule.mpr hψ.torusGrad⟩]
    have hzero : ∀ n : Fin d → ℤ,
        (⟪distFourierCoeff T n, vecFourierCoeff (torusGrad ψ) n⟫_ℂ).re = 0 := by
      intro n
      rw [vecFourierCoeff_torusGrad hψ n, inner_smul_right, inner_eq_cvecDot_conj,
        cvecConj_distFourierCoeff, ← neg_neg (freqCVec n), ← freqCVec_neg, cvecDot_neg_right,
        hdiv (-n)]
      simp
    simp [hzero]

/-- The set of divergence-free periodic vector distributions is a Borel measurable subset of
$\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$. -/
theorem measurableSet_isDivFreeDist {d : ℕ} :
    MeasurableSet { T : PeriodicVecDist d | IsDivFreeDist T } := by
  have heq : { T : PeriodicVecDist d | IsDivFreeDist T } =
      ⋂ n : Fin d → ℤ,
        { T : PeriodicVecDist d | cvecDot (distFourierCoeff T n) (freqCVec n) = 0 } := by
    ext T; simp
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ (IsClosed.measurableSet ?_)
  refine isClosed_eq ?_ continuous_const
  have hc : Continuous (fun v : CVec d ↦ cvecDot v (freqCVec n)) := by
    have hfn : (fun v : CVec d ↦ cvecDot v (freqCVec n)) =
        (fun w : Fin d → ℂ ↦ ∑ i : Fin d, w i * freqCVec n i) ∘
          (EuclideanSpace.equiv (Fin d) ℂ) := by
      funext v; simp [cvecDot_def]
    rw [hfn]
    refine Continuous.comp ?_ (EuclideanSpace.equiv (Fin d) ℂ).continuous
    fun_prop
  exact hc.comp ((continuous_apply n).comp continuous_distFourierCoeff)

end Papers.arxiv_2610_23591
