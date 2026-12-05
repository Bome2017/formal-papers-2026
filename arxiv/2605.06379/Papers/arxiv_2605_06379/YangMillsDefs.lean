module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu-Xuan Zhang, Jing-Ling Chen, "Systematic Extraction of Exact Yang-Mills Solutions via Algebraic
Tensor Ring Decomposition", arXiv:2605.06379 (v1), https://arxiv.org/abs/2605.06379. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2605.06379/README.md. -/

public import Papers.arxiv_2605_06379.LieSu2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Spacetime Differential Operators, Yang-Mills Equations, and Gauge Covariance

Foundational 4D spacetime differential calculus and Yang-Mills operators for `arXiv:2605.06379v1`:
`partialDeriv` with chain rules and Schwarz symmetry, Minkowski Yang-Mills field strength /
current / energy-momentum tensor, Maurer-Cartan flatness and gauge covariance, the dynamical
deformation ansatz (Eq. 74), and cylindrical Yang-Mills operators on `(t, r, φ, z)`.
-/

public section

namespace Papers.arxiv_2605_06379

open Complex Matrix LieAlgebra.Unitary
open scoped Matrix Matrix.Norms.Elementwise Papers.arxiv_2605_06379 Topology ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Private matrix continuous linear map and `su(N)` differentiability helpers -/

private noncomputable def traceCLM (N : Type*) [Fintype N] : Matrix N N ℂ →L[ℝ] ℂ :=
  let L : Matrix N N ℂ →ₗ[ℝ] ℂ :=
    { toFun := Matrix.trace, map_add' := Matrix.trace_add
      map_smul' := fun r A ↦ by simp [Matrix.trace, Complex.real_smul, Finset.mul_sum] }
  ⟨L, L.continuous_of_finiteDimensional⟩

private noncomputable def conjTransposeCLM (N : Type*) [Fintype N] :
    Matrix N N ℂ →L[ℝ] Matrix N N ℂ :=
  let L : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ :=
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A ↦ by ext i j; simp [conjTranspose_apply, Complex.real_smul] }
  ⟨L, L.continuous_of_finiteDimensional⟩

private noncomputable def matMulCLM (N : Type*) [Fintype N] :
    Matrix N N ℂ →L[ℝ] Matrix N N ℂ →L[ℝ] Matrix N N ℂ :=
  let inner : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ →L[ℝ] Matrix N N ℂ :=
    { toFun := fun A ↦
        let L : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ :=
          { toFun := fun B ↦ A * B, map_add' := Matrix.mul_add A
            map_smul' := fun r B ↦ by
              ext i j; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm] }
        ⟨L, L.continuous_of_finiteDimensional⟩
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun r A ↦ by
        ext B i j
        simp [ContinuousLinearMap.coe_mk', Matrix.mul_apply, Complex.real_smul, Finset.mul_sum] }
  ⟨inner, inner.continuous_of_finiteDimensional⟩

private noncomputable def entryCLM (N : Type*) [Fintype N] (i j : N) : Matrix N N ℂ →L[ℝ] ℂ :=
  let L : Matrix N N ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ⟨L, L.continuous_of_finiteDimensional⟩

private lemma entryCLM_apply {N : Type*} [Fintype N] (i j : N) (A : Matrix N N ℂ) :
    entryCLM N i j A = A i j := rfl

private lemma differentiableAt_conjTranspose {N : Type*} [Finite N]
    {f : (Fin 4 → ℝ) → Matrix N N ℂ} {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ (f y)ᴴ) x := by
  have : Fintype N := Fintype.ofFinite N
  exact (conjTransposeCLM N).differentiableAt.comp x hf

private lemma differentiableAt_coe_su {N : Type*} [Fintype N] [DecidableEq N]
    {f : (Fin 4 → ℝ) → su N} {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ (f y : Matrix N N ℂ)) x := by
  rw [show (fun y ↦ (f y : Matrix N N ℂ)) = fun y ↦ suValCLM N (f y) from
    funext fun y ↦ (suValCLM_apply _).symm]
  exact (suValCLM N).differentiableAt.comp x hf

private lemma differentiableAt_su_of_coe {N : Type*} [Fintype N] [DecidableEq N]
    {f : (Fin 4 → ℝ) → su N} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ (f y : Matrix N N ℂ)) x) : DifferentiableAt ℝ f x := by
  let L := fderiv ℝ (fun y ↦ (f y : Matrix N N ℂ)) x
  have hmem : ∀ v : Fin 4 → ℝ, L v ∈ su N := fun v ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hc := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    have hs : ∀ s : ℝ, slope (fun t : ℝ ↦ (f (x + t • v) : Matrix N N ℂ)) 0 s ∈ su N := fun s ↦ by
      simp only [slope_def_module, sub_zero, zero_smul, add_zero, ← AddSubgroupClass.coe_sub,
        ← SetLike.val_smul]
      exact (s⁻¹ • (f (x + s • v) - f x)).2
    have h1 : (L v)ᴴ = -L v := tendsto_nhds_unique
      (((conjTransposeCLM N).continuous.tendsto (L v)).comp hc.tendsto_slope)
      ((continuous_neg.tendsto (L v)).comp hc.tendsto_slope |>.congr fun s ↦
        (conjTranspose_eq_neg_of_mem_su (hs s)).symm)
    have h2 : Matrix.trace (L v) = 0 := tendsto_nhds_unique
      (((traceCLM N).continuous.tendsto (L v)).comp hc.tendsto_slope)
      (tendsto_const_nhds.congr fun s ↦ (trace_eq_zero_of_mem_su (hs s)).symm)
    exact mem_su.mpr ⟨h1, h2⟩
  let L' : (Fin 4 → ℝ) →ₗ[ℝ] su N :=
    { toFun := fun v ↦ ⟨L v, hmem v⟩, map_add' := fun u v ↦ Subtype.ext (L.map_add u v)
      map_smul' := fun r u ↦ Subtype.ext (L.map_smul r u) }
  have hcont : Continuous L' := Metric.continuous_iff.mpr fun v ε hε ↦ by
    rcases Metric.continuous_iff.mp L.continuous v ε hε with ⟨δ, hδ, hL⟩
    exact ⟨δ, hδ, fun w hw ↦ by
      have h := hL w hw
      rw [dist_eq_norm] at h ⊢
      rwa [← Submodule.norm_coe, AddSubgroupClass.coe_sub]⟩
  refine ⟨⟨L', hcont⟩,
    hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)⟩
  filter_upwards [Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt) hc] with h hh
  change ‖f (x + h) - f x - L' h‖ ≤ c * ‖h‖
  rwa [← Submodule.norm_coe, AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub]

/-! ### Coordinate partial derivative `partialDeriv` and calculus API -/

/-- Coordinate partial derivative `∂_μ f(x)` on 4D spacetime `Fin 4 → ℝ`. -/
noncomputable def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Fin 4) (f : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) : E :=
  deriv (fun s : ℝ ↦ f (Function.update x μ s)) (x μ)

section PartialDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem partialDeriv_def (μ : Fin 4) (f : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) :
    partialDeriv μ f x = deriv (fun s : ℝ ↦ f (Function.update x μ s)) (x μ) := by
  unfold partialDeriv; rfl

private lemma hasDerivAt_update_line (x : Fin 4 → ℝ) (μ : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update x μ s) (Pi.single μ (1 : ℝ)) t := by
  have h_eq : (fun s : ℝ ↦ Function.update x μ s) = fun s ↦ x + (s - x μ) • Pi.single μ 1 := by
    ext s i; by_cases hi : i = μ
    · subst hi; simp [Function.update_self]
    · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  rw [h_eq]; simpa using (((hasDerivAt_id t).sub_const (x μ)).smul_const _).const_add x

private lemma hasDerivAt_partial_comp {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (μ : Fin 4)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s ↦ f (Function.update x μ s)) (fderiv ℝ f x (Pi.single μ 1)) (x μ) :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq (x μ) (hasDerivAt_update_line x μ (x μ))
    (Function.update_eq_self μ x).symm

/-- Relation between `partialDeriv μ f x` and the Fréchet derivative `fderiv ℝ f x`. -/
theorem partialDeriv_fderiv {μ : Fin 4} {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) : partialDeriv μ f x = fderiv ℝ f x (Pi.single μ (1 : ℝ)) := by
  rw [partialDeriv_def]; exact (hasDerivAt_partial_comp μ hf).deriv

/-- Derivative along the `μ`-th coordinate line at `x μ` equals `partialDeriv μ f x`. -/
theorem hasDerivAt_partialLine {μ : Fin 4} {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ ↦ f (Function.update x μ s)) (partialDeriv μ f x) (x μ) := by
  rw [partialDeriv_fderiv hf]; exact hasDerivAt_partial_comp μ hf

private lemma differentiableAt_partialLine {μ : Fin 4} {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (Function.update x μ s)) (x μ) :=
  (hasDerivAt_partialLine (μ := μ) hf).differentiableAt

/-- Congruence of `partialDeriv` under local equality on a neighborhood of `x`. -/
theorem partialDeriv_congr_nhds {μ : Fin 4} {f g : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (h : f =ᶠ[𝓝 x] g) : partialDeriv μ f x = partialDeriv μ g x := by
  rw [partialDeriv_def, partialDeriv_def]; refine Filter.EventuallyEq.deriv_eq ?_
  rw [← Function.update_eq_self μ x] at h
  exact (hasDerivAt_update_line x μ (x μ)).continuousAt.tendsto.eventually h

@[simp] theorem partialDeriv_const (μ : Fin 4) (c : E) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun _ ↦ c) x = 0 := by simp [partialDeriv_def]
@[simp] theorem partialDeriv_zero (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (0 : (Fin 4 → ℝ) → E) x = 0 := by simp [partialDeriv_def]
theorem partialDeriv_add {μ : Fin 4} {f g : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y ↦ f y + g y) x = partialDeriv μ f x + partialDeriv μ g x := by
  simp only [partialDeriv_def]
  exact deriv_fun_add (differentiableAt_partialLine hf) (differentiableAt_partialLine hg)
theorem partialDeriv_sub {μ : Fin 4} {f g : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y ↦ f y - g y) x = partialDeriv μ f x - partialDeriv μ g x := by
  simp only [partialDeriv_def]
  exact deriv_fun_sub (differentiableAt_partialLine hf) (differentiableAt_partialLine hg)
@[simp] theorem partialDeriv_neg (μ : Fin 4) (f : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ -f y) x = -partialDeriv μ f x := by
  simp only [partialDeriv_def]; exact deriv.fun_neg
@[simp] theorem partialDeriv_const_smul (μ : Fin 4) (c : ℝ) (f : (Fin 4 → ℝ) → E)
    (x : Fin 4 → ℝ) : partialDeriv μ (fun y ↦ c • f y) x = c • partialDeriv μ f x := by
  simp only [partialDeriv_def]; exact deriv_fun_const_smul_field c _
theorem partialDeriv_smul (μ : Fin 4) (c : ℝ) (f : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) :
    partialDeriv μ (c • f) x = c • partialDeriv μ f x := partialDeriv_const_smul μ c f x
theorem partialDeriv_smul_const {μ : Fin 4} {s : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hs : DifferentiableAt ℝ s x) (v : E) :
    partialDeriv μ (fun y ↦ s y • v) x = partialDeriv μ s x • v := by
  simp only [partialDeriv_def]; exact deriv_smul_const (differentiableAt_partialLine hs) v
theorem partialDeriv_smul_fun {μ : Fin 4} {s : (Fin 4 → ℝ) → ℝ} {v : (Fin 4 → ℝ) → E}
    {x : Fin 4 → ℝ} (hs : DifferentiableAt ℝ s x) (hv : DifferentiableAt ℝ v x) :
    partialDeriv μ (fun y ↦ s y • v y) x = partialDeriv μ s x • v x + s x • partialDeriv μ v x := by
  have h1 := (hasDerivAt_partialLine (μ := μ) hs).fun_smul (hasDerivAt_partialLine (μ := μ) hv)
  simpa [Function.update_eq_self, partialDeriv_def, add_comm] using h1.deriv

/-- Affine-phase chain rule: `∂_μ (g (∑ i, c_i x_i)) = c_μ • g'(∑ i, c_i x_i)`. -/
theorem partialDeriv_comp_affine {μ : Fin 4} {c : Fin 4 → ℝ} {g : ℝ → E} {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (∑ i : Fin 4, c i * x i)) :
    partialDeriv μ (fun y ↦ g (∑ i : Fin 4, c i * y i)) x =
      c μ • deriv g (∑ i : Fin 4, c i * x i) := by
  have hsum : ∀ s : ℝ, ∑ i : Fin 4, c i * Function.update x μ s i =
      (∑ i : Fin 4, c i * x i) + c μ * (s - x μ) := fun s ↦ by
    fin_cases μ <;> simp [Fin.sum_univ_four, Function.update] <;> ring
  have hlin : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin 4, c i * Function.update x μ s i) (c μ) (x μ) := by
    simp_rw [hsum]
    simpa using (((hasDerivAt_id (x μ)).sub_const (x μ)).const_mul (c μ)).const_add
      (∑ i : Fin 4, c i * x i)
  have h2 : HasDerivAt g (deriv g (∑ i : Fin 4, c i * x i))
      (∑ i : Fin 4, c i * Function.update x μ (x μ) i) := by
    simpa [Function.update_eq_self] using hg.hasDerivAt
  simpa [partialDeriv_def, Function.comp_def] using (h2.scomp (x μ) hlin).deriv

/-- Coordinate evaluation formula for `partialDeriv` of a 1D function of `x α`. -/
theorem partialDeriv_comp_coord (μ : Fin 4) (g : ℝ → E) (α : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ g (y α)) x = if μ = α then deriv g (x α) else 0 := by
  rw [partialDeriv_def]; split_ifs with h
  · subst h; simp [Function.update_self]
  · simp [Function.update_of_ne (Ne.symm h)]
@[simp] theorem partialDeriv_comp_coord_self (μ : Fin 4) (g : ℝ → E) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ g (y μ)) x = deriv g (x μ) := by simp [partialDeriv_comp_coord]
@[simp] theorem partialDeriv_comp_coord_ne {μ α : Fin 4} (h : μ ≠ α) (g : ℝ → E)
    (x : Fin 4 → ℝ) : partialDeriv μ (fun y ↦ g (y α)) x = 0 := by simp [partialDeriv_comp_coord, h]

private lemma hasFDerivAt_partialDeriv {ν : Fin 4} {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (partialDeriv ν f)
      ((ContinuousLinearMap.apply ℝ E (Pi.single ν (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have h_eq : partialDeriv ν f =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y (Pi.single ν (1 : ℝ)) :=
    ((hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero).mono
      fun _ hy ↦ partialDeriv_fderiv hy
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let ev : ((Fin 4 → ℝ) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E (Pi.single ν (1 : ℝ))
  exact ((ev.hasFDerivAt (x := fderiv ℝ f x)).comp x hf1.hasFDerivAt).congr_of_eventuallyEq h_eq

/-- First partial derivatives of a `C^2` function are differentiable. -/
theorem differentiableAt_partialDeriv {ν : Fin 4} {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (partialDeriv ν f) x :=
  (hasFDerivAt_partialDeriv hf).differentiableAt

/-- Symmetry of mixed second partial derivatives for locally `C^2` functions (Schwarz). -/
theorem partialDeriv_comm_at {μ ν : Fin 4} {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv μ (partialDeriv ν f) x = partialDeriv ν (partialDeriv μ f) x := by
  have hμ := hasFDerivAt_partialDeriv (ν := ν) hf; have hν := hasFDerivAt_partialDeriv (ν := μ) hf
  rw [partialDeriv_fderiv hμ.differentiableAt, hμ.fderiv,
    partialDeriv_fderiv hν.differentiableAt, hν.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single μ 1) (Pi.single ν 1)

/-- Symmetry of mixed second partial derivatives for `C^2` functions. -/
theorem partialDeriv_comm {f : (Fin 4 → ℝ) → E} (hf : ContDiff ℝ 2 f) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : partialDeriv μ (partialDeriv ν f) x = partialDeriv ν (partialDeriv μ f) x :=
  partialDeriv_comm_at hf.contDiffAt

end PartialDeriv

theorem partialDeriv_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Fin 4} {s : Finset ι} {f : ι → (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv μ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDeriv μ (f i) x := by
  have h := HasDerivAt.fun_sum (u := s) (A := fun i t ↦ f i (Function.update x μ t))
    fun i hi ↦ hasDerivAt_partialLine (μ := μ) (hf i hi)
  simpa [partialDeriv_def] using h.deriv

theorem partialDeriv_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Fin 4} (L : E →L[ℝ] F)
    {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f x) :
    partialDeriv μ (fun y ↦ L (f y)) x = L (partialDeriv μ f x) := by
  have h := L.hasFDerivAt.comp_hasDerivAt (x μ) (hasDerivAt_partialLine (μ := μ) hf)
  simpa [partialDeriv_def, Function.comp_def] using h.deriv

/-- Compatibility of `partialDeriv` with the inclusion `su N → Matrix N N ℂ`. -/
theorem coe_partialDeriv_su {N : Type*} [Fintype N] [DecidableEq N]
    {μ : Fin 4} {f : (Fin 4 → ℝ) → su N} {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f x) :
    ((partialDeriv μ f x : su N) : Matrix N N ℂ) =
      partialDeriv μ (fun y ↦ (f y : Matrix N N ℂ)) x := by
  rw [← suValCLM_apply, show (fun y ↦ (f y : Matrix N N ℂ)) = fun y ↦ suValCLM N (f y) from
    funext fun y ↦ (suValCLM_apply (f y)).symm]
  exact (partialDeriv_comp_clm (suValCLM N) (μ := μ) hf).symm

private lemma differentiableAt_matMul {N : Type*} [Fintype N]
    {f g : (Fin 4 → ℝ) → Matrix N N ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ f y * g y) x :=
  ((matMulCLM N).differentiableAt.comp x hf).clm_apply hg

private lemma deriv_complex_mul {u v : ℝ → ℂ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    DifferentiableAt ℝ (fun s ↦ u s * v s) t ∧
      deriv (fun s ↦ u s * v s) t = deriv u t * v t + u t * deriv v t := by
  let iCLM : ℝ →L[ℝ] ℂ :=
    let L : ℝ →ₗ[ℝ] ℂ :=
      { toFun := fun r ↦ (r : ℂ) * Complex.I
        map_add' := fun a b ↦ by push_cast; ring
        map_smul' := fun a b ↦ by simp [Complex.real_smul]; ring }
    ⟨L, L.continuous_of_finiteDimensional⟩
  have hre : ∀ w : ℝ → ℂ, DifferentiableAt ℝ w t → (deriv w t).re = deriv (fun s ↦ (w s).re) t :=
    fun w hw ↦ by simpa [Function.comp_def] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw.hasDerivAt).deriv.symm
  have him : ∀ w : ℝ → ℂ, DifferentiableAt ℝ w t → (deriv w t).im = deriv (fun s ↦ (w s).im) t :=
    fun w hw ↦ by simpa [Function.comp_def] using
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw.hasDerivAt).deriv.symm
  have hur : DifferentiableAt ℝ (fun s ↦ (u s).re) t := Complex.reCLM.differentiableAt.comp t hu
  have hui : DifferentiableAt ℝ (fun s ↦ (u s).im) t := Complex.imCLM.differentiableAt.comp t hu
  have hvr : DifferentiableAt ℝ (fun s ↦ (v s).re) t := Complex.reCLM.differentiableAt.comp t hv
  have hvi : DifferentiableAt ℝ (fun s ↦ (v s).im) t := Complex.imCLM.differentiableAt.comp t hv
  have huv : DifferentiableAt ℝ (fun s ↦ u s * v s) t := by
    rw [show (fun s ↦ u s * v s) = fun s ↦ Complex.ofRealCLM ((u s).re * (v s).re -
        (u s).im * (v s).im) + iCLM ((u s).re * (v s).im + (u s).im * (v s).re) from
      funext fun s ↦ Complex.ext (by simp [Complex.ofRealCLM_apply, iCLM])
        (by simp [Complex.ofRealCLM_apply, iCLM])]
    exact (Complex.ofRealCLM.differentiableAt.comp t ((hur.fun_mul hvr).sub (hui.fun_mul hvi))).add
      (iCLM.differentiableAt.comp t ((hur.fun_mul hvi).add (hui.fun_mul hvr)))
  refine ⟨huv, Complex.ext ?_ ?_⟩
  · rw [hre _ huv, Complex.add_re, Complex.mul_re, Complex.mul_re, hre _ hu, him _ hu, hre _ hv,
      him _ hv]; simp_rw [Complex.mul_re]
    rw [deriv_fun_sub (hur.fun_mul hvr) (hui.fun_mul hvi), deriv_fun_mul hur hvr,
      deriv_fun_mul hui hvi]; ring
  · rw [him _ huv, Complex.add_im, Complex.mul_im, Complex.mul_im, hre _ hu, him _ hu, hre _ hv,
      him _ hv]; simp_rw [Complex.mul_im]
    rw [deriv_fun_add (hur.fun_mul hvi) (hui.fun_mul hvr), deriv_fun_mul hur hvi,
      deriv_fun_mul hui hvr]; ring

theorem partialDeriv_mul {N : Type*} [Fintype N]
    {μ : Fin 4} {f g : (Fin 4 → ℝ) → Matrix N N ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y ↦ f y * g y) x = partialDeriv μ f x * g x + f x * partialDeriv μ g x := by
  ext i j
  have hf_k : ∀ k : N, DifferentiableAt ℝ
      (fun s ↦ entryCLM N i k (f (Function.update x μ s))) (x μ) := fun k ↦
    differentiableAt_partialLine (μ := μ) ((entryCLM N i k).differentiableAt.comp x hf)
  have hg_k : ∀ k : N, DifferentiableAt ℝ
      (fun s ↦ entryCLM N k j (g (Function.update x μ s))) (x μ) := fun k ↦
    differentiableAt_partialLine (μ := μ) ((entryCLM N k j).differentiableAt.comp x hg)
  have he : ∀ (A : (Fin 4 → ℝ) → Matrix N N ℂ) (a b : N), DifferentiableAt ℝ A x →
      deriv (fun s ↦ entryCLM N a b (A (Function.update x μ s))) (x μ) =
        entryCLM N a b (partialDeriv μ A x) :=
    fun A a b hA ↦ partialDeriv_comp_clm (entryCLM N a b) hA
  have hsum : deriv (fun s ↦ ∑ k : N, entryCLM N i k (f (Function.update x μ s)) *
      entryCLM N k j (g (Function.update x μ s))) (x μ) =
      ∑ k : N, (entryCLM N i k (partialDeriv μ f x) * entryCLM N k j (g x) +
        entryCLM N i k (f x) * entryCLM N k j (partialDeriv μ g x)) := by
    rw [deriv_fun_sum fun k _ ↦ (deriv_complex_mul (hf_k k) (hg_k k)).1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(deriv_complex_mul (hf_k k) (hg_k k)).2, he f i k hf, he g k j hg, Function.update_eq_self]
  have hlhs := (he (fun y ↦ f y * g y) i j (differentiableAt_matMul hf hg)).symm
  rw [show (fun s ↦ entryCLM N i j (f (Function.update x μ s) * g (Function.update x μ s))) =
      fun s ↦ ∑ k : N, entryCLM N i k (f (Function.update x μ s)) *
        entryCLM N k j (g (Function.update x μ s)) from funext fun s ↦ by
    simp only [entryCLM_apply, Matrix.mul_apply], hsum, Finset.sum_add_distrib] at hlhs
  simpa only [entryCLM_apply, Matrix.add_apply, Matrix.mul_apply] using hlhs

theorem partialDeriv_conjTranspose {N : Type*} [Fintype N]
    (μ : Fin 4) (f : (Fin 4 → ℝ) → Matrix N N ℂ) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ (f y)ᴴ) x = (partialDeriv μ f x)ᴴ := by
  simp only [partialDeriv_def]; exact deriv.star (f := fun s ↦ f (Function.update x μ s))

theorem partialDeriv_lie {N : Type*} [Fintype N] [DecidableEq N]
    {μ : Fin 4} {f g : (Fin 4 → ℝ) → su N} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y ↦ ⁅f y, g y⁆) x =
      ⁅partialDeriv μ f x, g x⁆ + ⁅f x, partialDeriv μ g x⁆ := by
  have hf' := differentiableAt_coe_su hf; have hg' := differentiableAt_coe_su hg
  have hbr : DifferentiableAt ℝ (fun y ↦ (⁅f y, g y⁆ : Matrix N N ℂ)) x :=
    (differentiableAt_matMul hf' hg').sub (differentiableAt_matMul hg' hf')
  apply Subtype.ext; rw [coe_partialDeriv_su (differentiableAt_su_of_coe hbr), AddMemClass.coe_add]
  change partialDeriv μ (fun y ↦ (f y : Matrix N N ℂ) * g y - g y * f y) x = _
  rw [partialDeriv_sub (differentiableAt_matMul hf' hg') (differentiableAt_matMul hg' hf'),
    partialDeriv_mul hf' hg', partialDeriv_mul hg' hf',
    ← coe_partialDeriv_su hf, ← coe_partialDeriv_su hg]
  change _ = ((_ : Matrix N N ℂ) * _ - _ * _) + ((_ : Matrix N N ℂ) * _ - _ * _)
  noncomm_ring

/-! ### 4D Minkowski Yang-Mills operators and energy-momentum tensor -/

/-- Minkowski metric `η_{μν} = diag(1, -1, -1, -1)` on 4D spacetime `Fin 4`. -/
def minkowskiEta (μ ν : Fin 4) : ℝ := if μ = ν then (if μ = 0 then 1 else -1) else 0
theorem minkowskiEta_def (μ ν : Fin 4) :
    minkowskiEta μ ν = if μ = ν then (if μ = 0 then 1 else -1) else 0 := by unfold minkowskiEta; rfl
@[simp] theorem minkowskiEta_zero_zero : minkowskiEta 0 0 = 1 := by simp [minkowskiEta_def]
@[simp] theorem minkowskiEta_diag_ne_zero {μ : Fin 4} (h : μ ≠ 0) : minkowskiEta μ μ = -1 := by
  simp [minkowskiEta_def, h]
@[simp] theorem minkowskiEta_ne {μ ν : Fin 4} (h : μ ≠ ν) : minkowskiEta μ ν = 0 := by
  simp [minkowskiEta_def, h]
theorem minkowskiEta_symm (μ ν : Fin 4) : minkowskiEta μ ν = minkowskiEta ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp

section MinkowskiSu
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Covariant Yang-Mills field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]` in `su(N)`. -/
noncomputable def ymFieldStrength (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : su N :=
  partialDeriv μ (A ν) x - partialDeriv ν (A μ) x + ⁅A μ x, A ν x⁆
theorem ymFieldStrength_def (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymFieldStrength A μ ν x = partialDeriv μ (A ν) x - partialDeriv ν (A μ) x + ⁅A μ x, A ν x⁆ :=
  by unfold ymFieldStrength; rfl
@[simp] theorem ymFieldStrength_self (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ : Fin 4)
    (x : Fin 4 → ℝ) : ymFieldStrength A μ μ x = 0 := by simp [ymFieldStrength_def]
theorem ymFieldStrength_swap (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymFieldStrength A ν μ x = -ymFieldStrength A μ ν x := by
  rw [ymFieldStrength_def, ymFieldStrength_def, ← lie_skew (A μ x) (A ν x)]; abel

/-- Contravariant Minkowski field strength `F^{μν} = η^{μα} η^{νβ} F_{αβ}`. -/
noncomputable def ymContravariantField (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : su N :=
  ∑ α : Fin 4, ∑ β : Fin 4, (minkowskiEta μ α * minkowskiEta ν β) • ymFieldStrength A α β x
theorem ymContravariantField_def (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymContravariantField A μ ν x = ∑ α : Fin 4, ∑ β : Fin 4,
      (minkowskiEta μ α * minkowskiEta ν β) • ymFieldStrength A α β x := by
  unfold ymContravariantField; rfl
@[simp] theorem ymContravariantField_eq (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : ymContravariantField A μ ν x =
      (minkowskiEta μ μ * minkowskiEta ν ν) • ymFieldStrength A μ ν x := by
  rw [ymContravariantField_def, Finset.sum_eq_single μ (fun α _ hα ↦ by simp [hα.symm]) (by simp)]
  exact Finset.sum_eq_single ν (fun β _ hβ ↦ by simp [hβ.symm]) (by simp)
theorem ymContravariantField_self (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ : Fin 4)
    (x : Fin 4 → ℝ) : ymContravariantField A μ μ x = 0 := by simp
theorem ymContravariantField_swap (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymContravariantField A ν μ x = -ymContravariantField A μ ν x := by
  rw [ymContravariantField_eq, ymContravariantField_eq, ymFieldStrength_swap, smul_neg, mul_comm]

/-- Covariant Yang-Mills current `(D_μ F^{μν})(x)` in `su(N)`. -/
noncomputable def ymCurrent (A : Fin 4 → (Fin 4 → ℝ) → su N) (ν : Fin 4) (x : Fin 4 → ℝ) : su N :=
  ∑ μ : Fin 4,
    (partialDeriv μ (ymContravariantField A μ ν) x + ⁅A μ x, ymContravariantField A μ ν x⁆)
theorem ymCurrent_def (A : Fin 4 → (Fin 4 → ℝ) → su N) (ν : Fin 4) (x : Fin 4 → ℝ) :
    ymCurrent A ν x = ∑ μ : Fin 4, (partialDeriv μ (ymContravariantField A μ ν) x +
      ⁅A μ x, ymContravariantField A μ ν x⁆) := by unfold ymCurrent; rfl

/-- Pure Yang-Mills equations `D_μ F^{μν} = 0` on 4D Minkowski spacetime. -/
def IsYangMillsSolution (A : Fin 4 → (Fin 4 → ℝ) → su N) : Prop :=
  ∀ x : Fin 4 → ℝ, ∀ ν : Fin 4, ymCurrent A ν x = 0
theorem isYangMillsSolution_iff (A : Fin 4 → (Fin 4 → ℝ) → su N) :
    IsYangMillsSolution A ↔ ∀ x : Fin 4 → ℝ, ∀ ν : Fin 4, ymCurrent A ν x = 0 := by
  unfold IsYangMillsSolution; rfl

/-- Gauge-invariant Yang-Mills energy-momentum tensor
`T_{μν} = 2 tr(F_{μλ} F_ν{}^λ - (1/4) η_{μν} F_{αβ} F^{αβ})`. -/
noncomputable def ymEnergyMomentum (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  2 * (∑ lam : Fin 4, minkowskiEta lam lam * (Matrix.trace
    ((ymFieldStrength A μ lam x : Matrix N N ℂ) * (ymFieldStrength A ν lam x : Matrix N N ℂ))).re) -
  (1 / 2) * minkowskiEta μ ν * (∑ α : Fin 4, ∑ β : Fin 4, minkowskiEta α α * minkowskiEta β β *
    (Matrix.trace ((ymFieldStrength A α β x : Matrix N N ℂ) *
      (ymFieldStrength A α β x : Matrix N N ℂ))).re)
theorem ymEnergyMomentum_def (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymEnergyMomentum A μ ν x =
      2 * (∑ lam : Fin 4, minkowskiEta lam lam * (Matrix.trace
        ((ymFieldStrength A μ lam x : Matrix N N ℂ) *
          (ymFieldStrength A ν lam x : Matrix N N ℂ))).re) -
      (1 / 2) * minkowskiEta μ ν * (∑ α : Fin 4, ∑ β : Fin 4, minkowskiEta α α * minkowskiEta β β *
        (Matrix.trace ((ymFieldStrength A α β x : Matrix N N ℂ) *
          (ymFieldStrength A α β x : Matrix N N ℂ))).re) := by unfold ymEnergyMomentum; rfl

/-- Contravariant momentum flux (Poynting vector along `z`): `S_z = T^{03} = -T_{03}`. -/
noncomputable def ymPoyntingZ (A : Fin 4 → (Fin 4 → ℝ) → su N) (x : Fin 4 → ℝ) : ℝ :=
  -ymEnergyMomentum A 0 3 x
theorem ymPoyntingZ_def (A : Fin 4 → (Fin 4 → ℝ) → su N) (x : Fin 4 → ℝ) :
    ymPoyntingZ A x = -ymEnergyMomentum A 0 3 x := by unfold ymPoyntingZ; rfl

private lemma trace_su_mul_re_eq (X Y : su N) :
    (Matrix.trace ((X : Matrix N N ℂ) * (Y : Matrix N N ℂ))).re =
      -traceBilinForm N (X : Matrix N N ℂ) (Y : Matrix N N ℂ) := by
  rw [traceBilinForm_apply, conjTranspose_eq_neg_of_mem_su X.2, Matrix.neg_mul, Matrix.trace_neg,
    Complex.neg_re, neg_neg]
private lemma traceBilinForm_ymFieldStrength_swap (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : traceBilinForm N (ymFieldStrength A ν μ x : Matrix N N ℂ)
      (ymFieldStrength A ν μ x : Matrix N N ℂ) = traceBilinForm N
        (ymFieldStrength A μ ν x : Matrix N N ℂ) (ymFieldStrength A μ ν x : Matrix N N ℂ) := by
  rw [ymFieldStrength_swap A μ ν x, NegMemClass.coe_neg, map_neg, LinearMap.map_neg,
    LinearMap.neg_apply, neg_neg]

/-- Energy density `T_{00} = (1 / 2) (E² + B²)` expressed via `traceBilinForm`. -/
theorem ymEnergyMomentum_00_eq (A : Fin 4 → (Fin 4 → ℝ) → su N) (x : Fin 4 → ℝ) :
    ymEnergyMomentum A 0 0 x =
      traceBilinForm N (ymFieldStrength A 0 1 x : Matrix N N ℂ)
          (ymFieldStrength A 0 1 x : Matrix N N ℂ) +
        traceBilinForm N (ymFieldStrength A 0 2 x : Matrix N N ℂ)
          (ymFieldStrength A 0 2 x : Matrix N N ℂ) +
        traceBilinForm N (ymFieldStrength A 0 3 x : Matrix N N ℂ)
          (ymFieldStrength A 0 3 x : Matrix N N ℂ) +
        traceBilinForm N (ymFieldStrength A 1 2 x : Matrix N N ℂ)
          (ymFieldStrength A 1 2 x : Matrix N N ℂ) +
        traceBilinForm N (ymFieldStrength A 1 3 x : Matrix N N ℂ)
          (ymFieldStrength A 1 3 x : Matrix N N ℂ) +
        traceBilinForm N (ymFieldStrength A 2 3 x : Matrix N N ℂ)
          (ymFieldStrength A 2 3 x : Matrix N N ℂ) := by
  rw [ymEnergyMomentum_def]
  simp only [Fin.sum_univ_four, Fin.isValue, trace_su_mul_re_eq, ymFieldStrength_self,
    ZeroMemClass.coe_zero, map_zero, neg_zero, mul_zero, add_zero, zero_add]
  rw [traceBilinForm_ymFieldStrength_swap A 0 1 x, traceBilinForm_ymFieldStrength_swap A 0 2 x,
    traceBilinForm_ymFieldStrength_swap A 0 3 x, traceBilinForm_ymFieldStrength_swap A 1 2 x,
    traceBilinForm_ymFieldStrength_swap A 1 3 x, traceBilinForm_ymFieldStrength_swap A 2 3 x]
  simp only [minkowskiEta_def, Fin.isValue]; norm_num; ring

/-- Covariant `03` energy-momentum component `T_{03} = 2 (⟨F₀₁, F₃₁⟩ + ⟨F₀₂, F₃₂⟩)`. -/
theorem ymEnergyMomentum_03_eq (A : Fin 4 → (Fin 4 → ℝ) → su N) (x : Fin 4 → ℝ) :
    ymEnergyMomentum A 0 3 x =
      2 * (traceBilinForm N (ymFieldStrength A 0 1 x : Matrix N N ℂ)
          (ymFieldStrength A 3 1 x : Matrix N N ℂ) +
        traceBilinForm N (ymFieldStrength A 0 2 x : Matrix N N ℂ)
          (ymFieldStrength A 3 2 x : Matrix N N ℂ)) := by
  rw [ymEnergyMomentum_def]; simp [Fin.sum_univ_four, trace_su_mul_re_eq]; ring

/-- Contravariant `z`-Poynting flux `S_z = T^{03} = -2 (⟨F₀₁, F₃₁⟩ + ⟨F₀₂, F₃₂⟩)`. -/
theorem ymPoyntingZ_eq (A : Fin 4 → (Fin 4 → ℝ) → su N) (x : Fin 4 → ℝ) :
    ymPoyntingZ A x =
      -2 * (traceBilinForm N (ymFieldStrength A 0 1 x : Matrix N N ℂ)
          (ymFieldStrength A 3 1 x : Matrix N N ℂ) +
        traceBilinForm N (ymFieldStrength A 0 2 x : Matrix N N ℂ)
          (ymFieldStrength A 3 2 x : Matrix N N ℂ)) := by
  rw [ymPoyntingZ_def, ymEnergyMomentum_03_eq]; ring

end MinkowskiSu

/-! ### Maurer-Cartan flatness, gauge covariance, and dynamical deformation ansatz -/

section MatrixGauge
variable {N : Type*} [Fintype N]

/-- Gauge conjugation `Uᴴ * A * U`. -/
def gaugeConjugate (U A : Matrix N N ℂ) : Matrix N N ℂ := Uᴴ * A * U
theorem gaugeConjugate_def (U A : Matrix N N ℂ) : gaugeConjugate U A = Uᴴ * A * U := by
  unfold gaugeConjugate; rfl
@[simp] theorem gaugeConjugate_one [DecidableEq N] (A : Matrix N N ℂ) :
    gaugeConjugate 1 A = A := by simp [gaugeConjugate_def]
@[simp] theorem gaugeConjugate_zero (U : Matrix N N ℂ) : gaugeConjugate U 0 = 0 := by
  simp [gaugeConjugate_def]
theorem gaugeConjugate_add (U A B : Matrix N N ℂ) :
    gaugeConjugate U (A + B) = gaugeConjugate U A + gaugeConjugate U B := by
  simp [gaugeConjugate_def, Matrix.mul_add, Matrix.add_mul]
theorem gaugeConjugate_sub (U A B : Matrix N N ℂ) :
    gaugeConjugate U (A - B) = gaugeConjugate U A - gaugeConjugate U B := by
  simp [gaugeConjugate_def, Matrix.mul_sub, Matrix.sub_mul]
theorem gaugeConjugate_neg (U A : Matrix N N ℂ) :
    gaugeConjugate U (-A) = -gaugeConjugate U A := by simp [gaugeConjugate_def]
theorem gaugeConjugate_smul (U : Matrix N N ℂ) (r : ℝ) (A : Matrix N N ℂ) :
    gaugeConjugate U (r • A) = r • gaugeConjugate U A := by simp [gaugeConjugate_def]
theorem gaugeConjugate_mul_of_unitary [DecidableEq N] {U : Matrix N N ℂ}
    (hU : U ∈ unitaryGroup N ℂ) (A B : Matrix N N ℂ) :
    gaugeConjugate U A * gaugeConjugate U B = gaugeConjugate U (A * B) := by
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  calc (Uᴴ * A * U) * (Uᴴ * B * U) = Uᴴ * A * (U * Uᴴ) * B * U := by noncomm_ring
    _ = Uᴴ * (A * B) * U := by rw [hUU]; noncomm_ring
theorem gaugeConjugate_mem_u [DecidableEq N] (U : Matrix N N ℂ) {A : Matrix N N ℂ}
    (hA : A ∈ u N) : gaugeConjugate U A ∈ u N := by
  rw [mem_u, gaugeConjugate_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_eq_neg_of_mem_u hA]; noncomm_ring
theorem gaugeConjugate_mem_su [DecidableEq N] {U : Matrix N N ℂ} (hU : U ∈ unitaryGroup N ℂ)
    {A : Matrix N N ℂ} (hA : A ∈ su N) : gaugeConjugate U A ∈ su N := by
  rw [mem_su_iff_mem_u_and_trace_eq_zero]
  refine ⟨gaugeConjugate_mem_u U (su_le_u N hA), ?_⟩
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  rw [gaugeConjugate_def, Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ (A * U),
    Matrix.mul_assoc A U Uᴴ, hUU, Matrix.mul_one, trace_eq_zero_of_mem_su hA]

/-- Maurer-Cartan pure-gauge connection `A_μ^{vac}(x) = U(x)ᴴ ∂_μ U(x)`. -/
noncomputable def maurerCartanConn (U : (Fin 4 → ℝ) → Matrix N N ℂ) (μ : Fin 4)
    (x : Fin 4 → ℝ) : Matrix N N ℂ := (U x)ᴴ * partialDeriv μ U x
theorem maurerCartanConn_def (U : (Fin 4 → ℝ) → Matrix N N ℂ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    maurerCartanConn U μ x = (U x)ᴴ * partialDeriv μ U x := by unfold maurerCartanConn; rfl

/-- For unitary `U`, `Uᴴ ∂_μ U` lies in the skew-Hermitian Lie algebra `u(N)`. -/
theorem maurerCartanConn_mem_u [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ} {μ : Fin 4}
    {x : Fin 4 → ℝ} (hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ) (hU : DifferentiableAt ℝ U x) :
    maurerCartanConn U μ x ∈ u N := by
  rw [mem_u, maurerCartanConn_def, conjTranspose_mul, conjTranspose_conjTranspose]
  have h1 : (fun y ↦ (U y)ᴴ * U y) = fun _ ↦ (1 : Matrix N N ℂ) :=
    funext fun y ↦ mem_unitaryGroup_iff'.mp (hU_unit y)
  have h0 := partialDeriv_mul (μ := μ) (differentiableAt_conjTranspose hU) hU
  have hsum : (partialDeriv μ U x)ᴴ * U x + (U x)ᴴ * partialDeriv μ U x = 0 := by
    rw [← partialDeriv_conjTranspose μ U x, ← h0, h1, partialDeriv_const]
  exact eq_neg_of_add_eq_zero_left hsum

/-- For special unitary `U`, `Uᴴ ∂_μ U` has vanishing trace and lies in `su(N)`. -/
theorem maurerCartanConn_mem_su [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ} {μ : Fin 4}
    {x : Fin 4 → ℝ} (hU_su : ∀ y, U y ∈ specialUnitaryGroup N ℂ)
    (hU : DifferentiableAt ℝ U x) : maurerCartanConn U μ x ∈ su N := by
  have hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ := fun y ↦ (hU_su y).1
  rw [mem_su_iff_mem_u_and_trace_eq_zero]; refine ⟨maurerCartanConn_mem_u hU_unit hU, ?_⟩
  have hUU : U x * (U x)ᴴ = 1 := mem_unitaryGroup_iff.mp (hU_unit x)
  have hX : partialDeriv μ U x = U (Function.update x μ (x μ)) * maurerCartanConn U μ x := by
    rw [Function.update_eq_self, maurerCartanConn_def, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hdet := Matrix.hasDerivAt_det_of_mul_right (A := fun _ ↦ maurerCartanConn U μ x)
    ((hasDerivAt_partialLine (μ := μ) hU).congr_deriv hX)
  rw [show (fun s : ℝ ↦ (U (Function.update x μ s)).det) = fun _ ↦ (1 : ℂ) from
    funext fun s ↦ (mem_specialUnitaryGroup_iff.mp (hU_su _)).2] at hdet
  have hmul : (U (Function.update x μ (x μ))).det * (maurerCartanConn U μ x).trace = 0 :=
    hdet.unique (hasDerivAt_const (x μ) (1 : ℂ))
  rw [Function.update_eq_self, (mem_specialUnitaryGroup_iff.mp (hU_su x)).2, one_mul] at hmul
  exact hmul

/-- Matrix-valued Yang-Mills field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]`. -/
noncomputable def matrixFieldStrength (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : Matrix N N ℂ :=
  partialDeriv μ (A ν) x - partialDeriv ν (A μ) x + (A μ x * A ν x - A ν x * A μ x)
theorem matrixFieldStrength_def (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : matrixFieldStrength A μ ν x =
      partialDeriv μ (A ν) x - partialDeriv ν (A μ) x + (A μ x * A ν x - A ν x * A μ x) := by
  unfold matrixFieldStrength; rfl
@[simp] theorem matrixFieldStrength_self (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (μ : Fin 4)
    (x : Fin 4 → ℝ) : matrixFieldStrength A μ μ x = 0 := by simp [matrixFieldStrength_def]
theorem matrixFieldStrength_swap (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : matrixFieldStrength A ν μ x = -matrixFieldStrength A μ ν x := by
  rw [matrixFieldStrength_def, matrixFieldStrength_def]; abel

theorem coe_ymFieldStrength [DecidableEq N] {A : Fin 4 → (Fin 4 → ℝ) → su N} {μ ν : Fin 4}
    {x : Fin 4 → ℝ} (hAμ : DifferentiableAt ℝ (A μ) x) (hAν : DifferentiableAt ℝ (A ν) x) :
    (ymFieldStrength A μ ν x : Matrix N N ℂ) =
      matrixFieldStrength (fun α y ↦ (A α y : Matrix N N ℂ)) μ ν x := by
  rw [ymFieldStrength_def, matrixFieldStrength_def, AddMemClass.coe_add,
    AddSubgroupClass.coe_sub, coe_partialDeriv_su hAν, coe_partialDeriv_su hAμ]; rfl

private lemma partialDeriv_conjTranspose_unitary [DecidableEq N]
    {U : (Fin 4 → ℝ) → Matrix N N ℂ} {μ : Fin 4} {x : Fin 4 → ℝ}
    (hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ) (hU : DifferentiableAt ℝ U x) :
    partialDeriv μ (fun y ↦ (U y)ᴴ) x = -maurerCartanConn U μ x * (U x)ᴴ := by
  have hmem := conjTranspose_eq_neg_of_mem_u (maurerCartanConn_mem_u (μ := μ) hU_unit hU)
  rw [partialDeriv_conjTranspose]
  have hUU : U x * (U x)ᴴ = 1 := mem_unitaryGroup_iff.mp (hU_unit x)
  calc (partialDeriv μ U x)ᴴ = (partialDeriv μ U x)ᴴ * (U x * (U x)ᴴ) := by
        rw [hUU, Matrix.mul_one]
    _ = ((U x)ᴴ * partialDeriv μ U x)ᴴ * (U x)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = -maurerCartanConn U μ x * (U x)ᴴ := by rw [← maurerCartanConn_def, hmem, Matrix.neg_mul]

private lemma differentiableAt_maurerCartanConn {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    (hU : ContDiff ℝ 2 U) (ν : Fin 4) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (maurerCartanConn U ν) x :=
  differentiableAt_matMul (differentiableAt_conjTranspose (hU.differentiable two_ne_zero x))
    (differentiableAt_partialDeriv hU.contDiffAt)

private lemma partialDeriv_maurerCartanConn [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    (hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ) (hU : ContDiff ℝ 2 U) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (maurerCartanConn U ν) x = -(maurerCartanConn U μ x * maurerCartanConn U ν x) +
      (U x)ᴴ * partialDeriv μ (partialDeriv ν U) x := by
  have hmul := partialDeriv_mul (μ := μ)
    (differentiableAt_conjTranspose (hU.differentiable two_ne_zero x))
    (differentiableAt_partialDeriv (ν := ν) (f := U) hU.contDiffAt)
  rw [partialDeriv_conjTranspose_unitary hU_unit (hU.differentiable two_ne_zero x)] at hmul
  change partialDeriv μ (fun y ↦ (U y)ᴴ * partialDeriv ν U y) x = _
  rw [hmul]; simp only [maurerCartanConn_def]; noncomm_ring

/-- Maurer-Cartan flatness identity: `F_{μν}(Uᴴ ∂ U) = 0` for `C^2` unitary `U`. -/
theorem matrixFieldStrength_maurerCartanConn [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    (hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ) (hU : ContDiff ℝ 2 U) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    matrixFieldStrength (maurerCartanConn U) μ ν x = 0 := by
  rw [matrixFieldStrength_def, partialDeriv_maurerCartanConn hU_unit hU μ ν x,
    partialDeriv_maurerCartanConn hU_unit hU ν μ x, partialDeriv_comm hU μ ν x]; noncomm_ring

/-- Expanded Maurer-Cartan flatness equation
`∂_μ A_ν^{vac} - ∂_ν A_μ^{vac} + [A_μ^{vac}, A_ν^{vac}] = 0`. -/
theorem maurerCartan_fieldStrength_eq_zero [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    (hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ) (hU : ContDiff ℝ 2 U) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (maurerCartanConn U ν) x - partialDeriv ν (maurerCartanConn U μ) x +
      ⁅maurerCartanConn U μ x, maurerCartanConn U ν x⁆ = 0 :=
  matrixFieldStrength_maurerCartanConn hU_unit hU μ ν x

/-- Gauge-transformed matrix connection `A_μ^U = Uᴴ A_μ U + Uᴴ ∂_μ U`. -/
noncomputable def gaugeTransformedConn (U : (Fin 4 → ℝ) → Matrix N N ℂ)
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (μ : Fin 4) (x : Fin 4 → ℝ) : Matrix N N ℂ :=
  (U x)ᴴ * A μ x * U x + (U x)ᴴ * partialDeriv μ U x
theorem gaugeTransformedConn_def (U : (Fin 4 → ℝ) → Matrix N N ℂ)
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    gaugeTransformedConn U A μ x = (U x)ᴴ * A μ x * U x + (U x)ᴴ * partialDeriv μ U x := by
  unfold gaugeTransformedConn; rfl
theorem gaugeTransformedConn_eq (U : (Fin 4 → ℝ) → Matrix N N ℂ)
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    gaugeTransformedConn U A μ x = gaugeConjugate (U x) (A μ x) + maurerCartanConn U μ x := by
  unfold gaugeTransformedConn gaugeConjugate maurerCartanConn; rfl
theorem gaugeTransformedConn_mem_u [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ} {μ : Fin 4} {x : Fin 4 → ℝ}
    (hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ) (hU : DifferentiableAt ℝ U x)
    (hA : A μ x ∈ u N) : gaugeTransformedConn U A μ x ∈ u N :=
  (u N).add_mem (gaugeConjugate_mem_u (U x) hA) (maurerCartanConn_mem_u hU_unit hU)
theorem gaugeTransformedConn_mem_su [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ} {μ : Fin 4} {x : Fin 4 → ℝ}
    (hU_su : ∀ y, U y ∈ specialUnitaryGroup N ℂ) (hU : DifferentiableAt ℝ U x)
    (hA : A μ x ∈ su N) : gaugeTransformedConn U A μ x ∈ su N :=
  (su N).add_mem (gaugeConjugate_mem_su (hU_su x).1 hA) (maurerCartanConn_mem_su hU_su hU)

private lemma differentiableAt_gaugeConjugate {U f : (Fin 4 → ℝ) → Matrix N N ℂ} {x : Fin 4 → ℝ}
    (hU : DifferentiableAt ℝ U x) (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ gaugeConjugate (U y) (f y)) x :=
  differentiableAt_matMul (differentiableAt_matMul (differentiableAt_conjTranspose hU) hf) hU

private lemma partialDeriv_gaugeConjugate [DecidableEq N] {U f : (Fin 4 → ℝ) → Matrix N N ℂ}
    {μ : Fin 4} {x : Fin 4 → ℝ} (hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ)
    (hU : DifferentiableAt ℝ U x) (hf : DifferentiableAt ℝ f x) :
    partialDeriv μ (fun y ↦ gaugeConjugate (U y) (f y)) x =
      gaugeConjugate (U x) (partialDeriv μ f x) +
        (gaugeConjugate (U x) (f x) * maurerCartanConn U μ x -
          maurerCartanConn U μ x * gaugeConjugate (U x) (f x)) := by
  have hUU : U x * (U x)ᴴ = 1 := mem_unitaryGroup_iff.mp (hU_unit x)
  have hU_mc : partialDeriv μ U x = U x * maurerCartanConn U μ x := by
    rw [maurerCartanConn_def, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hU' := differentiableAt_conjTranspose hU
  change partialDeriv μ (fun y ↦ ((U y)ᴴ * f y) * U y) x = _
  rw [partialDeriv_mul (μ := μ) (differentiableAt_matMul hU' hf) hU,
    partialDeriv_mul (μ := μ) hU' hf, partialDeriv_conjTranspose_unitary hU_unit hU, hU_mc]
  simp only [gaugeConjugate_def]; noncomm_ring

/-- Gauge covariance of Yang-Mills field strength: `F_{μν}(A^U) = Uᴴ F_{μν}(A) U`. -/
theorem matrixFieldStrength_gaugeTransformedConn [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ} (hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ)
    (hU : ContDiff ℝ 2 U) {μ ν : Fin 4} {x : Fin 4 → ℝ}
    (hAμ : DifferentiableAt ℝ (A μ) x) (hAν : DifferentiableAt ℝ (A ν) x) :
    matrixFieldStrength (gaugeTransformedConn U A) μ ν x =
      gaugeConjugate (U x) (matrixFieldStrength A μ ν x) := by
  have hUx := hU.differentiable two_ne_zero x
  have h_conn : ∀ α, gaugeTransformedConn U A α =
      fun y ↦ gaugeConjugate (U y) (A α y) + maurerCartanConn U α y :=
    fun α ↦ funext fun y ↦ gaugeTransformedConn_eq U A α y
  rw [matrixFieldStrength_def, h_conn ν, h_conn μ,
    partialDeriv_add (differentiableAt_gaugeConjugate hUx hAν)
      (differentiableAt_maurerCartanConn hU ν x),
    partialDeriv_add (differentiableAt_gaugeConjugate hUx hAμ)
      (differentiableAt_maurerCartanConn hU μ x),
    partialDeriv_gaugeConjugate hU_unit hUx hAν, partialDeriv_gaugeConjugate hU_unit hUx hAμ]
  have hmc := matrixFieldStrength_maurerCartanConn hU_unit hU μ ν x
  rw [matrixFieldStrength_def] at hmc
  rw [matrixFieldStrength_def, gaugeConjugate_add, gaugeConjugate_sub, gaugeConjugate_sub,
    ← gaugeConjugate_mul_of_unitary (hU_unit x) (A μ x) (A ν x),
    ← gaugeConjugate_mul_of_unitary (hU_unit x) (A ν x) (A μ x)]
  calc _ = (gaugeConjugate (U x) (partialDeriv μ (A ν) x) -
          gaugeConjugate (U x) (partialDeriv ν (A μ) x) +
          (gaugeConjugate (U x) (A μ x) * gaugeConjugate (U x) (A ν x) -
            gaugeConjugate (U x) (A ν x) * gaugeConjugate (U x) (A μ x))) +
        (partialDeriv μ (maurerCartanConn U ν) x - partialDeriv ν (maurerCartanConn U μ) x +
          (maurerCartanConn U μ x * maurerCartanConn U ν x -
            maurerCartanConn U ν x * maurerCartanConn U μ x)) := by noncomm_ring
    _ = _ := by rw [hmc, add_zero]

/-- Matrix-valued contravariant Minkowski field strength. -/
noncomputable def matrixContravariantField (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : Matrix N N ℂ :=
  ∑ α : Fin 4, ∑ β : Fin 4, (minkowskiEta μ α * minkowskiEta ν β) • matrixFieldStrength A α β x
theorem matrixContravariantField_def (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : matrixContravariantField A μ ν x = ∑ α : Fin 4, ∑ β : Fin 4,
      (minkowskiEta μ α * minkowskiEta ν β) • matrixFieldStrength A α β x := by
  unfold matrixContravariantField; rfl
@[simp] theorem matrixContravariantField_eq (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) : matrixContravariantField A μ ν x =
      (minkowskiEta μ μ * minkowskiEta ν ν) • matrixFieldStrength A μ ν x := by
  rw [matrixContravariantField_def,
    Finset.sum_eq_single μ (fun α _ hα ↦ by simp [hα.symm]) (by simp)]
  exact Finset.sum_eq_single ν (fun β _ hβ ↦ by simp [hβ.symm]) (by simp)

/-- Matrix-valued Minkowski Yang-Mills current `(D_μ F^{μν})(x)`. -/
noncomputable def matrixYmCurrent (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (ν : Fin 4)
    (x : Fin 4 → ℝ) : Matrix N N ℂ :=
  ∑ μ : Fin 4, (partialDeriv μ (matrixContravariantField A μ ν) x +
    (A μ x * matrixContravariantField A μ ν x - matrixContravariantField A μ ν x * A μ x))
theorem matrixYmCurrent_def (A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    matrixYmCurrent A ν x = ∑ μ : Fin 4, (partialDeriv μ (matrixContravariantField A μ ν) x +
      (A μ x * matrixContravariantField A μ ν x - matrixContravariantField A μ ν x * A μ x)) := by
  unfold matrixYmCurrent; rfl

private lemma differentiableAt_matrixContravariantField {A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ}
    (hA : ∀ α, ContDiff ℝ 2 (A α)) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (matrixContravariantField A μ ν) x := by
  have h3 := (hA μ).differentiable two_ne_zero x; have h4 := (hA ν).differentiable two_ne_zero x
  have hfs : DifferentiableAt ℝ (matrixFieldStrength A μ ν) x :=
    ((differentiableAt_partialDeriv (hA ν).contDiffAt).sub
      (differentiableAt_partialDeriv (hA μ).contDiffAt)).add
      ((differentiableAt_matMul h3 h4).sub (differentiableAt_matMul h4 h3))
  rw [show matrixContravariantField A μ ν =
      fun y ↦ (minkowskiEta μ μ * minkowskiEta ν ν) • matrixFieldStrength A μ ν y from
    funext fun y ↦ matrixContravariantField_eq A μ ν y]
  exact hfs.const_smul (minkowskiEta μ μ * minkowskiEta ν ν)

private lemma matrixContravariantField_gaugeTransformedConn [DecidableEq N]
    {U : (Fin 4 → ℝ) → Matrix N N ℂ} {A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ}
    (hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ) (hU : ContDiff ℝ 2 U)
    (hA : ∀ α y, DifferentiableAt ℝ (A α) y) (μ ν : Fin 4) (y : Fin 4 → ℝ) :
    matrixContravariantField (gaugeTransformedConn U A) μ ν y =
      gaugeConjugate (U y) (matrixContravariantField A μ ν y) := by
  rw [matrixContravariantField_eq, matrixContravariantField_eq,
    matrixFieldStrength_gaugeTransformedConn hU_unit hU (hA μ y) (hA ν y), gaugeConjugate_smul]

/-- Gauge covariance of the Yang-Mills current: `D_μ(A^U) F^{μν}(A^U) = Uᴴ (D_μ F^{μν}) U`. -/
theorem gaugeCovariant_matrixYmCurrent [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ} (hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ)
    (hU : ContDiff ℝ 2 U) (hA : ∀ α, ContDiff ℝ 2 (A α)) (ν : Fin 4) (x : Fin 4 → ℝ) :
    matrixYmCurrent (gaugeTransformedConn U A) ν x =
      gaugeConjugate (U x) (matrixYmCurrent A ν x) := by
  rw [matrixYmCurrent_def, matrixYmCurrent_def]
  have h_sum : gaugeConjugate (U x) (∑ μ : Fin 4,
      (partialDeriv μ (matrixContravariantField A μ ν) x +
        (A μ x * matrixContravariantField A μ ν x -
          matrixContravariantField A μ ν x * A μ x))) =
      ∑ μ : Fin 4, gaugeConjugate (U x) (partialDeriv μ (matrixContravariantField A μ ν) x +
        (A μ x * matrixContravariantField A μ ν x -
          matrixContravariantField A μ ν x * A μ x)) := by
    simp only [gaugeConjugate_def, Finset.mul_sum, Finset.sum_mul]
  rw [h_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [show matrixContravariantField (gaugeTransformedConn U A) μ ν =
      fun y ↦ gaugeConjugate (U y) (matrixContravariantField A μ ν y) from funext fun y ↦
        matrixContravariantField_gaugeTransformedConn hU_unit hU
          (fun α z ↦ (hA α).differentiable two_ne_zero z) μ ν y,
    partialDeriv_gaugeConjugate hU_unit (hU.differentiable two_ne_zero x)
      (differentiableAt_matrixContravariantField hA μ ν x)]
  dsimp only; rw [gaugeTransformedConn_eq, gaugeConjugate_add, gaugeConjugate_sub,
    ← gaugeConjugate_mul_of_unitary (hU_unit x), ← gaugeConjugate_mul_of_unitary (hU_unit x)]
  noncomm_ring

/-- Every pure-gauge Maurer-Cartan connection `Uᴴ ∂_μ U` has identically zero Yang-Mills current. -/
theorem matrixYmCurrent_maurerCartanConn [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    (hU_unit : ∀ y, U y ∈ unitaryGroup N ℂ) (hU : ContDiff ℝ 2 U) (ν : Fin 4) (x : Fin 4 → ℝ) :
    matrixYmCurrent (maurerCartanConn U) ν x = 0 := by
  have hzero : ∀ μ : Fin 4, matrixContravariantField (maurerCartanConn U) μ ν = 0 := fun μ ↦ by
    ext y i j; simp [matrixFieldStrength_maurerCartanConn hU_unit hU μ ν y]
  rw [matrixYmCurrent_def]; exact Finset.sum_eq_zero fun μ _ ↦ by rw [hzero μ]; simp

private lemma coe_ymContravariantField [DecidableEq N] {A : Fin 4 → (Fin 4 → ℝ) → su N}
    {μ ν : Fin 4} {x : Fin 4 → ℝ} (hAμ : DifferentiableAt ℝ (A μ) x)
    (hAν : DifferentiableAt ℝ (A ν) x) :
    ((ymContravariantField A μ ν x : su N) : Matrix N N ℂ) =
      matrixContravariantField (fun α y ↦ (A α y : Matrix N N ℂ)) μ ν x := by
  rw [ymContravariantField_eq, matrixContravariantField_eq, SetLike.val_smul,
    coe_ymFieldStrength hAμ hAν]

private lemma coe_ymCurrent [DecidableEq N] {B : Fin 4 → (Fin 4 → ℝ) → su N} {ν : Fin 4}
    {x : Fin 4 → ℝ} (hB : ∀ α y, DifferentiableAt ℝ (B α) y)
    (hcf : ∀ μ, DifferentiableAt ℝ (ymContravariantField B μ ν) x) :
    (ymCurrent B ν x : Matrix N N ℂ) = matrixYmCurrent (fun α y ↦ (B α y : Matrix N N ℂ)) ν x := by
  have h_term : ∀ μ : Fin 4, ((partialDeriv μ (ymContravariantField B μ ν) x +
      ⁅B μ x, ymContravariantField B μ ν x⁆ : su N) : Matrix N N ℂ) =
      partialDeriv μ (matrixContravariantField (fun α y ↦ (B α y : Matrix N N ℂ)) μ ν) x +
        ((B μ x : Matrix N N ℂ) * matrixContravariantField (fun α y ↦ (B α y : Matrix N N ℂ)) μ ν x
          - matrixContravariantField (fun α y ↦ (B α y : Matrix N N ℂ)) μ ν x * B μ x) := fun μ ↦ by
    rw [AddMemClass.coe_add, coe_partialDeriv_su (hcf μ),
      show (fun y ↦ (ymContravariantField B μ ν y : Matrix N N ℂ)) =
        matrixContravariantField (fun α y ↦ (B α y : Matrix N N ℂ)) μ ν from
        funext fun y ↦ coe_ymContravariantField (hB μ y) (hB ν y)]
    change _ + ((B μ x : Matrix N N ℂ) * _ - _ * (B μ x : Matrix N N ℂ)) = _
    rw [coe_ymContravariantField (hB μ x) (hB ν x)]
  rw [ymCurrent_def, matrixYmCurrent_def, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [AddMemClass.coe_add, h_term]

/-- Any `C^2` `SU(N)` pure-gauge Maurer-Cartan connection is an exact Yang-Mills solution. -/
theorem isYangMills_of_pureGauge [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    (hU_su : ∀ y, U y ∈ specialUnitaryGroup N ℂ) (hU : ContDiff ℝ 2 U) :
    IsYangMillsSolution (fun μ x ↦ (⟨maurerCartanConn U μ x,
      maurerCartanConn_mem_su hU_su (hU.differentiable two_ne_zero x)⟩ : su N)) := by
  let A : Fin 4 → (Fin 4 → ℝ) → su N := fun μ x ↦
    ⟨maurerCartanConn U μ x, maurerCartanConn_mem_su hU_su (hU.differentiable two_ne_zero x)⟩
  have hA : ∀ α y, DifferentiableAt ℝ (A α) y :=
    fun α y ↦ differentiableAt_su_of_coe (differentiableAt_maurerCartanConn hU α y)
  have h0 : ∀ μ ν, ymContravariantField A μ ν = 0 := fun μ ν ↦ funext fun y ↦ Subtype.ext <| by
    rw [coe_ymContravariantField (hA μ y) (hA ν y), matrixContravariantField_eq,
      show (fun α z ↦ (A α z : Matrix N N ℂ)) = maurerCartanConn U from rfl,
      matrixFieldStrength_maurerCartanConn (fun z ↦ (hU_su z).1) hU μ ν y, smul_zero,
      Pi.zero_apply, ZeroMemClass.coe_zero]
  intro x ν; rw [ymCurrent_def]; exact Finset.sum_eq_zero fun μ _ ↦ by rw [h0 μ ν]; simp

/-- Gauge covariance of `ymCurrent` for `su(N)` connections under `C^2` `SU(N)` transformations. -/
theorem gaugeCovariant_ymCurrent [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    {A : Fin 4 → (Fin 4 → ℝ) → su N} (hU_su : ∀ y, U y ∈ specialUnitaryGroup N ℂ)
    (hU : ContDiff ℝ 2 U) (hA : ∀ α, ContDiff ℝ 2 (A α)) (ν : Fin 4) (x : Fin 4 → ℝ) :
    (ymCurrent (fun μ y ↦
        (⟨gaugeTransformedConn U (fun α z ↦ (A α z : Matrix N N ℂ)) μ y,
          gaugeTransformedConn_mem_su hU_su (hU.differentiable two_ne_zero y) (A μ y).2⟩ :
          su N)) ν x : Matrix N N ℂ) =
      gaugeConjugate (U x) (ymCurrent A ν x : Matrix N N ℂ) := by
  have hUu : ∀ y, U y ∈ unitaryGroup N ℂ := fun y ↦ (hU_su y).1
  let A_mat : Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ := fun α z ↦ (A α z : Matrix N N ℂ)
  let AU : Fin 4 → (Fin 4 → ℝ) → su N := fun μ y ↦ ⟨gaugeTransformedConn U A_mat μ y,
    gaugeTransformedConn_mem_su hU_su (hU.differentiable two_ne_zero y) (A μ y).2⟩
  have hAm : ∀ α, ContDiff ℝ 2 (A_mat α) := fun α ↦ by
    rw [show A_mat α = fun z ↦ suValCLM N (A α z) from funext fun z ↦ (suValCLM_apply _).symm]
    exact (suValCLM N).contDiff.comp (hA α)
  have hAd : ∀ α y, DifferentiableAt ℝ (A α) y := fun α y ↦ (hA α).differentiable two_ne_zero y
  have hAUd : ∀ α y, DifferentiableAt ℝ (AU α) y := fun α y ↦ differentiableAt_su_of_coe <| by
    change DifferentiableAt ℝ (fun z ↦ gaugeConjugate (U z) (A_mat α z) + maurerCartanConn U α z) y
    exact (differentiableAt_gaugeConjugate (hU.differentiable two_ne_zero y)
      ((hAm α).differentiable two_ne_zero y)).add (differentiableAt_maurerCartanConn hU α y)
  have hcfA : ∀ μ, DifferentiableAt ℝ (ymContravariantField A μ ν) x := fun μ ↦
    differentiableAt_su_of_coe <| by
      rw [show (fun y ↦ (ymContravariantField A μ ν y : Matrix N N ℂ)) =
        matrixContravariantField A_mat μ ν from
        funext fun y ↦ coe_ymContravariantField (hAd μ y) (hAd ν y)]
      exact differentiableAt_matrixContravariantField hAm μ ν x
  have hcfAU : ∀ μ, DifferentiableAt ℝ (ymContravariantField AU μ ν) x := fun μ ↦
    differentiableAt_su_of_coe <| by
      rw [show (fun y ↦ (ymContravariantField AU μ ν y : Matrix N N ℂ)) =
          fun y ↦ gaugeConjugate (U y) (matrixContravariantField A_mat μ ν y) from funext fun y ↦ by
        rw [coe_ymContravariantField (hAUd μ y) (hAUd ν y),
          show (fun α z ↦ (AU α z : Matrix N N ℂ)) = gaugeTransformedConn U A_mat from rfl,
          matrixContravariantField_gaugeTransformedConn hUu hU
            (fun α z ↦ (hAm α).differentiable two_ne_zero z)]]
      exact differentiableAt_gaugeConjugate (hU.differentiable two_ne_zero x)
        (differentiableAt_matrixContravariantField hAm μ ν x)
  change (ymCurrent AU ν x : Matrix N N ℂ) = gaugeConjugate (U x) (ymCurrent A ν x : Matrix N N ℂ)
  rw [coe_ymCurrent hAUd hcfAU, coe_ymCurrent hAd hcfA]
  exact gaugeCovariant_matrixYmCurrent hUu hU hAm ν x

section Deformation
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Dynamical deformation ansatz (`Ring-Method-v4.tex`, Eq. 74):
`A_μ = ∑ i, a_i(x) (U(x)ᴴ A_{μ,i}^{simple}(x) U(x)) + ∑ j, b_j(x) A_{μ,j}^{vac}(x)`. -/
noncomputable def dynamicalDeformationAnsatz (U : (Fin 4 → ℝ) → Matrix N N ℂ)
    (a : ι → (Fin 4 → ℝ) → ℝ) (A_sim : ι → Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ)
    (b : κ → (Fin 4 → ℝ) → ℝ) (A_vac : κ → Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ)
    (μ : Fin 4) (x : Fin 4 → ℝ) : Matrix N N ℂ :=
  ∑ i : ι, a i x • gaugeConjugate (U x) (A_sim i μ x) + ∑ j : κ, b j x • A_vac j μ x
theorem dynamicalDeformationAnsatz_def (U : (Fin 4 → ℝ) → Matrix N N ℂ)
    (a : ι → (Fin 4 → ℝ) → ℝ) (A_sim : ι → Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ)
    (b : κ → (Fin 4 → ℝ) → ℝ) (A_vac : κ → Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ)
    (μ : Fin 4) (x : Fin 4 → ℝ) : dynamicalDeformationAnsatz U a A_sim b A_vac μ x =
      ∑ i : ι, a i x • ((U x)ᴴ * A_sim i μ x * U x) + ∑ j : κ, b j x • A_vac j μ x := by
  unfold dynamicalDeformationAnsatz gaugeConjugate; rfl
theorem dynamicalDeformationAnsatz_mem_u [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    {a : ι → (Fin 4 → ℝ) → ℝ} {A_sim : ι → Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ}
    {b : κ → (Fin 4 → ℝ) → ℝ} {A_vac : κ → Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ}
    (μ : Fin 4) (x : Fin 4 → ℝ) (hsim : ∀ i, A_sim i μ x ∈ u N) (hvac : ∀ j, A_vac j μ x ∈ u N) :
    dynamicalDeformationAnsatz U a A_sim b A_vac μ x ∈ u N := by
  unfold dynamicalDeformationAnsatz
  exact (u N).add_mem ((u N).sum_mem fun i _ ↦ (u N).smul_mem _ (gaugeConjugate_mem_u (U x)
    (hsim i))) ((u N).sum_mem fun j _ ↦ (u N).smul_mem _ (hvac j))
theorem dynamicalDeformationAnsatz_mem_su [DecidableEq N] {U : (Fin 4 → ℝ) → Matrix N N ℂ}
    {a : ι → (Fin 4 → ℝ) → ℝ} {A_sim : ι → Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ}
    {b : κ → (Fin 4 → ℝ) → ℝ} {A_vac : κ → Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ}
    (μ : Fin 4) (x : Fin 4 → ℝ) (hU : U x ∈ unitaryGroup N ℂ)
    (hsim : ∀ i, A_sim i μ x ∈ su N) (hvac : ∀ j, A_vac j μ x ∈ su N) :
    dynamicalDeformationAnsatz U a A_sim b A_vac μ x ∈ su N := by
  unfold dynamicalDeformationAnsatz
  exact (su N).add_mem ((su N).sum_mem fun i _ ↦ (su N).smul_mem _ (gaugeConjugate_mem_su hU
    (hsim i))) ((su N).sum_mem fun j _ ↦ (su N).smul_mem _ (hvac j))
end Deformation

theorem dynamicalDeformationAnsatz_zero_left_single {ι : Type*} [Fintype ι]
    (U : (Fin 4 → ℝ) → Matrix N N ℂ) (A_sim : ι → Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ)
    (A_vac : Fin 1 → Fin 4 → (Fin 4 → ℝ) → Matrix N N ℂ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    dynamicalDeformationAnsatz U (fun _ _ ↦ 0) A_sim (fun _ _ ↦ 1) A_vac μ x = A_vac 0 μ x := by
  simp [dynamicalDeformationAnsatz_def]

end MatrixGauge

/-! ### 4D cylindrical Yang-Mills operators `(t, r, φ, z)` (`0=t, 1=r, 2=φ, 3=z`) -/

/-- Covariant 4D cylindrical metric `diag(1, -1, -r², -1)` on `(t, r, φ, z)`. -/
def cylMetric (r : ℝ) (μ ν : Fin 4) : ℝ :=
  if μ = ν then match μ with | 0 => 1 | 1 => -1 | 2 => -(r ^ 2) | 3 => -1 else 0
theorem cylMetric_def (r : ℝ) (μ ν : Fin 4) : cylMetric r μ ν =
    if μ = ν then match μ with | 0 => 1 | 1 => -1 | 2 => -(r ^ 2) | 3 => -1 else 0 := by
  unfold cylMetric; rfl
@[simp] theorem cylMetric_zero_zero (r : ℝ) : cylMetric r 0 0 = 1 := by simp [cylMetric_def]
@[simp] theorem cylMetric_one_one (r : ℝ) : cylMetric r 1 1 = -1 := by simp [cylMetric_def]
@[simp] theorem cylMetric_two_two (r : ℝ) : cylMetric r 2 2 = -(r ^ 2) := by simp [cylMetric_def]
@[simp] theorem cylMetric_three_three (r : ℝ) : cylMetric r 3 3 = -1 := by simp [cylMetric_def]
@[simp] theorem cylMetric_ne {r : ℝ} {μ ν : Fin 4} (h : μ ≠ ν) : cylMetric r μ ν = 0 := by
  simp [cylMetric_def, h]

/-- Inverse 4D cylindrical metric `diag(1, -1, -r⁻², -1)` on `(t, r, φ, z)`. -/
noncomputable def cylInvMetric (r : ℝ) (μ ν : Fin 4) : ℝ :=
  if μ = ν then match μ with | 0 => 1 | 1 => -1 | 2 => -(r ^ 2)⁻¹ | 3 => -1 else 0
theorem cylInvMetric_def (r : ℝ) (μ ν : Fin 4) : cylInvMetric r μ ν =
    if μ = ν then match μ with | 0 => 1 | 1 => -1 | 2 => -(r ^ 2)⁻¹ | 3 => -1 else 0 := by
  unfold cylInvMetric; rfl
@[simp] theorem cylInvMetric_zero_zero (r : ℝ) : cylInvMetric r 0 0 = 1 := by
  simp [cylInvMetric_def]
@[simp] theorem cylInvMetric_one_one (r : ℝ) : cylInvMetric r 1 1 = -1 := by simp [cylInvMetric_def]
@[simp] theorem cylInvMetric_two_two (r : ℝ) : cylInvMetric r 2 2 = -(r ^ 2)⁻¹ := by
  simp [cylInvMetric_def]
@[simp] theorem cylInvMetric_three_three (r : ℝ) : cylInvMetric r 3 3 = -1 := by
  simp [cylInvMetric_def]
@[simp] theorem cylInvMetric_ne {r : ℝ} {μ ν : Fin 4} (h : μ ≠ ν) : cylInvMetric r μ ν = 0 := by
  simp [cylInvMetric_def, h]
theorem cylMetric_mul_cylInvMetric {r : ℝ} (hr : r ≠ 0) (μ : Fin 4) :
    cylMetric r μ μ * cylInvMetric r μ μ = 1 := by fin_cases μ <;> simp [hr]

section CylYM
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Covariant cylindrical Yang-Mills field strength `F_{μν}` in `su(N)`. -/
noncomputable def cylFieldStrength (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : su N := ymFieldStrength A μ ν x
theorem cylFieldStrength_def (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    cylFieldStrength A μ ν x =
      partialDeriv μ (A ν) x - partialDeriv ν (A μ) x + ⁅A μ x, A ν x⁆ := by
  unfold cylFieldStrength ymFieldStrength; rfl
theorem cylFieldStrength_eq_ymFieldStrength (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : cylFieldStrength A μ ν x = ymFieldStrength A μ ν x := by
  unfold cylFieldStrength; rfl
@[simp] theorem cylFieldStrength_self (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ : Fin 4)
    (x : Fin 4 → ℝ) : cylFieldStrength A μ μ x = 0 := ymFieldStrength_self A μ x
theorem cylFieldStrength_swap (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    cylFieldStrength A ν μ x = -cylFieldStrength A μ ν x := ymFieldStrength_swap A μ ν x

/-- Contravariant cylindrical field strength `F^{μν} = g^{μα} g^{νβ} F_{αβ}`. -/
noncomputable def cylContravariantField (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : su N := ∑ α : Fin 4, ∑ β : Fin 4,
  (cylInvMetric (x 1) μ α * cylInvMetric (x 1) ν β) • cylFieldStrength A α β x
theorem cylContravariantField_def (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    cylContravariantField A μ ν x = ∑ α : Fin 4, ∑ β : Fin 4,
      (cylInvMetric (x 1) μ α * cylInvMetric (x 1) ν β) • cylFieldStrength A α β x := by
  unfold cylContravariantField; rfl
@[simp] theorem cylContravariantField_eq (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : cylContravariantField A μ ν x =
      (cylInvMetric (x 1) μ μ * cylInvMetric (x 1) ν ν) • cylFieldStrength A μ ν x := by
  rw [cylContravariantField_def,
    Finset.sum_eq_single μ (fun α _ hα ↦ by simp [hα.symm]) (by simp)]
  exact Finset.sum_eq_single ν (fun β _ hβ ↦ by simp [hβ.symm]) (by simp)
theorem cylContravariantField_self (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ : Fin 4)
    (x : Fin 4 → ℝ) : cylContravariantField A μ μ x = 0 := by simp
theorem cylContravariantField_swap (A : Fin 4 → (Fin 4 → ℝ) → su N) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : cylContravariantField A ν μ x = -cylContravariantField A μ ν x := by
  rw [cylContravariantField_eq, cylContravariantField_eq, cylFieldStrength_swap, smul_neg, mul_comm]

/-- Cylindrical covariant Yang-Mills current
`r⁻¹ ∑_μ ∂_μ (r F^{μν}) + ∑_μ [A_μ, F^{μν}]` with `√(-g) = r = x 1`. -/
noncomputable def cylYmCurrent (A : Fin 4 → (Fin 4 → ℝ) → su N) (ν : Fin 4)
    (x : Fin 4 → ℝ) : su N :=
  (x 1)⁻¹ • ∑ μ : Fin 4, partialDeriv μ (fun y ↦ y 1 • cylContravariantField A μ ν y) x +
    ∑ μ : Fin 4, ⁅A μ x, cylContravariantField A μ ν x⁆
theorem cylYmCurrent_def (A : Fin 4 → (Fin 4 → ℝ) → su N) (ν : Fin 4) (x : Fin 4 → ℝ) :
    cylYmCurrent A ν x = (x 1)⁻¹ • ∑ μ : Fin 4, partialDeriv μ
      (fun y ↦ y 1 • cylContravariantField A μ ν y) x +
      ∑ μ : Fin 4, ⁅A μ x, cylContravariantField A μ ν x⁆ := by unfold cylYmCurrent; rfl

/-- Radial/non-radial simplification of `cylYmCurrent` for `0 < x 1`. -/
theorem cylYmCurrent_eq (A : Fin 4 → (Fin 4 → ℝ) → su N) (ν : Fin 4) {x : Fin 4 → ℝ}
    (hx : 0 < x 1) : cylYmCurrent A ν x =
      (x 1)⁻¹ • partialDeriv 1 (fun y ↦ y 1 • cylContravariantField A 1 ν y) x +
        ∑ μ ∈ ({0, 2, 3} : Finset (Fin 4)), partialDeriv μ (cylContravariantField A μ ν) x +
        ∑ μ : Fin 4, ⁅A μ x, cylContravariantField A μ ν x⁆ := by
  have h_nr : ∀ μ ∈ ({0, 2, 3} : Finset (Fin 4)),
      (x 1)⁻¹ • partialDeriv μ (fun y ↦ y 1 • cylContravariantField A μ ν y) x =
        partialDeriv μ (cylContravariantField A μ ν) x := fun μ hμ ↦ by
    have hne : μ ≠ 1 := by fin_cases μ <;> simp at hμ ⊢
    rw [partialDeriv_def, show (fun s : ℝ ↦
        (Function.update x μ s 1) • cylContravariantField A μ ν (Function.update x μ s)) =
        fun s : ℝ ↦ x 1 • cylContravariantField A μ ν (Function.update x μ s) from
      funext fun s ↦ by simp [Function.update_of_ne hne.symm], deriv_fun_const_smul_field,
      ← partialDeriv_def, smul_smul, inv_mul_cancel₀ (ne_of_gt hx), one_smul]
  have hsum : ∑ μ : Fin 4, partialDeriv μ (fun y ↦ y 1 • cylContravariantField A μ ν y) x =
      partialDeriv 1 (fun y ↦ y 1 • cylContravariantField A 1 ν y) x +
        ∑ μ ∈ ({0, 2, 3} : Finset (Fin 4)),
          partialDeriv μ (fun y ↦ y 1 • cylContravariantField A μ ν y) x := by
    simp only [Fin.sum_univ_four, Fin.isValue]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; abel
  rw [cylYmCurrent_def, hsum, smul_add, Finset.smul_sum, Finset.sum_congr rfl h_nr, add_assoc]

/-- Pure Yang-Mills equations in 4D cylindrical coordinates on the open domain `0 < r = x 1`. -/
def IsCylYangMillsSolution (A : Fin 4 → (Fin 4 → ℝ) → su N) : Prop :=
  ∀ x : Fin 4 → ℝ, 0 < x 1 → ∀ ν : Fin 4, cylYmCurrent A ν x = 0
theorem isCylYangMillsSolution_iff (A : Fin 4 → (Fin 4 → ℝ) → su N) : IsCylYangMillsSolution A ↔
    ∀ x : Fin 4 → ℝ, 0 < x 1 → ∀ ν : Fin 4, cylYmCurrent A ν x = 0 := by
  unfold IsCylYangMillsSolution; rfl

end CylYM

end Papers.arxiv_2605_06379
