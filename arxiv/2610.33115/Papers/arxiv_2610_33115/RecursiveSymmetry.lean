module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shijun Liao, "Spatial symmetry invariance
   of three-dimensional Navier-Stokes turbulence", arXiv:2610.33115 (v1),
   https://arxiv.org/abs/2610.33115, DOI: https://doi.org/10.1017/jfm.2026.12128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33115.OperatorCovariance

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Temporal Taylor Hierarchy and Recursive Symmetry (Lemma B)

Formalizes the temporal Taylor derivative hierarchy and Lemma B (Recursive Symmetry) from Section 2
of Liao (`arXiv:2610.33115v1`) under standard Lean axioms:

1. **Smoothness and temporal-spatial commutation**: proves that for any smooth spatiotemporal
   field on $\mathbb{R}^3 \times \mathbb{R}$, fixed-time slices and temporal iterated derivatives
   remain $C^\infty$ in space and commute with spatial partial derivatives, divergence, and
   Laplacians via Clairaut's theorem (`second_derivative_symmetric`), while boundary derivatives
   at $t_0 = 0$ agree with one-sided derivatives on $[0, \infty)$ via
   `iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)`.
2. **Pressure Poisson equation and continuity hierarchy**: proves that every temporal Taylor
   coefficient $\mathbf{u}^{(m)}(\cdot, t)$ ($t \ge 0$) is divergence-free and derives the
   instantaneous pressure Poisson equation $\Delta p = \nabla \cdot \mathbf{f} -
   \nabla \cdot [(\mathbf{u} \cdot \nabla)\mathbf{u}]$.
3. **Temporal Taylor PDE hierarchy**: applies the Leibniz rule to the convective nonlinearity
   $(\mathbf{u} \cdot \nabla)\mathbf{u}$ to establish the normalized coefficient equations for
   $(m + 1)\mathbf{u}^{(m+1)}$ and $\Delta p^{(m)}$ ($m \ge 1$, $t \ge 0$).
4. **Lemma B (`Recursive Symmetry`)**: proves by induction on $m \ge 0$ that spatial
   $\tau$-invariance of $\mathbf{u}(\cdot, t_0)$ at $t_0 \ge 0$ and of $\mathbf{f}$ implies
   $\tau$-invariance of $p^{(m)}(\cdot, t_0)$ and $\mathbf{u}^{(m+1)}(\cdot, t_0)$ for all
   $m \ge 0$.

## Main declarations

- `u_time_contDiff`, `p_time_contDiff`, `velTaylorCoeff_smooth`, `pressTaylorCoeff_smooth`:
  spatial smoothness of fixed-time fields and temporal Taylor coefficients.
- `velTaylorCoeff_periodic`, `pressTaylorCoeff_periodic`: spatial $L$-periodicity of temporal
  Taylor coefficients for all $t \ge 0$.
- `velTaylorCoeff_incompressible`: divergence-free condition $\nabla \cdot \mathbf{u}^{(m)} = 0$
  for all $m \ge 0$ and $t \ge 0$.
- `pressure_poisson_eq`: pressure Poisson equation $\Delta p = \nabla \cdot \mathbf{f} -
  \nabla \cdot [(\mathbf{u} \cdot \nabla)\mathbf{u}]$ for $t \ge 0$.
- `momentum_taylorCoeff`, `pressure_poisson_taylorCoeff`: temporal Taylor PDE hierarchy for
  $m \ge 1$ and $t \ge 0$.
- `lemmaB_press_zero`, `lemmaB_vel_one`, `lemmaB_press_succ`, `lemmaB_vel_succ`,
  `lemmaB_recursive_symmetry`, `velTaylorCoeff_invariant_all`: Lemma B base case, inductive
  steps, and full recursive symmetry theorem.

## Source correspondence

- `3D-SSIT.tex`, Section 2 (`eq:p`, `eq:u:m`, `eq:p:m`, `Lemma:B`,
  lines 133–165 and 203–255).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2610_33115

variable {L Re : ℝ} {f : VectorField3} {u : TimeVectorField3} {p : TimeScalarField3}

/-! ### 1. Smoothness, Clairaut Symmetry, and Temporal-Spatial Commutation -/

private theorem contDiff_pair_fst {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Vec3 × ℝ → G} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ F (x, t)) :=
  hF.comp (contDiff_id.prodMk contDiff_const)

private theorem contDiff_pair_snd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Vec3 × ℝ → G} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : Vec3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ F (x, t)) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

private theorem deriv_snd_eq_fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Vec3 × ℝ → G} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : Vec3) (t : ℝ) :
    deriv (fun s ↦ F (x, s)) t = fderiv ℝ F (x, t) (0, 1) := by
  have hg : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hf : HasFDerivAt F (fderiv ℝ F (x, t)) (x, t) :=
    (hF.differentiable (by simp) (x, t)).hasFDerivAt
  exact (hf.comp_hasDerivAt t hg).deriv

private theorem contDiff_deriv_snd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Vec3 × ℝ → G} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦ deriv (fun s ↦ F (z.1, s)) z.2) := by
  have hfun : (fun z : Vec3 × ℝ ↦ deriv (fun s ↦ F (z.1, s)) z.2) =
      fun z ↦ fderiv ℝ F z (0, 1) :=
    funext fun z ↦ deriv_snd_eq_fderiv hF z.1 z.2
  rw [hfun]
  exact (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private theorem contDiff_iteratedDeriv_snd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Vec3 × ℝ → G} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦ iteratedDeriv m (fun s ↦ F (z.1, s)) z.2) := by
  induction m with
  | zero =>
    simpa [iteratedDeriv_zero] using hF
  | succ m ih =>
    have hfun : (fun z : Vec3 × ℝ ↦ iteratedDeriv (m + 1) (fun s ↦ F (z.1, s)) z.2) =
        fun z : Vec3 × ℝ ↦ deriv (fun r ↦ iteratedDeriv m (fun s ↦ F (z.1, s)) r) z.2 := by
      ext z
      rw [iteratedDeriv_succ]
    rw [hfun]
    exact contDiff_deriv_snd ih

private theorem partialDeriv_eq_fderiv_pair {F : Vec3 × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (i : Fin 3) (x : Vec3) (t : ℝ) :
    partialDeriv i (fun y ↦ F (y, t)) x = fderiv ℝ F (x, t) (Pi.single i 1, 0) := by
  rw [partialDeriv_def]
  have hg : HasDerivAt (fun s : ℝ ↦ (Function.update x i s, t)) (Pi.single i 1, 0) (x i) :=
    (hasDerivAt_update x i (x i)).prodMk (hasDerivAt_const (x i) t)
  have hf : HasFDerivAt F (fderiv ℝ F (x, t)) (Function.update x i (x i), t) := by
    simpa [Function.update_eq_self] using (hF.differentiable (by simp) (x, t)).hasFDerivAt
  exact (hf.comp_hasDerivAt (x i) hg).deriv

private theorem contDiff_partialDeriv_pair {F : Vec3 × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦ partialDeriv i (fun y ↦ F (y, z.2)) z.1) := by
  have hfun : (fun z : Vec3 × ℝ ↦ partialDeriv i (fun y ↦ F (y, z.2)) z.1) =
      fun z ↦ fderiv ℝ F z (Pi.single i 1, 0) :=
    funext fun z ↦ partialDeriv_eq_fderiv_pair hF i z.1 z.2
  rw [hfun]
  exact (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private theorem deriv_partialDeriv_comm {F : Vec3 × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (i : Fin 3) (x : Vec3) (t : ℝ) :
    deriv (fun s ↦ partialDeriv i (fun y ↦ F (y, s)) x) t =
      partialDeriv i (fun y ↦ deriv (fun s ↦ F (y, s)) t) x := by
  let F' := fderiv ℝ F
  let F'' := fderiv ℝ F'
  have hF'_smooth : ContDiff ℝ (⊤ : ℕ∞) F' := hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hF_diff : ∀ z : Vec3 × ℝ, HasFDerivAt F (F' z) z := fun z ↦
    (hF.differentiable (by simp) z).hasFDerivAt
  have hF'_diff : HasFDerivAt F' (F'' (x, t)) (x, t) :=
    (hF'_smooth.differentiable (by simp) (x, t)).hasFDerivAt
  let G₁ : Vec3 × ℝ → ℝ := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1, 0)) ∘ F'
  have hG₁_smooth : ContDiff ℝ (⊤ : ℕ∞) G₁ := hF'_smooth.clm_apply contDiff_const
  have hG₁_eq : (fun s ↦ partialDeriv i (fun y ↦ F (y, s)) x) = fun s ↦ G₁ (x, s) :=
    funext fun s ↦ partialDeriv_eq_fderiv_pair hF i x s
  have hG₁_fderiv : HasFDerivAt G₁
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1, 0)).comp (F'' (x, t))) (x, t) :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1, 0)).hasFDerivAt.comp (x, t) hF'_diff
  have hlhs : deriv (fun s ↦ partialDeriv i (fun y ↦ F (y, s)) x) t =
      F'' (x, t) (0, 1) (Pi.single i 1, 0) := by
    rw [hG₁_eq, deriv_snd_eq_fderiv hG₁_smooth x t, hG₁_fderiv.fderiv]
    rfl
  let G₂ : Vec3 × ℝ → ℝ := (ContinuousLinearMap.apply ℝ ℝ (0, 1)) ∘ F'
  have hG₂_smooth : ContDiff ℝ (⊤ : ℕ∞) G₂ := hF'_smooth.clm_apply contDiff_const
  have hG₂_eq : (fun y ↦ deriv (fun s ↦ F (y, s)) t) = fun y ↦ G₂ (y, t) :=
    funext fun y ↦ deriv_snd_eq_fderiv hF y t
  have hG₂_fderiv : HasFDerivAt G₂
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (F'' (x, t))) (x, t) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp (x, t) hF'_diff
  have hrhs : partialDeriv i (fun y ↦ deriv (fun s ↦ F (y, s)) t) x =
      F'' (x, t) (Pi.single i 1, 0) (0, 1) := by
    rw [hG₂_eq, partialDeriv_eq_fderiv_pair hG₂_smooth i x t, hG₂_fderiv.fderiv]
    rfl
  rw [hlhs, hrhs]
  exact second_derivative_symmetric hF_diff hF'_diff (0, 1) (Pi.single i 1, 0)

private theorem iteratedDeriv_partialDeriv_comm {F : Vec3 × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (m : ℕ) (i : Fin 3) (x : Vec3) (t : ℝ) :
    iteratedDeriv m (fun s ↦ partialDeriv i (fun y ↦ F (y, s)) x) t =
      partialDeriv i (fun y ↦ iteratedDeriv m (fun s ↦ F (y, s)) t) x := by
  induction m generalizing t with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : (iteratedDeriv m fun s ↦ partialDeriv i (fun y ↦ F (y, s)) x) =
        fun r ↦ partialDeriv i (fun y ↦ iteratedDeriv m (fun s ↦ F (y, s)) r) x :=
      funext fun r ↦ ih r
    rw [hfun, deriv_partialDeriv_comm (contDiff_iteratedDeriv_snd hF m) i x t]
    congr 1
    ext y
    rw [iteratedDeriv_succ]

private theorem iteratedDeriv_partialDeriv2_comm {F : Vec3 × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (m : ℕ) (i : Fin 3) (x : Vec3) (t : ℝ) :
    iteratedDeriv m (fun s ↦ partialDeriv2 i (fun y ↦ F (y, s)) x) t =
      partialDeriv2 i (fun y ↦ iteratedDeriv m (fun s ↦ F (y, s)) t) x := by
  have h1 : (fun s ↦ partialDeriv2 i (fun y ↦ F (y, s)) x) =
      fun s ↦ partialDeriv i (fun y ↦ partialDeriv i (fun z ↦ F (z, s)) y) x := by
    ext s
    rw [partialDeriv2_def]
  rw [h1, iteratedDeriv_partialDeriv_comm (contDiff_partialDeriv_pair hF i) m i x t]
  rw [partialDeriv2_def]
  congr 1
  ext y
  exact iteratedDeriv_partialDeriv_comm hF m i y t

private theorem iteratedDeriv_scalarLaplacian_comm {F : Vec3 × ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) (x : Vec3) (t : ℝ) :
    iteratedDeriv m (fun s ↦ scalarLaplacian (fun y ↦ F (y, s)) x) t =
      scalarLaplacian (fun y ↦ iteratedDeriv m (fun s ↦ F (y, s)) t) x := by
  have hfun : (fun s ↦ scalarLaplacian (fun y ↦ F (y, s)) x) =
      fun s ↦ ∑ i : Fin 3, partialDeriv2 i (fun y ↦ F (y, s)) x := by
    ext s
    rw [scalarLaplacian_def]
  rw [hfun, iteratedDeriv_fun_sum, scalarLaplacian_def]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact iteratedDeriv_partialDeriv2_comm hF m i x t
  · intro i _
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦
        partialDeriv i (fun y ↦ partialDeriv i (fun w ↦ F (w, z.2)) y) z.1) :=
      contDiff_partialDeriv_pair (contDiff_partialDeriv_pair hF i) i
    have heq : (fun s ↦ partialDeriv2 i (fun y ↦ F (y, s)) x) =
        fun s ↦ partialDeriv i (fun y ↦ partialDeriv i (fun w ↦ F (w, s)) y) x := by
      ext s
      rw [partialDeriv2_def]
    rw [heq]
    exact ((contDiff_pair_snd hsm x).of_le (by simp)).contDiffAt

private theorem iteratedDeriv_pi_coord {g : ℝ → Vec3} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (m : ℕ) (t : ℝ) (i : Fin 3) :
    iteratedDeriv m g t i = iteratedDeriv m (fun s ↦ g s i) t := by
  induction m generalizing t with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : (fun r ↦ iteratedDeriv m g r i) = fun r ↦ iteratedDeriv m (fun s ↦ g s i) r :=
      funext fun r ↦ ih r
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m g) := by
      have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦ g z.2) := hg.comp contDiff_snd
      exact contDiff_pair_snd (contDiff_iteratedDeriv_snd hcomp m) 0
    have hd : HasDerivAt (iteratedDeriv m g) (deriv (iteratedDeriv m g) t) t :=
      ((hsm.differentiable (by simp)) t).hasDerivAt
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd).deriv
    dsimp only [Function.comp_def, ContinuousLinearMap.proj_apply] at hproj
    rw [← hproj, hfun]

private theorem iteratedDeriv_spatialDiv_comm {V : Vec3 × ℝ → Vec3}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (m : ℕ) (x : Vec3) (t : ℝ) :
    iteratedDeriv m (fun s ↦ spatialDiv (fun y ↦ V (y, s)) x) t =
      spatialDiv (fun y ↦ iteratedDeriv m (fun s ↦ V (y, s)) t) x := by
  have hcomp : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦ V z i) := fun i ↦
    (contDiff_pi.1 hV) i
  have hfun : (fun s ↦ spatialDiv (fun y ↦ V (y, s)) x) =
      fun s ↦ ∑ i : Fin 3, partialDeriv i (fun y ↦ V (y, s) i) x := by
    ext s
    rw [spatialDiv_def]
  rw [hfun, iteratedDeriv_fun_sum, spatialDiv_def]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : (fun y ↦ iteratedDeriv m (fun s ↦ V (y, s)) t i) =
        fun y ↦ iteratedDeriv m (fun s ↦ V (y, s) i) t := by
      ext y
      exact iteratedDeriv_pi_coord (contDiff_pair_snd hV y) m t i
    rw [hpi]
    exact iteratedDeriv_partialDeriv_comm (hcomp i) m i x t
  · intro i _
    exact ((contDiff_pair_snd
      (contDiff_partialDeriv_pair (hcomp i) i) x).of_le (by simp)).contDiffAt

private theorem partialDeriv_comm {φ : ScalarField3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (i j : Fin 3) (x : Vec3) :
    partialDeriv i (partialDeriv j φ) x = partialDeriv j (partialDeriv i φ) x := by
  let φ' := fderiv ℝ φ
  let φ'' := fderiv ℝ φ'
  have hφ'_smooth : ContDiff ℝ (⊤ : ℕ∞) φ' := hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hφ_diff : ∀ y : Vec3, HasFDerivAt φ (φ' y) y := fun y ↦
    (hφ.differentiable (by simp) y).hasFDerivAt
  have hφ'_diff : HasFDerivAt φ' (φ'' x) x :=
    (hφ'_smooth.differentiable (by simp) x).hasFDerivAt
  have hpd_eq : ∀ (k : Fin 3) (y : Vec3), partialDeriv k φ y = φ' y (Pi.single k 1) := by
    intro k y
    rw [partialDeriv_def]
    have hf : HasFDerivAt φ (φ' y) (Function.update y k (y k)) := by
      simpa [Function.update_eq_self] using hφ_diff y
    exact (hf.comp_hasDerivAt (y k) (hasDerivAt_update y k (y k))).deriv
  have hstep : ∀ k l : Fin 3, partialDeriv k (partialDeriv l φ) x =
      φ'' x (Pi.single k 1) (Pi.single l 1) := by
    intro k l
    let ψ : ScalarField3 := (ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)) ∘ φ'
    have hψ_eq : partialDeriv l φ = ψ := funext fun y ↦ hpd_eq l y
    have hψ_fderiv : HasFDerivAt ψ
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)).comp (φ'' x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)).hasFDerivAt.comp x hφ'_diff
    rw [hψ_eq, partialDeriv_def]
    have hf : HasFDerivAt ψ (fderiv ℝ ψ x) (Function.update x k (x k)) := by
      simpa [Function.update_eq_self] using hψ_fderiv.differentiableAt.hasFDerivAt
    have hcomp := (hf.comp_hasDerivAt (x k) (hasDerivAt_update x k (x k))).deriv
    dsimp only [Function.comp_def] at hcomp
    rw [hcomp, hψ_fderiv.fderiv]
    rfl
  rw [hstep i j, hstep j i]
  exact second_derivative_symmetric hφ_diff hφ'_diff (Pi.single i 1) (Pi.single j 1)

private theorem partialDeriv_sum {ι : Type*} (s : Finset ι) {g : ι → ScalarField3}
    (hg : ∀ k ∈ s, ContDiff ℝ 1 (g k)) (i : Fin 3) (x : Vec3) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, g k y) x = ∑ k ∈ s, partialDeriv i (g k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [partialDeriv_def]
  | insert k s hk ih =>
    rw [Finset.forall_mem_insert] at hg
    simp_rw [Finset.sum_insert hk]
    rw [partialDeriv_add hg.1 (ContDiff.sum hg.2) i x, ih hg.2]

private theorem partialDeriv2_sum {ι : Type*} (s : Finset ι) {g : ι → ScalarField3}
    (hg : ∀ k ∈ s, ContDiff ℝ 2 (g k)) (i : Fin 3) (x : Vec3) :
    partialDeriv2 i (fun y ↦ ∑ k ∈ s, g k y) x = ∑ k ∈ s, partialDeriv2 i (g k) x := by
  rw [partialDeriv2_def]
  have hfun : partialDeriv i (fun y ↦ ∑ k ∈ s, g k y) = fun y ↦ ∑ k ∈ s, partialDeriv i (g k) y :=
    funext fun y ↦ partialDeriv_sum s (fun k hk ↦ (hg k hk).of_le (by norm_num)) i y
  rw [hfun]
  simp_rw [partialDeriv2_def]
  exact partialDeriv_sum s (fun k hk ↦ contDiff_partialDeriv (m := 1) (hg k hk) i) i x

/-! ### 2. Smoothness, Periodicity (`t ≥ 0`), and Continuity Hierarchy -/

/-- At any fixed time $t \in \mathbb{R}$, the velocity field $\mathbf{u}(\cdot, t)$ is $C^\infty$
in space. -/
theorem u_time_contDiff (hns : IsIncompressibleNS3D L Re f u p) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ u x t) :=
  contDiff_pair_fst hns.u_smooth t

/-- At any fixed time $t \in \mathbb{R}$, the pressure field $p(\cdot, t)$ is $C^\infty$
in space. -/
theorem p_time_contDiff (hns : IsIncompressibleNS3D L Re f u p) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ p x t) :=
  contDiff_pair_fst hns.p_smooth t

/-- Every normalized temporal velocity Taylor coefficient $\mathbf{u}^{(m)}(\cdot, t)$ is
$C^\infty$ in space. -/
theorem velTaylorCoeff_smooth (hns : IsIncompressibleNS3D L Re f u p) (m : ℕ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ velTaylorCoeff m u x t) := by
  rw [contDiff_pi]
  intro j
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦ Function.uncurry u z j) :=
    (contDiff_pi.1 hns.u_smooth) j
  have hfun : (fun x ↦ velTaylorCoeff m u x t j) =
      fun x ↦ ((m.factorial : ℝ)⁻¹) *
        iteratedDeriv m (fun s ↦ Function.uncurry u (x, s) j) t := by
    ext x
    rw [velTaylorCoeff_apply]
    rfl
  rw [hfun]
  exact contDiff_const.mul (contDiff_pair_fst (contDiff_iteratedDeriv_snd hcomp m) t)

/-- Every normalized temporal pressure Taylor coefficient $p^{(m)}(\cdot, t)$ is $C^\infty$ in
space. -/
theorem pressTaylorCoeff_smooth (hns : IsIncompressibleNS3D L Re f u p) (m : ℕ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ pressTaylorCoeff m p x t) := by
  have hfun : (fun x ↦ pressTaylorCoeff m p x t) =
      fun x ↦ ((m.factorial : ℝ)⁻¹) *
        iteratedDeriv m (fun s ↦ Function.uncurry p (x, s)) t := by
    ext x
    rw [pressTaylorCoeff_def]
    rfl
  rw [hfun]
  exact contDiff_const.mul (contDiff_pair_fst (contDiff_iteratedDeriv_snd hns.p_smooth m) t)

private theorem iteratedDeriv_eq_of_eqOn_Ici {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂)
    (heq : ∀ s : ℝ, 0 ≤ s → g₁ s = g₂ s) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv m g₁ t = iteratedDeriv m g₂ t := by
  have hcongr : Set.EqOn g₁ g₂ (Set.Ici 0) := fun s hs ↦ heq s hs
  have hw := iteratedDerivWithin_congr (n := m) hcongr ht
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      ((hg₁.of_le (by simp)).contDiffAt) ht,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      ((hg₂.of_le (by simp)).contDiffAt) ht] at hw
  exact hw

private theorem iteratedDeriv_eq_zero_of_eqOn_Ici {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hzero : ∀ s : ℝ, 0 ≤ s → g s = 0)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv m g t = 0 := by
  have h := iteratedDeriv_eq_of_eqOn_Ici hg contDiff_const hzero m ht
  simpa [iteratedDeriv_const] using h

/-- Every temporal velocity Taylor coefficient $\mathbf{u}^{(m)}(\cdot, t)$ is spatially
$L$-periodic for all $t \ge 0$ (including the boundary $t = 0$). -/
theorem velTaylorCoeff_periodic (hns : IsIncompressibleNS3D L Re f u p) (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    IsPeriodicVector L (fun x ↦ velTaylorCoeff m u x t) := by
  rw [isPeriodicVector_def]
  intro x i
  ext j
  rw [velTaylorCoeff_apply, velTaylorCoeff_apply]
  congr 1
  have hu_j : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦ Function.uncurry u z j) :=
    (contDiff_pi.1 hns.u_smooth) j
  refine iteratedDeriv_eq_of_eqOn_Ici
    (contDiff_pair_snd hu_j (Function.update x i (x i + L)))
    (contDiff_pair_snd hu_j x) ?_ m ht
  intro s hs
  have hp := hns.u_periodic s hs
  rw [isPeriodicVector_def] at hp
  exact congr_fun (hp x i) j

/-- Every temporal pressure Taylor coefficient $p^{(m)}(\cdot, t)$ is spatially $L$-periodic for
all $t \ge 0$ (including the boundary $t = 0$). -/
theorem pressTaylorCoeff_periodic (hns : IsIncompressibleNS3D L Re f u p) (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    IsPeriodicScalar L (fun x ↦ pressTaylorCoeff m p x t) := by
  rw [isPeriodicScalar_def]
  intro x i
  rw [pressTaylorCoeff_def, pressTaylorCoeff_def]
  congr 1
  refine iteratedDeriv_eq_of_eqOn_Ici
    (contDiff_pair_snd hns.p_smooth (Function.update x i (x i + L)))
    (contDiff_pair_snd hns.p_smooth x) ?_ m ht
  intro s hs
  have hp := hns.p_periodic s hs
  rw [isPeriodicScalar_def] at hp
  exact hp x i

/-- Differentiating the continuity equation $\nabla \cdot \mathbf{u} = 0$ in time shows that
$\nabla \cdot \mathbf{u}^{(m)}(\mathbf{x}, t) = 0$ for all $m \ge 0$ and $t \ge 0$. -/
theorem velTaylorCoeff_incompressible (hns : IsIncompressibleNS3D L Re f u p) (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (x : Vec3) :
    spatialDiv (fun y ↦ velTaylorCoeff m u y t) x = 0 := by
  rw [spatialDiv_def]
  have hterm : ∀ i : Fin 3,
      partialDeriv i (fun y ↦ velTaylorCoeff m u y t i) x =
        ((m.factorial : ℝ)⁻¹) *
          iteratedDeriv m (fun s ↦ partialDeriv i (fun y ↦ u y s i) x) t := by
    intro i
    have hfun : (fun y ↦ velTaylorCoeff m u y t i) =
        fun y ↦ ((m.factorial : ℝ)⁻¹) * iteratedDeriv m (fun s ↦ u y s i) t :=
      funext fun y ↦ velTaylorCoeff_apply m u y t i
    have hu_i : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦ Function.uncurry u z i) :=
      (contDiff_pi.1 hns.u_smooth) i
    have hcomm := iteratedDeriv_partialDeriv_comm hu_i m i x t
    dsimp only [Function.uncurry] at hcomm
    rw [hfun, partialDeriv_const_mul, ← hcomm]
  simp_rw [hterm, ← Finset.mul_sum]
  have hdiv_sm : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec3 × ℝ ↦ spatialDiv (fun y ↦ Function.uncurry u (y, z.2)) z.1) := by
    have hfun : (fun z : Vec3 × ℝ ↦ spatialDiv (fun y ↦ Function.uncurry u (y, z.2)) z.1) =
        fun z ↦ ∑ i : Fin 3,
          partialDeriv i (fun y ↦ Function.uncurry u (y, z.2) i) z.1 := by
      ext z
      rw [spatialDiv_def]
    rw [hfun]
    exact ContDiff.sum fun i _ ↦ contDiff_partialDeriv_pair ((contDiff_pi.1 hns.u_smooth) i) i
  have hsum : (∑ i : Fin 3, iteratedDeriv m (fun s ↦ partialDeriv i (fun y ↦ u y s i) x) t) =
      iteratedDeriv m (fun s ↦ spatialDiv (fun y ↦ u y s) x) t := by
    rw [← iteratedDeriv_fun_sum]
    · congr 1
      ext s
      rw [spatialDiv_def]
    · intro i _
      exact (((contDiff_pair_snd
        (contDiff_partialDeriv_pair ((contDiff_pi.1 hns.u_smooth) i) i) x)).of_le
        (by simp)).contDiffAt
  have hz := iteratedDeriv_eq_zero_of_eqOn_Ici (contDiff_pair_snd hdiv_sm x)
    (fun s hs ↦ hns.incompressible x s hs) m ht
  dsimp only [Function.uncurry] at hz
  rw [hsum, hz, mul_zero]

/-! ### 3. Pressure Poisson Equation (Eq. (6)) and Temporal Taylor Hierarchy (Eqs. (7)–(8)) -/

/-- **Pressure Poisson equation (Eq. (6), `3D-SSIT.tex` line 140)**: taking the spatial
divergence of the momentum equation and applying $\nabla \cdot \mathbf{u} = 0$ yields
$\Delta p = \nabla \cdot \mathbf{f} - \nabla \cdot [(\mathbf{u} \cdot \nabla)\mathbf{u}]$
for all $t \ge 0$. -/
theorem pressure_poisson_eq (hns : IsIncompressibleNS3D L Re f u p) {t : ℝ} (ht : 0 ≤ t)
    (x : Vec3) :
    scalarLaplacian (fun y ↦ p y t) x =
      spatialDiv f x -
        spatialDiv (convectiveDeriv (fun y ↦ u y t) (fun y ↦ u y t)) x := by
  have hu_t : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ u y t) := u_time_contDiff hns t
  have hp_t : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ p y t) := p_time_contDiff hns t
  have hconv_t : ContDiff ℝ (⊤ : ℕ∞)
      (fun y ↦ convectiveDeriv (fun z ↦ u z t) (fun z ↦ u z t) y) := by
    rw [contDiff_pi]
    intro j
    have hfun : (fun y ↦ convectiveDeriv (fun z ↦ u z t) (fun z ↦ u z t) y j) =
        fun y ↦ ∑ i : Fin 3, u y t i * partialDeriv i (fun z ↦ u z t j) y := by
      ext y
      rw [convectiveDeriv_apply]
    rw [hfun]
    exact ContDiff.sum fun i _ ↦
      ((contDiff_pi.1 hu_t) i).mul (contDiff_infty_partialDeriv ((contDiff_pi.1 hu_t) j) i)
  have hlap_t : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ vectorLaplacian (fun z ↦ u z t) y) := by
    rw [contDiff_pi]
    intro j
    have hfun : (fun y ↦ vectorLaplacian (fun z ↦ u z t) y j) =
        fun y ↦ scalarLaplacian (fun z ↦ u z t j) y := by
      ext y
      rw [vectorLaplacian_apply]
    rw [hfun]
    exact contDiff_infty_scalarLaplacian ((contDiff_pi.1 hu_t) j)
  have hdt_t : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ deriv (fun s ↦ u y s) t) := by
    rw [contDiff_pi]
    intro j
    have hfun : (fun y ↦ deriv (fun s ↦ u y s) t j) =
        fun y ↦ deriv (fun s ↦ Function.uncurry u (y, s) j) t := by
      ext y
      have h1 := iteratedDeriv_pi_coord (contDiff_pair_snd hns.u_smooth y) 1 t j
      dsimp only [Function.uncurry] at h1 ⊢
      simpa only [iteratedDeriv_one] using h1
    rw [hfun]
    exact contDiff_pair_fst (contDiff_deriv_snd ((contDiff_pi.1 hns.u_smooth) j)) t
  have hmom_div : ∀ j : Fin 3,
      partialDeriv j (fun y ↦ deriv (fun s ↦ u y s j) t) x +
          partialDeriv j (fun y ↦ convectiveDeriv (fun z ↦ u z t) (fun z ↦ u z t) y j) x =
        -partialDeriv2 j (fun y ↦ p y t) x +
          Re⁻¹ * partialDeriv j (fun y ↦ vectorLaplacian (fun z ↦ u z t) y j) x +
          partialDeriv j (fun y ↦ f y j) x := by
    intro j
    have hfun : (fun y ↦ deriv (fun s ↦ u y s j) t +
          convectiveDeriv (fun z ↦ u z t) (fun z ↦ u z t) y j) =
        fun y ↦ -partialDeriv j (fun z ↦ p z t) y +
          Re⁻¹ * vectorLaplacian (fun z ↦ u z t) y j + f y j :=
      funext fun y ↦ hns.momentum y t j ht
    have hlhs := partialDeriv_add
      (((contDiff_pi.1 hdt_t) j).of_le (by simp))
      (((contDiff_pi.1 hconv_t) j).of_le (by simp)) j x
    have hrhs1 := partialDeriv_add
      ((contDiff_infty_partialDeriv hp_t j).neg.add
        ((contDiff_const (c := Re⁻¹)).mul ((contDiff_pi.1 hlap_t) j)) |>.of_le (by simp))
      (((contDiff_pi.1 hns.f_smooth) j).of_le (by simp)) j x
    have hrhs2 := partialDeriv_add
      ((contDiff_infty_partialDeriv hp_t j).neg.of_le (by simp))
      (((contDiff_const (c := Re⁻¹)).mul ((contDiff_pi.1 hlap_t) j)).of_le (by simp)) j x
    have hneg : partialDeriv j (fun y ↦ -partialDeriv j (fun z ↦ p z t) y) x =
        -partialDeriv2 j (fun y ↦ p y t) x := by
      have hmul : (fun y ↦ -partialDeriv j (fun z ↦ p z t) y) =
          fun y ↦ (-1 : ℝ) * partialDeriv j (fun z ↦ p z t) y := by
        ext y; ring
      rw [hmul, partialDeriv_const_mul, ← partialDeriv2_def]
      ring
    have hdt_j : (fun y ↦ deriv (fun s ↦ u y s) t j) = fun y ↦ deriv (fun s ↦ u y s j) t := by
      ext y
      have h1 := iteratedDeriv_pi_coord (contDiff_pair_snd hns.u_smooth y) 1 t j
      dsimp only [Function.uncurry] at h1
      simpa only [iteratedDeriv_one] using h1
    rw [show (fun y ↦ deriv (fun s ↦ u y s) t j +
          convectiveDeriv (fun z ↦ u z t) (fun z ↦ u z t) y j) =
        fun y ↦ deriv (fun s ↦ u y s j) t +
          convectiveDeriv (fun z ↦ u z t) (fun z ↦ u z t) y j from
      funext fun y ↦ by rw [congr_fun hdt_j y]] at hlhs
    have heq := congrArg (fun g ↦ partialDeriv j g x) hfun
    rw [hlhs, hrhs1, hrhs2, hneg, partialDeriv_const_mul, hdt_j] at heq
    exact heq
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ hmom_div j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
     Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  have hterm1 : (∑ j : Fin 3, partialDeriv j (fun y ↦ deriv (fun s ↦ u y s j) t) x) = 0 := by
    have hcomm : ∀ j : Fin 3,
        partialDeriv j (fun y ↦ deriv (fun s ↦ u y s j) t) x =
          deriv (fun s ↦ partialDeriv j (fun y ↦ u y s j) x) t := by
      intro j
      have hc := (deriv_partialDeriv_comm ((contDiff_pi.1 hns.u_smooth) j) j x t).symm
      dsimp only [Function.uncurry] at hc
      exact hc
    simp_rw [hcomm]
    have hdiv_t : spatialDiv (fun y ↦ velTaylorCoeff 1 u y t) x = 0 :=
      velTaylorCoeff_incompressible hns 1 ht x
    rw [spatialDiv_def] at hdiv_t
    have h1 : ∀ j : Fin 3,
        partialDeriv j (fun y ↦ velTaylorCoeff 1 u y t j) x =
          deriv (fun s ↦ partialDeriv j (fun y ↦ u y s j) x) t := by
      intro j
      have hfun : (fun y ↦ velTaylorCoeff 1 u y t j) =
          fun y ↦ deriv (fun s ↦ u y s j) t := by
        ext y
        simp [velTaylorCoeff_apply, iteratedDeriv_one]
      rw [hfun]
      have hc := (deriv_partialDeriv_comm ((contDiff_pi.1 hns.u_smooth) j) j x t).symm
      dsimp only [Function.uncurry] at hc
      exact hc
    simp_rw [h1] at hdiv_t
    exact hdiv_t
  have hterm4 : (∑ j : Fin 3,
      partialDeriv j (fun y ↦ vectorLaplacian (fun z ↦ u z t) y j) x) = 0 := by
    have h1 : ∀ j : Fin 3,
        partialDeriv j (fun y ↦ vectorLaplacian (fun z ↦ u z t) y j) x =
          ∑ i : Fin 3, partialDeriv2 i (partialDeriv j (fun y ↦ u y t j)) x := by
      intro j
      have hfun : (fun y ↦ vectorLaplacian (fun z ↦ u z t) y j) =
          fun y ↦ ∑ i : Fin 3, partialDeriv2 i (fun z ↦ u z t j) y := by
        ext y
        rw [vectorLaplacian_apply, scalarLaplacian_def]
      rw [hfun, partialDeriv_sum Finset.univ
        (fun i _ ↦ (contDiff_infty_partialDeriv2 ((contDiff_pi.1 hu_t) j) i).of_le (by simp))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heta : (partialDeriv2 i fun x ↦ u x t j) =
          partialDeriv i (partialDeriv i fun x ↦ u x t j) :=
        funext fun y ↦ partialDeriv2_def i (fun z ↦ u z t j) y
      rw [heta, partialDeriv2_def,
        partialDeriv_comm (contDiff_infty_partialDeriv ((contDiff_pi.1 hu_t) j) i) j i x]
      congr 1
      ext y
      exact partialDeriv_comm ((contDiff_pi.1 hu_t) j) j i y
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hps := partialDeriv2_sum Finset.univ
      (g := fun j ↦ partialDeriv j (fun y ↦ u y t j))
      (fun j _ ↦ (contDiff_infty_partialDeriv ((contDiff_pi.1 hu_t) j) j).of_le (by simp)) i x
    rw [← hps]
    have hdiv0 : (fun y ↦ ∑ j : Fin 3, partialDeriv j (fun z ↦ u z t j) y) = fun _ ↦ (0 : ℝ) := by
      ext y
      rw [← spatialDiv_def]
      exact hns.incompressible y t ht
    rw [hdiv0, partialDeriv2_def, partialDeriv_def]
    simp [partialDeriv_def]
  rw [hterm1, hterm4, mul_zero, ← spatialDiv_def, ← scalarLaplacian_def, ← spatialDiv_def] at hsum
  linarith

private theorem inv_factorial_mul_choose (m k : ℕ) (hk : k ≤ m) :
    ((m.factorial : ℝ)⁻¹) * (m.choose k : ℝ) =
      ((k.factorial : ℝ)⁻¹) * (((m - k).factorial : ℝ)⁻¹) := by
  have hnat : (m.choose k * k.factorial * (m - k).factorial : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk : ((m - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  field_simp
  linarith

private theorem iteratedDeriv_convectiveDeriv_div_factorial
    (hns : IsIncompressibleNS3D L Re f u p) (m : ℕ) (x : Vec3) (t : ℝ) (j : Fin 3) :
    ((m.factorial : ℝ)⁻¹) *
        iteratedDeriv m (fun s ↦ convectiveDeriv (fun y ↦ u y s) (fun y ↦ u y s) x j) t =
      ∑ i ∈ Finset.range (m + 1),
        convectiveDeriv (fun y ↦ velTaylorCoeff i u y t)
          (fun y ↦ velTaylorCoeff (m - i) u y t) x j := by
  have hu_comp : ∀ l : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦ Function.uncurry u z l) :=
    fun l ↦ (contDiff_pi.1 hns.u_smooth) l
  have hfun : (fun s ↦ convectiveDeriv (fun y ↦ u y s) (fun y ↦ u y s) x j) =
      fun s ↦ ∑ l : Fin 3, u x s l * partialDeriv l (fun y ↦ u y s j) x := by
    ext s
    rw [convectiveDeriv_apply]
  rw [hfun, iteratedDeriv_fun_sum]
  · rw [Finset.mul_sum]
    have hterm : ∀ l : Fin 3,
        ((m.factorial : ℝ)⁻¹) *
            iteratedDeriv m (fun s ↦ u x s l * partialDeriv l (fun y ↦ u y s j) x) t =
          ∑ k ∈ Finset.range (m + 1),
            velTaylorCoeff k u x t l *
              partialDeriv l (fun y ↦ velTaylorCoeff (m - k) u y t j) x := by
      intro l
      have hmul := iteratedDeriv_fun_mul
        (f := fun s ↦ u x s l) (g := fun s ↦ partialDeriv l (fun y ↦ u y s j) x)
        (n := m) (x := t)
        (((contDiff_pair_snd (hu_comp l) x).of_le (by simp)).contDiffAt)
        (((contDiff_pair_snd (contDiff_partialDeriv_pair (hu_comp j) l) x).of_le
          (by simp)).contDiffAt)
      rw [hmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcomm := iteratedDeriv_partialDeriv_comm (hu_comp j) (m - k) l x t
      dsimp only [Function.uncurry] at hcomm
      rw [hcomm]
      have hcoeff : (fun y ↦ velTaylorCoeff (m - k) u y t j) =
          fun y ↦ (((m - k).factorial : ℝ)⁻¹) *
            iteratedDeriv (m - k) (fun s ↦ u y s j) t :=
        funext fun y ↦ velTaylorCoeff_apply (m - k) u y t j
      rw [hcoeff, partialDeriv_const_mul, velTaylorCoeff_apply]
      have hfc := inv_factorial_mul_choose m k hk_le
      calc
        ((m.factorial : ℝ)⁻¹) * ((m.choose k : ℝ) * iteratedDeriv k (fun s ↦ u x s l) t *
            partialDeriv l (fun y ↦ iteratedDeriv (m - k) (fun s ↦ u y s j) t) x)
          = (((m.factorial : ℝ)⁻¹) * (m.choose k : ℝ)) *
              (iteratedDeriv k (fun s ↦ u x s l) t *
                partialDeriv l (fun y ↦ iteratedDeriv (m - k) (fun s ↦ u y s j) t) x) := by ring
        _ = (((k.factorial : ℝ)⁻¹) * (((m - k).factorial : ℝ)⁻¹)) *
              (iteratedDeriv k (fun s ↦ u x s l) t *
                partialDeriv l (fun y ↦ iteratedDeriv (m - k) (fun s ↦ u y s j) t) x) := by
            rw [hfc]
        _ = ((k.factorial : ℝ)⁻¹) * iteratedDeriv k (fun s ↦ u x s l) t *
              ((((m - k).factorial : ℝ)⁻¹) *
                partialDeriv l (fun y ↦ iteratedDeriv (m - k) (fun s ↦ u y s j) t) x) := by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [convectiveDeriv_apply]
  · intro l _
    exact (((contDiff_pair_snd (hu_comp l) x).mul
      (contDiff_pair_snd (contDiff_partialDeriv_pair (hu_comp j) l) x)).of_le
      (by simp)).contDiffAt

/-- **Normalized temporal Taylor momentum equation (Eq. (7), `3D-SSIT.tex` line 145)**:
for $m \ge 1$ and $t \ge 0$,
$$(m + 1)\mathbf{u}^{(m+1)} + \sum_{i=0}^{m} (\mathbf{u}^{(i)} \cdot \nabla)\mathbf{u}^{(m-i)} =
-\nabla p^{(m)} + \frac{1}{Re}\Delta \mathbf{u}^{(m)}.$$ -/
theorem momentum_taylorCoeff (hns : IsIncompressibleNS3D L Re f u p) {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec3) (j : Fin 3) :
    ((m + 1 : ℝ) * velTaylorCoeff (m + 1) u x t j) +
        ∑ i ∈ Finset.range (m + 1),
          convectiveDeriv (fun y ↦ velTaylorCoeff i u y t)
            (fun y ↦ velTaylorCoeff (m - i) u y t) x j =
      -partialDeriv j (fun y ↦ pressTaylorCoeff m p y t) x +
        Re⁻¹ * vectorLaplacian (fun y ↦ velTaylorCoeff m u y t) x j := by
  have hu_j : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦ Function.uncurry u z j) :=
    (contDiff_pi.1 hns.u_smooth) j
  have hconv_sm : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec3 × ℝ ↦
        convectiveDeriv (fun y ↦ Function.uncurry u (y, z.2))
          (fun y ↦ Function.uncurry u (y, z.2)) z.1 j) := by
    have hfun : (fun z : Vec3 × ℝ ↦
        convectiveDeriv (fun y ↦ Function.uncurry u (y, z.2))
          (fun y ↦ Function.uncurry u (y, z.2)) z.1 j) =
        fun z ↦ ∑ l : Fin 3,
          Function.uncurry u z l * partialDeriv l (fun y ↦ Function.uncurry u (y, z.2) j) z.1 := by
      ext z
      rw [convectiveDeriv_apply]
    rw [hfun]
    exact ContDiff.sum fun l _ ↦
      ((contDiff_pi.1 hns.u_smooth) l).mul (contDiff_partialDeriv_pair hu_j l)
  have hlap_sm : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec3 × ℝ ↦ vectorLaplacian (fun y ↦ Function.uncurry u (y, z.2)) z.1 j) := by
    have hfun : (fun z : Vec3 × ℝ ↦ vectorLaplacian (fun y ↦ Function.uncurry u (y, z.2)) z.1 j) =
        fun z ↦ ∑ l : Fin 3,
          partialDeriv l (fun y ↦
            partialDeriv l (fun w ↦ Function.uncurry u (w, z.2) j) y) z.1 := by
      ext z
      rw [vectorLaplacian_apply, scalarLaplacian_def]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [partialDeriv2_def]
    rw [hfun]
    exact ContDiff.sum fun l _ ↦ contDiff_partialDeriv_pair (contDiff_partialDeriv_pair hu_j l) l
  have hlhs_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦
      deriv (fun r ↦ u x r j) s +
        convectiveDeriv (fun y ↦ u y s) (fun y ↦ u y s) x j) :=
    (contDiff_pair_snd (contDiff_deriv_snd hu_j) x).add (contDiff_pair_snd hconv_sm x)
  have hrhs_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦
      -partialDeriv j (fun y ↦ p y s) x +
        Re⁻¹ * vectorLaplacian (fun y ↦ u y s) x j + f x j) :=
    ((contDiff_pair_snd (contDiff_partialDeriv_pair hns.p_smooth j) x).neg.add
      (contDiff_const.mul (contDiff_pair_snd hlap_sm x))).add contDiff_const
  have hid := iteratedDeriv_eq_of_eqOn_Ici hlhs_sm hrhs_sm
    (fun s hs ↦ hns.momentum x s j hs) m ht
  have hid_scaled := congrArg (fun r ↦ ((m.factorial : ℝ)⁻¹) * r) hid
  have hm0 : m ≠ 0 := by omega
  have hconst_f : iteratedDeriv m (fun _ : ℝ ↦ f x j) t = 0 := by
    simp [iteratedDeriv_const, hm0]
  have hd1 := ((contDiff_pair_snd (contDiff_deriv_snd hu_j) x).of_le (by simp)).contDiffAt
    (x := t) (n := m)
  have hd2 := ((contDiff_pair_snd hconv_sm x).of_le (by simp)).contDiffAt (x := t) (n := m)
  have hd3 := ((contDiff_pair_snd (contDiff_partialDeriv_pair hns.p_smooth j) x).neg.of_le
    (by simp)).contDiffAt (x := t) (n := m)
  have hd4 := ((contDiff_const (c := Re⁻¹).mul (contDiff_pair_snd hlap_sm x)).of_le
    (by simp)).contDiffAt (x := t) (n := m)
  dsimp only [Function.uncurry] at hd1 hd2 hd3 hd4 hid_scaled
  rw [iteratedDeriv_fun_add hd1 hd2,
    iteratedDeriv_fun_add (hd3.add hd4) contDiffAt_const,
    iteratedDeriv_fun_add hd3 hd4,
    iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field,
    hconst_f, add_zero, mul_add, mul_add] at hid_scaled
  have h1 : ((m.factorial : ℝ)⁻¹) * iteratedDeriv m (fun s ↦ deriv (fun r ↦ u x r j) s) t =
      (m + 1 : ℝ) * velTaylorCoeff (m + 1) u x t j := by
    rw [← iteratedDeriv_succ', velTaylorCoeff_apply, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hm1 : ((m + 1 : ℝ)) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  have h2 := iteratedDeriv_convectiveDeriv_div_factorial hns m x t j
  have h3 : ((m.factorial : ℝ)⁻¹) *
      (-iteratedDeriv m (fun s ↦ partialDeriv j (fun y ↦ p y s) x) t) =
      -partialDeriv j (fun y ↦ pressTaylorCoeff m p y t) x := by
    have hcomm := iteratedDeriv_partialDeriv_comm hns.p_smooth m j x t
    dsimp only [Function.uncurry] at hcomm
    rw [hcomm]
    have hfun : (fun y ↦ pressTaylorCoeff m p y t) =
        fun y ↦ ((m.factorial : ℝ)⁻¹) * iteratedDeriv m (fun s ↦ p y s) t :=
      funext fun y ↦ pressTaylorCoeff_def m p y t
    rw [hfun, partialDeriv_const_mul]
    ring
  have h4 : ((m.factorial : ℝ)⁻¹) *
      (Re⁻¹ * iteratedDeriv m (fun s ↦ vectorLaplacian (fun y ↦ u y s) x j) t) =
      Re⁻¹ * vectorLaplacian (fun y ↦ velTaylorCoeff m u y t) x j := by
    have hlap_eq : (fun s ↦ vectorLaplacian (fun y ↦ u y s) x j) =
        fun s ↦ scalarLaplacian (fun y ↦ u y s j) x := by
      ext s
      rw [vectorLaplacian_apply]
    have hcomm := iteratedDeriv_scalarLaplacian_comm hu_j m x t
    dsimp only [Function.uncurry] at hcomm
    rw [hlap_eq, hcomm, vectorLaplacian_apply, scalarLaplacian_def, scalarLaplacian_def]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hfun : (fun y ↦ velTaylorCoeff m u y t j) =
        fun y ↦ ((m.factorial : ℝ)⁻¹) * iteratedDeriv m (fun s ↦ u y s j) t :=
      funext fun y ↦ velTaylorCoeff_apply m u y t j
    rw [hfun, partialDeriv2_def, partialDeriv2_def]
    have hp1 : partialDeriv l (fun y ↦ ((m.factorial : ℝ)⁻¹) *
          iteratedDeriv m (fun s ↦ u y s j) t) =
        fun y ↦ ((m.factorial : ℝ)⁻¹) *
          partialDeriv l (fun z ↦ iteratedDeriv m (fun s ↦ u z s j) t) y :=
      funext fun y ↦ partialDeriv_const_mul ((m.factorial : ℝ)⁻¹)
        (fun z ↦ iteratedDeriv m (fun s ↦ u z s j) t) l y
    rw [hp1, partialDeriv_const_mul]
    ring
  rw [h1, h2, h3, h4] at hid_scaled
  exact hid_scaled

/-- **Normalized temporal Taylor pressure Poisson equation (Eq. (8), `3D-SSIT.tex` line 148)**:
for $m \ge 1$ and $t \ge 0$,
$$\Delta p^{(m)} = -\sum_{i=0}^{m} \nabla \cdot
  \left[(\mathbf{u}^{(i)} \cdot \nabla)\mathbf{u}^{(m-i)}\right].$$ -/
theorem pressure_poisson_taylorCoeff (hns : IsIncompressibleNS3D L Re f u p) {m : ℕ}
    (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) (x : Vec3) :
    scalarLaplacian (fun y ↦ pressTaylorCoeff m p y t) x =
      -∑ i ∈ Finset.range (m + 1),
        spatialDiv (convectiveDeriv (fun y ↦ velTaylorCoeff i u y t)
          (fun y ↦ velTaylorCoeff (m - i) u y t)) x := by
  have hconv_sm : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec3 × ℝ ↦
        convectiveDeriv (fun y ↦ Function.uncurry u (y, z.2))
          (fun y ↦ Function.uncurry u (y, z.2)) z.1) := by
    rw [contDiff_pi]
    intro j
    have hu_j : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 × ℝ ↦ Function.uncurry u z j) :=
      (contDiff_pi.1 hns.u_smooth) j
    have hfun : (fun z : Vec3 × ℝ ↦
        convectiveDeriv (fun y ↦ Function.uncurry u (y, z.2))
          (fun y ↦ Function.uncurry u (y, z.2)) z.1 j) =
        fun z ↦ ∑ l : Fin 3,
          Function.uncurry u z l * partialDeriv l (fun y ↦ Function.uncurry u (y, z.2) j) z.1 := by
      ext z
      rw [convectiveDeriv_apply]
    rw [hfun]
    exact ContDiff.sum fun l _ ↦
      ((contDiff_pi.1 hns.u_smooth) l).mul (contDiff_partialDeriv_pair hu_j l)
  have hdiv_conv_sm : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec3 × ℝ ↦
        spatialDiv (convectiveDeriv (fun y ↦ Function.uncurry u (y, z.2))
          (fun y ↦ Function.uncurry u (y, z.2))) z.1) := by
    have hfun : (fun z : Vec3 × ℝ ↦
        spatialDiv (convectiveDeriv (fun y ↦ Function.uncurry u (y, z.2))
          (fun y ↦ Function.uncurry u (y, z.2))) z.1) =
        fun z ↦ ∑ j : Fin 3,
          partialDeriv j (fun y ↦
            convectiveDeriv (fun w ↦ Function.uncurry u (w, z.2))
              (fun w ↦ Function.uncurry u (w, z.2)) y j) z.1 := by
      ext z
      rw [spatialDiv_def]
    rw [hfun]
    exact ContDiff.sum fun j _ ↦ contDiff_partialDeriv_pair ((contDiff_pi.1 hconv_sm) j) j
  have hlap_p_sm : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec3 × ℝ ↦ scalarLaplacian (fun y ↦ Function.uncurry p (y, z.2)) z.1) := by
    have hfun : (fun z : Vec3 × ℝ ↦ scalarLaplacian (fun y ↦ Function.uncurry p (y, z.2)) z.1) =
        fun z ↦ ∑ j : Fin 3,
          partialDeriv j (fun y ↦
            partialDeriv j (fun w ↦ Function.uncurry p (w, z.2)) y) z.1 := by
      ext z
      rw [scalarLaplacian_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialDeriv2_def]
    rw [hfun]
    exact ContDiff.sum fun j _ ↦
      contDiff_partialDeriv_pair (contDiff_partialDeriv_pair hns.p_smooth j) j
  have hid := iteratedDeriv_eq_of_eqOn_Ici
    (contDiff_pair_snd hlap_p_sm x)
    (contDiff_const.sub (contDiff_pair_snd hdiv_conv_sm x))
    (fun s hs ↦ pressure_poisson_eq hns hs x) m ht
  have hid_scaled := congrArg (fun r ↦ ((m.factorial : ℝ)⁻¹) * r) hid
  have hm0 : m ≠ 0 := by omega
  have hconst_div : iteratedDeriv m (fun _ : ℝ ↦ spatialDiv f x) t = 0 := by
    simp [iteratedDeriv_const, hm0]
  have hd_sub := ((contDiff_pair_snd hdiv_conv_sm x).of_le (by simp)).contDiffAt (x := t) (n := m)
  dsimp only [Function.uncurry] at hd_sub hid_scaled
  rw [iteratedDeriv_fun_sub contDiffAt_const hd_sub,
    hconst_div, zero_sub, mul_neg] at hid_scaled
  have hlhs : ((m.factorial : ℝ)⁻¹) *
      iteratedDeriv m (fun s ↦ scalarLaplacian (fun y ↦ p y s) x) t =
      scalarLaplacian (fun y ↦ pressTaylorCoeff m p y t) x := by
    have hcomm := iteratedDeriv_scalarLaplacian_comm hns.p_smooth m x t
    dsimp only [Function.uncurry] at hcomm
    rw [hcomm, scalarLaplacian_def,
      scalarLaplacian_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hfun : (fun y ↦ pressTaylorCoeff m p y t) =
        fun y ↦ ((m.factorial : ℝ)⁻¹) * iteratedDeriv m (fun s ↦ p y s) t :=
      funext fun y ↦ pressTaylorCoeff_def m p y t
    rw [hfun, partialDeriv2_def, partialDeriv2_def]
    have hp1 : partialDeriv l (fun y ↦ ((m.factorial : ℝ)⁻¹) *
          iteratedDeriv m (fun s ↦ p y s) t) =
        fun y ↦ ((m.factorial : ℝ)⁻¹) *
          partialDeriv l (fun z ↦ iteratedDeriv m (fun s ↦ p z s) t) y :=
      funext fun y ↦ partialDeriv_const_mul _ _ l y
    rw [hp1, partialDeriv_const_mul]
  have hrhs : ((m.factorial : ℝ)⁻¹) *
      iteratedDeriv m (fun s ↦ spatialDiv (convectiveDeriv (fun y ↦ u y s) (fun y ↦ u y s)) x) t =
      ∑ i ∈ Finset.range (m + 1),
        spatialDiv (convectiveDeriv (fun y ↦ velTaylorCoeff i u y t)
          (fun y ↦ velTaylorCoeff (m - i) u y t)) x := by
    have hcomm := iteratedDeriv_spatialDiv_comm hconv_sm m x t
    dsimp only [Function.uncurry] at hcomm
    rw [hcomm, spatialDiv_def, Finset.mul_sum]
    have hterm : ∀ j : Fin 3,
        ((m.factorial : ℝ)⁻¹) *
            partialDeriv j (fun y ↦
              iteratedDeriv m
                (fun s ↦ convectiveDeriv (fun w ↦ u w s) (fun w ↦ u w s) y) t j) x =
          ∑ i ∈ Finset.range (m + 1),
            partialDeriv j (fun y ↦
              convectiveDeriv (fun w ↦ velTaylorCoeff i u w t)
                (fun w ↦ velTaylorCoeff (m - i) u w t) y j) x := by
      intro j
      rw [← partialDeriv_const_mul]
      have hfun : (fun y ↦ ((m.factorial : ℝ)⁻¹) *
            iteratedDeriv m
              (fun s ↦ convectiveDeriv (fun w ↦ u w s) (fun w ↦ u w s) y) t j) =
          fun y ↦ ∑ i ∈ Finset.range (m + 1),
            convectiveDeriv (fun w ↦ velTaylorCoeff i u w t)
              (fun w ↦ velTaylorCoeff (m - i) u w t) y j := by
        ext y
        have hj := iteratedDeriv_pi_coord (contDiff_pair_snd hconv_sm y) m t j
        dsimp only [Function.uncurry] at hj
        rw [hj, iteratedDeriv_convectiveDeriv_div_factorial hns m y t j]
      rw [hfun]
      refine partialDeriv_sum (Finset.range (m + 1)) (fun i _ ↦ ?_) j x
      have hui := velTaylorCoeff_smooth hns i t
      have humi := velTaylorCoeff_smooth hns (m - i) t
      have hci : ContDiff ℝ (⊤ : ℕ∞)
          (fun y ↦ convectiveDeriv (fun w ↦ velTaylorCoeff i u w t)
            (fun w ↦ velTaylorCoeff (m - i) u w t) y j) := by
        have hce : (fun y ↦ convectiveDeriv (fun w ↦ velTaylorCoeff i u w t)
            (fun w ↦ velTaylorCoeff (m - i) u w t) y j) =
            fun y ↦ ∑ l : Fin 3,
              velTaylorCoeff i u y t l *
                partialDeriv l (fun w ↦ velTaylorCoeff (m - i) u w t j) y := by
          ext y
          rw [convectiveDeriv_apply]
        rw [hce]
        exact ContDiff.sum fun l _ ↦
          ((contDiff_pi.1 hui) l).mul (contDiff_infty_partialDeriv ((contDiff_pi.1 humi) j) l)
      exact hci.of_le (by simp)
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spatialDiv_def]
  rw [hlhs, hrhs] at hid_scaled
  exact hid_scaled

/-! ### 4. Algebraic Invariance Helpers and Lemma B (`Recursive Symmetry`) -/

private theorem isScalarInvariant_sub {τ : AxisIsometry3} {φ ψ : ScalarField3}
    (hφ : IsScalarInvariant τ φ) (hψ : IsScalarInvariant τ ψ) :
    IsScalarInvariant τ (fun x ↦ φ x - ψ x) := by
  rw [isScalarInvariant_def] at hφ hψ ⊢
  intro x
  have h1 := hφ x
  have h2 := hψ x
  rw [AxisIsometry3.transformScalar_apply] at h1 h2 ⊢
  rw [h1, h2]

private theorem isScalarInvariant_neg {τ : AxisIsometry3} {φ : ScalarField3}
    (hφ : IsScalarInvariant τ φ) :
    IsScalarInvariant τ (fun x ↦ -φ x) := by
  rw [isScalarInvariant_def] at hφ ⊢
  intro x
  have h1 := hφ x
  rw [AxisIsometry3.transformScalar_apply] at h1 ⊢
  rw [h1]

private theorem isScalarInvariant_sum {ι : Type*} (s : Finset ι) {τ : AxisIsometry3}
    {φ : ι → ScalarField3} (hφ : ∀ i ∈ s, IsScalarInvariant τ (φ i)) :
    IsScalarInvariant τ (fun x ↦ ∑ i ∈ s, φ i x) := by
  rw [isScalarInvariant_def]
  intro x
  rw [AxisIsometry3.transformScalar_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h := hφ i hi
  rw [isScalarInvariant_def] at h
  simpa [AxisIsometry3.transformScalar_apply] using h x

private theorem isVectorInvariant_add {τ : AxisIsometry3} {v w : VectorField3}
    (hv : IsVectorInvariant τ v) (hw : IsVectorInvariant τ w) :
    IsVectorInvariant τ (fun x ↦ v x + w x) := by
  rw [isVectorInvariant_def] at hv hw ⊢
  intro x
  ext j
  rw [AxisIsometry3.transformVector_apply, Pi.add_apply, Pi.add_apply,
    mul_add, ← AxisIsometry3.transformVector_apply, ← AxisIsometry3.transformVector_apply,
    congr_fun (hv x) j, congr_fun (hw x) j]

private theorem isVectorInvariant_sub {τ : AxisIsometry3} {v w : VectorField3}
    (hv : IsVectorInvariant τ v) (hw : IsVectorInvariant τ w) :
    IsVectorInvariant τ (fun x ↦ v x - w x) := by
  rw [isVectorInvariant_def] at hv hw ⊢
  intro x
  ext j
  rw [AxisIsometry3.transformVector_apply, Pi.sub_apply, Pi.sub_apply,
    mul_sub, ← AxisIsometry3.transformVector_apply, ← AxisIsometry3.transformVector_apply,
    congr_fun (hv x) j, congr_fun (hw x) j]

private theorem isVectorInvariant_neg {τ : AxisIsometry3} {v : VectorField3}
    (hv : IsVectorInvariant τ v) :
    IsVectorInvariant τ (fun x ↦ -v x) := by
  rw [isVectorInvariant_def] at hv ⊢
  intro x
  ext j
  rw [AxisIsometry3.transformVector_apply, Pi.neg_apply, Pi.neg_apply,
    mul_neg, ← AxisIsometry3.transformVector_apply, congr_fun (hv x) j]

private theorem isVectorInvariant_smul {τ : AxisIsometry3} (c : ℝ) {v : VectorField3}
    (hv : IsVectorInvariant τ v) :
    IsVectorInvariant τ (fun x ↦ c • v x) := by
  rw [isVectorInvariant_def] at hv ⊢
  intro x
  ext j
  rw [AxisIsometry3.transformVector_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    (τ.sign j : ℝ) * (c * v (τ.invApply x) j) =
        c * ((τ.sign j : ℝ) * v (τ.invApply x) j) := by ring
    _ = c * τ.transformVector v x j := by rw [AxisIsometry3.transformVector_apply]
    _ = c * v x j := by rw [congr_fun (hv x) j]

private theorem isVectorInvariant_sum {ι : Type*} (s : Finset ι) {τ : AxisIsometry3}
    {v : ι → VectorField3} (hv : ∀ i ∈ s, IsVectorInvariant τ (v i)) :
    IsVectorInvariant τ (fun x ↦ ∑ i ∈ s, v i x) := by
  rw [isVectorInvariant_def]
  intro x
  ext j
  rw [AxisIsometry3.transformVector_apply, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h := hv i hi
  rw [isVectorInvariant_def] at h
  rw [← AxisIsometry3.transformVector_apply, congr_fun (h x) j]

/-- **Lemma B base case for pressure ($m = 0$, `3D-SSIT.tex` lines 211–216)**: if
$\mathbf{u}(\cdot, t_0)$ and $\mathbf{f}$ are $\tau$-invariant at $t_0 \ge 0$, then
$p^{(0)}(\cdot, t_0) = p(\cdot, t_0)$ is $\tau$-invariant. -/
theorem lemmaB_press_zero (hns : IsIncompressibleNS3D L Re f u p) (τ : AxisIsometry3)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hu₀ : IsVectorInvariant τ (fun x ↦ u x t₀))
    (hf : IsVectorInvariant τ f) :
    IsScalarInvariant τ (fun x ↦ p x t₀) := by
  refine isScalarInvariant_of_scalarLaplacian_invariant hns.period_pos τ
    (p_time_contDiff hns t₀) (hns.p_periodic t₀ ht₀) ?_
  have hfun : scalarLaplacian (fun y ↦ p y t₀) =
      fun x ↦ spatialDiv f x -
        spatialDiv (convectiveDeriv (fun y ↦ u y t₀) (fun y ↦ u y t₀)) x :=
    funext fun x ↦ pressure_poisson_eq hns ht₀ x
  rw [hfun]
  exact isScalarInvariant_sub hf.spatialDiv (hu₀.convectiveDeriv hu₀).spatialDiv

/-- **Lemma B base case for first velocity Taylor coefficient ($m = 0$, `3D-SSIT.tex` lines
219–226)**: if $\mathbf{u}(\cdot, t_0)$ and $\mathbf{f}$ are $\tau$-invariant at $t_0 \ge 0$,
then $\mathbf{u}^{(1)}(\cdot, t_0)$ is $\tau$-invariant. -/
theorem lemmaB_vel_one (hns : IsIncompressibleNS3D L Re f u p) (τ : AxisIsometry3)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hu₀ : IsVectorInvariant τ (fun x ↦ u x t₀))
    (hf : IsVectorInvariant τ f) :
    IsVectorInvariant τ (fun x ↦ velTaylorCoeff 1 u x t₀) := by
  have hp₀ : IsScalarInvariant τ (fun x ↦ p x t₀) := lemmaB_press_zero hns τ ht₀ hu₀ hf
  have hfun : (fun x ↦ velTaylorCoeff 1 u x t₀) =
      fun x ↦ -spatialGrad (fun y ↦ p y t₀) x +
        Re⁻¹ • vectorLaplacian (fun y ↦ u y t₀) x + f x -
        convectiveDeriv (fun y ↦ u y t₀) (fun y ↦ u y t₀) x := by
    ext x j
    have hm := hns.momentum x t₀ j ht₀
    have hv1 : velTaylorCoeff 1 u x t₀ j = deriv (fun s ↦ u x s j) t₀ := by
      simp [velTaylorCoeff_apply, iteratedDeriv_one]
    rw [hv1, Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      spatialGrad_apply, smul_eq_mul]
    linarith
  rw [hfun]
  exact isVectorInvariant_sub
    (isVectorInvariant_add
      (isVectorInvariant_add (isVectorInvariant_neg hp₀.spatialGrad)
        (isVectorInvariant_smul Re⁻¹ hu₀.vectorLaplacian))
      hf)
    (hu₀.convectiveDeriv hu₀)

/-- **Lemma B inductive step for pressure (`3D-SSIT.tex` lines 232–236)**: if
$\mathbf{u}^{(i)}(\cdot, t_0)$ is $\tau$-invariant for all $0 \le i \le n + 1$, then
$p^{(n+1)}(\cdot, t_0)$ is $\tau$-invariant. -/
theorem lemmaB_press_succ (hns : IsIncompressibleNS3D L Re f u p) (τ : AxisIsometry3)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {n : ℕ}
    (ih_u : ∀ i : ℕ, i ≤ n + 1 → IsVectorInvariant τ (fun x ↦ velTaylorCoeff i u x t₀)) :
    IsScalarInvariant τ (fun x ↦ pressTaylorCoeff (n + 1) p x t₀) := by
  refine isScalarInvariant_of_scalarLaplacian_invariant hns.period_pos τ
    (pressTaylorCoeff_smooth hns (n + 1) t₀) (pressTaylorCoeff_periodic hns (n + 1) ht₀) ?_
  have hfun : scalarLaplacian (fun y ↦ pressTaylorCoeff (n + 1) p y t₀) =
      fun x ↦ -∑ i ∈ Finset.range (n + 2),
        spatialDiv (convectiveDeriv (fun y ↦ velTaylorCoeff i u y t₀)
          (fun y ↦ velTaylorCoeff (n + 1 - i) u y t₀)) x :=
    funext fun x ↦ pressure_poisson_taylorCoeff hns (by omega : 1 ≤ n + 1) ht₀ x
  rw [hfun]
  refine isScalarInvariant_neg (isScalarInvariant_sum (Finset.range (n + 2)) fun i hi ↦ ?_)
  have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact ((ih_u i hi_le).convectiveDeriv (ih_u (n + 1 - i) (by omega))).spatialDiv

/-- **Lemma B inductive step for velocity (`3D-SSIT.tex` lines 238–249)**: if
$\mathbf{u}^{(i)}(\cdot, t_0)$ is $\tau$-invariant for all $0 \le i \le n + 1$ and
$p^{(n+1)}(\cdot, t_0)$ is $\tau$-invariant, then $\mathbf{u}^{(n+2)}(\cdot, t_0)$ is
$\tau$-invariant. -/
theorem lemmaB_vel_succ (hns : IsIncompressibleNS3D L Re f u p) (τ : AxisIsometry3)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {n : ℕ}
    (ih_u : ∀ i : ℕ, i ≤ n + 1 → IsVectorInvariant τ (fun x ↦ velTaylorCoeff i u x t₀))
    (hp_succ : IsScalarInvariant τ (fun x ↦ pressTaylorCoeff (n + 1) p x t₀)) :
    IsVectorInvariant τ (fun x ↦ velTaylorCoeff (n + 2) u x t₀) := by
  have hn2 : ((n + 2 : ℝ)) ≠ 0 := by positivity
  have hfun : (fun x ↦ velTaylorCoeff (n + 2) u x t₀) =
      fun x ↦ ((n + 2 : ℝ)⁻¹) •
        (-spatialGrad (fun y ↦ pressTaylorCoeff (n + 1) p y t₀) x +
          Re⁻¹ • vectorLaplacian (fun y ↦ velTaylorCoeff (n + 1) u y t₀) x -
          ∑ i ∈ Finset.range (n + 2),
            convectiveDeriv (fun y ↦ velTaylorCoeff i u y t₀)
              (fun y ↦ velTaylorCoeff (n + 1 - i) u y t₀) x) := by
    ext x j
    have hm := momentum_taylorCoeff hns (by omega : 1 ≤ n + 1) ht₀ x j
    have hn1 : ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) := by push_cast; ring
    rw [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      spatialGrad_apply, Finset.sum_apply, smul_eq_mul, smul_eq_mul]
    rw [hn1] at hm
    have hmul : (n + 2 : ℝ) * velTaylorCoeff (n + 2) u x t₀ j =
        -partialDeriv j (fun y ↦ pressTaylorCoeff (n + 1) p y t₀) x +
          Re⁻¹ * vectorLaplacian (fun y ↦ velTaylorCoeff (n + 1) u y t₀) x j -
          ∑ i ∈ Finset.range (n + 2),
            convectiveDeriv (fun y ↦ velTaylorCoeff i u y t₀)
              (fun y ↦ velTaylorCoeff (n + 1 - i) u y t₀) x j := by
      linarith
    rw [← hmul, inv_mul_cancel_left₀ hn2]
  rw [hfun]
  refine isVectorInvariant_smul ((n + 2 : ℝ)⁻¹) ?_
  refine isVectorInvariant_sub
    (isVectorInvariant_add (isVectorInvariant_neg hp_succ.spatialGrad)
      (isVectorInvariant_smul Re⁻¹ (ih_u (n + 1) (le_refl _)).vectorLaplacian))
    (isVectorInvariant_sum (Finset.range (n + 2)) fun i hi ↦ ?_)
  have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (ih_u i hi_le).convectiveDeriv (ih_u (n + 1 - i) (by omega))

/-- **Lemma B (Recursive Symmetry, `3D-SSIT.tex` lines 204–254)**: for any smooth $L$-periodic
solution $(\mathbf{u}, p)$ of the 3D incompressible Navier-Stokes equations on $t \ge 0$ with
$\tau$-invariant steady external force $\mathbf{f}$, if $\mathbf{u}(\cdot, t_0)$ is
$\tau$-invariant at $t_0 \ge 0$, then every higher-order temporal velocity Taylor coefficient
$\mathbf{u}^{(m+1)}(\cdot, t_0)$ and every temporal pressure Taylor coefficient
$p^{(m)}(\cdot, t_0)$ ($m \ge 0$) is $\tau$-invariant at $t_0$. -/
theorem lemmaB_recursive_symmetry (hns : IsIncompressibleNS3D L Re f u p) (τ : AxisIsometry3)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hu₀ : IsVectorInvariant τ (fun x ↦ u x t₀))
    (hf : IsVectorInvariant τ f) (m : ℕ) :
    IsVectorInvariant τ (fun x ↦ velTaylorCoeff (m + 1) u x t₀) ∧
      IsScalarInvariant τ (fun x ↦ pressTaylorCoeff m p x t₀) := by
  have hstrong : ∀ k : ℕ,
      IsVectorInvariant τ (fun x ↦ velTaylorCoeff (k + 1) u x t₀) ∧
        IsScalarInvariant τ (fun x ↦ pressTaylorCoeff k p x t₀) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        have hp₀ : IsScalarInvariant τ (fun x ↦ pressTaylorCoeff 0 p x t₀) := by
          have hfun : (fun x ↦ pressTaylorCoeff 0 p x t₀) = fun x ↦ p x t₀ :=
            funext fun x ↦ pressTaylorCoeff_zero p x t₀
          rw [hfun]
          exact lemmaB_press_zero hns τ ht₀ hu₀ hf
        exact ⟨lemmaB_vel_one hns τ ht₀ hu₀ hf, hp₀⟩
      | succ n =>
        have ih_u : ∀ i : ℕ, i ≤ n + 1 →
            IsVectorInvariant τ (fun x ↦ velTaylorCoeff i u x t₀) := by
          intro i hi
          cases i with
          | zero =>
            have hfun : (fun x ↦ velTaylorCoeff 0 u x t₀) = fun x ↦ u x t₀ :=
              funext fun x ↦ velTaylorCoeff_zero u x t₀
            rw [hfun]
            exact hu₀
          | succ j =>
            exact (ih j (by omega)).1
        have hp_succ := lemmaB_press_succ hns τ ht₀ ih_u
        exact ⟨lemmaB_vel_succ hns τ ht₀ ih_u hp_succ, hp_succ⟩
  exact hstrong m

/-- All temporal velocity Taylor coefficients $\mathbf{u}^{(m)}(\cdot, t_0)$ ($m \ge 0$)
inherit spatial $\tau$-invariance at $t_0 \ge 0$. -/
theorem velTaylorCoeff_invariant_all (hns : IsIncompressibleNS3D L Re f u p)
    (τ : AxisIsometry3) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hu₀ : IsVectorInvariant τ (fun x ↦ u x t₀)) (hf : IsVectorInvariant τ f) (m : ℕ) :
    IsVectorInvariant τ (fun x ↦ velTaylorCoeff m u x t₀) := by
  cases m with
  | zero =>
    have hfun : (fun x ↦ velTaylorCoeff 0 u x t₀) = fun x ↦ u x t₀ :=
      funext fun x ↦ velTaylorCoeff_zero u x t₀
    rw [hfun]
    exact hu₀
  | succ k =>
    exact (lemmaB_recursive_symmetry hns τ ht₀ hu₀ hf k).1

end Papers.arxiv_2610_33115
