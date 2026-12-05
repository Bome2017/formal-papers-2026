module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muñoz-Cabello, T. Nishimura, R. Oset
   Sinha, "Recovery problem of parametrizations from Legendre data", arXiv:2602.19924v1,
   https://arxiv.org/abs/2602.19924v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19924.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Parametrization and Moving Orthonormal Frame

This module formalizes Section 3 of C. Muñoz-Cabello, T. Nishimura, and R. Oset Sinha,
*Recovery problem of parametrizations from Legendre data* (`arXiv:2602.19924`):

* The spherical coordinate parametrization `sphereParam` (`ν^n`) of the unit `n`-sphere `S^n`,
  its recursive relation, real-analyticity, and unit-norm property;
* The coordinate tangent fields `sphereDeriv` (`μ̃_i`) and unit tangent fields
  `sphereUnitDeriv` (`μ̂_i`);
* Lemma 3.1: orthogonality of the tangent fields, norm formula `‖μ̃_k‖`, characterization of
  the regular locus `Reg(ν^n)`, and the orthogonal basis `{ν^n, μ̃_0, ..., μ̃_{n-1}}`;
* Proposition 1: the orthonormal moving frame `{ν^n, μ̂_0, ..., μ̂_{n-1}}`, its associated
  orthonormal basis, and the vector expansion formula;
* Counterexamples to injectivity of `ν^n` and the unsigned norm formula on `(-π, π)^n`,
  together with the sharp repair on the principal spherical coordinate domain.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2602_19924

section SphericalParametrization

/-- Append a scalar `φ` as the last coordinate of `θ : EuclideanSpace ℝ (Fin n)`. -/
def snoc {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.snoc (fun i => θ i) φ)

/-- Coordinate of `snoc θ φ` at `i.castSucc`. -/
@[simp]
theorem snoc_castSucc {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) (i : Fin n) :
    snoc θ φ i.castSucc = θ i := by
  simp [snoc]

/-- Last coordinate of `snoc θ φ`. -/
@[simp]
theorem snoc_last {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    snoc θ φ (Fin.last n) = φ := by
  simp [snoc]

private def initVecCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (ContinuousLinearMap.pi fun i : Fin n => EuclideanSpace.proj i.castSucc)

@[simp]
private theorem initVecCLM_apply {n : ℕ} (θ : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    initVecCLM n θ i = θ i.castSucc := by rfl

@[simp]
private theorem initVecCLM_snoc {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    initVecCLM n (snoc θ φ) = θ := by
  ext i
  simp

private theorem snoc_initVecCLM_last {n : ℕ} (θ : EuclideanSpace ℝ (Fin (n + 1))) :
    snoc (initVecCLM n θ) (θ (Fin.last n)) = θ := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp

@[simp]
private theorem initVecCLM_single_castSucc {n : ℕ} (i : Fin n) :
    initVecCLM n (EuclideanSpace.single i.castSucc 1) = EuclideanSpace.single i 1 := by
  ext j
  simp [PiLp.single_apply]

@[simp]
private theorem initVecCLM_single_last (n : ℕ) :
    initVecCLM n (EuclideanSpace.single (Fin.last n) 1) = 0 := by
  ext j
  simp [(Fin.castSucc_lt_last j).ne]

/-- The spherical parametrization `ν^n : ℝ^n → ℝ^{n+1}` (`_23022026_recovery.tex:831-832`).
Coordinate `0` is `∏ i, cos (θ i)`, and coordinate `m + 1` is
`sin (θ (n - 1 - m)) * ∏ j < n - 1 - m, cos (θ j)`. -/
def sphereParam (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm <|
    Fin.cases (∏ i : Fin n, Real.cos (θ i))
      (fun m => Real.sin (θ m.rev) * ∏ j : Fin n with j < m.rev, Real.cos (θ j))

/-- Zeroth coordinate of `sphereParam`. -/
@[simp]
theorem sphereParam_apply_zero (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    sphereParam n θ 0 = ∏ i : Fin n, Real.cos (θ i) := by rfl

/-- Successor coordinate of `sphereParam`. -/
@[simp]
theorem sphereParam_apply_succ (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (m : Fin n) :
    sphereParam n θ m.succ =
      Real.sin (θ m.rev) * ∏ j : Fin n with j < m.rev, Real.cos (θ j) := by rfl

/-- Explicit index formula for nonzero coordinates of `sphereParam`. -/
theorem sphereParam_apply_of_pos {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    {k : Fin (n + 1)} (hk : 0 < k.1) :
    sphereParam n θ k =
      Real.sin (θ ⟨n - k.1, Nat.sub_lt_of_pos_le hk (Nat.le_of_lt_succ k.2)⟩) *
        ∏ j : Fin n with j.1 < n - k.1, Real.cos (θ j) := by
  obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp hk)
  have hrev : m.rev = ⟨n - m.succ.1, Nat.sub_lt_of_pos_le hk (Nat.le_of_lt_succ m.succ.2)⟩ := by
    ext
    simp [Fin.val_rev]
  rw [sphereParam_apply_succ, hrev]
  simp only [Fin.lt_def]

/-- Explicit `n = 1` formula for `sphereParam`. -/
theorem sphereParam_one (θ : EuclideanSpace ℝ (Fin 1)) :
    sphereParam 1 θ 0 = Real.cos (θ 0) ∧ sphereParam 1 θ 1 = Real.sin (θ 0) := by
  refine ⟨by simp, ?_⟩
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [h1, sphereParam_apply_succ]
  simp [Fin.rev_zero]

/-- Explicit `n = 2` formula for `sphereParam` (`_23022026_recovery.tex:882`). -/
theorem sphereParam_two (θ : EuclideanSpace ℝ (Fin 2)) :
    sphereParam 2 θ 0 = Real.cos (θ 0) * Real.cos (θ 1) ∧
      sphereParam 2 θ 1 = Real.cos (θ 0) * Real.sin (θ 1) ∧
      sphereParam 2 θ 2 = Real.sin (θ 0) := by
  refine ⟨by simp [Fin.prod_univ_two], ?_, ?_⟩
  · have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    rw [h1, sphereParam_apply_succ]
    have hrev : (0 : Fin 2).rev = 1 := rfl
    have hfilt : (Finset.univ.filter (fun j : Fin 2 => j < 1)) = {0} := by
      ext j
      fin_cases j <;> simp
    rw [hrev, hfilt, Finset.prod_singleton, mul_comm]
  · have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    rw [h2, sphereParam_apply_succ]
    have hrev : (1 : Fin 2).rev = 0 := rfl
    have hfilt : (Finset.univ.filter (fun j : Fin 2 => j < 0)) = ∅ := by
      ext j
      fin_cases j <;> simp
    rw [hrev, hfilt, Finset.prod_empty, mul_one]

private theorem prod_cos_snoc_lt_last {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    (∏ j : Fin (n + 1) with j < Fin.last n, Real.cos (snoc α φ j)) =
      ∏ j : Fin n, Real.cos (α j) := by
  symm
  refine Finset.prod_bij (fun (i : Fin n) _ => i.castSucc) ?_ ?_ ?_ ?_
  · intro i _
    simp
  · intro i₁ _ i₂ _ h
    exact Fin.castSucc_inj.mp h
  · intro j hj
    have hj' : j.1 < n := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.1, hj'⟩, Finset.mem_univ _, ?_⟩
    ext
    rfl
  · intro i _
    simp

private theorem prod_cos_snoc_lt_castSucc {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (k : Fin n) :
    (∏ j : Fin (n + 1) with j < k.castSucc, Real.cos (snoc α φ j)) =
      ∏ j : Fin n with j < k, Real.cos (α j) := by
  symm
  refine Finset.prod_bij (fun (i : Fin n) _ => i.castSucc) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Fin.castSucc_lt_castSucc_iff.mpr hi
  · intro i₁ _ i₂ _ h
    exact Fin.castSucc_inj.mp h
  · intro j hj
    have hj' : j < k.castSucc := (Finset.mem_filter.mp hj).2
    have hlt : j.1 < k.1 := hj'
    refine ⟨⟨j.1, lt_trans hlt k.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    · ext
      rfl
  · intro i _
    simp

/-- Zeroth coordinate of `sphereParam (n + 1) (snoc θ φ)`. -/
theorem sphereParam_snoc_zero (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    sphereParam (n + 1) (snoc θ φ) 0 = sphereParam n θ 0 * Real.cos φ := by
  simp [Fin.prod_univ_castSucc]

/-- First coordinate of `sphereParam (n + 1) (snoc θ φ)`. -/
theorem sphereParam_snoc_one (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    sphereParam (n + 1) (snoc θ φ) 1 = sphereParam n θ 0 * Real.sin φ := by
  have h1 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
  rw [h1, sphereParam_apply_succ, Fin.rev_zero n, snoc_last, prod_cos_snoc_lt_last,
    ← sphereParam_apply_zero, mul_comm]

/-- Tail coordinates `(j + 2)` of `sphereParam (n + 1) (snoc θ φ)`. -/
theorem sphereParam_snoc_succ_succ (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) (j : Fin n) :
    sphereParam (n + 1) (snoc θ φ) j.succ.succ = sphereParam n θ j.succ := by
  rw [sphereParam_apply_succ, sphereParam_apply_succ, Fin.rev_succ, snoc_castSucc,
    prod_cos_snoc_lt_castSucc]

/-- Recursive identity for `sphereParam` (`_23022026_recovery.tex:872-876`). -/
theorem sphereParam_succ (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    sphereParam (n + 1) (snoc θ φ) =
      (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
        (Fin.cases (sphereParam n θ 0 * Real.cos φ)
          (Fin.cases (sphereParam n θ 0 * Real.sin φ)
            (fun j => sphereParam n θ j.succ))) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · rw [sphereParam_snoc_zero]
    rfl
  · intro m
    refine Fin.cases ?_ ?_ m
    · rw [show Fin.succ (0 : Fin (n + 1)) = 1 from rfl, sphereParam_snoc_one]
      rfl
    · intro j
      rw [sphereParam_snoc_succ_succ]
      rfl

private theorem analyticOnNhd_finset_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) :
    (∀ i ∈ s, AnalyticOnNhd ℝ (f i) Set.univ) →
      AnalyticOnNhd ℝ (fun x => ∏ i ∈ s, f i x) Set.univ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _ _ _
    exact analyticAt_const
  · intro a s ha ih hsub
    have hcons : (fun x => ∏ i ∈ insert a s, f i x) =
        fun x => f a x * ∏ i ∈ s, f i x := by
      ext x
      exact Finset.prod_insert ha
    rw [hcons]
    exact (hsub a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hsub i (Finset.mem_insert_of_mem hi))

/-- `sphereParam n` is real-analytic on all of `ℝ^n`. -/
theorem analyticOnNhd_sphereParam (n : ℕ) : AnalyticOnNhd ℝ (sphereParam n) Set.univ := by
  have hcos : ∀ i : Fin n, AnalyticOnNhd ℝ (fun θ : EuclideanSpace ℝ (Fin n) => Real.cos (θ i))
      Set.univ := fun i => by
    simpa [Function.comp_def] using
      (Real.analyticOnNhd_cos (s := Set.univ)).compContinuousLinearMap
        (u := EuclideanSpace.proj (𝕜 := ℝ) i)
  have hsin : ∀ i : Fin n, AnalyticOnNhd ℝ (fun θ : EuclideanSpace ℝ (Fin n) => Real.sin (θ i))
      Set.univ := fun i => by
    simpa [Function.comp_def] using
      (Real.analyticOnNhd_sin (s := Set.univ)).compContinuousLinearMap
        (u := EuclideanSpace.proj (𝕜 := ℝ) i)
  have hcoord : AnalyticOnNhd ℝ (fun θ : EuclideanSpace ℝ (Fin n) => fun k => sphereParam n θ k)
      Set.univ := by
    refine AnalyticOnNhd.pi fun k => ?_
    refine Fin.cases ?_ ?_ k
    · have hfn : (fun θ : EuclideanSpace ℝ (Fin n) => sphereParam n θ 0) =
          fun θ => ∏ i : Fin n, Real.cos (θ i) := by
        ext θ
        exact sphereParam_apply_zero n θ
      rw [hfn]
      exact analyticOnNhd_finset_prod Finset.univ
        (fun i (θ : EuclideanSpace ℝ (Fin n)) => Real.cos (θ i)) fun i _ => hcos i
    · intro m
      have hfn : (fun θ : EuclideanSpace ℝ (Fin n) => sphereParam n θ m.succ) =
          fun θ => Real.sin (θ m.rev) * ∏ j : Fin n with j < m.rev, Real.cos (θ j) := by
        ext θ
        exact sphereParam_apply_succ n θ m
      rw [hfn]
      have hprod : AnalyticOnNhd ℝ
          (fun θ : EuclideanSpace ℝ (Fin n) =>
            ∏ j ∈ Finset.univ.filter (· < m.rev), Real.cos (θ j)) Set.univ :=
        analyticOnNhd_finset_prod _
          (fun i (θ : EuclideanSpace ℝ (Fin n)) => Real.cos (θ i)) fun i _ => hcos i
      exact (hsin m.rev).mul hprod
  have heq : sphereParam n =
      fun θ => ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm :
        (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (fun k => sphereParam n θ k) := by
    ext θ k
    rfl
  rw [heq]
  intro x hx
  exact (((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm :
    (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).analyticAt _).comp (hcoord x hx)

/-- `sphereParam n` is everywhere differentiable on `ℝ^n`. -/
theorem differentiable_sphereParam (n : ℕ) : Differentiable ℝ (sphereParam n) :=
  differentiableOn_univ.mp (analyticOnNhd_sphereParam n).differentiableOn

/-- The squared Euclidean norm of `sphereParam n θ` is `1`. -/
theorem norm_sq_sphereParam (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    ‖sphereParam n θ‖ ^ 2 = 1 := by
  induction n with
  | zero =>
    rw [EuclideanSpace.norm_sq_eq]
    simp
  | succ n ih =>
    rw [← snoc_initVecCLM_last θ]
    set α := initVecCLM n θ
    set φ := θ (Fin.last n)
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, show Fin.succ (0 : Fin (n + 1)) = 1 from rfl]
    simp only [sphereParam_snoc_zero, sphereParam_snoc_one, sphereParam_snoc_succ_succ]
    have hnorm : (sphereParam n α 0) ^ 2 + ∑ j : Fin n, (sphereParam n α j.succ) ^ 2 =
        ‖sphereParam n α‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ]
    calc
      (sphereParam n α 0 * Real.cos φ) ^ 2 +
          ((sphereParam n α 0 * Real.sin φ) ^ 2 + ∑ j : Fin n, (sphereParam n α j.succ) ^ 2)
        = (sphereParam n α 0) ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) +
            ∑ j : Fin n, (sphereParam n α j.succ) ^ 2 := by ring
      _ = (sphereParam n α 0) ^ 2 + ∑ j : Fin n, (sphereParam n α j.succ) ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = ‖sphereParam n α‖ ^ 2 := hnorm
      _ = 1 := ih α

/-- `sphereParam n θ` has unit norm for every `θ`. -/
@[simp]
theorem norm_sphereParam (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    ‖sphereParam n θ‖ = 1 := by
  have hsq := norm_sq_sphereParam n θ
  nlinarith [norm_nonneg (sphereParam n θ)]

/-- `sphereParam n θ` lies on the unit `n`-sphere `unitSphere n`. -/
theorem sphereParam_mem_unitSphere (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    sphereParam n θ ∈ unitSphere n :=
  (mem_unitSphere_iff _).mpr (norm_sphereParam n θ)

end SphericalParametrization

section TangentFields

/-- The `i`-th coordinate tangent vector field `μ̃_i(θ) = ∂ν^n/∂θ_i(θ)` along `sphereParam`
(`_23022026_recovery.tex:838-840`). -/
def sphereDeriv (n : ℕ) (i : Fin n) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  fderiv ℝ (sphereParam n) θ (EuclideanSpace.single i 1)

/-- Definition lemma for `sphereDeriv`. -/
theorem sphereDeriv_def (n : ℕ) (i : Fin n) (θ : EuclideanSpace ℝ (Fin n)) :
    sphereDeriv n i θ = fderiv ℝ (sphereParam n) θ (EuclideanSpace.single i 1) := by rfl

private theorem fderiv_sphereParam_coord_snoc_mul {n : ℕ} {g : ℝ → ℝ} {g' : ℝ}
    (k : Fin (n + 2)) (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1)))
    (hcoord : ∀ (α : EuclideanSpace ℝ (Fin n)) (ψ : ℝ),
      sphereParam (n + 1) (snoc α ψ) k = sphereParam n α 0 * g ψ)
    (hg_deriv : HasDerivAt g g' φ) :
    fderiv ℝ (sphereParam (n + 1)) (snoc θ φ) v k =
      fderiv ℝ (sphereParam n) θ (initVecCLM n v) 0 * g φ +
        sphereParam n θ 0 * g' * v (Fin.last n) := by
  have hleft : HasFDerivAt (fun x => sphereParam (n + 1) x k)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 2)) k).comp
        (fderiv ℝ (sphereParam (n + 1)) (snoc θ φ)))
      (snoc θ φ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 2)) k).hasFDerivAt.comp (snoc θ φ)
      (differentiable_sphereParam (n + 1) (snoc θ φ)).hasFDerivAt
  have h0 : HasFDerivAt (fun y => sphereParam n y 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) 0).comp (fderiv ℝ (sphereParam n) θ))
      (initVecCLM n (snoc θ φ)) := by
    rw [initVecCLM_snoc]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) 0).hasFDerivAt.comp θ
      (differentiable_sphereParam n θ).hasFDerivAt
  have hf1 : HasFDerivAt (fun x => sphereParam n (initVecCLM n x) 0)
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) 0).comp
        (fderiv ℝ (sphereParam n) θ)).comp (initVecCLM n))
      (snoc θ φ) :=
    h0.comp (snoc θ φ) (initVecCLM n).hasFDerivAt
  have hf2 : HasFDerivAt (fun x => g (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) x))
      (g' • EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)) (snoc θ φ) :=
    hg_deriv.comp_hasFDerivAt_of_eq (snoc θ φ)
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).hasFDerivAt (snoc_last θ φ).symm
  have hmul := hf1.mul hf2
  have hfun : (fun x => sphereParam (n + 1) x k) =
      (fun x => sphereParam n (initVecCLM n x) 0) *
        (fun x => g (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) x)) := by
    ext x
    conv_lhs => rw [← snoc_initVecCLM_last x, hcoord]
    rfl
  rw [← hfun] at hmul
  have heq := congr_arg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ => L v)
    (hleft.unique hmul)
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, initVecCLM_snoc, snoc_last] at heq
  linarith

private theorem fderiv_sphereParam_coord_snoc_succ_succ {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) (j : Fin n) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (sphereParam (n + 1)) (snoc θ φ) v j.succ.succ =
      fderiv ℝ (sphereParam n) θ (initVecCLM n v) j.succ := by
  have hleft : HasFDerivAt (fun x => sphereParam (n + 1) x j.succ.succ)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 2)) j.succ.succ).comp
        (fderiv ℝ (sphereParam (n + 1)) (snoc θ φ)))
      (snoc θ φ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 2)) j.succ.succ).hasFDerivAt.comp (snoc θ φ)
      (differentiable_sphereParam (n + 1) (snoc θ φ)).hasFDerivAt
  have hright : HasFDerivAt (fun x => sphereParam (n + 1) x j.succ.succ)
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) j.succ).comp
        (fderiv ℝ (sphereParam n) θ)).comp (initVecCLM n))
      (snoc θ φ) := by
    have hfun : (fun x => sphereParam (n + 1) x j.succ.succ) =
        fun x => sphereParam n (initVecCLM n x) j.succ := by
      ext x
      conv_lhs => rw [← snoc_initVecCLM_last x, sphereParam_snoc_succ_succ]
    rw [hfun]
    have h0 : HasFDerivAt (fun y => sphereParam n y j.succ)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) j.succ).comp
          (fderiv ℝ (sphereParam n) θ))
        (initVecCLM n (snoc θ φ)) := by
      rw [initVecCLM_snoc]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) j.succ).hasFDerivAt.comp θ
        (differentiable_sphereParam n θ).hasFDerivAt
    exact h0.comp (snoc θ φ) (initVecCLM n).hasFDerivAt
  exact congr_arg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ => L v) (hleft.unique hright)

/-- Zeroth coordinate of `sphereDeriv (n + 1) i.castSucc (snoc θ φ)`. -/
@[simp]
theorem sphereDeriv_snoc_castSucc_zero {n : ℕ} (i : Fin n)
    (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    sphereDeriv (n + 1) i.castSucc (snoc θ φ) 0 = sphereDeriv n i θ 0 * Real.cos φ := by
  rw [sphereDeriv_def,
    fderiv_sphereParam_coord_snoc_mul 0 θ φ _ (sphereParam_snoc_zero n) (Real.hasDerivAt_cos φ)]
  simp [sphereDeriv_def, (Fin.castSucc_lt_last i).ne]

/-- First coordinate of `sphereDeriv (n + 1) i.castSucc (snoc θ φ)`. -/
@[simp]
theorem sphereDeriv_snoc_castSucc_one {n : ℕ} (i : Fin n)
    (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    sphereDeriv (n + 1) i.castSucc (snoc θ φ) 1 = sphereDeriv n i θ 0 * Real.sin φ := by
  rw [sphereDeriv_def,
    fderiv_sphereParam_coord_snoc_mul 1 θ φ _ (sphereParam_snoc_one n) (Real.hasDerivAt_sin φ)]
  simp [sphereDeriv_def, (Fin.castSucc_lt_last i).ne]

/-- Tail coordinates `(j + 2)` of `sphereDeriv (n + 1) i.castSucc (snoc θ φ)`. -/
@[simp]
theorem sphereDeriv_snoc_castSucc_succ_succ {n : ℕ} (i : Fin n)
    (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) (j : Fin n) :
    sphereDeriv (n + 1) i.castSucc (snoc θ φ) j.succ.succ = sphereDeriv n i θ j.succ := by
  rw [sphereDeriv_def, fderiv_sphereParam_coord_snoc_succ_succ, initVecCLM_single_castSucc,
    sphereDeriv_def]

/-- Zeroth coordinate of `sphereDeriv (n + 1) (Fin.last n) (snoc θ φ)`. -/
@[simp]
theorem sphereDeriv_snoc_last_zero (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    sphereDeriv (n + 1) (Fin.last n) (snoc θ φ) 0 = -(sphereParam n θ 0 * Real.sin φ) := by
  rw [sphereDeriv_def,
    fderiv_sphereParam_coord_snoc_mul 0 θ φ _ (sphereParam_snoc_zero n) (Real.hasDerivAt_cos φ)]
  simp

/-- First coordinate of `sphereDeriv (n + 1) (Fin.last n) (snoc θ φ)`. -/
@[simp]
theorem sphereDeriv_snoc_last_one (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    sphereDeriv (n + 1) (Fin.last n) (snoc θ φ) 1 = sphereParam n θ 0 * Real.cos φ := by
  rw [sphereDeriv_def,
    fderiv_sphereParam_coord_snoc_mul 1 θ φ _ (sphereParam_snoc_one n) (Real.hasDerivAt_sin φ)]
  simp

/-- Tail coordinates `(j + 2)` of `sphereDeriv (n + 1) (Fin.last n) (snoc θ φ)`. -/
@[simp]
theorem sphereDeriv_snoc_last_succ_succ (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (j : Fin n) :
    sphereDeriv (n + 1) (Fin.last n) (snoc θ φ) j.succ.succ = 0 := by
  rw [sphereDeriv_def, fderiv_sphereParam_coord_snoc_succ_succ, initVecCLM_single_last, map_zero]
  rfl

/-- Every coordinate tangent vector `μ̃_i(θ)` is orthogonal to `ν^n(θ)`
(`_23022026_recovery.tex:841-849`). -/
theorem inner_sphereParam_sphereDeriv_eq_zero (n : ℕ) (i : Fin n)
    (θ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (sphereParam n θ) (sphereDeriv n i θ) = 0 := by
  have hconst : (fun x => inner ℝ (sphereParam n x) (sphereParam n x)) = fun _ => (1 : ℝ) := by
    ext x
    rw [real_inner_self_eq_norm_sq, norm_sq_sphereParam]
  have h1 : HasFDerivAt (fun x => inner ℝ (sphereParam n x) (sphereParam n x))
      (0 : _ →L[ℝ] ℝ) θ := by
    rw [hconst]
    exact hasFDerivAt_const (1 : ℝ) θ
  have h2 := HasFDerivAt.inner ℝ (differentiable_sphereParam n θ).hasFDerivAt
    (differentiable_sphereParam n θ).hasFDerivAt
  have heq := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
    L (EuclideanSpace.single i 1)) (h2.unique h1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply, ← sphereDeriv_def] at heq
  rw [real_inner_comm (sphereParam n θ) (sphereDeriv n i θ)] at heq
  linarith

/-- The `i`-th unit tangent vector field `μ̂_i(θ) = μ̃_i(θ) / ‖μ̃_i(θ)‖` along `sphereParam`
(`_23022026_recovery.tex:924`). -/
def sphereUnitDeriv (n : ℕ) (i : Fin n) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (‖sphereDeriv n i θ‖)⁻¹ • sphereDeriv n i θ

/-- Definition lemma for `sphereUnitDeriv`. -/
theorem sphereUnitDeriv_def (n : ℕ) (i : Fin n) (θ : EuclideanSpace ℝ (Fin n)) :
    sphereUnitDeriv n i θ = (‖sphereDeriv n i θ‖)⁻¹ • sphereDeriv n i θ := by rfl

end TangentFields

section Lemma31


/-- **Lemma 3.1 (orthogonality)** (`_23022026_recovery.tex:851-855`): distinct coordinate
tangent vectors `μ̃_i(θ)` and `μ̃_j(θ)` are orthogonal at every `θ`. -/
theorem inner_sphereDeriv_eq_zero :
    ∀ {n : ℕ} {i j : Fin n}, i ≠ j → ∀ (θ : EuclideanSpace ℝ (Fin n)),
      inner ℝ (sphereDeriv n i θ) (sphereDeriv n j θ) = 0
  | 0, i, _, _, _ => Fin.elim0 i
  | n + 1, i, j, hij, θ => by
    rw [← snoc_initVecCLM_last θ]
    set α := initVecCLM n θ
    set φ := θ (Fin.last n)
    have hsplit : ∀ (u v : EuclideanSpace ℝ (Fin (n + 2))),
        inner ℝ u v =
          u 0 * v 0 + u 1 * v 1 + ∑ k : Fin n, u k.succ.succ * v k.succ.succ := by
      intro u v
      rw [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [RCLike.inner_apply, mul_comm, add_assoc]
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact absurd rfl hij
    · simp [hsplit]
      ring
    · simp [hsplit]
      ring
    · rename_i i₀ j₀
      have hij₀ : i₀ ≠ j₀ := fun h => hij (congrArg Fin.castSucc h)
      have ih := inner_sphereDeriv_eq_zero hij₀ α
      have hinner_n :
          sphereDeriv n i₀ α 0 * sphereDeriv n j₀ α 0 +
            ∑ k : Fin n, sphereDeriv n i₀ α k.succ * sphereDeriv n j₀ α k.succ = 0 := by
        simpa [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply, mul_comm] using ih
      rw [hsplit]
      simp only [sphereDeriv_snoc_castSucc_zero, sphereDeriv_snoc_castSucc_one,
        sphereDeriv_snoc_castSucc_succ_succ]
      calc
        sphereDeriv n i₀ α 0 * Real.cos φ * (sphereDeriv n j₀ α 0 * Real.cos φ) +
            sphereDeriv n i₀ α 0 * Real.sin φ * (sphereDeriv n j₀ α 0 * Real.sin φ) +
            ∑ k : Fin n, sphereDeriv n i₀ α k.succ * sphereDeriv n j₀ α k.succ
          = (sphereDeriv n i₀ α 0 * sphereDeriv n j₀ α 0) *
              ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) +
              ∑ k : Fin n, sphereDeriv n i₀ α k.succ * sphereDeriv n j₀ α k.succ := by ring
        _ = sphereDeriv n i₀ α 0 * sphereDeriv n j₀ α 0 +
              ∑ k : Fin n, sphereDeriv n i₀ α k.succ * sphereDeriv n j₀ α k.succ := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = 0 := hinner_n

private theorem norm_sq_sphereDeriv :
    ∀ (n : ℕ) (k : Fin n) (θ : EuclideanSpace ℝ (Fin n)),
      ‖sphereDeriv n k θ‖ ^ 2 = (∏ j : Fin n with j < k, Real.cos (θ j)) ^ 2
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, θ => by
    rw [← snoc_initVecCLM_last θ]
    set α := initVecCLM n θ
    set φ := θ (Fin.last n)
    induction k using Fin.lastCases with
    | last =>
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, show Fin.succ (0 : Fin (n + 1)) = 1 from rfl]
      simp only [sphereDeriv_snoc_last_zero, sphereDeriv_snoc_last_one,
        sphereDeriv_snoc_last_succ_succ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, add_zero]
      rw [prod_cos_snoc_lt_last, ← sphereParam_apply_zero]
      ring_nf
      rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]
    | cast k₀ =>
      have ih := norm_sq_sphereDeriv n k₀ α
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, show Fin.succ (0 : Fin (n + 1)) = 1 from rfl]
      simp only [sphereDeriv_snoc_castSucc_zero, sphereDeriv_snoc_castSucc_one,
        sphereDeriv_snoc_castSucc_succ_succ]
      have hnorm_n :
          (sphereDeriv n k₀ α 0) ^ 2 + ∑ m : Fin n, (sphereDeriv n k₀ α m.succ) ^ 2 =
            ‖sphereDeriv n k₀ α‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ]
      rw [prod_cos_snoc_lt_castSucc]
      calc
        (sphereDeriv n k₀ α 0 * Real.cos φ) ^ 2 +
            ((sphereDeriv n k₀ α 0 * Real.sin φ) ^ 2 +
              ∑ m : Fin n, (sphereDeriv n k₀ α m.succ) ^ 2)
          = (sphereDeriv n k₀ α 0) ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) +
              ∑ m : Fin n, (sphereDeriv n k₀ α m.succ) ^ 2 := by ring
        _ = (sphereDeriv n k₀ α 0) ^ 2 + ∑ m : Fin n, (sphereDeriv n k₀ α m.succ) ^ 2 := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = ‖sphereDeriv n k₀ α‖ ^ 2 := hnorm_n
        _ = (∏ j : Fin n with j < k₀, Real.cos (α j)) ^ 2 := ih

/-- **Lemma 3.1 (norms, sharp form)** (`_23022026_recovery.tex:861-867`): the Euclidean norm of
`μ̃_k(θ)` equals `|∏ j < k, cos (θ j)|`. -/
theorem norm_sphereDeriv (n : ℕ) (k : Fin n) (θ : EuclideanSpace ℝ (Fin n)) :
    ‖sphereDeriv n k θ‖ = |∏ j : Fin n with j < k, Real.cos (θ j)| := by
  have h := congrArg Real.sqrt (norm_sq_sphereDeriv n k θ)
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] using h

/-- **Lemma 3.1 (nonnegative-cosine norm formula)** (`_23022026_recovery.tex:861-867`): when
`cos (θ j) ≥ 0` for all `j < k`, `‖μ̃_k(θ)‖ = ∏ j < k, cos (θ j)` without absolute value. -/
theorem norm_sphereDeriv_eq_prod_cos {n : ℕ} {k : Fin n} {θ : EuclideanSpace ℝ (Fin n)}
    (hcos : ∀ j : Fin n, j < k → 0 ≤ Real.cos (θ j)) :
    ‖sphereDeriv n k θ‖ = ∏ j : Fin n with j < k, Real.cos (θ j) := by
  rw [norm_sphereDeriv, abs_of_nonneg]
  exact Finset.prod_nonneg fun j hj => hcos j (Finset.mem_filter.mp hj).2

private theorem norm_sq_fderiv_sphereParam {n : ℕ} (θ u : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (sphereParam n) θ u‖ ^ 2 =
      ∑ i : Fin n, (u i) ^ 2 * ‖sphereDeriv n i θ‖ ^ 2 := by
  have hu : u = ∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have hLu : fderiv ℝ (sphereParam n) θ u = ∑ i : Fin n, u i • sphereDeriv n i θ := by
    conv_lhs => rw [hu, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, sphereDeriv_def]
  rw [← real_inner_self_eq_norm_sq, hLu, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, inner_sphereDeriv_eq_zero hji.symm θ,
      mul_zero, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Characterization of regularity on any domain `U`: `θ ∈ Reg(ν^n|_U)` iff `θ ∈ U` and
`cos (θ j) ≠ 0` for all `j` with `j + 1 < n`. -/
theorem mem_regularSet_sphereParam_on_iff {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n)) :
    θ ∈ regularSet U (sphereParam n) ↔
      θ ∈ U ∧ ∀ j : Fin n, j.1 + 1 < n → Real.cos (θ j) ≠ 0 := by
  rw [mem_regularSet_iff]
  refine and_congr_right fun _ => ?_
  have hinj_norm : Function.Injective (fderiv ℝ (sphereParam n) θ) ↔
      ∀ i : Fin n, ‖sphereDeriv n i θ‖ ≠ 0 := by
    constructor
    · intro hinj i h0
      have hL0 : fderiv ℝ (sphereParam n) θ (EuclideanSpace.single i 1) = 0 := by
        rw [← sphereDeriv_def, ← norm_eq_zero]
        exact h0
      have heq := hinj (hL0.trans (map_zero _).symm)
      have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v i) heq
      simp at hcoord
    · intro hne u₁ u₂ heq
      have hsub : fderiv ℝ (sphereParam n) θ (u₁ - u₂) = 0 := by
        rw [map_sub, heq, sub_self]
      have hsq : ∑ i : Fin n, ((u₁ - u₂) i) ^ 2 * ‖sphereDeriv n i θ‖ ^ 2 = 0 := by
        rw [← norm_sq_fderiv_sphereParam, hsub, norm_zero, zero_pow two_ne_zero]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp hsq
      ext i
      have hi := hterm i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with h1 | h2
      · have hzero : (u₁ - u₂) i = 0 := sq_eq_zero_iff.mp h1
        exact sub_eq_zero.mp hzero
      · exact absurd (sq_eq_zero_iff.mp h2) (hne i)
  rw [hinj_norm]
  constructor
  · intro hne j hj
    have hprod := hne ⟨j.1 + 1, hj⟩
    rw [norm_sphereDeriv, abs_ne_zero, Finset.prod_ne_zero_iff] at hprod
    exact hprod j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.lt_succ_self j.1⟩)
  · intro hcos i
    rw [norm_sphereDeriv, abs_ne_zero, Finset.prod_ne_zero_iff]
    intro j hj
    have hjlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
    exact hcos j (lt_of_le_of_lt (Nat.succ_le_of_lt hjlt) i.2)

/-- **Lemma 3.1 (regular locus)** (`_23022026_recovery.tex:852-859`): `θ` is a regular point of
`ν^n` iff `cos (θ j) ≠ 0` for every coordinate index `j` with `j + 1 < n`. -/
theorem mem_regularSet_sphereParam_iff (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    θ ∈ regularSet Set.univ (sphereParam n) ↔
      ∀ j : Fin n, j.1 + 1 < n → Real.cos (θ j) ≠ 0 := by
  rw [mem_regularSet_sphereParam_on_iff]
  simp

/-- At a regular point `θ ∈ Reg(ν^n)`, every `‖μ̃_i(θ)‖` is nonzero. -/
theorem norm_sphereDeriv_ne_zero {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n)) (i : Fin n) :
    ‖sphereDeriv n i θ‖ ≠ 0 := by
  rw [norm_sphereDeriv, abs_ne_zero, Finset.prod_ne_zero_iff]
  intro j hj
  have hcos := (mem_regularSet_sphereParam_iff n θ).mp hθ
  have hjlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
  exact hcos j (lt_of_le_of_lt (Nat.succ_le_of_lt hjlt) i.2)

/-- At a regular point `θ ∈ Reg(ν^n)`, every `μ̂_i(θ)` has norm `1`. -/
@[simp]
theorem norm_sphereUnitDeriv_eq_one {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n)) (i : Fin n) :
    ‖sphereUnitDeriv n i θ‖ = 1 := by
  rw [sphereUnitDeriv_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_sphereDeriv_ne_zero hθ i)]

/-- `ν^n(θ)` is orthogonal to `μ̂_i(θ)` for all `θ` and `i`. -/
theorem inner_sphereParam_sphereUnitDeriv_eq_zero (n : ℕ) (i : Fin n)
    (θ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (sphereParam n θ) (sphereUnitDeriv n i θ) = 0 := by
  rw [sphereUnitDeriv_def, inner_smul_right, inner_sphereParam_sphereDeriv_eq_zero, mul_zero]

/-- Distinct unit tangent vectors `μ̂_i(θ)` and `μ̂_j(θ)` are orthogonal for all `θ`. -/
theorem inner_sphereUnitDeriv_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (θ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (sphereUnitDeriv n i θ) (sphereUnitDeriv n j θ) = 0 := by
  rw [sphereUnitDeriv_def, sphereUnitDeriv_def, inner_smul_left, inner_smul_right,
    inner_sphereDeriv_eq_zero hij θ, mul_zero, mul_zero]

/-- Recovering `μ̃_i(θ)` from `μ̂_i(θ)` at a regular point. -/
theorem sphereDeriv_eq_norm_smul_sphereUnitDeriv {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n)) (i : Fin n) :
    sphereDeriv n i θ = ‖sphereDeriv n i θ‖ • sphereUnitDeriv n i θ := by
  rw [sphereUnitDeriv_def, smul_smul, mul_inv_cancel₀ (norm_sphereDeriv_ne_zero hθ i), one_smul]

/-- The orthogonal tangent frame `{ν^n(θ), μ̃_0(θ), ..., μ̃_{n-1}(θ)}`. -/
def sphereTangentFrame (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.cases (sphereParam n θ) (fun i => sphereDeriv n i θ)

/-- Zeroth element of `sphereTangentFrame`. -/
@[simp]
theorem sphereTangentFrame_zero (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    sphereTangentFrame n θ 0 = sphereParam n θ := by rfl

/-- Successor elements of `sphereTangentFrame`. -/
@[simp]
theorem sphereTangentFrame_succ (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    sphereTangentFrame n θ i.succ = sphereDeriv n i θ := by rfl

private theorem pairwise_inner_sphereTangentFrame (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    Pairwise fun a b : Fin (n + 1) =>
      inner ℝ (sphereTangentFrame n θ a) (sphereTangentFrame n θ b) = 0 := by
  intro a b hab
  induction a using Fin.cases <;> induction b using Fin.cases
  · exact absurd rfl hab
  · simp [inner_sphereParam_sphereDeriv_eq_zero]
  · rw [sphereTangentFrame_succ, sphereTangentFrame_zero, real_inner_comm]
    exact inner_sphereParam_sphereDeriv_eq_zero n _ θ
  · rename_i i j
    have hij : i ≠ j := fun h => hab (congrArg Fin.succ h)
    simp [inner_sphereDeriv_eq_zero hij]

private theorem sphereTangentFrame_ne_zero {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n)) (a : Fin (n + 1)) :
    sphereTangentFrame n θ a ≠ 0 := by
  refine Fin.cases ?_ ?_ a
  · intro h0
    rw [sphereTangentFrame_zero] at h0
    have hn : ‖sphereParam n θ‖ = 0 := by rw [h0, norm_zero]
    rw [norm_sphereParam] at hn
    exact one_ne_zero hn
  · intro i
    simp [← norm_ne_zero_iff, norm_sphereDeriv_ne_zero hθ i]

private theorem linearIndependent_sphereTangentFrame {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n)) :
    LinearIndependent ℝ (sphereTangentFrame n θ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have hinner : inner ℝ (∑ b : Fin (n + 1), c b • sphereTangentFrame n θ b)
      (sphereTangentFrame n θ a) = 0 := by
    rw [hc, inner_zero_left]
  rw [sum_inner, Finset.sum_eq_single a] at hinner
  · rw [inner_smul_left, real_inner_self_eq_norm_sq] at hinner
    have hnorm : ‖sphereTangentFrame n θ a‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sphereTangentFrame_ne_zero hθ a))
    exact (mul_eq_zero.mp hinner).resolve_right hnorm
  · intro b _ hba
    rw [inner_smul_left, pairwise_inner_sphereTangentFrame n θ hba, mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- **Lemma 3.1 (orthogonal basis)** (`_23022026_recovery.tex:856-859`): at every regular point
`θ ∈ Reg(ν^n)`, `{ν^n(θ), μ̃_0(θ), ..., μ̃_{n-1}(θ)}` consists of pairwise orthogonal nonzero
vectors and is linearly independent. -/
theorem sphereDeriv_orthogonal_basis {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n)) :
    (Pairwise fun a b : Fin (n + 1) =>
      inner ℝ (sphereTangentFrame n θ a) (sphereTangentFrame n θ b) = 0) ∧
    (∀ a : Fin (n + 1), sphereTangentFrame n θ a ≠ 0) ∧
    LinearIndependent ℝ (sphereTangentFrame n θ) :=
  ⟨pairwise_inner_sphereTangentFrame n θ, sphereTangentFrame_ne_zero hθ,
    linearIndependent_sphereTangentFrame hθ⟩

/-- The vector-space basis `{ν^n(θ), μ̃_0(θ), ..., μ̃_{n-1}(θ)}` of `ℝ^{n+1}` at a regular point
`θ ∈ Reg(ν^n)` (`_23022026_recovery.tex:856-859`). -/
def sphereDerivBasis {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n)) :
    Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_sphereTangentFrame hθ) (by simp)

/-- Coercion of `sphereDerivBasis` to a family of vectors. -/
@[simp]
theorem coe_sphereDerivBasis {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n)) :
    ⇑(sphereDerivBasis hθ) = sphereTangentFrame n θ :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

end Lemma31

section Proposition1

/-- The moving frame `{ν^n(θ), μ̂_0(θ), ..., μ̂_{n-1}(θ)}` (`_23022026_recovery.tex:920-924`). -/
def sphereFrame (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.cases (sphereParam n θ) (fun i => sphereUnitDeriv n i θ)

/-- Zeroth element of `sphereFrame`. -/
@[simp]
theorem sphereFrame_zero (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    sphereFrame n θ 0 = sphereParam n θ := by rfl

/-- Successor elements of `sphereFrame`. -/
@[simp]
theorem sphereFrame_succ (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    sphereFrame n θ i.succ = sphereUnitDeriv n i θ := by rfl

/-- **Proposition 1 (orthonormality)** (`_23022026_recovery.tex:919-925`): at every regular point
`θ ∈ Reg(ν^n)`, `{ν^n(θ), μ̂_0(θ), ..., μ̂_{n-1}(θ)}` is an orthonormal family in `ℝ^{n+1}`. -/
theorem proposition1_sphereFrame_orthonormal {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n)) :
    Orthonormal ℝ (sphereFrame n θ) := by
  rw [orthonormal_iff_ite]
  intro a b
  induction a using Fin.cases <;> induction b using Fin.cases
  · simp
  · rename_i j
    simp [(Fin.succ_ne_zero j).symm, inner_sphereParam_sphereUnitDeriv_eq_zero]
  · rename_i i
    simp [Fin.succ_ne_zero i, real_inner_comm, inner_sphereParam_sphereUnitDeriv_eq_zero]
  · rename_i i j
    by_cases hij : i = j
    · subst hij
      simp [norm_sphereUnitDeriv_eq_one hθ i]
    · simp [Fin.succ_inj, hij, inner_sphereUnitDeriv_eq_zero hij θ]

/-- **Proposition 1 (orthonormal basis)** (`_23022026_recovery.tex:919-925`): the orthonormal
basis of `ℝ^{n+1}` formed by `{ν^n(θ), μ̂_0(θ), ..., μ̂_{n-1}(θ)}` at `θ ∈ Reg(ν^n)`. -/
def proposition1_sphereFrame_basis {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n)) :
    OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (basisOfOrthonormalOfCardEqFinrank (proposition1_sphereFrame_orthonormal hθ)
    (by simp)).toOrthonormalBasis
    (by
      rw [coe_basisOfOrthonormalOfCardEqFinrank]
      exact proposition1_sphereFrame_orthonormal hθ)

/-- Coercion of `proposition1_sphereFrame_basis` to a family of vectors. -/
@[simp]
theorem coe_proposition1_sphereFrame_basis {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n)) :
    ⇑(proposition1_sphereFrame_basis hθ) = sphereFrame n θ := by
  rw [proposition1_sphereFrame_basis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]

/-- Expansion of any vector `v ∈ ℝ^{n+1}` in the orthonormal frame
`{ν^n(θ), μ̂_0(θ), ..., μ̂_{n-1}(θ)}`. -/
theorem eq_sum_sphereFrame {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ regularSet Set.univ (sphereParam n))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    v = inner ℝ v (sphereParam n θ) • sphereParam n θ +
      ∑ i : Fin n, inner ℝ v (sphereUnitDeriv n i θ) • sphereUnitDeriv n i θ := by
  let b := proposition1_sphereFrame_basis hθ
  have hrep : ∑ k : Fin (n + 1), inner ℝ (b k) v • b k = v := b.sum_repr' v
  conv_lhs => rw [← hrep]
  rw [Fin.sum_univ_succ]
  simp only [b, coe_proposition1_sphereFrame_basis, sphereFrame_zero, sphereFrame_succ]
  congr 1
  · rw [real_inner_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]

end Proposition1

section Section3Errata

/-- The open cube `W = (-π, π)^n ⊆ ℝ^n` (`_23022026_recovery.tex:831`). -/
def openCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { θ | ∀ i : Fin n, θ i ∈ Set.Ioo (-Real.pi) Real.pi }

/-- Membership in `openCube n`. -/
@[simp]
theorem mem_openCube_iff {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    θ ∈ openCube n ↔ ∀ i : Fin n, θ i ∈ Set.Ioo (-Real.pi) Real.pi := by rfl

private theorem sphereParam_eq_last_of_coord_zero_eq_pi_div_two {n : ℕ} (hn : 1 ≤ n)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ⟨0, hn⟩ = Real.pi / 2) :
    sphereParam n θ = EuclideanSpace.single (Fin.last n) 1 := by
  ext k
  refine Fin.cases ?_ ?_ k
  · rw [sphereParam_apply_zero, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩)]
    · simp [Fin.ext_iff, (Nat.ne_of_gt hn).symm]
    · rw [hθ, Real.cos_pi_div_two]
  · intro m
    rw [sphereParam_apply_succ]
    by_cases hm : m.rev = ⟨0, hn⟩
    · have hfilt : (Finset.univ.filter (fun j : Fin n => j < m.rev)) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hj
        have hm0 : m.rev.1 = 0 := congrArg Fin.val hm
        exact Nat.not_lt_zero j.1 (hm0 ▸ (hj : j.1 < m.rev.1))
      have hm_last : m.succ = Fin.last n := by
        ext
        have hrev : m.rev.1 = 0 := congrArg Fin.val hm
        simp only [Fin.val_rev] at hrev
        simp only [Fin.val_succ, Fin.val_last]
        omega
      rw [hfilt, Finset.prod_empty, mul_one, hm, hθ, Real.sin_pi_div_two, hm_last]
      simp
    · have hlt : (⟨0, hn⟩ : Fin n) < m.rev :=
        Nat.pos_of_ne_zero fun h => hm (Fin.ext h)
      have hprod : (∏ j : Fin n with j < m.rev, Real.cos (θ j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) ?_
        rw [hθ, Real.cos_pi_div_two]
      have hne_last : m.succ ≠ Fin.last n := by
        intro heq
        apply hm
        ext
        have hval := congrArg Fin.val heq
        simp only [Fin.val_succ, Fin.val_last] at hval
        simp only [Fin.val_rev]
        omega
      rw [hprod, mul_zero]
      simp [hne_last]

/-- **Section 3 erratum (non-injectivity on `W`)** (`_23022026_recovery.tex:831-833`): for
`n ≥ 2`, `sphereParam n` is not injective on `openCube n = (-π, π)^n`, since
`(π/2, 0, ..., 0)` and `(π/2, 1, 0, ..., 0)` both lie in `W` and map to `(0, ..., 0, 1)`. -/
theorem sphereParam_not_injective_on_openCube {n : ℕ} (hn : 2 ≤ n) :
    ¬ Set.InjOn (sphereParam n) (openCube n) := by
  intro hinj
  have h1n : 1 ≤ n := le_trans (by decide) hn
  let i₀ : Fin n := ⟨0, h1n⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  let θ₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (Real.pi / 2)
  let θ₂ : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single i₀ (Real.pi / 2) + EuclideanSpace.single i₁ 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hθ₁_mem : θ₁ ∈ openCube n := by
    intro i
    simp only [θ₁, PiLp.single_apply]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hθ₂_mem : θ₂ ∈ openCube n := by
    intro i
    simp only [θ₂, PiLp.add_apply, PiLp.single_apply]
    split_ifs with h1 h2
    · subst h1; exact absurd h2 hi₀₁
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hθ₁_coord : θ₁ i₀ = Real.pi / 2 := by
    simp [θ₁]
  have hθ₂_coord : θ₂ i₀ = Real.pi / 2 := by
    simp [θ₂, hi₀₁.symm]
  have heq : sphereParam n θ₁ = sphereParam n θ₂ := by
    rw [sphereParam_eq_last_of_coord_zero_eq_pi_div_two h1n hθ₁_coord,
      sphereParam_eq_last_of_coord_zero_eq_pi_div_two h1n hθ₂_coord]
  have hθeq := hinj hθ₁_mem hθ₂_mem heq
  have hdiff := congr_arg (fun θ : EuclideanSpace ℝ (Fin n) => θ i₁) hθeq
  simp [θ₁, θ₂, hi₀₁] at hdiff

/-- **Section 3 erratum (signed norm in Lemma 3.1)** (`_23022026_recovery.tex:861-867`): on
`W = (-π, π)^2`, at `θ = (2π/3, 0) ∈ Reg(ν^2|_W)`, `‖μ̃_1(θ)‖ = 1/2 ≠ -1/2 = cos (θ 0)`,
so Lemma 3.1 requires the absolute value `|∏ j < k, cos (θ j)|`. -/
theorem norm_sphereDeriv_ne_prod_cos_on_openCube :
    let θ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 * Real.pi / 3)
    θ ∈ regularSet (openCube 2) (sphereParam 2) ∧
      ‖sphereDeriv 2 1 θ‖ = 1 / 2 ∧
      Real.cos (θ 0) = -(1 / 2) ∧
      ‖sphereDeriv 2 1 θ‖ ≠ ∏ j : Fin 2 with j < 1, Real.cos (θ j) := by
  intro θ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ0 : θ 0 = 2 * Real.pi / 3 := by simp [θ]
  have hθ1 : θ 1 = 0 := by simp [θ]
  have hcos0 : Real.cos (θ 0) = -(1 / 2) := by
    rw [hθ0, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hmem : θ ∈ openCube 2 := by
    intro i
    fin_cases i
    · dsimp
      rw [hθ0]
      exact ⟨by linarith, by linarith⟩
    · dsimp
      rw [hθ1]
      exact ⟨by linarith, by linarith⟩
  have hreg : θ ∈ regularSet (openCube 2) (sphereParam 2) := by
    rw [mem_regularSet_sphereParam_on_iff]
    refine ⟨hmem, fun j hj => ?_⟩
    fin_cases j
    · dsimp
      rw [hcos0]
      norm_num
    · dsimp at hj
      omega
  have hfilt : (Finset.univ.filter (fun j : Fin 2 => j < 1)) = {0} := by
    ext j
    fin_cases j <;> simp
  have hprod : (∏ j : Fin 2 with j < 1, Real.cos (θ j)) = -(1 / 2) := by
    rw [hfilt, Finset.prod_singleton, hcos0]
  have hnorm : ‖sphereDeriv 2 1 θ‖ = 1 / 2 := by
    rw [norm_sphereDeriv, hprod]
    norm_num
  refine ⟨hreg, hnorm, hcos0, ?_⟩
  rw [hnorm, hprod]
  norm_num

/-- The principal spherical coordinate domain `W_0 ⊆ (-π, π)^n` on which `ν^n` is an injective
analytic immersion and `cos (θ j) > 0` for all `j + 1 < n`. -/
def principalDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { θ | (∀ i : Fin n, i.1 + 1 < n → θ i ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) ∧
      (∀ i : Fin n, i.1 + 1 = n → θ i ∈ Set.Ioo (-Real.pi) Real.pi) }

/-- Membership in `principalDomain n`. -/
@[simp]
theorem mem_principalDomain_iff {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    θ ∈ principalDomain n ↔
      (∀ i : Fin n, i.1 + 1 < n → θ i ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) ∧
      (∀ i : Fin n, i.1 + 1 = n → θ i ∈ Set.Ioo (-Real.pi) Real.pi) := by rfl

/-- `principalDomain n` is contained in `openCube n`. -/
theorem principalDomain_subset_openCube (n : ℕ) : principalDomain n ⊆ openCube n := by
  intro θ hθ i
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hlt | heq
  · have hi := hθ.1 i hlt
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · exact hθ.2 i heq

/-- Every point of `principalDomain n` is regular for `sphereParam n`. -/
theorem principalDomain_subset_regularSet (n : ℕ) :
    principalDomain n ⊆ regularSet Set.univ (sphereParam n) := by
  intro θ hθ
  rw [mem_regularSet_sphereParam_iff]
  intro j hj
  have hmem := hθ.1 j hj
  have hpos : 0 < Real.cos (θ j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], hmem.2⟩
  exact hpos.ne'

/-- On `principalDomain n`, `‖μ̃_k(θ)‖ = ∏ j < k, cos (θ j)` holds without absolute value. -/
theorem norm_sphereDeriv_on_principalDomain {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ principalDomain n) (k : Fin n) :
    ‖sphereDeriv n k θ‖ = ∏ j : Fin n with j < k, Real.cos (θ j) := by
  refine norm_sphereDeriv_eq_prod_cos fun j hj => ?_
  have hj_lt : j.1 + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hj) k.2
  have hmem := hθ.1 j hj_lt
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], hmem.2⟩).le

private theorem eq_of_cos_eq_of_sin_eq_of_mem_Ioo {x y : ℝ}
    (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) (hy : y ∈ Set.Ioo (-Real.pi) Real.pi)
    (hcos : Real.cos x = Real.cos y) (hsin : Real.sin x = Real.sin y) : x = y := by
  have hsub : Real.cos (x - y) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have h1 : -(2 * Real.pi) < x - y := by linarith [hx.1, hy.2]
  have h2 : x - y < 2 * Real.pi := by linarith [hx.2, hy.1]
  exact sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt h1 h2).mp hsub)

private theorem sphereParam_zero_pos_of_mem_Ioo {n : ℕ} {α : EuclideanSpace ℝ (Fin n)}
    (hα : ∀ i : Fin n, α i ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < sphereParam n α 0 := by
  rw [sphereParam_apply_zero]
  refine Finset.prod_pos fun i _ => ?_
  have hi := hα i
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hi.1], hi.2⟩

/-- **Sharp repair of Section 3**: `sphereParam n` is injective on `principalDomain n`. -/
theorem sphereParam_injOn_principalDomain :
    ∀ (n : ℕ), Set.InjOn (sphereParam n) (principalDomain n)
  | 0 => fun θ₁ _ θ₂ _ _ => Subsingleton.elim θ₁ θ₂
  | n + 1 => by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    rw [← snoc_initVecCLM_last θ₁, ← snoc_initVecCLM_last θ₂]
    set α₁ := initVecCLM n θ₁
    set α₂ := initVecCLM n θ₂
    set φ₁ := θ₁ (Fin.last n)
    set φ₂ := θ₂ (Fin.last n)
    have hα₁_Ioo : ∀ i : Fin n, α₁ i ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
      fun i => hθ₁.1 i.castSucc (Nat.succ_lt_succ i.2)
    have hα₂_Ioo : ∀ i : Fin n, α₂ i ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
      fun i => hθ₂.1 i.castSucc (Nat.succ_lt_succ i.2)
    have hα₁_mem : α₁ ∈ principalDomain n := by
      refine ⟨fun i _ => hα₁_Ioo i, fun i _ => ?_⟩
      have hpi : 0 < Real.pi := Real.pi_pos
      have hi := hα₁_Ioo i
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hα₂_mem : α₂ ∈ principalDomain n := by
      refine ⟨fun i _ => hα₂_Ioo i, fun i _ => ?_⟩
      have hpi : 0 < Real.pi := Real.pi_pos
      have hi := hα₂_Ioo i
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin (n + 2)) => v 0) heq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin (n + 2)) => v 1) heq
    rw [← snoc_initVecCLM_last θ₁, ← snoc_initVecCLM_last θ₂,
      sphereParam_snoc_zero, sphereParam_snoc_zero] at h0
    rw [← snoc_initVecCLM_last θ₁, ← snoc_initVecCLM_last θ₂,
      sphereParam_snoc_one, sphereParam_snoc_one] at h1
    have hpos₁ : 0 < sphereParam n α₁ 0 := sphereParam_zero_pos_of_mem_Ioo hα₁_Ioo
    have hpos₂ : 0 < sphereParam n α₂ 0 := sphereParam_zero_pos_of_mem_Ioo hα₂_Ioo
    have hsq : (sphereParam n α₁ 0) ^ 2 = (sphereParam n α₂ 0) ^ 2 := by
      calc
        (sphereParam n α₁ 0) ^ 2
          = (sphereParam n α₁ 0) ^ 2 * ((Real.cos φ₁) ^ 2 + (Real.sin φ₁) ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = (sphereParam n α₁ 0 * Real.cos φ₁) ^ 2 + (sphereParam n α₁ 0 * Real.sin φ₁) ^ 2 := by
              ring
        _ = (sphereParam n α₂ 0 * Real.cos φ₂) ^ 2 + (sphereParam n α₂ 0 * Real.sin φ₂) ^ 2 := by
              rw [h0, h1]
        _ = (sphereParam n α₂ 0) ^ 2 * ((Real.cos φ₂) ^ 2 + (Real.sin φ₂) ^ 2) := by ring
        _ = (sphereParam n α₂ 0) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hfirst : sphereParam n α₁ 0 = sphereParam n α₂ 0 := by
      nlinarith
    have hα_sphere : sphereParam n α₁ = sphereParam n α₂ := by
      ext k
      refine Fin.cases hfirst ?_ k
      intro j
      have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin (n + 2)) => v j.succ.succ) heq
      rw [← snoc_initVecCLM_last θ₁, ← snoc_initVecCLM_last θ₂,
        sphereParam_snoc_succ_succ, sphereParam_snoc_succ_succ] at hj
      exact hj
    have hα_eq : α₁ = α₂ := sphereParam_injOn_principalDomain n hα₁_mem hα₂_mem hα_sphere
    have hcos_eq : Real.cos φ₁ = Real.cos φ₂ := by
      rw [← hfirst] at h0
      exact mul_left_cancel₀ hpos₁.ne' h0
    have hsin_eq : Real.sin φ₁ = Real.sin φ₂ := by
      rw [← hfirst] at h1
      exact mul_left_cancel₀ hpos₁.ne' h1
    have hφ₁_mem : φ₁ ∈ Set.Ioo (-Real.pi) Real.pi := hθ₁.2 (Fin.last n) (by simp)
    have hφ₂_mem : φ₂ ∈ Set.Ioo (-Real.pi) Real.pi := hθ₂.2 (Fin.last n) (by simp)
    have hφ_eq : φ₁ = φ₂ := eq_of_cos_eq_of_sin_eq_of_mem_Ioo hφ₁_mem hφ₂_mem hcos_eq hsin_eq
    rw [hα_eq, hφ_eq]

end Section3Errata

end Papers.arxiv_2602_19924

end
end
