module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. N. Berdinsky, "Algebraic Completeness
   of Feynman Premeasures: The Henstock-Kurzweil Path Integral and Operator Wick Calculus in
   Lean 4", arXiv:2610.37346 (v1), https://arxiv.org/abs/2610.37346v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37346.GeneratingFunctional
public import PaperLib.Order.Partition.Pairing

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Operator Wick Calculus and n-Point Correlation Functions of the Free Field

Formalization of Section 8 of Yu. N. Berdinsky, *"Algebraic Completeness of Feynman Premeasures:
The Henstock–Kurzweil Path Integral and Operator Wick Calculus in Lean 4"* (`arXiv:2610.37346v1`).

## Main declarations

- `Papers.arxiv_2610_37346.partialDerivC`, `Papers.arxiv_2610_37346.iterPartialDerivC`,
  `Papers.arxiv_2610_37346.partialDerivC_comm`,
  `Papers.arxiv_2610_37346.iterPartialDerivC_perm`: partial and iterated coordinate derivatives on
  `Fin k → ℝ` and Schwarz permutation symmetry.
- `Papers.arxiv_2610_37346.linearFormCLM`, `Papers.arxiv_2610_37346.holes`,
  `Papers.arxiv_2610_37346.iterPartialDerivC_linear_mul`,
  `Papers.arxiv_2610_37346.partialDerivC_normalizedGeneratingFunctional`: Leibniz rule for a
  linear factor and first partial derivative of `Ẑ(j)`.
- `Papers.arxiv_2610_37346.wickPairingSum`, `Papers.arxiv_2610_37346.freeFieldNPoint`,
  `Papers.arxiv_2610_37346.freeFieldNPoint_odd`,
  `Papers.arxiv_2610_37346.freeField_wick_theorem`,
  `Papers.arxiv_2610_37346.freeField_wick_theorem_pairings`,
  `Papers.arxiv_2610_37346.freeFieldNPoint_two_eq_twoPointHK`,
  `Papers.arxiv_2610_37346.freeFieldNPoint_four`: pairing sums, `n`-point correlation functions,
  vanishing of odd-order correlations, Wick's theorem in recursive and `Finpartition.IsPairing`
  forms, and the four-point correlation formula.

## Source correspondence

`InfiniteHK3F_en.tex` (`arXiv:2610.37346v1`, Section 8):
- `\label{def:npoint}`, `\label{eq:npointdef}`: `partialDerivC`, `iterPartialDerivC`,
  `partialDerivC_comm`, `iterPartialDerivC_perm`, `contDiff_normalizedGeneratingFunctional`,
  `freeFieldNPoint`, `freeFieldNPoint_perm`, `freeFieldNPoint_two_eq_twoPointHK`.
- `\label{def:pairingsum}`: `holes`, `wickPairingSum`.
- `\label{thm:wickodd}`: `wickPairingSum_odd`, `freeFieldNPoint_odd`.
- `\label{lem:firstderiv}`: `quadForm_line`, `partialDerivC_normalizedGeneratingFunctional`.
- `\label{lem:leibniz}`: `iterPartialDerivC_linear_mul`.
- `\label{thm:wick}`, `\label{eq:wickrec}`: `iterPartialDerivC_ngf_cons_zero`,
  `freeField_wick_theorem`, `wickPairingSum_eq_sum_isPairing`, `freeField_wick_theorem_pairings`.
- `\label{cor:fourpoint}`: `freeFieldNPoint_four`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Finset Matrix

namespace Papers.arxiv_2610_37346

section PartialDerivatives

local notation "Cinfty" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {k : ℕ}

/-- Partial derivative of `f : (Fin k → ℝ) → ℂ` in coordinate direction `p`. -/
def partialDerivC (p : Fin k) (f : (Fin k → ℝ) → ℂ) : (Fin k → ℝ) → ℂ :=
  fun x ↦ fderiv ℝ f x (Pi.single p 1)

/-- Definitional unfolding of `partialDerivC`. -/
theorem partialDerivC_def (p : Fin k) (f : (Fin k → ℝ) → ℂ) (x : Fin k → ℝ) :
    partialDerivC p f x = fderiv ℝ f x (Pi.single p 1) :=
  by rfl

/-- Iterated partial derivative along a list of coordinate directions. -/
def iterPartialDerivC : List (Fin k) → ((Fin k → ℝ) → ℂ) → ((Fin k → ℝ) → ℂ)
  | [], f => f
  | p :: ps, f => iterPartialDerivC ps (partialDerivC p f)

@[simp]
theorem iterPartialDerivC_nil (f : (Fin k → ℝ) → ℂ) :
    iterPartialDerivC [] f = f :=
  by rfl

/-- Cons-step recursion equation for `iterPartialDerivC`. -/
theorem iterPartialDerivC_cons (p : Fin k) (ps : List (Fin k)) (f : (Fin k → ℝ) → ℂ) :
    iterPartialDerivC (p :: ps) f = iterPartialDerivC ps (partialDerivC p f) :=
  by rfl

/-- Smoothness preservation under `partialDerivC p`. -/
theorem contDiff_partialDerivC {f : (Fin k → ℝ) → ℂ} (hf : ContDiff ℝ Cinfty f) (p : Fin k) :
    ContDiff ℝ Cinfty (partialDerivC p f) := by
  have h : ContDiff ℝ Cinfty (fun x ↦ fderiv ℝ f x) := hf.fderiv_right (by simp)
  exact h.clm_apply contDiff_const

/-- Additivity of `partialDerivC p` on differentiable maps. -/
theorem partialDerivC_add {f g : (Fin k → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (p : Fin k) :
    partialDerivC p (fun x ↦ f x + g x)
      = fun x ↦ partialDerivC p f x + partialDerivC p g x := by
  funext x
  rw [partialDerivC_def, partialDerivC_def, partialDerivC_def]
  have h : HasFDerivAt (fun y ↦ f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    (hf x).hasFDerivAt.add (hg x).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- Complex scalar homogeneity of `partialDerivC p` on differentiable maps. -/
theorem partialDerivC_const_mul (c : ℂ) {f : (Fin k → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (p : Fin k) :
    partialDerivC p (fun x ↦ c * f x) = fun x ↦ c * partialDerivC p f x := by
  funext x
  rw [partialDerivC_def, partialDerivC_def]
  have h : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x :=
    (hf x).hasFDerivAt.const_mul c
  rw [h.fderiv]
  rfl

/-- Additivity of `iterPartialDerivC ps` on smooth maps. -/
theorem iterPartialDerivC_add (ps : List (Fin k)) {f g : (Fin k → ℝ) → ℂ}
    (hf : ContDiff ℝ Cinfty f) (hg : ContDiff ℝ Cinfty g) :
    iterPartialDerivC ps (fun x ↦ f x + g x)
      = fun x ↦ iterPartialDerivC ps f x + iterPartialDerivC ps g x := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
      rw [iterPartialDerivC_cons,
        partialDerivC_add (hf.differentiable (by simp)) (hg.differentiable (by simp)) p,
        ih (contDiff_partialDerivC hf p) (contDiff_partialDerivC hg p)]
      rfl

/-- Complex scalar homogeneity of `iterPartialDerivC ps` on smooth maps. -/
theorem iterPartialDerivC_const_mul (ps : List (Fin k)) (c : ℂ) {f : (Fin k → ℝ) → ℂ}
    (hf : ContDiff ℝ Cinfty f) :
    iterPartialDerivC ps (fun x ↦ c * f x) = fun x ↦ c * iterPartialDerivC ps f x := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
      rw [iterPartialDerivC_cons,
        partialDerivC_const_mul c (hf.differentiable (by simp)) p,
        ih (contDiff_partialDerivC hf p)]
      rfl

/-- Schwarz symmetry of mixed coordinate partial derivatives for twice continuously differentiable
maps `f : (Fin k → ℝ) → ℂ`. -/
theorem partialDerivC_comm {f : (Fin k → ℝ) → ℂ} (hf : ContDiff ℝ 2 f) (p q : Fin k)
    (x : Fin k → ℝ) :
    partialDerivC p (partialDerivC q f) x = partialDerivC q (partialDerivC p f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hf1 : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ f) := hf.fderiv_right le_rfl
  have hddf : DifferentiableAt ℝ (fderiv ℝ f) x := hf1.differentiable one_ne_zero x
  have hpq : partialDerivC p (partialDerivC q f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single p 1) (Pi.single q 1) := by
    let L : ((Fin k → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single q 1)
    have hcomp : HasFDerivAt (partialDerivC q f) (L.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      L.hasFDerivAt.comp x hddf.hasFDerivAt
    rw [partialDerivC_def, hcomp.fderiv]
    rfl
  have hqp : partialDerivC q (partialDerivC p f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single q 1) (Pi.single p 1) := by
    let L : ((Fin k → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single p 1)
    have hcomp : HasFDerivAt (partialDerivC p f) (L.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      L.hasFDerivAt.comp x hddf.hasFDerivAt
    rw [partialDerivC_def, hcomp.fderiv]
    rfl
  rw [hpq, hqp, hsymm.eq]

/-- Permutation invariance of iterated partial derivatives on smooth maps. -/
theorem iterPartialDerivC_perm {ps qs : List (Fin k)} (h : ps.Perm qs) :
    ∀ {f : (Fin k → ℝ) → ℂ}, ContDiff ℝ Cinfty f →
      iterPartialDerivC ps f = iterPartialDerivC qs f := by
  induction h with
  | nil => intro _ _; rfl
  | cons p _ ih =>
      intro f hf
      rw [iterPartialDerivC_cons, iterPartialDerivC_cons]
      exact ih (contDiff_partialDerivC hf p)
  | swap p q l =>
      intro f hf
      rw [iterPartialDerivC_cons, iterPartialDerivC_cons,
        iterPartialDerivC_cons, iterPartialDerivC_cons]
      have hcomm : partialDerivC q (partialDerivC p f) = partialDerivC p (partialDerivC q f) :=
        funext fun x ↦ partialDerivC_comm (hf.of_le (by simp)) q p x
      rw [hcomm]
  | trans _ _ ih₁ ih₂ =>
      intro f hf
      exact (ih₁ hf).trans (ih₂ hf)

end PartialDerivatives

section LinearLeibnizAndFirstDeriv

local notation "Cinfty" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {k : ℕ}

/-- Complex-valued `ℝ`-linear form `x ↦ ∑ q, w q * x q` as a continuous linear map. -/
def linearFormCLM (w : Fin k → ℂ) : (Fin k → ℝ) →L[ℝ] ℂ :=
  ∑ q, (w q) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj q))

/-- Definitional unfolding of `linearFormCLM`. -/
theorem linearFormCLM_def (w : Fin k → ℂ) :
    linearFormCLM w = ∑ q, (w q) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj q)) :=
  by rfl

/-- Coordinate-sum evaluation formula for `linearFormCLM`. -/
theorem linearFormCLM_apply (w : Fin k → ℂ) (x : Fin k → ℝ) :
    linearFormCLM w x = ∑ q, w q * (x q : ℂ) := by
  simp [linearFormCLM_def, sum_apply, smul_eq_mul]

/-- Evaluation of `linearFormCLM w` on the `p`-th standard basis vector. -/
theorem linearFormCLM_single (w : Fin k → ℂ) (p : Fin k) :
    linearFormCLM w (Pi.single p 1) = w p := by
  rw [linearFormCLM_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · intro h
    exact absurd (Finset.mem_univ p) h

@[simp]
theorem linearFormCLM_zero_pt (w : Fin k → ℂ) : linearFormCLM w 0 = 0 := by
  simp

/-- Smoothness of `linearFormCLM w`. -/
theorem contDiff_linearFormCLM (w : Fin k → ℂ) :
    ContDiff ℝ Cinfty (fun x : Fin k → ℝ ↦ linearFormCLM w x) :=
  (linearFormCLM w).contDiff

/-- Product rule for `partialDerivC p` applied to `x ↦ linearFormCLM w x * f x`. -/
theorem partialDerivC_linear_mul (w : Fin k → ℂ) {f : (Fin k → ℝ) → ℂ}
    (hf : Differentiable ℝ f) (p : Fin k) :
    partialDerivC p (fun y ↦ linearFormCLM w y * f y)
      = fun x ↦ w p * f x + linearFormCLM w x * partialDerivC p f x := by
  funext x
  have h : HasFDerivAt (fun y ↦ linearFormCLM w y * f y)
      (linearFormCLM w x • fderiv ℝ f x + f x • (linearFormCLM w)) x :=
    (linearFormCLM w).hasFDerivAt.mul (hf x).hasFDerivAt
  rw [partialDerivC_def, h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, linearFormCLM_single]
  rw [partialDerivC_def]
  ring

/-- One-hole decompositions of a list: `(a, l') ∈ holes l` records each entry `a` deleted from `l`
together with the remaining list `l'`. -/
def holes {α : Type*} : List α → List (α × List α)
  | [] => []
  | q :: qs => (q, qs) :: (holes qs).map (fun x ↦ (x.1, q :: x.2))

@[simp]
theorem holes_nil {α : Type*} : holes ([] : List α) = [] :=
  by rfl

/-- Cons-step recursion equation for `holes`. -/
theorem holes_cons {α : Type*} (q : α) (qs : List α) :
    holes (q :: qs) = (q, qs) :: (holes qs).map (fun x ↦ (x.1, q :: x.2)) :=
  by rfl

/-- Every residual list in `holes l` has length `l.length - 1`. -/
theorem holes_length_mem {α : Type*} : ∀ (l : List α) (x : α × List α), x ∈ holes l →
    x.2.length + 1 = l.length := by
  intro l
  induction l with
  | nil =>
      intro x hx
      simp at hx
  | cons q qs ih =>
      intro x hx
      rw [holes_cons, List.mem_cons] at hx
      rcases hx with rfl | h
      · simp
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
        have := ih y hy
        simp only [List.length_cons] at this ⊢
        omega

/-- Iterated Leibniz rule for a linear factor:
`∂_P (ℓ · f)(x) = ℓ(x) ∂_P f(x) + ∑_{(q, P') ∈ holes P} w_q ∂_{P'} f(x)`. -/
theorem iterPartialDerivC_linear_mul (w : Fin k → ℂ) :
    ∀ (ps : List (Fin k)) {f : (Fin k → ℝ) → ℂ}, ContDiff ℝ Cinfty f → ∀ x : Fin k → ℝ,
      iterPartialDerivC ps (fun y ↦ linearFormCLM w y * f y) x
        = linearFormCLM w x * iterPartialDerivC ps f x
          + ((holes ps).map (fun z ↦ w z.1 * iterPartialDerivC z.2 f x)).sum := by
  intro ps
  induction ps with
  | nil =>
      intro f hf x
      simp
  | cons p ps ih =>
      intro f hf x
      have hdf : Differentiable ℝ f := hf.differentiable (by simp)
      have hpf : ContDiff ℝ Cinfty (partialDerivC p f) := contDiff_partialDerivC hf p
      rw [iterPartialDerivC_cons, partialDerivC_linear_mul w hdf p,
        iterPartialDerivC_add ps (f := fun x ↦ w p * f x)
          (g := fun x ↦ linearFormCLM w x * partialDerivC p f x)
          (contDiff_const.mul hf) ((contDiff_linearFormCLM w).mul hpf),
        iterPartialDerivC_const_mul ps (w p) hf]
      beta_reduce
      rw [ih hpf x, holes_cons]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        iterPartialDerivC_cons]
      ring

/-- Smoothness of a real quadratic form `x ↦ x ⬝ᵥ B x`. -/
theorem contDiff_quadForm (B : Matrix (Fin k) (Fin k) ℝ) :
    ContDiff ℝ Cinfty (fun x : Fin k → ℝ ↦ (x ⬝ᵥ B.mulVec x : ℝ)) := by
  have h : (fun x : Fin k → ℝ ↦ (x ⬝ᵥ B.mulVec x : ℝ))
      = fun x : Fin k → ℝ ↦ ∑ i, ∑ j, x i * (B i j * x j) := by
    funext x
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [h]
  fun_prop

/-- Smoothness of the normalized generating functional `Ẑ` on `Fin k → ℝ`. -/
theorem contDiff_normalizedGeneratingFunctional (A : Matrix (Fin k) (Fin k) ℝ) :
    ContDiff ℝ Cinfty (normalizedGeneratingFunctional A) := by
  rw [funext (normalizedGeneratingFunctional_def A)]
  have h1 : ContDiff ℝ Cinfty (fun x : Fin k → ℝ ↦
      -(Complex.I / 2) * ((x ⬝ᵥ A⁻¹.mulVec x : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_quadForm A⁻¹))
  exact ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp h1

/-- Line-derivative representation of `partialDerivC p f x`. -/
theorem partialDerivC_eq_lineDeriv {f : (Fin k → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (p : Fin k) (x : Fin k → ℝ) :
    partialDerivC p f x = deriv (fun t : ℝ ↦ f (x + t • (Pi.single p 1 : Fin k → ℝ))) 0 := by
  set v : Fin k → ℝ := Pi.single p 1
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using (hf x).hasFDerivAt
  have h := (hx.comp_hasDerivAt 0 hγ).deriv
  rw [partialDerivC_def, ← h]
  rfl

/-- Expansion of a symmetric quadratic form along a coordinate line `t ↦ x + t e_p`. -/
theorem quadForm_line (B : Matrix (Fin k) (Fin k) ℝ) (hB : Bᵀ = B) (p : Fin k)
    (x : Fin k → ℝ) (t : ℝ) :
    (x + t • (Pi.single p 1 : Fin k → ℝ)) ⬝ᵥ B.mulVec (x + t • (Pi.single p 1 : Fin k → ℝ))
      = x ⬝ᵥ B.mulVec x + 2 * t * B.mulVec x p + t ^ 2 * B p p := by
  have hcol : ∀ i, (B.mulVec (Pi.single p 1 : Fin k → ℝ)) i = B i p := by
    intro i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsingle : ∀ v : Fin k → ℝ, (Pi.single p 1 : Fin k → ℝ) ⬝ᵥ v = v p := by
    intro v
    simp [dotProduct, Pi.single_apply]
  have hxe : x ⬝ᵥ B.mulVec (Pi.single p 1 : Fin k → ℝ) = B.mulVec x p := by
    have hBx : B.mulVec x p = ∑ i, B p i * x i := rfl
    rw [dotProduct, hBx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBi : B i p = B p i := by
      have := congrFun (congrFun hB p) i
      simpa [Matrix.transpose_apply] using this
    rw [hcol i, hBi]
    ring
  have hex : (Pi.single p 1 : Fin k → ℝ) ⬝ᵥ B.mulVec x = B.mulVec x p := hsingle _
  have hee : (Pi.single p 1 : Fin k → ℝ) ⬝ᵥ B.mulVec (Pi.single p 1 : Fin k → ℝ) = B p p := by
    rw [hsingle, hcol]
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    hxe, hex, hee]
  simp only [smul_eq_mul]
  ring

/-- First partial derivative of the normalized generating functional:
`∂_p Ẑ(j) = -i (A⁻¹ j)_p Ẑ(j)` for symmetric positive-definite `A`. -/
theorem partialDerivC_normalizedGeneratingFunctional (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.PosDef) (p : Fin k) :
    partialDerivC p (normalizedGeneratingFunctional A)
      = fun x ↦ linearFormCLM (fun q ↦ -Complex.I * ((A⁻¹ p q : ℝ) : ℂ)) x
          * normalizedGeneratingFunctional A x := by
  have hsym : (A⁻¹)ᵀ = A⁻¹ := transpose_eq_of_posDef A⁻¹ hA.inv
  have hdiff : Differentiable ℝ (normalizedGeneratingFunctional A) :=
    (contDiff_normalizedGeneratingFunctional A).differentiable (by simp)
  funext x
  rw [partialDerivC_eq_lineDeriv hdiff p x]
  set Q : ℝ := x ⬝ᵥ A⁻¹.mulVec x with hQ
  set r : ℝ := A⁻¹.mulVec x p with hr
  set s : ℝ := A⁻¹ p p with hs
  set c : ℂ := -(Complex.I / 2) with hc
  have hline : (fun t : ℝ ↦ normalizedGeneratingFunctional A
        (x + t • (Pi.single p 1 : Fin k → ℝ)))
      = fun t : ℝ ↦ Complex.exp (c * ((Q : ℂ) + 2 * (r : ℂ) * (t : ℂ)
          + (s : ℂ) * (t : ℂ) ^ 2)) := by
    funext t
    rw [normalizedGeneratingFunctional_def, quadForm_line A⁻¹ hsym p x t, ← hQ, ← hr, ← hs, ← hc]
    push_cast
    ring_nf
  rw [hline]
  have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
  have ha : HasDerivAt (fun t : ℝ ↦ (Q : ℂ) + 2 * (r : ℂ) * (t : ℂ)) (2 * (r : ℂ)) 0 := by
    simpa using (hof.const_mul (2 * (r : ℂ))).const_add (Q : ℂ)
  have hb : HasDerivAt (fun t : ℝ ↦ (s : ℂ) * (t : ℂ) ^ 2) 0 0 := by
    simpa using (hof.pow 2).const_mul (s : ℂ)
  have h1 := ha.add hb
  rw [Pi.add_def, add_zero] at h1
  have hcexp := (h1.const_mul c).cexp
  rw [hcexp.deriv]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_pow, Ne, OfNat.ofNat_ne_zero,
    not_false_eq_true]
  rw [normalizedGeneratingFunctional_def, linearFormCLM_apply, ← hQ, hc]
  have hlin : ∑ q, -Complex.I * ((A⁻¹ p q : ℝ) : ℂ) * ((x q : ℝ) : ℂ)
      = -Complex.I * (r : ℂ) := by
    have hrsum : r = ∑ q, A⁻¹ p q * x q := rfl
    rw [hrsum]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hlin]
  ring

end LinearLeibnizAndFirstDeriv

section WickTheorem

variable {k : ℕ}

/-- Recursive pairing sum `W_B(P)` over all perfect matchings of `P` with pair weight `B`. -/
def wickPairingSum (B : Fin k → Fin k → ℂ) : List (Fin k) → ℂ
  | [] => 1
  | p :: ps => ((holes ps).attach.map (fun x ↦ B p x.1.1 * wickPairingSum B x.1.2)).sum
termination_by l => l.length
decreasing_by
  have h := holes_length_mem ps x.1 x.2
  simp only [List.length_cons]
  omega

@[simp]
theorem wickPairingSum_nil (B : Fin k → Fin k → ℂ) : wickPairingSum B [] = 1 := by
  rw [wickPairingSum]

/-- Cons-step recursion equation for `wickPairingSum`. -/
theorem wickPairingSum_cons (B : Fin k → Fin k → ℂ) (p : Fin k) (ps : List (Fin k)) :
    wickPairingSum B (p :: ps)
      = ((holes ps).map (fun x ↦ B p x.1 * wickPairingSum B x.2)).sum := by
  rw [wickPairingSum]
  congr 1
  rw [show (fun x : {y // y ∈ holes ps} ↦ B p x.1.1 * wickPairingSum B x.1.2)
      = (fun x : Fin k × List (Fin k) ↦ B p x.1 * wickPairingSum B x.2) ∘ Subtype.val from rfl,
    ← List.map_map, List.attach_map_subtype_val]

private theorem wickPairingSum_odd_aux (B : Fin k → Fin k → ℂ) :
    ∀ (n : ℕ) (ps : List (Fin k)), ps.length ≤ n → Odd ps.length → wickPairingSum B ps = 0 := by
  intro n
  induction n with
  | zero =>
      intro ps hlen hodd
      have : ps.length = 0 := Nat.le_zero.1 hlen
      rw [this] at hodd
      exact absurd hodd (by decide)
  | succ n ih =>
      intro ps hlen hodd
      match ps with
      | [] => exact absurd hodd (by simp)
      | p :: qs =>
          rw [wickPairingSum_cons]
          refine List.sum_eq_zero ?_
          intro z hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
          have hylen := holes_length_mem qs y hy
          have hq : y.2.length ≤ n := by
            simp only [List.length_cons] at hlen
            omega
          have hpar : qs.length % 2 = 0 := by
            simp only [List.length_cons, Nat.odd_iff] at hodd
            omega
          have hodd' : Odd y.2.length := by
            rw [Nat.odd_iff]
            omega
          rw [ih y.2 hq hodd', mul_zero]

/-- Vanishing of `wickPairingSum B ps` for every list `ps` of odd length. -/
theorem wickPairingSum_odd (B : Fin k → Fin k → ℂ) (ps : List (Fin k)) (h : Odd ps.length) :
    wickPairingSum B ps = 0 :=
  wickPairingSum_odd_aux B ps.length ps le_rfl h

/-- `n`-point correlation function `⟨y_{p_1} ⋯ y_{p_n}⟩` of the free field, defined as `(-i)^n`
times the iterated mixed partial derivative of `Ẑ` along `ps` at zero source. -/
def freeFieldNPoint (A : Matrix (Fin k) (Fin k) ℝ) (ps : List (Fin k)) : ℂ :=
  (-Complex.I) ^ ps.length * iterPartialDerivC ps (normalizedGeneratingFunctional A) 0

/-- Definitional unfolding of `freeFieldNPoint`. -/
theorem freeFieldNPoint_def (A : Matrix (Fin k) (Fin k) ℝ) (ps : List (Fin k)) :
    freeFieldNPoint A ps =
      (-Complex.I) ^ ps.length * iterPartialDerivC ps (normalizedGeneratingFunctional A) 0 :=
  by rfl

/-- Permutation invariance of the `n`-point correlation function. -/
theorem freeFieldNPoint_perm (A : Matrix (Fin k) (Fin k) ℝ) {ps qs : List (Fin k)}
    (h : ps.Perm qs) :
    freeFieldNPoint A ps = freeFieldNPoint A qs := by
  rw [freeFieldNPoint_def, freeFieldNPoint_def, h.length_eq,
    iterPartialDerivC_perm h (contDiff_normalizedGeneratingFunctional A)]

/-- Wick recursion for iterated derivatives of `Ẑ` at zero source. -/
theorem iterPartialDerivC_ngf_cons_zero (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef)
    (p : Fin k) (ps : List (Fin k)) :
    iterPartialDerivC (p :: ps) (normalizedGeneratingFunctional A) 0
      = ((holes ps).map (fun z ↦ -Complex.I * ((A⁻¹ p z.1 : ℝ) : ℂ)
          * iterPartialDerivC z.2 (normalizedGeneratingFunctional A) 0)).sum := by
  rw [iterPartialDerivC_cons, partialDerivC_normalizedGeneratingFunctional A hA p,
    iterPartialDerivC_linear_mul _ ps (contDiff_normalizedGeneratingFunctional A) 0]
  simp

@[simp]
theorem normalizedGeneratingFunctional_zero_pt (A : Matrix (Fin k) (Fin k) ℝ) :
    normalizedGeneratingFunctional A 0 = 1 := by
  simp [normalizedGeneratingFunctional_def]

private theorem freeField_wick_theorem_aux (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) :
    ∀ (n : ℕ) (ps : List (Fin k)), ps.length ≤ n →
      freeFieldNPoint A ps
        = wickPairingSum (fun p q ↦ Complex.I * ((A⁻¹ p q : ℝ) : ℂ)) ps := by
  intro n
  induction n with
  | zero =>
      intro ps hlen
      have : ps = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)
      subst this
      simp [freeFieldNPoint_def]
  | succ n ih =>
      intro ps hlen
      match ps with
      | [] => simp [freeFieldNPoint_def]
      | p :: qs =>
          rw [freeFieldNPoint_def, iterPartialDerivC_ngf_cons_zero A hA p qs,
            wickPairingSum_cons, ← List.sum_map_mul_left]
          refine congrArg List.sum (List.map_congr_left ?_)
          intro z hz
          have hzlen := holes_length_mem qs z hz
          have hq : z.2.length ≤ n := by
            simp only [List.length_cons] at hlen
            omega
          rw [← ih z.2 hq, freeFieldNPoint_def]
          have hlen2 : (p :: qs).length = z.2.length + 2 := by
            simp only [List.length_cons]
            omega
          rw [hlen2, pow_add]
          have hI2 : (-Complex.I) ^ 2 = -1 := by
            rw [neg_pow]
            simp [Complex.I_sq]
          rw [hI2]
          set X : ℂ := (-Complex.I) ^ z.2.length
          ring

/-- Wick's theorem in recursive pairing-sum form: `⟨y_{p_1} ⋯ y_{p_n}⟩ = W_B(ps)` with propagator
weight `B_{pq} = i (A⁻¹)_{pq}`. -/
theorem freeField_wick_theorem (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef)
    (ps : List (Fin k)) :
    freeFieldNPoint A ps = wickPairingSum (fun p q ↦ Complex.I * ((A⁻¹ p q : ℝ) : ℂ)) ps :=
  freeField_wick_theorem_aux A hA ps.length ps le_rfl

/-- All odd-order correlation functions of a symmetric positive-definite free field vanish. -/
theorem freeFieldNPoint_odd (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef)
    (ps : List (Fin k)) (h : Odd ps.length) : freeFieldNPoint A ps = 0 := by
  rw [freeField_wick_theorem A hA ps, wickPairingSum_odd _ ps h]

/-- Two-point correlation function `⟨y_p y_q⟩ = i (A⁻¹)_{pq}` as a special case of
`freeFieldNPoint`. -/
theorem freeFieldNPoint_two (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) (p q : Fin k) :
    freeFieldNPoint A [p, q] = Complex.I * ((A⁻¹ p q : ℝ) : ℂ) := by
  rw [freeField_wick_theorem A hA, wickPairingSum_cons]
  simp [holes_cons]

/-- Agreement between `freeFieldNPoint A [p, q]` and the polarized directional-derivative
definition `freeFieldTwoPointHK A p q`. -/
theorem freeFieldNPoint_two_eq_twoPointHK (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef)
    (p q : Fin k) : freeFieldNPoint A [p, q] = freeFieldTwoPointHK A p q := by
  rw [freeFieldNPoint_two A hA p q, freeField_two_point_HK A hA p q, freeFieldTwoPoint_eq_inv]

/-- Closed-form real-time four-point correlation function:
`⟨y_p y_q y_r y_t⟩ = -[(A⁻¹)_{pq}(A⁻¹)_{rt} + (A⁻¹)_{pr}(A⁻¹)_{qt} + (A⁻¹)_{pt}(A⁻¹)_{qr}]`. -/
theorem freeFieldNPoint_four (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef)
    (p q r t : Fin k) :
    freeFieldNPoint A [p, q, r, t]
      = -(((A⁻¹ p q * A⁻¹ r t + A⁻¹ p r * A⁻¹ q t + A⁻¹ p t * A⁻¹ q r : ℝ)) : ℂ) := by
  rw [freeField_wick_theorem A hA]
  rw [wickPairingSum_cons, holes_cons, holes_cons, holes_cons]
  simp only [holes_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    wickPairingSum_cons, holes_cons, holes_nil, List.map_nil, List.map_cons, List.sum_cons,
    List.sum_nil, wickPairingSum_nil]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end WickTheorem

section ExplicitPairingProductForm

variable {n k : ℕ}

/-- Weight of a pair block `b ⊆ Fin n` under a symmetric weight `B` and index map
`f : Fin n → Fin k`, evaluating to `B (f u) (f v)` on any two-element block `{u, v}`. -/
def pairWeight (B : Fin k → Fin k → ℂ) (f : Fin n → Fin k) (b : Finset (Fin n)) : ℂ :=
  if hb : b.Nonempty then B (f (b.min' hb)) (f (b.max' hb)) else 1

/-- Definitional unfolding of `pairWeight`. -/
theorem pairWeight_def (B : Fin k → Fin k → ℂ) (f : Fin n → Fin k) (b : Finset (Fin n)) :
    pairWeight B f b = if hb : b.Nonempty then B (f (b.min' hb)) (f (b.max' hb)) else 1 :=
  by rfl

/-- Evaluation of `pairWeight B f` on a distinct unordered pair `{x, y}` when `B` is symmetric. -/
theorem pairWeight_pair {B : Fin k → Fin k → ℂ} (hB : ∀ p q, B p q = B q p)
    (f : Fin n → Fin k) {x y : Fin n} (hxy : x ≠ y) :
    pairWeight B f {x, y} = B (f x) (f y) := by
  have hne : ({x, y} : Finset (Fin n)).Nonempty := Finset.insert_nonempty x {y}
  rw [pairWeight_def, dite_eq_left hne]
  have hmin : ({x, y} : Finset (Fin n)).min' hne = min x y := by
    apply le_antisymm
    · exact le_min (Finset.min'_le _ _ (Finset.mem_insert_self x {y}))
        (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    · refine Finset.le_min' _ _ _ fun z hz ↦ ?_
      rcases Finset.mem_insert.1 hz with hzx | hzy
      · rw [hzx]
        exact min_le_left x y
      · rw [Finset.mem_singleton.1 hzy]
        exact min_le_right x y
  have hmax : ({x, y} : Finset (Fin n)).max' hne = max x y := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun z hz ↦ ?_
      rcases Finset.mem_insert.1 hz with hzx | hzy
      · rw [hzx]
        exact le_max_left x y
      · rw [Finset.mem_singleton.1 hzy]
        exact le_max_right x y
    · exact max_le (Finset.le_max' _ _ (Finset.mem_insert_self x {y}))
        (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
  rw [hmin, hmax]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
  · exact absurd rfl hxy
  · rw [min_eq_right hgt.le, max_eq_left hgt.le, hB]

private theorem holes_map {α β : Type*} (g : α → β) :
    ∀ (l : List α), holes (l.map g) = (holes l).map (fun z ↦ (g z.1, z.2.map g))
  | [] => rfl
  | a :: t => by
      simp only [List.map_cons, holes_cons, List.map_map, Function.comp_def, holes_map g t]

private theorem sum_holes_map_of_nodup {α : Type*} [DecidableEq α] :
    ∀ (h : α → List α → ℂ) (l : List α), l.Nodup →
      ((holes l).map (fun z ↦ h z.1 z.2)).sum = (l.map (fun y ↦ h y (l.erase y))).sum
  | _, [], _ => rfl
  | h, a :: t, hnodup => by
      obtain ⟨hat, htnodup⟩ := List.nodup_cons.1 hnodup
      rw [holes_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.erase_cons_head]
      congr 1
      rw [List.map_map]
      have hcongr : List.map ((fun z ↦ h z.1 z.2) ∘ fun x ↦ (x.1, a :: x.2)) (holes t) =
          List.map (fun z ↦ h z.1 (a :: z.2)) (holes t) := rfl
      rw [hcongr, sum_holes_map_of_nodup (fun y l' ↦ h y (a :: l')) t htnodup]
      refine congrArg List.sum (List.map_congr_left fun y hy ↦ ?_)
      have hay : a ≠ y := fun hya ↦ hat (hya ▸ hy)
      rw [List.erase_cons_tail (mt beq_iff_eq.1 hay)]

private theorem nodup_toFinset_erase {α : Type*} [DecidableEq α] :
    ∀ {l : List α} (y : α), l.Nodup → (l.erase y).toFinset = l.toFinset.erase y
  | [], _, _ => rfl
  | a :: t, y, hl => by
      obtain ⟨hat, ht⟩ := List.nodup_cons.1 hl
      rcases eq_or_ne a y with rfl | hay
      · rw [List.erase_cons_head, List.toFinset_cons, Finset.erase_insert
          (List.mem_toFinset.not.2 hat)]
      · rw [List.erase_cons_tail (mt beq_iff_eq.1 hay), List.toFinset_cons, List.toFinset_cons,
          nodup_toFinset_erase y ht, Finset.erase_insert_of_ne hay]

private theorem sum_filter_isPairing_empty {α : Type*} [DecidableEq α] (g : Finset α → ℂ) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing),
        ∏ b ∈ P.parts, g b) = 1 := by
  have huniq : (Finset.univ.filter fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing) =
      {Finpartition.empty (Finset α)} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hP : P = Finpartition.empty (Finset α) := by
      ext B'
      simp [Finpartition.parts_eq_empty_iff.mpr rfl]
    subst hP
    simp [Finpartition.isPairing_iff]
  rw [huniq, Finset.sum_singleton]
  simp

private theorem wickPairingSum_nodup_aux {B : Fin k → Fin k → ℂ} (hB : ∀ p q, B p q = B q p)
    (f : Fin n → Fin k) :
    ∀ (m : ℕ) (l : List (Fin n)), l.length ≤ m → l.Nodup →
      wickPairingSum B (l.map f) =
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition l.toFinset ↦ P.IsPairing),
          ∏ b ∈ P.parts, pairWeight B f b
  | _, [], _, _ => by
      rw [List.map_nil, wickPairingSum_nil]
      exact (sum_filter_isPairing_empty (pairWeight B f)).symm
  | 0, x :: t, hlen, _ => by
      simp at hlen
  | m + 1, x :: t, hlen, hnodup => by
      obtain ⟨hxt, htnodup⟩ := List.nodup_cons.1 hnodup
      have hx : x ∈ (x :: t).toFinset := List.mem_toFinset.2 List.mem_cons_self
      have herase : (x :: t).toFinset.erase x = t.toFinset := by
        rw [List.toFinset_cons, Finset.erase_insert (List.mem_toFinset.not.2 hxt)]
      rw [List.map_cons, wickPairingSum_cons, holes_map, List.map_map]
      have hcongr : List.map ((fun z ↦ B (f x) z.1 * wickPairingSum B z.2) ∘
            fun z ↦ (f z.1, List.map f z.2)) (holes t) =
          List.map (fun z ↦ B (f x) (f z.1) * wickPairingSum B (z.2.map f)) (holes t) := rfl
      rw [hcongr, sum_holes_map_of_nodup
        (fun y l' ↦ B (f x) (f y) * wickPairingSum B (l'.map f)) t htnodup]
      have hmap : List.map (fun y ↦ B (f x) (f y) *
            wickPairingSum B ((t.erase y).map f)) t =
          List.map (fun y ↦ pairWeight B f {x, y} *
            ∑ Q ∈ Finset.univ.filter
              (fun Q : Finpartition (((x :: t).toFinset.erase x).erase y) ↦ Q.IsPairing),
              ∏ b ∈ Q.parts, pairWeight B f b) t := by
        refine List.map_congr_left fun y hy ↦ ?_
        have hxy : x ≠ y := fun h ↦ hxt (h ▸ hy)
        have hty : (t.erase y).length ≤ m := by
          rw [List.length_erase_of_mem hy]
          simp only [List.length_cons] at hlen
          omega
        have htoFin : (t.erase y).toFinset = ((x :: t).toFinset.erase x).erase y := by
          rw [nodup_toFinset_erase y htnodup, herase]
        rw [pairWeight_pair hB f hxy,
          wickPairingSum_nodup_aux hB f m (t.erase y) hty (htnodup.erase y)]
        rw [htoFin]
      rw [hmap, ← List.sum_toFinset _ htnodup, ← herase]
      exact (Finpartition.sum_filter_isPairing_eq_sum_erase hx (pairWeight B f)).symm

/-- Equivalence between the recursive pairing sum `wickPairingSum B (List.ofFn f)` and the
explicit sum over pair partitions `Finpartition.IsPairing` of `Fin n`. -/
theorem wickPairingSum_eq_sum_isPairing {B : Fin k → Fin k → ℂ} (hB : ∀ p q, B p q = B q p)
    (f : Fin n → Fin k) :
    wickPairingSum B (List.ofFn f) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.IsPairing),
        ∏ b ∈ P.parts, pairWeight B f b := by
  have h := wickPairingSum_nodup_aux hB f n (List.finRange n) (by simp) (List.nodup_finRange n)
  rwa [← List.ofFn_eq_map, List.toFinset_finRange] at h

/-- Wick's theorem in explicit pairing-product form: for `2m` modes indexed by
`f : Fin (2 * m) → Fin k`, `⟨y_{f(0)} ⋯ y_{f(2m-1)}⟩` equals the sum over all perfect matchings
`Finpartition.IsPairing` of products of two-point correlations, i.e., `i^m` times the sum over
pairings of products of inverse matrix entries `(A⁻¹)_{p_i p_j}`. -/
theorem freeField_wick_theorem_pairings {m k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef)
    (f : Fin (2 * m) → Fin k) :
    freeFieldNPoint A (List.ofFn f) =
      (∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin (2 * m))) ↦ P.IsPairing),
        ∏ b ∈ P.parts, pairWeight (fun p q ↦ freeFieldTwoPointHK A p q) f b) ∧
      (∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin (2 * m))) ↦ P.IsPairing),
        ∏ b ∈ P.parts, pairWeight (fun p q ↦ freeFieldTwoPointHK A p q) f b) =
      Complex.I ^ m *
        ∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin (2 * m))) ↦ P.IsPairing),
          ∏ b ∈ P.parts, pairWeight (fun p q ↦ ((A⁻¹ p q : ℝ) : ℂ)) f b := by
  have hsymInv : ∀ p q : Fin k, A⁻¹ p q = A⁻¹ q p := fun p q ↦ by
    simpa using hA.inv.isHermitian.apply q p
  have hsymB : ∀ p q : Fin k,
      Complex.I * ((A⁻¹ p q : ℝ) : ℂ) = Complex.I * ((A⁻¹ q p : ℝ) : ℂ) := fun p q ↦ by
    rw [hsymInv p q]
  have h2pt : ∀ p q : Fin k, freeFieldTwoPointHK A p q = Complex.I * ((A⁻¹ p q : ℝ) : ℂ) :=
    fun p q ↦ by rw [freeField_two_point_HK A hA p q, freeFieldTwoPoint_eq_inv]
  have h1 : freeFieldNPoint A (List.ofFn f) =
      ∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin (2 * m))) ↦ P.IsPairing),
        ∏ b ∈ P.parts, pairWeight (fun p q ↦ freeFieldTwoPointHK A p q) f b := by
    rw [freeField_wick_theorem A hA, wickPairingSum_eq_sum_isPairing hsymB f]
    exact Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun b _ ↦ by
      simp only [pairWeight_def, h2pt]
  refine ⟨h1, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hPis : P.IsPairing := (Finset.mem_filter.1 hP).2
  have hparts : #P.parts = m := by
    have hsum : ∑ b ∈ P.parts, #b = #(Finset.univ : Finset (Fin (2 * m))) := P.sum_card_parts
    have h2 : ∑ b ∈ P.parts, #b = ∑ _b ∈ P.parts, 2 :=
      Finset.sum_congr rfl fun b hb ↦ Finpartition.isPairing_iff.mp hPis b hb
    rw [h2, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hprod : ∏ b ∈ P.parts, pairWeight (fun p q ↦ freeFieldTwoPointHK A p q) f b =
      ∏ b ∈ P.parts, (Complex.I * pairWeight (fun p q ↦ ((A⁻¹ p q : ℝ) : ℂ)) f b) := by
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hbne : b.Nonempty :=
      Finset.card_pos.1 (by rw [Finpartition.isPairing_iff.mp hPis b hb]; omega)
    rw [pairWeight_def, dite_eq_left hbne, pairWeight_def, dite_eq_left hbne, h2pt]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, hparts]

end ExplicitPairingProductForm

end Papers.arxiv_2610_37346
