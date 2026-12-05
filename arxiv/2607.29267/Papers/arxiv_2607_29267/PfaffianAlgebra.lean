/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lotz, Abhiram Natarajan,
   "Khovanskii's Bezout-type Theorem for Pfaffian Functions: A Self-Contained Proof, and
   Applications", arXiv:2607.29267, https://arxiv.org/abs/2607.29267. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2607_29267.Defs

import PaperLib.Analysis.SpecialFunctions.ComplexArctan
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Examples, Algebraic Closure, and Composition of Pfaffian Functions

This module formalizes Example 2.5 (polynomials, `exp`, `tanh`, logistic sigmoid, `arctan`,
monomials, and fewnomials), Lemma 2.6 and Remark 2.7 (closure under addition, multiplication,
partial differentiation, shared-chain operations, and linear combinations), and Lemma 2.8
(closure under composition, affine coordinate invariance, and the `α = 1, β = 0` boundary
counterexample) of `arXiv:2607.29267` under standard Lean axioms.
-/

public section

open Set Function MvPolynomial

namespace Papers.arxiv_2607_29267

/-! ### Internal Helpers -/

private theorem totalDegree_C_mul_le {σ : Type*} (a : ℝ) (P : MvPolynomial σ ℝ) :
    (C a * P).totalDegree ≤ P.totalDegree :=
  (MvPolynomial.totalDegree_mul (C a) P).trans (by simp)

private theorem eval_aeval_eq {σ τ : Type*} (x : τ → ℝ)
    (g : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.eval x (aeval g P) =
      MvPolynomial.eval (fun v ↦ MvPolynomial.eval x (g v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

private theorem partialDeriv_comp {n m : ℕ} {f : (Fin m → ℝ) → ℝ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (g x))
    (hg : ∀ r : Fin m, DifferentiableAt ℝ (fun z ↦ g z r) x) (j : Fin n) :
    partialDeriv (f ∘ g) j x =
      ∑ r : Fin m, partialDeriv f r (g x) * partialDeriv (fun z ↦ g z r) j x := by
  have hcomp := hf.hasFDerivAt.comp x (differentiableAt_pi.mpr hg).hasFDerivAt
  rw [partialDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_dotProduct_gradientVec]
  simp only [dotProduct, gradientVec_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [fderiv_eq_jacobianMatrix hg]
  change ((jacobianMatrix g x).mulVec (Pi.single j 1)) r = _
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem partialDeriv_fin1 {f : ℝ → ℝ} {f' : ℝ} {x : Fin 1 → ℝ}
    (hf : HasDerivAt f f' (x 0)) :
    partialDeriv (fun z : Fin 1 → ℝ ↦ f (z 0)) 0 x = f' := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hcomp := hf.hasFDerivAt.comp x p0.hasFDerivAt
  have hfun : (fun z : Fin 1 → ℝ ↦ f (z 0)) = f ∘ p0 := rfl
  rw [partialDeriv_def, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  simp [p0]

private theorem analyticOnNhd_fin1_comp {f : ℝ → ℝ} (hf : ∀ t : ℝ, AnalyticAt ℝ f t) :
    AnalyticOnNhd ℝ (fun x : Fin 1 → ℝ ↦ f (x 0)) Set.univ := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hfun : (fun x : Fin 1 → ℝ ↦ f (x 0)) = f ∘ p0 := rfl
  rw [hfun]
  intro x _
  exact (hf (p0 x)).comp (p0.analyticAt x)

private theorem analyticAt_real_arctan (t : ℝ) : AnalyticAt ℝ Real.arctan t := by
  have hC : AnalyticOnNhd ℂ Complex.arctan Complex.arctanSlitPlane :=
    Complex.differentiableOn_arctan_arctanSlitPlane.analyticOnNhd Complex.isOpen_arctanSlitPlane
  have h1 : AnalyticAt ℝ Complex.arctan (t : ℂ) :=
    (hC (t : ℂ) (Complex.ofReal_mem_arctanSlitPlane t)).restrictScalars
  have h2 : AnalyticAt ℝ (fun u : ℝ ↦ (Complex.arctan (u : ℂ)).re) t :=
    (Complex.reCLM.analyticAt _).comp (h1.comp (Complex.ofRealCLM.analyticAt t))
  refine h2.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [← Complex.ofReal_arctan, Complex.ofReal_re]

private theorem analyticAt_finset_prod {ι : Type*} {n : ℕ} (I : Finset ι)
    (F : ι → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hF : ∀ i ∈ I, AnalyticAt ℝ (F i) x) :
    AnalyticAt ℝ (fun z : Fin n → ℝ ↦ ∏ i ∈ I, F i z) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using (analyticAt_const (𝕜 := ℝ) (v := (1 : ℝ)) (x := x))
  | insert a s ha ih =>
    have hfun : (fun z : Fin n → ℝ ↦ ∏ i ∈ insert a s, F i z) =
        fun z ↦ F a z * ∏ i ∈ s, F i z := funext fun z ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem differentiableAt_finset_prod {ι : Type*} {n : ℕ} (I : Finset ι)
    (F : ι → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hF : ∀ i ∈ I, DifferentiableAt ℝ (F i) x) :
    DifferentiableAt ℝ (fun z : Fin n → ℝ ↦ ∏ i ∈ I, F i z) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun z : Fin n → ℝ ↦ ∏ i ∈ insert a s, F i z) =
        fun z ↦ F a z * ∏ i ∈ s, F i z := funext fun z ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem isOpen_nonzero_coords (n : ℕ) :
    IsOpen {x : Fin n → ℝ | ∀ j : Fin n, x j ≠ 0} := by
  have hset : {x : Fin n → ℝ | ∀ j : Fin n, x j ≠ 0} =
      ⋂ j : Fin n, {x : Fin n → ℝ | x j ≠ 0} := by
    ext x
    simp
  rw [hset]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_ne.preimage (continuous_apply j)

/-! ### Chain Constructors -/

/-- The empty Pfaffian chain of order `0` and chain-degree `α > 0` on an open set `U ⊆ ℝⁿ`. -/
noncomputable def PfaffianChain.empty {n α : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hα : 0 < α) : PfaffianChain U α 0 where
  isOpen := hU
  alpha_pos := hα
  q := Fin.elim0
  analytic := fun i ↦ Fin.elim0 i
  chainPoly := fun i ↦ Fin.elim0 i
  chainPoly_deg := fun i ↦ Fin.elim0 i
  pderiv_eq := fun i ↦ Fin.elim0 i

/-- Concatenate two Pfaffian chains `c₁` (format `(α, s)`) and `c₂` (format `(α', s')`) on `U`
into a single Pfaffian chain of format `(max α α', s + s')`. -/
noncomputable def PfaffianChain.append {n α α' s s' : ℕ} {U : Set (Fin n → ℝ)}
    (c₁ : PfaffianChain U α s) (c₂ : PfaffianChain U α' s') :
    PfaffianChain U (max α α') (s + s') where
  isOpen := c₁.isOpen
  alpha_pos := lt_of_lt_of_le c₁.alpha_pos (le_max_left α α')
  q := fun i ↦
    if h : i.1 < s then c₁.q ⟨i.1, h⟩ else c₂.q ⟨i.1 - s, by omega⟩
  analytic := fun i ↦ by
    split_ifs with h
    · exact c₁.analytic ⟨i.1, h⟩
    · exact c₂.analytic ⟨i.1 - s, by omega⟩
  chainPoly := fun i j ↦
    if h : i.1 < s then
      c₁.chainPoly ⟨i.1, h⟩ j
    else
      rename (Sum.map id fun l : Fin ((i.1 - s) + 1) ↦ (⟨s + l.1, by omega⟩ : Fin (i.1 + 1)))
        (c₂.chainPoly ⟨i.1 - s, by omega⟩ j)
  chainPoly_deg := fun i j ↦ by
    split_ifs with h
    · exact (c₁.chainPoly_deg ⟨i.1, h⟩ j).trans (le_max_left α α')
    · exact (MvPolynomial.totalDegree_rename_le _ _).trans
        ((c₂.chainPoly_deg ⟨i.1 - s, by omega⟩ j).trans (le_max_right α α'))
  pderiv_eq := fun i j x hx ↦ by
    split_ifs with h
    · rw [c₁.pderiv_eq ⟨i.1, h⟩ j x hx]
      simp only [evalPrefixChain_apply]
      congr 2
      funext v
      cases v with
      | inl r => rfl
      | inr l =>
        have hl : l.1 < s := by omega
        simp [hl]
    · rw [c₂.pderiv_eq ⟨i.1 - s, by omega⟩ j x hx]
      simp only [evalPrefixChain_apply, MvPolynomial.eval_rename]
      congr 2
      funext v
      cases v with
      | inl r => rfl
      | inr l =>
        have hns : ¬ (s + l.1 < s) := by omega
        have hsub : s + l.1 - s = l.1 := by omega
        simp [hns, hsub]

@[simp]
theorem PfaffianChain.append_q_left {n α α' s s' : ℕ} {U : Set (Fin n → ℝ)}
    (c₁ : PfaffianChain U α s) (c₂ : PfaffianChain U α' s') (i : Fin s) :
    (c₁.append c₂).q ⟨i.1, by omega⟩ = c₁.q i := by
  change (if h : i.1 < s then c₁.q ⟨i.1, h⟩ else _) = c₁.q i
  simp [i.2]

@[simp]
theorem PfaffianChain.append_q_right {n α α' s s' : ℕ} {U : Set (Fin n → ℝ)}
    (c₁ : PfaffianChain U α s) (c₂ : PfaffianChain U α' s') (i : Fin s') :
    (c₁.append c₂).q ⟨s + i.1, by omega⟩ = c₂.q i := by
  change (if h : s + i.1 < s then _ else c₂.q ⟨s + i.1 - s, _⟩) = c₂.q i
  have hns : ¬ (s + i.1 < s) := by omega
  have hsub : s + i.1 - s = i.1 := by omega
  simp [hns, hsub]

private theorem div_lt_of_lt_mul_right {a m s : ℕ} (h : a < m * s) : a / s < m :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm m s ▸ h)

private theorem pos_of_lt_mul_right {a m s : ℕ} (h : a < m * s) : 0 < s := by
  by_contra h0
  have hs0 : s = 0 := by omega
  simp [hs0] at h

/-- Concatenate a family of `m` Pfaffian chains of format `(α, s)` on `U` into a single
Pfaffian chain of format `(α, m * s)`. -/
noncomputable def PfaffianChain.concatFamily {n m α s : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hα : 0 < α) (cs : Fin m → PfaffianChain U α s) :
    PfaffianChain U α (m * s) where
  isOpen := hU
  alpha_pos := hα
  q := fun i ↦
    (cs ⟨i.1 / s, div_lt_of_lt_mul_right i.2⟩).q
      ⟨i.1 % s, Nat.mod_lt i.1 (pos_of_lt_mul_right i.2)⟩
  analytic := fun i ↦
    (cs ⟨i.1 / s, div_lt_of_lt_mul_right i.2⟩).analytic
      ⟨i.1 % s, Nat.mod_lt i.1 (pos_of_lt_mul_right i.2)⟩
  chainPoly := fun i j ↦
    have hdiv : i.1 / s * s + i.1 % s = i.1 := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod i.1 s
    rename (Sum.map id fun l : Fin (i.1 % s + 1) ↦
        (⟨i.1 / s * s + l.1, by omega⟩ : Fin (i.1 + 1)))
      ((cs ⟨i.1 / s, div_lt_of_lt_mul_right i.2⟩).chainPoly
        ⟨i.1 % s, Nat.mod_lt i.1 (pos_of_lt_mul_right i.2)⟩ j)
  chainPoly_deg := fun i j ↦
    (MvPolynomial.totalDegree_rename_le _ _).trans
      ((cs ⟨i.1 / s, div_lt_of_lt_mul_right i.2⟩).chainPoly_deg
        ⟨i.1 % s, Nat.mod_lt i.1 (pos_of_lt_mul_right i.2)⟩ j)
  pderiv_eq := fun i j x hx ↦ by
    have hs : 0 < s := pos_of_lt_mul_right i.2
    rw [(cs ⟨i.1 / s, div_lt_of_lt_mul_right i.2⟩).pderiv_eq
      ⟨i.1 % s, Nat.mod_lt i.1 hs⟩ j x hx]
    simp only [evalPrefixChain_apply, MvPolynomial.eval_rename]
    congr 2
    funext v
    cases v with
    | inl r => rfl
    | inr l =>
      have hl : l.1 < s := lt_of_lt_of_le l.2 (Nat.mod_lt i.1 hs)
      have hq : (i.1 / s * s + l.1) / s = i.1 / s := by
        calc (i.1 / s * s + l.1) / s
            = (l.1 + s * (i.1 / s)) / s := by ring_nf
          _ = l.1 / s + i.1 / s := Nat.add_mul_div_left l.1 (i.1 / s) hs
          _ = i.1 / s := by rw [Nat.div_eq_of_lt hl, Nat.zero_add]
      have hm : (i.1 / s * s + l.1) % s = l.1 := by
        calc (i.1 / s * s + l.1) % s
            = (l.1 + s * (i.1 / s)) % s := by ring_nf
          _ = l.1 % s := Nat.add_mul_mod_self_left l.1 s (i.1 / s)
          _ = l.1 := Nat.mod_eq_of_lt hl
      simp only [Sum.elim_inr, Function.comp_apply, Sum.map_inr]
      exact congrArg₂ (fun (a : Fin m) (b : Fin s) ↦ (cs a).q b x)
        (Fin.ext hq.symm) (Fin.ext hm.symm)

/-! ### Example 2.5: Elementary Pfaffian Functions and Fewnomials -/

/-- Example 2.5(1): Every polynomial `P ∈ ℝ[X₁, …, Xₙ]` is Pfaffian on any open `U ⊆ ℝⁿ` with
format `(α, deg P, 0)` for every `α > 0`. -/
theorem example_polynomial {n α : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hα : 0 < α) (P : MvPolynomial (Fin n) ℝ) :
    IsPfaffian U α P.totalDegree 0 (fun x ↦ MvPolynomial.eval x P) := by
  rw [isPfaffian_iff]
  refine ⟨PfaffianChain.empty hU hα, (isPfaffianWithChain_iff _ _ _).mpr ?_⟩
  refine ⟨rename Sum.inl P, MvPolynomial.totalDegree_rename_le Sum.inl P, fun x _ ↦ ?_⟩
  rw [evalWithChain_apply, MvPolynomial.eval_rename]
  rfl

/-- Example 2.5(2): `exp : ℝ → ℝ` is Pfaffian on `ℝ` with format `(1, 1, 1)`. -/
theorem example_exp :
    IsPfaffian (Set.univ : Set (Fin 1 → ℝ)) 1 1 1 (fun x ↦ Real.exp (x 0)) := by
  let c : PfaffianChain (Set.univ : Set (Fin 1 → ℝ)) 1 1 :=
    { isOpen := isOpen_univ
      alpha_pos := Nat.one_pos
      q := fun _ x ↦ Real.exp (x 0)
      analytic := fun _ ↦ analyticOnNhd_fin1_comp fun _ ↦ analyticAt_rexp
      chainPoly := fun i _ ↦ X (Sum.inr (⟨0, by omega⟩ : Fin (i.1 + 1)))
      chainPoly_deg := fun _ _ ↦ by simp [MvPolynomial.totalDegree_X]
      pderiv_eq := fun i j x _ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [partialDeriv_fin1 (Real.hasDerivAt_exp (x 0))]
        simp [evalPrefixChain_apply] }
  rw [isPfaffian_iff]
  refine ⟨c, (isPfaffianWithChain_iff _ _ _).mpr
    ⟨X (Sum.inr 0), by simp [MvPolynomial.totalDegree_X], fun x _ ↦ ?_⟩⟩
  simp [evalWithChain_apply, c]

/-- Example 2.5(3): `tanh : ℝ → ℝ` is Pfaffian on `ℝ` with format `(2, 1, 1)`. -/
theorem example_tanh :
    IsPfaffian (Set.univ : Set (Fin 1 → ℝ)) 2 1 1 (fun x ↦ Real.tanh (x 0)) := by
  have han : ∀ t : ℝ, AnalyticAt ℝ Real.tanh t := fun t ↦ by
    have hfun : Real.tanh = fun u ↦ Real.sinh u / Real.cosh u := funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    exact Real.analyticAt_sinh.div Real.analyticAt_cosh (Real.cosh_pos t).ne'
  let c : PfaffianChain (Set.univ : Set (Fin 1 → ℝ)) 2 1 :=
    { isOpen := isOpen_univ
      alpha_pos := by omega
      q := fun _ x ↦ Real.tanh (x 0)
      analytic := fun _ ↦ analyticOnNhd_fin1_comp han
      chainPoly := fun i _ ↦ 1 - X (Sum.inr (⟨0, by omega⟩ : Fin (i.1 + 1))) ^ 2
      chainPoly_deg := fun i _ ↦ by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
        exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
      pderiv_eq := fun i j x _ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [partialDeriv_fin1 (Real.hasDerivAt_tanh (x 0))]
        simp only [evalPrefixChain_apply, map_sub, map_one, map_pow, eval_X, Sum.elim_inr]
        rw [Real.tanh_eq_sinh_div_cosh]
        have hc : Real.cosh (x 0) ≠ 0 := (Real.cosh_pos (x 0)).ne'
        have hcs : Real.cosh (x 0) ^ 2 - Real.sinh (x 0) ^ 2 = 1 :=
          Real.cosh_sq_sub_sinh_sq (x 0)
        field_simp [hc]
        linarith }
  rw [isPfaffian_iff]
  refine ⟨c, (isPfaffianWithChain_iff _ _ _).mpr
    ⟨X (Sum.inr 0), by simp [MvPolynomial.totalDegree_X], fun x _ ↦ ?_⟩⟩
  simp [evalWithChain_apply, c]

/-- Example 2.5(4): The logistic sigmoid `x ↦ (1 + exp (-x))⁻¹` is Pfaffian on `ℝ` with
format `(2, 1, 1)`. -/
theorem example_sigmoid :
    IsPfaffian (Set.univ : Set (Fin 1 → ℝ)) 2 1 1 (fun x ↦ (1 + Real.exp (-(x 0)))⁻¹) := by
  let σ : ℝ → ℝ := fun t ↦ (1 + Real.exp (-t))⁻¹
  have hpos : ∀ t : ℝ, 1 + Real.exp (-t) ≠ 0 := fun t ↦ by positivity
  have han : ∀ t : ℝ, AnalyticAt ℝ σ t := fun t ↦ by
    have hexp : AnalyticAt ℝ (fun u : ℝ ↦ Real.exp (-u)) t :=
      (analyticAt_rexp (x := -t)).comp analyticAt_id.neg
    exact ((analyticAt_const (v := (1 : ℝ))).add hexp).inv (hpos t)
  have hderiv : ∀ t : ℝ, HasDerivAt σ (σ t * (1 - σ t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-u)) (-Real.exp (-t)) t := by
      have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id t).neg
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t hneg
      simpa using hexp.const_add (1 : ℝ)
    have hinv := h1.inv (hpos t)
    convert hinv using 1
    simp only [σ]
    have hp := hpos t
    field_simp [hp]
    ring
  let c : PfaffianChain (Set.univ : Set (Fin 1 → ℝ)) 2 1 :=
    { isOpen := isOpen_univ
      alpha_pos := by omega
      q := fun _ x ↦ σ (x 0)
      analytic := fun _ ↦ analyticOnNhd_fin1_comp han
      chainPoly := fun i _ ↦
        X (Sum.inr (⟨0, by omega⟩ : Fin (i.1 + 1))) *
          (1 - X (Sum.inr (⟨0, by omega⟩ : Fin (i.1 + 1))))
      chainPoly_deg := fun i _ ↦ by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (X (Sum.inr (⟨0, by omega⟩ : Fin (i.1 + 1))) :
            MvPolynomial (Fin 1 ⊕ Fin (i.1 + 1)) ℝ).totalDegree ≤ 1 := by
          simp [MvPolynomial.totalDegree_X]
        have h2 : (1 - X (Sum.inr (⟨0, by omega⟩ : Fin (i.1 + 1))) :
            MvPolynomial (Fin 1 ⊕ Fin (i.1 + 1)) ℝ).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) h1)
        omega
      pderiv_eq := fun i j x _ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [partialDeriv_fin1 (hderiv (x 0))]
        simp [evalPrefixChain_apply] }
  rw [isPfaffian_iff]
  refine ⟨c, (isPfaffianWithChain_iff _ _ _).mpr
    ⟨X (Sum.inr 0), by simp [MvPolynomial.totalDegree_X], fun x _ ↦ ?_⟩⟩
  simp [evalWithChain_apply, c, σ]

/-- Example 2.5(5): `arctan : ℝ → ℝ` is Pfaffian on `ℝ` with format `(3, 1, 2)`. -/
theorem example_arctan :
    IsPfaffian (Set.univ : Set (Fin 1 → ℝ)) 3 1 2 (fun x ↦ Real.arctan (x 0)) := by
  let q0 : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
  have hpos : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t ↦ by positivity
  have han0 : ∀ t : ℝ, AnalyticAt ℝ q0 t := fun t ↦
    ((analyticAt_const (v := (1 : ℝ))).add (analyticAt_id.pow 2)).inv (hpos t)
  have hderiv0 : ∀ t : ℝ, HasDerivAt q0 (-2 * t * q0 t ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add (1 : ℝ))
    have hinv := h1.inv (hpos t)
    convert hinv using 1
    simp only [q0]
    have hp := hpos t
    field_simp [hp]
  have hdeg0 : (C (-2 : ℝ) * X (Sum.inl (0 : Fin 1)) * X (Sum.inr (0 : Fin 1)) ^ 2 :
      MvPolynomial (Fin 1 ⊕ Fin 1) ℝ).totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (C (-2 : ℝ) * X (Sum.inl (0 : Fin 1)) :
        MvPolynomial (Fin 1 ⊕ Fin 1) ℝ).totalDegree ≤ 1 :=
      (totalDegree_C_mul_le _ _).trans (by simp [MvPolynomial.totalDegree_X])
    have h2 : (X (Sum.inr (0 : Fin 1)) ^ 2 :
        MvPolynomial (Fin 1 ⊕ Fin 1) ℝ).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    omega
  let c : PfaffianChain (Set.univ : Set (Fin 1 → ℝ)) 3 2 :=
    { isOpen := isOpen_univ
      alpha_pos := by omega
      q := fun i x ↦ if i.1 = 0 then q0 (x 0) else Real.arctan (x 0)
      analytic := fun i ↦ by
        fin_cases i
        · exact analyticOnNhd_fin1_comp han0
        · exact analyticOnNhd_fin1_comp analyticAt_real_arctan
      chainPoly := fun i _ ↦
        if i.1 = 0 then
          C (-2 : ℝ) * X (Sum.inl 0) * X (Sum.inr (⟨0, by omega⟩ : Fin (i.1 + 1))) ^ 2
        else
          X (Sum.inr (⟨0, by omega⟩ : Fin (i.1 + 1)))
      chainPoly_deg := fun i j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        fin_cases i
        · simpa using hdeg0
        · simp [MvPolynomial.totalDegree_X]
      pderiv_eq := fun i j x _ ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        fin_cases i
        · simp only [Fin.zero_eta, Fin.val_zero, ↓reduceIte]
          rw [partialDeriv_fin1 (hderiv0 (x 0))]
          simp [evalPrefixChain_apply]
        · simp only [Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte]
          rw [partialDeriv_fin1 (Real.hasDerivAt_arctan' (x 0))]
          simp [evalPrefixChain_apply, q0] }
  rw [isPfaffian_iff]
  refine ⟨c, (isPfaffianWithChain_iff _ _ _).mpr
    ⟨X (Sum.inr 1), by simp [MvPolynomial.totalDegree_X], fun x _ ↦ ?_⟩⟩
  simp [evalWithChain_apply, c]

/-- Example 2.5(6): The Pfaffian chain `(x₁⁻¹, …, xₙ⁻¹, m₁, …, mₛ)` of order `n + s` and
chain-degree `2` on `{x ∈ ℝⁿ | ∀ j, x j ≠ 0}` for `s` monomials
`m_k(x) = a_k ∏ j, (x j)^(e k j)`. -/
noncomputable def fewnomialChain {n s : ℕ} (a : Fin s → ℝ) (e : Fin s → Fin n → ℕ) :
    PfaffianChain {x : Fin n → ℝ | ∀ j : Fin n, x j ≠ 0} 2 (n + s) where
  isOpen := isOpen_nonzero_coords n
  alpha_pos := by omega
  q := fun i x ↦
    if h : i.1 < n then
      (x ⟨i.1, h⟩)⁻¹
    else
      a ⟨i.1 - n, by omega⟩ * ∏ r : Fin n, x r ^ e ⟨i.1 - n, by omega⟩ r
  analytic := fun i ↦ by
    split_ifs with h
    · intro x hx
      let pr : (Fin n → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨i.1, h⟩
      exact (pr.analyticAt x).inv (hx ⟨i.1, h⟩)
    · intro x _
      have hprod : AnalyticAt ℝ
          (fun z : Fin n → ℝ ↦ ∏ r : Fin n, z r ^ e ⟨i.1 - n, by omega⟩ r) x :=
        analyticAt_finset_prod Finset.univ
          (fun r (z : Fin n → ℝ) ↦ z r ^ e ⟨i.1 - n, by omega⟩ r) x
          fun r _ ↦ ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n ↦ ℝ) r).analyticAt x).pow _
      exact analyticAt_const.mul hprod
  chainPoly := fun i j ↦
    if h : i.1 < n then
      if j.1 = i.1 then -(X (Sum.inr (⟨i.1, by omega⟩ : Fin (i.1 + 1))) ^ 2) else 0
    else
      C (e ⟨i.1 - n, by omega⟩ j : ℝ) *
        X (Sum.inr (⟨j.1, by omega⟩ : Fin (i.1 + 1))) *
        X (Sum.inr (⟨i.1, by omega⟩ : Fin (i.1 + 1)))
  chainPoly_deg := fun i j ↦ by
    split_ifs with h hji
    · rw [MvPolynomial.totalDegree_neg]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · simp
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (C (e ⟨i.1 - n, by omega⟩ j : ℝ) *
          X (Sum.inr (⟨j.1, by omega⟩ : Fin (i.1 + 1))) :
          MvPolynomial (Fin n ⊕ Fin (i.1 + 1)) ℝ).totalDegree ≤ 1 :=
        (totalDegree_C_mul_le _ _).trans (by simp [MvPolynomial.totalDegree_X])
      have h2 : (X (Sum.inr (⟨i.1, by omega⟩ : Fin (i.1 + 1))) :
          MvPolynomial (Fin n ⊕ Fin (i.1 + 1)) ℝ).totalDegree ≤ 1 := by
        simp [MvPolynomial.totalDegree_X]
      omega
  pderiv_eq := fun i j x hx ↦ by
    split_ifs with h hji
    · let r : Fin n := ⟨i.1, h⟩
      have hrj : r = j := Fin.ext hji.symm
      subst hrj
      let pr : (Fin n → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r
      have hinv : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(x r ^ 2)⁻¹) (x r) :=
        hasDerivAt_inv (hx r)
      have hcomp := hinv.hasFDerivAt.comp x pr.hasFDerivAt
      have hfun : (fun z : Fin n → ℝ ↦ (z r)⁻¹) = (fun u : ℝ ↦ u⁻¹) ∘ pr := rfl
      rw [partialDeriv_def, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
      simp [evalPrefixChain_apply, pr, r, h, inv_pow]
    · let r : Fin n := ⟨i.1, h⟩
      have hrj : r ≠ j := fun heq ↦ hji (congrArg Fin.val heq).symm
      let pr : (Fin n → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r
      have hinv : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(x r ^ 2)⁻¹) (x r) :=
        hasDerivAt_inv (hx r)
      have hcomp := hinv.hasFDerivAt.comp x pr.hasFDerivAt
      have hfun : (fun z : Fin n → ℝ ↦ (z r)⁻¹) = (fun u : ℝ ↦ u⁻¹) ∘ pr := rfl
      rw [partialDeriv_def, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
      simp [evalPrefixChain_apply, pr, Pi.single_eq_of_ne hrj]
    · let k : Fin s := ⟨i.1 - n, by omega⟩
      let c_rest : ℝ := a k * ∏ r ∈ Finset.univ.erase j, x r ^ e k r
      have hfactor : ∀ z : Fin n → ℝ,
          a k * ∏ r : Fin n, z r ^ e k r =
            a k * (z j ^ e k j * ∏ r ∈ Finset.univ.erase j, z r ^ e k r) := fun z ↦ by
        rw [Finset.mul_prod_erase Finset.univ (fun r ↦ z r ^ e k r) (Finset.mem_univ j)]
      let γ : ℝ → (Fin n → ℝ) := fun t ↦ x + t • Pi.single j (1 : ℝ)
      have hγ : HasDerivAt γ (Pi.single j (1 : ℝ)) 0 := by
        simpa [γ] using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
      have hγ0 : γ 0 = x := by simp [γ]
      have hdiff : DifferentiableAt ℝ (fun z : Fin n → ℝ ↦ a k * ∏ r : Fin n, z r ^ e k r) x := by
        refine DifferentiableAt.const_mul ?_ (a k)
        exact differentiableAt_finset_prod Finset.univ
          (fun r (z : Fin n → ℝ) ↦ z r ^ e k r) x fun r _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).differentiableAt).pow _
      have hcomp : HasDerivAt ((fun z : Fin n → ℝ ↦ a k * ∏ r : Fin n, z r ^ e k r) ∘ γ)
          (fderiv ℝ (fun z : Fin n → ℝ ↦ a k * ∏ r : Fin n, z r ^ e k r) x (Pi.single j 1)) 0 := by
        have hfd := (hγ0 ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hγ
        simpa [hγ0] using hfd
      have hγ_eval : ((fun z : Fin n → ℝ ↦ a k * ∏ r : Fin n, z r ^ e k r) ∘ γ) =
          fun t : ℝ ↦ c_rest * (x j + t) ^ e k j := by
        funext t
        simp only [Function.comp_apply, hfactor, c_rest]
        have h1 : γ t j = x j + t := by simp [γ]
        have h2 : ∏ r ∈ Finset.univ.erase j, γ t r ^ e k r =
            ∏ r ∈ Finset.univ.erase j, x r ^ e k r := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
          simp [γ, Pi.single_eq_of_ne hrj]
        rw [h1, h2]
        ring
      have hderiv_γ : HasDerivAt (fun t : ℝ ↦ c_rest * (x j + t) ^ e k j)
          (c_rest * ((e k j : ℝ) * x j ^ (e k j - 1))) 0 := by
        have hadd : HasDerivAt (fun t : ℝ ↦ x j + t) 1 0 :=
          (hasDerivAt_id' (0 : ℝ)).const_add (x j)
        have hpow := (hasDerivAt_pow (e k j) (x j + 0)).comp 0 hadd
        simpa using hpow.const_mul c_rest
      rw [hγ_eval] at hcomp
      have heq := hcomp.unique hderiv_γ
      rw [partialDeriv_def, heq]
      simp only [evalPrefixChain_apply, map_mul, eval_C, eval_X, Sum.elim_inr]
      have hjn : j.1 < n := j.2
      simp only [hjn, ↓reduceDIte, h, Fin.eta]
      change c_rest * ((e k j : ℝ) * x j ^ (e k j - 1)) =
        (e k j : ℝ) * (x j)⁻¹ * (a k * ∏ r : Fin n, x r ^ e k r)
      rw [hfactor x]
      cases he : e k j with
      | zero => simp [c_rest]
      | succ d =>
        have hxj : x j ≠ 0 := hx j
        simp only [c_rest, Nat.add_sub_cancel, pow_succ]
        field_simp [hxj]

/-- Example 2.5(6): Any monomial `a * ∏ j, (x j)^(e j)` is Pfaffian on
`{x ∈ ℝⁿ | ∀ j, x j ≠ 0}` with format `(2, 1, n + 1)`. -/
theorem example_monomial {n : ℕ} (a : ℝ) (e : Fin n → ℕ) :
    IsPfaffian {x : Fin n → ℝ | ∀ j : Fin n, x j ≠ 0} 2 1 (n + 1)
      (fun x ↦ a * ∏ j : Fin n, x j ^ e j) := by
  rw [isPfaffian_iff]
  refine ⟨fewnomialChain (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ e),
    (isPfaffianWithChain_iff _ _ _).mpr
      ⟨X (Sum.inr ⟨n, by omega⟩), by simp [MvPolynomial.totalDegree_X], fun x _ ↦ ?_⟩⟩
  simp [evalWithChain_apply, fewnomialChain]

/-- Example 2.5(6): Any fewnomial of sparsity `s` (a sum of `s` monomials) is Pfaffian on
`{x ∈ ℝⁿ | ∀ j, x j ≠ 0}` with format `(2, 1, n + s)`. -/
theorem example_fewnomial {n s : ℕ} (a : Fin s → ℝ) (e : Fin s → Fin n → ℕ) :
    IsPfaffian {x : Fin n → ℝ | ∀ j : Fin n, x j ≠ 0} 2 1 (n + s)
      (fun x ↦ ∑ k : Fin s, a k * ∏ j : Fin n, x j ^ e k j) := by
  let P : MvPolynomial (Fin n ⊕ Fin (n + s)) ℝ :=
    ∑ k : Fin s, X (Sum.inr ⟨n + k.1, by omega⟩)
  have hdeg : P.totalDegree ≤ 1 := by
    refine (totalDegree_sum_le Finset.univ _).trans (Finset.sup_le fun k _ ↦ ?_)
    simp [MvPolynomial.totalDegree_X]
  rw [isPfaffian_iff]
  refine ⟨fewnomialChain a e, (isPfaffianWithChain_iff _ _ _).mpr ⟨P, hdeg, fun x _ ↦ ?_⟩⟩
  simp only [P, evalWithChain_apply, map_sum, eval_X, Sum.elim_inr, fewnomialChain]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : ¬ (n + k.1 < n) := by omega
  have hsub : n + k.1 - n = k.1 := by omega
  simp [hlt, hsub]

/-! ### Shared-Chain Algebraic Closure (`IsPfaffianWithChain`) -/

theorem IsPfaffianWithChain.const {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (a : ℝ) :
    IsPfaffianWithChain c 0 (fun _ ↦ a) :=
  (isPfaffianWithChain_iff _ _ _).mpr
    ⟨C a, by simp, fun _ _ ↦ by simp [evalWithChain_apply]⟩

theorem IsPfaffianWithChain.coord {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (j : Fin n) :
    IsPfaffianWithChain c 1 (fun x ↦ x j) :=
  (isPfaffianWithChain_iff _ _ _).mpr
    ⟨X (Sum.inl j), by simp [MvPolynomial.totalDegree_X], fun _ _ ↦ by simp [evalWithChain_apply]⟩

theorem IsPfaffianWithChain.add {n α s β β' : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {g h : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffianWithChain c β g) (hh : IsPfaffianWithChain c β' h) :
    IsPfaffianWithChain c (max β β') (fun x ↦ g x + h x) := by
  obtain ⟨P, hPdeg, hPeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hg
  obtain ⟨Q, hQdeg, hQeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hh
  rw [isPfaffianWithChain_iff]
  refine ⟨P + Q, (MvPolynomial.totalDegree_add P Q).trans (max_le_max hPdeg hQdeg),
    fun x hx ↦ ?_⟩
  simp [evalWithChain_apply, hPeq x hx, hQeq x hx]

theorem IsPfaffianWithChain.sub {n α s β β' : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {g h : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffianWithChain c β g) (hh : IsPfaffianWithChain c β' h) :
    IsPfaffianWithChain c (max β β') (fun x ↦ g x - h x) := by
  obtain ⟨P, hPdeg, hPeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hg
  obtain ⟨Q, hQdeg, hQeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hh
  rw [isPfaffianWithChain_iff]
  refine ⟨P - Q, (MvPolynomial.totalDegree_sub P Q).trans (max_le_max hPdeg hQdeg),
    fun x hx ↦ ?_⟩
  simp [evalWithChain_apply, hPeq x hx, hQeq x hx]

theorem IsPfaffianWithChain.smul {n α s β : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {g : (Fin n → ℝ) → ℝ}
    (a : ℝ) (hg : IsPfaffianWithChain c β g) :
    IsPfaffianWithChain c β (fun x ↦ a * g x) := by
  obtain ⟨P, hPdeg, hPeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hg
  rw [isPfaffianWithChain_iff]
  refine ⟨C a * P, (totalDegree_C_mul_le a P).trans hPdeg, fun x hx ↦ ?_⟩
  simp [evalWithChain_apply, hPeq x hx]

theorem IsPfaffianWithChain.mul {n α s β β' : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {g h : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffianWithChain c β g) (hh : IsPfaffianWithChain c β' h) :
    IsPfaffianWithChain c (β + β') (fun x ↦ g x * h x) := by
  obtain ⟨P, hPdeg, hPeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hg
  obtain ⟨Q, hQdeg, hQeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hh
  rw [isPfaffianWithChain_iff]
  refine ⟨P * Q, (MvPolynomial.totalDegree_mul P Q).trans (Nat.add_le_add hPdeg hQdeg),
    fun x hx ↦ ?_⟩
  simp [evalWithChain_apply, hPeq x hx, hQeq x hx]

theorem IsPfaffianWithChain.sq {n α s β : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {g : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffianWithChain c β g) :
    IsPfaffianWithChain c (2 * β) (fun x ↦ g x ^ 2) := by
  have hfun : (fun x ↦ g x ^ 2) = fun x ↦ g x * g x := funext fun x ↦ pow_two (g x)
  rw [hfun, two_mul]
  exact hg.mul hg

theorem IsPfaffianWithChain.sum {ι : Type*} {n α s β : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} (I : Finset ι) {F : ι → (Fin n → ℝ) → ℝ}
    (hF : ∀ i ∈ I, IsPfaffianWithChain c β (F i)) :
    IsPfaffianWithChain c β (fun x ↦ ∑ i ∈ I, F i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using (IsPfaffianWithChain.const c 0).mono_deg (Nat.zero_le β)
  | insert a s ha ih =>
    have ha' : IsPfaffianWithChain c β (F a) := hF a (Finset.mem_insert_self a s)
    have hs' : IsPfaffianWithChain c β (fun x ↦ ∑ i ∈ s, F i x) :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    simpa [max_self] using ha'.add hs'

theorem IsPfaffianWithChain.sum_sq {n m α s β : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {F : Fin m → (Fin n → ℝ) → ℝ}
    (hF : ∀ r : Fin m, IsPfaffianWithChain c β (F r)) :
    IsPfaffianWithChain c (2 * β) (fun x ↦ ∑ r : Fin m, F r x ^ 2) :=
  IsPfaffianWithChain.sum Finset.univ fun r _ ↦ (hF r).sq

theorem IsPfaffianWithChain.partialDeriv {n α s β : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {g : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffianWithChain c β g) (j : Fin n) :
    IsPfaffianWithChain c (α + β - 1) (partialDeriv g j) := by
  obtain ⟨P, hPdeg, hPeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hg
  rw [isPfaffianWithChain_iff]
  refine ⟨pderivPoly c j P, (totalDegree_pderivPoly_le c j P).trans (by omega), fun x hx ↦ ?_⟩
  have hev : g =ᶠ[nhds x] evalWithChain c.q P :=
    Filter.eventually_of_mem (c.isOpen.mem_nhds hx) hPeq
  rw [partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def]
  exact partialDeriv_evalWithChain c j P hx

theorem IsPfaffianWithChain.add_normSq_sub {n α s β : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {f : (Fin n → ℝ) → ℝ}
    (hf : IsPfaffianWithChain c β f) (ε R : ℝ) :
    IsPfaffianWithChain c (max β 2)
      (fun x ↦ f x + ε * ((∑ j : Fin n, x j ^ 2) - R ^ 2)) := by
  have hnorm : IsPfaffianWithChain c 2 (fun x ↦ ∑ j : Fin n, x j ^ 2) := by
    simpa using IsPfaffianWithChain.sum_sq (F := fun j x ↦ x j)
      (fun j ↦ IsPfaffianWithChain.coord c j)
  have hsub : IsPfaffianWithChain c 2 (fun x ↦ (∑ j : Fin n, x j ^ 2) - R ^ 2) := by
    simpa using hnorm.sub (IsPfaffianWithChain.const c (R ^ 2))
  exact hf.add (hsub.smul ε)

theorem IsPfaffianWithChain.append_left {n α α' s s' β : ℕ} {U : Set (Fin n → ℝ)}
    {c₁ : PfaffianChain U α s} (c₂ : PfaffianChain U α' s') {g : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffianWithChain c₁ β g) :
    IsPfaffianWithChain (c₁.append c₂) β g := by
  obtain ⟨P, hPdeg, hPeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hg
  rw [isPfaffianWithChain_iff]
  refine ⟨rename (Sum.map id fun i : Fin s ↦ (⟨i.1, by omega⟩ : Fin (s + s'))) P,
    (MvPolynomial.totalDegree_rename_le _ P).trans hPdeg, fun x hx ↦ ?_⟩
  rw [hPeq x hx, evalWithChain_apply, evalWithChain_apply, MvPolynomial.eval_rename]
  congr 2
  funext v
  cases v with
  | inl r => rfl
  | inr i => simp [PfaffianChain.append, i.2]

theorem IsPfaffianWithChain.append_right {n α α' s s' β' : ℕ} {U : Set (Fin n → ℝ)}
    (c₁ : PfaffianChain U α s) {c₂ : PfaffianChain U α' s'} {h : (Fin n → ℝ) → ℝ}
    (hh : IsPfaffianWithChain c₂ β' h) :
    IsPfaffianWithChain (c₁.append c₂) β' h := by
  obtain ⟨Q, hQdeg, hQeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hh
  rw [isPfaffianWithChain_iff]
  refine ⟨rename (Sum.map id fun i : Fin s' ↦ (⟨s + i.1, by omega⟩ : Fin (s + s'))) Q,
    (MvPolynomial.totalDegree_rename_le _ Q).trans hQdeg, fun x hx ↦ ?_⟩
  rw [hQeq x hx, evalWithChain_apply, evalWithChain_apply, MvPolynomial.eval_rename]
  congr 2
  funext v
  cases v with
  | inl r => rfl
  | inr i =>
    have hns : ¬ (s + i.1 < s) := by omega
    have hsub : s + i.1 - s = i.1 := by omega
    simp [PfaffianChain.append, hns, hsub]

theorem IsPfaffianWithChain.concatFamily {n m α s β : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hα : 0 < α) (cs : Fin m → PfaffianChain U α s) (r : Fin m)
    {g : (Fin n → ℝ) → ℝ} (hg : IsPfaffianWithChain (cs r) β g) :
    IsPfaffianWithChain (PfaffianChain.concatFamily hU hα cs) β g := by
  obtain ⟨P, hPdeg, hPeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hg
  rw [isPfaffianWithChain_iff]
  refine ⟨rename (Sum.map id fun l : Fin s ↦
      (⟨r.1 * s + l.1, by
        have h1 : r.1 * s + s ≤ m * s := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right s r.2
        omega⟩ : Fin (m * s))) P,
    (MvPolynomial.totalDegree_rename_le _ P).trans hPdeg, fun x hx ↦ ?_⟩
  rw [hPeq x hx, evalWithChain_apply, evalWithChain_apply, MvPolynomial.eval_rename]
  congr 2
  funext v
  cases v with
  | inl j => rfl
  | inr l =>
    have hs : 0 < s := Nat.pos_of_ne_zero (by intro h0; exact absurd l.2 (by simp [h0]))
    have hq : (r.1 * s + l.1) / s = r.1 := by
      calc (r.1 * s + l.1) / s
          = (l.1 + s * r.1) / s := by ring_nf
        _ = l.1 / s + r.1 := Nat.add_mul_div_left l.1 r.1 hs
        _ = r.1 := by rw [Nat.div_eq_of_lt l.2, Nat.zero_add]
    have hm : (r.1 * s + l.1) % s = l.1 := by
      calc (r.1 * s + l.1) % s
          = (l.1 + s * r.1) % s := by ring_nf
        _ = l.1 % s := Nat.add_mul_mod_self_left l.1 s r.1
        _ = l.1 := Nat.mod_eq_of_lt l.2
    simp only [PfaffianChain.concatFamily, Sum.elim_inr, Function.comp_apply, Sum.map_inr]
    exact congrArg₂ (fun (a : Fin m) (b : Fin s) ↦ (cs a).q b x)
      (Fin.ext hq.symm) (Fin.ext hm.symm)

/-! ### Lemma 2.6 and Remark 2.7: Algebraic Operations on Pfaffian Functions -/

/-- Lemma 2.6(1): If `g ∈ Pfaff_{α, β, s}(U)` and `h ∈ Pfaff_{α', β', s'}(U)`, then
`g + h ∈ Pfaff_{max α α', max β β', s + s'}(U)`. -/
theorem lemma_pfaffalgebra_add {n α α' β β' s s' : ℕ} {U : Set (Fin n → ℝ)}
    {g h : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffian U α β s g) (hh : IsPfaffian U α' β' s' h) :
    IsPfaffian U (max α α') (max β β') (s + s') (fun x ↦ g x + h x) := by
  obtain ⟨c₁, hc₁⟩ := (isPfaffian_iff _ _ _ _ _).mp hg
  obtain ⟨c₂, hc₂⟩ := (isPfaffian_iff _ _ _ _ _).mp hh
  exact (isPfaffian_iff _ _ _ _ _).mpr
    ⟨c₁.append c₂, (hc₁.append_left c₂).add (hc₂.append_right c₁)⟩

/-- Lemma 2.6(2): If `g ∈ Pfaff_{α, β, s}(U)` and `h ∈ Pfaff_{α', β', s'}(U)`, then
`g * h ∈ Pfaff_{max α α', β + β', s + s'}(U)`. -/
theorem lemma_pfaffalgebra_mul {n α α' β β' s s' : ℕ} {U : Set (Fin n → ℝ)}
    {g h : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffian U α β s g) (hh : IsPfaffian U α' β' s' h) :
    IsPfaffian U (max α α') (β + β') (s + s') (fun x ↦ g x * h x) := by
  obtain ⟨c₁, hc₁⟩ := (isPfaffian_iff _ _ _ _ _).mp hg
  obtain ⟨c₂, hc₂⟩ := (isPfaffian_iff _ _ _ _ _).mp hh
  exact (isPfaffian_iff _ _ _ _ _).mpr
    ⟨c₁.append c₂, (hc₁.append_left c₂).mul (hc₂.append_right c₁)⟩

/-- Lemma 2.6(3): If `g ∈ Pfaff_{α, β, s}(U)`, then `∂g/∂xᵢ ∈ Pfaff_{α, α + β - 1, s}(U)`. -/
theorem lemma_pfaffalgebra_pderiv {n α β s : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : IsPfaffian U α β s g) (i : Fin n) :
    IsPfaffian U α (α + β - 1) s (partialDeriv g i) := by
  obtain ⟨c, hc⟩ := (isPfaffian_iff _ _ _ _ _).mp hg
  exact (isPfaffian_iff _ _ _ _ _).mpr ⟨c, hc.partialDeriv i⟩

/-- Remark 2.7: A linear combination of `m > 0` Pfaffian functions with formats `(αᵢ, βᵢ, sᵢ)` is
Pfaffian with format `(sup αᵢ, sup βᵢ, ∑ sᵢ)`. -/
theorem remark_linear_comb {n m : ℕ} {U : Set (Fin n → ℝ)}
    (hm : 0 < m) (α β s : Fin m → ℕ) (a : Fin m → ℝ)
    (g : Fin m → (Fin n → ℝ) → ℝ)
    (hg : ∀ i : Fin m, IsPfaffian U (α i) (β i) (s i) (g i)) :
    IsPfaffian U (Finset.univ.sup α) (Finset.univ.sup β) (∑ i : Fin m, s i)
      (fun x ↦ ∑ i : Fin m, a i * g i x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  induction k with
  | zero =>
    obtain ⟨c, hc⟩ := (isPfaffian_iff _ _ _ _ _).mp (hg 0)
    have hα : Finset.univ.sup α = α 0 := by simp
    have hβ : Finset.univ.sup β = β 0 := by simp
    have hs : ∑ i : Fin 1, s i = s 0 := by simp
    rw [hα, hβ, hs, isPfaffian_iff]
    refine ⟨c, ?_⟩
    simpa using hc.smul (a 0)
  | succ k ih =>
    have hinit := ih (Nat.succ_pos k) (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc)
      (fun i ↦ s i.castSucc) (fun i ↦ a i.castSucc) (fun i ↦ g i.castSucc)
      (fun i ↦ hg i.castSucc)
    have hlast : IsPfaffian U (α (Fin.last (k + 1))) (β (Fin.last (k + 1)))
        (s (Fin.last (k + 1))) (fun x ↦ a (Fin.last (k + 1)) * g (Fin.last (k + 1)) x) := by
      obtain ⟨c, hc⟩ := (isPfaffian_iff _ _ _ _ _).mp (hg (Fin.last (k + 1)))
      exact (isPfaffian_iff _ _ _ _ _).mpr ⟨c, hc.smul (a (Fin.last (k + 1)))⟩
    have hcomb := lemma_pfaffalgebra_add hinit hlast
    have hα : max (Finset.univ.sup fun i : Fin (k + 1) ↦ α i.castSucc) (α (Fin.last (k + 1))) =
        Finset.univ.sup α := by
      apply le_antisymm
      · refine max_le (Finset.sup_le fun i _ ↦ Finset.le_sup (Finset.mem_univ i.castSucc))
          (Finset.le_sup (Finset.mem_univ (Fin.last (k + 1))))
      · refine Finset.sup_le fun i _ ↦ Fin.lastCases (le_max_right _ _)
          (fun r ↦ (Finset.le_sup (f := fun j : Fin (k + 1) ↦ α j.castSucc)
            (Finset.mem_univ r)).trans (le_max_left _ _)) i
    have hβ : max (Finset.univ.sup fun i : Fin (k + 1) ↦ β i.castSucc) (β (Fin.last (k + 1))) =
        Finset.univ.sup β := by
      apply le_antisymm
      · refine max_le (Finset.sup_le fun i _ ↦ Finset.le_sup (Finset.mem_univ i.castSucc))
          (Finset.le_sup (Finset.mem_univ (Fin.last (k + 1))))
      · refine Finset.sup_le fun i _ ↦ Fin.lastCases (le_max_right _ _)
          (fun r ↦ (Finset.le_sup (f := fun j : Fin (k + 1) ↦ β j.castSucc)
            (Finset.mem_univ r)).trans (le_max_left _ _)) i
    have hs : (∑ i : Fin (k + 1), s i.castSucc) + s (Fin.last (k + 1)) =
        ∑ i : Fin (k + 2), s i := (Fin.sum_univ_castSucc s).symm
    rw [hα, hβ, hs] at hcomb
    convert hcomb using 1
    funext x
    exact Fin.sum_univ_castSucc (fun i ↦ a i * g i x)

/-! ### Lemma 2.8: Composition and Affine Invariance -/

/-- Lemma 2.8(2): Composition `h ∘ g` when all components of `g` share a single Pfaffian chain
`c` of format `(α, s)`, `h ∈ Pfaff_{α', β', s'}(ℝᵐ)`, and `β ≥ 1 ∨ α ≥ 2` (holds for all `s'`,
in particular for `s' ≥ 1`). -/
theorem lemma_composition_shared_chain {n m α β s α' β' s' : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {g : (Fin n → ℝ) → (Fin m → ℝ)} {h : (Fin m → ℝ) → ℝ}
    (hg : ∀ r : Fin m, IsPfaffianWithChain c β (fun x ↦ g x r))
    (hh : IsPfaffian (Set.univ : Set (Fin m → ℝ)) α' β' s' h)
    (hdeg : 1 ≤ β ∨ 2 ≤ α) :
    IsPfaffian U ((α' + 1) * β + α - 1) (β * β') (s + s') (h ∘ g) := by
  obtain ⟨c', hc'⟩ := (isPfaffian_iff _ _ _ _ _).mp hh
  obtain ⟨H, hHdeg, hHeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hc'
  have hα' : 0 < α' := c'.alpha_pos
  have hα : 0 < α := c.alpha_pos
  have hα_new : 0 < (α' + 1) * β + α - 1 := by
    rcases hdeg with hβ | hα2
    · have h1 : 2 ≤ (α' + 1) * β := by nlinarith
      omega
    · omega
  have hg' : ∀ r : Fin m, ∃ P : MvPolynomial (Fin n ⊕ Fin s) ℝ,
      P.totalDegree ≤ β ∧ ∀ x ∈ U, g x r = evalWithChain c.q P x :=
    fun r ↦ (isPfaffianWithChain_iff _ _ _).mp (hg r)
  choose G hGdeg hGeq using hg'
  by_cases hβ0 : β = 0
  · have ha_const : ∃ a : Fin m → ℝ, ∀ x ∈ U, g x = a := by
      refine ⟨fun r ↦ (G r).coeff 0, fun x hx ↦ funext fun r ↦ ?_⟩
      have hG0 : (G r).totalDegree = 0 := Nat.eq_zero_of_le_zero (hβ0 ▸ hGdeg r)
      have hGC : G r = C ((G r).coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hG0
      calc g x r = evalWithChain c.q (G r) x := hGeq r x hx
        _ = evalWithChain c.q (C ((G r).coeff 0)) x :=
          congrArg (fun P ↦ evalWithChain c.q P x) hGC
        _ = (G r).coeff 0 := by simp [evalWithChain_apply]
    obtain ⟨a, ha⟩ := ha_const
    let c0 : PfaffianChain U ((α' + 1) * β + α - 1) (s + s') :=
      (PfaffianChain.empty c.isOpen hα_new).mono le_rfl (s + s')
    rw [isPfaffian_iff]
    refine ⟨c0, (isPfaffianWithChain_iff _ _ _).mpr ⟨C (h a), by simp, fun x hx ↦ ?_⟩⟩
    simp [evalWithChain_apply, ha x hx]
  · have hβ1 : 1 ≤ β := Nat.pos_of_ne_zero hβ0
    have hα_le : α ≤ (α' + 1) * β + α - 1 := by
      have h1 : 2 ≤ (α' + 1) * β := by nlinarith
      omega
    let liftLeft : (t : ℕ) → (s ≤ t) → MvPolynomial (Fin n ⊕ Fin s) ℝ →
        MvPolynomial (Fin n ⊕ Fin t) ℝ := fun t hst P ↦
      rename (Sum.map id fun l : Fin s ↦ (⟨l.1, lt_of_lt_of_le l.2 hst⟩ : Fin t)) P
    let substMap : (t : ℕ) → (l_len : ℕ) → (s + l_len ≤ t) →
        (Fin m ⊕ Fin l_len) → MvPolynomial (Fin n ⊕ Fin t) ℝ := fun t _ hst v ↦
      match v with
      | Sum.inl r => liftLeft t (by omega) (G r)
      | Sum.inr l => X (Sum.inr ⟨s + l.1, by omega⟩)
    have hsubst_deg : ∀ (t l_len : ℕ) (hst : s + l_len ≤ t) (v : Fin m ⊕ Fin l_len),
        (substMap t l_len hst v).totalDegree ≤ β := fun t l_len hst v ↦ by
      cases v with
      | inl r =>
        exact (MvPolynomial.totalDegree_rename_le _ _).trans (hGdeg r)
      | inr l =>
        change (X (Sum.inr (⟨s + l.1, by omega⟩ : Fin t)) :
          MvPolynomial (Fin n ⊕ Fin t) ℝ).totalDegree ≤ β
        simpa [MvPolynomial.totalDegree_X] using hβ1
    have hg_an : AnalyticOnNhd ℝ g U := fun x hx ↦
      AnalyticAt.pi fun r ↦ (hg r).analyticOnNhd x hx
    let q_comp : Fin (s + s') → (Fin n → ℝ) → ℝ := fun i x ↦
      if hi : i.1 < s then c.q ⟨i.1, hi⟩ x else c'.q ⟨i.1 - s, by omega⟩ (g x)
    let c_comp : PfaffianChain U ((α' + 1) * β + α - 1) (s + s') :=
      { isOpen := c.isOpen
        alpha_pos := hα_new
        q := q_comp
        analytic := fun i ↦ by
          dsimp only [q_comp]
          split_ifs with hi
          · exact c.analytic ⟨i.1, hi⟩
          · intro x hx
            exact (c'.analytic ⟨i.1 - s, by omega⟩ (g x) trivial).comp (hg_an x hx)
        chainPoly := fun i j ↦
          if hi : i.1 < s then
            c.chainPoly ⟨i.1, hi⟩ j
          else
            ∑ r : Fin m,
              aeval (substMap (i.1 + 1) ((i.1 - s) + 1) (by omega))
                (c'.chainPoly ⟨i.1 - s, by omega⟩ r) *
                liftLeft (i.1 + 1) (by omega) (pderivPoly c j (G r))
        chainPoly_deg := fun i j ↦ by
          split_ifs with hi
          · exact (c.chainPoly_deg ⟨i.1, hi⟩ j).trans hα_le
          · refine (totalDegree_sum_le Finset.univ _).trans (Finset.sup_le fun r _ ↦ ?_)
            have h1 : (aeval (substMap (i.1 + 1) ((i.1 - s) + 1) (by omega))
                (c'.chainPoly ⟨i.1 - s, by omega⟩ r)).totalDegree ≤ α' * β :=
              (totalDegree_aeval_le_mul β
                (substMap (i.1 + 1) ((i.1 - s) + 1) (by omega))
                (hsubst_deg (i.1 + 1) ((i.1 - s) + 1) (by omega))
                (c'.chainPoly ⟨i.1 - s, by omega⟩ r)).trans
                (Nat.mul_le_mul_right β (c'.chainPoly_deg ⟨i.1 - s, by omega⟩ r))
            have h2 : (liftLeft (i.1 + 1) (by omega) (pderivPoly c j (G r))).totalDegree ≤
                α + β - 1 :=
              (MvPolynomial.totalDegree_rename_le _ _).trans
                ((totalDegree_pderivPoly_le c j (G r)).trans (by have := hGdeg r; omega))
            have h3 : α' * β + (α + β - 1) = (α' + 1) * β + α - 1 := by
              have h1ab : 1 ≤ α + β := by omega
              calc α' * β + (α + β - 1)
                  = α' * β + (α + β) - 1 := (Nat.add_sub_assoc h1ab _).symm
                _ = (α' + 1) * β + α - 1 := by congr 1; ring
            exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add h1 h2).trans h3.le)
        pderiv_eq := fun i j x hx ↦ by
          dsimp only [q_comp]
          split_ifs with hi
          · rw [c.pderiv_eq ⟨i.1, hi⟩ j x hx]
            simp only [evalPrefixChain_apply]
            congr 2
            funext v
            cases v with
            | inl r => rfl
            | inr l =>
              have hl : l.1 < s := by omega
              simp [hl]
          · have hcomp_pd : partialDeriv (fun z ↦ c'.q ⟨i.1 - s, by omega⟩ (g z)) j x =
                ∑ r : Fin m,
                  partialDeriv (c'.q ⟨i.1 - s, by omega⟩) r (g x) *
                    partialDeriv (fun z ↦ g z r) j x :=
              partialDeriv_comp (c'.differentiableAt ⟨i.1 - s, by omega⟩ trivial)
                (fun r ↦ ((hg r).analyticOnNhd x hx).differentiableAt) j
            rw [hcomp_pd]
            simp only [evalPrefixChain_apply, map_sum, map_mul]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            congr 1
            · rw [c'.pderiv_eq ⟨i.1 - s, by omega⟩ r (g x) trivial, evalPrefixChain_apply,
                eval_aeval_eq]
              congr 2
              funext v
              cases v with
              | inl r' =>
                simp only [substMap, liftLeft, MvPolynomial.eval_rename, Sum.elim_inl]
                rw [hGeq r' x hx, evalWithChain_apply]
                congr 2
                funext u
                cases u with
                | inl w => rfl
                | inr l => simp [l.2]
              | inr l =>
                have hns : ¬ (s + l.1 < s) := by omega
                have hsub : s + l.1 - s = l.1 := by omega
                simp [substMap, hns, hsub]
            · have hev : (fun z ↦ g z r) =ᶠ[nhds x] evalWithChain c.q (G r) :=
                Filter.eventually_of_mem (c.isOpen.mem_nhds hx) (hGeq r)
              rw [partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def,
                partialDeriv_evalWithChain c j (G r) hx, evalWithChain_apply]
              simp only [liftLeft, MvPolynomial.eval_rename]
              congr 2
              funext u
              cases u with
              | inl w => rfl
              | inr l => simp [l.2] }
    rw [isPfaffian_iff]
    refine ⟨c_comp, (isPfaffianWithChain_iff _ _ _).mpr
      ⟨aeval (substMap (s + s') s' le_rfl) H,
        (totalDegree_aeval_le_mul β (substMap (s + s') s' le_rfl)
          (hsubst_deg (s + s') s' le_rfl) H).trans
          (by rw [Nat.mul_comm β β']; exact Nat.mul_le_mul_right β hHdeg),
        fun x hx ↦ ?_⟩⟩
    rw [Function.comp_apply, hHeq (g x) trivial, evalWithChain_apply, evalWithChain_apply,
      eval_aeval_eq]
    congr 2
    funext v
    cases v with
    | inl r =>
      simp only [substMap, liftLeft, MvPolynomial.eval_rename, Sum.elim_inl]
      rw [hGeq r x hx, evalWithChain_apply]
      congr 2
      funext u
      cases u with
      | inl w => rfl
      | inr l => simp [c_comp, q_comp, l.2]
    | inr l =>
      have hns : ¬ (s + l.1 < s) := by omega
      have hsub : s + l.1 - s = l.1 := by omega
      simp [c_comp, q_comp, substMap, hns, hsub]

/-- Lemma 2.8(1): Composition `h ∘ g` for `g ∈ Pfaff_{α, β, s}(U; ℝᵐ)`,
`h ∈ Pfaff_{α', β', s'}(ℝᵐ)`, and `β ≥ 1 ∨ α ≥ 2` (holds for all `s'`, in particular `s' ≥ 1`). -/
theorem lemma_composition_general {n m α β s α' β' s' : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {h : (Fin m → ℝ) → ℝ}
    (hU : IsOpen U)
    (hg : IsPfaffianMap U α β s g)
    (hh : IsPfaffian (Set.univ : Set (Fin m → ℝ)) α' β' s' h)
    (hdeg : 1 ≤ β ∨ 2 ≤ α) :
    IsPfaffian U ((α' + 1) * β + α - 1) (β * β') (m * s + s') (h ∘ g) := by
  by_cases hm : m = 0
  · subst hm
    obtain ⟨c', _⟩ := (isPfaffian_iff _ _ _ _ _).mp hh
    have hα' : 0 < α' := c'.alpha_pos
    have hα_new : 0 < (α' + 1) * β + α - 1 := by
      rcases hdeg with hβ | hα2
      · have h1 : 2 ≤ (α' + 1) * β := by nlinarith
        omega
      · omega
    let c0 : PfaffianChain U ((α' + 1) * β + α - 1) (0 * s + s') :=
      (PfaffianChain.empty hU hα_new).mono le_rfl (0 * s + s')
    rw [isPfaffian_iff]
    refine ⟨c0, (isPfaffianWithChain_iff _ _ _).mpr ⟨C (h Fin.elim0), by simp, fun x _ ↦ ?_⟩⟩
    have hgx : g x = Fin.elim0 := funext fun r ↦ Fin.elim0 r
    simp [evalWithChain_apply, hgx]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hg' : ∀ r : Fin m, ∃ c : PfaffianChain U α s,
        IsPfaffianWithChain c β (fun x ↦ g x r) :=
      fun r ↦ (isPfaffian_iff _ _ _ _ _).mp ((isPfaffianMap_iff _ _ _ _ _).mp hg r)
    choose cs hcs using hg'
    have hα : 0 < α := (cs ⟨0, hm_pos⟩).alpha_pos
    let c_all : PfaffianChain U α (m * s) := PfaffianChain.concatFamily hU hα cs
    have hg_all : ∀ r : Fin m, IsPfaffianWithChain c_all β (fun x ↦ g x r) := fun r ↦
      (hcs r).concatFamily hU hα cs r
    exact lemma_composition_shared_chain hg_all hh hdeg

/-- Boundary counterexample to Lemma 2.8 when `α = 1` and `β = 0`: the formula
`(α' + 1) * β + α - 1` evaluates to `0`, violating `0 < α_new` in Definition 2.1. -/
theorem lemma_composition_counterexample_alpha_one_beta_zero :
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let h : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.exp (x 0)
    IsPfaffianMap (Set.univ : Set (Fin 1 → ℝ)) 1 0 0 g ∧
    IsPfaffian (Set.univ : Set (Fin 1 → ℝ)) 1 1 1 h ∧
    ¬ IsPfaffian (Set.univ : Set (Fin 1 → ℝ))
      ((1 + 1) * 0 + 1 - 1) (0 * 1) (1 * 0 + 1) (h ∘ g) := by
  refine ⟨(isPfaffianMap_iff _ _ _ _ _).mpr fun _ ↦ ?_, example_exp, ?_⟩
  · have h0 := example_polynomial (n := 1) (α := 1) isOpen_univ Nat.one_pos (0 : MvPolynomial _ ℝ)
    simpa using h0
  · intro hpf
    obtain ⟨c, _⟩ := (isPfaffian_iff _ _ _ _ _).mp hpf
    exact absurd c.alpha_pos (by decide)

private noncomputable def affineSubst {n m t : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (Fin m ⊕ Fin t) → MvPolynomial (Fin n ⊕ Fin t) ℝ
  | Sum.inl r => C (b r) + ∑ j : Fin n, C (A r j) * X (Sum.inl j)
  | Sum.inr l => X (Sum.inr l)

private theorem totalDegree_affineSubst_le_one {n m t : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (v : Fin m ⊕ Fin t) :
    (affineSubst (t := t) A b v).totalDegree ≤ 1 := by
  cases v with
  | inl r =>
    simp only [affineSubst]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_sum_le Finset.univ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact (totalDegree_C_mul_le _ _).trans (by simp [MvPolynomial.totalDegree_X])
  | inr l =>
    simp [affineSubst, MvPolynomial.totalDegree_X]

private theorem eval_affineSubst {n m t : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (y : Fin t → ℝ) (v : Fin m ⊕ Fin t) :
    MvPolynomial.eval (Sum.elim x y) (affineSubst A b v) =
      Sum.elim (A.mulVec x + b) y v := by
  cases v with
  | inl r =>
    simp only [affineSubst, map_add, eval_C, map_sum, map_mul, eval_X, Sum.elim_inl,
      Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [add_comm]
  | inr l =>
    simp [affineSubst]

/-- Precompose a global Pfaffian chain `c` on `ℝᵐ` with an affine map `x ↦ A *ᵥ x + b`,
preserving both the chain-degree `α'` and order `s'`. -/
noncomputable def PfaffianChain.compAffine {n m α' s' : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : PfaffianChain (Set.univ : Set (Fin m → ℝ)) α' s') :
    PfaffianChain (Set.univ : Set (Fin n → ℝ)) α' s' where
  isOpen := isOpen_univ
  alpha_pos := c.alpha_pos
  q := fun k x ↦ c.q k (A.mulVec x + b)
  analytic := fun k ↦ by
    let g : (Fin n → ℝ) → (Fin m → ℝ) := fun x ↦ A.mulVec x + b
    have hg : AnalyticOnNhd ℝ g Set.univ := fun x _ ↦
      (A.mulVecLin.toContinuousLinearMap.analyticAt x).add analyticAt_const
    intro x _
    exact (c.analytic k (g x) trivial).comp (hg x trivial)
  chainPoly := fun k j ↦
    ∑ r : Fin m, C (A r j) * aeval (affineSubst (t := k.1 + 1) A b) (c.chainPoly k r)
  chainPoly_deg := fun k j ↦ by
    refine (totalDegree_sum_le Finset.univ _).trans (Finset.sup_le fun r _ ↦ ?_)
    refine (totalDegree_C_mul_le _ _).trans ?_
    refine (totalDegree_aeval_le_mul 1 _ (totalDegree_affineSubst_le_one A b) _).trans ?_
    simpa using c.chainPoly_deg k r
  pderiv_eq := fun k j x _ ↦ by
    let g : (Fin n → ℝ) → (Fin m → ℝ) := fun z ↦ A.mulVec z + b
    have hg_diff : ∀ r : Fin m, DifferentiableAt ℝ (fun z ↦ g z r) x := fun r ↦ by
      have hlin : DifferentiableAt ℝ g x :=
        (A.mulVecLin.toContinuousLinearMap.differentiableAt).add (differentiableAt_const b)
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r).differentiableAt.comp
        x hlin
    have hpd_g : ∀ r : Fin m, partialDeriv (fun z ↦ g z r) j x = A r j := fun r ↦ by
      have hfd : HasFDerivAt g A.mulVecLin.toContinuousLinearMap x :=
        A.mulVecLin.toContinuousLinearMap.hasFDerivAt.add_const b
      have hcomp :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r).hasFDerivAt.comp x hfd
      have hfun : (fun z ↦ g z r) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r) ∘ g := rfl
      rw [partialDeriv_def, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
      change (A.mulVec (Pi.single j 1)) r = A r j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hcomp_pd : partialDeriv (fun z ↦ c.q k (g z)) j x =
        ∑ r : Fin m, partialDeriv (c.q k) r (g x) * partialDeriv (fun z ↦ g z r) j x :=
      partialDeriv_comp (c.differentiableAt k trivial) hg_diff j
    rw [hcomp_pd]
    simp only [evalPrefixChain_apply, map_sum, map_mul, eval_C]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hpd_g r, mul_comm, c.pderiv_eq k r (g x) trivial, evalPrefixChain_apply, eval_aeval_eq]
    congr 1
    refine congrArg (fun f ↦ MvPolynomial.eval f (c.chainPoly k r)) (funext fun v ↦ ?_)
    exact (eval_affineSubst A b x (fun l : Fin (k.1 + 1) ↦ c.q ⟨l.1, by omega⟩ (g x)) v).symm

@[simp]
theorem PfaffianChain.compAffine_q {n m α' s' : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : PfaffianChain (Set.univ : Set (Fin m → ℝ)) α' s') (k : Fin s') (x : Fin n → ℝ) :
    (c.compAffine A b).q k x = c.q k (A.mulVec x + b) := by
  rfl

/-- Corollary of Lemma 2.8: The Pfaffian class `Pfaff_{α', β', s'}` is invariant under affine
changes of coordinates `x ↦ A *ᵥ x + b`. -/
theorem isPfaffian_comp_affine {n m α' β' s' : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {h : (Fin m → ℝ) → ℝ} (hh : IsPfaffian (Set.univ : Set (Fin m → ℝ)) α' β' s' h) :
    IsPfaffian (Set.univ : Set (Fin n → ℝ)) α' β' s' (fun x ↦ h (A.mulVec x + b)) := by
  obtain ⟨c, hc⟩ := (isPfaffian_iff _ _ _ _ _).mp hh
  obtain ⟨H, hHdeg, hHeq⟩ := (isPfaffianWithChain_iff _ _ _).mp hc
  rw [isPfaffian_iff]
  refine ⟨c.compAffine A b, (isPfaffianWithChain_iff _ _ _).mpr
    ⟨aeval (affineSubst (t := s') A b) H,
      (totalDegree_aeval_le_mul 1 _ (totalDegree_affineSubst_le_one A b) H).trans (by simpa),
      fun x _ ↦ ?_⟩⟩
  rw [hHeq (A.mulVec x + b) trivial, evalWithChain_apply, evalWithChain_apply, eval_aeval_eq]
  refine congrArg (fun f ↦ MvPolynomial.eval f H) (funext fun v ↦ ?_)
  exact (eval_affineSubst A b x (fun l : Fin s' ↦ c.q l (A.mulVec x + b)) v).symm

end Papers.arxiv_2607_29267
