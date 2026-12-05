module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Gregory Cousins, Haitz
   Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia, "Every Feedforward Neural Network
   Definable in an o-Minimal Structure Has Finite Sample Complexity", arXiv:2605.07097 (v1),
   https://arxiv.org/abs/2605.07097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07097.PfaffianAndActivations
public import PaperLib.Analysis.AnalyticOMinimality.WilkieExponential
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Definability and Pfaffian Complexity of Modern Activation Functions

Formalizes Proposition 4.5 (`prop:modern_activations_definable__compressed`) and Proposition B.6
(`prop:modern_activations_definable`, parts `(i)`–`(x)`) of Kratsios, Cousins, Sáez de Ocáriz
Borde, Kim, and Brugiapaglia (`arXiv:2605.07097v1`), establishing Pfaffian chain formats `(q, D, d)`
and o-minimal definability in `ℝ_alg`, `ℝ_an`, `ℝ_pfaff`, `ℝ_exp`, and `ℝ_{an,exp}` for modern
neural-network activation functions and their coordinatewise vector extensions.

## Main declarations

- **Coordinatewise application**: `coordwiseActivation`, `isDefinableMap_coordwiseActivation`,
  `isDefinableMap_coordwiseActivation_univ`.
- **Sigmoid, tanh, and softplus (`(i)`–`(iii)`)**: `sigmoidActivation`, `tanhActivation`,
  `softplusActivation`, `isPfaffianFunOfFormat_{sigmoid,tanh,softplus}`,
  `{sigmoid,tanh,softplus}_definable`.
- **Piecewise-polynomial & semialgebraic activations (`(iv)`)**: `IsSemialgebraicPartition`,
  `piecewisePolynomialMap`, `piecewise_polynomial_map_definable`, `reluActivation`,
  `leakyReluActivation`, `preluActivation`, `reluPowActivation`, `hardThresholdActivation`,
  `hardTanhActivation`, `hardSigmoidActivation`, `finiteKnotInterval`,
  `finiteKnotSplineActivation`, and their `*_definable` theorems.
- **ELU, SELU, GELU, `GELU_tanh`, Swish, SwiGLU, Softsign, Mish (`(v)`–`(x)`)**: `eluActivation`,
  `jointEluActivation`, `seluActivation`, `gaussianCDF`, `geluActivation`, `analyticAt_erf`,
  `geluTanhConst`, `geluTanhActivation`, `swishActivation`, `jointSwishActivation`,
  `swishPosDomain`, `swigluActivation`, `jointSwigluActivation`, `swigluPosDomain`,
  `softsignActivation`, `mishActivation`, and their Pfaffian / `*_definable` theorems.
- **Compressed Section 4.1 proposition**: `compressed_modern_activations_definable`.

## Source correspondence

- `00___arxiv.tex` (`arXiv:2605.07097v1`):
  - `\label{prop:modern_activations_definable__compressed}` (`L661-667`):
    `compressed_modern_activations_definable`.
  - `\label{prop:modern_activations_definable}` (`L1968-2123`, proofs `L2125-2564`):
    parts `(i)`–`(x)` correspond in order to sections 2–7 below.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_07097

open Set Finset Function Filter Topology MeasureTheory intervalIntegral
open Real (OMinimalStructure anExpOMinimalStructure expOMinimalStructure)

/-! ### Internal Polynomial, Calculus, Pfaffian Chain, and O-Minimal Helpers -/

private lemma td_C_le {σ : Type*} (c : ℝ) (d : ℕ) :
    (MvPolynomial.C c : MvPolynomial σ ℝ).totalDegree ≤ d := by simp [MvPolynomial.totalDegree_C]

private lemma td_X_le {σ : Type*} (s : σ) :
    (MvPolynomial.X s : MvPolynomial σ ℝ).totalDegree ≤ 1 := le_of_eq (MvPolynomial.totalDegree_X s)

private lemma td_add_le {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

private lemma td_mul_le {σ : Type*} {p q : MvPolynomial σ ℝ} {d₁ d₂ : ℕ}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) : (p * q).totalDegree ≤ d₁ + d₂ :=
  (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)

private lemma td_neg_le {σ : Type*} {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) : (-p).totalDegree ≤ d := by
  rw [show -p = MvPolynomial.C (-1 : ℝ) * p by simp]; simpa using td_mul_le (td_C_le (-1 : ℝ) 0) hp

private lemma td_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d :=
  sub_eq_add_neg p q ▸ td_add_le hp (td_neg_le hq)

private lemma td_pow_le {σ : Type*} {p : MvPolynomial σ ℝ} (k : ℕ) {d : ℕ}
    (hp : p.totalDegree ≤ d) : (p ^ k).totalDegree ≤ k * d :=
  (MvPolynomial.totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

private lemma forall_fin2_iff {P : Fin 2 → Prop} : (∀ j : Fin 2, P j) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩,
    fun ⟨h0, h1⟩ j ↦ Fin.cases h0 (fun j' ↦ by rw [Subsingleton.elim j' 0]; exact h1) j⟩

private lemma forall_fin3_iff {P : Fin 3 → Prop} : (∀ j : Fin 3, P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦
    Fin.cases h0 (Fin.cases h1 (fun j' ↦ by rw [Subsingleton.elim j' 0]; exact h2)) j⟩

private lemma pairwise_disjoint_fin2 {α : Type*} {A : Fin 2 → Set α}
    (h01 : Disjoint (A 0) (A 1)) : Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)) := by
  intro i j hij; revert i j; rw [forall_fin2_iff]
  exact ⟨forall_fin2_iff.mpr ⟨fun h ↦ (h rfl).elim, fun _ ↦ h01⟩,
    forall_fin2_iff.mpr ⟨fun _ ↦ h01.symm, fun h ↦ (h rfl).elim⟩⟩

private lemma pairwise_disjoint_fin3 {α : Type*} {A : Fin 3 → Set α}
    (h01 : Disjoint (A 0) (A 1)) (h02 : Disjoint (A 0) (A 2)) (h12 : Disjoint (A 1) (A 2)) :
    Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)) := by
  intro i j hij; revert i j; rw [forall_fin3_iff]
  exact ⟨forall_fin3_iff.mpr ⟨fun h ↦ (h rfl).elim, fun _ ↦ h01, fun _ ↦ h02⟩,
    forall_fin3_iff.mpr ⟨fun _ ↦ h01.symm, fun h ↦ (h rfl).elim, fun _ ↦ h12⟩,
    forall_fin3_iff.mpr ⟨fun _ ↦ h02.symm, fun _ ↦ h12.symm, fun h ↦ (h rfl).elim⟩⟩

private lemma isPfaffianFunOfFormat_of_chain_one_fin1 {D d : ℕ} {U : Set (Fin 1 → ℝ)}
    {g : (Fin 1 → ℝ) → ℝ} (hUo : IsOpen U) (f₀ : (Fin 1 → ℝ) → ℝ)
    (hf₀ : AnalyticOnNhd ℝ f₀ U) (P : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ)
    (hP_deg : P.totalDegree ≤ D)
    (hP_deriv : ∀ x ∈ U, HasDerivAt (fun t : ℝ ↦ f₀ (Function.update x 0 t))
      (MvPolynomial.eval (Sum.elim x (fun _ : Fin 1 ↦ f₀ x)) P) (x 0))
    (Q : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) (hQ_deg : Q.totalDegree ≤ d)
    (hQ_eq : ∀ x ∈ U, g x = MvPolynomial.eval (Sum.elim x (fun _ : Fin 1 ↦ f₀ x)) Q) :
    Real.IsPfaffianFunOfFormat 1 D d U g := by
  rw [Real.isPfaffianFunOfFormat_iff]
  refine ⟨![f₀], Real.isPfaffianChain_iff.mpr
    ⟨hUo, fun i ↦ by rw [Subsingleton.elim i 0]; exact hf₀, fun i j ↦ ?_⟩,
    Q, hQ_deg, fun x hx ↦ ?_⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    refine ⟨P, hP_deg, fun x hx ↦ (hP_deriv x hx).congr_deriv ?_⟩
    refine congrArg (fun v ↦ MvPolynomial.eval v P) (funext fun s ↦ ?_)
    rcases s with _ | k; · rfl
    · rw [Subsingleton.elim k 0]; rfl
  · rw [hQ_eq x hx]
    refine congrArg (fun v ↦ MvPolynomial.eval v Q) (funext fun s ↦ ?_)
    rcases s with _ | k; · rfl
    · rw [Subsingleton.elim k 0]; rfl

private lemma isPfaffianFunOfFormat_of_chain_two {n D d : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hUo : IsOpen U) (f₀ f₁ : (Fin n → ℝ) → ℝ)
    (hf₀ : AnalyticOnNhd ℝ f₀ U) (hf₁ : AnalyticOnNhd ℝ f₁ U)
    (P₀ : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℝ) (P₁ : Fin n → MvPolynomial (Fin n ⊕ Fin 2) ℝ)
    (hP₀_deg : ∀ j, (P₀ j).totalDegree ≤ D) (hP₁_deg : ∀ j, (P₁ j).totalDegree ≤ D)
    (hP₀_deriv : ∀ j, ∀ x ∈ U, HasDerivAt (fun t : ℝ ↦ f₀ (Function.update x j t))
      (MvPolynomial.eval (Sum.elim x (fun _ : Fin 1 ↦ f₀ x)) (P₀ j)) (x j))
    (hP₁_deriv : ∀ j, ∀ x ∈ U, HasDerivAt (fun t : ℝ ↦ f₁ (Function.update x j t))
      (MvPolynomial.eval (Sum.elim x ![f₀ x, f₁ x]) (P₁ j)) (x j))
    (Q : MvPolynomial (Fin n ⊕ Fin 2) ℝ) (hQ_deg : Q.totalDegree ≤ d)
    (hQ_eq : ∀ x ∈ U, g x = MvPolynomial.eval (Sum.elim x ![f₀ x, f₁ x]) Q) :
    Real.IsPfaffianFunOfFormat 2 D d U g := by
  rw [Real.isPfaffianFunOfFormat_iff]
  refine ⟨![f₀, f₁], Real.isPfaffianChain_iff.mpr
    ⟨hUo, fun i ↦ Fin.cases hf₀ (fun i' ↦ by rw [Subsingleton.elim i' 0]; exact hf₁) i,
      fun i j ↦ ?_⟩, Q, hQ_deg, fun x hx ↦ ?_⟩
  · refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine ⟨P₀ j, hP₀_deg j, fun x hx ↦ (hP₀_deriv j x hx).congr_deriv ?_⟩
      refine congrArg (fun v ↦ MvPolynomial.eval v (P₀ j)) (funext fun s ↦ ?_)
      rcases s with _ | k; · rfl
      · rw [Subsingleton.elim k 0]; rfl
    · rw [Subsingleton.elim i' 0]
      refine ⟨P₁ j, hP₁_deg j, fun x hx ↦ (hP₁_deriv j x hx).congr_deriv ?_⟩
      refine congrArg (fun v ↦ MvPolynomial.eval v (P₁ j)) (funext fun s ↦ ?_)
      rcases s with _ | k; · rfl
      · exact Fin.cases rfl (fun k' ↦ by rw [Subsingleton.elim k' 0]; rfl) k
  · rw [hQ_eq x hx]
    refine congrArg (fun v ↦ MvPolynomial.eval v Q) (funext fun s ↦ ?_)
    rcases s with _ | k; · rfl
    · exact Fin.cases rfl (fun k' ↦ by rw [Subsingleton.elim k' 0]; rfl) k

private lemma isPfaffianFunOfFormat_of_chain_two_fin1 {D d : ℕ} {U : Set (Fin 1 → ℝ)}
    {g : (Fin 1 → ℝ) → ℝ} (hUo : IsOpen U) (f₀ f₁ : (Fin 1 → ℝ) → ℝ)
    (hf₀ : AnalyticOnNhd ℝ f₀ U) (hf₁ : AnalyticOnNhd ℝ f₁ U)
    (P₀ : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) (P₁ : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ)
    (hP₀_deg : P₀.totalDegree ≤ D) (hP₁_deg : P₁.totalDegree ≤ D)
    (hP₀_deriv : ∀ x ∈ U, HasDerivAt (fun t : ℝ ↦ f₀ (Function.update x 0 t))
      (MvPolynomial.eval (Sum.elim x (fun _ : Fin 1 ↦ f₀ x)) P₀) (x 0))
    (hP₁_deriv : ∀ x ∈ U, HasDerivAt (fun t : ℝ ↦ f₁ (Function.update x 0 t))
      (MvPolynomial.eval (Sum.elim x ![f₀ x, f₁ x]) P₁) (x 0))
    (Q : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) (hQ_deg : Q.totalDegree ≤ d)
    (hQ_eq : ∀ x ∈ U, g x = MvPolynomial.eval (Sum.elim x ![f₀ x, f₁ x]) Q) :
    Real.IsPfaffianFunOfFormat 2 D d U g :=
  isPfaffianFunOfFormat_of_chain_two hUo f₀ f₁ hf₀ hf₁ (fun _ ↦ P₀) (fun _ ↦ P₁)
    (fun _ ↦ hP₀_deg) (fun _ ↦ hP₁_deg)
    (fun j x hx ↦ by rw [Subsingleton.elim j 0]; exact hP₀_deriv x hx)
    (fun j x hx ↦ by rw [Subsingleton.elim j 0]; exact hP₁_deriv x hx) Q hQ_deg hQ_eq

private lemma analyticAt_coord {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    AnalyticAt ℝ (fun y : Fin n → ℝ ↦ y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).analyticAt x

private lemma analyticAt_real_tanh (c : ℝ) : AnalyticAt ℝ Real.tanh c := by
  rw [show Real.tanh = fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))
    from funext Real.tanh_eq]
  exact ((analyticAt_id.rexp').sub (analyticAt_id.neg.rexp')).div
    ((analyticAt_id.rexp').add (analyticAt_id.neg.rexp'))
    (add_pos (Real.exp_pos c) (Real.exp_pos (-c))).ne'

private lemma hasDerivAt_exp_neg_mul (a t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(a * t))) (-a * Real.exp (-(a * t₀))) t₀ := by
  have hd : HasDerivAt (fun t : ℝ ↦ -(a * t)) (-a) t₀ :=
    ((hasDerivAt_id t₀).const_mul a).neg.congr_deriv (by ring)
  exact hd.exp.congr_deriv (by ring)

private lemma hasDerivAt_inv_one_add_exp_neg_mul (a t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / (1 + Real.exp (-(a * t))))
      (a * Real.exp (-(a * t₀)) * (1 / (1 + Real.exp (-(a * t₀)))) ^ 2) t₀ := by
  have hden : 1 + Real.exp (-(a * t₀)) ≠ 0 := (add_pos one_pos (Real.exp_pos _)).ne'
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-(a * t))) (-a * Real.exp (-(a * t₀))) t₀ :=
    (hasDerivAt_exp_neg_mul a t₀).const_add 1
  have hinv := (hd.inv hden).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ one_div (1 + Real.exp (-(a * t))))
  refine hinv.congr_deriv ?_; field_simp [hden]

private lemma isPfaffianFunOfFormat_exp_sig {n d : ℕ} (iu iv : Fin n) (hne : iu ≠ iv)
    {g : (Fin n → ℝ) → ℝ} (Q : MvPolynomial (Fin n ⊕ Fin 2) ℝ) (hQ_deg : Q.totalDegree ≤ d)
    (hQ_eq : ∀ z ∈ ({z : Fin n → ℝ | 0 < z iv} : Set (Fin n → ℝ)),
      g z = MvPolynomial.eval (Sum.elim z ![Real.exp (-(z iv * z iu)),
        1 / (1 + Real.exp (-(z iv * z iu)))]) Q) :
    Real.IsPfaffianFunOfFormat 2 4 d {z : Fin n → ℝ | 0 < z iv} g := by
  classical
  let U : Set (Fin n → ℝ) := {z | 0 < z iv}
  let f₀ : (Fin n → ℝ) → ℝ := fun z ↦ Real.exp (-(z iv * z iu))
  let f₁ : (Fin n → ℝ) → ℝ := fun z ↦ 1 / (1 + Real.exp (-(z iv * z iu)))
  have hf₀_an : AnalyticOnNhd ℝ f₀ U := fun z _ ↦
    ((analyticAt_coord iv z).mul (analyticAt_coord iu z)).neg.rexp'.congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hf₁_an : AnalyticOnNhd ℝ f₁ U := fun z hz ↦
    (analyticAt_const.div ((analyticAt_const (v := (1 : ℝ))).add (hf₀_an z hz))
      (add_pos one_pos (Real.exp_pos _)).ne').congr (Eventually.of_forall fun _ ↦ rfl)
  let P₀ : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℝ := fun j ↦
    if j = iu then -(MvPolynomial.X (Sum.inl iv) * MvPolynomial.X (Sum.inr 0))
    else if j = iv then -(MvPolynomial.X (Sum.inl iu) * MvPolynomial.X (Sum.inr 0)) else 0
  let P₁ : Fin n → MvPolynomial (Fin n ⊕ Fin 2) ℝ := fun j ↦
    if j = iu then
      MvPolynomial.X (Sum.inl iv) * MvPolynomial.X (Sum.inr 0) * (MvPolynomial.X (Sum.inr 1)) ^ 2
    else if j = iv then
      MvPolynomial.X (Sum.inl iu) * MvPolynomial.X (Sum.inr 0) * (MvPolynomial.X (Sum.inr 1)) ^ 2
    else 0
  refine isPfaffianFunOfFormat_of_chain_two (isOpen_lt continuous_const (continuous_apply iv))
    f₀ f₁ hf₀_an hf₁_an P₀ P₁ (fun j ↦ ?_) (fun j ↦ ?_) (fun j z _ ↦ ?_) (fun j z _ ↦ ?_)
    Q hQ_deg hQ_eq
  · dsimp only [P₀]; split_ifs
    all_goals first | exact (td_neg_le (td_mul_le (td_X_le _) (td_X_le _))).trans (by decide) | simp
  · dsimp only [P₁]; split_ifs
    all_goals first
      | exact td_mul_le (td_mul_le (td_X_le _) (td_X_le _)) (td_pow_le 2 (td_X_le _)) | simp
  · dsimp only [P₀]; split_ifs with hju hjv
    · subst hju
      rw [show (fun t : ℝ ↦ f₀ (Function.update z j t)) = fun t ↦ Real.exp (-(z iv * t)) by
        ext t; simp [f₀, Function.update_of_ne hne.symm]]
      refine (hasDerivAt_exp_neg_mul (z iv) (z j)).congr_deriv ?_; simp [f₀]
    · subst hjv
      rw [show (fun t : ℝ ↦ f₀ (Function.update z j t)) = fun t ↦ Real.exp (-(z iu * t)) by
        ext t; simp [f₀, Function.update_of_ne hne, mul_comm]]
      refine (hasDerivAt_exp_neg_mul (z iu) (z j)).congr_deriv ?_; simp [f₀, mul_comm]
    · rw [show (fun t : ℝ ↦ f₀ (Function.update z j t)) = fun _ ↦ f₀ z by
        ext t; simp [f₀, Function.update_of_ne (Ne.symm hju), Function.update_of_ne (Ne.symm hjv)]]
      simpa using hasDerivAt_const (z j) (f₀ z)
  · dsimp only [P₁]; split_ifs with hju hjv
    · subst hju
      rw [show (fun t : ℝ ↦ f₁ (Function.update z j t)) = fun t ↦ 1 / (1 + Real.exp (-(z iv * t)))
        by ext t; simp [f₁, Function.update_of_ne hne.symm]]
      refine (hasDerivAt_inv_one_add_exp_neg_mul (z iv) (z j)).congr_deriv ?_
      simp [f₀, f₁, mul_assoc]
    · subst hjv
      rw [show (fun t : ℝ ↦ f₁ (Function.update z j t)) = fun t ↦ 1 / (1 + Real.exp (-(z iu * t)))
        by ext t; simp [f₁, Function.update_of_ne hne, mul_comm]]
      refine (hasDerivAt_inv_one_add_exp_neg_mul (z iu) (z j)).congr_deriv ?_
      simp [f₀, f₁, mul_comm, mul_assoc]
    · rw [show (fun t : ℝ ↦ f₁ (Function.update z j t)) = fun _ ↦ f₁ z by
        ext t; simp [f₁, Function.update_of_ne (Ne.symm hju), Function.update_of_ne (Ne.symm hjv)]]
      simpa using hasDerivAt_const (z j) (f₁ z)

private abbrev pfaffStr : OMinimalStructure :=
  Real.pfaffianClosureMin Real.semialgebraicOMinimalStructure

private lemma hU_exp (n : ℕ) : expOMinimalStructure.IsDefinable (Set.univ : Set (Fin n → ℝ)) :=
  OMinimalStructure.IsDefinable.univ expOMinimalStructure n

private lemma exp_and_anExp {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : expOMinimalStructure.IsDefinableFun Set.univ f) :
    expOMinimalStructure.IsDefinableFun Set.univ f ∧
      anExpOMinimalStructure.IsDefinableFun Set.univ f :=
  ⟨hf, isDefinableFun_of_le Real.expOMinimalStructure_le_anExp hf⟩

private lemma pfaff_and_exp_of_format {q D d : ℕ} {f : (Fin 1 → ℝ) → ℝ}
    (hpf : Real.IsPfaffianFunOfFormat q D d Set.univ f)
    (hexp : expOMinimalStructure.IsDefinableFun Set.univ f) :
    Real.IsPfaffianFunOfFormat q D d Set.univ f ∧
      pfaffStr.IsDefinableFun Set.univ f ∧
      expOMinimalStructure.IsDefinableFun Set.univ f ∧
      anExpOMinimalStructure.IsDefinableFun Set.univ f :=
  ⟨hpf, isDefinableFun_pfaffianClosureMin_of_isPfaffianFunOfFormat
    (OMinimalStructure.IsDefinable.univ _ 1) hpf, exp_and_anExp hexp⟩

private lemma isDefinableFun_exp_comp_exp {n : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : expOMinimalStructure.IsDefinableFun U g) :
    expOMinimalStructure.IsDefinableFun U (fun x ↦ Real.exp (g x)) :=
  (isDefinableFun_exp_expOMinimalStructure.comp_map
    ⟨hg.definable_domain, fun _ ↦ hg⟩ (Set.mapsTo_univ _ _)).congr fun _ _ ↦ rfl

private lemma isDefinableFun_log_comp_exp {n : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : expOMinimalStructure.IsDefinableFun U g)
    (hpos : ∀ x ∈ U, 0 < g x) :
    expOMinimalStructure.IsDefinableFun U (fun x ↦ Real.log (g x)) :=
  (Real.isDefinableFun_log_expOMinimalStructure.comp_map
    ⟨hg.definable_domain, fun _ ↦ hg⟩ (fun x hx ↦ hpos x hx)).congr fun _ _ ↦ rfl

private lemma isDefinableFun_comp1_exp {f h : (Fin 1 → ℝ) → ℝ}
    (hf : expOMinimalStructure.IsDefinableFun Set.univ f)
    (hh : expOMinimalStructure.IsDefinableFun Set.univ h) :
    expOMinimalStructure.IsDefinableFun Set.univ (fun x ↦ f (fun _ ↦ h x)) :=
  (hf.comp_map ⟨hh.definable_domain, fun _ ↦ hh⟩ (Set.mapsTo_univ _ _)).congr fun _ _ ↦ rfl

private lemma isDefinableFun_snoc_exp {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : expOMinimalStructure.IsDefinableFun Set.univ f) (β : ℝ) :
    expOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin n → ℝ ↦ f (Fin.snoc x β)) := by
  have hmap : expOMinimalStructure.IsDefinableMap Set.univ (fun x : Fin n → ℝ ↦ Fin.snoc x β) :=
    ⟨hU_exp n, Fin.lastCases (by simpa using OMinimalStructure.IsDefinableFun.const (hU_exp n) β)
      (fun i ↦ by simpa using OMinimalStructure.IsDefinableFun.proj (hU_exp n) i)⟩
  exact (hf.comp_map hmap (Set.mapsTo_univ _ _)).congr fun _ _ ↦ rfl

/-! ### 1. Coordinatewise Vector Extension of Scalar Activations -/

/-- Coordinatewise application `σ• : ℝ^m → ℝ^m`, `(σ•(x))_i = σ(x_i)`, of a scalar activation
`σ : ℝ → ℝ`. -/
def coordwiseActivation (σ : ℝ → ℝ) (m : ℕ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ σ (x i)

lemma coordwiseActivation_def (σ : ℝ → ℝ) (m : ℕ) (x : Fin m → ℝ) :
    coordwiseActivation σ m x = fun i ↦ σ (x i) := by rfl

@[simp]
theorem coordwiseActivation_apply (σ : ℝ → ℝ) (m : ℕ) (x : Fin m → ℝ) (i : Fin m) :
    coordwiseActivation σ m x i = σ (x i) := by rfl

/-- Coordinatewise application `σ•` preserves `S`-definability on product domains
`{x | ∀ i, x i ∈ U₀}` whenever `σ` is `S`-definable on `U₀`. -/
theorem isDefinableMap_coordwiseActivation {S : OMinimalStructure} {U₀ : Set ℝ} {σ : ℝ → ℝ}
    (m : ℕ) (hσ : S.IsDefinableFun {v : Fin 1 → ℝ | v 0 ∈ U₀} (fun v ↦ σ (v 0))) :
    S.IsDefinableMap {x : Fin m → ℝ | ∀ i : Fin m, x i ∈ U₀} (coordwiseActivation σ m) := by
  let U₁ : Set (Fin 1 → ℝ) := {v | v 0 ∈ U₀}
  have hU₁ : S.IsDefinable U₁ := hσ.definable_domain
  let U : Set (Fin m → ℝ) := {x | ∀ i : Fin m, x i ∈ U₀}
  have hU : S.IsDefinable U := by
    refine (OMinimalStructure.IsDefinable.iInter_fin fun i : Fin m ↦
      hU₁.preimage_coord (fun _ : Fin 1 ↦ i)).of_eq ?_
    ext x; simp [U, U₁]
  refine ⟨hU, fun i ↦ ?_⟩
  have hproj : S.IsDefinableMap U (fun x : Fin m → ℝ ↦ fun _ : Fin 1 ↦ x i) :=
    ⟨hU, fun _ ↦ OMinimalStructure.IsDefinableFun.proj hU i⟩
  exact (hσ.comp_map hproj (fun x hx ↦ hx i)).congr fun _ _ ↦ rfl

/-- Coordinatewise application `σ• : ℝ^m → ℝ^m` of a globally `S`-definable scalar activation `σ`
is globally `S`-definable on `ℝ^m`. -/
theorem isDefinableMap_coordwiseActivation_univ {S : OMinimalStructure} {σ : ℝ → ℝ} (m : ℕ)
    (hσ : S.IsDefinableFun Set.univ (fun v : Fin 1 → ℝ ↦ σ (v 0))) :
    S.IsDefinableMap Set.univ (coordwiseActivation σ m) := by
  have hσ' : S.IsDefinableFun {v : Fin 1 → ℝ | v 0 ∈ (Set.univ : Set ℝ)} (fun v ↦ σ (v 0)) :=
    hσ.mono (OMinimalStructure.IsDefinable.univ S 1) (Set.subset_univ _)
  have hmap := isDefinableMap_coordwiseActivation (U₀ := Set.univ) m hσ'
  have huniv : ({x : Fin m → ℝ | ∀ i : Fin m, x i ∈ (Set.univ : Set ℝ)} : Set (Fin m → ℝ)) =
      Set.univ := by ext x; simp
  rwa [huniv] at hmap

/-! ### 2. Logistic Sigmoid, Hyperbolic Tangent, and Softplus (Prop B.6 (i)–(iii)) -/

/-- Logistic sigmoid activation `σ(x) = 1 / (1 + e^{-x})`. -/
def sigmoidActivation (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

lemma sigmoidActivation_def (x : ℝ) : sigmoidActivation x = 1 / (1 + Real.exp (-x)) := by rfl

theorem sigmoidActivation_pos (x : ℝ) : 0 < sigmoidActivation x := by
  rw [sigmoidActivation_def]; exact div_pos one_pos (add_pos one_pos (Real.exp_pos (-x)))

theorem sigmoidActivation_lt_one (x : ℝ) : sigmoidActivation x < 1 := by
  rw [sigmoidActivation_def, div_lt_one (add_pos one_pos (Real.exp_pos (-x)))]
  linarith [Real.exp_pos (-x)]

theorem hasDerivAt_sigmoidActivation (x : ℝ) :
    HasDerivAt sigmoidActivation (sigmoidActivation x * (1 - sigmoidActivation x)) x := by
  have hden : 1 + Real.exp (-x) ≠ 0 := (add_pos one_pos (Real.exp_pos (-x))).ne'
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_add 1
  have hinv := (hd.inv hden).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ one_div (1 + Real.exp (-t)))
  refine hinv.congr_deriv ?_; rw [sigmoidActivation_def]; field_simp [hden]; ring

/-- **Proposition B.6 (i) (Pfaffianity of Logistic Sigmoid).** `σ(x) = 1 / (1 + e^{-x})` is
Pfaffian on `ℝ` of format `(1, 2, 1)`. -/
theorem isPfaffianFunOfFormat_sigmoid :
    Real.IsPfaffianFunOfFormat 1 2 1 (Set.univ : Set (Fin 1 → ℝ))
      (fun x ↦ sigmoidActivation (x 0)) := by
  let f₀ : (Fin 1 → ℝ) → ℝ := fun x ↦ sigmoidActivation (x 0)
  have hf₀_an : AnalyticOnNhd ℝ f₀ Set.univ := fun x _ ↦
    (analyticAt_const.div ((analyticAt_const (v := (1 : ℝ))).add
      ((analyticAt_coord 0 x).neg.rexp'))
      (add_pos one_pos (Real.exp_pos (-x 0))).ne').congr (Eventually.of_forall fun _ ↦ rfl)
  let P : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ :=
    MvPolynomial.X (Sum.inr 0) - (MvPolynomial.X (Sum.inr 0)) ^ 2
  refine isPfaffianFunOfFormat_of_chain_one_fin1 isOpen_univ f₀ hf₀_an P
    (td_sub_le ((td_X_le _).trans (by decide)) (td_pow_le 2 (td_X_le _)))
    (fun x _ ↦ ?_) (MvPolynomial.X (Sum.inr 0)) (td_X_le _) (fun x _ ↦ by simp [f₀])
  rw [show (fun t : ℝ ↦ f₀ (Function.update x 0 t)) = sigmoidActivation by ext t; simp [f₀]]
  refine (hasDerivAt_sigmoidActivation (x 0)).congr_deriv ?_
  simp only [P, map_sub, map_pow, MvPolynomial.eval_X, Sum.elim_inr, f₀]; ring

/-- **Proposition B.6 (i) (Definability of Logistic Sigmoid).** `sigmoidActivation` is Pfaffian of
format `(1, 2, 1)` on `ℝ` and definable in `ℝ_pfaff`, `ℝ_exp`, and `ℝ_{an,exp}`. -/
theorem sigmoid_definable :
    Real.IsPfaffianFunOfFormat 1 2 1 (Set.univ : Set (Fin 1 → ℝ))
        (fun x ↦ sigmoidActivation (x 0)) ∧
      (Real.pfaffianClosureMin Real.semialgebraicOMinimalStructure).IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ sigmoidActivation (x 0)) ∧
      Real.expOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ sigmoidActivation (x 0)) ∧
      Real.anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ sigmoidActivation (x 0)) :=
  pfaff_and_exp_of_format isPfaffianFunOfFormat_sigmoid
    (((OMinimalStructure.IsDefinableFun.const (hU_exp 1) 1).div
      ((OMinimalStructure.IsDefinableFun.const (hU_exp 1) 1).add
        (isDefinableFun_exp_comp_exp (OMinimalStructure.IsDefinableFun.proj (hU_exp 1) 0).neg))
      (fun x _ ↦ (add_pos one_pos (Real.exp_pos (-x 0))).ne')).congr fun _ _ ↦ rfl)

/-- Hyperbolic tangent activation `tanh(x)`. -/
def tanhActivation (x : ℝ) : ℝ := Real.tanh x

lemma tanhActivation_def (x : ℝ) : tanhActivation x = Real.tanh x := by rfl

theorem tanhActivation_eq_exp (x : ℝ) :
    tanhActivation x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [tanhActivation_def, Real.tanh_eq]
  have hd1 : Real.exp x + Real.exp (-x) ≠ 0 := (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).ne'
  have hd2 : Real.exp (2 * x) + 1 ≠ 0 := (add_pos (Real.exp_pos (2 * x)) one_pos).ne'
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add, two_mul]
  have h0 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_eq_div_iff hd1 hd2, h2]; linear_combination -2 * Real.exp x * h0

theorem hasDerivAt_tanhActivation (x : ℝ) :
    HasDerivAt tanhActivation (1 - tanhActivation x ^ 2) x :=
  (Real.hasDerivAt_tanh x).congr_deriv (Real.one_sub_tanh_sq x).symm

/-- **Proposition B.6 (ii) (Pfaffianity of Hyperbolic Tangent).** `tanh` is Pfaffian on `ℝ` of
format `(1, 2, 1)`. -/
theorem isPfaffianFunOfFormat_tanh :
    Real.IsPfaffianFunOfFormat 1 2 1 (Set.univ : Set (Fin 1 → ℝ))
      (fun x ↦ tanhActivation (x 0)) := by
  let f₀ : (Fin 1 → ℝ) → ℝ := fun x ↦ tanhActivation (x 0)
  have hf₀_an : AnalyticOnNhd ℝ f₀ Set.univ := fun x _ ↦
    ((analyticAt_real_tanh (x 0)).comp (x := x) (analyticAt_coord 0 x)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  let P : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := 1 - (MvPolynomial.X (Sum.inr 0)) ^ 2
  refine isPfaffianFunOfFormat_of_chain_one_fin1 isOpen_univ f₀ hf₀_an P
    (td_sub_le (by simp) (td_pow_le 2 (td_X_le _)))
    (fun x _ ↦ ?_) (MvPolynomial.X (Sum.inr 0)) (td_X_le _) (fun x _ ↦ by simp [f₀])
  rw [show (fun t : ℝ ↦ f₀ (Function.update x 0 t)) = tanhActivation by ext t; simp [f₀]]
  refine (hasDerivAt_tanhActivation (x 0)).congr_deriv ?_; simp [P, f₀]

/-- **Proposition B.6 (ii) (Definability of Hyperbolic Tangent).** `tanhActivation` is Pfaffian of
format `(1, 2, 1)` on `ℝ` and definable in `ℝ_pfaff`, `ℝ_exp`, and `ℝ_{an,exp}`. -/
theorem tanh_definable :
    Real.IsPfaffianFunOfFormat 1 2 1 (Set.univ : Set (Fin 1 → ℝ))
        (fun x ↦ tanhActivation (x 0)) ∧
      (Real.pfaffianClosureMin Real.semialgebraicOMinimalStructure).IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ tanhActivation (x 0)) ∧
      Real.expOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ tanhActivation (x 0)) ∧
      Real.anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ tanhActivation (x 0)) := by
  have he2 : expOMinimalStructure.IsDefinableFun Set.univ
      (fun x : Fin 1 → ℝ ↦ Real.exp (2 * x 0)) :=
    isDefinableFun_exp_comp_exp ((OMinimalStructure.IsDefinableFun.const (hU_exp 1) 2).mul
      (OMinimalStructure.IsDefinableFun.proj (hU_exp 1) 0))
  exact pfaff_and_exp_of_format isPfaffianFunOfFormat_tanh
    (((he2.sub (OMinimalStructure.IsDefinableFun.const (hU_exp 1) 1)).div
      (he2.add (OMinimalStructure.IsDefinableFun.const (hU_exp 1) 1))
      (fun x _ ↦ (add_pos (Real.exp_pos (2 * x 0)) one_pos).ne')).congr
      fun x _ ↦ (tanhActivation_eq_exp (x 0)).symm)

/-- Softplus activation `Softplus(x) = log(1 + e^x)`. -/
def softplusActivation (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

lemma softplusActivation_def (x : ℝ) : softplusActivation x = Real.log (1 + Real.exp x) := by rfl

theorem hasDerivAt_softplusActivation (x : ℝ) :
    HasDerivAt softplusActivation (sigmoidActivation x) x := by
  have hpos : 0 < 1 + Real.exp x := add_pos one_pos (Real.exp_pos x)
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp x) x := by
    simpa using (Real.hasDerivAt_exp x).const_add 1
  refine ((Real.hasDerivAt_log hpos.ne').comp x hd).congr_deriv ?_
  rw [sigmoidActivation_def, inv_mul_eq_div]
  have hden2 : 1 + Real.exp (-x) ≠ 0 := (add_pos one_pos (Real.exp_pos (-x))).ne'
  rw [div_eq_div_iff hpos.ne' hden2]
  have h1 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination h1

/-- **Proposition B.6 (iii) (Pfaffianity of Softplus).** `Softplus(x) = log(1 + e^x)` is Pfaffian
on `ℝ` of format `(2, 2, 1)` via the chain `(σ, Softplus)`. -/
theorem isPfaffianFunOfFormat_softplus :
    Real.IsPfaffianFunOfFormat 2 2 1 (Set.univ : Set (Fin 1 → ℝ))
      (fun x ↦ softplusActivation (x 0)) := by
  let f₀ : (Fin 1 → ℝ) → ℝ := fun x ↦ sigmoidActivation (x 0)
  let f₁ : (Fin 1 → ℝ) → ℝ := fun x ↦ softplusActivation (x 0)
  have hf₀_an : AnalyticOnNhd ℝ f₀ Set.univ := fun x _ ↦
    (analyticAt_const.div ((analyticAt_const (v := (1 : ℝ))).add
      ((analyticAt_coord 0 x).neg.rexp'))
      (add_pos one_pos (Real.exp_pos (-x 0))).ne').congr (Eventually.of_forall fun _ ↦ rfl)
  have hf₁_an : AnalyticOnNhd ℝ f₁ Set.univ := fun x _ ↦ by
    have harg : AnalyticAt ℝ (fun y : Fin 1 → ℝ ↦ 1 + Real.exp (y 0)) x :=
      (analyticAt_const (v := (1 : ℝ))).add (analyticAt_coord 0 x).rexp'
    have hlog : AnalyticAt ℝ Real.log (1 + Real.exp (x 0)) :=
      analyticAt_id.log (add_pos one_pos (Real.exp_pos (x 0)))
    exact (AnalyticAt.comp (g := Real.log) (f := fun y : Fin 1 → ℝ ↦ 1 + Real.exp (y 0))
      hlog harg).congr (Eventually.of_forall fun _ ↦ rfl)
  let P₀ : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ :=
    MvPolynomial.X (Sum.inr 0) - (MvPolynomial.X (Sum.inr 0)) ^ 2
  let P₁ : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 0)
  refine isPfaffianFunOfFormat_of_chain_two_fin1 isOpen_univ f₀ f₁ hf₀_an hf₁_an P₀ P₁
    (td_sub_le ((td_X_le _).trans (by decide)) (td_pow_le 2 (td_X_le _)))
    ((td_X_le _).trans (by decide))
    (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    (MvPolynomial.X (Sum.inr 1)) (td_X_le _) (fun x _ ↦ by simp [f₁])
  · rw [show (fun t : ℝ ↦ f₀ (Function.update x 0 t)) = sigmoidActivation by ext t; simp [f₀]]
    refine (hasDerivAt_sigmoidActivation (x 0)).congr_deriv ?_
    simp only [P₀, map_sub, map_pow, MvPolynomial.eval_X, Sum.elim_inr, f₀]; ring
  · rw [show (fun t : ℝ ↦ f₁ (Function.update x 0 t)) = softplusActivation by ext t; simp [f₁]]
    refine (hasDerivAt_softplusActivation (x 0)).congr_deriv ?_; simp [P₁, f₀]

/-- **Proposition B.6 (iii) (Definability of Softplus).** `softplusActivation` is Pfaffian of
format `(2, 2, 1)` on `ℝ` and definable in `ℝ_pfaff`, `ℝ_exp`, and `ℝ_{an,exp}`. -/
theorem softplus_definable :
    Real.IsPfaffianFunOfFormat 2 2 1 (Set.univ : Set (Fin 1 → ℝ))
        (fun x ↦ softplusActivation (x 0)) ∧
      (Real.pfaffianClosureMin Real.semialgebraicOMinimalStructure).IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ softplusActivation (x 0)) ∧
      Real.expOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ softplusActivation (x 0)) ∧
      Real.anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ softplusActivation (x 0)) :=
  pfaff_and_exp_of_format isPfaffianFunOfFormat_softplus
    ((isDefinableFun_log_comp_exp ((OMinimalStructure.IsDefinableFun.const (hU_exp 1) 1).add
      (isDefinableFun_exp_comp_exp (OMinimalStructure.IsDefinableFun.proj (hU_exp 1) 0)))
      (fun x _ ↦ add_pos one_pos (Real.exp_pos (x 0)))).congr fun _ _ ↦ rfl)

/-! ### 3. Piecewise-Polynomial Maps and Semialgebraic Activations (Prop B.6 (iv)) -/

/-- A finite family `A_1, ..., A_K ⊆ ℝ^n` forms a *finite semialgebraic partition* of `ℝ^n` if each
`A_k` is semialgebraic, the sets `A_k` are pairwise disjoint, and `⋃_k A_k = ℝ^n`. -/
def IsSemialgebraicPartition {n K : ℕ} (A : Fin K → Set (Fin n → ℝ)) : Prop :=
  (∀ k : Fin K, TauCeti.IsSemialgebraic (A k)) ∧
    Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)) ∧ (⋃ k : Fin K, A k) = Set.univ

lemma isSemialgebraicPartition_def {n K : ℕ} (A : Fin K → Set (Fin n → ℝ)) :
    IsSemialgebraicPartition A =
      ((∀ k : Fin K, TauCeti.IsSemialgebraic (A k)) ∧
        Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)) ∧ (⋃ k : Fin K, A k) = Set.univ) := by
  rfl

@[simp]
theorem isSemialgebraicPartition_iff {n K : ℕ} {A : Fin K → Set (Fin n → ℝ)} :
    IsSemialgebraicPartition A ↔
      (∀ k : Fin K, TauCeti.IsSemialgebraic (A k)) ∧
        Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)) ∧ (⋃ k : Fin K, A k) = Set.univ := by
  rfl

/-- Piecewise-polynomial map `f = ∑_{k=1}^K p_k I_{A_k} : ℝ^n → ℝ^m` over a family of subsets
`A_1, ..., A_K ⊆ ℝ^n` and polynomial maps `p_1, ..., p_K : ℝ^n → ℝ^m`. -/
def piecewisePolynomialMap {n m K : ℕ} (A : Fin K → Set (Fin n → ℝ))
    (P : Fin K → (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun j ↦ ∑ k : Fin K, setIndicator (A k) x * P k x j

@[simp]
theorem piecewisePolynomialMap_apply {n m K : ℕ} (A : Fin K → Set (Fin n → ℝ))
    (P : Fin K → (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) (j : Fin m) :
    piecewisePolynomialMap A P x j =
      ∑ k : Fin K, setIndicator (A k) x * P k x j := by rfl

/-- On cell `A k` of a pairwise-disjoint family `A`, `piecewisePolynomialMap A P` agrees with
`P k`. -/
theorem piecewisePolynomialMap_of_mem {n m K : ℕ} {A : Fin K → Set (Fin n → ℝ)}
    (hdisj : Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)))
    (P : Fin K → (Fin n → ℝ) → (Fin m → ℝ)) {k : Fin K} {x : Fin n → ℝ} (hx : x ∈ A k) :
    piecewisePolynomialMap A P x = P k x := by
  ext j; rw [piecewisePolynomialMap_apply, Finset.sum_eq_single k]
  · rw [setIndicator_of_mem hx, one_mul]
  · intro k' _ hk'
    rw [setIndicator_of_notMem (Set.disjoint_left.mp (hdisj hk'.symm) hx), zero_mul]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- **Proposition B.6 (iv) (Piecewise-Polynomial Maps).** Every piecewise-polynomial map
`f = ∑_{k=1}^K p_k I_{A_k}` over a finite semialgebraic partition `A_1, ..., A_K` of `ℝ^n` has a
semialgebraic graph, is definable in `ℝ_alg`, and is definable in every o-minimal structure `S` on
`ℝ`. -/
theorem piecewise_polynomial_map_definable {n m K : ℕ} {A : Fin K → Set (Fin n → ℝ)}
    {P : Fin K → (Fin n → ℝ) → (Fin m → ℝ)} (hA : IsSemialgebraicPartition A)
    (hP : ∀ k : Fin K, IsPolynomialMap (P k)) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (piecewisePolynomialMap A P)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (piecewisePolynomialMap A P) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (piecewisePolynomialMap A P) := by
  have hgraph_eq :
      mapGraph Set.univ (piecewisePolynomialMap A P) =
        ⋃ k : Fin K, mapGraph (A k) (P k) := by
    ext z; simp only [mem_mapGraph_iff, Set.mem_univ, true_and, Set.mem_iUnion]
    constructor
    · intro hz
      have hcov : OMinimalStructure.splitLeft z ∈ ⋃ k : Fin K, A k := by
        rw [hA.2.2]; exact Set.mem_univ _
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hcov
      exact ⟨k, hk, hz.trans (piecewisePolynomialMap_of_mem hA.2.1 P hk)⟩
    · rintro ⟨k, hk, hz⟩; exact hz.trans (piecewisePolynomialMap_of_mem hA.2.1 P hk).symm
  have hcell_sa : ∀ k : Fin K, TauCeti.IsSemialgebraic (mapGraph (A k) (P k)) := fun k ↦ by
    have hsplit : mapGraph (A k) (P k) =
        ((fun z : Fin (n + m) → ℝ ↦ z ∘ Fin.castAdd m) ⁻¹' A k) ∩
          mapGraph Set.univ (P k) := by
      ext z; simp only [mem_mapGraph_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ,
        true_and]; rfl
    rw [hsplit]
    exact ((hA.1 k).preimage_comp (Fin.castAdd m)).inter
      (isSemialgebraic_graph_of_isPolynomialMap (hP k))
  have hsa : TauCeti.IsSemialgebraic (mapGraph Set.univ (piecewisePolynomialMap A P)) := by
    rw [hgraph_eq]; exact TauCeti.IsSemialgebraic.iUnion hcell_sa
  have halg : Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ
      (piecewisePolynomialMap A P) := by
    rw [isDefinableMap_iff_definable_graph, ← mapGraph_def]
    exact Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mpr hsa
  exact ⟨hsa, halg, fun S ↦ isDefinableMap_of_semialgebraic S halg⟩

private lemma isSemialgebraic_fin1_lt (c : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin 1 → ℝ | x 0 < c} := by
  convert TauCeti.isSemialgebraic_eval_neg (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C c)
    using 1; ext x; simp

private lemma isSemialgebraic_fin1_le (c : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin 1 → ℝ | c ≤ x 0} := by
  convert TauCeti.isSemialgebraic_eval_nonneg (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C c)
    using 1; ext x; simp [sub_nonneg]

private lemma definable_of_piecewise_map {n K : ℕ} {f : (Fin n → ℝ) → ℝ}
    {A : Fin K → Set (Fin n → ℝ)} (hA : IsSemialgebraicPartition A)
    (q : Fin K → MvPolynomial (Fin n) ℝ)
    (hq : ∀ k : Fin K, ∀ x ∈ A k, f x = MvPolynomial.eval x (q k)) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (fun x : Fin n → ℝ ↦ ![f x])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ f ∧
      ∀ S : OMinimalStructure, S.IsDefinableFun Set.univ f := by
  let P : Fin K → (Fin n → ℝ) → (Fin 1 → ℝ) := fun k x _ ↦ MvPolynomial.eval x (q k)
  obtain ⟨hsa, halg, hall⟩ := piecewise_polynomial_map_definable hA (P := P) (fun k ↦ by
    rw [isPolynomialMap_iff]; intro j; rw [Subsingleton.elim j 0]; exact ⟨q k, fun _ ↦ rfl⟩)
  have hmap_eq : (fun x : Fin n → ℝ ↦ ![f x]) = piecewisePolynomialMap A P := by
    ext x j; rw [Subsingleton.elim j 0, Matrix.cons_val_fin_one]
    have hcov : x ∈ ⋃ k : Fin K, A k := by rw [hA.2.2]; exact Set.mem_univ _
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hcov
    rw [piecewisePolynomialMap_of_mem hA.2.1 P hk]; exact hq k x hk
  have hfun_eq : f = fun x ↦ piecewisePolynomialMap A P x 0 :=
    funext fun x ↦ congrFun (congrFun hmap_eq x) 0
  rw [hmap_eq, hfun_eq]; exact ⟨hsa, halg.2 0, fun S ↦ (hall S).2 0⟩

private lemma definable_of_two_pieces {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (p q₀ q₁ : MvPolynomial (Fin n) ℝ)
    (h₀ : ∀ x : Fin n → ℝ, MvPolynomial.eval x p < 0 → f x = MvPolynomial.eval x q₀)
    (h₁ : ∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x p → f x = MvPolynomial.eval x q₁) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (fun x : Fin n → ℝ ↦ ![f x])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ f ∧
      ∀ S : OMinimalStructure, S.IsDefinableFun Set.univ f := by
  let A : Fin 2 → Set (Fin n → ℝ) :=
    ![{x | MvPolynomial.eval x p < 0}, {x | 0 ≤ MvPolynomial.eval x p}]
  have hA : IsSemialgebraicPartition A := by
    refine ⟨fun k ↦ ?_, pairwise_disjoint_fin2 ?_, ?_⟩
    · revert k; rw [forall_fin2_iff]
      exact ⟨TauCeti.isSemialgebraic_eval_neg p, TauCeti.isSemialgebraic_eval_nonneg p⟩
    · refine Set.disjoint_left.mpr fun _ hlt hge ↦ ?_
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq] at hlt hge
      exact not_lt.mpr hge hlt
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases lt_or_ge (MvPolynomial.eval x p) 0 with hlt | hge
      · exact ⟨0, hlt⟩
      · exact ⟨1, hge⟩
  refine definable_of_piecewise_map hA ![q₀, q₁] (fun k ↦ ?_)
  revert k; rw [forall_fin2_iff]
  exact ⟨fun x hx ↦ h₀ x hx, fun x hx ↦ h₁ x hx⟩

private lemma definable_of_three_pieces_fin1 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (q₀ q₁ q₂ : MvPolynomial (Fin 1) ℝ)
    (h₀ : ∀ x : Fin 1 → ℝ, x 0 < a → f (x 0) = MvPolynomial.eval x q₀)
    (h₁ : ∀ x : Fin 1 → ℝ, a ≤ x 0 → x 0 < b → f (x 0) = MvPolynomial.eval x q₁)
    (h₂ : ∀ x : Fin 1 → ℝ, b ≤ x 0 → f (x 0) = MvPolynomial.eval x q₂) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (fun x : Fin 1 → ℝ ↦ ![f (x 0)])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ f (x 0)) ∧
      ∀ S : OMinimalStructure, S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ f (x 0)) := by
  let A : Fin 3 → Set (Fin 1 → ℝ) :=
    ![{x | x 0 < a}, {x | a ≤ x 0 ∧ x 0 < b}, {x | b ≤ x 0}]
  have hA : IsSemialgebraicPartition A := by
    refine ⟨fun k ↦ ?_, pairwise_disjoint_fin3
      (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt.mpr h₂.1 h₁)
      (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [show _ < a from h₁, show b ≤ _ from h₂])
      (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt.mpr h₂ h₁.2), ?_⟩
    · revert k; rw [forall_fin3_iff]
      exact ⟨isSemialgebraic_fin1_lt a,
        (isSemialgebraic_fin1_le a).inter (isSemialgebraic_fin1_lt b),
        isSemialgebraic_fin1_le b⟩
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases lt_or_ge (x 0) a with hxa | hxa
      · exact ⟨0, hxa⟩
      · rcases lt_or_ge (x 0) b with hxb | hxb
        · exact ⟨1, ⟨hxa, hxb⟩⟩
        · exact ⟨2, hxb⟩
  refine definable_of_piecewise_map hA ![q₀, q₁, q₂] (fun k ↦ ?_)
  revert k; rw [forall_fin3_iff]
  exact ⟨fun x hx ↦ h₀ x hx, fun x hx ↦ h₁ x hx.1 hx.2, fun x hx ↦ h₂ x hx⟩

/-- Rectified Linear Unit activation `ReLU(x) = max(x, 0)`. -/
def reluActivation (x : ℝ) : ℝ := max x 0

theorem relu_definable :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (fun x : Fin 1 → ℝ ↦ ![reluActivation (x 0)])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ reluActivation (x 0)) ∧
      ∀ S : OMinimalStructure,
        S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ reluActivation (x 0)) :=
  definable_of_two_pieces (f := fun x : Fin 1 → ℝ ↦ reluActivation (x 0))
    (MvPolynomial.X 0) 0 (MvPolynomial.X 0)
    (fun x hlt ↦ by simp [reluActivation, max_eq_right (le_of_lt (by simpa using hlt))])
    (fun x hge ↦ by simp [reluActivation, max_eq_left (by simpa using hge)])

/-- Leaky ReLU activation `LeakyReLU_α(x) = max(x, α x)` for fixed slope `α : ℝ`. -/
def leakyReluActivation (α x : ℝ) : ℝ := max x (α * x)

theorem leakyRelu_definable (α : ℝ) :
    TauCeti.IsSemialgebraic
        (mapGraph Set.univ (fun x : Fin 1 → ℝ ↦ ![leakyReluActivation α (x 0)])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ leakyReluActivation α (x 0)) ∧
      ∀ S : OMinimalStructure,
        S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ leakyReluActivation α (x 0)) :=
  definable_of_two_pieces (f := fun x : Fin 1 → ℝ ↦ leakyReluActivation α (x 0))
    (MvPolynomial.X 0 - MvPolynomial.C α * MvPolynomial.X 0)
    (MvPolynomial.C α * MvPolynomial.X 0) (MvPolynomial.X 0)
    (fun x hlt ↦ by
      simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_lt_zero] at hlt
      simp [leakyReluActivation, max_eq_right hlt.le])
    (fun x hge ↦ by
      simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_nonneg] at hge
      simp [leakyReluActivation, max_eq_left hge])

/-- Parametric ReLU activation `PReLU(x, α) = max(x, α x)` jointly in `(x, α) = (z 0, z 1)`. -/
def preluActivation (z : Fin 2 → ℝ) : ℝ := max (z 0) (z 1 * z 0)

theorem prelu_definable :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (fun z : Fin 2 → ℝ ↦ ![preluActivation z])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ preluActivation ∧
      ∀ S : OMinimalStructure, S.IsDefinableFun Set.univ preluActivation :=
  definable_of_two_pieces
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 * MvPolynomial.X 0)
    (MvPolynomial.X 1 * MvPolynomial.X 0) (MvPolynomial.X 0)
    (fun z hlt ↦ by
      simp only [map_sub, map_mul, MvPolynomial.eval_X, sub_lt_zero] at hlt
      simp [preluActivation, max_eq_right hlt.le])
    (fun z hge ↦ by
      simp only [map_sub, map_mul, MvPolynomial.eval_X, sub_nonneg] at hge
      simp [preluActivation, max_eq_left hge])

/-- Rectified power activation `ReLU^p(x) = max(x, 0)^p` for `p : ℕ`. -/
def reluPowActivation (p : ℕ) (x : ℝ) : ℝ := (max x 0) ^ p

theorem reluPow_definable (p : ℕ) :
    TauCeti.IsSemialgebraic
        (mapGraph Set.univ (fun x : Fin 1 → ℝ ↦ ![reluPowActivation p (x 0)])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ reluPowActivation p (x 0)) ∧
      ∀ S : OMinimalStructure,
        S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ reluPowActivation p (x 0)) :=
  definable_of_two_pieces (f := fun x : Fin 1 → ℝ ↦ reluPowActivation p (x 0)) (MvPolynomial.X 0)
    ((0 : MvPolynomial (Fin 1) ℝ) ^ p) ((MvPolynomial.X 0) ^ p)
    (fun x hlt ↦ by simp [reluPowActivation, max_eq_right (le_of_lt (by simpa using hlt))])
    (fun x hge ↦ by simp [reluPowActivation, max_eq_left (by simpa using hge)])

/-- Hard-threshold activation `x ↦ 1` if `θ₀ ≤ x` and `0` otherwise. -/
def hardThresholdActivation (θ₀ x : ℝ) : ℝ := if θ₀ ≤ x then 1 else 0

theorem hardThreshold_definable (θ₀ : ℝ) :
    TauCeti.IsSemialgebraic
        (mapGraph Set.univ (fun x : Fin 1 → ℝ ↦ ![hardThresholdActivation θ₀ (x 0)])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ hardThresholdActivation θ₀ (x 0)) ∧
      ∀ S : OMinimalStructure,
        S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ hardThresholdActivation θ₀ (x 0)) :=
  definable_of_two_pieces (f := fun x : Fin 1 → ℝ ↦ hardThresholdActivation θ₀ (x 0))
    (MvPolynomial.X 0 - MvPolynomial.C θ₀) 0 1
    (fun x hlt ↦ by
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_lt_zero] at hlt
      simp [hardThresholdActivation, not_le.mpr hlt])
    (fun x hge ↦ by
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_nonneg] at hge
      simp [hardThresholdActivation, hge])

/-- Hard-tanh activation `HardTanh(x) = max(-1, min(1, x))`. -/
def hardTanhActivation (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem hardTanh_definable :
    TauCeti.IsSemialgebraic
        (mapGraph Set.univ (fun x : Fin 1 → ℝ ↦ ![hardTanhActivation (x 0)])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ hardTanhActivation (x 0)) ∧
      ∀ S : OMinimalStructure,
        S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ hardTanhActivation (x 0)) :=
  definable_of_three_pieces_fin1 (by norm_num : (-1 : ℝ) ≤ 1) (-1) (MvPolynomial.X (0 : Fin 1)) 1
    (fun x hlt ↦ by
      simp [hardTanhActivation, min_eq_right (by linarith : x 0 ≤ 1), max_eq_left hlt.le])
    (fun x hge hlt ↦ by simp [hardTanhActivation, min_eq_right hlt.le, max_eq_right hge])
    (fun x hge ↦ by simp [hardTanhActivation, min_eq_left hge])

/-- Hard-sigmoid activation `HardSigmoid(x) = max(0, min(1, x / 6 + 1 / 2))`. -/
def hardSigmoidActivation (x : ℝ) : ℝ := max 0 (min 1 (x / 6 + 1 / 2))

theorem hardSigmoid_definable :
    TauCeti.IsSemialgebraic
        (mapGraph Set.univ (fun x : Fin 1 → ℝ ↦ ![hardSigmoidActivation (x 0)])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ hardSigmoidActivation (x 0)) ∧
      ∀ S : OMinimalStructure,
        S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ hardSigmoidActivation (x 0)) :=
  definable_of_three_pieces_fin1 (by norm_num : (-3 : ℝ) ≤ 3) 0
    (MvPolynomial.C (1 / 6 : ℝ) * MvPolynomial.X 0 + MvPolynomial.C (1 / 2 : ℝ)) 1
    (fun x hlt ↦ by
      simp only [map_zero, hardSigmoidActivation]
      rw [min_eq_right (by linarith), max_eq_left (by linarith)])
    (fun x hge hlt ↦ by
      simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hardSigmoidActivation]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring)
    (fun x hge ↦ by
      simp only [map_one, hardSigmoidActivation]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one])

/-- The `i`-th knot interval (`(-∞, t_0)`, `[t_{i-1}, t_i)`, or `[t_{K-1}, ∞)`) associated with
`K` ordered knots `t : Fin K → ℝ`. -/
def finiteKnotInterval {K : ℕ} (t : Fin K → ℝ) (i : Fin (K + 1)) : Set (Fin 1 → ℝ) :=
  {x : Fin 1 → ℝ |
    (∀ h : 0 < i.val, t ⟨i.val - 1, by omega⟩ ≤ x 0) ∧
    (∀ h : i.val < K, x 0 < t ⟨i.val, h⟩)}

/-- Strictly increasing knots `t : Fin K → ℝ` induce a finite semialgebraic partition
`finiteKnotInterval t` of `Fin 1 → ℝ` into `K + 1` intervals. -/
theorem isSemialgebraicPartition_finiteKnotInterval {K : ℕ} {t : Fin K → ℝ}
    (ht : StrictMono t) : IsSemialgebraicPartition (finiteKnotInterval t) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have hleft : TauCeti.IsSemialgebraic
        {x : Fin 1 → ℝ | ∀ h : 0 < i.val, t ⟨i.val - 1, by omega⟩ ≤ x 0} := by
      by_cases h0 : 0 < i.val
      · convert isSemialgebraic_fin1_le (t ⟨i.val - 1, by omega⟩) using 1
        ext x; exact ⟨fun hx ↦ hx h0, fun hx _ ↦ hx⟩
      · convert TauCeti.isSemialgebraic_univ using 1
        ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ h ↦ (h0 h).elim⟩
    have hright : TauCeti.IsSemialgebraic
        {x : Fin 1 → ℝ | ∀ h : i.val < K, x 0 < t ⟨i.val, h⟩} := by
      by_cases hK : i.val < K
      · convert isSemialgebraic_fin1_lt (t ⟨i.val, hK⟩) using 1
        ext x; exact ⟨fun hx ↦ hx hK, fun hx _ ↦ hx⟩
      · convert TauCeti.isSemialgebraic_univ using 1
        ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ h ↦ (hK h).elim⟩
    exact hleft.inter hright
  · have hlt_pair : ∀ {a b : Fin (K + 1)}, a < b →
        Disjoint (finiteKnotInterval t a) (finiteKnotInterval t b) := fun {a b} hab ↦ by
      refine Set.disjoint_left.mpr fun x hxa hxb ↦ ?_
      have haK : a.val < K := by omega
      have hb0 : 0 < b.val := by omega
      linarith [hxa.2 haK, hxb.1 hb0,
        ht.monotone (Fin.mk_le_mk.mpr (by omega) : (⟨a.val, haK⟩ : Fin K) ≤ ⟨b.val - 1, by omega⟩)]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt_pair hlt
    · exact (hij rfl).elim
    · exact (hlt_pair hgt).symm
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let S : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ t k ≤ x 0)
    by_cases hS : S.Nonempty
    · let kmax : Fin K := S.max' hS
      refine ⟨⟨kmax.val + 1, by omega⟩, fun _ ↦ ?_, fun hlt ↦ by_contra fun hnot ↦ ?_⟩
      · simpa using (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      · exact Nat.not_succ_le_self kmax.val (Fin.mk_le_mk.mp (Finset.le_max' S _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩)))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨0, fun h0 ↦ (Nat.not_lt_zero _ h0).elim, fun hK ↦ by_contra fun hnot ↦ ?_⟩
      have hmem : (⟨0, hK⟩ : Fin K) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩
      rw [hS] at hmem; exact Finset.notMem_empty _ hmem

/-- Finite-knot univariate spline activation `∑_{i=0}^K q_i(x) I_{A_i}(x)` (as used in KANs) with
knots `t : Fin K → ℝ` and piece polynomials `q : Fin (K + 1) → Polynomial ℝ`. -/
def finiteKnotSplineActivation {K : ℕ} (t : Fin K → ℝ)
    (q : Fin (K + 1) → Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (K + 1), setIndicator (finiteKnotInterval t i) (fun _ ↦ x) * (q i).eval x

theorem finiteKnotSplineActivation_of_mem {K : ℕ} {t : Fin K → ℝ} (ht : StrictMono t)
    (q : Fin (K + 1) → Polynomial ℝ) {i : Fin (K + 1)} {x : ℝ}
    (hx : (fun _ : Fin 1 ↦ x) ∈ finiteKnotInterval t i) :
    finiteKnotSplineActivation t q x = (q i).eval x := by
  have heq := congrFun (piecewisePolynomialMap_of_mem
    (isSemialgebraicPartition_finiteKnotInterval ht).2.1
    (fun k (u : Fin 1 → ℝ) (_ : Fin 1) ↦ (q k).eval (u 0)) hx) 0
  simpa [finiteKnotSplineActivation, piecewisePolynomialMap] using heq

private lemma eval_aeval_X0 (p : Polynomial ℝ) (x : Fin 1 → ℝ) :
    p.eval (x 0) = MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X 0) p) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.eval_add, ih₁, ih₂]
  | monomial m c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp

/-- **Finite-Knot Spline Definability.** For any strictly increasing knots `t : Fin K → ℝ` and
piece polynomials `q : Fin (K + 1) → Polynomial ℝ`, `finiteKnotSplineActivation t q` is
semialgebraic and definable in `ℝ_alg` and in every o-minimal structure on `ℝ`. -/
theorem finiteKnotSpline_definable {K : ℕ} {t : Fin K → ℝ} (ht : StrictMono t)
    (q : Fin (K + 1) → Polynomial ℝ) :
    TauCeti.IsSemialgebraic
        (mapGraph Set.univ (fun x : Fin 1 → ℝ ↦ ![finiteKnotSplineActivation t q (x 0)])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ finiteKnotSplineActivation t q (x 0)) ∧
      ∀ S : OMinimalStructure,
        S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ finiteKnotSplineActivation t q (x 0)) := by
  refine definable_of_piecewise_map (isSemialgebraicPartition_finiteKnotInterval ht)
    (fun k ↦ Polynomial.aeval (MvPolynomial.X 0) (q k)) (fun k x hx ↦ ?_)
  have hx_eq : (fun _ : Fin 1 ↦ x 0) = x := funext fun r ↦ by rw [Subsingleton.elim r 0]
  rw [finiteKnotSplineActivation_of_mem ht q (hx_eq.symm ▸ hx), eval_aeval_X0]

/-! ### 4. ELU and SELU Activations (Prop B.6 (v)) -/

/-- Exponential Linear Unit activation `ELU_α(x) = x` if `0 ≤ x` and `α(e^x - 1)` if `x < 0`. -/
def eluActivation (α x : ℝ) : ℝ := if 0 ≤ x then x else α * (Real.exp x - 1)

lemma eluActivation_def (α x : ℝ) :
    eluActivation α x = if 0 ≤ x then x else α * (Real.exp x - 1) := by rfl

theorem eluActivation_eq_indicator (α x : ℝ) :
    eluActivation α x =
      x * setIndicator (Set.Ici 0) x + α * (Real.exp x - 1) * setIndicator (Set.Iio 0) x := by
  by_cases hx : 0 ≤ x
  · rw [eluActivation_def, ite_eq_left hx, setIndicator_of_mem hx,
      setIndicator_of_notMem (not_lt.mpr hx)]; ring
  · have hlt : x < 0 := not_le.mp hx
    rw [eluActivation_def, ite_eq_right hx, setIndicator_of_notMem hx,
      setIndicator_of_mem hlt]; ring

/-- Jointly parametrized ELU map `(x, α) ↦ ELU_α(x)` on `Fin 2 → ℝ` (`z 0 = x`, `z 1 = α`). -/
def jointEluActivation (z : Fin 2 → ℝ) : ℝ := eluActivation (z 1) (z 0)

/-- Scaled Exponential Linear Unit activation `SELU_{λ,α}(x) = λ ELU_α(x)`. -/
def seluActivation (lam α x : ℝ) : ℝ := lam * eluActivation α x

/-- **Proposition B.6 (v) (Joint Definability of ELU).** `(x, α) ↦ ELU_α(x)` is definable in
`ℝ_exp` and in `ℝ_{an,exp}` as a union of two `ℝ_exp`-definable graphs. -/
theorem jointElu_definable :
    Real.expOMinimalStructure.IsDefinableFun Set.univ jointEluActivation ∧
      Real.anExpOMinimalStructure.IsDefinableFun Set.univ jointEluActivation := by
  let U₁ : Set (Fin 2 → ℝ) := {z | 0 ≤ z 0}
  let U₂ : Set (Fin 2 → ℝ) := {z | z 0 < 0}
  have hU₁ : expOMinimalStructure.IsDefinable U₁ :=
    OMinimalStructure.IsDefinable.const_le_coord expOMinimalStructure 0 0
  have hU₂ : expOMinimalStructure.IsDefinable U₂ :=
    OMinimalStructure.IsDefinable.coord_lt_const expOMinimalStructure 0 0
  have huniv : U₁ ∪ U₂ = Set.univ := by
    ext z; simp only [U₁, U₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt 0 (z 0)
  refine exp_and_anExp ?_
  rw [← huniv]
  refine (OMinimalStructure.IsDefinableFun.proj hU₁ 0).glue
    ((OMinimalStructure.IsDefinableFun.proj hU₂ 1).mul
      ((isDefinableFun_exp_comp_exp (OMinimalStructure.IsDefinableFun.proj hU₂ 0)).sub
        (OMinimalStructure.IsDefinableFun.const hU₂ 1)))
    (fun z hz ↦ by
      simp only [U₁, Set.mem_ofPred_eq] at hz; simp [jointEluActivation, eluActivation, hz])
    (fun z hz ↦ by
      have hlt : z 0 < 0 := hz.1; simp [jointEluActivation, eluActivation, not_le.mpr hlt])

/-- **Proposition B.6 (v) (Definability of ELU for Fixed `α`).** For every `α : ℝ`, `ELU_α` is
definable in `ℝ_exp` and in `ℝ_{an,exp}`. -/
theorem elu_definable (α : ℝ) :
    Real.expOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ eluActivation α (x 0)) ∧
      Real.anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ eluActivation α (x 0)) :=
  exp_and_anExp ((isDefinableFun_snoc_exp jointElu_definable.1 α).congr fun x _ ↦ by
    dsimp only [jointEluActivation]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc])

/-- **Proposition B.6 (v) (Definability of SELU).** For every `λ, α : ℝ`, `SELU_{λ,α}` is
definable in `ℝ_exp` and in `ℝ_{an,exp}`. -/
theorem selu_definable (lam α : ℝ) :
    Real.expOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ seluActivation lam α (x 0)) ∧
      Real.anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ seluActivation lam α (x 0)) :=
  exp_and_anExp (((OMinimalStructure.IsDefinableFun.const (hU_exp 1) lam).mul
    (elu_definable α).1).congr fun _ _ ↦ rfl)

/-! ### 5. Exact GELU and `GELU_tanh` (Prop B.6 (vi)) -/

/-- Standard normal cumulative distribution function `Φ(x) = (1 + erf(x / √2)) / 2`. -/
def gaussianCDF (x : ℝ) : ℝ := (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2

/-- Exact Gaussian Error Linear Unit `GELU(x) = x Φ(x) = (x / 2)(1 + erf(x / √2))`. -/
def geluActivation (x : ℝ) : ℝ := x * gaussianCDF x

theorem geluActivation_eq (x : ℝ) :
    geluActivation x = (x / 2) * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) := by
  unfold geluActivation gaussianCDF; ring

/-- The Gauss error function `TauCeti.Real.erf` is real-analytic at every point `c : ℝ`. -/
theorem analyticAt_erf (c : ℝ) : AnalyticAt ℝ TauCeti.Real.erf c := by
  have hftc : ∀ z : ℝ,
      TauCeti.Real.erf z =
        TauCeti.Real.erf c +
          (2 / Real.sqrt Real.pi) * (z - c) *
            ∫ t in (0 : ℝ)..1, Real.exp (-(c + t * (z - c)) ^ 2) := fun z ↦ by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erf (c + s * (z - c)))
          ((2 / Real.sqrt Real.pi * Real.exp (-(c + t * (z - c)) ^ 2)) * (z - c)) t := fun t _ ↦
      (TauCeti.Real.hasDerivAt_erf (c + t * (z - c))).comp (h := fun s : ℝ ↦ c + s * (z - c)) t
        (by simpa using ((hasDerivAt_id t).mul_const (z - c)).const_add c)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    simp only [one_mul, add_sub_cancel, zero_mul, add_zero] at hsub
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at hsub
    linarith
  have hL_bound : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → ‖t • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le (zero_le_one' ℝ)] at ht
    calc ‖t • ContinuousLinearMap.id ℝ ℝ‖
        ≤ ‖t‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ :=
          ContinuousLinearMap.opNorm_smul_le t (ContinuousLinearMap.id ℝ ℝ)
      _ ≤ |t| * 1 := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)) (abs_nonneg t)
      _ ≤ 1 := by rw [mul_one, abs_of_pos ht.1]; exact ht.2
  have hint_an : AnalyticAt ℝ
      (fun z : ℝ ↦ ∫ t in (0 : ℝ)..1, Real.exp (-(c + t * (z - c)) ^ 2)) c := by
    simpa [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
      (((analyticAt_id.pow 2).neg).rexp').intervalIntegral_comp
        (continuous_id.smul continuous_const).aestronglyMeasurable hL_bound
  exact (analyticAt_const.add
    ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul hint_an)).congr
    (Eventually.of_forall fun z ↦ (hftc z).symm)

/-- **Proposition B.6 (vi) (Pfaffianity of Exact GELU).** `GELU(x) = x Φ(x)` is Pfaffian on `ℝ`
of format `(2, 2, 2)`. -/
theorem isPfaffianFunOfFormat_gelu :
    Real.IsPfaffianFunOfFormat 2 2 2 (Set.univ : Set (Fin 1 → ℝ))
      (fun x ↦ geluActivation (x 0)) := by
  let f₀ : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.exp (-(x 0) ^ 2 / 2)
  let f₁ : (Fin 1 → ℝ) → ℝ := fun x ↦ TauCeti.Real.erf (x 0 / Real.sqrt 2)
  have hf₀_an : AnalyticOnNhd ℝ f₀ Set.univ := fun x _ ↦
    ((((analyticAt_coord 0 x).pow 2).neg).div_const (c := (2 : ℝ))).rexp'.congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hf₁_an : AnalyticOnNhd ℝ f₁ Set.univ := fun x _ ↦
    (AnalyticAt.comp (g := TauCeti.Real.erf) (f := fun y : Fin 1 → ℝ ↦ y 0 / Real.sqrt 2)
      (analyticAt_erf _) (analyticAt_coord 0 x).div_const).congr
      (Eventually.of_forall fun _ ↦ rfl)
  let P₀ : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ :=
    -(MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0))
  let P₁ : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ :=
    MvPolynomial.C (Real.sqrt (2 / Real.pi)) * MvPolynomial.X (Sum.inr 0)
  let Q : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (Sum.inl 0) * (1 + MvPolynomial.X (Sum.inr 1))
  refine isPfaffianFunOfFormat_of_chain_two_fin1 isOpen_univ f₀ f₁ hf₀_an hf₁_an P₀ P₁
    (td_neg_le (td_mul_le (td_X_le _) (td_X_le _)))
    ((td_mul_le (td_C_le _ 0) (td_X_le _)).trans (by decide))
    (fun x _ ↦ ?_) (fun x _ ↦ ?_) Q
    (td_mul_le (td_mul_le (td_C_le _ 0) (td_X_le _)) (td_add_le (by simp) (td_X_le _)))
    (fun x _ ↦ ?_)
  · rw [show (fun t : ℝ ↦ f₀ (Function.update x 0 t)) = fun t ↦ Real.exp (-t ^ 2 / 2) by
      ext t; simp [f₀]]
    have hd : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x 0) (x 0) := by
      convert ((hasDerivAt_pow 2 (x 0)).neg).div_const (2 : ℝ) using 1; ring
    exact hd.exp.congr_deriv (by simp [P₀, f₀]; ring)
  · rw [show (fun t : ℝ ↦ f₁ (Function.update x 0 t)) = fun t ↦ TauCeti.Real.erf (t / Real.sqrt 2)
      by ext t; simp [f₁]]
    refine ((TauCeti.Real.hasDerivAt_erf (x 0 / Real.sqrt 2)).comp
      (h := fun t : ℝ ↦ t / Real.sqrt 2) (x 0)
      ((hasDerivAt_id (x 0)).div_const (Real.sqrt 2))).congr_deriv ?_
    simp only [P₁, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr,
      Matrix.cons_val_zero, f₀]
    have hsq2 : (x 0 / Real.sqrt 2) ^ 2 = (x 0) ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
    have hsqrt_eq : (2 / Real.sqrt Real.pi) * (1 / Real.sqrt 2) = Real.sqrt (2 / Real.pi) := by
      rw [Real.sqrt_div zero_le_two]
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
      field_simp [hs2, hspi]; exact (Real.sq_sqrt zero_le_two).symm
    rw [hsq2, neg_div, mul_right_comm, hsqrt_eq]
  · simp only [Q, map_mul, map_add, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_fin_one, f₁]
    rw [geluActivation_eq]; ring

/-- **Proposition B.6 (vi) (Definability of Exact GELU).** `geluActivation` is Pfaffian of format
`(2, 2, 2)` on `ℝ` and definable in `ℝ_pfaff` (and in `Real.pfaffianClosureMin S` for every
o-minimal structure `S` on `ℝ`). -/
theorem gelu_definable :
    Real.IsPfaffianFunOfFormat 2 2 2 (Set.univ : Set (Fin 1 → ℝ))
        (fun x ↦ geluActivation (x 0)) ∧
      (Real.pfaffianClosureMin Real.semialgebraicOMinimalStructure).IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ geluActivation (x 0)) ∧
      ∀ S : OMinimalStructure,
        (Real.pfaffianClosureMin S).IsDefinableFun Set.univ
          (fun x : Fin 1 → ℝ ↦ geluActivation (x 0)) := by
  have hpf := isPfaffianFunOfFormat_gelu
  exact ⟨hpf, isDefinableFun_pfaffianClosureMin_of_isPfaffianFunOfFormat
    (OMinimalStructure.IsDefinable.univ _ 1) hpf,
    fun S ↦ isDefinableFun_pfaffianClosureMin_of_isPfaffianFunOfFormat
      (OMinimalStructure.IsDefinable.univ S 1) hpf⟩

/-- Cubic coefficient `0.044715` in the standard tanh approximation `GELU_tanh`. -/
def geluTanhConst : ℝ := 0.044715

/-- Tanh approximation `GELU_tanh(x) = (x / 2)(1 + tanh(√(2 / π) (x + 0.044715 x^3)))`. -/
def geluTanhActivation (x : ℝ) : ℝ :=
  (x / 2) * (1 + Real.tanh (Real.sqrt (2 / Real.pi) * (x + geluTanhConst * x ^ 3)))

/-- **Proposition B.6 (vi) (Pfaffianity of `GELU_tanh`).** `GELU_tanh` is Pfaffian on `ℝ` of
format `(1, 4, 2)`. -/
theorem isPfaffianFunOfFormat_geluTanh :
    Real.IsPfaffianFunOfFormat 1 4 2 (Set.univ : Set (Fin 1 → ℝ))
      (fun x ↦ geluTanhActivation (x 0)) := by
  let c : ℝ := Real.sqrt (2 / Real.pi)
  let a : ℝ := geluTanhConst
  let h : ℝ → ℝ := fun t ↦ c * (t + a * t ^ 3)
  let f₀ : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.tanh (h (x 0))
  have hf₀_an : AnalyticOnNhd ℝ f₀ Set.univ := fun x _ ↦
    ((analyticAt_real_tanh (h (x 0))).comp (x := x)
      (analyticAt_const.mul ((analyticAt_coord 0 x).add
        (analyticAt_const.mul ((analyticAt_coord 0 x).pow 3))))).congr
      (Eventually.of_forall fun _ ↦ rfl)
  let P : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ :=
    MvPolynomial.C c * (1 + MvPolynomial.C (3 * a) * (MvPolynomial.X (Sum.inl 0)) ^ 2) *
      (1 - (MvPolynomial.X (Sum.inr 0)) ^ 2)
  let Q : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (Sum.inl 0) * (1 + MvPolynomial.X (Sum.inr 0))
  refine isPfaffianFunOfFormat_of_chain_one_fin1 isOpen_univ f₀ hf₀_an P
    (td_mul_le (td_mul_le (td_C_le _ 0)
      (td_add_le (by simp) (td_mul_le (td_C_le _ 0) (td_pow_le 2 (td_X_le _)))))
      (td_sub_le (by simp) (td_pow_le 2 (td_X_le _))))
    (fun x _ ↦ ?_) Q
    (td_mul_le (td_mul_le (td_C_le _ 0) (td_X_le _)) (td_add_le (by simp) (td_X_le _)))
    (fun x _ ↦ ?_)
  · rw [show (fun t : ℝ ↦ f₀ (Function.update x 0 t)) = fun t ↦ Real.tanh (h t) by
      ext t; simp [f₀]]
    have hh_deriv : HasDerivAt h (c * (1 + 3 * a * (x 0) ^ 2)) (x 0) :=
      ((HasDerivAt.fun_add (hasDerivAt_id (x 0))
        ((hasDerivAt_pow 3 (x 0)).const_mul a)).const_mul c).congr_deriv (by ring)
    have htanh_deriv : HasDerivAt Real.tanh (1 - (Real.tanh (h (x 0))) ^ 2) (h (x 0)) :=
      (Real.hasDerivAt_tanh (h (x 0))).congr_deriv (Real.one_sub_tanh_sq (h (x 0))).symm
    refine (htanh_deriv.comp (h := h) (x 0) hh_deriv).congr_deriv ?_; simp [P, f₀]; ring
  · simp only [Q, map_mul, map_add, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, geluTanhActivation, f₀, c, a, h]; ring

/-- **Proposition B.6 (vi) (Definability of `GELU_tanh`).** `geluTanhActivation` is Pfaffian of
format `(1, 4, 2)` on `ℝ` and definable in `ℝ_pfaff`, `ℝ_exp`, and `ℝ_{an,exp}`. -/
theorem geluTanh_definable :
    Real.IsPfaffianFunOfFormat 1 4 2 (Set.univ : Set (Fin 1 → ℝ))
        (fun x ↦ geluTanhActivation (x 0)) ∧
      (Real.pfaffianClosureMin Real.semialgebraicOMinimalStructure).IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ geluTanhActivation (x 0)) ∧
      Real.expOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ geluTanhActivation (x 0)) ∧
      Real.anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ geluTanhActivation (x 0)) := by
  let p_inner : MvPolynomial (Fin 1) ℝ :=
    MvPolynomial.C (Real.sqrt (2 / Real.pi)) *
      (MvPolynomial.X 0 + MvPolynomial.C geluTanhConst * (MvPolynomial.X 0) ^ 3)
  have htanh_comp : expOMinimalStructure.IsDefinableFun Set.univ
      (fun x : Fin 1 → ℝ ↦
        Real.tanh (Real.sqrt (2 / Real.pi) * (x 0 + geluTanhConst * (x 0) ^ 3))) :=
    (isDefinableFun_comp1_exp tanh_definable.2.2.1
      (OMinimalStructure.IsDefinableFun.of_mvPolynomial expOMinimalStructure (hU_exp 1)
        p_inner)).congr fun x _ ↦ by simp [tanhActivation, p_inner]
  have hhalf : expOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ x 0 / 2) :=
    ((OMinimalStructure.IsDefinableFun.proj (hU_exp 1) 0).mul
      (OMinimalStructure.IsDefinableFun.const (hU_exp 1) (1 / 2 : ℝ))).congr
      fun x _ ↦ by ring
  exact pfaff_and_exp_of_format isPfaffianFunOfFormat_geluTanh
    ((hhalf.mul ((OMinimalStructure.IsDefinableFun.const (hU_exp 1) 1).add htanh_comp)).congr
      fun _ _ ↦ rfl)

/-! ### 6. Swish and SwiGLU Activations (Prop B.6 (vii)–(viii)) -/

/-- Swish (SiLU) activation `Swish(x, β) = x / (1 + e^{-β x})`. -/
def swishActivation (x β : ℝ) : ℝ := x / (1 + Real.exp (-(β * x)))

/-- Joint Swish map `(x, β) ↦ Swish(x, β)` on `Fin 2 → ℝ` (`z 0 = x`, `z 1 = β`). -/
def jointSwishActivation (z : Fin 2 → ℝ) : ℝ := swishActivation (z 0) (z 1)

/-- Open domain `ℝ × (0, ∞)` (`{z : Fin 2 → ℝ | 0 < z 1}`) for joint Pfaffianity of Swish. -/
def swishPosDomain : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | 0 < z 1}

@[simp]
theorem mem_swishPosDomain_iff {z : Fin 2 → ℝ} : z ∈ swishPosDomain ↔ 0 < z 1 := by rfl

theorem isOpen_swishPosDomain : IsOpen swishPosDomain :=
  isOpen_lt continuous_const (continuous_apply 1)

theorem isSemialgebraic_swishPosDomain : TauCeti.IsSemialgebraic swishPosDomain := by
  simpa [swishPosDomain] using TauCeti.isSemialgebraic_eval_pos (MvPolynomial.X (1 : Fin 2))

/-- **Proposition B.6 (vii) (Pfaffianity of Swish).** `Swish(x, β) = x / (1 + e^{-β x})` on
`ℝ × (0, ∞)` is Pfaffian of format `(2, 4, 2)`. -/
theorem isPfaffianFunOfFormat_swishPos :
    Real.IsPfaffianFunOfFormat 2 4 2 swishPosDomain jointSwishActivation :=
  isPfaffianFunOfFormat_exp_sig (0 : Fin 2) (1 : Fin 2) (by decide)
    (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 1))
    ((td_mul_le (td_X_le _) (td_X_le _)).trans (by decide))
    (fun z _ ↦ by simp [jointSwishActivation, swishActivation]; ring)

/-- **Proposition B.6 (vii) (Definability of Swish).** `jointSwishActivation` is Pfaffian of format
`(2, 4, 2)` on `swishPosDomain` (hence definable there in `ℝ_pfaff`), and definable globally on all
of `ℝ^2` (as well as on `ℝ` for every fixed `β : ℝ`) in `ℝ_exp` and `ℝ_{an,exp}`. -/
theorem swish_definable :
    Real.IsPfaffianFunOfFormat 2 4 2 swishPosDomain jointSwishActivation ∧
      (Real.pfaffianClosureMin Real.semialgebraicOMinimalStructure).IsDefinableFun
        swishPosDomain jointSwishActivation ∧
      Real.expOMinimalStructure.IsDefinableFun Set.univ jointSwishActivation ∧
      Real.anExpOMinimalStructure.IsDefinableFun Set.univ jointSwishActivation ∧
      ∀ β : ℝ,
        Real.expOMinimalStructure.IsDefinableFun Set.univ
            (fun x : Fin 1 → ℝ ↦ swishActivation (x 0) β) ∧
          Real.anExpOMinimalStructure.IsDefinableFun Set.univ
            (fun x : Fin 1 → ℝ ↦ swishActivation (x 0) β) := by
  have hpf := isPfaffianFunOfFormat_swishPos
  have hpf_def := isDefinableFun_pfaffianClosureMin_of_isPfaffianFunOfFormat
    (Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mpr isSemialgebraic_swishPosDomain)
    hpf
  have hexp_joint : expOMinimalStructure.IsDefinableFun Set.univ jointSwishActivation :=
    ((OMinimalStructure.IsDefinableFun.proj (hU_exp 2) 0).div
      ((OMinimalStructure.IsDefinableFun.const (hU_exp 2) 1).add
        (isDefinableFun_exp_comp_exp ((OMinimalStructure.IsDefinableFun.proj (hU_exp 2) 1).mul
          (OMinimalStructure.IsDefinableFun.proj (hU_exp 2) 0)).neg))
      (fun z _ ↦ (add_pos one_pos (Real.exp_pos _)).ne')).congr fun _ _ ↦ rfl
  refine ⟨hpf, hpf_def, hexp_joint, isDefinableFun_of_le Real.expOMinimalStructure_le_anExp
    hexp_joint, fun β ↦ exp_and_anExp ((isDefinableFun_snoc_exp hexp_joint β).congr fun x _ ↦ by
      dsimp only [jointSwishActivation]
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last,
        show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc])⟩

/-- SwiGLU activation `SwiGLU(x₁, x₂, β) = x₁ Swish(x₂, β) = x₁ x₂ / (1 + e^{-β x₂})`. -/
def swigluActivation (x₁ x₂ β : ℝ) : ℝ := x₁ * swishActivation x₂ β

/-- Joint SwiGLU map `(x₁, x₂, β) ↦ SwiGLU(x₁, x₂, β)` on `Fin 3 → ℝ` (`z 0 = x₁`, `z 1 = x₂`,
`z 2 = β`). -/
def jointSwigluActivation (z : Fin 3 → ℝ) : ℝ := swigluActivation (z 0) (z 1) (z 2)

/-- Open domain `ℝ^2 × (0, ∞)` (`{z : Fin 3 → ℝ | 0 < z 2}`) for joint Pfaffianity of SwiGLU. -/
def swigluPosDomain : Set (Fin 3 → ℝ) := {z : Fin 3 → ℝ | 0 < z 2}

@[simp]
theorem mem_swigluPosDomain_iff {z : Fin 3 → ℝ} : z ∈ swigluPosDomain ↔ 0 < z 2 := by rfl

theorem isOpen_swigluPosDomain : IsOpen swigluPosDomain :=
  isOpen_lt continuous_const (continuous_apply 2)

theorem isSemialgebraic_swigluPosDomain : TauCeti.IsSemialgebraic swigluPosDomain := by
  simpa [swigluPosDomain] using TauCeti.isSemialgebraic_eval_pos (MvPolynomial.X (2 : Fin 3))

/-- **Proposition B.6 (viii) (Pfaffianity of SwiGLU).** `SwiGLU(x₁, x₂, β)` on `ℝ^2 × (0, ∞)` is
Pfaffian of format `(2, 4, 3)`. -/
theorem isPfaffianFunOfFormat_swigluPos :
    Real.IsPfaffianFunOfFormat 2 4 3 swigluPosDomain jointSwigluActivation :=
  isPfaffianFunOfFormat_exp_sig (1 : Fin 3) (2 : Fin 3) (by decide)
    (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 1))
    (td_mul_le (td_mul_le (td_X_le _) (td_X_le _)) (td_X_le _))
    (fun z _ ↦ by simp [jointSwigluActivation, swigluActivation, swishActivation]; ring)

/-- **Proposition B.6 (viii) (Definability of SwiGLU).** `jointSwigluActivation` is Pfaffian of
format `(2, 4, 3)` on `swigluPosDomain` (hence definable there in `ℝ_pfaff`), and definable
globally on all of `ℝ^3` (as well as on `ℝ^2` for every fixed `β : ℝ`) in `ℝ_exp` and
`ℝ_{an,exp}`. -/
theorem swiglu_definable :
    Real.IsPfaffianFunOfFormat 2 4 3 swigluPosDomain jointSwigluActivation ∧
      (Real.pfaffianClosureMin Real.semialgebraicOMinimalStructure).IsDefinableFun
        swigluPosDomain jointSwigluActivation ∧
      Real.expOMinimalStructure.IsDefinableFun Set.univ jointSwigluActivation ∧
      Real.anExpOMinimalStructure.IsDefinableFun Set.univ jointSwigluActivation ∧
      ∀ β : ℝ,
        Real.expOMinimalStructure.IsDefinableFun Set.univ
            (fun z : Fin 2 → ℝ ↦ swigluActivation (z 0) (z 1) β) ∧
          Real.anExpOMinimalStructure.IsDefinableFun Set.univ
            (fun z : Fin 2 → ℝ ↦ swigluActivation (z 0) (z 1) β) := by
  have hpf := isPfaffianFunOfFormat_swigluPos
  have hpf_def := isDefinableFun_pfaffianClosureMin_of_isPfaffianFunOfFormat
    (Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mpr
      isSemialgebraic_swigluPosDomain) hpf
  have hexp_joint : expOMinimalStructure.IsDefinableFun Set.univ jointSwigluActivation := by
    have hmap2 : expOMinimalStructure.IsDefinableMap Set.univ
        (fun (z : Fin 3 → ℝ) (i : Fin 2) ↦ if i = 0 then z 1 else z 2) :=
      ⟨hU_exp 3, Fin.cases (OMinimalStructure.IsDefinableFun.proj (hU_exp 3) 1) fun i ↦ by
        rw [Subsingleton.elim i 0]; exact OMinimalStructure.IsDefinableFun.proj (hU_exp 3) 2⟩
    have hsw : expOMinimalStructure.IsDefinableFun Set.univ
        (fun z : Fin 3 → ℝ ↦ swishActivation (z 1) (z 2)) :=
      (swish_definable.2.2.1.comp_map hmap2 (Set.mapsTo_univ _ _)).congr fun z _ ↦ by
        simp [jointSwishActivation]
    exact ((OMinimalStructure.IsDefinableFun.proj (hU_exp 3) 0).mul hsw).congr fun _ _ ↦ rfl
  refine ⟨hpf, hpf_def, hexp_joint, isDefinableFun_of_le Real.expOMinimalStructure_le_anExp
    hexp_joint, fun β ↦ exp_and_anExp ((isDefinableFun_snoc_exp hexp_joint β).congr fun z _ ↦ by
      dsimp only [jointSwigluActivation]
      rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last,
        show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.snoc_castSucc,
        show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc])⟩

/-! ### 7. Softsign and Mish Activations (Prop B.6 (ix)–(x)) -/

/-- Softsign activation `Softsign(x) = x / (1 + |x|)`. -/
def softsignActivation (x : ℝ) : ℝ := x / (1 + |x|)

/-- **Proposition B.6 (ix) (Definability of Softsign).** `Softsign(x) = x / (1 + |x|)` is
semialgebraic, hence definable in `ℝ_alg`, `ℝ_an`, `ℝ_exp`, `ℝ_{an,exp}`, and every o-minimal
structure on `ℝ`. -/
theorem softsign_definable :
    TauCeti.IsSemialgebraic
        (mapGraph Set.univ (fun x : Fin 1 → ℝ ↦ ![softsignActivation (x 0)])) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ softsignActivation (x 0)) ∧
      Real.restrictedAnalyticOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ softsignActivation (x 0)) ∧
      Real.expOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ softsignActivation (x 0)) ∧
      Real.anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ softsignActivation (x 0)) ∧
      ∀ S : OMinimalStructure,
        S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ softsignActivation (x 0)) := by
  let X₀ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let Y₀ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  have hgraph_eq :
      mapGraph Set.univ (fun x : Fin 1 → ℝ ↦ ![softsignActivation (x 0)]) =
        ({z : Fin 2 → ℝ | 0 ≤ MvPolynomial.eval z X₀} ∩
          {z : Fin 2 → ℝ | MvPolynomial.eval z (Y₀ * (1 + X₀)) = MvPolynomial.eval z X₀}) ∪
        ({z : Fin 2 → ℝ | MvPolynomial.eval z X₀ < 0} ∩
          {z : Fin 2 → ℝ | MvPolynomial.eval z (Y₀ * (1 - X₀)) = MvPolynomial.eval z X₀}) := by
    ext z
    have hL : OMinimalStructure.splitLeft (p := 1) (n := 1) z 0 = z 0 := rfl
    have hR : OMinimalStructure.splitRight (p := 1) (n := 1) z 0 = z 1 := rfl
    simp only [mem_mapGraph_iff, Set.mem_univ, true_and, funext_iff, Fin.forall_fin_one,
      hL, hR, Matrix.cons_val_fin_one, softsignActivation, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, X₀, Y₀, map_mul, map_add, map_sub, map_one, MvPolynomial.eval_X]
    rcases le_or_gt 0 (z 0) with hnn | hneg
    · rw [abs_of_nonneg hnn, eq_div_iff (by linarith : 1 + z 0 ≠ 0)]
      exact ⟨fun h ↦ Or.inl ⟨hnn, h⟩,
        fun h ↦ h.elim And.right (fun h' ↦ (not_lt.mpr hnn h'.1).elim)⟩
    · rw [abs_of_neg hneg, show 1 + -z 0 = 1 - z 0 by ring, eq_div_iff (by linarith : 1 - z 0 ≠ 0)]
      exact ⟨fun h ↦ Or.inr ⟨hneg, h⟩,
        fun h ↦ h.elim (fun h' ↦ (not_le.mpr hneg h'.1).elim) And.right⟩
  have hsa : TauCeti.IsSemialgebraic
      (mapGraph Set.univ (fun x : Fin 1 → ℝ ↦ ![softsignActivation (x 0)])) := by
    rw [hgraph_eq]
    exact ((TauCeti.isSemialgebraic_eval_nonneg X₀).inter
      (TauCeti.isSemialgebraic_eval_eq (Y₀ * (1 + X₀)) X₀)).union
      ((TauCeti.isSemialgebraic_eval_neg X₀).inter
        (TauCeti.isSemialgebraic_eval_eq (Y₀ * (1 - X₀)) X₀))
  have halg_map : Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ
      (fun x : Fin 1 → ℝ ↦ ![softsignActivation (x 0)]) := by
    rw [isDefinableMap_iff_definable_graph]
    simpa [mapGraph_def] using Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mpr hsa
  have hall : ∀ S : OMinimalStructure,
      S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ softsignActivation (x 0)) :=
    fun S ↦ (isDefinableMap_of_semialgebraic S halg_map).2 0
  exact ⟨hsa, halg_map.2 0, hall Real.restrictedAnalyticOMinimalStructure,
    hall expOMinimalStructure, hall anExpOMinimalStructure, hall⟩

/-- Mish activation `Mish(x) = x tanh(Softplus(x)) = x tanh(log(1 + e^x))`. -/
def mishActivation (x : ℝ) : ℝ := x * Real.tanh (softplusActivation x)

/-- **Proposition B.6 (x) (Definability of Mish).** `Mish(x) = x tanh(Softplus(x))` is definable
in `ℝ_exp` and in `ℝ_{an,exp}`. -/
theorem mish_definable :
    Real.expOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ mishActivation (x 0)) ∧
      Real.anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ mishActivation (x 0)) :=
  exp_and_anExp (((OMinimalStructure.IsDefinableFun.proj (hU_exp 1) 0).mul
    (isDefinableFun_comp1_exp tanh_definable.2.2.1 softplus_definable.2.2.1)).congr
    fun _ _ ↦ rfl)

/-! ### 8. Compressed Section 4.1 Proposition (Prop 4.5) -/

/-- **Proposition 4.5 (Definability of Modern Activation Functions — Compressed Statement).**
All nine Section 4.1 activation families (`sigmoid`, `tanh`, `softplus`, `ReLU`, `LeakyReLU_α`,
`ELU_α`, `GELU_tanh`, `Swish_β`, `SwiGLU_β`) are definable in `ℝ_{an,exp}` and their respective
smaller o-minimal structures, and their coordinatewise extensions `σ• : ℝ^m → ℝ^m` are definable
for every `m : ℕ`. -/
theorem compressed_modern_activations_definable (α β : ℝ) (m : ℕ) :
    anExpOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ sigmoidActivation (x 0)) ∧
      anExpOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ tanhActivation (x 0)) ∧
      anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ softplusActivation (x 0)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ reluActivation (x 0)) ∧
      anExpOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ reluActivation (x 0)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ leakyReluActivation α (x 0)) ∧
      anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ leakyReluActivation α (x 0)) ∧
      expOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ eluActivation α (x 0)) ∧
      anExpOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ eluActivation α (x 0)) ∧
      expOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ geluTanhActivation (x 0)) ∧
      anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ geluTanhActivation (x 0)) ∧
      expOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ swishActivation (x 0) β) ∧
      anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ swishActivation (x 0) β) ∧
      expOMinimalStructure.IsDefinableFun Set.univ
        (fun z : Fin 2 → ℝ ↦ swigluActivation (z 0) (z 1) β) ∧
      anExpOMinimalStructure.IsDefinableFun Set.univ
        (fun z : Fin 2 → ℝ ↦ swigluActivation (z 0) (z 1) β) ∧
      anExpOMinimalStructure.IsDefinableMap Set.univ (coordwiseActivation sigmoidActivation m) ∧
      anExpOMinimalStructure.IsDefinableMap Set.univ (coordwiseActivation tanhActivation m) ∧
      anExpOMinimalStructure.IsDefinableMap Set.univ (coordwiseActivation softplusActivation m) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ
        (coordwiseActivation reluActivation m) ∧
      anExpOMinimalStructure.IsDefinableMap Set.univ
        (coordwiseActivation (leakyReluActivation α) m) ∧
      anExpOMinimalStructure.IsDefinableMap Set.univ (coordwiseActivation (eluActivation α) m) ∧
      anExpOMinimalStructure.IsDefinableMap Set.univ (coordwiseActivation geluTanhActivation m) ∧
      anExpOMinimalStructure.IsDefinableMap Set.univ
        (coordwiseActivation (fun x ↦ swishActivation x β) m) := by
  have c : ∀ {S : OMinimalStructure} {σ : ℝ → ℝ},
      S.IsDefinableFun Set.univ (fun v : Fin 1 → ℝ ↦ σ (v 0)) →
        S.IsDefinableMap Set.univ (coordwiseActivation σ m) :=
    fun h ↦ isDefinableMap_coordwiseActivation_univ m h
  exact ⟨sigmoid_definable.2.2.2, tanh_definable.2.2.2, softplus_definable.2.2.2,
    relu_definable.2.1, relu_definable.2.2 anExpOMinimalStructure,
    (leakyRelu_definable α).2.1, (leakyRelu_definable α).2.2 anExpOMinimalStructure,
    (elu_definable α).1, (elu_definable α).2,
    geluTanh_definable.2.2.1, geluTanh_definable.2.2.2,
    (swish_definable.2.2.2.2 β).1, (swish_definable.2.2.2.2 β).2,
    (swiglu_definable.2.2.2.2 β).1, (swiglu_definable.2.2.2.2 β).2,
    c sigmoid_definable.2.2.2, c tanh_definable.2.2.2,
    c softplus_definable.2.2.2, c relu_definable.2.1,
    c ((leakyRelu_definable α).2.2 anExpOMinimalStructure),
    c (elu_definable α).2, c geluTanh_definable.2.2.2,
    c (swish_definable.2.2.2.2 β).2⟩

end Papers.arxiv_2605_07097
