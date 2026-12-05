module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2605_17186.MatrixTelegraphEquiv
public import Papers.arxiv_2605_17186.MatrixTelegraphMultiplier
public import Papers.arxiv_2605_17186.Models
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic

/-!
# Erratum #2 and Pure-Degradation Operator Splitting for Matrix Telegraph Hierarchies

Formalizes Erratum #2 (`cor:matrix_recursion` / `eq:telegraph_cm` left- vs. right-multiplied
Dyson series discrepancy and `peccoudYcartTelegraph` third-derivative witness) and pure-degradation
operator splitting (`sec:purebd_split`) from `arXiv:2605.17186`.
-/

public section

namespace Papers.arxiv_2605_17186

/-! ### 2. Erratum #2: Left-Multiplied ODE Discrepancy and Peccoud–Ycart Witness -/

private lemma hasDerivAt_telegraphGen0 {ι : Type*} [Finite ι] (A B : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (mu t : ℝ) :
    HasDerivAt (fun s ↦ telegraphGenCLM A B mu s 0)
      ((mu * Real.exp (-mu * t)) • B) t := by
  cases nonempty_fintype ι
  have hphi : HasDerivAt (fun s ↦ telegraphPhi mu s 0) (mu * Real.exp (-mu * t)) t := by
    refine (hasDerivAt_telegraphPhi_time mu t 0).congr_deriv ?_
    rw [telegraphPhi_def]; ring
  simp_rw [telegraphGenCLM_def]
  exact (hphi.smul_const B).const_add A

private lemma hasDerivAt_telegraphGen0_deriv {ι : Type*} [Finite ι] (B : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (mu t : ℝ) :
    HasDerivAt (fun s ↦ (mu * Real.exp (-mu * s)) • B)
      ((-mu ^ 2 * Real.exp (-mu * t)) • B) t := by
  cases nonempty_fintype ι
  have h1 : HasDerivAt (fun s ↦ -mu * s) (-mu) t := by
    simpa using (hasDerivAt_id t).const_mul (-mu)
  have h2 : HasDerivAt (fun s ↦ mu * Real.exp (-mu * s)) (-mu ^ 2 * Real.exp (-mu * t)) t := by
    refine (h1.exp.const_mul mu).congr_deriv ?_; ring
  exact h2.smul_const B

section Erratum2

variable {ι : Type*} [Fintype ι]

/-- Printed left-multiplied matrix multiplier `K_left(t, z)` (`eq:matrix_multiplier`) solving
`dK_left/dt = (A + Φ_t(z) B) K_left` with `K_left(0, z) = 1`. -/
noncomputable def telegraphMatKLeft (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  TauCeti.dysonSeriesLeft (fun s ↦ telegraphGenCLM A B mu s z) t

/-- Definitional expansion of `telegraphMatKLeft`. -/
theorem telegraphMatKLeft_def (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    telegraphMatKLeft A B mu t z =
      TauCeti.dysonSeriesLeft (fun s ↦ telegraphGenCLM A B mu s z) t := (rfl)

/-- Initial condition `K_left(0, z) = 1`. -/
@[simp, grind =]
theorem telegraphMatKLeft_zero (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu z : ℝ) :
    telegraphMatKLeft A B mu 0 z = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- Left-multiplied ODE `dK_left/dt = (A + Φ_t(z) B) K_left`. -/
theorem hasDerivAt_telegraphMatKLeft_time (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    HasDerivAt (fun s ↦ telegraphMatKLeft A B mu s z)
      (telegraphGenCLM A B mu t z * telegraphMatKLeft A B mu t z) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_telegraphGenCLM A B mu z) t

/-- Exact third-derivative expansion of the repaired right-multiplied matrix multiplier at
`(t, z) = (0, 0)`: `K'''_right(0, 0) = A^3 + μ B A + 2 μ A B - μ^2 B`. -/
theorem iteratedDeriv_three_telegraphMatK_zero (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) :
    iteratedDeriv 3 (fun t ↦ telegraphMatK A B mu t 0) 0 =
      A * (A * A) + mu • (B * A) + (2 * mu) • (A * B) - mu ^ 2 • B := by
  let K : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun t ↦ telegraphMatK A B mu t 0
  let G : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun t ↦ telegraphGenCLM A B mu t 0
  let G' : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun t ↦ (mu * Real.exp (-mu * t)) • B
  let K₁ : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun t ↦ K t * G t
  let K₂ : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun t ↦ K₁ t * G t + K t * G' t
  have hK : ∀ t, HasDerivAt K (K₁ t) t := fun t ↦ hasDerivAt_telegraphMatK_time A B mu t 0
  have hK₁ : ∀ t, HasDerivAt K₁ (K₂ t) t := fun t ↦
    (hK t).mul (hasDerivAt_telegraphGen0 A B mu t)
  have hK₂ : HasDerivAt K₂
      ((K₂ 0 * G 0 + K₁ 0 * G' 0) + (K₁ 0 * G' 0 + K 0 * ((-mu ^ 2 * Real.exp (-mu * 0)) • B))) 0 :=
    ((hK₁ 0).mul (hasDerivAt_telegraphGen0 A B mu 0)).add
      ((hK 0).mul (hasDerivAt_telegraphGen0_deriv B mu 0))
  have hd1 : deriv K = K₁ := funext fun t ↦ (hK t).deriv
  have hd2 : deriv K₁ = K₂ := funext fun t ↦ (hK₁ t).deriv
  rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_one, hK₂.deriv]
  have hG0 : G 0 = A := by simp [G, telegraphGenCLM_def]
  have hG'0 : G' 0 = mu • B := by simp [G']
  have hK0 : K 0 = 1 := telegraphMatK_zero A B mu 0
  have hK1_0 : K₁ 0 = A := by simp [K₁, hK0, hG0]
  have hK2_0 : K₂ 0 = A * A + mu • B := by simp [K₂, hK1_0, hG0, hK0, hG'0]
  rw [hK2_0, hG0, hK1_0, hG'0, hK0]
  simp only [mul_zero, Real.exp_zero, mul_one, one_mul, add_mul, smul_mul_assoc, mul_smul_comm,
    neg_smul, mul_assoc]
  rw [show (2 * mu) • (A * B) = mu • (A * B) + mu • (A * B) by rw [← add_smul]; ring_nf]
  abel

/-- Exact third-derivative expansion of the printed left-multiplied matrix multiplier at
`(t, z) = (0, 0)`: `K'''_left(0, 0) = A^3 + 2 μ B A + μ A B - μ^2 B`. -/
theorem iteratedDeriv_three_telegraphMatKLeft_zero (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) :
    iteratedDeriv 3 (fun t ↦ telegraphMatKLeft A B mu t 0) 0 =
      A * (A * A) + (2 * mu) • (B * A) + mu • (A * B) - mu ^ 2 • B := by
  let L : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun t ↦ telegraphMatKLeft A B mu t 0
  let G : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun t ↦ telegraphGenCLM A B mu t 0
  let G' : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun t ↦ (mu * Real.exp (-mu * t)) • B
  let L₁ : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun t ↦ G t * L t
  let L₂ : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun t ↦ G' t * L t + G t * L₁ t
  have hL : ∀ t, HasDerivAt L (L₁ t) t := fun t ↦ hasDerivAt_telegraphMatKLeft_time A B mu t 0
  have hL₁ : ∀ t, HasDerivAt L₁ (L₂ t) t := fun t ↦
    (hasDerivAt_telegraphGen0 A B mu t).mul (hL t)
  have hL₂ : HasDerivAt L₂
      ((((-mu ^ 2 * Real.exp (-mu * 0)) • B) * L 0 + G' 0 * L₁ 0) +
        (G' 0 * L₁ 0 + G 0 * L₂ 0)) 0 :=
    ((hasDerivAt_telegraphGen0_deriv B mu 0).mul (hL 0)).add
      ((hasDerivAt_telegraphGen0 A B mu 0).mul (hL₁ 0))
  have hd1 : deriv L = L₁ := funext fun t ↦ (hL t).deriv
  have hd2 : deriv L₁ = L₂ := funext fun t ↦ (hL₁ t).deriv
  rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_one, hL₂.deriv]
  have hG0 : G 0 = A := by simp [G, telegraphGenCLM_def]
  have hG'0 : G' 0 = mu • B := by simp [G']
  have hL0 : L 0 = 1 := telegraphMatKLeft_zero A B mu 0
  have hL1_0 : L₁ 0 = A := by simp [L₁, hL0, hG0]
  have hL2_0 : L₂ 0 = mu • B + A * A := by simp [L₂, hL1_0, hG0, hL0, hG'0]
  rw [hL2_0, hG0, hL1_0, hG'0, hL0]
  simp only [mul_zero, Real.exp_zero, mul_one, mul_add, smul_mul_assoc, mul_smul_comm, neg_smul]
  rw [show (2 * mu) • (B * A) = mu • (B * A) + mu • (B * A) by rw [← add_smul]; ring_nf]
  abel

/-- **Erratum #2 discrepancy**: at `(t, z) = (0, 0)`, the printed left-multiplied ODE differs from
the repaired right-multiplied Dyson ODE in its third time derivative by `μ • (B * A - A * B)`. -/
theorem iteratedDeriv_three_telegraphMatKLeft_sub_telegraphMatK
    (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) :
    iteratedDeriv 3 (fun t ↦ telegraphMatKLeft A B mu t 0) 0 -
        iteratedDeriv 3 (fun t ↦ telegraphMatK A B mu t 0) 0 =
      mu • (B * A - A * B) := by
  rw [iteratedDeriv_three_telegraphMatKLeft_zero, iteratedDeriv_three_telegraphMatK_zero]
  rw [show (2 * mu) • (B * A) = mu • (B * A) + mu • (B * A) by rw [← add_smul]; ring_nf,
    show (2 * mu) • (A * B) = mu • (A * B) + mu • (A * B) by rw [← add_smul]; ring_nf, smul_sub]
  abel

/-- Nonzero commutator entry `(B A - A B)_{1, 0} = ν * k_on` for the Peccoud–Ycart promoter
telegraph model. -/
theorem peccoudYcartTelegraph_commutator_entry (kon koff nu mu : ℝ) :
    let G := peccoudYcartTelegraph kon koff nu mu
    (G.matB * G.matA - G.matA * G.matB) 1 0 = nu * kon := by
  intro G
  simp [G, Matrix.mul_apply, Fin.sum_univ_two]

private lemma iteratedDeriv_three_apply_const {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → E →L[ℝ] F) (v : E)
    (h0 : ∀ t, DifferentiableAt ℝ f t) (h1 : ∀ t, DifferentiableAt ℝ (deriv f) t)
    (h2 : DifferentiableAt ℝ (deriv (deriv f)) 0) :
    iteratedDeriv 3 (fun t ↦ f t v) 0 = (iteratedDeriv 3 f 0) v := by
  have hd0 : deriv (fun t ↦ f t v) = fun t ↦ deriv f t v := funext fun t ↦ by
    simpa using ((h0 t).hasDerivAt.clm_apply (hasDerivAt_const t v)).deriv
  have hd1 : deriv (fun t ↦ deriv f t v) = fun t ↦ deriv (deriv f) t v := funext fun t ↦ by
    simpa using ((h1 t).hasDerivAt.clm_apply (hasDerivAt_const t v)).deriv
  have hd2 : deriv (fun t ↦ deriv (deriv f) t v) 0 = (deriv (deriv (deriv f)) 0) v := by
    simpa using (h2.hasDerivAt.clm_apply (hasDerivAt_const 0 v)).deriv
  rw [iteratedDeriv_succ', hd0, iteratedDeriv_succ', hd1, iteratedDeriv_one, hd2,
    iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]

/-- **Erratum #2 Peccoud–Ycart witness**: for any conservative
`peccoudYcartTelegraph kon koff nu mu` with `0 < kon, nu, mu` and `0 ≤ koff` and constant initial
PGF `Z₀(z) = e₀`, `Z_left(t, z) = K_left(t, z) Z₀(Φ_t(z))` has a nonzero `μ ν k_on`
third-derivative discrepancy at `(0, 0)`, disagrees with `telegraphPGFSol`, and cannot solve the
telegraph PDE `eq:telegraph_pgf`. -/
theorem erratum_peccoudYcart_witness {kon koff nu mu : ℝ} (hkon : 0 < kon) (hkoff : 0 ≤ koff)
    (hnu : 0 < nu) (hmu : 0 < mu) :
    let G := peccoudYcartTelegraph kon koff nu mu
    let A := mulVecCLM G.matA
    let B := mulVecCLM G.matB
    let Z₀ : ℝ → (Fin 2 → ℝ) := fun _ ↦ Pi.single 0 1
    let Zleft : ℝ → ℝ → (Fin 2 → ℝ) :=
      fun t z ↦ telegraphMatKLeft A B mu t z (Z₀ (telegraphPhi mu t z))
    IsConservativeTelegraph G ∧
      (iteratedDeriv 3 (fun t ↦ Zleft t 0) 0 -
          iteratedDeriv 3 (fun t ↦ telegraphPGFSol A B mu Z₀ t 0) 0) 1 = mu * (nu * kon) ∧
      (iteratedDeriv 3 (fun t ↦ Zleft t 0) 0 ≠
        iteratedDeriv 3 (fun t ↦ telegraphPGFSol A B mu Z₀ t 0) 0) ∧
      (∃ t, Zleft t 0 ≠ telegraphPGFSol A B mu Z₀ t 0) ∧
      ¬ (Differentiable ℝ (Function.uncurry Zleft) ∧
          ∀ t z, HasDerivAt (fun s ↦ Zleft s z)
            ((A + z • B) (Zleft t z) + (mu * (1 - z)) • deriv (fun w ↦ Zleft t w) z) t) := by
  intro G A B Z₀ Zleft
  have hcons : IsConservativeTelegraph G :=
    isConservativeTelegraph_peccoudYcart hmu hkon.le hkoff hnu.le
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  have hKdiff0 : ∀ t, HasDerivAt (fun s ↦ telegraphMatK A B mu s 0)
      (telegraphMatK A B mu t 0 * telegraphGenCLM A B mu t 0) t :=
    fun t ↦ hasDerivAt_telegraphMatK_time A B mu t 0
  have hKdiff1 : ∀ t, HasDerivAt (deriv fun s ↦ telegraphMatK A B mu s 0)
      ((deriv (fun s ↦ telegraphMatK A B mu s 0) t) * telegraphGenCLM A B mu t 0 +
        telegraphMatK A B mu t 0 * ((mu * Real.exp (-mu * t)) • B)) t := fun t ↦ by
    have hd : deriv (fun s ↦ telegraphMatK A B mu s 0) =
        fun s ↦ telegraphMatK A B mu s 0 * telegraphGenCLM A B mu s 0 :=
      funext fun s ↦ (hKdiff0 s).deriv
    rw [hd]
    exact (hKdiff0 t).mul (hasDerivAt_telegraphGen0 A B mu t)
  have hKdiff2 : DifferentiableAt ℝ (deriv (deriv fun s ↦ telegraphMatK A B mu s 0)) 0 := by
    have hd1 : deriv (fun s ↦ telegraphMatK A B mu s 0) =
        fun s ↦ telegraphMatK A B mu s 0 * telegraphGenCLM A B mu s 0 :=
      funext fun s ↦ (hKdiff0 s).deriv
    have hd2 : deriv (deriv fun s ↦ telegraphMatK A B mu s 0) = fun t ↦
        (telegraphMatK A B mu t 0 * telegraphGenCLM A B mu t 0) * telegraphGenCLM A B mu t 0 +
          telegraphMatK A B mu t 0 * ((mu * Real.exp (-mu * t)) • B) := by
      rw [hd1]; exact funext fun t ↦ ((hKdiff0 t).mul (hasDerivAt_telegraphGen0 A B mu t)).deriv
    rw [hd2]
    exact (((hKdiff0 0).mul (hasDerivAt_telegraphGen0 A B mu 0)).differentiableAt.mul
      (hasDerivAt_telegraphGen0 A B mu 0).differentiableAt).add
      ((hKdiff0 0).differentiableAt.mul (hasDerivAt_telegraphGen0_deriv B mu 0).differentiableAt)
  have hLdiff0 : ∀ t, HasDerivAt (fun s ↦ telegraphMatKLeft A B mu s 0)
      (telegraphGenCLM A B mu t 0 * telegraphMatKLeft A B mu t 0) t :=
    fun t ↦ hasDerivAt_telegraphMatKLeft_time A B mu t 0
  have hLdiff1 : ∀ t, HasDerivAt (deriv fun s ↦ telegraphMatKLeft A B mu s 0)
      (((mu * Real.exp (-mu * t)) • B) * telegraphMatKLeft A B mu t 0 +
        telegraphGenCLM A B mu t 0 * deriv (fun s ↦ telegraphMatKLeft A B mu s 0) t) t :=
    fun t ↦ by
      have hd : deriv (fun s ↦ telegraphMatKLeft A B mu s 0) =
          fun s ↦ telegraphGenCLM A B mu s 0 * telegraphMatKLeft A B mu s 0 :=
        funext fun s ↦ (hLdiff0 s).deriv
      rw [hd]
      exact (hasDerivAt_telegraphGen0 A B mu t).mul (hLdiff0 t)
  have hLdiff2 : DifferentiableAt ℝ (deriv (deriv fun s ↦ telegraphMatKLeft A B mu s 0)) 0 := by
    have hd1 : deriv (fun s ↦ telegraphMatKLeft A B mu s 0) =
        fun s ↦ telegraphGenCLM A B mu s 0 * telegraphMatKLeft A B mu s 0 :=
      funext fun s ↦ (hLdiff0 s).deriv
    have hd2 : deriv (deriv fun s ↦ telegraphMatKLeft A B mu s 0) = fun t ↦
        ((mu * Real.exp (-mu * t)) • B) * telegraphMatKLeft A B mu t 0 +
          telegraphGenCLM A B mu t 0 *
            (telegraphGenCLM A B mu t 0 * telegraphMatKLeft A B mu t 0) := by
      rw [hd1]; exact funext fun t ↦ ((hasDerivAt_telegraphGen0 A B mu t).mul (hLdiff0 t)).deriv
    rw [hd2]
    exact ((hasDerivAt_telegraphGen0_deriv B mu 0).differentiableAt.mul
      (hLdiff0 0).differentiableAt).add
      ((hasDerivAt_telegraphGen0 A B mu 0).differentiableAt.mul
        ((hasDerivAt_telegraphGen0 A B mu 0).mul (hLdiff0 0)).differentiableAt)
  have hgap : (iteratedDeriv 3 (fun t ↦ Zleft t 0) 0 -
      iteratedDeriv 3 (fun t ↦ telegraphPGFSol A B mu Z₀ t 0) 0) 1 = mu * (nu * kon) := by
    have hZ1 : (fun t ↦ Zleft t 0) = fun t ↦ telegraphMatKLeft A B mu t 0 e₀ := rfl
    have hZ2 : (fun t ↦ telegraphPGFSol A B mu Z₀ t 0) = fun t ↦ telegraphMatK A B mu t 0 e₀ :=
      funext fun t ↦ by simp [telegraphPGFSol_def, Z₀, e₀]
    rw [hZ1, hZ2, iteratedDeriv_three_apply_const _ e₀ (fun t ↦ (hLdiff0 t).differentiableAt)
        (fun t ↦ (hLdiff1 t).differentiableAt) hLdiff2,
      iteratedDeriv_three_apply_const _ e₀ (fun t ↦ (hKdiff0 t).differentiableAt)
        (fun t ↦ (hKdiff1 t).differentiableAt) hKdiff2]
    change ((iteratedDeriv 3 (fun t ↦ telegraphMatKLeft A B mu t 0) 0 -
      iteratedDeriv 3 (fun t ↦ telegraphMatK A B mu t 0) 0) e₀) 1 = mu * (nu * kon)
    rw [iteratedDeriv_three_telegraphMatKLeft_sub_telegraphMatK]
    simp only [A, B, ← mulVecCLM_mul, ← mulVecCLM_sub, smul_apply, mulVecCLM_apply,
      Pi.smul_apply, smul_eq_mul, e₀, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply]
    rw [peccoudYcartTelegraph_commutator_entry]
  have hne_deriv : iteratedDeriv 3 (fun t ↦ Zleft t 0) 0 ≠
      iteratedDeriv 3 (fun t ↦ telegraphPGFSol A B mu Z₀ t 0) 0 := by
    intro h
    have h1 := congrFun (sub_eq_zero.mpr h) 1
    rw [hgap, Pi.zero_apply] at h1
    have hpos : 0 < mu * (nu * kon) := mul_pos hmu (mul_pos hnu hkon)
    linarith
  have hne_pt : ∃ t, Zleft t 0 ≠ telegraphPGFSol A B mu Z₀ t 0 := by
    by_contra h
    push Not at h
    exact hne_deriv (congrArg (fun f ↦ iteratedDeriv 3 f 0) (funext h))
  have hnot_pde : ¬ (Differentiable ℝ (Function.uncurry Zleft) ∧
      ∀ t z, HasDerivAt (fun s ↦ Zleft s z)
        ((A + z • B) (Zleft t z) + (mu * (1 - z)) • deriv (fun w ↦ Zleft t w) z) t) := by
    rintro ⟨hWd, hWpde⟩
    have heq := eq_telegraphPGFSol_of_pde A B mu (Z₀ := Z₀) hWd
      (fun z ↦ by simp [Zleft]) hWpde
    obtain ⟨t, ht⟩ := hne_pt
    exact ht (heq t 0)
  exact ⟨hcons, hgap, hne_deriv, hne_pt, hnot_pde⟩

end Erratum2

/-! ### 3. Pure-Degradation Operator Splitting (`sec:purebd_split`) -/

section PureDegradationSplit

/-- Pure mRNA degradation operator `(L_A P)_m = μ ((m + 1) P_{m + 1} - m P_m)`. -/
noncomputable def telegraphPureDeathOp {ι : Type*} (mu : ℝ) (P : ℕ → (ι → ℝ)) (m : ℕ) :
    ι → ℝ :=
  mu • (((m + 1 : ℕ) : ℝ) • P (m + 1) - (m : ℝ) • P m)

/-- Definitional expansion of `telegraphPureDeathOp`. -/
theorem telegraphPureDeathOp_def {ι : Type*} (mu : ℝ) (P : ℕ → (ι → ℝ)) (m : ℕ) :
    telegraphPureDeathOp mu P m =
      mu • (((m + 1 : ℕ) : ℝ) • P (m + 1) - (m : ℝ) • P m) := (rfl)

/-- Lower-triangular switching-plus-production operator `(L_B P)_m = A P_m + B P_{m - 1}`. -/
noncomputable def telegraphBirthSwitchOp {ι : Type*} [Fintype ι] (G : TelegraphMatrices ι)
    (P : ℕ → (ι → ℝ)) (m : ℕ) : ι → ℝ :=
  G.matA.mulVec (P m) + if 1 ≤ m then G.matB.mulVec (P (m - 1)) else 0

/-- Definitional expansion of `telegraphBirthSwitchOp`. -/
theorem telegraphBirthSwitchOp_def {ι : Type*} [Fintype ι] (G : TelegraphMatrices ι)
    (P : ℕ → (ι → ℝ)) (m : ℕ) :
    telegraphBirthSwitchOp G P m =
      G.matA.mulVec (P m) + if 1 ≤ m then G.matB.mulVec (P (m - 1)) else 0 := (rfl)

/-- `telegraphBirthSwitchOp` depends on `P` strictly through levels `≤ m` (no boundary closure
above `m`). -/
theorem telegraphBirthSwitchOp_congr {ι : Type*} [Fintype ι] (G : TelegraphMatrices ι)
    {P₁ P₂ : ℕ → (ι → ℝ)} {m : ℕ} (h : ∀ k ≤ m, P₁ k = P₂ k) :
    telegraphBirthSwitchOp G P₁ m = telegraphBirthSwitchOp G P₂ m := by
  simp only [telegraphBirthSwitchOp_def, h m le_rfl]
  by_cases hm : 1 ≤ m
  · simp [hm, h (m - 1) (Nat.sub_le m 1)]
  · simp [hm]

/-- Exact splitting identity `L = L_A + L_B` for the telegraph master equation (`sec:purebd_split`).
-/
theorem telegraphMasterOp_eq_death_add_birthSwitch {ι : Type*} [Fintype ι]
    (G : TelegraphMatrices ι) (P : ℕ → (ι → ℝ)) (m : ℕ) :
    telegraphMasterOp G P m =
      telegraphPureDeathOp G.mu P m + telegraphBirthSwitchOp G P m := by
  rw [telegraphMasterOp_def, telegraphPureDeathOp_def, telegraphBirthSwitchOp_def]; abel

/-- Closed-form binomial-thinning propagator advancing `P` supported on `{0, ..., M}` under
`L_A` by time `dt` with zero out-of-window truncation. -/
noncomputable def binomialThinningStep {ι : Type*} (mu dt : ℝ) (M : ℕ) (P : ℕ → (ι → ℝ))
    (m : ℕ) : ι → ℝ :=
  ∑ k ∈ Finset.Icc m M,
    ((k.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m * (1 - Real.exp (-mu * dt)) ^ (k - m)) • P k

/-- Definitional expansion of `binomialThinningStep`. -/
theorem binomialThinningStep_def {ι : Type*} (mu dt : ℝ) (M : ℕ) (P : ℕ → (ι → ℝ)) (m : ℕ) :
    binomialThinningStep mu dt M P m =
      ∑ k ∈ Finset.Icc m M,
        ((k.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m *
          (1 - Real.exp (-mu * dt)) ^ (k - m)) • P k := (rfl)

/-- At `dt = 0`, `binomialThinningStep` reduces to the window restriction of `P`. -/
@[simp, grind =]
theorem binomialThinningStep_zero_time {ι : Type*} (mu : ℝ) (M : ℕ) (P : ℕ → (ι → ℝ)) (m : ℕ) :
    binomialThinningStep mu 0 M P m = if m ≤ M then P m else 0 := by
  rw [binomialThinningStep_def]
  simp only [mul_zero, Real.exp_zero, one_pow, mul_one, sub_self]
  by_cases hm : m ≤ M
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k hk hne
      have hkm : m < k := lt_of_le_of_ne (Finset.mem_Icc.mp hk).1 hne.symm
      have hpos : 0 < k - m := by omega
      simp [zero_pow hpos.ne']
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) hnot
  · simp [hm, Finset.Icc_eq_empty (by omega : ¬m ≤ M)]

/-- Above the window (`M < m`), `binomialThinningStep` vanishes identically. -/
@[simp, grind =]
theorem binomialThinningStep_of_gt {ι : Type*} (mu dt : ℝ) {M m : ℕ} (hm : M < m)
    (P : ℕ → (ι → ℝ)) : binomialThinningStep mu dt M P m = 0 := by
  rw [binomialThinningStep_def, Finset.Icc_eq_empty (by omega : ¬m ≤ M), Finset.sum_empty]

/-- Entrywise nonnegativity of `binomialThinningStep` for `0 ≤ μ * dt` and `P ≥ 0`. -/
theorem binomialThinningStep_nonneg {ι : Type*} {mu dt : ℝ} (hdt : 0 ≤ mu * dt) (M : ℕ)
    {P : ℕ → (ι → ℝ)} (hP : ∀ k ≤ M, ∀ i, 0 ≤ P k i) (m : ℕ) (i : ι) :
    0 ≤ binomialThinningStep mu dt M P m i := by
  rw [binomialThinningStep_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hexp0 : 0 ≤ Real.exp (-mu * dt) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-mu * dt) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ (k.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m *
      (1 - Real.exp (-mu * dt)) ^ (k - m) := by
    have h1 : 0 ≤ 1 - Real.exp (-mu * dt) := sub_nonneg.mpr hexp1
    positivity
  exact mul_nonneg hc (hP k (Finset.mem_Icc.mp hk).2 i)

/-- Mass conservation: `∑_{m=0}^M binomialThinningStep mu dt M P m = ∑_{k=0}^M P k`. -/
theorem sum_binomialThinningStep {ι : Type*} (mu dt : ℝ) (M : ℕ) (P : ℕ → (ι → ℝ)) :
    (∑ m ∈ Finset.range (M + 1), binomialThinningStep mu dt M P m) =
      ∑ k ∈ Finset.range (M + 1), P k := by
  simp_rw [binomialThinningStep_def]
  have heq : ∀ m ∈ Finset.range (M + 1),
      (∑ k ∈ Finset.Icc m M,
        ((k.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m *
          (1 - Real.exp (-mu * dt)) ^ (k - m)) • P k) =
      ∑ k ∈ Finset.range (M + 1),
        (if m ≤ k then
          ((k.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m *
            (1 - Real.exp (-mu * dt)) ^ (k - m)) • P k
        else 0) := fun m hm ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  rw [Finset.sum_congr rfl heq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hinner : (∑ m ∈ Finset.range (M + 1),
      if m ≤ k then
        ((k.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m *
          (1 - Real.exp (-mu * dt)) ^ (k - m)) • P k
      else 0) =
      (∑ m ∈ Finset.range (k + 1),
        (Real.exp (-mu * dt)) ^ m * (1 - Real.exp (-mu * dt)) ^ (k - m) * (k.choose m : ℝ)) •
        P k := by
    rw [← Finset.sum_filter, Finset.sum_smul]
    have hf : (Finset.range (M + 1)).filter (· ≤ k) = Finset.range (k + 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf]
    exact Finset.sum_congr rfl fun m _ ↦ by ring_nf
  rw [hinner, ← add_pow (Real.exp (-mu * dt)) (1 - Real.exp (-mu * dt)) k]
  simp

/-- Exact ODE verification: `binomialThinningStep` solves the pure-degradation half-step
`∂_t P_m = (L_A P)_m` for all `m : ℕ` with zero boundary truncation error. -/
theorem hasDerivAt_binomialThinningStep {ι : Type*} (mu dt : ℝ) (M : ℕ)
    (P : ℕ → (ι → ℝ)) (m : ℕ) :
    HasDerivAt (fun s ↦ binomialThinningStep mu s M P m)
      (telegraphPureDeathOp mu (binomialThinningStep mu dt M P) m) dt := by
  have hu : HasDerivAt (fun s ↦ Real.exp (-mu * s)) (-mu * Real.exp (-mu * dt)) dt := by
    have h1 : HasDerivAt (fun s ↦ -mu * s) (-mu) dt := by
      simpa using (hasDerivAt_id dt).const_mul (-mu)
    exact (h1.exp).congr_deriv (by ring)
  have hv : HasDerivAt (fun s ↦ 1 - Real.exp (-mu * s)) (mu * Real.exp (-mu * dt)) dt :=
    ((hasDerivAt_const dt (1 : ℝ)).sub hu).congr_deriv (by ring)
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hterm : ∀ k ∈ Finset.Icc m M,
      HasDerivAt (fun s ↦ ((k.choose m : ℝ) * (Real.exp (-mu * s)) ^ m *
        (1 - Real.exp (-mu * s)) ^ (k - m)) * P k i)
      ((mu * ((m + 1 : ℕ) : ℝ)) * (if m + 1 ≤ k then
        ((k.choose (m + 1) : ℝ) * (Real.exp (-mu * dt)) ^ (m + 1) *
          (1 - Real.exp (-mu * dt)) ^ (k - (m + 1))) * P k i else 0) -
        (mu * (m : ℝ)) * ((k.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m *
          (1 - Real.exp (-mu * dt)) ^ (k - m)) * P k i) dt := by
    intro k hk
    have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
    have hpm : HasDerivAt (fun s ↦ (Real.exp (-mu * s)) ^ m)
        (-mu * (m : ℝ) * (Real.exp (-mu * dt)) ^ m) dt := by
      refine (hu.pow m).congr_deriv ?_
      rcases m with _ | m
      · simp
      · rw [Nat.add_sub_cancel, pow_succ']; ring
    have hpk : HasDerivAt (fun s ↦ (1 - Real.exp (-mu * s)) ^ (k - m))
        (((k - m : ℕ) : ℝ) * (1 - Real.exp (-mu * dt)) ^ (k - m - 1) *
          (mu * Real.exp (-mu * dt))) dt := hv.pow (k - m)
    refine (((hpm.const_mul (k.choose m : ℝ)).mul hpk).mul_const (P k i)).congr_deriv ?_
    by_cases hm1 : m + 1 ≤ k
    · simp only [hm1, ↓reduceIte]
      have hch : (k.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
          (k.choose m : ℝ) * ((k - m : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq k m
      have hs1 : k - (m + 1) = k - m - 1 := by omega
      have hs2 : k - m = (k - m - 1) + 1 := by omega
      have hpow2 : (1 - Real.exp (-mu * dt)) ^ (k - m) =
          (1 - Real.exp (-mu * dt)) ^ (k - m - 1) * (1 - Real.exp (-mu * dt)) := by
        rw [hs2, pow_succ, Nat.add_sub_cancel]
      rw [hs1, pow_succ (Real.exp (-mu * dt)) m, hpow2]
      calc ((k.choose m : ℝ) * (-mu * (m : ℝ) * (Real.exp (-mu * dt)) ^ m) *
              ((1 - Real.exp (-mu * dt)) ^ (k - m - 1) * (1 - Real.exp (-mu * dt))) +
            (k.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m *
              (((k - m : ℕ) : ℝ) * (1 - Real.exp (-mu * dt)) ^ (k - m - 1) *
                (mu * Real.exp (-mu * dt)))) * P k i
          = mu * (((k.choose m : ℝ) * ((k - m : ℕ) : ℝ)) *
              ((Real.exp (-mu * dt)) ^ m * Real.exp (-mu * dt)) *
                (1 - Real.exp (-mu * dt)) ^ (k - m - 1) * P k i) -
            mu * (m : ℝ) * ((k.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m *
              ((1 - Real.exp (-mu * dt)) ^ (k - m - 1) * (1 - Real.exp (-mu * dt)))) * P k i := by
            ring
        _ = (mu * ((m + 1 : ℕ) : ℝ)) * (((k.choose (m + 1) : ℝ) *
              ((Real.exp (-mu * dt)) ^ m * Real.exp (-mu * dt)) *
                (1 - Real.exp (-mu * dt)) ^ (k - m - 1)) * P k i) -
            (mu * (m : ℝ)) * ((k.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m *
              ((1 - Real.exp (-mu * dt)) ^ (k - m - 1) * (1 - Real.exp (-mu * dt)))) * P k i := by
            rw [← hch]; ring
    · have heq : k = m := by omega
      subst heq
      simp [show ¬(k + 1 ≤ k) by omega]
  have hs := HasDerivAt.fun_sum hterm
  have heq : (fun s ↦ binomialThinningStep mu s M P m i) = fun y ↦
      ∑ x ∈ Finset.Icc m M, ((x.choose m : ℝ) * (Real.exp (-mu * y)) ^ m *
        (1 - Real.exp (-mu * y)) ^ (x - m)) * P x i :=
    funext fun y ↦ by simp [binomialThinningStep_def]
  rw [heq]
  refine hs.congr_deriv ?_
  rw [Finset.sum_sub_distrib, telegraphPureDeathOp_def]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply, mul_sub,
    binomialThinningStep_def]
  have hsum1 : (∑ x ∈ Finset.Icc m M, (mu * ((m + 1 : ℕ) : ℝ)) *
        (if m + 1 ≤ x then
          ((x.choose (m + 1) : ℝ) * (Real.exp (-mu * dt)) ^ (m + 1) *
            (1 - Real.exp (-mu * dt)) ^ (x - (m + 1))) * P x i
        else 0)) =
      mu * (((m + 1 : ℕ) : ℝ) * ∑ x ∈ Finset.Icc (m + 1) M,
        ((x.choose (m + 1) : ℝ) * (Real.exp (-mu * dt)) ^ (m + 1) *
          (1 - Real.exp (-mu * dt)) ^ (x - (m + 1))) * P x i) := by
    rw [← Finset.mul_sum, mul_assoc]
    congr 2
    by_cases hmM : m + 1 ≤ M
    · have hIcc : Finset.Icc m M = insert m (Finset.Icc (m + 1) M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp only [show ¬(m + 1 ≤ m) by omega, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).1]
    · have h1 : ∀ k ∈ Finset.Icc m M, ¬(m + 1 ≤ k) := fun k hk ↦ by
        have := Finset.mem_Icc.mp hk; omega
      rw [Finset.Icc_eq_empty hmM, Finset.sum_empty]
      exact Finset.sum_eq_zero fun k hk ↦ by simp [h1 k hk]
  have hsum2 : (∑ x ∈ Finset.Icc m M, (mu * (m : ℝ)) *
        ((x.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m *
          (1 - Real.exp (-mu * dt)) ^ (x - m)) * P x i) =
      mu * ((m : ℝ) * ∑ x ∈ Finset.Icc m M,
        ((x.choose m : ℝ) * (Real.exp (-mu * dt)) ^ m *
          (1 - Real.exp (-mu * dt)) ^ (x - m)) * P x i) := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum1, hsum2]

end PureDegradationSplit


end Papers.arxiv_2605_17186

end
