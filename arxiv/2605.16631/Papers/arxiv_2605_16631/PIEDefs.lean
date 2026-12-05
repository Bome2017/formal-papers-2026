module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.Defs

/-!
# PIE Parametrization and DDE / PIE Solution Definitions

4-PI operator parametrization `{pieT, pieA, pieB, pieC}` for multi-delay DDEs (Equation 6) and
solution / exponential stability definitions for DDEs and PIEs (Equations 1–2, 5;
Definitions 4–5) of Braghini, Tognetti, and Peet (`arXiv:2605.16631v1`).

## Main declarations

- `Papers.arxiv_2605_16631.pieTParams`, `Papers.arxiv_2605_16631.pieAParams`,
  `Papers.arxiv_2605_16631.pieBParams`, `Papers.arxiv_2605_16631.pieCParams`: 4-PI parameters
  representing a multi-delay DDE.
- `Papers.arxiv_2605_16631.pieT`, `Papers.arxiv_2605_16631.pieA`,
  `Papers.arxiv_2605_16631.pieB`, `Papers.arxiv_2605_16631.pieC`: bounded linear operators
  for the PIE representation.
- `Papers.arxiv_2605_16631.IsSobolevHistory`, `Papers.arxiv_2605_16631.historyLInfNorm`,
  `Papers.arxiv_2605_16631.IsDDESol`, `Papers.arxiv_2605_16631.IsClosedLoopDDESol`,
  `Papers.arxiv_2605_16631.IsDDEExpStable`, `Papers.arxiv_2605_16631.IsPIESol`,
  `Papers.arxiv_2605_16631.IsPIEExpStable`: DDE/PIE solutions and exponential stability.

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: `\label{DDE}`, `\label{def:stabilityPIE}`.
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial

public section

/-! ### PIE Representation of Multi-Delay DDEs (Equation 6) -/

/-- 4-PI parameters for the state-to-fundamental-state operator
$\mathcal{T} \in \Pi_{mK, mK}^{m, m}$ in Equation (6). -/
@[expose] noncomputable def pieTParams (K m : ℕ) : FourPIParams m (m * K) m (m * K) where
  P := 1
  Q₁ := 0
  Q₂ := fun idx j => if (finProdFinEquiv.symm idx).1 = j then 1 else 0
  R₀ := 0
  R₁ := 0
  R₂ := fun idx₁ idx₂ => if idx₁ = idx₂ then -1 else 0

/-- 4-PI parameters for the system dynamics operator
$\mathcal{A} \in \Pi_{mK, mK}^{m, m}$ in Equation (6). -/
@[expose] noncomputable def pieAParams {K m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (τ : Fin K → ℝ) :
    FourPIParams m (m * K) m (m * K) where
  P := A + ∑ k : Fin K, Aᵢ k
  Q₁ := fun i idx =>
    let rk := finProdFinEquiv.symm idx
    Polynomial.C (-Aᵢ rk.2 i rk.1)
  Q₂ := 0
  R₀ := fun idx₁ idx₂ =>
    if idx₁ = idx₂ then Polynomial.C ((τ (finProdFinEquiv.symm idx₁).2)⁻¹) else 0
  R₁ := 0
  R₂ := 0

/-- 4-PI parameters for the input operator
$\mathcal{B} \in \Pi_{mK, 0}^{m, n_u}$ in Equation (6). -/
@[expose] noncomputable def pieBParams (K : ℕ) {m n_u : ℕ} (B : Matrix (Fin m) (Fin n_u) ℝ) :
    FourPIParams m (m * K) n_u 0 where
  P := B
  Q₁ := 0
  Q₂ := 0
  R₀ := 0
  R₁ := 0
  R₂ := 0

/-- 4-PI parameters for the output operator
$\mathcal{C} \in \Pi_{0, mK}^{n_y, m}$ in Equation (6). -/
@[expose] noncomputable def pieCParams {K m n_y : ℕ} (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ) :
    FourPIParams n_y 0 m (m * K) where
  P := C + ∑ k : Fin K, Cᵢ k
  Q₁ := fun i idx =>
    let rk := finProdFinEquiv.symm idx
    Polynomial.C (-Cᵢ rk.2 i rk.1)
  Q₂ := 0
  R₀ := 0
  R₁ := 0
  R₂ := 0

/-- Bounded linear operator $\mathcal{T} \in \mathcal{L}(\mathbb{R}L_2^{m, mK})$
for a $K$-delay system in $\mathbb{R}^m$. -/
@[expose] noncomputable def pieT (K m : ℕ) : RL2 m (m * K) →L[ℝ] RL2 m (m * K) :=
  (pieTParams K m).toCLM

/-- Bounded linear operator $\mathcal{A} \in \mathcal{L}(\mathbb{R}L_2^{m, mK})$
for a $K$-delay system in $\mathbb{R}^m$. -/
@[expose] noncomputable def pieA {K m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (τ : Fin K → ℝ) :
    RL2 m (m * K) →L[ℝ] RL2 m (m * K) :=
  (pieAParams A Aᵢ τ).toCLM

/-- Bounded linear operator $\mathcal{B} : \mathbb{R}^{n_u} \toL[\mathbb{R}] \mathbb{R}L_2^{m, mK}$
for a $K$-delay system. -/
@[expose] noncomputable def pieB (K : ℕ) {m n_u : ℕ} (B : Matrix (Fin m) (Fin n_u) ℝ) :
    EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m (m * K) :=
  (pieBParams K B).toCLM.comp (rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap

/-- Bounded linear operator $\mathcal{C} : \mathbb{R}L_2^{m, mK} \toL[\mathbb{R}] \mathbb{R}^{n_y}$
for a $K$-delay system. -/
@[expose] noncomputable def pieC {K m n_y : ℕ} (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ) :
    RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin n_y) :=
  (rl2ZeroEquiv n_y).symm.toLinearIsometry.toContinuousLinearMap.comp (pieCParams C Cᵢ).toCLM

/-- Unfolding lemma for `pieTParams`. -/
theorem pieTParams_def (K m : ℕ) :
    pieTParams K m = ⟨1, 0, fun idx j => if (finProdFinEquiv.symm idx).1 = j then 1 else 0,
      0, 0, fun idx₁ idx₂ => if idx₁ = idx₂ then -1 else 0⟩ := rfl
/-- Unfolding lemma for `pieAParams`. -/
theorem pieAParams_def {K m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (τ : Fin K → ℝ) :
    pieAParams A Aᵢ τ = ⟨A + ∑ k : Fin K, Aᵢ k,
      fun i idx => let rk := finProdFinEquiv.symm idx; Polynomial.C (-Aᵢ rk.2 i rk.1),
      0, fun idx₁ idx₂ =>
        if idx₁ = idx₂ then Polynomial.C ((τ (finProdFinEquiv.symm idx₁).2)⁻¹) else 0,
      0, 0⟩ := rfl
/-- Unfolding lemma for `pieBParams`. -/
theorem pieBParams_def (K : ℕ) {m n_u : ℕ} (B : Matrix (Fin m) (Fin n_u) ℝ) :
    pieBParams K B = ⟨B, 0, 0, 0, 0, 0⟩ := rfl
/-- Unfolding lemma for `pieCParams`. -/
theorem pieCParams_def {K m n_y : ℕ} (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ) :
    pieCParams C Cᵢ = ⟨C + ∑ k : Fin K, Cᵢ k,
      fun i idx => let rk := finProdFinEquiv.symm idx; Polynomial.C (-Cᵢ rk.2 i rk.1),
      0, 0, 0, 0⟩ := rfl
/-- Unfolding lemma for `pieT`. -/
theorem pieT_def (K m : ℕ) : pieT K m = (pieTParams K m).toCLM := rfl
/-- Unfolding lemma for `pieA`. -/
theorem pieA_def {K m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (τ : Fin K → ℝ) :
    pieA A Aᵢ τ = (pieAParams A Aᵢ τ).toCLM := rfl
/-- Unfolding lemma for `pieB`. -/
theorem pieB_def (K : ℕ) {m n_u : ℕ} (B : Matrix (Fin m) (Fin n_u) ℝ) :
    pieB K B =
      (pieBParams K B).toCLM.comp (rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap := rfl
/-- Unfolding lemma for `pieC`. -/
theorem pieC_def {K m n_y : ℕ} (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ) :
    pieC C Cᵢ =
      (rl2ZeroEquiv n_y).symm.toLinearIsometry.toContinuousLinearMap.comp (pieCParams C Cᵢ).toCLM :=
  rfl

theorem isFourPI_pieT (K m : ℕ) : IsFourPI (pieT K m) := ⟨pieTParams K m, rfl⟩

theorem isFourPI_pieA {K m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (τ : Fin K → ℝ) :
    IsFourPI (pieA A Aᵢ τ) := ⟨pieAParams A Aᵢ τ, rfl⟩

theorem isFourPI_pieBParams (K : ℕ) {m n_u : ℕ} (B : Matrix (Fin m) (Fin n_u) ℝ) :
    IsFourPI (pieBParams K B).toCLM := ⟨pieBParams K B, rfl⟩

theorem isFourPI_pieCParams {K m n_y : ℕ} (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ) :
    IsFourPI (pieCParams C Cᵢ).toCLM := ⟨pieCParams C Cᵢ, rfl⟩

/-! ### DDE and PIE Solutions and Exponential Stability (Equations 1–2, 5; Definitions 4–5) -/

/-- Sobolev initial history $x_0 \in W^m[-\tau_{\max}, 0]$ with $L_2$-integrable derivative $dx_0$
satisfying the Fundamental Theorem of Calculus on $[-\tau_{\max}, 0]$. -/
@[expose] def IsSobolevHistory {m : ℕ} (τ_max : ℝ)
    (x₀ dx₀ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  MemLp dx₀ 2 (MeasureTheory.volume.restrict (Set.Icc (-τ_max) 0)) ∧
  ∀ a b : ℝ, -τ_max ≤ a → a ≤ b → b ≤ 0 → ∫ r in a..b, dx₀ r = x₀ b - x₀ a

/-- Supremum norm $\|x_0\|_{L_\infty}$ over $[-\tau_{\max}, 0]$. -/
@[expose] noncomputable def historyLInfNorm {m : ℕ} (τ_max : ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup ((fun t => ‖x₀ t‖) '' Set.Icc (-τ_max) 0)

/-- Solution $(x, y)$ of the multi-delay DDE (Equation 1) with input $u$ and initial history $x_0$
on $[-\tau_{\max}, 0]$, where $dx$ represents $\dot{x}$. -/
@[expose] def IsDDESol {K m n_u n_y : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n_u) ℝ)
    (C : Matrix (Fin n_y) (Fin m) ℝ) (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (τ : Fin K → ℝ) (τ_max : ℝ)
    (x₀ dx₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (x dx : ℝ → EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u))
    (y : ℝ → EuclideanSpace ℝ (Fin n_y)) : Prop :=
  IsSobolevHistory τ_max x₀ dx₀ ∧
  (∀ t ∈ Set.Icc (-τ_max) 0, x t = x₀ t ∧ dx t = dx₀ t) ∧
  (∀ T : ℝ, 0 ≤ T → MemLp dx 2 (MeasureTheory.volume.restrict (Set.Icc (-τ_max) T))) ∧
  (∀ a b : ℝ, -τ_max ≤ a → a ≤ b → ∫ r in a..b, dx r = x b - x a) ∧
  (∀ t : ℝ, 0 ≤ t →
    dx t = (Matrix.toEuclideanLin A) (x t) +
      (∑ i : Fin K, (Matrix.toEuclideanLin (Aᵢ i)) (x (t - τ i))) +
      (Matrix.toEuclideanLin B) (u t)) ∧
  (∀ t : ℝ, 0 ≤ t →
    y t = (Matrix.toEuclideanLin C) (x t) +
      ∑ i : Fin K, (Matrix.toEuclideanLin (Cᵢ i)) (x (t - τ i)))

/-- Closed-loop multi-delay DDE (Equation 2) under static output feedback $u(t) = L y(t)$. -/
@[expose] def IsClosedLoopDDESol {K m n_u n_y : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n_u) ℝ)
    (C : Matrix (Fin n_y) (Fin m) ℝ) (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (L : Matrix (Fin n_u) (Fin n_y) ℝ) (τ : Fin K → ℝ) (τ_max : ℝ)
    (x₀ dx₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (x dx : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsDDESol (n_u := n_u) (n_y := n_y) (A + B * L * C) (fun i => Aᵢ i + B * L * Cᵢ i)
    0 0 (fun _ => 0) τ τ_max x₀ dx₀ x dx (fun _ => 0) (fun _ => 0)

/-- Exponential stability of the unforced DDE with decay rate $\alpha > 0$ (Definition 4). -/
@[expose] def IsDDEExpStable {K m n_u n_y : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n_u) ℝ)
    (C : Matrix (Fin n_y) (Fin m) ℝ) (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (τ : Fin K → ℝ) (τ_max : ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∃ M : ℝ, 0 < M ∧
    ∀ (x₀ dx₀ x dx : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n_y)),
      IsDDESol A Aᵢ B C Cᵢ τ τ_max x₀ dx₀ x dx (fun _ => 0) y →
      ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ M * historyLInfNorm τ_max x₀ * Real.exp (-α * t)

/-- Solution $(\mathbf{x}, y)$ of the Partial Integral Equation (Equation 5) on
$t \ge 0$ in the $W^{1,2}_{\mathrm{loc}}$ Carathéodory integral sense:
$\mathcal{A}\mathbf{x} + \mathcal{B}u \in L_{2,\mathrm{loc}}[0, \infty)$,
$\int_a^b (\mathcal{A}\mathbf{x}(r) + \mathcal{B}u(r))\,dr =
  \mathcal{T}\mathbf{x}(b) - \mathcal{T}\mathbf{x}(a)$ for $0 \le a \le b$, and
$y(t) = \mathcal{C}\mathbf{x}(t)$ for $t \ge 0$. -/
@[expose] def IsPIESol {m n n_u n_y : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (x : ℝ → RL2 m n)
    (u : ℝ → EuclideanSpace ℝ (Fin n_u))
    (y : ℝ → EuclideanSpace ℝ (Fin n_y)) : Prop :=
  (∀ T_end : ℝ, 0 ≤ T_end →
    MemLp (fun t => A (x t) + B (u t)) 2 (MeasureTheory.volume.restrict (Set.Icc 0 T_end))) ∧
  (∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ r in a..b, (A (x r) + B (u r)) = T (x b) - T (x a)) ∧
  (∀ t : ℝ, 0 ≤ t → y t = C (x t))

/-- Exponential stability of the unforced PIE with decay rate $\alpha > 0$ (Definition 5). -/
@[expose] def IsPIEExpStable {m n n_u n_y : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (α : ℝ) : Prop :=
  0 < α ∧ ∃ M : ℝ, 0 < M ∧
    ∀ (x : ℝ → RL2 m n) (y : ℝ → EuclideanSpace ℝ (Fin n_y)),
      IsPIESol T A B C x (fun _ => 0) y →
      ∀ t : ℝ, 0 ≤ t → ‖T (x t)‖ ≤ M * ‖T (x 0)‖ * Real.exp (-α * t)

end

end Papers.arxiv_2605_16631
