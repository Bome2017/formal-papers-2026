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

public import Papers.arxiv_2605_16631.SOFStabilization

/-!
# Section 6 Numerical Example Systems (Examples 1–4)

Concrete matrix, delay, 4-PI operator, and closed-loop PIE parametrizations for Examples 1–4
in Section 6 of Braghini, Tognetti, and Peet (`arXiv:2605.16631v1`).

## Main declarations

- `Papers.arxiv_2605_16631.ex1_pie_system`: single-delay 4-state system (`k = 1000`, `l = 0.4`,
  `τ = 0.1`).
- `Papers.arxiv_2605_16631.ex2_pie_system`: single-delay 4-state system (`τ = 20`).
- `Papers.arxiv_2605_16631.ex3_pie_system`: single-delay 4-state system (`τ = 0.45`).
- `Papers.arxiv_2605_16631.ex4_pie_system`: two-delay 2-state system (`τ = (1, 2)`).

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: Section 6, Examples 1–4.
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial

public section

/-- State matrix $A$ for Example 1 (`k = 1000, l = 0.4, g = 9.8, m = 0.1, M = 1`). -/
@[expose] noncomputable def ex1A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
    -2000, 0, -0.98, 0;
    0, 0, 0, 1;
    5000, 0, 26.95, 0]

/-- Delay state matrix $A_1 = 0$ for Example 1. -/
@[expose] noncomputable def ex1A₁ : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := ![0]

/-- Input matrix $B$ for Example 1 (`M = 1, l = 0.4`). -/
@[expose] noncomputable def ex1B : Matrix (Fin 4) (Fin 1) ℝ := !![0; 1; 0; -2.5]

/-- Output submatrix $C_0$ for Example 1. -/
@[expose] noncomputable def ex1C₀ : Matrix (Fin 2) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, 1, 0]

/-- Output matrix $C = [C_0^T, 0]^T$ for Example 1. -/
@[expose] noncomputable def ex1C : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Delayed output matrices $C_1 = [0, C_0^T]^T$ for Example 1. -/
@[expose] noncomputable def ex1C₁ : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0]]

/-- Delay $\tau_1 = 0.1$ for Example 1. -/
@[expose] noncomputable def ex1τ : Fin 1 → ℝ := ![0.1]

/-- Reported SOF gain $L$ for Example 1 ($\alpha = 1.8154$). -/
@[expose] noncomputable def ex1L : Matrix (Fin 1) (Fin 4) ℝ :=
  !![2374.12, 321.31, -317.25, -209.37]

/-- Exact 4-PI parametrization and closed-loop identity for Example 1. -/
theorem ex1_pie_system :
    (∀ i, 0 < ex1τ i) ∧ (∀ i, ex1τ i ≤ 0.1) ∧
    IsFourPI (pieT 1 4) ∧ IsFourPI (pieA ex1A ex1A₁ ex1τ) ∧
    IsFourPI (pieBParams 1 ex1B).toCLM ∧ IsFourPI (pieCParams ex1C ex1C₁).toCLM ∧
    pieA ex1A ex1A₁ ex1τ +
      (pieB 1 ex1B).comp ((Matrix.toEuclideanLin ex1L).toContinuousLinearMap.comp
        (pieC ex1C ex1C₁)) =
      pieA (ex1A + ex1B * ex1L * ex1C) (fun i => ex1A₁ i + ex1B * ex1L * ex1C₁ i) ex1τ :=
  ⟨fun i => by fin_cases i; norm_num [ex1τ],
   fun i => by fin_cases i; norm_num [ex1τ],
   isFourPI_pieT 1 4, isFourPI_pieA ex1A ex1A₁ ex1τ,
   isFourPI_pieBParams 1 ex1B, isFourPI_pieCParams ex1C ex1C₁,
   pie_closed_loop_op_eq ex1A ex1A₁ ex1B ex1C ex1C₁ ex1L ex1τ⟩

/-- State matrix $A$ for Example 2. -/
@[expose] noncomputable def ex2A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 1, 0, 0; 1, -1, 0, 0]

/-- Delay state matrix $A_1 = 0.1 A$ for Example 2. -/
@[expose] noncomputable def ex2A₁ : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := ![(0.1 : ℝ) • ex2A]

/-- Input matrix $B$ for Example 2. -/
@[expose] noncomputable def ex2B : Matrix (Fin 4) (Fin 1) ℝ := !![0; 0; 1; 0]

/-- Output matrix $C = [0, I_2, 0]$ for Example 2. -/
@[expose] noncomputable def ex2C : Matrix (Fin 2) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 1, 0]

/-- Delayed output matrix $C_1 = 0$ for Example 2. -/
@[expose] noncomputable def ex2C₁ : Fin 1 → Matrix (Fin 2) (Fin 4) ℝ := ![0]

/-- Delay $\tau_1 = 20$ for Example 2. -/
@[expose] noncomputable def ex2τ : Fin 1 → ℝ := ![20]

/-- Reported SOF gain $L$ for Example 2 ($\alpha = 10^{-12}$). -/
@[expose] noncomputable def ex2L : Matrix (Fin 1) (Fin 2) ℝ := !![-0.055832, -1.9481]

/-- Exact 4-PI parametrization and closed-loop identity for Example 2. -/
theorem ex2_pie_system :
    (∀ i, 0 < ex2τ i) ∧ (∀ i, ex2τ i ≤ 20) ∧
    IsFourPI (pieT 1 4) ∧ IsFourPI (pieA ex2A ex2A₁ ex2τ) ∧
    IsFourPI (pieBParams 1 ex2B).toCLM ∧ IsFourPI (pieCParams ex2C ex2C₁).toCLM ∧
    pieA ex2A ex2A₁ ex2τ +
      (pieB 1 ex2B).comp ((Matrix.toEuclideanLin ex2L).toContinuousLinearMap.comp
        (pieC ex2C ex2C₁)) =
      pieA (ex2A + ex2B * ex2L * ex2C) (fun i => ex2A₁ i + ex2B * ex2L * ex2C₁ i) ex2τ :=
  ⟨fun i => by fin_cases i; norm_num [ex2τ],
   fun i => by fin_cases i; norm_num [ex2τ],
   isFourPI_pieT 1 4, isFourPI_pieA ex2A ex2A₁ ex2τ,
   isFourPI_pieBParams 1 ex2B, isFourPI_pieCParams ex2C ex2C₁,
   pie_closed_loop_op_eq ex2A ex2A₁ ex2B ex2C ex2C₁ ex2L ex2τ⟩

/-- State matrix $A$ for Example 3. -/
@[expose] noncomputable def ex3A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-0.2, 0, 0, 0; 0, 0, 0, -1; -1, 0, -1, 1; 0, 1, 1, 0]

/-- Delay state matrix $A_1$ for Example 3. -/
@[expose] noncomputable def ex3A₁ : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![-0.8, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]]

/-- Input matrix $B$ for Example 3. -/
@[expose] noncomputable def ex3B : Matrix (Fin 4) (Fin 1) ℝ := !![0; 1; 0; 0]

/-- Output matrix $C = [0, I_2, 0]$ for Example 3. -/
@[expose] noncomputable def ex3C : Matrix (Fin 2) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 1, 0]

/-- Delayed output matrix $C_1 = 0$ for Example 3. -/
@[expose] noncomputable def ex3C₁ : Fin 1 → Matrix (Fin 2) (Fin 4) ℝ := ![0]

/-- Delay $\tau_1 = 0.45$ for Example 3. -/
@[expose] noncomputable def ex3τ : Fin 1 → ℝ := ![0.45]

/-- Reported SOF gain $L$ for Example 3 ($\alpha = 10^{-12}$). -/
@[expose] noncomputable def ex3L : Matrix (Fin 1) (Fin 2) ℝ := !![-2.8216, -3.392]

/-- Exact 4-PI parametrization and closed-loop identity for Example 3. -/
theorem ex3_pie_system :
    (∀ i, 0 < ex3τ i) ∧ (∀ i, ex3τ i ≤ 0.45) ∧
    IsFourPI (pieT 1 4) ∧ IsFourPI (pieA ex3A ex3A₁ ex3τ) ∧
    IsFourPI (pieBParams 1 ex3B).toCLM ∧ IsFourPI (pieCParams ex3C ex3C₁).toCLM ∧
    pieA ex3A ex3A₁ ex3τ +
      (pieB 1 ex3B).comp ((Matrix.toEuclideanLin ex3L).toContinuousLinearMap.comp
        (pieC ex3C ex3C₁)) =
      pieA (ex3A + ex3B * ex3L * ex3C) (fun i => ex3A₁ i + ex3B * ex3L * ex3C₁ i) ex3τ :=
  ⟨fun i => by fin_cases i; norm_num [ex3τ],
   fun i => by fin_cases i; norm_num [ex3τ],
   isFourPI_pieT 1 4, isFourPI_pieA ex3A ex3A₁ ex3τ,
   isFourPI_pieBParams 1 ex3B, isFourPI_pieCParams ex3C ex3C₁,
   pie_closed_loop_op_eq ex3A ex3A₁ ex3B ex3C ex3C₁ ex3L ex3τ⟩

/-- State matrix $A$ for Example 4. -/
@[expose] noncomputable def ex4A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 2; 0, 1]

/-- Delay state matrices $A_1, A_2$ for Example 4. -/
@[expose] noncomputable def ex4Aᵢ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![0.6, -0.4; 0, 0], !![0, 0; 0, -0.5]]

/-- Input matrix $B$ for Example 4. -/
@[expose] noncomputable def ex4B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Output matrix $C$ for Example 4. -/
@[expose] noncomputable def ex4C : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

/-- Delayed output matrices $C_1 = C_2 = 0$ for Example 4. -/
@[expose] noncomputable def ex4Cᵢ : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![0, 0]

/-- Delays $\tau_1 = 1, \tau_2 = 2$ for Example 4. -/
@[expose] noncomputable def ex4τ : Fin 2 → ℝ := ![1, 2]

/-- Reported SOF gain $L$ for Example 4 ($\alpha = 10^{-12}$). -/
@[expose] noncomputable def ex4L : Matrix (Fin 1) (Fin 1) ℝ := !![-6.792]

/-- Exact 4-PI parametrization and closed-loop identity for Example 4. -/
theorem ex4_pie_system :
    (∀ i, 0 < ex4τ i) ∧ (∀ i, ex4τ i ≤ 2) ∧
    IsFourPI (pieT 2 2) ∧ IsFourPI (pieA ex4A ex4Aᵢ ex4τ) ∧
    IsFourPI (pieBParams 2 ex4B).toCLM ∧ IsFourPI (pieCParams ex4C ex4Cᵢ).toCLM ∧
    pieA ex4A ex4Aᵢ ex4τ +
      (pieB 2 ex4B).comp ((Matrix.toEuclideanLin ex4L).toContinuousLinearMap.comp
        (pieC ex4C ex4Cᵢ)) =
      pieA (ex4A + ex4B * ex4L * ex4C) (fun i => ex4Aᵢ i + ex4B * ex4L * ex4Cᵢ i) ex4τ :=
  ⟨fun i => by fin_cases i <;> norm_num [ex4τ],
   fun i => by fin_cases i <;> norm_num [ex4τ],
   isFourPI_pieT 2 2, isFourPI_pieA ex4A ex4Aᵢ ex4τ,
   isFourPI_pieBParams 2 ex4B, isFourPI_pieCParams ex4C ex4Cᵢ,
   pie_closed_loop_op_eq ex4A ex4Aᵢ ex4B ex4C ex4Cᵢ ex4L ex4τ⟩

end

end Papers.arxiv_2605_16631
