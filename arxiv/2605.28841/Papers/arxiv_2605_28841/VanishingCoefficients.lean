module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, "On
   Ramanujan's $q$-Continued Fractions of Order Thirty-Four and Sixty-Eight", arXiv:2605.28841,
   https://arxiv.org/abs/2605.28841. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28841.Defs
public import PaperLib.NumberTheory.QSeries.AndrewsBressoud
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Section 3: Vanishing Coefficients in the Series Expansions of $X_i^*$ and $Y_i^*$

Formalizes Section 3 of Dipika Sarkar and S. N. Fathima, *On Ramanujan's $q$-Continued Fractions
of Order Thirty-Four and Sixty-Eight* (`arXiv:2605.28841`), completely under standard Lean axioms:

* Convergent Maclaurin series existence on the open unit disk $\lVert q \rVert < 1$ for
  `XStar i q`, `(XStar i q)⁻¹`, `YStar i q`, and `(YStar i q)⁻¹` (`exists_hasSum_XStar`,
  `exists_hasSum_XStar_inv`, `exists_hasSum_YStar`, `exists_hasSum_YStar_inv`), ensuring
  non-vacuity of every vanishing-coefficient theorem.
* **Theorem 3.1** (`theorem_3_1`) and all seven remaining order-34 rows of **Remark 3.1**
  (`remark_3_1_X2_inv` through `remark_3_1_X8_inv`), using the intended reciprocal series for
  $1/X_2^*, 1/X_4^*, 1/X_6^*, 1/X_8^*$.
* **Theorem 3.2** (`theorem_3_2`) and all fifteen remaining order-68 rows of **Remark 3.2**
  (`remark_3_2_Y1` through `remark_3_2_Y8_inv`), using the intended reciprocal series for
  $1/Y_1^*, \dots, 1/Y_8^*$.
* Concrete counterexamples to the uninverted copy-paste display typo in the reciprocal rows of
  Theorem 3.2 and Remarks 3.1--3.2 (`remark_3_1_X8_uninverted_counterexample`,
  `theorem_3_2_Y7_uninverted_counterexample`, `remark_3_2_Y8_uninverted_counterexample`).
-/

public section

namespace Papers.arxiv_2605_28841

open QSeries TauCeti Filter Topology

/-! ### 1. Power-series existence on the open unit disk -/

/-- Existence of a convergent power-series expansion on $\lVert q \rVert < 1$ for `XStar i q`. -/
theorem exists_hasSum_XStar (i : Fin 8) :
    ∃ c : ℕ → ℂ, ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n ↦ c n * q ^ n) (XStar i q) := by
  have hi : i.val < 8 := i.isLt
  obtain ⟨c, hc⟩ := QSeries.exists_hasSum_qPochhammerInf_quotient
    (a₁ := 8 - i.val) (a₂ := 26 + i.val) (b₁ := 9 + i.val) (b₂ := 25 - i.val) (m := 34)
    (by omega) (by omega) (by omega)
  exact ⟨c, fun q hq ↦ by simpa only [XStar_def] using hc q hq⟩

/-- Existence of a convergent power-series expansion on $\lVert q \rVert < 1$ for
`(XStar i q)⁻¹`. -/
theorem exists_hasSum_XStar_inv (i : Fin 8) :
    ∃ c : ℕ → ℂ, ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n ↦ c n * q ^ n) (XStar i q)⁻¹ := by
  have hi : i.val < 8 := i.isLt
  obtain ⟨c, hc⟩ := QSeries.exists_hasSum_qPochhammerInf_quotient
    (a₁ := 9 + i.val) (a₂ := 25 - i.val) (b₁ := 8 - i.val) (b₂ := 26 + i.val) (m := 34)
    (by omega) (by omega) (by omega)
  exact ⟨c, fun q hq ↦ by simpa only [XStar_def, inv_div] using hc q hq⟩

/-- Existence of a convergent power-series expansion on $\lVert q \rVert < 1$ for `YStar i q`. -/
theorem exists_hasSum_YStar (i : Fin 8) :
    ∃ c : ℕ → ℂ, ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n ↦ c n * q ^ n) (YStar i q) := by
  have hi : i.val < 8 := i.isLt
  obtain ⟨c, hc⟩ := QSeries.exists_hasSum_qPochhammerInf_quotient
    (a₁ := 15 - 2 * i.val) (a₂ := 53 + 2 * i.val)
    (b₁ := 19 + 2 * i.val) (b₂ := 49 - 2 * i.val) (m := 68)
    (by omega) (by omega) (by omega)
  exact ⟨c, fun q hq ↦ by simpa only [YStar_def] using hc q hq⟩

/-- Existence of a convergent power-series expansion on $\lVert q \rVert < 1$ for
`(YStar i q)⁻¹`. -/
theorem exists_hasSum_YStar_inv (i : Fin 8) :
    ∃ c : ℕ → ℂ, ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n ↦ c n * q ^ n) (YStar i q)⁻¹ := by
  have hi : i.val < 8 := i.isLt
  obtain ⟨c, hc⟩ := QSeries.exists_hasSum_qPochhammerInf_quotient
    (a₁ := 19 + 2 * i.val) (a₂ := 49 - 2 * i.val)
    (b₁ := 15 - 2 * i.val) (b₂ := 53 + 2 * i.val) (m := 68)
    (by omega) (by omega) (by omega)
  exact ⟨c, fun q hq ↦ by simpa only [YStar_def, inv_div] using hc q hq⟩

/-! ### 2. Theorem 3.1 and Remark 3.1 (order 34) -/

private lemma XStar_vanishing_of_y {i : Fin 8} {y r : ℕ}
    (h : y = 9 + i.val ∧ 0 < y ∧ y < 17 ∧ Odd y ∧ Nat.Coprime y 17 ∧
      ((2 * 17 - y - 1) / 2 * y) % 17 = r)
    {c : ℕ → ℂ} (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (XStar i q)) :
    ∀ n : ℕ, c (17 * n + r) = 0 := by
  rcases h with ⟨hy, hy0, hyw, hodd, hcop, hr⟩
  have hi : i.val < 8 := i.isLt
  have h1 : 8 - i.val = 17 - y := by omega
  have h2 : 26 + i.val = 17 + y := by omega
  have h3 : 9 + i.val = y := by omega
  have h4 : 25 - i.val = 2 * 17 - y := by omega
  have hvan := QSeries.andrewsBressoud_vanishing_coeff (w := 17) (y := y)
    hy0 hyw hodd hcop (fun q hq ↦ by
      have hq' := hc q hq
      rw [XStar_def, h1, h2, h3, h4] at hq'
      exact hq')
  simpa only [hr] using hvan

private lemma XStar_inv_vanishing_of_y {i : Fin 8} {y r : ℕ}
    (h : y = 8 - i.val ∧ 0 < y ∧ y < 17 ∧ Odd y ∧ Nat.Coprime y 17 ∧
      ((2 * 17 - y - 1) / 2 * y) % 17 = r)
    {c : ℕ → ℂ} (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (XStar i q)⁻¹) :
    ∀ n : ℕ, c (17 * n + r) = 0 := by
  rcases h with ⟨hy, hy0, hyw, hodd, hcop, hr⟩
  have hi : i.val < 8 := i.isLt
  have h1 : 9 + i.val = 17 - y := by omega
  have h2 : 25 - i.val = 17 + y := by omega
  have h3 : 8 - i.val = y := by omega
  have h4 : 26 + i.val = 2 * 17 - y := by omega
  have hvan := QSeries.andrewsBressoud_vanishing_coeff (w := 17) (y := y)
    hy0 hyw hodd hcop (fun q hq ↦ by
      have hq' := hc q hq
      rw [XStar_def, inv_div, h1, h2, h3, h4] at hq'
      exact hq')
  simpa only [hr] using hvan

/-- **Theorem 3.1**: If $X_1^*(q) = \sum_{n=0}^\infty \xi_n q^n$ on $\lVert q \rVert < 1$, then
$\xi_{17n + 6} = 0$ for all $n \in \mathbb{N}$. -/
theorem theorem_3_1 {ξ : ℕ → ℂ}
    (hξ : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ ξ n * q ^ n) (XStar 0 q)) :
    ∀ n : ℕ, ξ (17 * n + 6) = 0 :=
  XStar_vanishing_of_y (y := 9) (r := 6) (by decide) hξ

/-- **Remark 3.1** ($1/X_2^*$): If $1/X_2^*(q) = \sum_{n=0}^\infty \xi'_n q^n$ on
$\lVert q \rVert < 1$, then $\xi'_{17n + 6} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_1_X2_inv {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (XStar 1 q)⁻¹) :
    ∀ n : ℕ, c (17 * n + 6) = 0 :=
  XStar_inv_vanishing_of_y (y := 7) (r := 6) (by decide) hc

/-- **Remark 3.1** ($X_3^*$): If $X_3^*(q) = \sum_{n=0}^\infty \phi_n q^n$ on
$\lVert q \rVert < 1$, then $\phi_{17n + 2} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_1_X3 {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (XStar 2 q)) :
    ∀ n : ℕ, c (17 * n + 2) = 0 :=
  XStar_vanishing_of_y (y := 11) (r := 2) (by decide) hc

/-- **Remark 3.1** ($1/X_4^*$): If $1/X_4^*(q) = \sum_{n=0}^\infty \phi'_n q^n$ on
$\lVert q \rVert < 1$, then $\phi'_{17n + 2} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_1_X4_inv {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (XStar 3 q)⁻¹) :
    ∀ n : ℕ, c (17 * n + 2) = 0 :=
  XStar_inv_vanishing_of_y (y := 5) (r := 2) (by decide) hc

/-- **Remark 3.1** ($X_5^*$): If $X_5^*(q) = \sum_{n=0}^\infty \zeta_n q^n$ on
$\lVert q \rVert < 1$, then $\zeta_{17n + 11} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_1_X5 {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (XStar 4 q)) :
    ∀ n : ℕ, c (17 * n + 11) = 0 :=
  XStar_vanishing_of_y (y := 13) (r := 11) (by decide) hc

/-- **Remark 3.1** ($1/X_6^*$): If $1/X_6^*(q) = \sum_{n=0}^\infty \zeta'_n q^n$ on
$\lVert q \rVert < 1$, then $\zeta'_{17n + 11} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_1_X6_inv {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (XStar 5 q)⁻¹) :
    ∀ n : ℕ, c (17 * n + 11) = 0 :=
  XStar_inv_vanishing_of_y (y := 3) (r := 11) (by decide) hc

/-- **Remark 3.1** ($X_7^*$): If $X_7^*(q) = \sum_{n=0}^\infty \eta_n q^n$ on
$\lVert q \rVert < 1$, then $\eta_{17n + 16} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_1_X7 {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (XStar 6 q)) :
    ∀ n : ℕ, c (17 * n + 16) = 0 :=
  XStar_vanishing_of_y (y := 15) (r := 16) (by decide) hc

/-- **Remark 3.1** ($1/X_8^*$): If $1/X_8^*(q) = \sum_{n=0}^\infty \eta'_n q^n$ on
$\lVert q \rVert < 1$, then $\eta'_{17n + 16} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_1_X8_inv {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (XStar 7 q)⁻¹) :
    ∀ n : ℕ, c (17 * n + 16) = 0 :=
  XStar_inv_vanishing_of_y (y := 1) (r := 16) (by decide) hc

/-! ### 3. Theorem 3.2 and Remark 3.2 (order 68) -/

private lemma YStar_vanishing_of_y {i : Fin 8} {y r : ℕ}
    (h : y = 19 + 2 * i.val ∧ 0 < y ∧ y < 34 ∧ Odd y ∧ Nat.Coprime y 34 ∧
      ((2 * 34 - y - 1) / 2 * y) % 34 = r)
    {c : ℕ → ℂ} (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar i q)) :
    ∀ n : ℕ, c (34 * n + r) = 0 := by
  rcases h with ⟨hy, hy0, hyw, hodd, hcop, hr⟩
  have hi : i.val < 8 := i.isLt
  have h1 : 15 - 2 * i.val = 34 - y := by omega
  have h2 : 53 + 2 * i.val = 34 + y := by omega
  have h3 : 19 + 2 * i.val = y := by omega
  have h4 : 49 - 2 * i.val = 2 * 34 - y := by omega
  have hvan := QSeries.andrewsBressoud_vanishing_coeff (w := 34) (y := y)
    hy0 hyw hodd hcop (fun q hq ↦ by
      have hq' := hc q hq
      rw [YStar_def, h1, h2, h3, h4] at hq'
      exact hq')
  simpa only [hr] using hvan

private lemma YStar_inv_vanishing_of_y {i : Fin 8} {y r : ℕ}
    (h : y = 15 - 2 * i.val ∧ 0 < y ∧ y < 34 ∧ Odd y ∧ Nat.Coprime y 34 ∧
      ((2 * 34 - y - 1) / 2 * y) % 34 = r)
    {c : ℕ → ℂ} (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar i q)⁻¹) :
    ∀ n : ℕ, c (34 * n + r) = 0 := by
  rcases h with ⟨hy, hy0, hyw, hodd, hcop, hr⟩
  have hi : i.val < 8 := i.isLt
  have h1 : 19 + 2 * i.val = 34 - y := by omega
  have h2 : 49 - 2 * i.val = 34 + y := by omega
  have h3 : 15 - 2 * i.val = y := by omega
  have h4 : 53 + 2 * i.val = 2 * 34 - y := by omega
  have hvan := QSeries.andrewsBressoud_vanishing_coeff (w := 34) (y := y)
    hy0 hyw hodd hcop (fun q hq ↦ by
      have hq' := hc q hq
      rw [YStar_def, inv_div, h1, h2, h3, h4] at hq'
      exact hq')
  simpa only [hr] using hvan

/-- **Theorem 3.2**: If $1/Y_7^*(q) = \sum_{n=0}^\infty \xi_n q^n$ on $\lVert q \rVert < 1$,
then $\xi_{34n + 28} = 0$ for all $n \in \mathbb{N}$. -/
theorem theorem_3_2 {ξ : ℕ → ℂ}
    (hξ : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ ξ n * q ^ n) (YStar 6 q)⁻¹) :
    ∀ n : ℕ, ξ (34 * n + 28) = 0 :=
  YStar_inv_vanishing_of_y (y := 3) (r := 28) (by decide) hξ

/-- **Remark 3.2** ($Y_1^*$): If $Y_1^*(q) = \sum_{n=0}^\infty \alpha_n q^n$ on
$\lVert q \rVert < 1$, then $\alpha_{34n + 14} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y1 {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 0 q)) :
    ∀ n : ℕ, c (34 * n + 14) = 0 :=
  YStar_vanishing_of_y (y := 19) (r := 14) (by decide) hc

/-- **Remark 3.2** ($1/Y_1^*$): If $1/Y_1^*(q) = \sum_{n=0}^\infty \alpha'_n q^n$ on
$\lVert q \rVert < 1$, then $\alpha'_{34n + 16} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y1_inv {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 0 q)⁻¹) :
    ∀ n : ℕ, c (34 * n + 16) = 0 :=
  YStar_inv_vanishing_of_y (y := 15) (r := 16) (by decide) hc

/-- **Remark 3.2** ($Y_2^*$): If $Y_2^*(q) = \sum_{n=0}^\infty \beta_n q^n$ on
$\lVert q \rVert < 1$, then $\beta_{34n + 7} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y2 {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 1 q)) :
    ∀ n : ℕ, c (34 * n + 7) = 0 :=
  YStar_vanishing_of_y (y := 21) (r := 7) (by decide) hc

/-- **Remark 3.2** ($1/Y_2^*$): If $1/Y_2^*(q) = \sum_{n=0}^\infty \beta'_n q^n$ on
$\lVert q \rVert < 1$, then $\beta'_{34n + 11} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y2_inv {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 1 q)⁻¹) :
    ∀ n : ℕ, c (34 * n + 11) = 0 :=
  YStar_inv_vanishing_of_y (y := 13) (r := 11) (by decide) hc

/-- **Remark 3.2** ($Y_3^*$): If $Y_3^*(q) = \sum_{n=0}^\infty \gamma_n q^n$ on
$\lVert q \rVert < 1$, then $\gamma_{34n + 30} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y3 {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 2 q)) :
    ∀ n : ℕ, c (34 * n + 30) = 0 :=
  YStar_vanishing_of_y (y := 23) (r := 30) (by decide) hc

/-- **Remark 3.2** ($1/Y_3^*$): If $1/Y_3^*(q) = \sum_{n=0}^\infty \gamma'_n q^n$ on
$\lVert q \rVert < 1$, then $\gamma'_{34n + 2} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y3_inv {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 2 q)⁻¹) :
    ∀ n : ℕ, c (34 * n + 2) = 0 :=
  YStar_inv_vanishing_of_y (y := 11) (r := 2) (by decide) hc

/-- **Remark 3.2** ($Y_4^*$): If $Y_4^*(q) = \sum_{n=0}^\infty \delta_n q^n$ on
$\lVert q \rVert < 1$, then $\delta_{34n + 15} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y4 {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 3 q)) :
    ∀ n : ℕ, c (34 * n + 15) = 0 :=
  YStar_vanishing_of_y (y := 25) (r := 15) (by decide) hc

/-- **Remark 3.2** ($1/Y_4^*$): If $1/Y_4^*(q) = \sum_{n=0}^\infty \delta'_n q^n$ on
$\lVert q \rVert < 1$, then $\delta'_{34n + 23} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y4_inv {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 3 q)⁻¹) :
    ∀ n : ℕ, c (34 * n + 23) = 0 :=
  YStar_inv_vanishing_of_y (y := 9) (r := 23) (by decide) hc

/-- **Remark 3.2** ($Y_5^*$): If $Y_5^*(q) = \sum_{n=0}^\infty \zeta_n q^n$ on
$\lVert q \rVert < 1$, then $\zeta_{34n + 30} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y5 {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 4 q)) :
    ∀ n : ℕ, c (34 * n + 30) = 0 :=
  YStar_vanishing_of_y (y := 27) (r := 30) (by decide) hc

/-- **Remark 3.2** ($1/Y_5^*$): If $1/Y_5^*(q) = \sum_{n=0}^\infty \zeta'_n q^n$ on
$\lVert q \rVert < 1$, then $\zeta'_{34n + 6} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y5_inv {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 4 q)⁻¹) :
    ∀ n : ℕ, c (34 * n + 6) = 0 :=
  YStar_inv_vanishing_of_y (y := 7) (r := 6) (by decide) hc

/-- **Remark 3.2** ($Y_6^*$): If $Y_6^*(q) = \sum_{n=0}^\infty \eta_n q^n$ on
$\lVert q \rVert < 1$, then $\eta_{34n + 7} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y6 {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 5 q)) :
    ∀ n : ℕ, c (34 * n + 7) = 0 :=
  YStar_vanishing_of_y (y := 29) (r := 7) (by decide) hc

/-- **Remark 3.2** ($1/Y_6^*$): If $1/Y_6^*(q) = \sum_{n=0}^\infty \eta'_n q^n$ on
$\lVert q \rVert < 1$, then $\eta'_{34n + 19} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y6_inv {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 5 q)⁻¹) :
    ∀ n : ℕ, c (34 * n + 19) = 0 :=
  YStar_inv_vanishing_of_y (y := 5) (r := 19) (by decide) hc

/-- **Remark 3.2** ($Y_7^*$): If $Y_7^*(q) = \sum_{n=0}^\infty \xi'_n q^n$ on
$\lVert q \rVert < 1$, then $\xi'_{34n + 14} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y7 {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 6 q)) :
    ∀ n : ℕ, c (34 * n + 14) = 0 :=
  YStar_vanishing_of_y (y := 31) (r := 14) (by decide) hc

/-- **Remark 3.2** ($Y_8^*$): If $Y_8^*(q) = \sum_{n=0}^\infty \lambda_n q^n$ on
$\lVert q \rVert < 1$, then $\lambda_{34n + 17} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y8 {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 7 q)) :
    ∀ n : ℕ, c (34 * n + 17) = 0 :=
  YStar_vanishing_of_y (y := 33) (r := 17) (by decide) hc

/-- **Remark 3.2** ($1/Y_8^*$): If $1/Y_8^*(q) = \sum_{n=0}^\infty \lambda'_n q^n$ on
$\lVert q \rVert < 1$, then $\lambda'_{34n + 33} = 0$ for all $n \in \mathbb{N}$. -/
theorem remark_3_2_Y8_inv {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 7 q)⁻¹) :
    ∀ n : ℕ, c (34 * n + 33) = 0 :=
  YStar_inv_vanishing_of_y (y := 1) (r := 33) (by decide) hc

/-! ### 4. Counterexamples to the uninverted copy-paste display typo -/

private lemma norm_prod_one_sub_sub_one_le (u : ℕ → ℂ) (n : ℕ) :
    ‖(∏ k ∈ Finset.range n, (1 - u k)) - 1‖ ≤ (∏ k ∈ Finset.range n, (1 + ‖u k‖)) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    set P : ℂ := ∏ k ∈ Finset.range n, (1 - u k)
    set Q : ℝ := ∏ k ∈ Finset.range n, (1 + ‖u k‖)
    have hPQ : ‖P‖ ≤ Q := by
      calc ‖P‖ = ∏ k ∈ Finset.range n, ‖1 - u k‖ := norm_prod _ _
        _ ≤ ∏ k ∈ Finset.range n, (1 + ‖u k‖) := by
            gcongr with k _
            calc ‖1 - u k‖ ≤ ‖(1 : ℂ)‖ + ‖u k‖ := norm_sub_le 1 (u k)
              _ = 1 + ‖u k‖ := by rw [norm_one]
    have hsplit : P * (1 - u n) - 1 = (P - 1) - P * u n := by ring
    calc ‖P * (1 - u n) - 1‖
      _ = ‖(P - 1) - P * u n‖ := by rw [hsplit]
      _ ≤ ‖P - 1‖ + ‖P * u n‖ := norm_sub_le _ _
      _ = ‖P - 1‖ + ‖P‖ * ‖u n‖ := by rw [norm_mul]
      _ ≤ (Q - 1) + Q * ‖u n‖ := by gcongr
      _ = Q * (1 + ‖u n‖) - 1 := by ring

private lemma norm_qPochhammerInf_sub_one_le {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) :
    ‖TauCeti.qPochhammerInf (q ^ a) (q ^ m) - 1‖ ≤ 3 * ‖q‖ ^ a := by
  have hq1 : ‖q‖ < 1 := by linarith
  have hqm : ‖q ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have hqm_le : ‖q ^ m‖ ≤ 1 / 4 := by
    rw [norm_pow]
    calc ‖q‖ ^ m ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg q) (by linarith) hm
      _ ≤ 1 / 4 := by simpa using hq
  have hqa_le : ‖q‖ ^ a ≤ 1 / 4 := by
    calc ‖q‖ ^ a ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg q) (by linarith) ha
      _ ≤ 1 / 4 := by simpa using hq
  have htend : Tendsto (fun n ↦ ‖TauCeti.qPochhammer (q ^ a) (q ^ m) n - 1‖) atTop
      (nhds ‖TauCeti.qPochhammerInf (q ^ a) (q ^ m) - 1‖) :=
    ((TauCeti.tendsto_qPochhammer hqm (q ^ a)).sub_const 1).norm
  refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  rw [TauCeti.qPochhammer_def]
  have hprod := norm_prod_one_sub_sub_one_le (fun k ↦ q ^ a * (q ^ m) ^ k) n
  have hexp_prod :
      (∏ k ∈ Finset.range n, (1 + ‖q ^ a * (q ^ m) ^ k‖)) ≤
        Real.exp (∑ k ∈ Finset.range n, ‖q ^ a * (q ^ m) ^ k‖) := by
    rw [Real.exp_sum]
    gcongr with k _
    simpa [add_comm] using Real.add_one_le_exp ‖q ^ a * (q ^ m) ^ k‖
  set S : ℝ := ∑ k ∈ Finset.range n, ‖q ^ a * (q ^ m) ^ k‖
  have hS_le : S ≤ (4 / 3 : ℝ) * ‖q‖ ^ a := by
    have hrew : S = ‖q‖ ^ a * ∑ k ∈ Finset.range n, ‖q ^ m‖ ^ k := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_mul, norm_pow, norm_pow]
    have hgeom : ∑ k ∈ Finset.range n, ‖q ^ m‖ ^ k ≤ (1 - ‖q ^ m‖)⁻¹ :=
      ((summable_geometric_of_lt_one (norm_nonneg _) hqm).sum_le_tsum (Finset.range n)
        (fun _ _ ↦ by positivity)).trans_eq (tsum_geometric_of_lt_one (norm_nonneg _) hqm)
    have hinv : (1 - ‖q ^ m‖)⁻¹ ≤ 4 / 3 := by
      have hpos : (3 / 4 : ℝ) ≤ 1 - ‖q ^ m‖ := by linarith
      have hle := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hpos
      linarith
    rw [hrew]
    calc ‖q‖ ^ a * ∑ k ∈ Finset.range n, ‖q ^ m‖ ^ k
      _ ≤ ‖q‖ ^ a * (1 - ‖q ^ m‖)⁻¹ := by gcongr
      _ ≤ ‖q‖ ^ a * (4 / 3) := by gcongr
      _ = (4 / 3 : ℝ) * ‖q‖ ^ a := by ring
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  have hS_half : S ≤ 1 / 2 := by linarith
  have hexp_sub : Real.exp S - 1 ≤ 2 * S := by
    have h1 : 1 - S ≤ Real.exp (-S) := by linarith [Real.add_one_le_exp (-S)]
    have hpos : 0 < 1 - S := by linarith
    have hinv : Real.exp S ≤ (1 - S)⁻¹ := by
      calc Real.exp S = (Real.exp (-S))⁻¹ := by rw [Real.exp_neg, inv_inv]
        _ ≤ (1 - S)⁻¹ := inv_anti₀ hpos h1
    have hmul : (1 - S)⁻¹ - 1 ≤ 2 * S := by
      rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
      nlinarith
    linarith
  calc ‖(∏ k ∈ Finset.range n, (1 - q ^ a * (q ^ m) ^ k)) - 1‖
    _ ≤ (∏ k ∈ Finset.range n, (1 + ‖q ^ a * (q ^ m) ^ k‖)) - 1 := hprod
    _ ≤ Real.exp S - 1 := by linarith
    _ ≤ 2 * S := hexp_sub
    _ ≤ 2 * ((4 / 3 : ℝ) * ‖q‖ ^ a) := by linarith
    _ ≤ 3 * ‖q‖ ^ a := by
        have : 0 ≤ ‖q‖ ^ a := by positivity
        linarith

private lemma norm_qPochhammerInf_quotient_sub_one_le
    {e₁ e₂ f₁ f₂ m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (he₁ : N ≤ e₁) (he₂ : N ≤ e₂) (hf₁ : N ≤ f₁) (hf₂ : N ≤ f₂)
    {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) :
    ‖(TauCeti.qPochhammerInf (q ^ e₁) (q ^ m) *
        TauCeti.qPochhammerInf (q ^ e₂) (q ^ m)) /
      (TauCeti.qPochhammerInf (q ^ f₁) (q ^ m) *
        TauCeti.qPochhammerInf (q ^ f₂) (q ^ m)) - 1‖ ≤ 288 * ‖q‖ ^ N := by
  have hpow : ∀ e : ℕ, N ≤ e → ‖TauCeti.qPochhammerInf (q ^ e) (q ^ m) - 1‖ ≤ 3 * ‖q‖ ^ N :=
    fun e he ↦ by
      have h1 := norm_qPochhammerInf_sub_one_le (a := e) (by omega) hm hq
      have h2 : ‖q‖ ^ e ≤ ‖q‖ ^ N := pow_le_pow_of_le_one (norm_nonneg q) (by linarith) he
      linarith
  set A : ℂ := TauCeti.qPochhammerInf (q ^ e₁) (q ^ m)
  set B : ℂ := TauCeti.qPochhammerInf (q ^ e₂) (q ^ m)
  set C₁ : ℂ := TauCeti.qPochhammerInf (q ^ f₁) (q ^ m)
  set D₁ : ℂ := TauCeti.qPochhammerInf (q ^ f₂) (q ^ m)
  have hA : ‖A - 1‖ ≤ 3 * ‖q‖ ^ N := hpow e₁ he₁
  have hB : ‖B - 1‖ ≤ 3 * ‖q‖ ^ N := hpow e₂ he₂
  have hC : ‖C₁ - 1‖ ≤ 3 * ‖q‖ ^ N := hpow f₁ hf₁
  have hD : ‖D₁ - 1‖ ≤ 3 * ‖q‖ ^ N := hpow f₂ hf₂
  have hqN : ‖q‖ ^ N ≤ 1 / 4 := by
    calc ‖q‖ ^ N ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg q) (by linarith) hN
      _ ≤ 1 / 4 := by simpa using hq
  have hB_le : ‖B‖ ≤ 2 := by
    have := norm_sub_le (B - 1) (-1)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at this
    linarith
  have hD_le : ‖D₁‖ ≤ 2 := by
    have := norm_sub_le (D₁ - 1) (-1)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at this
    linarith
  have hC_ge : (1 / 4 : ℝ) ≤ ‖C₁‖ := by
    have := norm_sub_le C₁ (C₁ - 1)
    simp only [sub_sub_cancel, norm_one] at this
    linarith
  have hD_ge : (1 / 4 : ℝ) ≤ ‖D₁‖ := by
    have := norm_sub_le D₁ (D₁ - 1)
    simp only [sub_sub_cancel, norm_one] at this
    linarith
  have hCD_ge : (1 / 16 : ℝ) ≤ ‖C₁ * D₁‖ := by rw [norm_mul]; nlinarith
  have hC_ne : C₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hD_ne : D₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdiff : (A * B) / (C₁ * D₁) - 1 =
      ((A - 1) * B + (B - 1) - (C₁ - 1) * D₁ - (D₁ - 1)) / (C₁ * D₁) := by
    field_simp [hC_ne, hD_ne]
    ring
  rw [hdiff, norm_div]
  have hnum : ‖(A - 1) * B + (B - 1) - (C₁ - 1) * D₁ - (D₁ - 1)‖ ≤ 18 * ‖q‖ ^ N := by
    have h1 := norm_sub_le ((A - 1) * B + (B - 1) - (C₁ - 1) * D₁) (D₁ - 1)
    have h2 := norm_sub_le ((A - 1) * B + (B - 1)) ((C₁ - 1) * D₁)
    have h3 := norm_add_le ((A - 1) * B) (B - 1)
    rw [norm_mul] at h2 h3
    have hAB : ‖A - 1‖ * ‖B‖ ≤ 6 * ‖q‖ ^ N := by nlinarith [norm_nonneg (A - 1), norm_nonneg B]
    have hCD : ‖C₁ - 1‖ * ‖D₁‖ ≤ 6 * ‖q‖ ^ N := by nlinarith [norm_nonneg (C₁ - 1), norm_nonneg D₁]
    linarith
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖C₁ * D₁‖)]
  have hqN_nonneg : 0 ≤ ‖q‖ ^ N := by positivity
  nlinarith

private lemma hasSum_shift_pow {c : ℕ → ℂ} {s q : ℂ} (k : ℕ)
    (hc : HasSum (fun n ↦ c n * q ^ n) s) :
    HasSum (fun n ↦ (if k ≤ n then c (n - k) else 0) * q ^ n) (q ^ k * s) := by
  have hzero : (∑ i ∈ Finset.range k, (if k ≤ i then c (i - k) else 0) * q ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hlt : i < k := Finset.mem_range.mp hi
      simp [Nat.not_le.mpr hlt]
  have hgoal : q ^ k * s =
      q ^ k * s + ∑ i ∈ Finset.range k, (if k ≤ i then c (i - k) else 0) * q ^ i := by
    rw [hzero, add_zero]
  rw [hgoal, ← hasSum_nat_add_iff k]
  refine (hc.mul_left (q ^ k)).congr_fun fun n ↦ ?_
  have hle : k ≤ n + k := Nat.le_add_left k n
  simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
  rw [pow_add]
  ring

private lemma hasSum_monomial (k : ℕ) (a q : ℂ) :
    HasSum (fun n ↦ (if n = k then a else 0) * q ^ n) (a * q ^ k) := by
  refine (hasSum_ite_eq k (a * q ^ k)).congr_fun fun n ↦ ?_
  split_ifs with h
  · rw [h]
  · simp

private lemma coeff_eq_zero_of_norm_le_pow {d : ℕ → ℂ} {g : ℂ → ℂ} {N : ℕ} {C : ℝ}
    (hg : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ d n * q ^ n) (g q))
    (hbound : ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖g q‖ ≤ C * ‖q‖ ^ N) :
    ∀ k < N, d k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkN
    have hzero_lt : ∀ j < k, d j = 0 := fun j hj ↦ ih j hj (hj.trans hkN)
    have hshift : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
        HasSum (fun m ↦ d (m + k) * q ^ m) (g q / q ^ k) := fun q hq0 hq1 ↦ by
      have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
      have hqk_ne : q ^ k ≠ 0 := pow_ne_zero k hq_ne
      have hsum0 : (∑ j ∈ Finset.range k, d j * q ^ j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hzero_lt j (Finset.mem_range.mp hj), zero_mul]
      have hg' : HasSum (fun n ↦ d n * q ^ n) (g q + ∑ j ∈ Finset.range k, d j * q ^ j) := by
        simpa only [hsum0, add_zero] using hg q hq1
      have h1 := (hasSum_nat_add_iff k).mpr hg'
      have h2 := h1.mul_right (q ^ k)⁻¹
      rw [← div_eq_mul_inv] at h2
      refine h2.congr_fun fun m ↦ ?_
      rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hqk_ne, mul_one]
    have hhalf := hshift (1 / 2 : ℂ) (by norm_num) (by norm_num)
    have htend0 : Tendsto (fun m ↦ ‖d (m + k) * (1 / 2 : ℂ) ^ m‖) atTop (nhds 0) := by
      have h0 : Tendsto (fun m ↦ d (m + k) * (1 / 2 : ℂ) ^ m) atTop (nhds 0) := by
        simpa [Nat.cofinite_eq_atTop] using hhalf.summable.tendsto_cofinite_zero
      simpa using h0.norm
    have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ‖d (m + k) * (1 / 2 : ℂ) ^ m‖ ≤ M := by
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend0) 1 zero_lt_one
      refine ⟨max 1 (∑ m ∈ Finset.range N₀, ‖d (m + k) * (1 / 2 : ℂ) ^ m‖), by positivity,
        fun m ↦ ?_⟩
      by_cases hm : m < N₀
      · exact le_trans
          (Finset.single_le_sum (f := fun m ↦ ‖d (m + k) * (1 / 2 : ℂ) ^ m‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm))
          (le_max_right _ _)
      · have hdist := hN₀ m (Nat.not_lt.mp hm)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
        exact le_trans hdist.le (le_max_left _ _)
    obtain ⟨M, hM0, hM⟩ := hbdd
    have hdk_le : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ ≤ 1 / 4 →
        ‖d k‖ ≤ (4 * M + |C|) * ‖q‖ := fun q hq0 hq4 ↦ by
      have hq1 : ‖q‖ < 1 := by linarith
      have hsh := hshift q hq0 hq1
      have htail : HasSum (fun m ↦ d (m + 1 + k) * q ^ (m + 1)) (g q / q ^ k - d k) := by
        have hsh' : HasSum (fun m ↦ d (m + k) * q ^ m)
            ((g q / q ^ k - d k) + ∑ j ∈ Finset.range 1, d (j + k) * q ^ j) := by
          simpa only [Finset.sum_range_one, zero_add, pow_zero, mul_one, sub_add_cancel] using hsh
        exact (hasSum_nat_add_iff 1).mpr hsh'
      have hterm_le : ∀ m : ℕ,
          ‖d (m + 1 + k) * q ^ (m + 1)‖ ≤ M * (2 * ‖q‖) * (1 / 2 : ℝ) ^ m := fun m ↦ by
        have hfac :
            d (m + 1 + k) * q ^ (m + 1) =
              (d ((m + 1) + k) * (1 / 2 : ℂ) ^ (m + 1)) * (2 * q) ^ (m + 1) := by
          rw [mul_assoc, ← mul_pow]
          have h2 : (1 / 2 : ℂ) * (2 * q) = q := by ring
          rw [h2]
        rw [hfac, norm_mul, norm_pow]
        have hnorm2q : ‖(2 : ℂ) * q‖ = 2 * ‖q‖ := by rw [norm_mul, Complex.norm_ofNat]
        rw [hnorm2q]
        have h2q : 2 * ‖q‖ ≤ 1 / 2 := by linarith
        have hpow_le : (2 * ‖q‖) ^ (m + 1) ≤ (2 * ‖q‖) * (1 / 2 : ℝ) ^ m := by
          rw [pow_succ']
          gcongr
        calc ‖d (m + 1 + k) * (1 / 2 : ℂ) ^ (m + 1)‖ * (2 * ‖q‖) ^ (m + 1)
          _ ≤ M * (2 * ‖q‖) ^ (m + 1) := by gcongr; exact hM (m + 1)
          _ ≤ M * ((2 * ‖q‖) * (1 / 2 : ℝ) ^ m) := by gcongr
          _ = M * (2 * ‖q‖) * (1 / 2 : ℝ) ^ m := by ring
      have hmaj : HasSum (fun m : ℕ ↦ M * (2 * ‖q‖) * (1 / 2 : ℝ) ^ m) (4 * M * ‖q‖) := by
        have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        have hmul := hgeom.mul_left (M * (2 * ‖q‖))
        convert hmul using 1
        ring
      have htail_norm : ‖g q / q ^ k - d k‖ ≤ 4 * M * ‖q‖ := by
        have hsum_le :
            Tendsto (fun n ↦ ‖∑ m ∈ Finset.range n, d (m + 1 + k) * q ^ (m + 1)‖)
              atTop (nhds ‖g q / q ^ k - d k‖) :=
          htail.tendsto_sum_nat.norm
        refine le_of_tendsto hsum_le (Eventually.of_forall fun n ↦ ?_)
        calc ‖∑ m ∈ Finset.range n, d (m + 1 + k) * q ^ (m + 1)‖
          _ ≤ ∑ m ∈ Finset.range n, ‖d (m + 1 + k) * q ^ (m + 1)‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range n, M * (2 * ‖q‖) * (1 / 2 : ℝ) ^ m :=
              Finset.sum_le_sum fun m _ ↦ hterm_le m
          _ ≤ 4 * M * ‖q‖ :=
              sum_le_hasSum (Finset.range n) (fun m _ ↦ by positivity) hmaj
      have hdiv_norm : ‖g q / q ^ k‖ ≤ |C| * ‖q‖ := by
        rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hq0 k)]
        have hNk : 1 ≤ N - k := by omega
        have hpow_le : ‖q‖ ^ (N - k) ≤ ‖q‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg q) (by linarith) hNk
        have hpow_eq : ‖q‖ ^ N = ‖q‖ ^ (N - k) * ‖q‖ ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkN.le]
        calc ‖g q‖ ≤ C * ‖q‖ ^ N := hbound q hq4
          _ ≤ |C| * ‖q‖ ^ N := by gcongr; exact le_abs_self C
          _ = |C| * ‖q‖ ^ (N - k) * ‖q‖ ^ k := by rw [hpow_eq]; ring
          _ ≤ |C| * ‖q‖ * ‖q‖ ^ k := by
              have : ‖q‖ ^ (N - k) ≤ ‖q‖ := by simpa using hpow_le
              gcongr
      have htri : ‖d k‖ ≤ ‖g q / q ^ k‖ + ‖g q / q ^ k - d k‖ := by
        have := norm_sub_le (g q / q ^ k) (g q / q ^ k - d k)
        simp only [sub_sub_cancel] at this
        exact this
      linarith
    by_contra hdk
    have hpos : 0 < ‖d k‖ := norm_pos_iff.mpr hdk
    set K : ℝ := max (4 * M + |C|) 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set r : ℝ := min (1 / 4) (‖d k‖ / (2 * K))
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_le : r ≤ 1 / 4 := min_le_left _ _
    have hr_small : r ≤ ‖d k‖ / (2 * K) := min_le_right _ _
    have hq_norm : ‖(r : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hle := hdk_le (r : ℂ) (by rwa [hq_norm]) (by rwa [hq_norm])
    rw [hq_norm] at hle
    have h1 : (4 * M + |C|) * r ≤ K * r := by
      gcongr
      exact le_max_left _ _
    have h2 : K * r ≤ ‖d k‖ / 2 := by
      have := mul_le_mul_of_nonneg_left hr_small hK_pos.le
      have hsimp : K * (‖d k‖ / (2 * K)) = ‖d k‖ / 2 := by field_simp [hK_pos.ne']
      linarith
    linarith

private lemma coeff_b1_eq_one_of_quotient {a₂ b₁ b₂ m N : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hb₁ : 2 ≤ b₁) (hb₁N : b₁ < N)
    (h1m : N ≤ 1 + m) (ha₂ : N ≤ a₂) (hb₁m : N ≤ b₁ + m) (hb₂ : N ≤ b₂)
    {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n ↦ c n * q ^ n)
        ((TauCeti.qPochhammerInf (q ^ 1) (q ^ m) *
            TauCeti.qPochhammerInf (q ^ a₂) (q ^ m)) /
          (TauCeti.qPochhammerInf (q ^ b₁) (q ^ m) *
            TauCeti.qPochhammerInf (q ^ b₂) (q ^ m)))) :
    c b₁ = 1 := by
  let F : ℂ → ℂ := fun q ↦
    (TauCeti.qPochhammerInf (q ^ 1) (q ^ m) * TauCeti.qPochhammerInf (q ^ a₂) (q ^ m)) /
      (TauCeti.qPochhammerInf (q ^ b₁) (q ^ m) * TauCeti.qPochhammerInf (q ^ b₂) (q ^ m))
  let d : ℕ → ℂ := fun n ↦
    c n - (if b₁ ≤ n then c (n - b₁) else 0) -
      (if n = 0 then (1 : ℂ) else 0) + (if n = 1 then (1 : ℂ) else 0)
  let g : ℂ → ℂ := fun q ↦ (1 - q ^ b₁) * F q - (1 - q)
  have hg : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ d n * q ^ n) (g q) := fun q hq ↦ by
    have h1 := hc q hq
    have h2 := hasSum_shift_pow b₁ h1
    have h3 := hasSum_monomial 0 (1 : ℂ) q
    have h4 := hasSum_monomial 1 (1 : ℂ) q
    have htot := ((h1.sub h2).sub h3).add h4
    refine (htot.congr_fun fun n ↦ by dsimp only [d]; ring).trans_eq ?_
    congr 1
    dsimp only [g, F]
    ring
  have hbound : ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖g q‖ ≤ 576 * ‖q‖ ^ N := fun q hq ↦ by
    have hq1 : ‖q‖ < 1 := by linarith
    have hqm : ‖q ^ m‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    have h1qb₁ : 1 - q ^ b₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have : ‖q ^ b₁‖ = 1 := by rw [← h, norm_one]
      rw [norm_pow] at this
      have hlt : ‖q‖ ^ b₁ < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
      linarith
    have hnum1 : TauCeti.qPochhammerInf (q ^ 1) (q ^ m) =
        (1 - q) * TauCeti.qPochhammerInf (q ^ (1 + m)) (q ^ m) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hqm (q ^ 1)
      have hp : q ^ 1 * q ^ m = q ^ (1 + m) := by rw [← pow_add]
      rw [hp] at h
      simpa only [pow_one] using h
    have hden1 : TauCeti.qPochhammerInf (q ^ b₁) (q ^ m) =
        (1 - q ^ b₁) * TauCeti.qPochhammerInf (q ^ (b₁ + m)) (q ^ m) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hqm (q ^ b₁)
      have hp : q ^ b₁ * q ^ m = q ^ (b₁ + m) := by rw [← pow_add]
      rwa [hp] at h
    have hg_eq : g q =
        (1 - q) *
          ((TauCeti.qPochhammerInf (q ^ (1 + m)) (q ^ m) *
              TauCeti.qPochhammerInf (q ^ a₂) (q ^ m)) /
            (TauCeti.qPochhammerInf (q ^ (b₁ + m)) (q ^ m) *
              TauCeti.qPochhammerInf (q ^ b₂) (q ^ m)) - 1) := by
      dsimp only [g, F]
      rw [hnum1, hden1, ← mul_div_assoc, mul_assoc (1 - q ^ b₁),
        mul_div_mul_left _ _ h1qb₁]
      ring
    have hq_sub : ‖1 - q‖ ≤ 2 := by
      calc ‖1 - q‖ ≤ ‖(1 : ℂ)‖ + ‖q‖ := norm_sub_le 1 q
        _ ≤ 2 := by rw [norm_one]; linarith
    have hquot := norm_qPochhammerInf_quotient_sub_one_le hm hN h1m ha₂ hb₁m hb₂ hq
    rw [hg_eq, norm_mul]
    calc ‖1 - q‖ * ‖_‖ ≤ 2 * (288 * ‖q‖ ^ N) := by gcongr
      _ = 576 * ‖q‖ ^ N := by ring
  have hd := coeff_eq_zero_of_norm_le_pow hg hbound
  have hc0 : c 0 = 1 := by
    have h0 := hd 0 (by omega)
    dsimp only [d] at h0
    simp only [Nat.not_le.mpr (by omega : 0 < b₁), ↓reduceIte, sub_zero,
      (by decide : (0 : ℕ) ≠ 1), add_zero] at h0
    exact sub_eq_zero.mp h0
  have hcb₁ := hd b₁ hb₁N
  dsimp only [d] at hcb₁
  have hb₁0 : b₁ ≠ 0 := by omega
  have hb₁1 : b₁ ≠ 1 := by omega
  simp only [le_refl, ↓reduceIte, Nat.sub_self, hb₁0, hb₁1, sub_zero, add_zero] at hcb₁
  rw [hc0] at hcb₁
  exact sub_eq_zero.mp hcb₁

/-- **Case 1 Counterexample (Remark 3.1, $1/X_8^*$ row)**: The uninverted quotient
$X_8^*(q) = (q, q^{33}; q^{34})_\infty / (q^{16}, q^{18}; q^{34})_\infty
= \sum_{n=0}^\infty c_n q^n$ does NOT satisfy $c_{17n + 16} = 0$; specifically
$c_{16} = 1 \ne 0$. -/
theorem remark_3_1_X8_uninverted_counterexample :
    ∃ c : ℕ → ℂ,
      (∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (XStar 7 q)) ∧
      c 16 = 1 ∧
      ¬ (∀ n : ℕ, c (17 * n + 16) = 0) := by
  obtain ⟨c, hc⟩ := exists_hasSum_XStar 7
  have hc16 : c 16 = 1 :=
    coeff_b1_eq_one_of_quotient (a₂ := 33) (b₁ := 16) (b₂ := 18) (m := 34) (N := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) fun q hq ↦ by
        have hq' := hc q hq
        rw [XStar_def] at hq'
        exact hq'
  refine ⟨c, hc, hc16, fun hall ↦ ?_⟩
  have hzero := hall 0
  simp only [mul_zero, zero_add] at hzero
  rw [hc16] at hzero
  exact one_ne_zero hzero

/-- **Case 1 Counterexample (Theorem 3.2, $1/Y_7^*$ display)**: The uninverted quotient
$Y_7^*(q) = (q^3, q^{65}; q^{68})_\infty / (q^{31}, q^{37}; q^{68})_\infty
= \sum_{n=0}^\infty c_n q^n$ does NOT satisfy $c_{34n + 28} = 0$; specifically
$c_{62} = c_{34 \cdot 1 + 28} = 1 \ne 0$. -/
theorem theorem_3_2_Y7_uninverted_counterexample :
    ∃ c : ℕ → ℂ,
      (∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 6 q)) ∧
      c 62 = 1 ∧
      ¬ (∀ n : ℕ, c (34 * n + 28) = 0) := by
  obtain ⟨c, hc⟩ := exists_hasSum_YStar 6
  let d : ℕ → ℂ := fun n ↦
    c n - (if 31 ≤ n then c (n - 31) else 0) - (if 37 ≤ n then c (n - 37) else 0) +
      (if 68 ≤ n then c (n - 68) else 0) -
      (if n = 0 then (1 : ℂ) else 0) + (if n = 3 then (1 : ℂ) else 0)
  let g : ℂ → ℂ := fun q ↦ (1 - q ^ 31) * (1 - q ^ 37) * YStar 6 q - (1 - q ^ 3)
  have hg : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ d n * q ^ n) (g q) := fun q hq ↦ by
    have h1 := hc q hq
    have h2 := hasSum_shift_pow 31 h1
    have h3 := hasSum_shift_pow 37 h1
    have h4 := hasSum_shift_pow 68 h1
    have h5 := hasSum_monomial 0 (1 : ℂ) q
    have h6 := hasSum_monomial 3 (1 : ℂ) q
    have htot := ((((h1.sub h2).sub h3).add h4).sub h5).add h6
    refine (htot.congr_fun fun n ↦ by dsimp only [d]; ring).trans_eq ?_
    congr 1
    dsimp only [g]
    have hp : q ^ 68 = q ^ 31 * q ^ 37 := by rw [← pow_add]
    rw [hp]
    ring
  have hbound : ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖g q‖ ≤ 576 * ‖q‖ ^ 63 := fun q hq ↦ by
    have hq1 : ‖q‖ < 1 := by linarith
    have hq68 : ‖q ^ 68‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
    have h1q31 : 1 - q ^ 31 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have : ‖q ^ 31‖ = 1 := by rw [← h, norm_one]
      rw [norm_pow] at this
      have hlt : ‖q‖ ^ 31 < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
      linarith
    have h1q37 : 1 - q ^ 37 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have : ‖q ^ 37‖ = 1 := by rw [← h, norm_one]
      rw [norm_pow] at this
      have hlt : ‖q‖ ^ 37 < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
      linarith
    have hnum1 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 68) =
        (1 - q ^ 3) * TauCeti.qPochhammerInf (q ^ 71) (q ^ 68) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hq68 (q ^ 3)
      have hp : q ^ 3 * q ^ 68 = q ^ 71 := by rw [← pow_add]
      rwa [hp] at h
    have hden1 : TauCeti.qPochhammerInf (q ^ 31) (q ^ 68) =
        (1 - q ^ 31) * TauCeti.qPochhammerInf (q ^ 99) (q ^ 68) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hq68 (q ^ 31)
      have hp : q ^ 31 * q ^ 68 = q ^ 99 := by rw [← pow_add]
      rwa [hp] at h
    have hden2 : TauCeti.qPochhammerInf (q ^ 37) (q ^ 68) =
        (1 - q ^ 37) * TauCeti.qPochhammerInf (q ^ 105) (q ^ 68) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hq68 (q ^ 37)
      have hp : q ^ 37 * q ^ 68 = q ^ 105 := by rw [← pow_add]
      rwa [hp] at h
    have hg_eq : g q =
        (1 - q ^ 3) *
          ((TauCeti.qPochhammerInf (q ^ 71) (q ^ 68) *
              TauCeti.qPochhammerInf (q ^ 65) (q ^ 68)) /
            (TauCeti.qPochhammerInf (q ^ 99) (q ^ 68) *
              TauCeti.qPochhammerInf (q ^ 105) (q ^ 68)) - 1) := by
      dsimp only [g]
      rw [YStar_def]
      change (1 - q ^ 31) * (1 - q ^ 37) *
          ((TauCeti.qPochhammerInf (q ^ 3) (q ^ 68) *
              TauCeti.qPochhammerInf (q ^ 65) (q ^ 68)) /
            (TauCeti.qPochhammerInf (q ^ 31) (q ^ 68) *
              TauCeti.qPochhammerInf (q ^ 37) (q ^ 68))) - (1 - q ^ 3) = _
      rw [hnum1, hden1, hden2, ← mul_div_assoc]
      have hden_re :
          (1 - q ^ 31) * TauCeti.qPochhammerInf (q ^ 99) (q ^ 68) *
              ((1 - q ^ 37) * TauCeti.qPochhammerInf (q ^ 105) (q ^ 68)) =
            (1 - q ^ 31) * (1 - q ^ 37) *
              (TauCeti.qPochhammerInf (q ^ 99) (q ^ 68) *
                TauCeti.qPochhammerInf (q ^ 105) (q ^ 68)) := by ring
      rw [hden_re, mul_div_mul_left _ _ (mul_ne_zero h1q31 h1q37)]
      ring
    have hq3_le : ‖q ^ 3‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) (by linarith)
    have hq_sub : ‖1 - q ^ 3‖ ≤ 2 := by
      calc ‖1 - q ^ 3‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ 3‖ := norm_sub_le 1 (q ^ 3)
        _ ≤ 2 := by rw [norm_one]; linarith
    have hquot := norm_qPochhammerInf_quotient_sub_one_le
      (e₁ := 71) (e₂ := 65) (f₁ := 99) (f₂ := 105) (m := 68) (N := 63)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq
    rw [hg_eq, norm_mul]
    calc ‖1 - q ^ 3‖ * ‖_‖ ≤ 2 * (288 * ‖q‖ ^ 63) := by gcongr
      _ = 576 * ‖q‖ ^ 63 := by ring
  have hd := coeff_eq_zero_of_norm_le_pow hg hbound
  have hc0 : c 0 = 1 := by
    have h0 := hd 0 (by decide)
    dsimp only [d] at h0
    simp only [Nat.not_le.mpr (by decide : 0 < 31), Nat.not_le.mpr (by decide : 0 < 37),
      Nat.not_le.mpr (by decide : 0 < 68), ↓reduceIte, (by decide : (0 : ℕ) ≠ 3),
      sub_zero, add_zero] at h0
    exact sub_eq_zero.mp h0
  have hc25 : c 25 = 0 := by
    have h25 := hd 25 (by decide)
    dsimp only [d] at h25
    simp only [Nat.not_le.mpr (by decide : 25 < 31), Nat.not_le.mpr (by decide : 25 < 37),
      Nat.not_le.mpr (by decide : 25 < 68), ↓reduceIte,
      (by decide : (25 : ℕ) ≠ 0), (by decide : (25 : ℕ) ≠ 3),
      sub_zero, add_zero] at h25
    exact h25
  have hc31 : c 31 = 1 := by
    have h31 := hd 31 (by decide)
    dsimp only [d] at h31
    simp only [le_refl, Nat.not_le.mpr (by decide : 31 < 37),
      Nat.not_le.mpr (by decide : 31 < 68), ↓reduceIte, Nat.sub_self,
      (by decide : (31 : ℕ) ≠ 0), (by decide : (31 : ℕ) ≠ 3),
      sub_zero, add_zero] at h31
    rw [hc0] at h31
    exact sub_eq_zero.mp h31
  have hc62 : c 62 = 1 := by
    have h62 := hd 62 (by decide)
    dsimp only [d] at h62
    simp only [(by decide : 31 ≤ 62), (by decide : 37 ≤ 62),
      Nat.not_le.mpr (by decide : 62 < 68), ↓reduceIte,
      (by decide : (62 : ℕ) ≠ 0), (by decide : (62 : ℕ) ≠ 3),
      sub_zero, add_zero] at h62
    change c 62 - c 31 - c 25 = 0 at h62
    rw [hc31, hc25, sub_zero] at h62
    exact sub_eq_zero.mp h62
  refine ⟨c, hc, hc62, fun hall ↦ ?_⟩
  have hzero := hall 1
  change c 62 = 0 at hzero
  rw [hc62] at hzero
  exact one_ne_zero hzero

/-- **Case 1 Counterexample (Remark 3.2, $1/Y_8^*$ row)**: The uninverted quotient
$Y_8^*(q) = (q, q^{67}; q^{68})_\infty / (q^{33}, q^{35}; q^{68})_\infty
= \sum_{n=0}^\infty c_n q^n$ does NOT satisfy $c_{34n + 33} = 0$; specifically
$c_{33} = 1 \ne 0$. -/
theorem remark_3_2_Y8_uninverted_counterexample :
    ∃ c : ℕ → ℂ,
      (∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (YStar 7 q)) ∧
      c 33 = 1 ∧
      ¬ (∀ n : ℕ, c (34 * n + 33) = 0) := by
  obtain ⟨c, hc⟩ := exists_hasSum_YStar 7
  have hc33 : c 33 = 1 :=
    coeff_b1_eq_one_of_quotient (a₂ := 67) (b₁ := 33) (b₂ := 35) (m := 68) (N := 34)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) fun q hq ↦ by
        have hq' := hc q hq
        rw [YStar_def] at hq'
        exact hq'
  refine ⟨c, hc, hc33, fun hall ↦ ?_⟩
  have hzero := hall 0
  simp only [mul_zero, zero_add] at hzero
  rw [hc33] at hzero
  exact one_ne_zero hzero

end Papers.arxiv_2605_28841
