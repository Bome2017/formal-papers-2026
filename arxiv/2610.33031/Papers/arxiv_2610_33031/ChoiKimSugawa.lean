module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Majumder, Abhijit Banerjee, Shantanu
   Panja, Debabrata Pramanik, "Estimates for a Parameterized Hankel Functional of Starlike
   Mappings of Order $\alpha$ and Quasi-Convex Mappings of Type $B$ in Complex Banach Spaces",
   arXiv:2610.33031, https://arxiv.org/abs/2610.33031. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Choi–Kim–Sugawa Quadratic Modulus Functional on the Closed Unit Disk

This module formalizes the Choi–Kim–Sugawa maximization formula on the closed complex unit disk
$\overline{\mathbb{U}} = \{z \in \mathbb{C} : |z| \le 1\}$ for the quadratic-modulus functional
$$\Psi(A, B, C) = \sup_{z \in \overline{\mathbb{U}}} \bigl(|A + B z + C z^2| + 1 - |z|^2\bigr)$$
with real coefficients $A, B, C \in \mathbb{R}$, proved completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_33031.choiKimSugawaObj`: the objective function
  $z \mapsto |A + B z + C z^2| + 1 - |z|^2$ on $\mathbb{C}$.
* `Papers.arxiv_2610_33031.choiKimSugawaPsi`: the supremum $\Psi(A, B, C)$ of
  `choiKimSugawaObj A B C` over `Metric.closedBall (0 : ℂ) 1`.
* `Papers.arxiv_2610_33031.choiKimSugawaR`: the auxiliary piecewise radical expression
  $R(A, B, C)$ appearing in the opposite-sign regime $A C < 0$.
* `Papers.arxiv_2610_33031.exists_mem_closedBall_choiKimSugawaObj_eq`: attainment of the
  supremum $\Psi(A, B, C)$ at a point of `Metric.closedBall (0 : ℂ) 1`.
* `Papers.arxiv_2610_33031.choiKimSugawaPsi_of_mul_nonneg`: explicit closed-form formula for
  $\Psi(A, B, C)$ when $A C \ge 0$.
* `Papers.arxiv_2610_33031.choiKimSugawaPsi_of_mul_neg`: explicit closed-form formula for
  $\Psi(A, B, C)$ when $A C < 0$.

## Source correspondence

* `\label{l2.5}` (Choi–Kim–Sugawa maximization formula on the closed unit disk):
  `choiKimSugawaObj`, `choiKimSugawaPsi`, `choiKimSugawaR`, `choiKimSugawaPsi_of_mul_nonneg`,
  `choiKimSugawaPsi_of_mul_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33031

/-! ### Definitions, Compactness Attainment, and Coefficient Symmetries -/

/-- The Choi–Kim–Sugawa objective function $z \mapsto |A + B z + C z^2| + 1 - |z|^2$ for real
coefficients $A, B, C \in \mathbb{R}$ and a complex argument $z \in \mathbb{C}$. -/
noncomputable def choiKimSugawaObj (A B C : ℝ) (z : ℂ) : ℝ :=
  ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2

/-- Definitional unfolding of `choiKimSugawaObj`. -/
theorem choiKimSugawaObj_def (A B C : ℝ) (z : ℂ) :
    choiKimSugawaObj A B C z = ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem choiKimSugawaObj_apply (A B C : ℝ) (z : ℂ) :
    choiKimSugawaObj A B C z = ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 := by
  rfl

/-- The Choi–Kim–Sugawa functional
$\Psi(A, B, C) = \sup_{|z| \le 1} \bigl(|A + B z + C z^2| + 1 - |z|^2\bigr)$ over the closed
complex unit disk. -/
noncomputable def choiKimSugawaPsi (A B C : ℝ) : ℝ :=
  sSup (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1)

/-- Definitional unfolding of `choiKimSugawaPsi`. -/
theorem choiKimSugawaPsi_def (A B C : ℝ) :
    choiKimSugawaPsi A B C = sSup (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1) := by
  rfl

/-- The auxiliary piecewise expression $R(A, B, C)$ governing the opposite-sign regime
$A C < 0$ of $\Psi(A, B, C)$. -/
noncomputable def choiKimSugawaR (A B C : ℝ) : ℝ :=
  if |C| * (|B| + 4 * |A|) ≤ |A * B| then |A| + |B| - |C|
  else if |A * B| ≤ |C| * (|B| - 4 * |A|) then -|A| + |B| + |C|
  else (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))

/-- Definitional unfolding of `choiKimSugawaR`. -/
theorem choiKimSugawaR_def (A B C : ℝ) :
    choiKimSugawaR A B C =
      if |C| * (|B| + 4 * |A|) ≤ |A * B| then |A| + |B| - |C|
      else if |A * B| ≤ |C| * (|B| - 4 * |A|) then -|A| + |B| + |C|
      else (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
  rfl

private lemma continuous_choiKimSugawaObj (A B C : ℝ) :
    Continuous (choiKimSugawaObj A B C) := by
  unfold choiKimSugawaObj; fun_prop

private lemma isCompact_image_choiKimSugawaObj (A B C : ℝ) :
    IsCompact (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1) :=
  (isCompact_closedBall (0 : ℂ) 1).image (continuous_choiKimSugawaObj A B C)

private lemma nonempty_image_choiKimSugawaObj (A B C : ℝ) :
    (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1).Nonempty :=
  ⟨choiKimSugawaObj A B C 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩

/-- Every point of the closed unit disk has objective value bounded above by
`choiKimSugawaPsi A B C`. -/
theorem le_choiKimSugawaPsi {A B C : ℝ} {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    choiKimSugawaObj A B C z ≤ choiKimSugawaPsi A B C :=
  le_csSup (isCompact_image_choiKimSugawaObj A B C).bddAbove ⟨z, hz, rfl⟩

/-- `choiKimSugawaPsi A B C` is bounded above by `M` if and only if every point of the closed unit
disk has objective value at most `M`. -/
theorem choiKimSugawaPsi_le_iff {A B C M : ℝ} :
    choiKimSugawaPsi A B C ≤ M ↔
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, choiKimSugawaObj A B C z ≤ M := by
  rw [choiKimSugawaPsi_def, csSup_le_iff (isCompact_image_choiKimSugawaObj A B C).bddAbove
    (nonempty_image_choiKimSugawaObj A B C)]
  simp

/-- The supremum `choiKimSugawaPsi A B C` is attained at some point of the closed unit disk. -/
theorem exists_mem_closedBall_choiKimSugawaObj_eq (A B C : ℝ) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1, choiKimSugawaObj A B C z = choiKimSugawaPsi A B C :=
  (isCompact_image_choiKimSugawaObj A B C).sSup_mem (nonempty_image_choiKimSugawaObj A B C)

private lemma choiKimSugawaPsi_eq_of_bound_and_witness {A B C M : ℝ}
    (h_le : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, choiKimSugawaObj A B C z ≤ M)
    (h_wit : ∃ z ∈ Metric.closedBall (0 : ℂ) 1, M ≤ choiKimSugawaObj A B C z) :
    choiKimSugawaPsi A B C = M := by
  apply le_antisymm (choiKimSugawaPsi_le_iff.mpr h_le)
  rcases h_wit with ⟨z, hz, hMz⟩
  exact hMz.trans (le_choiKimSugawaPsi hz)

/-- Negating the linear coefficient `B` leaves `choiKimSugawaPsi A B C` unchanged. -/
theorem choiKimSugawaPsi_neg_mid (A B C : ℝ) :
    choiKimSugawaPsi A (-B) C = choiKimSugawaPsi A B C := by
  have hobj : ∀ z : ℂ, choiKimSugawaObj A (-B) C z = choiKimSugawaObj A B C (-z) := by
    intro z
    simp only [choiKimSugawaObj_apply, Complex.ofReal_neg, norm_neg]
    congr 2; ring_nf
  apply le_antisymm
  · rw [choiKimSugawaPsi_le_iff]
    intro z hz
    rw [hobj z]
    exact le_choiKimSugawaPsi (by simpa using hz)
  · rw [choiKimSugawaPsi_le_iff]
    intro z hz
    have h := le_choiKimSugawaPsi (A := A) (B := -B) (C := C) (z := -z) (by simpa using hz)
    rwa [hobj (-z), neg_neg] at h

/-- Simultaneously negating all three coefficients leaves `choiKimSugawaPsi A B C` unchanged. -/
theorem choiKimSugawaPsi_neg_all (A B C : ℝ) :
    choiKimSugawaPsi (-A) (-B) (-C) = choiKimSugawaPsi A B C := by
  have hobj : ∀ z : ℂ, choiKimSugawaObj (-A) (-B) (-C) z = choiKimSugawaObj A B C z := by
    intro z
    simp only [choiKimSugawaObj_apply, Complex.ofReal_neg]
    have hneg : (-(A : ℂ) + -(B : ℂ) * z + -(C : ℂ) * z ^ 2) =
        -((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2) := by ring
    rw [hneg, norm_neg]
  simp_rw [choiKimSugawaPsi_def, hobj]

private lemma choiKimSugawaR_neg_mid (A B C : ℝ) :
    choiKimSugawaR A (-B) C = choiKimSugawaR A B C := by
  simp only [choiKimSugawaR_def, abs_neg, mul_neg, neg_sq]

private lemma choiKimSugawaR_neg_all (A B C : ℝ) :
    choiKimSugawaR (-A) (-B) (-C) = choiKimSugawaR A B C := by
  simp only [choiKimSugawaR_def, abs_neg, neg_mul_neg, neg_sq]
  have hmul : 4 * -A * -C = 4 * A * C := by ring
  rw [hmul]

private lemma real_mem_closedBall_of_Icc {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    (x : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨hx0, hx1⟩

private lemma choiKimSugawaObj_real (A B C x : ℝ) :
    choiKimSugawaObj A B C (x : ℂ) = |A + B * x + C * x ^ 2| + 1 - x ^ 2 := by
  have hnorm1 : ‖(A : ℂ) + (B : ℂ) * (x : ℂ) + (C : ℂ) * (x : ℂ) ^ 2‖ =
      |A + B * x + C * x ^ 2| := by
    have hcast : (A : ℂ) + (B : ℂ) * (x : ℂ) + (C : ℂ) * (x : ℂ) ^ 2 =
        ((A + B * x + C * x ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hnorm2 : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [choiKimSugawaObj_apply, hnorm1, hnorm2]

/-! ### Same-Sign Regime ($A C \ge 0$) -/

private lemma choiKimSugawaObj_real_nonneg {A B C r : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hr0 : 0 ≤ r) :
    choiKimSugawaObj A B C (r : ℂ) = A + B * r + C * r ^ 2 + 1 - r ^ 2 := by
  rw [choiKimSugawaObj_real, abs_of_nonneg (by positivity)]

private lemma choiKimSugawaPsi_of_nonneg_all {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    choiKimSugawaPsi A B C =
      if 2 * (1 - C) ≤ B then A + B + C else 1 + A + B ^ 2 / (4 * (1 - C)) := by
  have h_upper_r : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      choiKimSugawaObj A B C z ≤ A + B * ‖z‖ + C * ‖z‖ ^ 2 + 1 - ‖z‖ ^ 2 := by
    intro z _
    rw [choiKimSugawaObj_apply]
    have htri : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ≤ A + B * ‖z‖ + C * ‖z‖ ^ 2 := by
      calc
        ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖
            ≤ ‖(A : ℂ) + (B : ℂ) * z‖ + ‖(C : ℂ) * z ^ 2‖ := norm_add_le _ _
        _ ≤ ‖(A : ℂ)‖ + ‖(B : ℂ) * z‖ + ‖(C : ℂ) * z ^ 2‖ := by gcongr; exact norm_add_le _ _
        _ = |A| + |B| * ‖z‖ + |C| * ‖z‖ ^ 2 := by simp [norm_pow, Real.norm_eq_abs]
        _ = A + B * ‖z‖ + C * ‖z‖ ^ 2 := by
              rw [abs_of_nonneg hA, abs_of_nonneg hB, abs_of_nonneg hC]
    linarith
  split_ifs with hcond
  · apply choiKimSugawaPsi_eq_of_bound_and_witness
    · intro z hz
      have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
      have hr1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hfac : 0 ≤ B - (1 - C) * (1 + ‖z‖) := by rcases le_or_gt C 1 with _ | _ <;> nlinarith
      have hprod : 0 ≤ (1 - ‖z‖) * (B - (1 - C) * (1 + ‖z‖)) := mul_nonneg (by linarith) hfac
      exact (h_upper_r z hz).trans (by linarith)
    · refine ⟨((1 : ℝ) : ℂ), real_mem_closedBall_of_Icc (by norm_num) (by norm_num), ?_⟩
      rw [choiKimSugawaObj_real_nonneg hA hB hC zero_le_one]; linarith
  · push Not at hcond
    have h1C : 0 < 1 - C := by linarith
    apply choiKimSugawaPsi_eq_of_bound_and_witness
    · intro z hz
      have h4 : (0 : ℝ) < 4 * (1 - C) := by positivity
      have hsq : 0 ≤ (2 * (1 - C) * ‖z‖ - B) ^ 2 / (4 * (1 - C)) := by positivity
      have hid : 1 + A + B ^ 2 / (4 * (1 - C)) - (A + B * ‖z‖ + C * ‖z‖ ^ 2 + 1 - ‖z‖ ^ 2) =
          (2 * (1 - C) * ‖z‖ - B) ^ 2 / (4 * (1 - C)) := by field_simp [h4.ne']; ring
      exact (h_upper_r z hz).trans (by linarith)
    · let r₀ : ℝ := B / (2 * (1 - C))
      have hr₀0 : 0 ≤ r₀ := by positivity
      have hr₀1 : r₀ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      refine ⟨(r₀ : ℂ), real_mem_closedBall_of_Icc (by linarith) hr₀1, ?_⟩
      rw [choiKimSugawaObj_real_nonneg hA hB hC hr₀0]
      have heq : 1 + A + B ^ 2 / (4 * (1 - C)) = A + B * r₀ + C * r₀ ^ 2 + 1 - r₀ ^ 2 := by
        dsimp [r₀]; field_simp [h1C.ne']; ring
      linarith

/-- Closed-form evaluation of `choiKimSugawaPsi A B C` in the same-sign regime $A C \ge 0$. -/
theorem choiKimSugawaPsi_of_mul_nonneg {A B C : ℝ} (hAC : 0 ≤ A * C) :
    choiKimSugawaPsi A B C =
      if 2 * (1 - |C|) ≤ |B| then |A| + |B| + |C|
      else 1 + |A| + B ^ 2 / (4 * (1 - |C|)) := by
  have hsigns : (0 ≤ A ∧ 0 ≤ C) ∨ (A ≤ 0 ∧ C ≤ 0) := by
    rcases le_or_gt 0 A with hA | hA
    · rcases le_or_gt 0 C with hC | hC
      · exact Or.inl ⟨hA, hC⟩
      · rcases eq_or_lt_of_le hA with rfl | hApos
        · exact Or.inr ⟨le_refl 0, hC.le⟩
        · exfalso; nlinarith [mul_neg_of_pos_of_neg hApos hC]
    · rcases le_or_gt C 0 with hC | hC
      · exact Or.inr ⟨hA.le, hC⟩
      · exfalso; nlinarith [mul_neg_of_neg_of_pos hA hC]
  have hwlog_B : ∀ {A' C' : ℝ}, 0 ≤ A' → 0 ≤ C' → ∀ B' : ℝ,
      choiKimSugawaPsi A' B' C' =
        if 2 * (1 - |C'|) ≤ |B'| then |A'| + |B'| + |C'|
        else 1 + |A'| + B' ^ 2 / (4 * (1 - |C'|)) := by
    intro A' C' hA' hC' B'
    rcases le_total 0 B' with hB' | hB'
    · rw [choiKimSugawaPsi_of_nonneg_all hA' hB' hC',
        abs_of_nonneg hA', abs_of_nonneg hB', abs_of_nonneg hC']
    · rw [← choiKimSugawaPsi_neg_mid,
        choiKimSugawaPsi_of_nonneg_all hA' (neg_nonneg.mpr hB') hC',
        abs_of_nonneg hA', abs_of_nonpos hB', abs_of_nonneg hC', neg_sq]
  rcases hsigns with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · exact hwlog_B hA hC B
  · rw [← choiKimSugawaPsi_neg_all,
      hwlog_B (neg_nonneg.mpr hA) (neg_nonneg.mpr hC) (-B)]
    simp

/-! ### Opposite-Sign Regime ($A C < 0$): Modulus Identity and Three Radial Envelopes -/

/-- Exact Cartesian modulus-squared identity for $a + b z - c z^2$ in terms of $r^2 = ‖z‖^2$ and
$x = \mathrm{Re}(z)$. -/
private lemma norm_sq_quad_cartesian (a b c : ℝ) (z : ℂ) :
    ‖(a : ℂ) + (b : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 =
      (a + c * ‖z‖ ^ 2) ^ 2 + b ^ 2 * ‖z‖ ^ 2 +
        2 * b * (a - c * ‖z‖ ^ 2) * z.re - 4 * a * c * z.re ^ 2 := by
  let w : ℂ := (a : ℂ) + (b : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2
  change ‖w‖ ^ 2 = _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  have hre : w.re = a + b * z.re - c * (z.re ^ 2 - z.im ^ 2) := by
    dsimp [w]; simp [sq]; ring
  have him : w.im = b * z.im - 2 * c * z.re * z.im := by
    dsimp [w]; simp [sq]; ring
  rw [hre, him]
  ring

/-- Universal square-root envelope: for all $z \in \mathbb{C}$, `choiKimSugawaObj a b (-c) z` is
at most $1 + a K + (c K - 1) ‖z‖^2$ where $K = \sqrt{1 + b^2 / (4 a c)}$. -/
private lemma choiKimSugawaObj_le_sqrt_envelope {a b c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (z : ℂ) :
    choiKimSugawaObj a b (-c) z ≤
      1 + a * Real.sqrt (1 + b ^ 2 / (4 * a * c)) +
        (c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) - 1) * ‖z‖ ^ 2 := by
  let K := Real.sqrt (1 + b ^ 2 / (4 * a * c))
  let r := ‖z‖
  let W := ‖(a : ℂ) + (b : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖
  have h4ac : 0 < 4 * a * c := by positivity
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = 1 + b ^ 2 / (4 * a * c) := Real.sq_sqrt (by positivity)
  have hW0 : 0 ≤ W := norm_nonneg _
  have hrhs0 : 0 ≤ (a + c * r ^ 2) * K := by positivity
  have hWsq : W ^ 2 ≤ ((a + c * r ^ 2) * K) ^ 2 := by
    have hid : ((a + c * r ^ 2) * K) ^ 2 - W ^ 2 =
        (4 * a * c * z.re - b * (a - c * r ^ 2)) ^ 2 / (4 * a * c) := by
      dsimp [W, r]
      rw [mul_pow, hKsq, norm_sq_quad_cartesian]
      field_simp [h4ac.ne']
      ring
    have hnn : 0 ≤ (4 * a * c * z.re - b * (a - c * r ^ 2)) ^ 2 / (4 * a * c) := by positivity
    linarith
  have hWle : W ≤ (a + c * r ^ 2) * K := by
    nlinarith [sq_nonneg (W + (a + c * r ^ 2) * K)]
  change W + 1 - r ^ 2 ≤ 1 + a * K + (c * K - 1) * r ^ 2
  linarith

/-- Positive-axis quadratic envelope when $4 a c ‖z‖ \le b (a - c ‖z‖^2)$. -/
private lemma choiKimSugawaObj_le_pos_quad {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) {z : ℂ}
    (hreg : 4 * a * c * ‖z‖ ≤ b * (a - c * ‖z‖ ^ 2)) :
    choiKimSugawaObj a b (-c) z ≤ 1 + a + b * ‖z‖ - (1 + c) * ‖z‖ ^ 2 := by
  let r := ‖z‖
  let W := ‖(a : ℂ) + (b : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hx_le : z.re ≤ r := (abs_le.mp (Complex.abs_re_le_norm z)).2
  have hac : 0 ≤ a - c * r ^ 2 := by
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · have hr_zero : r = 0 := by nlinarith [mul_pos ha hc]
      rw [hr_zero]; simp [ha.le]
    · exact nonneg_of_mul_nonneg_right (le_trans (by positivity) hreg) hbpos
  have hWsq : W ^ 2 ≤ (a + b * r - c * r ^ 2) ^ 2 := by
    have hid : (a + b * r - c * r ^ 2) ^ 2 - W ^ 2 =
        (r - z.re) * (2 * (b * (a - c * r ^ 2) - 4 * a * c * r) +
          4 * a * c * (r - z.re)) := by
      dsimp [W, r]
      rw [norm_sq_quad_cartesian]
      ring
    have hnn : 0 ≤ (r - z.re) * (2 * (b * (a - c * r ^ 2) - 4 * a * c * r) +
        4 * a * c * (r - z.re)) := by
      apply mul_nonneg (by linarith)
      have h1 : 0 ≤ 2 * (b * (a - c * r ^ 2) - 4 * a * c * r) := by linarith
      have h2 : 0 ≤ 4 * a * c * (r - z.re) := mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  have hW0 : 0 ≤ W := norm_nonneg _
  have hrhs0 : 0 ≤ a + b * r - c * r ^ 2 := by linarith [mul_nonneg hb hr0]
  have hWle : W ≤ a + b * r - c * r ^ 2 := by
    nlinarith [sq_nonneg (W + (a + b * r - c * r ^ 2))]
  change W + 1 - r ^ 2 ≤ 1 + a + b * r - (1 + c) * r ^ 2
  linarith

/-- Negative-axis quadratic envelope when $b > 0$ and $4 a c ‖z‖ \le b (c ‖z‖^2 - a)$. -/
private lemma choiKimSugawaObj_le_neg_quad {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {z : ℂ}
    (hreg : 4 * a * c * ‖z‖ ≤ b * (c * ‖z‖ ^ 2 - a)) :
    choiKimSugawaObj a b (-c) z ≤ 1 - a + b * ‖z‖ - (1 - c) * ‖z‖ ^ 2 := by
  let r := ‖z‖
  let W := ‖(a : ℂ) + (b : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hx_ge : -r ≤ z.re := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hca : 0 ≤ c * r ^ 2 - a :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) hreg) hb
  have hWsq : W ^ 2 ≤ (-a + b * r + c * r ^ 2) ^ 2 := by
    have hid : (-a + b * r + c * r ^ 2) ^ 2 - W ^ 2 =
        (r + z.re) * (2 * (b * (c * r ^ 2 - a) - 4 * a * c * r) +
          4 * a * c * (r + z.re)) := by
      dsimp [W, r]
      rw [norm_sq_quad_cartesian]
      ring
    have hnn : 0 ≤ (r + z.re) * (2 * (b * (c * r ^ 2 - a) - 4 * a * c * r) +
        4 * a * c * (r + z.re)) := by
      apply mul_nonneg (by linarith)
      have h1 : 0 ≤ 2 * (b * (c * r ^ 2 - a) - 4 * a * c * r) := by linarith
      have h2 : 0 ≤ 4 * a * c * (r + z.re) := mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  have hW0 : 0 ≤ W := norm_nonneg _
  have hrhs0 : 0 ≤ -a + b * r + c * r ^ 2 := by linarith [mul_nonneg hb.le hr0]
  have hWle : W ≤ -a + b * r + c * r ^ 2 := by
    nlinarith [sq_nonneg (W + (-a + b * r + c * r ^ 2))]
  change W + 1 - r ^ 2 ≤ 1 - a + b * r - (1 - c) * r ^ 2
  linarith

/-! ### Opposite-Sign Regime ($A C < 0$): Branch-by-Branch Proofs -/

/-- Polynomial separation lemma: when $b^2 < 4 a (1 - c^2) / c$ and $b \ge 2 (1 + c)$, the
positive-boundary inequality $c (b + 4 a) < a b$ holds strictly. -/
private lemma lt_ab_of_sq_lt_thresh_of_ge {a b c : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (h_thresh : b ^ 2 < 4 * a * (1 - c ^ 2) / c)
    (hb_ge : 2 * (1 + c) ≤ b) :
    c * (b + 4 * a) < a * b := by
  have hcb2 : c * b ^ 2 < 4 * a * (1 - c ^ 2) := by
    have h := (lt_div_iff₀ hc).mp h_thresh
    linarith
  have h1c2 : 0 < 1 - c ^ 2 := by
    have hpos : 0 < 4 * a * (1 - c ^ 2) := lt_of_le_of_lt (by positivity) hcb2
    nlinarith
  have hc_lt1 : c < 1 := by nlinarith
  have hb_pos : 0 < b := by linarith
  have hb4c : 0 < b - 4 * c := by linarith
  have hid : 4 * (1 - c ^ 2) * (a * b - c * (b + 4 * a)) =
      (b - 4 * c) * (4 * a * (1 - c ^ 2) - c * b ^ 2) +
        c * b * (b - 2 * (1 + c)) * (b + 2 * (1 - c)) := by ring
  have hrhs_pos : 0 < (b - 4 * c) * (4 * a * (1 - c ^ 2) - c * b ^ 2) +
      c * b * (b - 2 * (1 + c)) * (b + 2 * (1 - c)) := by
    have h1 : 0 < (b - 4 * c) * (4 * a * (1 - c ^ 2) - c * b ^ 2) :=
      mul_pos hb4c (by linarith)
    have h2 : 0 ≤ c * b * (b - 2 * (1 + c)) * (b + 2 * (1 - c)) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith
  have hprod_pos : 0 < 4 * (1 - c ^ 2) * (a * b - c * (b + 4 * a)) := by linarith
  have h4pos : 0 < 4 * (1 - c ^ 2) := by positivity
  have hdiff : 0 < a * b - c * (b + 4 * a) := (mul_pos_iff_of_pos_left h4pos).mp hprod_pos
  linarith

/-- Monotonicity condition $1 \le c \sqrt{1 + b^2 / (4 a c)}$ whenever
$4 a (1 - c^2) / c \le b^2$. -/
private lemma one_le_mul_sqrt_of_thresh_le {a b c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (h_ge : 4 * a * (1 - c ^ 2) / c ≤ b ^ 2) :
    1 ≤ c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) := by
  let K := Real.sqrt (1 + b ^ 2 / (4 * a * c))
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = 1 + b ^ 2 / (4 * a * c) := Real.sq_sqrt (by positivity)
  have hcsq : 1 ≤ (c * K) ^ 2 := by
    rw [mul_pow, hKsq]
    have hle : 4 * a * (1 - c ^ 2) ≤ b ^ 2 * c := (div_le_iff₀ hc).mp h_ge
    have hid : c ^ 2 * (1 + b ^ 2 / (4 * a * c)) = c ^ 2 + (b ^ 2 * c) / (4 * a) := by
      field_simp [ha.ne', hc.ne']
    rw [hid]
    have hdiv : 1 - c ^ 2 ≤ (b ^ 2 * c) / (4 * a) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hcK0 : 0 ≤ c * K := by positivity
  nlinarith

/-- Transition-radius upper bound via the negative-axis envelope at $r_2 = 2 a (K + 1) / b$
whenever $4 a (1 - c^2) / c \le b^2$ and $z \in \overline{\mathbb{U}}$. -/
private lemma exists_neg_quad_dom_of_thresh_le {a b c : ℝ}
    (ha : 0 < a) (hb_pos : 0 < b) (hc : 0 < c)
    (h_thresh : 4 * a * (1 - c ^ 2) / c ≤ b ^ 2)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ∃ r_dom : ℝ, 0 ≤ r_dom ∧
      (a * b ≤ c * (b - 4 * a) → r_dom ≤ 1) ∧
      choiKimSugawaObj a b (-c) z ≤ 1 - a + b * r_dom - (1 - c) * r_dom ^ 2 := by
  let r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r ≤ 1 := by simpa [r, Metric.mem_closedBall, dist_zero_right] using hz
  rcases le_or_gt (4 * a * c * r) (b * (c * r ^ 2 - a)) with hreg | hreg
  · exact ⟨r, hr0, fun _ ↦ hr1, choiKimSugawaObj_le_neg_quad ha hb_pos hc hreg⟩
  · let K := Real.sqrt (1 + b ^ 2 / (4 * a * c))
    have h4ac : 0 < 4 * a * c := by positivity
    have hKsq : K ^ 2 = 1 + b ^ 2 / (4 * a * c) := Real.sq_sqrt (by positivity)
    have hK_gt1 : 1 < K := by
      have hgt : 1 < K ^ 2 := by
        rw [hKsq]; linarith [div_pos (sq_pos_of_pos hb_pos) h4ac]
      have hK0 : 0 ≤ K := Real.sqrt_nonneg _
      nlinarith
    have hb2_eq : b ^ 2 = 4 * a * c * (K ^ 2 - 1) := by
      rw [hKsq]; field_simp [h4ac.ne']; ring
    let r₂ : ℝ := 2 * a * (K + 1) / b
    have hr₂_pos : 0 < r₂ := by positivity
    have hbr₂ : b * r₂ = 2 * a * (K + 1) := by
      dsimp [r₂]; exact mul_div_cancel₀ _ hb_pos.ne'
    have hr₂_root : b * (c * r₂ ^ 2 - a) - 4 * a * c * r₂ = 0 := by
      have hmul : b * (b * (c * r₂ ^ 2 - a) - 4 * a * c * r₂) = 0 := by
        calc
          b * (b * (c * r₂ ^ 2 - a) - 4 * a * c * r₂)
              = c * (b * r₂) ^ 2 - a * b ^ 2 - 4 * a * c * (b * r₂) := by ring
          _ = 0 := by rw [hbr₂, hb2_eq]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hb_pos.ne'
    have hbcr₂_pos : 0 < b * c * r₂ - 4 * a * c := by
      have hbcr₂ : b * c * r₂ - 4 * a * c = 2 * a * c * (K - 1) := by
        calc
          b * c * r₂ - 4 * a * c = c * (b * r₂) - 4 * a * c := by ring
          _ = 2 * a * c * (K - 1) := by rw [hbr₂]; ring
      rw [hbcr₂]
      exact mul_pos (by positivity) (by linarith)
    have hr_le_r₂ : r ≤ r₂ := by
      have hfac : (r₂ - r) * (b * c * (r₂ + r) - 4 * a * c) =
          (b * (c * r₂ ^ 2 - a) - 4 * a * c * r₂) -
            (b * (c * r ^ 2 - a) - 4 * a * c * r) := by ring
      have hpos_fac : 0 < b * c * (r₂ + r) - 4 * a * c := by
        have : 0 ≤ b * c * r := by positivity
        linarith
      have hprod_pos : 0 < (r₂ - r) * (b * c * (r₂ + r) - 4 * a * c) := by linarith
      have hsub_pos : 0 < r₂ - r := (mul_pos_iff_of_pos_right hpos_fac).mp hprod_pos
      linarith
    have hcK : 1 ≤ c * K := one_le_mul_sqrt_of_thresh_le ha hc h_thresh
    have h_env := choiKimSugawaObj_le_sqrt_envelope (b := b) ha hc z
    have h_mono : 1 + a * K + (c * K - 1) * r ^ 2 ≤ 1 + a * K + (c * K - 1) * r₂ ^ 2 := by
      have hr_sq : r ^ 2 ≤ r₂ ^ 2 := by nlinarith
      nlinarith
    have h_match : 1 + a * K + (c * K - 1) * r₂ ^ 2 =
        1 - a + b * r₂ - (1 - c) * r₂ ^ 2 := by
      have hmul : b ^ 2 * ((1 + a * K + (c * K - 1) * r₂ ^ 2) -
          (1 - a + b * r₂ - (1 - c) * r₂ ^ 2)) = 0 := by
        calc
          b ^ 2 * ((1 + a * K + (c * K - 1) * r₂ ^ 2) -
              (1 - a + b * r₂ - (1 - c) * r₂ ^ 2))
              = a * (K + 1) * b ^ 2 + c * (K - 1) * (b * r₂) ^ 2 -
                  b ^ 2 * (b * r₂) := by ring
          _ = 0 := by rw [hbr₂, hb2_eq]; ring
      have hb2_ne : b ^ 2 ≠ 0 := pow_ne_zero 2 hb_pos.ne'
      linarith [(mul_eq_zero.mp hmul).resolve_left hb2_ne]
    refine ⟨r₂, hr₂_pos.le, ?_, h_env.trans (h_mono.trans h_match.le)⟩
    intro hr2
    have hfac : (b * c * (1 + r₂) - 4 * a * c) * (1 - r₂) =
        (b * (c - a) - 4 * a * c) - (b * (c * r₂ ^ 2 - a) - 4 * a * c * r₂) := by ring
    have hpos_fac : 0 < b * c * (1 + r₂) - 4 * a * c := by
      have : 0 < b * c := by positivity
      linarith
    have hprod_nn : 0 ≤ (b * c * (1 + r₂) - 4 * a * c) * (1 - r₂) := by linarith
    have hsub_nn : 0 ≤ 1 - r₂ := nonneg_of_mul_nonneg_right hprod_nn hpos_fac
    linarith

/-- Branch B1: $4 a (1 - c^2) / c \le b^2$ and $b < 2 (1 - c)$. -/
private lemma psi_neg_branch_B1 {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (h_ge : 4 * a * (1 - c ^ 2) / c ≤ b ^ 2)
    (hb_lt : b < 2 * (1 - c)) :
    choiKimSugawaPsi a b (-c) = 1 - a + b ^ 2 / (4 * (1 - c)) := by
  have h1c : 0 < 1 - c := by linarith
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  have hb_pos : 0 < b := by
    have hb2_pos : 0 < b ^ 2 := lt_of_lt_of_le (by positivity) h_ge
    rcases eq_or_lt_of_le hb with rfl | hpos
    · norm_num at hb2_pos
    · exact hpos
  let M : ℝ := 1 - a + b ^ 2 / (4 * (1 - c))
  have hphi3_le : ∀ r : ℝ, 1 - a + b * r - (1 - c) * r ^ 2 ≤ M := by
    intro r
    have h4 : 0 < 4 * (1 - c) := by positivity
    have hsq : 0 ≤ (2 * (1 - c) * r - b) ^ 2 / (4 * (1 - c)) := by positivity
    have hid : M - (1 - a + b * r - (1 - c) * r ^ 2) =
        (2 * (1 - c) * r - b) ^ 2 / (4 * (1 - c)) := by
      dsimp [M]; field_simp [h4.ne']; ring
    linarith
  apply choiKimSugawaPsi_eq_of_bound_and_witness
  · intro z hz
    rcases exists_neg_quad_dom_of_thresh_le ha hb_pos hc h_ge hz with ⟨r_dom, _, _, hdom⟩
    exact hdom.trans (hphi3_le r_dom)
  · let r₀ : ℝ := b / (2 * (1 - c))
    have hr₀_pos : 0 < r₀ := by positivity
    have hr₀_lt1 : r₀ < 1 := (div_lt_one (by positivity)).mpr hb_lt
    refine ⟨((-r₀ : ℝ) : ℂ), real_mem_closedBall_of_Icc (by linarith) (by linarith), ?_⟩
    rw [choiKimSugawaObj_real]
    have hreg₀ : 0 ≤ c * r₀ ^ 2 - a := by
      have hcb2 : 4 * a * (1 - c ^ 2) ≤ c * b ^ 2 := by
        have h := (div_le_iff₀ hc).mp h_ge
        linarith
      have hid : 4 * (1 - c) ^ 2 * (b * (c * r₀ ^ 2 - a) - 4 * a * c * r₀) =
          b * (c * b ^ 2 - 4 * a * (1 - c ^ 2)) := by
        dsimp [r₀]; field_simp [h1c.ne']; ring
      have hnn : 0 ≤ 4 * (1 - c) ^ 2 * (b * (c * r₀ ^ 2 - a) - 4 * a * c * r₀) := by
        rw [hid]; exact mul_nonneg hb_pos.le (by linarith)
      have hsub : 0 ≤ (4 * (1 - c) ^ 2) * (b * (c * r₀ ^ 2 - a) - 4 * a * c * r₀) := hnn
      have hsub' : 0 ≤ b * (c * r₀ ^ 2 - a) - 4 * a * c * r₀ :=
        nonneg_of_mul_nonneg_right hsub (by positivity)
      have hprod : 0 ≤ b * (c * r₀ ^ 2 - a) := by
        have : 0 ≤ 4 * a * c * r₀ := by positivity
        linarith
      exact nonneg_of_mul_nonneg_right hprod hb_pos
    have hneg_inside : a + b * (-r₀) + -c * (-r₀) ^ 2 ≤ 0 := by
      have : 0 ≤ b * r₀ := by positivity
      linarith [show a + b * (-r₀) + -c * (-r₀) ^ 2 = -(c * r₀ ^ 2 - a + b * r₀) by ring]
    rw [abs_of_nonpos hneg_inside]
    have heq : M = -(a + b * (-r₀) + -c * (-r₀) ^ 2) + 1 - (-r₀) ^ 2 := by
      dsimp [M, r₀]; field_simp [h1c.ne']; ring
    linarith

/-- Branch B2: $b^2 < \min(4 (1 + c)^2, 4 a (1 - c^2) / c)$. -/
private lemma psi_neg_branch_B2 {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hb_lt1 : b ^ 2 < 4 * (1 + c) ^ 2)
    (hb_lt2 : b ^ 2 < 4 * a * (1 - c ^ 2) / c) :
    choiKimSugawaPsi a b (-c) = 1 + a + b ^ 2 / (4 * (1 + c)) := by
  let M : ℝ := 1 + a + b ^ 2 / (4 * (1 + c))
  have hphi1_le : ∀ r : ℝ, 1 + a + b * r - (1 + c) * r ^ 2 ≤ M := by
    intro r
    have h4 : 0 < 4 * (1 + c) := by positivity
    have hsq : 0 ≤ (2 * (1 + c) * r - b) ^ 2 / (4 * (1 + c)) := by positivity
    have hid : M - (1 + a + b * r - (1 + c) * r ^ 2) =
        (2 * (1 + c) * r - b) ^ 2 / (4 * (1 + c)) := by
      dsimp [M]; field_simp [h4.ne']; ring
    linarith
  apply choiKimSugawaPsi_eq_of_bound_and_witness
  · intro z _
    let r := ‖z‖
    have hr0 : 0 ≤ r := norm_nonneg z
    rcases le_or_gt (4 * a * c * r) (b * (a - c * r ^ 2)) with hreg | hreg
    · exact (choiKimSugawaObj_le_pos_quad ha hb hc hreg).trans (hphi1_le r)
    · let K := Real.sqrt (1 + b ^ 2 / (4 * a * c))
      have h4ac : 0 < 4 * a * c := by positivity
      have hK0 : 0 ≤ K := Real.sqrt_nonneg _
      have hKsq : K ^ 2 = 1 + b ^ 2 / (4 * a * c) := Real.sq_sqrt (by positivity)
      have hK1_pos : 0 < K + 1 := by linarith
      have hb2_eq : b ^ 2 = 4 * a * c * (K ^ 2 - 1) := by
        rw [hKsq]; field_simp [h4ac.ne']; ring
      have hcK_lt : c * K < 1 := by
        have hcsq : (c * K) ^ 2 < 1 := by
          rw [mul_pow, hKsq]
          have hlt : b ^ 2 * c < 4 * a * (1 - c ^ 2) := (lt_div_iff₀ hc).mp hb_lt2
          have hid : c ^ 2 * (1 + b ^ 2 / (4 * a * c)) = c ^ 2 + (b ^ 2 * c) / (4 * a) := by
            field_simp [ha.ne', hc.ne']
          rw [hid]
          have hdiv : (b ^ 2 * c) / (4 * a) < 1 - c ^ 2 := by
            rw [div_lt_iff₀ (by positivity)]
            linarith
          linarith
        have hcK0 : 0 ≤ c * K := by positivity
        nlinarith
      let r₁ : ℝ := b / (2 * c * (K + 1))
      have hr₁_nn : 0 ≤ r₁ := by positivity
      have hr₁_sq_rel : c * (K + 1) * r₁ ^ 2 = a * (K - 1) := by
        dsimp [r₁]
        field_simp [hc.ne', hK1_pos.ne']
        rw [hb2_eq]
        ring
      have hr₁_root : b * (a - c * r₁ ^ 2) - 4 * a * c * r₁ = 0 := by
        have hmul : (K + 1) * (b * (a - c * r₁ ^ 2) - 4 * a * c * r₁) = 0 := by
          have h2cr₁ : 2 * c * (K + 1) * r₁ = b := by
            dsimp [r₁]; exact mul_div_cancel₀ _ (by positivity)
          calc
            (K + 1) * (b * (a - c * r₁ ^ 2) - 4 * a * c * r₁)
                = a * b * (K + 1) - b * (c * (K + 1) * r₁ ^ 2) -
                    2 * a * (2 * c * (K + 1) * r₁) := by ring
            _ = 0 := by rw [hr₁_sq_rel, h2cr₁]; ring
        exact (mul_eq_zero.mp hmul).resolve_left hK1_pos.ne'
      have hr₁_le_r : r₁ ≤ r := by
        have hfac : (r - r₁) * (b * c * (r + r₁) + 4 * a * c) =
            (b * (a - c * r₁ ^ 2) - 4 * a * c * r₁) -
              (b * (a - c * r ^ 2) - 4 * a * c * r) := by ring
        have hpos_fac : 0 < b * c * (r + r₁) + 4 * a * c := by positivity
        have hprod_pos : 0 < (r - r₁) * (b * c * (r + r₁) + 4 * a * c) := by linarith
        have hsub_pos : 0 < r - r₁ := (mul_pos_iff_of_pos_right hpos_fac).mp hprod_pos
        linarith
      have h_env := choiKimSugawaObj_le_sqrt_envelope (b := b) ha hc z
      have h_mono : 1 + a * K + (c * K - 1) * r ^ 2 ≤ 1 + a * K + (c * K - 1) * r₁ ^ 2 := by
        have hr_sq : r₁ ^ 2 ≤ r ^ 2 := by nlinarith
        nlinarith
      have h_match : 1 + a * K + (c * K - 1) * r₁ ^ 2 =
          1 + a + b * r₁ - (1 + c) * r₁ ^ 2 := by
        have h2cr₁ : 2 * c * (K + 1) * r₁ = b := by
          dsimp [r₁]; exact mul_div_cancel₀ _ (by positivity)
        have hmul : 2 * c * (K + 1) * ((1 + a * K + (c * K - 1) * r₁ ^ 2) -
            (1 + a + b * r₁ - (1 + c) * r₁ ^ 2)) = 0 := by
          calc
            2 * c * (K + 1) * ((1 + a * K + (c * K - 1) * r₁ ^ 2) -
                (1 + a + b * r₁ - (1 + c) * r₁ ^ 2))
                = 2 * a * c * (K ^ 2 - 1) +
                    2 * c * (K + 1) * (c * (K + 1) * r₁ ^ 2) -
                    b * (2 * c * (K + 1) * r₁) := by ring
            _ = 2 * a * c * (K ^ 2 - 1) + 2 * c * (K + 1) * (a * (K - 1)) - b * b := by
                  rw [hr₁_sq_rel, h2cr₁]
            _ = 4 * a * c * (K ^ 2 - 1) - b ^ 2 := by ring
            _ = 0 := by rw [hb2_eq]; ring
        have hden_pos : 0 < 2 * c * (K + 1) := by positivity
        linarith [(mul_eq_zero.mp hmul).resolve_left hden_pos.ne']
      exact h_env.trans (h_mono.trans (h_match.le.trans (hphi1_le r₁)))
  · have hb_lt_lin : b < 2 * (1 + c) := by
      have : 0 ≤ 2 * (1 + c) := by positivity
      nlinarith
    let r₀ : ℝ := b / (2 * (1 + c))
    have hr₀_nn : 0 ≤ r₀ := by positivity
    have hr₀_lt1 : r₀ < 1 := (div_lt_one (by positivity)).mpr hb_lt_lin
    refine ⟨(r₀ : ℂ), real_mem_closedBall_of_Icc (by linarith) hr₀_lt1.le, ?_⟩
    rw [choiKimSugawaObj_real]
    have hpos_inside : 0 ≤ a + b * r₀ + -c * r₀ ^ 2 := by
      have hcb2 : c * b ^ 2 < 4 * a * (1 - c ^ 2) := by
        have h := (lt_div_iff₀ hc).mp hb_lt2
        linarith
      have h1c : 0 < 1 + c := by positivity
      have hid : 4 * (1 + c) ^ 2 * (a + b * r₀ + -c * r₀ ^ 2) =
          (4 * a * (1 - c ^ 2) - c * b ^ 2) + 8 * a * c * (1 + c) + 2 * b ^ 2 * (1 + c) := by
        dsimp [r₀]; field_simp [h1c.ne']; ring
      have hnn : 0 ≤ 4 * (1 + c) ^ 2 * (a + b * r₀ + -c * r₀ ^ 2) := by
        rw [hid]
        have : 0 < 8 * a * c * (1 + c) := by positivity
        have : 0 ≤ 2 * b ^ 2 * (1 + c) := by positivity
        linarith
      exact nonneg_of_mul_nonneg_right hnn (by positivity)
    rw [abs_of_nonneg hpos_inside]
    have h1c : (1 + c : ℝ) ≠ 0 := by positivity
    have heq : M = a + b * r₀ + -c * r₀ ^ 2 + 1 - r₀ ^ 2 := by
      dsimp [M, r₀]; field_simp [h1c]; ring
    linarith

/-- Branch R1: boundary maximum at $z = 1$ when $c (b + 4 a) \le a b$ and Branch B2 fails. -/
private lemma psi_neg_branch_R1 {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hnotB2 : ¬(b ^ 2 < min (4 * (1 + c) ^ 2) (4 * a * (1 - c ^ 2) / c)))
    (hr1 : c * (b + 4 * a) ≤ a * b) :
    choiKimSugawaPsi a b (-c) = a + b - c := by
  have hb_pos : 0 < b := by
    rcases eq_or_lt_of_le hb with rfl | hpos
    · exfalso; nlinarith [mul_pos ha hc]
    · exact hpos
  have hb4c : 0 < b - 4 * c := by
    have h : 0 < c * b := by positivity
    have h2 : c * b ≤ a * (b - 4 * c) := by linarith
    exact (mul_pos_iff_of_pos_left ha).mp (lt_of_lt_of_le h h2)
  have hb_ge : 2 * (1 + c) ≤ b := by
    by_contra hlt
    push Not at hlt
    have hb2_lt : b ^ 2 < 4 * (1 + c) ^ 2 := by nlinarith
    have h_thresh_le : 4 * a * (1 - c ^ 2) / c ≤ b ^ 2 := by
      by_contra hlt2
      push Not at hlt2
      exact hnotB2 (lt_min hb2_lt hlt2)
    have hcb2 : 4 * a * (1 - c ^ 2) ≤ c * b ^ 2 := by
      have h := (div_le_iff₀ hc).mp h_thresh_le
      linarith
    have hc_lt1 : c < 1 := by linarith
    have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
    have hid : 4 * (1 - c ^ 2) * (a * b - c * (b + 4 * a)) =
        (b - 4 * c) * (4 * a * (1 - c ^ 2) - c * b ^ 2) +
          c * b * (b - 2 * (1 + c)) * (b + 2 * (1 - c)) := by ring
    have hrhs_neg : (b - 4 * c) * (4 * a * (1 - c ^ 2) - c * b ^ 2) +
        c * b * (b - 2 * (1 + c)) * (b + 2 * (1 - c)) < 0 := by
      have h1 : (b - 4 * c) * (4 * a * (1 - c ^ 2) - c * b ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hb4c.le (by linarith)
      have h2 : c * b * (b - 2 * (1 + c)) * (b + 2 * (1 - c)) < 0 := by
        have hcb : 0 < c * b := by positivity
        have hsum : 0 < b + 2 * (1 - c) := by linarith
        nlinarith
      linarith
    have hlhs_nn : 0 ≤ 4 * (1 - c ^ 2) * (a * b - c * (b + 4 * a)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  apply choiKimSugawaPsi_eq_of_bound_and_witness
  · intro z hz
    let r := ‖z‖
    have hr0 : 0 ≤ r := norm_nonneg z
    have hr1_norm : r ≤ 1 := by simpa [r, Metric.mem_closedBall, dist_zero_right] using hz
    have hreg : 4 * a * c * r ≤ b * (a - c * r ^ 2) := by
      have hr_sq : r ^ 2 ≤ 1 := by nlinarith
      have h1 : 4 * a * c * r ≤ 4 * a * c := by nlinarith [mul_pos ha hc]
      have hbc : 0 ≤ b * c * (1 - r ^ 2) := mul_nonneg (by positivity) (by linarith)
      have h2 : b * (a - c) ≤ b * (a - c * r ^ 2) := by linarith
      linarith
    have hquad := choiKimSugawaObj_le_pos_quad ha hb hc hreg
    have hstep : 1 + a + b * r - (1 + c) * r ^ 2 ≤ a + b - c := by
      have hfac : 0 ≤ (1 - r) * (b - (1 + c) * (1 + r)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    exact hquad.trans hstep
  · refine ⟨((1 : ℝ) : ℂ), real_mem_closedBall_of_Icc (by norm_num) (by norm_num), ?_⟩
    rw [choiKimSugawaObj_real]
    have hac : c < a := by
      have : 0 < (a - c) * b := by linarith [mul_pos ha hc]
      have : 0 < a - c := (mul_pos_iff_of_pos_right hb_pos).mp this
      linarith
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Whenever Branches B2 and R1 both fail for $a > 0$, $b \ge 0$, $c > 0$, the threshold
inequality $4 a (1 - c^2) / c \le b^2$ holds. -/
private lemma thresh_le_of_not_B2_not_R1 {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hnotB2 : ¬(b ^ 2 < min (4 * (1 + c) ^ 2) (4 * a * (1 - c ^ 2) / c)))
    (hnotR1 : ¬(c * (b + 4 * a) ≤ a * b)) :
    4 * a * (1 - c ^ 2) / c ≤ b ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hb2_ge : 4 * (1 + c) ^ 2 ≤ b ^ 2 := by
    by_contra hlt1
    push Not at hlt1
    exact hnotB2 (lt_min hlt1 hlt)
  have hb_ge : 2 * (1 + c) ≤ b := by
    have : 0 ≤ 2 * (1 + c) := by positivity
    nlinarith
  exact hnotR1 (lt_ab_of_sq_lt_thresh_of_ge ha hc hlt hb_ge).le

/-- Branch R2: boundary maximum at $z = -1$ when $a b \le c (b - 4 a)$ and Branches B1, B2 fail. -/
private lemma psi_neg_branch_R2 {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hnotB1 : ¬(4 * a * (1 - c ^ 2) / c ≤ b ^ 2 ∧ b < 2 * (1 - c)))
    (hnotB2 : ¬(b ^ 2 < min (4 * (1 + c) ^ 2) (4 * a * (1 - c ^ 2) / c)))
    (hr2 : a * b ≤ c * (b - 4 * a)) :
    choiKimSugawaPsi a b (-c) = -a + b + c := by
  have hb_pos : 0 < b := by
    rcases eq_or_lt_of_le hb with rfl | hpos
    · exfalso; nlinarith [mul_pos ha hc]
    · exact hpos
  have h_not_r1 : ¬(c * (b + 4 * a) ≤ a * b) := fun hr1 ↦ by nlinarith [mul_pos ha hc]
  have h_thresh_le := thresh_le_of_not_B2_not_R1 ha hb hc hnotB2 h_not_r1
  have hb_ge_one_sub : 2 * (1 - c) ≤ b := by
    by_contra hlt; push Not at hlt; exact hnotB1 ⟨h_thresh_le, hlt⟩
  have hphi3_le : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 1 - a + b * r - (1 - c) * r ^ 2 ≤ -a + b + c := by
    intro r hr0 hr1
    have hfac : 0 ≤ b - (1 - c) * (1 + r) := by rcases le_or_gt c 1 with _ | _ <;> nlinarith
    have hprod : 0 ≤ (1 - r) * (b - (1 - c) * (1 + r)) := mul_nonneg (by linarith) hfac
    linarith
  apply choiKimSugawaPsi_eq_of_bound_and_witness
  · intro z hz
    rcases exists_neg_quad_dom_of_thresh_le ha hb_pos hc h_thresh_le hz with
      ⟨r_dom, hr0, hr1_imp, hdom⟩
    exact hdom.trans (hphi3_le r_dom hr0 (hr1_imp hr2))
  · refine ⟨((-1 : ℝ) : ℂ), real_mem_closedBall_of_Icc (by norm_num) (by norm_num), ?_⟩
    rw [choiKimSugawaObj_real]
    have hca : a < c := by
      have hpos : 0 < (c - a) * b := by linarith [mul_pos ha hc]
      linarith [(mul_pos_iff_of_pos_right hb_pos).mp hpos]
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Branch R3: unit-circle interior-angle maximum $(c + a) \sqrt{1 + b^2 / (4 a c)}$ when
Branches B1, B2, R1, R2 all fail. -/
private lemma psi_neg_branch_R3 {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hnotB2 : ¬(b ^ 2 < min (4 * (1 + c) ^ 2) (4 * a * (1 - c ^ 2) / c)))
    (hnotR1 : ¬(c * (b + 4 * a) ≤ a * b))
    (hnotR2 : ¬(a * b ≤ c * (b - 4 * a))) :
    choiKimSugawaPsi a b (-c) = (c + a) * Real.sqrt (1 + b ^ 2 / (4 * a * c)) := by
  let K := Real.sqrt (1 + b ^ 2 / (4 * a * c))
  have h4ac : 0 < 4 * a * c := by positivity
  have hcK : 1 ≤ c * K :=
    one_le_mul_sqrt_of_thresh_le ha hc (thresh_le_of_not_B2_not_R1 ha hb hc hnotB2 hnotR1)
  apply choiKimSugawaPsi_eq_of_bound_and_witness
  · intro z hz
    have hr1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hr_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith
    have h_env := choiKimSugawaObj_le_sqrt_envelope (b := b) ha hc z
    change choiKimSugawaObj a b (-c) z ≤ 1 + a * K + (c * K - 1) * ‖z‖ ^ 2 at h_env
    nlinarith
  · push Not at hnotR1 hnotR2
    let x₀ : ℝ := b * (a - c) / (4 * a * c)
    have hx₀_abs : |x₀| ≤ 1 := by
      rw [abs_le]; dsimp [x₀]
      exact ⟨(le_div_iff₀ h4ac).mpr (by linarith), (div_le_iff₀ h4ac).mpr (by linarith)⟩
    have hx₀_sq : x₀ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx₀_abs]
    let z₀ : ℂ := (x₀ : ℂ) + (Real.sqrt (1 - x₀ ^ 2) : ℂ) * Complex.I
    have hz₀_re : z₀.re = x₀ := by simp [z₀]
    have hz₀_norm : ‖z₀‖ = 1 := by
      have hz₀_sq : ‖z₀‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz₀_re]
        have hz₀_im : z₀.im = Real.sqrt (1 - x₀ ^ 2) := by simp [z₀]
        rw [hz₀_im, Real.mul_self_sqrt (by linarith)]
        ring
      nlinarith [norm_nonneg z₀]
    refine ⟨z₀, by rw [Metric.mem_closedBall, dist_zero_right, hz₀_norm], ?_⟩
    rw [choiKimSugawaObj_apply, hz₀_norm, one_pow]
    have hK0 : 0 ≤ K := Real.sqrt_nonneg _
    have hKsq : K ^ 2 = 1 + b ^ 2 / (4 * a * c) := Real.sq_sqrt (by positivity)
    have hWsq : ‖(a : ℂ) + (b : ℂ) * z₀ + ((-c : ℝ) : ℂ) * z₀ ^ 2‖ ^ 2 = ((c + a) * K) ^ 2 := by
      rw [norm_sq_quad_cartesian, hz₀_norm, one_pow, hz₀_re, mul_pow, hKsq]
      dsimp [x₀]; field_simp [h4ac.ne']; ring
    have hW0 : 0 ≤ ‖(a : ℂ) + (b : ℂ) * z₀ + ((-c : ℝ) : ℂ) * z₀ ^ 2‖ := norm_nonneg _
    have hrhs0 : 0 ≤ (c + a) * K := by positivity
    have hWeq : ‖(a : ℂ) + (b : ℂ) * z₀ + ((-c : ℝ) : ℂ) * z₀ ^ 2‖ = (c + a) * K := by
      nlinarith [sq_nonneg (‖(a : ℂ) + (b : ℂ) * z₀ + ((-c : ℝ) : ℂ) * z₀ ^ 2‖ - (c + a) * K)]
    linarith

/-- Combined WLOG theorem for $A = a > 0$, $B = b \ge 0$, $C = -c < 0$. -/
private lemma choiKimSugawaPsi_of_pos_nonneg_neg {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    choiKimSugawaPsi a b (-c) =
      if -4 * a * (-c) * (((-c) ^ 2)⁻¹ - 1) ≤ b ^ 2 ∧ |b| < 2 * (1 - |-c|) then
        1 - |a| + b ^ 2 / (4 * (1 - |-c|))
      else if b ^ 2 < min (4 * (1 + |-c|) ^ 2) (-4 * a * (-c) * (((-c) ^ 2)⁻¹ - 1)) then
        1 + |a| + b ^ 2 / (4 * (1 + |-c|))
      else
        choiKimSugawaR a b (-c) := by
  have h_thresh_eq : -4 * a * (-c) * (((-c) ^ 2)⁻¹ - 1) = 4 * a * (1 - c ^ 2) / c := by
    field_simp [hc.ne']
  have habs_a : |a| = a := abs_of_pos ha
  have habs_b : |b| = b := abs_of_nonneg hb
  have habs_c : |-c| = c := by rw [abs_neg, abs_of_pos hc]
  have habs_ab : |a * b| = a * b := abs_of_nonneg (by positivity)
  have hsqrt_eq : 1 - b ^ 2 / (4 * a * (-c)) = 1 + b ^ 2 / (4 * a * c) := by
    field_simp [ha.ne', hc.ne']; ring
  rw [h_thresh_eq, habs_a, habs_b, habs_c]
  split_ifs with hB1 hB2
  · exact psi_neg_branch_B1 ha hb hc hB1.1 hB1.2
  · exact psi_neg_branch_B2 ha hb hc (lt_of_lt_of_le hB2 (min_le_left _ _))
      (lt_of_lt_of_le hB2 (min_le_right _ _))
  · rw [choiKimSugawaR_def, habs_a, habs_b, habs_c, habs_ab, hsqrt_eq]
    split_ifs with hR1 hR2
    · exact psi_neg_branch_R1 ha hb hc hB2 hR1
    · exact psi_neg_branch_R2 ha hb hc hB1 hB2 hR2
    · exact psi_neg_branch_R3 ha hb hc hB2 hR1 hR2

/-- Closed-form evaluation of `choiKimSugawaPsi A B C` in the opposite-sign regime $A C < 0$. -/
theorem choiKimSugawaPsi_of_mul_neg {A B C : ℝ} (hAC : A * C < 0) :
    choiKimSugawaPsi A B C =
      if -4 * A * C * ((C ^ 2)⁻¹ - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|) then
        1 - |A| + B ^ 2 / (4 * (1 - |C|))
      else if B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * ((C ^ 2)⁻¹ - 1)) then
        1 + |A| + B ^ 2 / (4 * (1 + |C|))
      else
        choiKimSugawaR A B C := by
  have hwlog_B : ∀ {a c : ℝ}, 0 < a → 0 < c → ∀ B' : ℝ,
      choiKimSugawaPsi a B' (-c) =
        if -4 * a * (-c) * (((-c) ^ 2)⁻¹ - 1) ≤ B' ^ 2 ∧ |B'| < 2 * (1 - |-c|) then
          1 - |a| + B' ^ 2 / (4 * (1 - |-c|))
        else if B' ^ 2 < min (4 * (1 + |-c|) ^ 2) (-4 * a * (-c) * (((-c) ^ 2)⁻¹ - 1)) then
          1 + |a| + B' ^ 2 / (4 * (1 + |-c|))
        else
          choiKimSugawaR a B' (-c) := by
    intro a c ha hc B'
    rcases le_total 0 B' with hB' | hB'
    · exact choiKimSugawaPsi_of_pos_nonneg_neg ha hB' hc
    · rw [← choiKimSugawaPsi_neg_mid,
        choiKimSugawaPsi_of_pos_nonneg_neg ha (neg_nonneg.mpr hB') hc, choiKimSugawaR_neg_mid]
      simp
  have hsigns : (0 < A ∧ C < 0) ∨ (A < 0 ∧ 0 < C) := by
    rcases lt_trichotomy 0 A with hA | rfl | hA
    · rcases lt_or_ge C 0 with hC | hC
      · exact Or.inl ⟨hA, hC⟩
      · exfalso; nlinarith [mul_nonneg hA.le hC]
    · simp at hAC
    · rcases lt_or_ge 0 C with hC | hC
      · exact Or.inr ⟨hA, hC⟩
      · exfalso; nlinarith [mul_nonneg_of_nonpos_of_nonpos hA.le hC]
  rcases hsigns with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · simpa [neg_neg] using hwlog_B hA (neg_pos.mpr hC) B
  · rw [← choiKimSugawaPsi_neg_all]
    have hmul : -4 * -A * -C = -4 * A * C := by ring
    simpa [choiKimSugawaR_neg_all, hmul] using hwlog_B (neg_pos.mpr hA) hC (-B)

end Papers.arxiv_2610_33031
