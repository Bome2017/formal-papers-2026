module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Shobhit Kumar, "The
   second and third Hankel determinants for certain convex subclass of functions",
   arXiv:2604.10301, https://arxiv.org/abs/2604.10301v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choi–Kim–Sugawa Quadratic Modulus Extremal Formula on the Closed Unit Disk

This module formalizes under standard Lean axioms the exact closed-form evaluation of the
quadratic modulus extremal functional on the closed unit disk
$\overline{\mathbb{D}} \subset \mathbb{C}$,
$$
  Y(A, B, C) := \sup_{|z| \le 1} \bigl(|A + B z + C z^2| + 1 - |z|^2\bigr),
$$
for arbitrary real parameters $A, B, C \in \mathbb{R}$, originally established by J. H. Choi,
Y. C. Kim, and T. Sugawa (*J. Math. Soc. Japan* **59**(3) (2007), Lemma 2.3, p. 712) and recalled
as Lemma 3.2 in Allu–Kumar (`arXiv:2604.10301`).

By compactness of $\overline{\mathbb{D}}$ and continuity of the objective, the supremum is attained
on $\overline{\mathbb{D}}$. Using the algebraic norm-square decomposition in terms of $r = |z|$ and
$x = \mathrm{Re}\,z$ together with sign symmetries of $(A, B, C)$, both the same-sign regime
$A C \ge 0$ and all five sub-regimes of the opposite-sign regime $A C < 0$ are proved directly by
elementary quadratic optimization without trigonometric parameterization.

## Main declarations

* `Papers.arxiv_2604_10301.choiKimSugawaObj`: the objective $|A + B z + C z^2| + 1 - |z|^2$.
* `Papers.arxiv_2604_10301.choiKimSugawaY`: the extremal value $Y(A, B, C)$ on
  `Metric.closedBall (0 : ℂ) 1`.
* `Papers.arxiv_2604_10301.choiKimSugawaR`: the boundary/interior auxiliary piecewise expression
  $R(A, B, C)$ in the opposite-sign regime $A C < 0$.
* `Papers.arxiv_2604_10301.isGreatest_choiKimSugawaY`,
  `Papers.arxiv_2604_10301.le_choiKimSugawaY`, `Papers.arxiv_2604_10301.choiKimSugawaY_le_iff`:
  attainment of the maximum on $\overline{\mathbb{D}}$ and upper-bound characterization.
* `Papers.arxiv_2604_10301.choiKimSugawaY_neg_all`,
  `Papers.arxiv_2604_10301.choiKimSugawaY_neg_B`: sign-reversal symmetries of $Y(A, B, C)$.
* `Papers.arxiv_2604_10301.choiKimSugawaY_of_mul_nonneg`,
  `Papers.arxiv_2604_10301.choiKimSugawaY_of_mul_nonneg_of_ge`,
  `Papers.arxiv_2604_10301.choiKimSugawaY_of_mul_nonneg_of_lt`: exact evaluation when $A C \ge 0$.
* `Papers.arxiv_2604_10301.choiKimSugawaY_of_mul_neg`: exact evaluation when $A C < 0$.
* `Papers.arxiv_2604_10301.counterexample_lemma2_ii_exponent`,
  `Papers.arxiv_2604_10301.counterexample_lemma2_ii_sign_R`: concrete real triples demonstrating
  the two typographical slips in the printed transcription of Lemma 3.2(ii).

## Source correspondence

* Lemma 3.2 (`\label{lemma2}`, `Bern_Con_quad.tex`, lines 487–520; citing Choi–Kim–Sugawa 2007,
  Lemma 2.3): `choiKimSugawaObj`, `choiKimSugawaY`, `choiKimSugawaR`,
  `choiKimSugawaY_of_mul_nonneg`, `choiKimSugawaY_of_mul_neg`.

## Formalization Notes

Two typographical statement discrepancies in Lemma 3.2(ii) (`Bern_Con_quad.tex`, lines 505–506 and
line 514) relative to Choi–Kim–Sugawa (2007), Lemma 2.3, p. 712 are repaired in
`choiKimSugawaR` and `choiKimSugawaY_of_mul_neg` (note that the main Hankel determinant proofs in
`Bern_Con_quad.tex` invoke only part (i), $A C \ge 0$, so downstream results are unaffected):

1. In `Bern_Con_quad.tex`, lines 505–506, the threshold expression in the first two branch
   conditions of Lemma 3.2(ii) is printed as $-4 A C (C^2 - 1)$ instead of $-4 A C (C^{-2} - 1)$.
   For $(A, B, C) = (1, 1/2, -1/2)$, one has $A C < 0$, $-4 A C (C^2 - 1) = -3/2 \le 1/4 = B^2$,
   and $|B| = 1/2 < 1 = 2(1 - |C|)$, yet $Y(1, 1/2, -1/2) = 49/24 \ne 1/8 =
   1 - |A| + B^2 / (4(1 - |C|))$ (`counterexample_lemma2_ii_exponent`).
2. In `Bern_Con_quad.tex`, line 514, the first branch of $R(A, B, C)$ under
   $|C|(|B| + 4|A|) \le |A B|$ is printed as $|A| + |B| + |C|$ instead of $|A| + |B| - |C|$.
   For $(A, B, C) = (2, 4, -1/2)$, one has $A C < 0$, the first two branches of $Y$ do not apply
   (under either exponent), and $|C|(|B| + 4|A|) = 6 \le 8 = |A B|$, yet
   $Y(2, 4, -1/2) = 11/2 \ne 13/2 = |A| + |B| + |C|$ (`counterexample_lemma2_ii_sign_R`).
-/

public section

namespace Papers.arxiv_2604_10301

/-! ### Core Definitions, Attainment, and Symmetries -/

/-- The quadratic modulus extremal objective $|A + B z + C z^2| + 1 - |z|^2$ for real coefficients
$A, B, C$ and complex variable $z$. -/
noncomputable def choiKimSugawaObj (A B C : ℝ) (z : ℂ) : ℝ :=
  ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2

/-- Definitional unfolding of `choiKimSugawaObj` as a function of $z \in \mathbb{C}$. -/
theorem choiKimSugawaObj_def (A B C : ℝ) :
    choiKimSugawaObj A B C =
      fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem choiKimSugawaObj_apply (A B C : ℝ) (z : ℂ) :
    choiKimSugawaObj A B C z = ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 := by
  rfl

/-- The Choi–Kim–Sugawa extremal functional
$Y(A, B, C) = \sup_{|z| \le 1} (|A + B z + C z^2| + 1 - |z|^2)$ on the closed unit disk. -/
noncomputable def choiKimSugawaY (A B C : ℝ) : ℝ :=
  sSup (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1)

/-- Definitional unfolding of `choiKimSugawaY`. -/
theorem choiKimSugawaY_def (A B C : ℝ) :
    choiKimSugawaY A B C = sSup (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1) := by
  rfl

/-- The Choi–Kim–Sugawa auxiliary quantity $R(A, B, C)$ governing the unit-circle maximum in the
opposite-sign regime $A C < 0$. -/
noncomputable def choiKimSugawaR (A B C : ℝ) : ℝ :=
  if |C| * (|B| + 4 * |A|) ≤ |A * B| then
    |A| + |B| - |C|
  else if |A * B| ≤ |C| * (|B| - 4 * |A|) then
    -|A| + |B| + |C|
  else
    (|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))

/-- Definitional unfolding of `choiKimSugawaR`. -/
theorem choiKimSugawaR_def (A B C : ℝ) :
    choiKimSugawaR A B C =
      if |C| * (|B| + 4 * |A|) ≤ |A * B| then
        |A| + |B| - |C|
      else if |A * B| ≤ |C| * (|B| - 4 * |A|) then
        -|A| + |B| + |C|
      else
        (|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
  rfl

private lemma continuous_choiKimSugawaObj (A B C : ℝ) : Continuous (choiKimSugawaObj A B C) := by
  unfold choiKimSugawaObj
  fun_prop

/-- On the compact closed unit disk $\overline{\mathbb{D}}$, the supremum `choiKimSugawaY A B C`
is attained as a greatest element of the image of `choiKimSugawaObj A B C`. -/
theorem isGreatest_choiKimSugawaY (A B C : ℝ) :
    IsGreatest (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1)
      (choiKimSugawaY A B C) := by
  have hcomp : IsCompact (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image (continuous_choiKimSugawaObj A B C)
  have hne : (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1).Nonempty :=
    ⟨choiKimSugawaObj A B C 0,
      Set.mem_image_of_mem _ (Metric.mem_closedBall_self (by norm_num))⟩
  rw [choiKimSugawaY_def]
  exact ⟨hcomp.sSup_mem hne, fun y hy ↦ le_csSup hcomp.bddAbove hy⟩

/-- Every point $z$ in the closed unit disk gives a lower bound on `choiKimSugawaY A B C`. -/
theorem le_choiKimSugawaY {A B C : ℝ} {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    choiKimSugawaObj A B C z ≤ choiKimSugawaY A B C :=
  (isGreatest_choiKimSugawaY A B C).2 (Set.mem_image_of_mem _ hz)

/-- Upper-bound characterization of `choiKimSugawaY A B C` over the closed unit disk. -/
theorem choiKimSugawaY_le_iff {A B C M : ℝ} :
    choiKimSugawaY A B C ≤ M ↔
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, choiKimSugawaObj A B C z ≤ M := by
  constructor
  · intro hM z hz
    exact (le_choiKimSugawaY hz).trans hM
  · intro hM
    rcases (isGreatest_choiKimSugawaY A B C).1 with ⟨z, hz, hzy⟩
    exact hzy ▸ hM z hz

private lemma choiKimSugawaY_eq_of_bounds {A B C M : ℝ}
    (hub : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, choiKimSugawaObj A B C z ≤ M)
    (hlb : ∃ z ∈ Metric.closedBall (0 : ℂ) 1, M ≤ choiKimSugawaObj A B C z) :
    choiKimSugawaY A B C = M := by
  apply le_antisymm (choiKimSugawaY_le_iff.mpr hub)
  rcases hlb with ⟨z, hz, hMz⟩
  exact hMz.trans (le_choiKimSugawaY hz)

/-- Simultaneous negation of $(A, B, C)$ leaves `choiKimSugawaY` invariant. -/
theorem choiKimSugawaY_neg_all (A B C : ℝ) :
    choiKimSugawaY (-A) (-B) (-C) = choiKimSugawaY A B C := by
  have hfun : choiKimSugawaObj (-A) (-B) (-C) = choiKimSugawaObj A B C := by
    ext z
    simp only [choiKimSugawaObj_apply, Complex.ofReal_neg]
    have hneg :
        -(A : ℂ) + -(B : ℂ) * z + -(C : ℂ) * z ^ 2 =
          -((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2) := by ring
    rw [hneg, norm_neg]
  rw [choiKimSugawaY_def, choiKimSugawaY_def, hfun]

/-- Negating $B$ corresponds to the disk involution $z \mapsto -z$ and leaves `choiKimSugawaY`
invariant. -/
theorem choiKimSugawaY_neg_B (A B C : ℝ) :
    choiKimSugawaY A (-B) C = choiKimSugawaY A B C := by
  have hobj (z : ℂ) : choiKimSugawaObj A (-B) C z = choiKimSugawaObj A B C (-z) := by
    simp only [choiKimSugawaObj_apply, Complex.ofReal_neg, norm_neg]
    have harg :
        (A : ℂ) + -(B : ℂ) * z + (C : ℂ) * z ^ 2 =
          (A : ℂ) + (B : ℂ) * -z + (C : ℂ) * (-z) ^ 2 := by ring
    rw [harg]
  apply le_antisymm
  · rw [choiKimSugawaY_le_iff]
    intro z hz
    rw [hobj]
    apply le_choiKimSugawaY
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  · rw [choiKimSugawaY_le_iff]
    intro z hz
    have hmz : -z ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have h := le_choiKimSugawaY (A := A) (B := -B) (C := C) hmz
    simpa [hobj] using h

private lemma choiKimSugawaR_neg_all (A B C : ℝ) :
    choiKimSugawaR (-A) (-B) (-C) = choiKimSugawaR A B C := by
  simp [choiKimSugawaR_def, mul_neg, neg_mul]

private lemma choiKimSugawaR_neg_B (A B C : ℝ) :
    choiKimSugawaR A (-B) C = choiKimSugawaR A B C := by
  simp [choiKimSugawaR_def, mul_neg]

/-! ### Norm-Square Identity and Closed-Disk Witnesses -/

private lemma norm_quad_sq (A B C : ℝ) (z : ℂ) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ^ 2 =
      (A - C * ‖z‖ ^ 2) ^ 2 + B ^ 2 * ‖z‖ ^ 2 +
        2 * B * (A + C * ‖z‖ ^ 2) * z.re + 4 * A * C * z.re ^ 2 := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz]
  simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma choiKimSugawaObj_ofReal (A B C r : ℝ) :
    choiKimSugawaObj A B C (r : ℂ) = |A + B * r + C * r ^ 2| + 1 - r ^ 2 := by
  simp only [choiKimSugawaObj_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcast :
      (A : ℂ) + (B : ℂ) * (r : ℂ) + (C : ℂ) * (r : ℂ) ^ 2 =
        ((A + B * r + C * r ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

private lemma ofReal_mem_closedBall_unit {r : ℝ} (hr : |r| ≤ 1) :
    (r : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hr

private lemma unitCircle_witness {x : ℝ} (hx : x ^ 2 ≤ 1) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1, ‖z‖ = 1 ∧ z.re = x := by
  let y : ℝ := Real.sqrt (1 - x ^ 2)
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hy_nonneg : 0 ≤ 1 - x ^ 2 := by linarith
  have hnorm_sq : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : z.re = x := by simp [z]
    have him : z.im = y := by simp [z]
    rw [hre, him]
    calc
      x * x + y * y = x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2 := by ring
      _ = x ^ 2 + (1 - x ^ 2) := by rw [Real.sq_sqrt hy_nonneg]
      _ = 1 := by ring
  have hnorm : ‖z‖ = 1 := by
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith
  refine ⟨z, ?_, hnorm, by simp [z]⟩
  simp [Metric.mem_closedBall, dist_zero_right, hnorm]

/-! ### Part (i): Same-Sign Regime ($A C \ge 0$) -/

private lemma choiKimSugawaY_of_nonneg_all {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    choiKimSugawaY A B C =
      if 2 * (1 - C) ≤ B then A + B + C else 1 + A + B ^ 2 / (4 * (1 - C)) := by
  have htri (z : ℂ) :
      choiKimSugawaObj A B C z ≤ 1 + A + B * ‖z‖ - (1 - C) * ‖z‖ ^ 2 := by
    have h1 :
        ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ≤
          ‖(A : ℂ)‖ + ‖(B : ℂ) * z‖ + ‖(C : ℂ) * z ^ 2‖ := by
      have ha := norm_add_le ((A : ℂ) + (B : ℂ) * z) ((C : ℂ) * z ^ 2)
      have hb := norm_add_le (A : ℂ) ((B : ℂ) * z)
      linarith
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hA, abs_of_nonneg hB, abs_of_nonneg hC] at h1
    rw [choiKimSugawaObj_apply]
    linarith
  split_ifs with hBge
  · apply choiKimSugawaY_eq_of_bounds
    · intro z hz
      have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
      have hr1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hquad : 1 + A + B * ‖z‖ - (1 - C) * ‖z‖ ^ 2 ≤ A + B + C := by
        have hdiff :
            A + B + C - (1 + A + B * ‖z‖ - (1 - C) * ‖z‖ ^ 2) =
              (1 - ‖z‖) * (B - (1 - C) * (1 + ‖z‖)) := by ring
        have hpos : 0 ≤ (1 - ‖z‖) * (B - (1 - C) * (1 + ‖z‖)) := by
          apply mul_nonneg (by linarith)
          by_cases hC1 : 0 ≤ 1 - C
          · have hle : (1 - C) * (1 + ‖z‖) ≤ (1 - C) * 2 :=
              mul_le_mul_of_nonneg_left (by linarith) hC1
            linarith
          · have hle : (1 - C) * (1 + ‖z‖) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
            linarith
        linarith
      exact (htri z).trans hquad
    · refine ⟨1, by simp [Metric.mem_closedBall], ?_⟩
      have hval := choiKimSugawaObj_ofReal A B C 1
      simp only [Complex.ofReal_one, mul_one, one_pow] at hval
      rw [hval, abs_of_nonneg (by linarith)]
      ring_nf
      exact le_rfl
  · push Not at hBge
    have h1C : 0 < 1 - C := by linarith
    apply choiKimSugawaY_eq_of_bounds
    · intro z hz
      have hquad :
          1 + A + B * ‖z‖ - (1 - C) * ‖z‖ ^ 2 ≤ 1 + A + B ^ 2 / (4 * (1 - C)) := by
        have hdiff :
            1 + A + B ^ 2 / (4 * (1 - C)) - (1 + A + B * ‖z‖ - (1 - C) * ‖z‖ ^ 2) =
              (1 - C) * (‖z‖ - B / (2 * (1 - C))) ^ 2 := by
          field_simp [h1C.ne']
          ring
        have hsq : 0 ≤ (1 - C) * (‖z‖ - B / (2 * (1 - C))) ^ 2 := by positivity
        linarith
      exact (htri z).trans hquad
    · let r0 : ℝ := B / (2 * (1 - C))
      have hr0_nonneg : 0 ≤ r0 := by positivity
      have hr0_le : r0 ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      refine ⟨(r0 : ℂ), ofReal_mem_closedBall_unit (by rw [abs_of_nonneg hr0_nonneg]; exact hr0_le),
        ?_⟩
      rw [choiKimSugawaObj_ofReal, abs_of_nonneg (by positivity)]
      have heq : A + B * r0 + C * r0 ^ 2 + 1 - r0 ^ 2 = 1 + A + B ^ 2 / (4 * (1 - C)) := by
        dsimp [r0]
        field_simp [h1C.ne']
        ring
      exact heq.ge

/-- Evaluation of `choiKimSugawaY A B C` across the same-sign regime $A C \ge 0$. -/
theorem choiKimSugawaY_of_mul_nonneg {A B C : ℝ} (hAC : 0 ≤ A * C) :
    choiKimSugawaY A B C =
      if 2 * (1 - |C|) ≤ |B| then |A| + |B| + |C| else 1 + |A| + B ^ 2 / (4 * (1 - |C|)) := by
  have hwlog_B (A' C' : ℝ) (hA' : 0 ≤ A') (hC' : 0 ≤ C') (B' : ℝ) :
      choiKimSugawaY A' B' C' =
        if 2 * (1 - |C'|) ≤ |B'| then |A'| + |B'| + |C'|
        else 1 + |A'| + B' ^ 2 / (4 * (1 - |C'|)) := by
    rcases le_total 0 B' with hB' | hB'
    · rw [choiKimSugawaY_of_nonneg_all hA' hB' hC', abs_of_nonneg hA', abs_of_nonneg hB',
        abs_of_nonneg hC']
    · have hBneg : 0 ≤ -B' := neg_nonneg.mpr hB'
      rw [← choiKimSugawaY_neg_B, choiKimSugawaY_of_nonneg_all hA' hBneg hC',
        abs_of_nonneg hA', abs_of_nonpos hB', abs_of_nonneg hC']
      ring_nf
  rcases mul_nonneg_iff.mp hAC with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · exact hwlog_B A C hA hC B
  · rw [← choiKimSugawaY_neg_all]
    have h := hwlog_B (-A) (-C) (neg_nonneg.mpr hA) (neg_nonneg.mpr hC) (-B)
    simpa [abs_neg] using h

/-- Evaluation of `choiKimSugawaY A B C` when $A C \ge 0$ and $|B| \ge 2(1 - |C|)$. -/
theorem choiKimSugawaY_of_mul_nonneg_of_ge {A B C : ℝ}
    (hAC : 0 ≤ A * C) (hB : 2 * (1 - |C|) ≤ |B|) :
    choiKimSugawaY A B C = |A| + |B| + |C| := by
  rw [choiKimSugawaY_of_mul_nonneg hAC]
  split_ifs
  rfl

/-- Evaluation of `choiKimSugawaY A B C` when $A C \ge 0$ and $|B| < 2(1 - |C|)$. -/
theorem choiKimSugawaY_of_mul_nonneg_of_lt {A B C : ℝ}
    (hAC : 0 ≤ A * C) (hB : |B| < 2 * (1 - |C|)) :
    choiKimSugawaY A B C = 1 + |A| + B ^ 2 / (4 * (1 - |C|)) := by
  rw [choiKimSugawaY_of_mul_nonneg hAC]
  split_ifs with h
  · linarith
  · rfl

/-! ### Part (ii): Opposite-Sign Regime ($A C < 0$) -/

private lemma norm_quad_le_vertex {A B c : ℝ} (hA : 0 < A) (hc : 0 < c) (z : ℂ) :
    ‖(A : ℂ) + (B : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ≤
      Real.sqrt (1 + B ^ 2 / (4 * A * c)) * (A + c * ‖z‖ ^ 2) := by
  let K : ℝ := Real.sqrt (1 + B ^ 2 / (4 * A * c))
  have hK_sq : K ^ 2 = 1 + B ^ 2 / (4 * A * c) := Real.sq_sqrt (by positivity)
  have hrhs_nonneg : 0 ≤ K * (A + c * ‖z‖ ^ 2) := by positivity
  have hsq :
      ‖(A : ℂ) + (B : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 ≤
        (K * (A + c * ‖z‖ ^ 2)) ^ 2 := by
    rw [norm_quad_sq]
    have hdiff :
        (K * (A + c * ‖z‖ ^ 2)) ^ 2 -
            ((A - -c * ‖z‖ ^ 2) ^ 2 + B ^ 2 * ‖z‖ ^ 2 +
              2 * B * (A + -c * ‖z‖ ^ 2) * z.re + 4 * A * -c * z.re ^ 2) =
          4 * A * c * (z.re - B * (A - c * ‖z‖ ^ 2) / (4 * A * c)) ^ 2 := by
      rw [mul_pow, hK_sq]
      field_simp [hA.ne', hc.ne']
      ring
    have hpos : 0 ≤ 4 * A * c * (z.re - B * (A - c * ‖z‖ ^ 2) / (4 * A * c)) ^ 2 := by positivity
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero hrhs_nonneg hsq

private lemma norm_quad_le_right {A B c : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c) (z : ℂ)
    (hxv : 4 * A * c * ‖z‖ ≤ B * (A - c * ‖z‖ ^ 2)) :
    ‖(A : ℂ) + (B : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ≤ A + B * ‖z‖ - c * ‖z‖ ^ 2 := by
  have hr : 0 ≤ ‖z‖ := norm_nonneg z
  have hx_le : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hx_ge : -‖z‖ ≤ z.re := by
    have habs := Complex.abs_re_le_norm z
    linarith [abs_le.mp habs]
  have hrhs_nonneg : 0 ≤ A + B * ‖z‖ - c * ‖z‖ ^ 2 := by
    have h4Ac : 0 < 4 * A * c := by positivity
    have h4Acr : 0 ≤ 4 * A * c * ‖z‖ := by positivity
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · have hr0 : ‖z‖ = 0 := by nlinarith
      rw [hr0]
      linarith
    · have hAc : 0 ≤ A - c * ‖z‖ ^ 2 := by nlinarith
      have hBr : 0 ≤ B * ‖z‖ := by positivity
      linarith
  have hsq :
      ‖(A : ℂ) + (B : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 ≤
        (A + B * ‖z‖ - c * ‖z‖ ^ 2) ^ 2 := by
    rw [norm_quad_sq]
    have hdiff :
        (A + B * ‖z‖ - c * ‖z‖ ^ 2) ^ 2 -
            ((A - -c * ‖z‖ ^ 2) ^ 2 + B ^ 2 * ‖z‖ ^ 2 +
              2 * B * (A + -c * ‖z‖ ^ 2) * z.re + 4 * A * -c * z.re ^ 2) =
          (‖z‖ - z.re) * (2 * (B * (A - c * ‖z‖ ^ 2) - 4 * A * c * ‖z‖) +
            4 * A * c * (‖z‖ - z.re)) := by
      ring
    have hpos :
        0 ≤ (‖z‖ - z.re) * (2 * (B * (A - c * ‖z‖ ^ 2) - 4 * A * c * ‖z‖) +
          4 * A * c * (‖z‖ - z.re)) := by
      apply mul_nonneg (by linarith)
      have h1 : 0 ≤ 4 * A * c * (‖z‖ - z.re) := mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero hrhs_nonneg hsq

private lemma norm_quad_le_left {A B c : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c) (z : ℂ)
    (hxv : B * (A - c * ‖z‖ ^ 2) < -4 * A * c * ‖z‖) :
    ‖(A : ℂ) + (B : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ≤ -A + B * ‖z‖ + c * ‖z‖ ^ 2 := by
  have hr : 0 ≤ ‖z‖ := norm_nonneg z
  have hx_ge : -‖z‖ ≤ z.re := by
    have habs := Complex.abs_re_le_norm z
    linarith [abs_le.mp habs]
  have hrhs_nonneg : 0 ≤ -A + B * ‖z‖ + c * ‖z‖ ^ 2 := by
    have h4Acr : 0 ≤ 4 * A * c * ‖z‖ := by positivity
    have hBneg : B * (A - c * ‖z‖ ^ 2) < 0 := by linarith
    have hBpos : 0 < B := by
      rcases eq_or_lt_of_le hB with rfl | hpos
      · simp at hBneg
      · exact hpos
    have hcA : 0 < c * ‖z‖ ^ 2 - A := by nlinarith
    have hBr : 0 ≤ B * ‖z‖ := by positivity
    linarith
  have hsq :
      ‖(A : ℂ) + (B : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 ≤
        (-A + B * ‖z‖ + c * ‖z‖ ^ 2) ^ 2 := by
    rw [norm_quad_sq]
    have hdiff :
        (-A + B * ‖z‖ + c * ‖z‖ ^ 2) ^ 2 -
            ((A - -c * ‖z‖ ^ 2) ^ 2 + B ^ 2 * ‖z‖ ^ 2 +
              2 * B * (A + -c * ‖z‖ ^ 2) * z.re + 4 * A * -c * z.re ^ 2) =
          (z.re + ‖z‖) * (2 * (-4 * A * c * ‖z‖ - B * (A - c * ‖z‖ ^ 2)) +
            4 * A * c * (z.re + ‖z‖)) := by
      ring
    have hpos :
        0 ≤ (z.re + ‖z‖) * (2 * (-4 * A * c * ‖z‖ - B * (A - c * ‖z‖ ^ 2)) +
          4 * A * c * (z.re + ‖z‖)) := by
      apply mul_nonneg (by linarith)
      have h1 : 0 ≤ 4 * A * c * (z.re + ‖z‖) := mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero hrhs_nonneg hsq

private lemma kc_sq_sub_one {A B c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    (Real.sqrt (1 + B ^ 2 / (4 * A * c)) * c) ^ 2 - 1 =
      c / (4 * A) * (B ^ 2 - 4 * A * (1 - c ^ 2) / c) := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hA.ne', hc.ne']
  ring

private lemma b_sq_eq_four_mul_k_sq {A B c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    B ^ 2 = 4 * A * c * (Real.sqrt (1 + B ^ 2 / (4 * A * c)) ^ 2 - 1) := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hA.ne', hc.ne']
  ring

private lemma one_le_k_mul_c {A B c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hT : 4 * A * (1 - c ^ 2) / c ≤ B ^ 2) :
    1 ≤ Real.sqrt (1 + B ^ 2 / (4 * A * c)) * c := by
  have hsq := kc_sq_sub_one (B := B) hA hc
  have hge : 0 ≤ c / (4 * A) * (B ^ 2 - 4 * A * (1 - c ^ 2) / c) :=
    mul_nonneg (by positivity) (by linarith)
  have hK_pos : 0 < Real.sqrt (1 + B ^ 2 / (4 * A * c)) := Real.sqrt_pos.mpr (by positivity)
  have hKc_pos : 0 < Real.sqrt (1 + B ^ 2 / (4 * A * c)) * c := by positivity
  nlinarith

private lemma b_mul_norm_le_of_xv_ge {A B c : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c) (z : ℂ)
    (hxv : -4 * A * c * ‖z‖ ≤ B * (A - c * ‖z‖ ^ 2)) :
    B * ‖z‖ ≤ 2 * A * (Real.sqrt (1 + B ^ 2 / (4 * A * c)) + 1) := by
  let K : ℝ := Real.sqrt (1 + B ^ 2 / (4 * A * c))
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hB2 : B ^ 2 = 4 * A * c * (K ^ 2 - 1) := b_sq_eq_four_mul_k_sq hA hc
  have hstep1 : (B * c * ‖z‖ - 2 * A * c) ^ 2 ≤ (2 * A * c * K) ^ 2 := by
    have h1 : B ^ 2 * c ^ 2 * ‖z‖ ^ 2 - 4 * A * B * c ^ 2 * ‖z‖ ≤ B ^ 2 * A * c := by
      have hmul : 0 ≤ B * c := by positivity
      nlinarith
    calc
      (B * c * ‖z‖ - 2 * A * c) ^ 2
          = B ^ 2 * c ^ 2 * ‖z‖ ^ 2 - 4 * A * B * c ^ 2 * ‖z‖ + 4 * A ^ 2 * c ^ 2 := by ring
      _ ≤ B ^ 2 * A * c + 4 * A ^ 2 * c ^ 2 := by linarith
      _ = (2 * A * c * K) ^ 2 := by rw [hB2]; ring
  have h2AcK : 0 < 2 * A * c * K := by positivity
  have hle : B * c * ‖z‖ - 2 * A * c ≤ 2 * A * c * K := by nlinarith
  have hcle : c * (B * ‖z‖) ≤ c * (2 * A * (K + 1)) := by linarith
  exact le_of_mul_le_mul_left hcle hc

private lemma choiKimSugawaY_mul_neg_branch1 {A B c : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hT : 4 * A * (1 - c ^ 2) / c ≤ B ^ 2) (hBlt : B < 2 * (1 - c)) :
    choiKimSugawaY A B (-c) = 1 - A + B ^ 2 / (4 * (1 - c)) := by
  have h1c : 0 < 1 - c := by linarith
  let K : ℝ := Real.sqrt (1 + B ^ 2 / (4 * A * c))
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hB2 : B ^ 2 = 4 * A * c * (K ^ 2 - 1) := b_sq_eq_four_mul_k_sq hA hc
  have hKc : 1 ≤ K * c := one_le_k_mul_c hA hc hT
  apply choiKimSugawaY_eq_of_bounds
  · intro z hz
    by_cases hxv : B * (A - c * ‖z‖ ^ 2) < -4 * A * c * ‖z‖
    · have hn := norm_quad_le_left hA hB hc z hxv
      have hquad :
          1 - A + B * ‖z‖ - (1 - c) * ‖z‖ ^ 2 ≤ 1 - A + B ^ 2 / (4 * (1 - c)) := by
        have hdiff :
            1 - A + B ^ 2 / (4 * (1 - c)) - (1 - A + B * ‖z‖ - (1 - c) * ‖z‖ ^ 2) =
              (1 - c) * (‖z‖ - B / (2 * (1 - c))) ^ 2 := by
          field_simp [h1c.ne']
          ring
        have hsq : 0 ≤ (1 - c) * (‖z‖ - B / (2 * (1 - c))) ^ 2 := by positivity
        linarith
      rw [choiKimSugawaObj_apply]
      linarith
    · push Not at hxv
      have hn := norm_quad_le_vertex (B := B) hA hc z
      have hstep2 : B * ‖z‖ ≤ 2 * A * (K + 1) := b_mul_norm_le_of_xv_ge hA hB hc z hxv
      have hstep3 : (1 - c) * ‖z‖ ^ 2 ≤ A * (K + 1) := by
        have hsq_r : B ^ 2 * ‖z‖ ^ 2 ≤ (2 * A * (K + 1)) ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hstep2 2
        rw [hB2] at hsq_r
        have hcK : c * (K - 1) * ‖z‖ ^ 2 ≤ A * (K + 1) := by
          have h4AK : 0 < 4 * A * (K + 1) := by positivity
          have hmul :
              4 * A * (K + 1) * (c * (K - 1) * ‖z‖ ^ 2) ≤
                4 * A * (K + 1) * (A * (K + 1)) := by linarith
          exact le_of_mul_le_mul_left hmul h4AK
        have h1c_le : (1 - c) * ‖z‖ ^ 2 ≤ c * (K - 1) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        exact h1c_le.trans hcK
      have hf0 :
          1 + K * A + (K * c - 1) * ‖z‖ ^ 2 ≤ 1 - A + B ^ 2 / (4 * (1 - c)) := by
        have hid :
            B ^ 2 / (4 * (1 - c)) - (K + 1) * A = A * (K + 1) * (K * c - 1) / (1 - c) := by
          rw [hB2]
          field_simp [h1c.ne']
          ring
        have hmul :
            (K * c - 1) * ‖z‖ ^ 2 ≤ A * (K + 1) * (K * c - 1) / (1 - c) := by
          rw [le_div_iff₀ h1c]
          have h0 : 0 ≤ K * c - 1 := by linarith
          nlinarith
        linarith
      rw [choiKimSugawaObj_apply]
      linarith
  · let r0 : ℝ := B / (2 * (1 - c))
    have hr0_nonneg : 0 ≤ r0 := by positivity
    have hr0_le : r0 ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    refine ⟨((-r0 : ℝ) : ℂ),
      ofReal_mem_closedBall_unit (by rw [abs_neg, abs_of_nonneg hr0_nonneg]; exact hr0_le), ?_⟩
    rw [choiKimSugawaObj_ofReal]
    have hsign : A + B * -r0 + -c * (-r0) ^ 2 ≤ 0 := by
      have hmul :
          4 * (1 - c) ^ 2 * (-A + B * r0 + c * r0 ^ 2) =
            B ^ 2 * (2 - c) - 4 * A * (1 - c) ^ 2 := by
        dsimp [r0]
        field_simp [h1c.ne']
        ring
      have hge : 0 ≤ B ^ 2 * (2 - c) - 4 * A * (1 - c) ^ 2 := by
        have hT' : 4 * A * (1 - c ^ 2) ≤ B ^ 2 * c := (div_le_iff₀ hc).mp hT
        have h2c : 0 < 2 - c := by linarith
        have hid :
            c * (B ^ 2 * (2 - c) - 4 * A * (1 - c) ^ 2) =
              (2 - c) * (B ^ 2 * c - 4 * A * (1 - c ^ 2)) + 8 * A * (1 - c) := by ring
        have hpos_rhs :
            0 ≤ (2 - c) * (B ^ 2 * c - 4 * A * (1 - c ^ 2)) + 8 * A * (1 - c) := by nlinarith
        have hpos_lhs : 0 ≤ c * (B ^ 2 * (2 - c) - 4 * A * (1 - c) ^ 2) := by linarith
        exact nonneg_of_mul_nonneg_right hpos_lhs hc
      have hpos4 : 0 < 4 * (1 - c) ^ 2 := by positivity
      have hval_nonneg : 0 ≤ -A + B * r0 + c * r0 ^ 2 := by nlinarith
      linarith
    rw [abs_of_nonpos hsign]
    have heq : -(A + B * -r0 + -c * (-r0) ^ 2) + 1 - (-r0) ^ 2 =
        1 - A + B ^ 2 / (4 * (1 - c)) := by
      dsimp [r0]
      field_simp [h1c.ne']
      ring
    exact heq.ge

private lemma choiKimSugawaY_mul_neg_branch2 {A B c : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hmin : B ^ 2 < min (4 * (1 + c) ^ 2) (4 * A * (1 - c ^ 2) / c)) :
    choiKimSugawaY A B (-c) = 1 + A + B ^ 2 / (4 * (1 + c)) := by
  have hB_lt : B ^ 2 < 4 * (1 + c) ^ 2 := (lt_min_iff.mp hmin).1
  have hT_lt : B ^ 2 < 4 * A * (1 - c ^ 2) / c := (lt_min_iff.mp hmin).2
  have h1c : 0 < 1 + c := by positivity
  let K : ℝ := Real.sqrt (1 + B ^ 2 / (4 * A * c))
  have hK_ge1 : 1 ≤ K := Real.le_sqrt_of_sq_le (by
    have : 0 ≤ B ^ 2 / (4 * A * c) := by positivity
    linarith)
  have hB2 : B ^ 2 = 4 * A * c * (K ^ 2 - 1) := b_sq_eq_four_mul_k_sq hA hc
  have hKc : K * c < 1 := by
    have hsq := kc_sq_sub_one (B := B) hA hc
    have hlt : c / (4 * A) * (B ^ 2 - 4 * A * (1 - c ^ 2) / c) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    nlinarith
  apply choiKimSugawaY_eq_of_bounds
  · intro z hz
    by_cases hxv : 4 * A * c * ‖z‖ ≤ B * (A - c * ‖z‖ ^ 2)
    · have hn := norm_quad_le_right hA hB hc z hxv
      have hquad :
          1 + A + B * ‖z‖ - (1 + c) * ‖z‖ ^ 2 ≤ 1 + A + B ^ 2 / (4 * (1 + c)) := by
        have hdiff :
            1 + A + B ^ 2 / (4 * (1 + c)) - (1 + A + B * ‖z‖ - (1 + c) * ‖z‖ ^ 2) =
              (1 + c) * (‖z‖ - B / (2 * (1 + c))) ^ 2 := by
          field_simp [h1c.ne']
          ring
        have hsq : 0 ≤ (1 + c) * (‖z‖ - B / (2 * (1 + c))) ^ 2 := by positivity
        linarith
      rw [choiKimSugawaObj_apply]
      linarith
    · push Not at hxv
      have hn := norm_quad_le_vertex (B := B) hA hc z
      have hstep1 : (2 * A * c * K) ^ 2 ≤ (B * c * ‖z‖ + 2 * A * c) ^ 2 := by
        have h1 : B ^ 2 * A * c - B ^ 2 * c ^ 2 * ‖z‖ ^ 2 ≤ 4 * A * B * c ^ 2 * ‖z‖ := by
          have hmul : 0 ≤ B * c := by positivity
          nlinarith
        calc
          (2 * A * c * K) ^ 2 = B ^ 2 * A * c + 4 * A ^ 2 * c ^ 2 := by rw [hB2]; ring
          _ ≤ B ^ 2 * c ^ 2 * ‖z‖ ^ 2 + 4 * A * B * c ^ 2 * ‖z‖ + 4 * A ^ 2 * c ^ 2 := by linarith
          _ = (B * c * ‖z‖ + 2 * A * c) ^ 2 := by ring
      have hstep2 : 2 * A * (K - 1) ≤ B * ‖z‖ := by
        have hpos : 0 < B * c * ‖z‖ + 2 * A * c := by positivity
        have hge : 2 * A * c * K ≤ B * c * ‖z‖ + 2 * A * c := by nlinarith
        have hcge : c * (2 * A * (K - 1)) ≤ c * (B * ‖z‖) := by linarith
        exact le_of_mul_le_mul_left hcge hc
      have hstep3 : A * (K - 1) ≤ (1 + c) * ‖z‖ ^ 2 := by
        rcases eq_or_lt_of_le hK_ge1 with hK1 | hK1
        · rw [← hK1, sub_self, mul_zero]
          positivity
        · have hsq_r : (2 * A * (K - 1)) ^ 2 ≤ B ^ 2 * ‖z‖ ^ 2 := by
            have h0 : 0 ≤ 2 * A * (K - 1) := by positivity
            simpa [mul_pow] using pow_le_pow_left₀ h0 hstep2 2
          rw [hB2] at hsq_r
          have hcK : A * (K - 1) ≤ c * (K + 1) * ‖z‖ ^ 2 := by
            have h4AK : 0 < 4 * A * (K - 1) := by positivity
            have hmul :
                4 * A * (K - 1) * (A * (K - 1)) ≤
                  4 * A * (K - 1) * (c * (K + 1) * ‖z‖ ^ 2) := by linarith
            exact le_of_mul_le_mul_left hmul h4AK
          have hle1c : c * (K + 1) * ‖z‖ ^ 2 ≤ (1 + c) * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          exact hcK.trans hle1c
      have hf0 :
          1 + K * A + (K * c - 1) * ‖z‖ ^ 2 ≤ 1 + A + B ^ 2 / (4 * (1 + c)) := by
        have hid :
            (K - 1) * A - B ^ 2 / (4 * (1 + c)) = A * (K - 1) * (1 - K * c) / (1 + c) := by
          rw [hB2]
          field_simp [h1c.ne']
          ring
        have hdiv :
            A * (K - 1) * (1 - K * c) / (1 + c) ≤ (1 - K * c) * ‖z‖ ^ 2 := by
          rw [div_le_iff₀ h1c]
          have h0 : 0 ≤ 1 - K * c := by linarith
          nlinarith
        linarith
      rw [choiKimSugawaObj_apply]
      linarith
  · let r0 : ℝ := B / (2 * (1 + c))
    have hr0_nonneg : 0 ≤ r0 := by positivity
    have hB_lt2 : B < 2 * (1 + c) := by nlinarith
    have hr0_le : r0 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hB_lt2.le
    refine ⟨(r0 : ℂ), ofReal_mem_closedBall_unit (by rw [abs_of_nonneg hr0_nonneg]; exact hr0_le),
      ?_⟩
    rw [choiKimSugawaObj_ofReal]
    have hsign : 0 ≤ A + B * r0 + -c * r0 ^ 2 := by
      have hmul :
          4 * (1 + c) ^ 2 * (A + B * r0 + -c * r0 ^ 2) =
            4 * A * (1 + c) ^ 2 + B ^ 2 * (2 + c) := by
        dsimp [r0]
        field_simp [h1c.ne']
        ring
      have hpos_rhs : 0 ≤ 4 * A * (1 + c) ^ 2 + B ^ 2 * (2 + c) := by positivity
      have hpos4 : 0 < 4 * (1 + c) ^ 2 := by positivity
      nlinarith
    rw [abs_of_nonneg hsign]
    have heq : A + B * r0 + -c * r0 ^ 2 + 1 - r0 ^ 2 = 1 + A + B ^ 2 / (4 * (1 + c)) := by
      dsimp [r0]
      field_simp [h1c.ne']
      ring
    exact heq.ge

private lemma choiKimSugawaY_mul_neg_branch3a {A B c : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hnot2 : ¬(B ^ 2 < min (4 * (1 + c) ^ 2) (4 * A * (1 - c ^ 2) / c)))
    (h3a : c * (B + 4 * A) ≤ A * B) :
    choiKimSugawaY A B (-c) = A + B - c := by
  have hAc_pos : 0 < A - c := by
    have h4Ac : 0 < 4 * A * c := by positivity
    have h1 : 4 * A * c ≤ (A - c) * B := by linarith
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · linarith
    · nlinarith
  have hB_ge : 2 * (1 + c) ≤ B := by
    by_contra hlt
    push Not at hlt
    have hstep1 : 4 * A * c < 2 * (1 + c) * (A - c) := by nlinarith
    have hstep2 : c * (1 + c) < A * (1 - c) := by linarith
    have hT_gt : 4 * (1 + c) ^ 2 < 4 * A * (1 - c ^ 2) / c := by
      rw [lt_div_iff₀ hc]
      have h1c : 0 < 1 + c := by positivity
      nlinarith
    have hB2_lt : B ^ 2 < 4 * (1 + c) ^ 2 := by nlinarith
    exact hnot2 (lt_min hB2_lt (hB2_lt.trans hT_gt))
  apply choiKimSugawaY_eq_of_bounds
  · intro z hz
    have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hr1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hxv : 4 * A * c * ‖z‖ ≤ B * (A - c * ‖z‖ ^ 2) := by
      have hr2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith
      have h1 : B * (A - c) ≤ B * (A - c * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hB
      have h2 : 4 * A * c * ‖z‖ ≤ 4 * A * c := mul_le_of_le_one_right (by positivity) hr1
      linarith
    have hn := norm_quad_le_right hA hB hc z hxv
    have hquad : 1 + A + B * ‖z‖ - (1 + c) * ‖z‖ ^ 2 ≤ A + B - c := by
      have hdiff :
          A + B - c - (1 + A + B * ‖z‖ - (1 + c) * ‖z‖ ^ 2) =
            (1 - ‖z‖) * (B - (1 + c) * (1 + ‖z‖)) := by ring
      have hpos : 0 ≤ (1 - ‖z‖) * (B - (1 + c) * (1 + ‖z‖)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    rw [choiKimSugawaObj_apply]
    linarith
  · refine ⟨1, by simp [Metric.mem_closedBall], ?_⟩
    have hval := choiKimSugawaObj_ofReal A B (-c) 1
    simp only [Complex.ofReal_one, mul_one, one_pow] at hval
    rw [hval, abs_of_nonneg (by linarith)]
    linarith

private lemma choiKimSugawaY_mul_neg_branch3b {A B c : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hnot1 : ¬(4 * A * (1 - c ^ 2) / c ≤ B ^ 2 ∧ B < 2 * (1 - c)))
    (hnot2 : ¬(B ^ 2 < min (4 * (1 + c) ^ 2) (4 * A * (1 - c ^ 2) / c)))
    (h3b : A * B ≤ c * (B - 4 * A)) :
    choiKimSugawaY A B (-c) = -A + B + c := by
  have hBpos : 0 < B := by
    have h4Ac : 0 < 4 * A * c := by positivity
    rcases eq_or_lt_of_le hB with rfl | hpos
    · linarith
    · exact hpos
  have hcA_pos : 0 < c - A := by
    have h1 : 4 * A * c ≤ (c - A) * B := by linarith
    have h4Ac : 0 < 4 * A * c := by positivity
    nlinarith
  have hT_le : 4 * A * (1 - c ^ 2) / c ≤ B ^ 2 := by
    by_cases hc1 : 1 ≤ c
    · have hc2 : 1 - c ^ 2 ≤ 0 := by nlinarith
      have hnum : 4 * A * (1 - c ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hc2
      exact (div_nonpos_of_nonpos_of_nonneg hnum hc.le).trans (sq_nonneg B)
    · push Not at hc1
      have hT_lt4 : 4 * A * (1 - c ^ 2) / c < 4 * (1 + c) ^ 2 := by
        rw [div_lt_iff₀ hc]
        have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
        nlinarith
      by_contra hlt
      push Not at hlt
      exact hnot2 (lt_min (hlt.trans hT_lt4) hlt)
  have hB_ge : 2 * (1 - c) ≤ B := by
    by_contra hlt
    push Not at hlt
    exact hnot1 ⟨hT_le, hlt⟩
  let K : ℝ := Real.sqrt (1 + B ^ 2 / (4 * A * c))
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK_sq : K ^ 2 = 1 + B ^ 2 / (4 * A * c) := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = 4 * A * c * (K ^ 2 - 1) := b_sq_eq_four_mul_k_sq hA hc
  have hKc : 1 ≤ K * c := one_le_k_mul_c hA hc hT_le
  have hfminus_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      1 - A + B * t - (1 - c) * t ^ 2 ≤ -A + B + c := by
    have hdiff :
        -A + B + c - (1 - A + B * t - (1 - c) * t ^ 2) =
          (1 - t) * (B - (1 - c) * (1 + t)) := by ring
    have hpos : 0 ≤ (1 - t) * (B - (1 - c) * (1 + t)) := by
      apply mul_nonneg (by linarith)
      by_cases hc1 : 0 ≤ 1 - c
      · have hle : (1 - c) * (1 + t) ≤ (1 - c) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) hc1
        linarith
      · have hle : (1 - c) * (1 + t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
    linarith
  apply choiKimSugawaY_eq_of_bounds
  · intro z hz
    have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hr1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    by_cases hxv : B * (A - c * ‖z‖ ^ 2) < -4 * A * c * ‖z‖
    · have hn := norm_quad_le_left hA hB hc z hxv
      have hquad := hfminus_le ‖z‖ hr0 hr1
      rw [choiKimSugawaObj_apply]
      linarith
    · push Not at hxv
      have hn := norm_quad_le_vertex (B := B) hA hc z
      let r2 : ℝ := 2 * A * (K + 1) / B
      have hr2_nonneg : 0 ≤ r2 := by positivity
      have hr2_le1 : r2 ≤ 1 := by
        have hB2A_pos : 0 < B - 2 * A := by
          have h1 : c * (B - 2 * A) = (B * (c - A) - 4 * A * c) + A * B + 2 * A * c := by ring
          have hAB : 0 < A * B := by positivity
          have h2Ac : 0 < 2 * A * c := by positivity
          have hdiff_ge : 0 ≤ B * (c - A) - 4 * A * c := by linarith
          have h2 : 0 < c * (B - 2 * A) := by linarith
          exact pos_of_mul_pos_right h2 hc.le
        have hsq_cmp : (2 * A * K) ^ 2 ≤ (B - 2 * A) ^ 2 := by
          have hid :
              (B - 2 * A) ^ 2 - (2 * A * K) ^ 2 = B / c * (B * (c - A) - 4 * A * c) := by
            rw [mul_pow, hK_sq]
            field_simp [hA.ne', hc.ne']
            ring
          have hge : 0 ≤ B / c * (B * (c - A) - 4 * A * c) :=
            mul_nonneg (by positivity) (by linarith)
          linarith
        have h2AK_le : 2 * A * K ≤ B - 2 * A := by nlinarith
        dsimp [r2]
        rw [div_le_one hBpos]
        linarith
      have hr_le_r2 : ‖z‖ ≤ r2 := by
        have hBr : B * ‖z‖ ≤ 2 * A * (K + 1) := b_mul_norm_le_of_xv_ge hA hB hc z hxv
        dsimp [r2]
        rwa [le_div_iff₀ hBpos, mul_comm]
      have hf0_mono :
          1 + K * A + (K * c - 1) * ‖z‖ ^ 2 ≤ 1 + K * A + (K * c - 1) * r2 ^ 2 := by
        have hr2_sq : ‖z‖ ^ 2 ≤ r2 ^ 2 := pow_le_pow_left₀ hr0 hr_le_r2 2
        have hKc0 : 0 ≤ K * c - 1 := by linarith
        nlinarith
      have hf0_eq_fminus :
          1 + K * A + (K * c - 1) * r2 ^ 2 = 1 - A + B * r2 - (1 - c) * r2 ^ 2 := by
        have hBr2 : B * r2 = 2 * A * (K + 1) := mul_div_cancel₀ _ hBpos.ne'
        have hcr2 : (K - 1) * c * r2 ^ 2 = A * (K + 1) := by
          have hsq : B ^ 2 * r2 ^ 2 = 4 * A ^ 2 * (K + 1) ^ 2 := by
            calc
              B ^ 2 * r2 ^ 2 = (B * r2) ^ 2 := by ring
              _ = (2 * A * (K + 1)) ^ 2 := by rw [hBr2]
              _ = 4 * A ^ 2 * (K + 1) ^ 2 := by ring
          rw [hB2] at hsq
          have h4AK : 0 < 4 * A * (K + 1) := by positivity
          have hmul :
              4 * A * (K + 1) * ((K - 1) * c * r2 ^ 2) =
                4 * A * (K + 1) * (A * (K + 1)) := by linarith
          exact mul_left_cancel₀ h4AK.ne' hmul
        linarith
      have hquad := hfminus_le r2 hr2_nonneg hr2_le1
      rw [choiKimSugawaObj_apply]
      linarith
  · refine ⟨-1, by simp [Metric.mem_closedBall], ?_⟩
    have hcast : ((-1 : ℝ) : ℂ) = -1 := by norm_num
    rw [← hcast, choiKimSugawaObj_ofReal]
    have hsign : A + B * -1 + -c * (-1) ^ 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hsign]
    linarith

private lemma choiKimSugawaY_mul_neg_branch3c {A B c : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hnot2 : ¬(B ^ 2 < min (4 * (1 + c) ^ 2) (4 * A * (1 - c ^ 2) / c)))
    (hnot3a : ¬(c * (B + 4 * A) ≤ A * B))
    (hnot3b : ¬(A * B ≤ c * (B - 4 * A))) :
    choiKimSugawaY A B (-c) = (A + c) * Real.sqrt (1 + B ^ 2 / (4 * A * c)) := by
  push Not at hnot3a hnot3b
  have hT_le : 4 * A * (1 - c ^ 2) / c ≤ B ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hB2_ge : 4 * (1 + c) ^ 2 ≤ B ^ 2 := by
      by_contra hlt4
      push Not at hlt4
      exact hnot2 (lt_min hlt4 hlt)
    have hB_ge : 2 * (1 + c) ≤ B := by
      have h1c : 0 < 2 * (1 + c) := by positivity
      nlinarith
    have hstep1 : c * (1 + c) < A * (1 - c) := by
      have hdiv : 4 * (1 + c) ^ 2 < 4 * A * (1 - c ^ 2) / c := hB2_ge.trans_lt hlt
      rw [lt_div_iff₀ hc] at hdiv
      have h1c : 0 < 1 + c := by positivity
      nlinarith
    have hAc_pos : 0 < A - c := by nlinarith
    have hstep2 : 4 * A * c < (A - c) * B := by
      have hcmp : 2 * (1 + c) * (A - c) ≤ B * (A - c) :=
        mul_le_mul_of_nonneg_right hB_ge hAc_pos.le
      linarith
    linarith
  let K : ℝ := Real.sqrt (1 + B ^ 2 / (4 * A * c))
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK_sq : K ^ 2 = 1 + B ^ 2 / (4 * A * c) := Real.sq_sqrt (by positivity)
  have hKc : 1 ≤ K * c := one_le_k_mul_c hA hc hT_le
  apply choiKimSugawaY_eq_of_bounds
  · intro z hz
    have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hr1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hn := norm_quad_le_vertex (B := B) hA hc z
    have hr2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith
    have hKc0 : 0 ≤ K * c - 1 := by linarith
    rw [choiKimSugawaObj_apply]
    change _ ≤ (A + c) * K
    nlinarith
  · let x0 : ℝ := B * (A - c) / (4 * A * c)
    have hx0_sq : x0 ^ 2 ≤ 1 := by
      have h4Ac : 0 < 4 * A * c := by positivity
      have hhi : B * (A - c) < 4 * A * c := by linarith
      have hlo : -4 * A * c < B * (A - c) := by linarith
      have hx_lt : x0 < 1 := (div_lt_one h4Ac).mpr hhi
      have hx_gt : -1 < x0 := by
        rw [lt_div_iff₀ h4Ac]
        linarith
      nlinarith
    rcases unitCircle_witness hx0_sq with ⟨z0, hz0_mem, hz0_norm, hz0_re⟩
    refine ⟨z0, hz0_mem, ?_⟩
    have hnorm_eq :
        ‖(A : ℂ) + (B : ℂ) * z0 + ((-c : ℝ) : ℂ) * z0 ^ 2‖ = (A + c) * K := by
      have hsq :
          ‖(A : ℂ) + (B : ℂ) * z0 + ((-c : ℝ) : ℂ) * z0 ^ 2‖ ^ 2 = ((A + c) * K) ^ 2 := by
        rw [norm_quad_sq, hz0_norm, hz0_re, mul_pow, hK_sq]
        dsimp [x0]
        field_simp [hA.ne', hc.ne']
        ring
      have hrhs_pos : 0 ≤ (A + c) * K := by positivity
      have hlhs_pos : 0 ≤ ‖(A : ℂ) + (B : ℂ) * z0 + ((-c : ℝ) : ℂ) * z0 ^ 2‖ := norm_nonneg _
      nlinarith
    rw [choiKimSugawaObj_apply, hnorm_eq, hz0_norm]
    change (A + c) * K ≤ (A + c) * K + 1 - 1 ^ 2
    linarith

private lemma choiKimSugawaY_of_pos_nonneg_neg {A B C : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : C < 0) :
    choiKimSugawaY A B C =
      if -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|) then
        1 - |A| + B ^ 2 / (4 * (1 - |C|))
      else if B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1)) then
        1 + |A| + B ^ 2 / (4 * (1 + |C|))
      else
        choiKimSugawaR A B C := by
  let c : ℝ := -C
  have hc : 0 < c := neg_pos.mpr hC
  have hC_eq : C = -c := (neg_neg C).symm
  have habsA : |A| = A := abs_of_pos hA
  have habsB : |B| = B := abs_of_nonneg hB
  have habsC : |C| = c := by rw [hC_eq, abs_neg, abs_of_pos hc]
  have habsAB : |A * B| = A * B := abs_of_nonneg (by positivity)
  have hT_eq : -4 * A * C * (C⁻¹ ^ 2 - 1) = 4 * A * (1 - c ^ 2) / c := by
    rw [hC_eq]
    field_simp [hc.ne']
  have hdisc_eq : 1 - B ^ 2 / (4 * A * C) = 1 + B ^ 2 / (4 * A * c) := by
    rw [hC_eq]
    ring
  rw [habsA, habsB, habsC, hT_eq]
  split_ifs with h1 h2
  · rw [hC_eq]
    exact choiKimSugawaY_mul_neg_branch1 hA hB hc h1.1 h1.2
  · rw [hC_eq]
    exact choiKimSugawaY_mul_neg_branch2 hA hB hc h2
  · rw [choiKimSugawaR_def, habsA, habsB, habsC, habsAB, hdisc_eq]
    split_ifs with h3a h3b
    · rw [hC_eq]
      exact choiKimSugawaY_mul_neg_branch3a hA hB hc h2 h3a
    · rw [hC_eq]
      exact choiKimSugawaY_mul_neg_branch3b hA hB hc h1 h2 h3b
    · rw [hC_eq]
      exact choiKimSugawaY_mul_neg_branch3c hA hB hc h2 h3a h3b

/-- Evaluation of `choiKimSugawaY A B C` across the opposite-sign regime $A C < 0$. -/
theorem choiKimSugawaY_of_mul_neg {A B C : ℝ} (hAC : A * C < 0) :
    choiKimSugawaY A B C =
      if -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|) then
        1 - |A| + B ^ 2 / (4 * (1 - |C|))
      else if B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1)) then
        1 + |A| + B ^ 2 / (4 * (1 + |C|))
      else
        choiKimSugawaR A B C := by
  have hwlog_B (A' C' : ℝ) (hA' : 0 < A') (hC' : C' < 0) (B' : ℝ) :
      choiKimSugawaY A' B' C' =
        if -4 * A' * C' * (C'⁻¹ ^ 2 - 1) ≤ B' ^ 2 ∧ |B'| < 2 * (1 - |C'|) then
          1 - |A'| + B' ^ 2 / (4 * (1 - |C'|))
        else if B' ^ 2 < min (4 * (1 + |C'|) ^ 2) (-4 * A' * C' * (C'⁻¹ ^ 2 - 1)) then
          1 + |A'| + B' ^ 2 / (4 * (1 + |C'|))
        else
          choiKimSugawaR A' B' C' := by
    rcases le_total 0 B' with hB' | hB'
    · exact choiKimSugawaY_of_pos_nonneg_neg hA' hB' hC'
    · rw [← choiKimSugawaY_neg_B]
      have h := choiKimSugawaY_of_pos_nonneg_neg hA' (neg_nonneg.mpr hB') hC'
      simpa [choiKimSugawaR_neg_B] using h
  rcases mul_neg_iff.mp hAC with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · exact hwlog_B A C hA hC B
  · rw [← choiKimSugawaY_neg_all]
    have h := hwlog_B (-A) (-C) (neg_pos.mpr hA) (neg_neg_iff_pos.mpr hC) (-B)
    simpa [choiKimSugawaR_neg_all, mul_neg, neg_mul] using h

/-! ### Counterexamples for the Printed Statement Discrepancies -/

/-- For $(A, B, C) = (1, 1/2, -1/2)$, one has $A C < 0$ and the printed condition
$-4 A C (C^2 - 1) \le B^2 \land |B| < 2(1 - |C|)$ holds, yet $Y(1, 1/2, -1/2) = 49/24$ differs
from $1 - |A| + B^2 / (4(1 - |C|)) = 1/8$, confirming that the exponent in the threshold term
must be $C^{-2} - 1$ rather than $C^2 - 1$. -/
theorem counterexample_lemma2_ii_exponent :
    (1 : ℝ) * (-1 / 2) < 0 ∧
      -4 * (1 : ℝ) * (-1 / 2) * ((-1 / 2 : ℝ) ^ 2 - 1) ≤ (1 / 2 : ℝ) ^ 2 ∧
      |(1 / 2 : ℝ)| < 2 * (1 - |(-1 / 2 : ℝ)|) ∧
      choiKimSugawaY 1 (1 / 2) (-1 / 2) = 49 / 24 ∧
      choiKimSugawaY 1 (1 / 2) (-1 / 2) ≠
        1 - |(1 : ℝ)| + (1 / 2 : ℝ) ^ 2 / (4 * (1 - |(-1 / 2 : ℝ)|)) := by
  have hY : choiKimSugawaY 1 (1 / 2) (-1 / 2) = 49 / 24 := by
    rw [choiKimSugawaY_of_mul_neg (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hY, ?_⟩
  rw [hY]
  norm_num

/-- For $(A, B, C) = (2, 4, -1/2)$, one has $A C < 0$, neither of the first two quadratic branches
applies (under either $C^2 - 1$ or $C^{-2} - 1$), and $|C|(|B| + 4|A|) \le |A B|$ holds, yet
$Y(2, 4, -1/2) = 11/2$ differs from $|A| + |B| + |C| = 13/2$, confirming that the first branch of
$R(A, B, C)$ is $|A| + |B| - |C|$. -/
theorem counterexample_lemma2_ii_sign_R :
    (2 : ℝ) * (-1 / 2) < 0 ∧
      ¬(|(4 : ℝ)| < 2 * (1 - |(-1 / 2 : ℝ)|)) ∧
      ¬((4 : ℝ) ^ 2 < min (4 * (1 + |(-1 / 2 : ℝ)|) ^ 2)
        (-4 * (2 : ℝ) * (-1 / 2) * ((-1 / 2 : ℝ) ^ 2 - 1))) ∧
      ¬((4 : ℝ) ^ 2 < min (4 * (1 + |(-1 / 2 : ℝ)|) ^ 2)
        (-4 * (2 : ℝ) * (-1 / 2) * ((-1 / 2 : ℝ)⁻¹ ^ 2 - 1))) ∧
      |(-1 / 2 : ℝ)| * (|(4 : ℝ)| + 4 * |(2 : ℝ)|) ≤ |(2 : ℝ) * 4| ∧
      choiKimSugawaY 2 4 (-1 / 2) = 11 / 2 ∧
      choiKimSugawaY 2 4 (-1 / 2) ≠ |(2 : ℝ)| + |(4 : ℝ)| + |(-1 / 2 : ℝ)| := by
  have hY : choiKimSugawaY 2 4 (-1 / 2) = 11 / 2 := by
    rw [choiKimSugawaY_of_mul_neg (by norm_num), choiKimSugawaR_def]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hY, ?_⟩
  rw [hY]
  norm_num

end Papers.arxiv_2604_10301
