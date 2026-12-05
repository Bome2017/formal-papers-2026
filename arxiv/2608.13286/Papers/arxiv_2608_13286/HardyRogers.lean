module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hezekiah Seun Adewinbi, Oluwatosin Temitope
   Mewomo, "Fixed Point Theorems for Hardy--Rogers Type Multivalued Mappings in b-Metric
   Spaces", arXiv:2608.13286 (v2), https://arxiv.org/abs/2608.13286v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13286.Preliminaries

import Mathlib.Tactic

/-!
# Fixed-Point Theorems for Hardy--Rogers, Reich, Kannan, and Chatterjea Mappings

This module formalizes Section 3 and the existence half of Corollary 4.4 of Adewinbi and Mewomo
(`arXiv:2608.13286v2`), establishing existence of fixed points for multivalued generalized
contractive mappings in complete $b$-metric spaces $(X, d, s)$ under standard Lean axioms:

1. **Hardy--Rogers type multivalued mappings (Section 3)**: coefficient admissibility
   (`IsHardyRogersCoeffs`), the Hardy--Rogers contractive inequality (`hardyRogersInequality`),
   the piecewise step-contraction ratio (`hardyRogersRatio`, Remark 3.3), the algebraic discrepancy
   of the minimum-ratio formula (Remark 3.4, `remark3_4_chaib_discrepancy`), the main fixed-point
   theorem (`exists_fixedPt_of_isUniformHardyRogersTypeWith`, Theorem 3.2), the nonincreasing-ratio
   corollary (`exists_fixedPt_of_antitoneOn_hardyRogersRatio`, Corollary 3.5), and the
   constant-coefficient specialization (`exists_fixedPt_of_const_hardyRogers`, Corollary 4.4
   existence half).
2. **Reich, Banach, Kannan, and Chatterjea multivalued specializations (Section 3)**:
   `exists_fixedPt_reich` (Corollary 3.6), `exists_fixedPt_multivalued_banach` (Banach
   specialization of Corollary 3.6), `exists_fixedPt_multivalued_kannan` (Corollary 3.7), and
   `exists_fixedPt_multivalued_chatterjea` (Corollary 3.8), together with explicit non-vacuity
   witnesses on $(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$.

## Main declarations

- `IsHardyRogersCoeffs`, `hardyRogersInequality`, `IsHardyRogersTypeWith`, `IsHardyRogersType`,
  `hardyRogersRatio`, `hardyRogersRatio_nonneg_and_lt_one`.
- `remark3_4_chaib_discrepancy`.
- `exists_fixedPt_of_isUniformHardyRogersTypeWith`, `exists_fixedPt_of_antitoneOn_hardyRogersRatio`,
  `exists_fixedPt_of_const_hardyRogers`.
- `exists_fixedPt_reich`, `exists_fixedPt_multivalued_banach`,
  `exists_fixedPt_multivalued_kannan`, `exists_fixedPt_multivalued_chatterjea`.
- `witness_exists_fixedPt_of_antitoneOn_hardyRogersRatio`, `witness_exists_fixedPt_reich`,
  `witness_exists_fixedPt_multivalued_kannan`, `witness_exists_fixedPt_multivalued_chatterjea`.

## Source correspondence

- `Adewinbi-Mewomo-04072026.tex`, Section 3 and Corollary 4.4
  (`arXiv:2608.13286v2`):
  - Definition 3.1: `IsHardyRogersCoeffs`, `hardyRogersInequality`,
    `IsHardyRogersTypeWith`, `IsHardyRogersType`.
  - Theorem 3.2: `hardyRogersRatio`,
    `exists_fixedPt_of_isUniformHardyRogersTypeWith`.
  - Remark 3.3: `hardyRogersRatio_nonneg_and_lt_one`.
  - Remark 3.4: `remark3_4_chaib_discrepancy`.
  - Corollary 3.5: `exists_fixedPt_of_antitoneOn_hardyRogersRatio`.
  - Corollary 3.6: `exists_fixedPt_reich`
    (with Banach specialization `exists_fixedPt_multivalued_banach`).
  - Corollary 3.7: `exists_fixedPt_multivalued_kannan`.
  - Corollary 3.8:
    `exists_fixedPt_multivalued_chatterjea`.
  - Corollary 4.4 (`\label{Hardyconstant}`, existence half):
    `exists_fixedPt_of_const_hardyRogers`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13286

section Definitions

variable {X : Type*}

/-- Admissibility of Hardy--Rogers distance-dependent control functions
$a, b, c, e, f : [0, \infty) \to [0, 1)$ in a $b$-metric space with constant $s \ge 1$: all five
functions take values in $[0, 1)$ on $[0, \infty)$ and satisfy
$a(t) + b(t) + c(t) + 2s\min\{e(t), f(t)\} < 1$ for all $t \ge 0$. -/
def IsHardyRogersCoeffs (s : ℝ) (a b c e f : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    0 ≤ a t ∧ a t < 1 ∧ 0 ≤ b t ∧ b t < 1 ∧ 0 ≤ c t ∧ c t < 1 ∧
      0 ≤ e t ∧ e t < 1 ∧ 0 ≤ f t ∧ f t < 1 ∧
      a t + b t + c t + 2 * s * min (e t) (f t) < 1

/-- Definitional unfolding of `IsHardyRogersCoeffs`. -/
lemma isHardyRogersCoeffs_def (s : ℝ) (a b c e f : ℝ → ℝ) :
    IsHardyRogersCoeffs s a b c e f =
      (∀ t ≥ 0,
        0 ≤ a t ∧ a t < 1 ∧ 0 ≤ b t ∧ b t < 1 ∧ 0 ≤ c t ∧ c t < 1 ∧
          0 ≤ e t ∧ e t < 1 ∧ 0 ≤ f t ∧ f t < 1 ∧
          a t + b t + c t + 2 * s * min (e t) (f t) < 1) := rfl

/-- Unfolding characterization of `IsHardyRogersCoeffs`. -/
@[grind =]
lemma isHardyRogersCoeffs_iff {s : ℝ} {a b c e f : ℝ → ℝ} :
    IsHardyRogersCoeffs s a b c e f ↔
      ∀ t ≥ 0,
        0 ≤ a t ∧ a t < 1 ∧ 0 ≤ b t ∧ b t < 1 ∧ 0 ≤ c t ∧ c t < 1 ∧
          0 ≤ e t ∧ e t < 1 ∧ 0 ≤ f t ∧ f t < 1 ∧
          a t + b t + c t + 2 * s * min (e t) (f t) < 1 := Iff.rfl

/-- The Hardy--Rogers multivalued contractive inequality: for all $x, y \in X$,
$H(Tx, Ty) \le a(d(x, y)) d(x, y) + b(d(x, y)) D(x, Tx) + c(d(x, y)) D(y, Ty) +
e(d(x, y)) D(x, Ty) + f(d(x, y)) D(y, Tx)$. -/
def hardyRogersInequality (d : X → X → ℝ) (a b c e f : ℝ → ℝ) (T : X → Set X) : Prop :=
  ∀ x y : X,
    genHausdorffBDist d (T x) (T y) ≤
      ENNReal.ofReal
        (a (d x y) * d x y + b (d x y) * BMetric.ptSetDist d x (T x) +
          c (d x y) * BMetric.ptSetDist d y (T y) +
          e (d x y) * BMetric.ptSetDist d x (T y) +
          f (d x y) * BMetric.ptSetDist d y (T x))

/-- Definitional unfolding of `hardyRogersInequality`. -/
lemma hardyRogersInequality_def (d : X → X → ℝ) (a b c e f : ℝ → ℝ) (T : X → Set X) :
    hardyRogersInequality d a b c e f T =
      (∀ x y : X,
        genHausdorffBDist d (T x) (T y) ≤
          ENNReal.ofReal
            (a (d x y) * d x y + b (d x y) * BMetric.ptSetDist d x (T x) +
              c (d x y) * BMetric.ptSetDist d y (T y) +
              e (d x y) * BMetric.ptSetDist d x (T y) +
              f (d x y) * BMetric.ptSetDist d y (T x))) := rfl

/-- Unfolding characterization of `hardyRogersInequality`. -/
@[grind =]
lemma hardyRogersInequality_iff {d : X → X → ℝ} {a b c e f : ℝ → ℝ} {T : X → Set X} :
    hardyRogersInequality d a b c e f T ↔
      ∀ x y : X,
        genHausdorffBDist d (T x) (T y) ≤
          ENNReal.ofReal
            (a (d x y) * d x y + b (d x y) * BMetric.ptSetDist d x (T x) +
              c (d x y) * BMetric.ptSetDist d y (T y) +
              e (d x y) * BMetric.ptSetDist d x (T y) +
              f (d x y) * BMetric.ptSetDist d y (T x)) := Iff.rfl

/-- $T : X \to \mathcal{C}(X)$ is a *Hardy--Rogers type multivalued mapping* with control
functions $(a, b, c, e, f)$ in $(X, d, s)$. -/
def IsHardyRogersTypeWith (s : ℝ) (d : X → X → ℝ) (a b c e f : ℝ → ℝ) (T : X → Set X) : Prop :=
  IsNonemptyClosedMap d T ∧ IsHardyRogersCoeffs s a b c e f ∧ hardyRogersInequality d a b c e f T

/-- Definitional unfolding of `IsHardyRogersTypeWith`. -/
lemma isHardyRogersTypeWith_def (s : ℝ) (d : X → X → ℝ) (a b c e f : ℝ → ℝ) (T : X → Set X) :
    IsHardyRogersTypeWith s d a b c e f T =
      (IsNonemptyClosedMap d T ∧ IsHardyRogersCoeffs s a b c e f ∧
        hardyRogersInequality d a b c e f T) := rfl

/-- Unfolding characterization of `IsHardyRogersTypeWith`. -/
@[grind =]
lemma isHardyRogersTypeWith_iff {s : ℝ} {d : X → X → ℝ} {a b c e f : ℝ → ℝ} {T : X → Set X} :
    IsHardyRogersTypeWith s d a b c e f T ↔
      IsNonemptyClosedMap d T ∧ IsHardyRogersCoeffs s a b c e f ∧
        hardyRogersInequality d a b c e f T := Iff.rfl

/-- Existential form: $T : X \to \mathcal{C}(X)$ is a *Hardy--Rogers type multivalued mapping*
for some admissible control functions $(a, b, c, e, f)$. -/
def IsHardyRogersType (s : ℝ) (d : X → X → ℝ) (T : X → Set X) : Prop :=
  ∃ a b c e f : ℝ → ℝ, IsHardyRogersTypeWith s d a b c e f T

/-- Definitional unfolding of `IsHardyRogersType`. -/
lemma isHardyRogersType_def (s : ℝ) (d : X → X → ℝ) (T : X → Set X) :
    IsHardyRogersType s d T =
      (∃ a b c e f : ℝ → ℝ, IsHardyRogersTypeWith s d a b c e f T) := rfl

/-- Unfolding characterization of `IsHardyRogersType`. -/
@[grind =]
lemma isHardyRogersType_iff {s : ℝ} {d : X → X → ℝ} {T : X → Set X} :
    IsHardyRogersType s d T ↔ ∃ a b c e f : ℝ → ℝ, IsHardyRogersTypeWith s d a b c e f T :=
  Iff.rfl

/-- The step-contraction ratio $\gamma(t) \in [0, 1)$ for a Hardy--Rogers mapping:
$\frac{a(t) + b(t) + s e(t)}{1 - c(t) - s e(t)}$ when $e(t) \le f(t)$ and
$\frac{a(t) + c(t) + s f(t)}{1 - b(t) - s f(t)}$ when $f(t) < e(t)$. -/
noncomputable def hardyRogersRatio (s : ℝ) (a b c e f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if e t ≤ f t then
    (a t + b t + s * e t) / (1 - c t - s * e t)
  else
    (a t + c t + s * f t) / (1 - b t - s * f t)

/-- Definitional unfolding of `hardyRogersRatio`. -/
lemma hardyRogersRatio_def (s : ℝ) (a b c e f : ℝ → ℝ) (t : ℝ) :
    hardyRogersRatio s a b c e f t =
      if e t ≤ f t then
        (a t + b t + s * e t) / (1 - c t - s * e t)
      else
        (a t + c t + s * f t) / (1 - b t - s * f t) := rfl

private def IsHardyRogersCoeffsBound (M s : ℝ) (a b c e f : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    0 ≤ a t ∧ a t ≤ M ∧ 0 ≤ b t ∧ b t ≤ M ∧ 0 ≤ c t ∧ c t ≤ M ∧
      0 ≤ e t ∧ e t ≤ M ∧ 0 ≤ f t ∧ f t ≤ M ∧
      a t + b t + c t + 2 * s * min (e t) (f t) < 1

private lemma isHardyRogersCoeffsBound_of_coeffs {s : ℝ} {a b c e f : ℝ → ℝ}
    (hcoeff : IsHardyRogersCoeffs s a b c e f) :
    IsHardyRogersCoeffsBound 1 s a b c e f := by
  intro t ht
  rcases hcoeff t ht with ⟨ha0, ha1, hb0, hb1, hc0, hc1, he0, he1, hf0, hf1, hsum⟩
  exact ⟨ha0, ha1.le, hb0, hb1.le, hc0, hc1.le, he0, he1.le, hf0, hf1.le, hsum⟩

private lemma isHardyRogersCoeffsBound_symm {M s : ℝ} {a b c e f : ℝ → ℝ}
    (hcoeff : IsHardyRogersCoeffsBound M s a b c e f) :
    IsHardyRogersCoeffsBound M s a c b f e := by
  intro t ht
  rcases hcoeff t ht with ⟨ha0, haM, hb0, hbM, hc0, hcM, he0, heM, hf0, hfM, hsum⟩
  refine ⟨ha0, haM, hc0, hcM, hb0, hbM, hf0, hfM, he0, heM, ?_⟩
  rw [min_comm]
  linarith

private lemma hardyRogersInequality_symm {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {a b c e f : ℝ → ℝ} {T : X → Set X} (hineq : hardyRogersInequality d a b c e f T) :
    hardyRogersInequality d a c b f e T := by
  intro u v
  rw [genHausdorffBDist_symm, hd.symm u v]
  convert hineq v u using 2
  ring

private lemma hardyRogersRatio_nonneg_and_lt_one_of_bound {M s : ℝ} {a b c e f : ℝ → ℝ}
    (hs : 0 ≤ s) (hcoeff : IsHardyRogersCoeffsBound M s a b c e f) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ hardyRogersRatio s a b c e f t ∧ hardyRogersRatio s a b c e f t < 1 := by
  rcases hcoeff t ht with ⟨ha0, _, hb0, _, hc0, _, he0, _, hf0, _, hsum⟩
  rw [hardyRogersRatio_def]
  split_ifs with hef
  · rw [min_eq_left hef] at hsum
    have hse0 : 0 ≤ s * e t := mul_nonneg hs he0
    have hden : 0 < 1 - c t - s * e t := by linarith
    exact ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).mpr (by linarith)⟩
  · push Not at hef
    rw [min_eq_right hef.le] at hsum
    have hsf0 : 0 ≤ s * f t := mul_nonneg hs hf0
    have hden : 0 < 1 - b t - s * f t := by linarith
    exact ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).mpr (by linarith)⟩

/-- For admissible Hardy--Rogers coefficients at $t \ge 0$, $0 \le \gamma(t) < 1$. -/
theorem hardyRogersRatio_nonneg_and_lt_one {s : ℝ} {a b c e f : ℝ → ℝ} (hs : 0 ≤ s)
    (hcoeff : IsHardyRogersCoeffs s a b c e f) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ hardyRogersRatio s a b c e f t ∧ hardyRogersRatio s a b c e f t < 1 :=
  hardyRogersRatio_nonneg_and_lt_one_of_bound hs (isHardyRogersCoeffsBound_of_coeffs hcoeff) ht

/-- Algebraic discrepancy of the minimum-ratio contraction formula: for $s = 2$ and
$(a, b, c, e, f) = (0, 1/4, 1/6, 1/2, 1/16)$, the inequality $a + b + c + 2s\min\{e, f\} < 1$
holds, yet $1 - c - se < 0$ and
$\min\left\{\frac{a + b + se}{1 - c - se}, \frac{a + c + sf}{1 - b - sf}\right\} < 0$, whereas
the piecewise factor `hardyRogersRatio` evaluates to $7 / 15 \in [0, 1)$. -/
theorem remark3_4_chaib_discrepancy :
    let s : ℝ := 2
    let a : ℝ := 0
    let b : ℝ := 1 / 4
    let c : ℝ := 1 / 6
    let e : ℝ := 1 / 2
    let f : ℝ := 1 / 16
    a + b + c + 2 * s * min e f < 1 ∧
      1 - c - s * e < 0 ∧
      min ((a + b + s * e) / (1 - c - s * e)) ((a + c + s * f) / (1 - b - s * f)) < 0 ∧
      hardyRogersRatio s (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ e) (fun _ ↦ f) 0 = 7 / 15 ∧
      0 ≤ hardyRogersRatio s (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ e) (fun _ ↦ f) 0 ∧
      hardyRogersRatio s (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ e) (fun _ ↦ f) 0 < 1 := by
  dsimp only
  have hrat :
      hardyRogersRatio 2 (fun _ ↦ 0) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 6)
        (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 16) 0 = 7 / 15 := by
    rw [hardyRogersRatio_def]
    split_ifs with h
    · norm_num at h
    · norm_num
  refine ⟨?_, by norm_num, (min_le_left _ _).trans_lt (by norm_num), hrat, ?_, ?_⟩
  · rw [min_eq_right (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2)]
    norm_num
  · rw [hrat]; norm_num
  · rw [hrat]; norm_num

end Definitions

section MainHardyRogers

variable {X : Type*}

private lemma hardyRogers_one_step_le_left {M s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {a b c e f : ℝ → ℝ} {T : X → Set X}
    (hT : IsNonemptyClosedMap d T) (hcoeff : IsHardyRogersCoeffsBound M s a b c e f)
    (hineq : hardyRogersInequality d a b c e f T) {u v : X} (hv : v ∈ T u)
    (hef : e (d u v) ≤ f (d u v)) :
    genHausdorffBDist d (T u) (T v) ≤
      ENNReal.ofReal
        ((a (d u v) + b (d u v) + s * e (d u v)) / (1 - c (d u v) - s * e (d u v)) * d u v) := by
  set t := d u v
  have ht : 0 ≤ t := hd.nonneg u v
  rcases hcoeff t ht with ⟨ha0, _, hb0, _, hc0, _, he0, _, hf0, _, hsum⟩
  rw [min_eq_left hef] at hsum
  have hDuTu : BMetric.ptSetDist d u (T u) ≤ t := hd.ptSetDist_le_of_mem u hv
  have hDvTu : BMetric.ptSetDist d v (T u) = 0 :=
    le_antisymm ((hd.ptSetDist_le_of_mem v hv).trans_eq (hd.self v))
      (hd.ptSetDist_nonneg v (hT u).nonempty)
  have hDuTv_tri : BMetric.ptSetDist d u (T v) ≤ s * (t + BMetric.ptSetDist d v (T v)) :=
    hd.ptSetDist_le_mul_add u v (hT v).nonempty
  have hne_top : genHausdorffBDist d (T u) (T v) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hineq u v)
  have hDvTv_le : BMetric.ptSetDist d v (T v) ≤ (genHausdorffBDist d (T u) (T v)).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hne_top]
    exact ofReal_ptSetDist_le_genHausdorffBDist hd (hT v).nonempty hv
  set Hreal := (genHausdorffBDist d (T u) (T v)).toReal
  have hrhs_nn : 0 ≤ a t * t + b t * BMetric.ptSetDist d u (T u) +
      c t * BMetric.ptSetDist d v (T v) +
      e t * BMetric.ptSetDist d u (T v) + f t * BMetric.ptSetDist d v (T u) := by
    have := hd.ptSetDist_nonneg u (hT u).nonempty
    have := hd.ptSetDist_nonneg v (hT v).nonempty
    have := hd.ptSetDist_nonneg u (hT v).nonempty
    have := hd.ptSetDist_nonneg v (hT u).nonempty
    positivity
  have hH_le : Hreal ≤
      a t * t + b t * BMetric.ptSetDist d u (T u) + c t * BMetric.ptSetDist d v (T v) +
        e t * BMetric.ptSetDist d u (T v) + f t * BMetric.ptSetDist d v (T u) :=
    ENNReal.toReal_le_of_le_ofReal hrhs_nn (hineq u v)
  have hb_le : b t * BMetric.ptSetDist d u (T u) ≤ b t * t :=
    mul_le_mul_of_nonneg_left hDuTu hb0
  have hc_le : c t * BMetric.ptSetDist d v (T v) ≤ c t * Hreal :=
    mul_le_mul_of_nonneg_left hDvTv_le hc0
  have he_le : e t * BMetric.ptSetDist d u (T v) ≤ e t * (s * (t + Hreal)) :=
    mul_le_mul_of_nonneg_left
      (hDuTv_tri.trans (mul_le_mul_of_nonneg_left (by linarith) hd.s_nonneg)) he0
  have hf_eq : f t * BMetric.ptSetDist d v (T u) = 0 := by simp [hDvTu]
  have hse0 : 0 ≤ s * e t := mul_nonneg hd.s_nonneg he0
  have hden : 0 < 1 - c t - s * e t := by linarith
  have hH_ratio : Hreal ≤ (a t + b t + s * e t) / (1 - c t - s * e t) * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith
  calc
    genHausdorffBDist d (T u) (T v)
      = ENNReal.ofReal Hreal := (ENNReal.ofReal_toReal hne_top).symm
    _ ≤ ENNReal.ofReal ((a t + b t + s * e t) / (1 - c t - s * e t) * t) :=
        ENNReal.ofReal_le_ofReal hH_ratio

private lemma hardyRogers_one_step_dist_of_bound {M s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {a b c e f : ℝ → ℝ} {T : X → Set X}
    (hT : IsNonemptyClosedMap d T) (hcoeff : IsHardyRogersCoeffsBound M s a b c e f)
    (hineq : hardyRogersInequality d a b c e f T) {u v : X} (hv : v ∈ T u) :
    genHausdorffBDist d (T u) (T v) ≤
      ENNReal.ofReal (hardyRogersRatio s a b c e f (d u v) * d u v) := by
  rw [hardyRogersRatio_def]
  split_ifs with hef
  · exact hardyRogers_one_step_le_left hd hT hcoeff hineq hv hef
  · exact hardyRogers_one_step_le_left hd hT (isHardyRogersCoeffsBound_symm hcoeff)
      (hardyRogersInequality_symm hd hineq) hv (le_of_not_ge hef)

private lemma exists_cauchy_limit_of_one_step [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {T : X → Set X} (hT : IsNonemptyClosedMap d T)
    {γ : ℝ → ℝ} (hγ0 : ∀ t ≥ 0, 0 ≤ γ t)
    (hunif : ∃ γbar < 1, ∀ t ≥ 0, γ t ≤ γbar)
    (hstep : ∀ u v : X, v ∈ T u →
      genHausdorffBDist d (T u) (T v) ≤ ENNReal.ofReal (γ (d u v) * d u v)) :
    ∃ (x : ℕ → X) (z : X),
      (∀ n : ℕ, x (n + 1) ∈ T (x n)) ∧
      BMetric.IsCauchySeq d x ∧
      BMetric.ConvergesTo d x z := by
  rcases hunif with ⟨γbar, hγbar_lt, hγbar⟩
  let g := max γbar 0
  have hg0 : 0 ≤ g := le_max_right _ _
  have hg1 : g < 1 := max_lt hγbar_lt zero_lt_one
  let α : ℝ := 2 / (1 + g)
  let r : ℝ := (2 * g) / (1 + g)
  have h1g_pos : 0 < 1 + g := by linarith
  have hα_gt : 1 < α := (one_lt_div h1g_pos).mpr (by linarith)
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) hg0) h1g_pos.le
  have hr1 : r < 1 := (div_lt_one h1g_pos).mpr (by linarith)
  have hstep_exists : ∀ (u v : X), v ∈ T u → ∃ w ∈ T v, d v w ≤ r * d u v := by
    intro u v hv
    have hH := hstep u v hv
    have hM0 : 0 ≤ γ (d u v) * d u v := mul_nonneg (hγ0 (d u v) (hd.nonneg u v)) (hd.nonneg u v)
    rcases exists_dist_le_mul_of_le_ofReal hd (hT u) (hT v) hv hα_gt hM0 hH with ⟨w, hw, hvw⟩
    refine ⟨w, hw, hvw.trans ?_⟩
    have hγ_le_g : γ (d u v) ≤ g := (hγbar (d u v) (hd.nonneg u v)).trans (le_max_left _ _)
    have hαγ : α * γ (d u v) ≤ r := by
      have hmul := mul_le_mul_of_nonneg_left hγ_le_g (zero_lt_one.trans hα_gt).le
      have hαg_eq : α * g = r := by dsimp only [α, r]; ring
      linarith
    calc
      α * (γ (d u v) * d u v) = (α * γ (d u v)) * d u v := by ring
      _ ≤ r * d u v := mul_le_mul_of_nonneg_right hαγ (hd.nonneg u v)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  choose x₁ hx₁ using (hT x₀).nonempty
  let pair : ℕ → {p : X × X // p.2 ∈ T p.1} :=
    Nat.rec ⟨(x₀, x₁), hx₁⟩ fun _ prev ↦
      let hnext := hstep_exists prev.1.1 prev.1.2 prev.2
      ⟨(prev.1.2, Classical.choose hnext), (Classical.choose_spec hnext).1⟩
  let x : ℕ → X
    | 0 => x₀
    | n + 1 => (pair n).1.2
  have hx_mem : ∀ n : ℕ, x (n + 1) ∈ T (x n) := fun n ↦ by
    cases n with
    | zero => exact hx₁
    | succ m => exact (pair (m + 1)).2
  have hx_ratio : ∀ n : ℕ, d (x (n + 1)) (x (n + 2)) ≤ r * d (x n) (x (n + 1)) := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hstep_exists x₀ x₁ hx₁)).2
    | succ m =>
        exact (Classical.choose_spec
          (hstep_exists (pair (m + 1)).1.1 (pair (m + 1)).1.2 (pair (m + 1)).2)).2
  have hcauchy : BMetric.IsCauchySeq d x := isCauchySeq_of_ratio_lt_one hd hr0 hr1 hx_ratio
  rcases hcomp x hcauchy with ⟨z, hz⟩
  exact ⟨x, z, hx_mem, hcauchy, hz⟩

private lemma mem_fixedPt_of_ptSetDist_succ_tendsto_zero {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {T : X → Set X} (hT : IsNonemptyClosedMap d T)
    {x : ℕ → X} {z : X} (hz : BMetric.ConvergesTo d x z)
    (hdist : Tendsto (fun n ↦ BMetric.ptSetDist d (x (n + 1)) (T z)) atTop (nhds 0)) :
    Function.IsMultivaluedFixedPt T z := by
  rw [Function.isMultivaluedFixedPt_iff,
    hd.mem_iff_ptSetDist_eq_zero (hT z).nonempty (hT z).isClosedSet]
  refine le_antisymm ?_ (hd.ptSetDist_nonneg z (hT z).nonempty)
  have hbound : ∀ n : ℕ,
      BMetric.ptSetDist d z (T z) ≤
        s * (d (x (n + 1)) z + BMetric.ptSetDist d (x (n + 1)) (T z)) := fun n ↦ by
    rw [hd.symm (x (n + 1)) z]
    exact hd.ptSetDist_le_mul_add z (x (n + 1)) (hT z).nonempty
  have hshift : Tendsto (fun n ↦ d (x (n + 1)) z) atTop (nhds 0) :=
    BMetric.convergesTo_iff.mp (hz.shift 1)
  have hlim : Tendsto
      (fun n ↦ s * (d (x (n + 1)) z + BMetric.ptSetDist d (x (n + 1)) (T z))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (hshift.add hdist)
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

private lemma mem_fixedPt_of_isHUpperSemicontinuous {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {T : X → Set X} (hT : IsNonemptyClosedMap d T)
    (husc : IsHUpperSemicontinuous d T) {x : ℕ → X} {z : X}
    (hx_mem : ∀ n : ℕ, x (n + 1) ∈ T (x n)) (hz : BMetric.ConvergesTo d x z) :
    Function.IsMultivaluedFixedPt T z := by
  refine mem_fixedPt_of_ptSetDist_succ_tendsto_zero hd hT hz ?_
  have hlim_edist : Tendsto (fun n ↦ directedExcessEDist d (T (x n)) (T z)) atTop (nhds 0) :=
    husc z x hz
  have hlim_toReal :
      Tendsto (fun n ↦ (directedExcessEDist d (T (x n)) (T z)).toReal) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_edist
  have hle : ∀ᶠ n in atTop,
      BMetric.ptSetDist d (x (n + 1)) (T z) ≤ (directedExcessEDist d (T (x n)) (T z)).toReal := by
    filter_upwards [(tendsto_order.mp hlim_edist).2 1 zero_lt_one] with n hn
    rw [← ENNReal.ofReal_le_iff_le_toReal (ne_top_of_lt hn),
      ← ptSetEDist_eq_ofReal_ptSetDist hd (x (n + 1)) (hT z).nonempty]
    exact le_iSup₂ (f := fun u (_ : u ∈ T (x n)) ↦ ptSetEDist d u (T z)) (x (n + 1)) (hx_mem n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_toReal
    (Eventually.of_forall fun n ↦ hd.ptSetDist_nonneg (x (n + 1)) (hT z).nonempty) hle

private lemma mem_fixedPt_of_eventually_lt_ce_of_bound {M s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {a b c e f : ℝ → ℝ} {T : X → Set X}
    (hT : IsNonemptyClosedMap d T) (hcoeff : IsHardyRogersCoeffsBound M s a b c e f)
    (hineq : hardyRogersInequality d a b c e f T)
    {x : ℕ → X} {z : X} (hx_mem : ∀ n : ℕ, x (n + 1) ∈ T (x n))
    (hcauchy : BMetric.IsCauchySeq d x) (hz : BMetric.ConvergesTo d x z)
    {θ : ℝ} (hθ : θ < 1)
    (hev_ce : ∀ᶠ t in 𝓝[>] (0 : ℝ), s * c t + s * e t ≤ θ) :
    Function.IsMultivaluedFixedPt T z := by
  by_cases hfreq : ∃ᶠ n in atTop, x n = z
  · rw [Function.isMultivaluedFixedPt_iff,
      hd.mem_iff_ptSetDist_eq_zero (hT z).nonempty (hT z).isClosedSet]
    refine le_antisymm ?_ (hd.ptSetDist_nonneg z (hT z).nonempty)
    have hsub : ∀ᶠ n in atTop, d (x (n + 1)) z < BMetric.ptSetDist d z (T z) ∨
        BMetric.ptSetDist d z (T z) ≤ 0 := by
      by_cases hpos : 0 < BMetric.ptSetDist d z (T z)
      · have heps := eventually_atTop.mpr
          ((hd.convergesTo_iff_eps.mp (hz.shift 1)) (BMetric.ptSetDist d z (T z)) hpos)
        exact heps.mono fun _ ↦ Or.inl
      · exact Eventually.of_forall fun _ ↦ Or.inr (le_of_not_gt hpos)
    rcases (hfreq.and_eventually hsub).exists with ⟨n, hxz, hlt | hle0⟩
    · have hdist_le : BMetric.ptSetDist d z (T z) ≤ d z (x (n + 1)) :=
        hd.ptSetDist_le_of_mem z (hxz ▸ hx_mem n)
      rw [hd.symm z (x (n + 1))] at hdist_le
      linarith
    · exact hle0
  · rw [not_frequently] at hfreq
    have ht_nhds : Tendsto (fun n ↦ d (x n) z) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨BMetric.convergesTo_iff.mp hz,
        hfreq.mono fun _ hne ↦ hd.pos_of_ne hne⟩
    refine mem_fixedPt_of_ptSetDist_succ_tendsto_zero hd hT hz ?_
    have hδ : 0 < 1 - θ := sub_pos.mpr hθ
    have hstep_le : ∀ᶠ n in atTop,
        (1 - θ) * BMetric.ptSetDist d (x (n + 1)) (T z) ≤
          M * d (x n) z + M * d (x n) (x (n + 1)) +
            s * M * d z (x (n + 1)) + s * M * d (x n) (x (n + 1)) + M * d z (x (n + 1)) := by
      filter_upwards [ht_nhds.eventually hev_ce] with n hce_n
      set t := d (x n) z
      have ht : 0 ≤ t := hd.nonneg (x n) z
      rcases hcoeff t ht with ⟨ha0, haM, hb0, hbM, hc0, hcM, he0, heM, hf0, hfM, _⟩
      have hne_top : genHausdorffBDist d (T (x n)) (T z) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hineq (x n) z)
      have hrhs_nn : 0 ≤ a t * t + b t * BMetric.ptSetDist d (x n) (T (x n)) +
          c t * BMetric.ptSetDist d z (T z) + e t * BMetric.ptSetDist d (x n) (T z) +
          f t * BMetric.ptSetDist d z (T (x n)) := by
        have := hd.ptSetDist_nonneg (x n) (hT (x n)).nonempty
        have := hd.ptSetDist_nonneg z (hT z).nonempty
        have := hd.ptSetDist_nonneg (x n) (hT z).nonempty
        have := hd.ptSetDist_nonneg z (hT (x n)).nonempty
        positivity
      have hH_le := ENNReal.toReal_le_of_le_ofReal hrhs_nn (hineq (x n) z)
      have hD_le_H : BMetric.ptSetDist d (x (n + 1)) (T z) ≤
          (genHausdorffBDist d (T (x n)) (T z)).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hne_top).mp
          (ofReal_ptSetDist_le_genHausdorffBDist hd (hT z).nonempty (hx_mem n))
      have h1 := hd.ptSetDist_le_of_mem (x n) (hx_mem n)
      have h2 := hd.ptSetDist_le_mul_add z (x (n + 1)) (hT z).nonempty
      have h3 := hd.ptSetDist_le_mul_add (x n) (x (n + 1)) (hT z).nonempty
      have h4 := hd.ptSetDist_le_of_mem z (hx_mem n)
      have hD_nn := hd.ptSetDist_nonneg (x (n + 1)) (hT z).nonempty
      have hdx_nn := hd.nonneg (x n) (x (n + 1))
      have hdz_nn := hd.nonneg z (x (n + 1))
      have hs_nn := hd.s_nonneg
      have h_a : a t * t ≤ M * t := mul_le_mul_of_nonneg_right haM ht
      have h_b : b t * d (x n) (x (n + 1)) ≤ M * d (x n) (x (n + 1)) :=
        mul_le_mul_of_nonneg_right hbM hdx_nn
      have h_c : s * c t * d z (x (n + 1)) ≤ s * M * d z (x (n + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcM hs_nn) hdz_nn
      have h_e : s * e t * d (x n) (x (n + 1)) ≤ s * M * d (x n) (x (n + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heM hs_nn) hdx_nn
      have h_f : f t * d z (x (n + 1)) ≤ M * d z (x (n + 1)) :=
        mul_le_mul_of_nonneg_right hfM hdz_nn
      nlinarith
    have hlim_rhs : Tendsto
        (fun n ↦ M * d (x n) z + M * d (x n) (x (n + 1)) +
          s * M * d z (x (n + 1)) + s * M * d (x n) (x (n + 1)) + M * d z (x (n + 1)))
        atTop (nhds 0) := by
      have ht1 : Tendsto (fun n ↦ d (x n) z) atTop (nhds 0) := BMetric.convergesTo_iff.mp hz
      have ht2 : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) :=
        hd.tendsto_succ_of_isCauchySeq hcauchy
      have ht3 : Tendsto (fun n ↦ d z (x (n + 1))) atTop (nhds 0) := by
        simpa [hd.symm z] using BMetric.convergesTo_iff.mp (hz.shift 1)
      simpa using (((((tendsto_const_nhds.mul ht1).add (tendsto_const_nhds.mul ht2)).add
        (tendsto_const_nhds.mul ht3)).add (tendsto_const_nhds.mul ht2)).add
        (tendsto_const_nhds.mul ht3))
    have hlim_lhs : Tendsto
        (fun n ↦ (1 - θ) * BMetric.ptSetDist d (x (n + 1)) (T z)) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
        (Eventually.of_forall fun n ↦
          mul_nonneg hδ.le (hd.ptSetDist_nonneg (x (n + 1)) (hT z).nonempty)) hstep_le
    simpa [hδ.ne'] using tendsto_const_nhds (x := (1 - θ)⁻¹).mul hlim_lhs

private lemma eventually_mul_add_le_of_mul_limsup_lt {s : ℝ} (hs : 0 < s) {u v : ℝ → ℝ}
    {M : ℝ} (hbdd : ∀ t ≥ 0, u t ≤ M ∧ v t ≤ M)
    (hlim : s * limsup (fun t ↦ u t + v t) (𝓝[>] 0) < 1) :
    ∃ θ < 1, ∀ᶠ t in 𝓝[>] (0 : ℝ), s * u t + s * v t ≤ θ := by
  have hbu : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun t ↦ u t + v t) := by
    refine ⟨M + M, eventually_map.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rcases hbdd t (le_of_lt ht) with ⟨huM, hvM⟩
    linarith
  let C' := (limsup (fun t ↦ u t + v t) (𝓝[>] 0) + 1 / s) / 2
  have hlt_div : limsup (fun t ↦ u t + v t) (𝓝[>] 0) < 1 / s :=
    (lt_div_iff₀ hs).mpr (by linarith)
  have hC'_gt : limsup (fun t ↦ u t + v t) (𝓝[>] 0) < C' := by dsimp only [C']; linarith
  have hC'_lt : C' < 1 / s := by dsimp only [C']; linarith
  have hθ_lt : s * C' < 1 := by
    have hmul := (lt_div_iff₀ hs).mp hC'_lt
    linarith
  refine ⟨s * C', hθ_lt, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hC'_gt hbu] with t ht
  have hmul := mul_le_mul_of_nonneg_left ht.le hs.le
  linarith

private lemma mem_fixedPt_of_limsup_ce_or_bf {M s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {a b c e f : ℝ → ℝ} {T : X → Set X}
    (hT : IsNonemptyClosedMap d T) (hcoeff : IsHardyRogersCoeffsBound M s a b c e f)
    (hineq : hardyRogersInequality d a b c e f T)
    {x : ℕ → X} {z : X} (hx_mem : ∀ n : ℕ, x (n + 1) ∈ T (x n))
    (hcauchy : BMetric.IsCauchySeq d x) (hz : BMetric.ConvergesTo d x z)
    (hcond :
      IsHUpperSemicontinuous d T ∨
      s * limsup (fun t ↦ c t + e t) (𝓝[>] 0) < 1 ∨
      s * limsup (fun t ↦ b t + f t) (𝓝[>] 0) < 1) :
    Function.IsMultivaluedFixedPt T z := by
  rcases hcond with husc | hce_lim | hbf_lim
  · exact mem_fixedPt_of_isHUpperSemicontinuous hd hT husc hx_mem hz
  · rcases eventually_mul_add_le_of_mul_limsup_lt hd.pos
        (fun t ht ↦ let ⟨_, _, _, _, _, hcM, _, heM, _, _, _⟩ := hcoeff t ht; ⟨hcM, heM⟩)
        hce_lim with ⟨θ, hθ, hev⟩
    exact mem_fixedPt_of_eventually_lt_ce_of_bound hd hT hcoeff hineq hx_mem hcauchy hz hθ hev
  · rcases eventually_mul_add_le_of_mul_limsup_lt hd.pos
        (fun t ht ↦ let ⟨_, _, _, hbM, _, _, _, _, _, hfM, _⟩ := hcoeff t ht; ⟨hbM, hfM⟩)
        hbf_lim with ⟨θ, hθ, hev⟩
    exact mem_fixedPt_of_eventually_lt_ce_of_bound hd hT (isHardyRogersCoeffsBound_symm hcoeff)
      (hardyRogersInequality_symm hd hineq) hx_mem hcauchy hz hθ hev

/-- Hardy--Rogers fixed-point theorem in complete $b$-metric spaces: let $(X, d, s)$ be a
complete $b$-metric space and let $T : X \to \mathcal{C}(X)$ be a Hardy--Rogers type multivalued
mapping whose piecewise step ratio $\gamma(t)$ is uniformly bounded strictly below $1$ on
$[0, \infty)$. Then $T$ admits a fixed point $z \in X$ whenever any of the following holds:
(a) $T$ is $h$-upper semicontinuous;
(b) $s \limsup_{t \to 0^+} (c(t) + e(t)) < 1$;
(c) $s \limsup_{t \to 0^+} (b(t) + f(t)) < 1$. -/
theorem exists_fixedPt_of_isUniformHardyRogersTypeWith [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {a b c e f : ℝ → ℝ} {T : X → Set X}
    (hHR : IsHardyRogersTypeWith s d a b c e f T)
    (hunif : ∃ γbar < 1, ∀ t ≥ 0, hardyRogersRatio s a b c e f t ≤ γbar)
    (hcond :
      IsHUpperSemicontinuous d T ∨
      s * limsup (fun t ↦ c t + e t) (𝓝[>] 0) < 1 ∨
      s * limsup (fun t ↦ b t + f t) (𝓝[>] 0) < 1) :
    ∃ z : X, Function.IsMultivaluedFixedPt T z := by
  have hcb := isHardyRogersCoeffsBound_of_coeffs hHR.2.1
  rcases exists_cauchy_limit_of_one_step hd hcomp hHR.1
      (fun t ht ↦ (hardyRogersRatio_nonneg_and_lt_one_of_bound hd.s_nonneg hcb ht).1)
      hunif (fun _ _ hv ↦ hardyRogers_one_step_dist_of_bound hd hHR.1 hcb hHR.2.2 hv) with
    ⟨x, z, hx_mem, hcauchy, hz⟩
  exact ⟨z, mem_fixedPt_of_limsup_ce_or_bf hd hHR.1 hcb hHR.2.2 hx_mem hcauchy hz hcond⟩

/-- Nonincreasing-ratio Hardy--Rogers fixed-point theorem in complete $b$-metric spaces: if the
piecewise step ratio $\gamma(t)$ is nonincreasing on $[0, \infty)$, then $\sup_{t \ge 0} \gamma(t)
= \gamma(0) < 1$ holds automatically and $T$ admits a fixed point whenever $T$ is $h$-upper
semicontinuous, $s \limsup_{t \to 0^+} (c(t) + e(t)) < 1$, or
$s \limsup_{t \to 0^+} (b(t) + f(t)) < 1$. -/
theorem exists_fixedPt_of_antitoneOn_hardyRogersRatio [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {a b c e f : ℝ → ℝ} {T : X → Set X}
    (hHR : IsHardyRogersTypeWith s d a b c e f T)
    (hanti : AntitoneOn (hardyRogersRatio s a b c e f) (Set.Ici 0))
    (hcond :
      IsHUpperSemicontinuous d T ∨
      s * limsup (fun t ↦ c t + e t) (𝓝[>] 0) < 1 ∨
      s * limsup (fun t ↦ b t + f t) (𝓝[>] 0) < 1) :
    ∃ z : X, Function.IsMultivaluedFixedPt T z :=
  exists_fixedPt_of_isUniformHardyRogersTypeWith hd hcomp hHR
    ⟨hardyRogersRatio s a b c e f 0,
      (hardyRogersRatio_nonneg_and_lt_one hd.s_nonneg hHR.2.1 le_rfl).2,
      fun _ ht ↦ hanti Set.self_mem_Ici ht ht⟩
    hcond

/-- Constant-coefficient Hardy--Rogers fixed-point theorem in complete $b$-metric spaces: when
nonnegative constants $a, b, c, e, f \ge 0$ satisfy $a + b + c + 2s\min\{e, f\} < 1$ and
$T : X \to \mathcal{C}(X)$ satisfies the constant-coefficient Hardy--Rogers contractive
inequality, $T$ admits a fixed point whenever $T$ is $h$-upper semicontinuous, $sc + se < 1$, or
$sb + sf < 1$. -/
theorem exists_fixedPt_of_const_hardyRogers [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {a b c e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hsum : a + b + c + 2 * s * min e f < 1) {T : X → Set X}
    (hT : IsNonemptyClosedMap d T)
    (hineq : ∀ x y : X,
      genHausdorffBDist d (T x) (T y) ≤
        ENNReal.ofReal
          (a * d x y + b * BMetric.ptSetDist d x (T x) +
            c * BMetric.ptSetDist d y (T y) +
            e * BMetric.ptSetDist d x (T y) +
            f * BMetric.ptSetDist d y (T x)))
    (hcond : IsHUpperSemicontinuous d T ∨ s * c + s * e < 1 ∨ s * b + s * f < 1) :
    ∃ z : X, Function.IsMultivaluedFixedPt T z := by
  let M : ℝ := a + b + c + e + f
  have hcb : IsHardyRogersCoeffsBound M s
      (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ e) (fun _ ↦ f) := fun _ _ ↦
    ⟨ha, by linarith, hb, by linarith, hc, by linarith, he, by linarith, hf, by linarith, hsum⟩
  have hunif : ∃ γbar < 1, ∀ t ≥ 0,
      hardyRogersRatio s (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ e) (fun _ ↦ f) t ≤ γbar := by
    refine ⟨hardyRogersRatio s (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ e) (fun _ ↦ f) 0,
      (hardyRogersRatio_nonneg_and_lt_one_of_bound hd.s_nonneg hcb le_rfl).2, fun _ _ ↦ ?_⟩
    simp [hardyRogersRatio_def]
  rcases exists_cauchy_limit_of_one_step hd hcomp hT
      (fun t ht ↦ (hardyRogersRatio_nonneg_and_lt_one_of_bound hd.s_nonneg hcb ht).1)
      hunif (fun _ _ hv ↦ hardyRogers_one_step_dist_of_bound hd hT hcb hineq hv) with
    ⟨x, z, hx_mem, hcauchy, hz⟩
  refine ⟨z, mem_fixedPt_of_limsup_ce_or_bf hd hT hcb hineq hx_mem hcauchy hz ?_⟩
  rcases hcond with husc | hce | hbf
  · exact Or.inl husc
  · refine Or.inr (Or.inl ?_)
    rw [limsup_const (c + e)]
    linarith
  · refine Or.inr (Or.inr ?_)
    rw [limsup_const (b + f)]
    linarith

end MainHardyRogers

section Specializations

variable {X : Type*}

private lemma reich_one_step_dist {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {a b c : ℝ → ℝ}
    (hcb : IsHardyRogersCoeffsBound 1 s a b c (fun _ ↦ 0) (fun _ ↦ 0))
    {T : X → Set X} (hT : IsNonemptyClosedMap d T)
    (hineq : hardyRogersInequality d a b c (fun _ ↦ 0) (fun _ ↦ 0) T)
    {u v : X} (hv : v ∈ T u) :
    genHausdorffBDist d (T u) (T v) ≤
      ENNReal.ofReal
        (min ((a (d u v) + b (d u v)) / (1 - c (d u v)))
          ((a (d u v) + c (d u v)) / (1 - b (d u v))) * d u v) := by
  have h1 := hardyRogers_one_step_le_left hd hT hcb hineq hv le_rfl
  have h2 := hardyRogers_one_step_le_left hd hT (isHardyRogersCoeffsBound_symm hcb)
    (hardyRogersInequality_symm hd hineq) hv le_rfl
  simp only [mul_zero, add_zero, sub_zero] at h1 h2
  by_cases hle : (a (d u v) + b (d u v)) / (1 - c (d u v)) ≤
      (a (d u v) + c (d u v)) / (1 - b (d u v))
  · rw [min_eq_left hle]; exact h1
  · rw [min_eq_right (le_of_not_ge hle)]; exact h2

/-- Reich-type multivalued fixed-point theorem in complete $b$-metric spaces: when
$a, b, c : [0, \infty) \to [0, 1)$ satisfy
$\sup_{t \ge 0} \min\left\{\frac{a(t) + b(t)}{1 - c(t)}, \frac{a(t) + c(t)}{1 - b(t)}\right\} < 1$,
and $T : X \to \mathcal{C}(X)$ satisfies
$H(Tx, Ty) \le a(d(x, y)) d(x, y) + b(d(x, y)) D(x, Tx) + c(d(x, y)) D(y, Ty)$, $T$ admits a
fixed point whenever $T$ is $h$-upper semicontinuous, $s \limsup_{t \to 0^+} c(t) < 1$, or
$s \limsup_{t \to 0^+} b(t) < 1$. -/
theorem exists_fixedPt_reich [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {a b c : ℝ → ℝ}
    (hcoeff : ∀ t ≥ 0, 0 ≤ a t ∧ a t < 1 ∧ 0 ≤ b t ∧ b t < 1 ∧ 0 ≤ c t ∧ c t < 1)
    (hunif : ∃ γbar < 1, ∀ t ≥ 0, min ((a t + b t) / (1 - c t)) ((a t + c t) / (1 - b t)) ≤ γbar)
    {T : X → Set X} (hT : IsNonemptyClosedMap d T)
    (hineq : ∀ x y : X,
      genHausdorffBDist d (T x) (T y) ≤
        ENNReal.ofReal
          (a (d x y) * d x y + b (d x y) * BMetric.ptSetDist d x (T x) +
            c (d x y) * BMetric.ptSetDist d y (T y)))
    (hcond :
      IsHUpperSemicontinuous d T ∨
      s * limsup c (𝓝[>] 0) < 1 ∨
      s * limsup b (𝓝[>] 0) < 1) :
    ∃ z : X, Function.IsMultivaluedFixedPt T z := by
  have hsum_lt : ∀ t ≥ 0, a t + b t + c t < 1 := by
    intro t ht
    rcases hcoeff t ht with ⟨_, _, _, hb1, _, hc1⟩
    rcases hunif with ⟨γbar, hγbar_lt, hγbar⟩
    rcases min_lt_iff.mp ((hγbar t ht).trans_lt hγbar_lt) with hlt1 | hlt2
    · rw [div_lt_one (by linarith)] at hlt1; linarith
    · rw [div_lt_one (by linarith)] at hlt2; linarith
  have hHR_coeff : IsHardyRogersCoeffs s a b c (fun _ ↦ 0) (fun _ ↦ 0) := by
    intro t ht
    rcases hcoeff t ht with ⟨ha0, ha1, hb0, hb1, hc0, hc1⟩
    refine ⟨ha0, ha1, hb0, hb1, hc0, hc1, le_rfl, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    simpa using hsum_lt t ht
  have hcb := isHardyRogersCoeffsBound_of_coeffs hHR_coeff
  have hHR_ineq : hardyRogersInequality d a b c (fun _ ↦ 0) (fun _ ↦ 0) T := fun x y ↦ by
    simpa using hineq x y
  have hτ0 : ∀ t ≥ 0, 0 ≤ min ((a t + b t) / (1 - c t)) ((a t + c t) / (1 - b t)) := fun t ht ↦ by
    rcases hcoeff t ht with ⟨ha0, _, hb0, hb1, hc0, hc1⟩
    exact le_min (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  rcases exists_cauchy_limit_of_one_step hd hcomp hT hτ0 hunif
      (fun _ _ hv ↦ reich_one_step_dist hd hcb hT hHR_ineq hv) with
    ⟨x, z, hx_mem, hcauchy, hz⟩
  refine ⟨z, mem_fixedPt_of_limsup_ce_or_bf hd hT hcb hHR_ineq hx_mem hcauchy hz ?_⟩
  simpa only [add_zero] using hcond

/-- Banach-type multivalued fixed-point theorem in complete $b$-metric spaces: when
$\alpha : [0, \infty) \to [0, 1)$ satisfies $\sup_{t \ge 0} \alpha(t) < 1$ and
$H(Tx, Ty) \le \alpha(d(x, y)) d(x, y)$ for all $x, y \in X$, $T$ admits a fixed point. -/
theorem exists_fixedPt_multivalued_banach [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {α : ℝ → ℝ} (hα0 : ∀ t ≥ 0, 0 ≤ α t)
    (hunif : ∃ αbar < 1, ∀ t ≥ 0, α t ≤ αbar)
    {T : X → Set X} (hT : IsNonemptyClosedMap d T)
    (hineq : ∀ x y : X,
      genHausdorffBDist d (T x) (T y) ≤ ENNReal.ofReal (α (d x y) * d x y)) :
    ∃ z : X, Function.IsMultivaluedFixedPt T z := by
  rcases hunif with ⟨αbar, hαbar_lt, hαbar⟩
  refine exists_fixedPt_reich hd hcomp
    (a := α) (b := fun _ ↦ 0) (c := fun _ ↦ 0)
    (fun t ht ↦ ⟨hα0 t ht, (hαbar t ht).trans_lt hαbar_lt, le_rfl, zero_lt_one, le_rfl,
      zero_lt_one⟩)
    ⟨αbar, hαbar_lt, fun t ht ↦ by simpa using hαbar t ht⟩ hT
    (fun x y ↦ by simpa using hineq x y) ?_
  refine Or.inr (Or.inl ?_)
  have hlim : limsup (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) = 0 := limsup_const (0 : ℝ)
  nlinarith [hd.s_nonneg]

private lemma limsup_nhdsGT_le_of_nonneg_le {f : ℝ → ℝ} {B : ℝ}
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hfB : ∀ t ≥ 0, f t ≤ B) :
    limsup f (𝓝[>] 0) ≤ B := by
  have hbdd : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) f := by
    refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hf0 t (le_of_lt ht)
  refine limsup_le_of_le hbdd.isCoboundedUnder_le ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hfB t (le_of_lt ht)

/-- Kannan-type multivalued fixed-point theorem in complete $b$-metric spaces: when
$\alpha : [0, \infty) \to [0, 1/2)$ satisfies $\sup_{t \ge 0} \alpha(t) < 1/2$ and
$H(Tx, Ty) \le \alpha(d(x, y))(D(x, Tx) + D(y, Ty))$, $T$ admits a fixed point whenever $T$ is
$h$-upper semicontinuous, $s \limsup_{t \to 0^+} \alpha(t) < 1$, or $s < 2$. -/
theorem exists_fixedPt_multivalued_kannan [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {α : ℝ → ℝ} (hα0 : ∀ t ≥ 0, 0 ≤ α t)
    (hunif : ∃ αbar < (1 / 2 : ℝ), ∀ t ≥ 0, α t ≤ αbar)
    {T : X → Set X} (hT : IsNonemptyClosedMap d T)
    (hineq : ∀ x y : X,
      genHausdorffBDist d (T x) (T y) ≤
        ENNReal.ofReal
          (α (d x y) * (BMetric.ptSetDist d x (T x) + BMetric.ptSetDist d y (T y))))
    (hcond :
      IsHUpperSemicontinuous d T ∨
      s * limsup α (𝓝[>] 0) < 1 ∨
      s < 2) :
    ∃ z : X, Function.IsMultivaluedFixedPt T z := by
  rcases hunif with ⟨αbar, hαbar_lt, hαbar⟩
  let g := max αbar 0
  have hg0 : 0 ≤ g := le_max_right _ _
  have hg_lt : g < 1 / 2 := max_lt hαbar_lt (by norm_num)
  refine exists_fixedPt_reich hd hcomp
    (a := fun _ ↦ 0) (b := α) (c := α)
    (fun t ht ↦ ⟨le_rfl, zero_lt_one, hα0 t ht, by linarith [hαbar t ht],
      hα0 t ht, by linarith [hαbar t ht]⟩)
    ⟨g / (1 - g), (div_lt_one (by linarith)).mpr (by linarith), fun t ht ↦ ?_⟩ hT
    (fun x y ↦ by
      have heq : 0 * d x y + α (d x y) * BMetric.ptSetDist d x (T x) +
          α (d x y) * BMetric.ptSetDist d y (T y) =
          α (d x y) * (BMetric.ptSetDist d x (T x) + BMetric.ptSetDist d y (T y)) := by ring
      rw [heq]; exact hineq x y) ?_
  · have hα_le : α t ≤ g := (hαbar t ht).trans (le_max_left _ _)
    rw [min_self, zero_add, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hα0 t ht, hg0]
  · rcases hcond with husc | hlim | hs2
    · exact Or.inl husc
    · exact Or.inr (Or.inl hlim)
    · refine Or.inr (Or.inl ?_)
      have hlim_le : limsup α (𝓝[>] 0) ≤ 1 / 2 :=
        limsup_nhdsGT_le_of_nonneg_le hα0 (fun t ht ↦ by linarith [hαbar t ht])
      nlinarith [hd.s_nonneg]

/-- Chatterjea-type multivalued fixed-point theorem in complete $b$-metric spaces: when
$\alpha : [0, \infty) \to [0, \infty)$ satisfies $\sup_{t \ge 0} \alpha(t) < \frac{1}{2s}$ and
$H(Tx, Ty) \le \alpha(d(x, y))(D(x, Ty) + D(y, Tx))$ for all $x, y \in X$, $T$ admits a fixed
point (note that $\sup_{t \ge 0} \alpha(t) < \frac{1}{2s}$ already implies
$\limsup_{t \to 0^+} \alpha(t) < \frac{1}{s}$). -/
theorem exists_fixedPt_multivalued_chatterjea [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {α : ℝ → ℝ} (hα0 : ∀ t ≥ 0, 0 ≤ α t)
    (hunif : ∃ αbar < 1 / (2 * s), ∀ t ≥ 0, α t ≤ αbar)
    {T : X → Set X} (hT : IsNonemptyClosedMap d T)
    (hineq : ∀ x y : X,
      genHausdorffBDist d (T x) (T y) ≤
        ENNReal.ofReal
          (α (d x y) * (BMetric.ptSetDist d x (T y) + BMetric.ptSetDist d y (T x)))) :
    ∃ z : X, Function.IsMultivaluedFixedPt T z := by
  rcases hunif with ⟨αbar, hαbar_lt, hαbar⟩
  let g := max αbar 0
  have h2s_pos : 0 < 2 * s := mul_pos (by norm_num) hd.pos
  have hg0 : 0 ≤ g := le_max_right _ _
  have hg_lt : g < 1 / (2 * s) := max_lt hαbar_lt (div_pos zero_lt_one h2s_pos)
  have hsg_lt_half : s * g < 1 / 2 := by
    have hmul := (lt_div_iff₀ h2s_pos).mp hg_lt; linarith
  have hcoeff : IsHardyRogersCoeffs s (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) α α := by
    intro t ht
    have hα_le : α t ≤ g := (hαbar t ht).trans (le_max_left αbar 0)
    have hα_lt1 : α t < 1 := by nlinarith [hd.one_le]
    refine ⟨le_rfl, zero_lt_one, le_rfl, zero_lt_one, le_rfl, zero_lt_one,
      hα0 t ht, hα_lt1, hα0 t ht, hα_lt1, ?_⟩
    rw [min_self]; nlinarith
  have hHR_ineq : hardyRogersInequality d (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) α α T := fun x y ↦ by
    have heq : 0 * d x y + 0 * BMetric.ptSetDist d x (T x) + 0 * BMetric.ptSetDist d y (T y) +
        α (d x y) * BMetric.ptSetDist d x (T y) + α (d x y) * BMetric.ptSetDist d y (T x) =
        α (d x y) * (BMetric.ptSetDist d x (T y) + BMetric.ptSetDist d y (T x)) := by ring
    rw [heq]; exact hineq x y
  have hHR_unif : ∃ γbar < 1, ∀ t ≥ 0,
      hardyRogersRatio s (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) α α t ≤ γbar := by
    refine ⟨(s * g) / (1 - s * g), (div_lt_one (by linarith)).mpr (by linarith), fun t ht ↦ ?_⟩
    have hα_le : α t ≤ g := (hαbar t ht).trans (le_max_left αbar 0)
    rw [hardyRogersRatio_def]; simp only [le_refl, ↓reduceIte, zero_add, sub_zero]
    rw [div_le_div_iff₀ (by nlinarith [hd.s_nonneg]) (by linarith)]
    nlinarith [hd.s_nonneg, hα0 t ht, hg0]
  refine exists_fixedPt_of_isUniformHardyRogersTypeWith hd hcomp ⟨hT, hcoeff, hHR_ineq⟩ hHR_unif ?_
  refine Or.inr (Or.inl ?_)
  have hlim_le : limsup (fun t ↦ (0 : ℝ) + α t) (𝓝[>] 0) ≤ g :=
    limsup_nhdsGT_le_of_nonneg_le
      (fun t ht ↦ by rw [zero_add]; exact hα0 t ht)
      (fun t ht ↦ by rw [zero_add]; exact (hαbar t ht).trans (le_max_left αbar 0))
  nlinarith [hd.s_nonneg]

end Specializations

section NonVacuityWitnesses

/-- Non-vacuity witness for `exists_fixedPt_of_antitoneOn_hardyRogersRatio` on
$(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$ via $x \mapsto \{\mathrm{discontStepMap}(x)\}$ with
strictly antitone $a(t) = \frac{1}{16(1 + t)}$ and $b = c = 1/16, e = f = 0$. -/
theorem witness_exists_fixedPt_of_antitoneOn_hardyRogersRatio :
    let T : ℝ → Set ℝ := fun x ↦ {BMetric.discontStepMap x}
    let a : ℝ → ℝ := fun t ↦ 1 / (16 * (1 + t))
    let k : ℝ → ℝ := fun _ ↦ 1 / 16
    let z0 : ℝ → ℝ := fun _ ↦ 0
    IsHardyRogersTypeWith 2 BMetric.sqDist a k k z0 z0 T ∧
      AntitoneOn (hardyRogersRatio 2 a k k z0 z0) (Set.Ici 0) ∧
      (IsHUpperSemicontinuous BMetric.sqDist T ∨
        2 * limsup (fun t ↦ k t + z0 t) (𝓝[>] 0) < 1 ∨
        2 * limsup (fun t ↦ k t + z0 t) (𝓝[>] 0) < 1) ∧
      ∃ z : ℝ, Function.IsMultivaluedFixedPt T z := by
  intro T a k z0
  have hd := BMetric.isBMetric_two_sqDist
  have ha_b : ∀ t ≥ 0, 0 ≤ a t ∧ a t ≤ 1 / 16 := fun t ht ↦
    ⟨div_nonneg zero_le_one (by linarith),
      (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)⟩
  have hHR : IsHardyRogersTypeWith 2 BMetric.sqDist a k k z0 z0 T := by
    refine ⟨isNonemptyClosedMap_singleton hd BMetric.discontStepMap, fun t ht ↦ ?_, fun x y ↦ ?_⟩
    · rcases ha_b t ht with ⟨ha0, ha16⟩
      refine ⟨ha0, by linarith, by norm_num, by norm_num, by norm_num, by norm_num,
        le_rfl, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
      simp only [k, z0, min_self, mul_zero, add_zero]; linarith
    · rw [genHausdorffBDist_singleton hd, BMetric.ptSetDist_singleton, BMetric.ptSetDist_singleton,
        BMetric.ptSetDist_singleton, BMetric.ptSetDist_singleton]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk := BMetric.isKannanContraction_two_sqDist_discontStepMap.2.2 x y
      have ha_nn := mul_nonneg (ha_b _ (hd.nonneg x y)).1 (hd.nonneg x y)
      dsimp only [k, z0]; linarith
  have hanti : AntitoneOn (hardyRogersRatio 2 a k k z0 z0) (Set.Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ hle
    simp only [hardyRogersRatio_def, z0, le_refl, ↓reduceIte, mul_zero, add_zero, sub_zero, k]
    have ha_le : a t₂ ≤ a t₁ :=
      (div_le_div_iff₀ (by linarith [Set.mem_Ici.mp ht₂])
        (by linarith [Set.mem_Ici.mp ht₁])).mpr (by linarith)
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hcond : IsHUpperSemicontinuous BMetric.sqDist T ∨
      2 * limsup (fun t ↦ k t + z0 t) (𝓝[>] 0) < 1 ∨
      2 * limsup (fun t ↦ k t + z0 t) (𝓝[>] 0) < 1 :=
    Or.inr (Or.inl (by dsimp only [k, z0]; rw [limsup_const ((1 / 16 : ℝ) + 0)]; norm_num))
  exact ⟨hHR, hanti, hcond,
    exists_fixedPt_of_antitoneOn_hardyRogersRatio hd BMetric.isComplete_sqDist hHR hanti hcond⟩

/-- Non-vacuity witness for `exists_fixedPt_reich` on $(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$
via $x \mapsto \{\mathrm{discontStepMap}(x)\}$ with $a = b = c = 1/16$. -/
theorem witness_exists_fixedPt_reich :
    let T : ℝ → Set ℝ := fun x ↦ {BMetric.discontStepMap x}
    let k : ℝ → ℝ := fun _ ↦ 1 / 16
    (∀ t ≥ 0, 0 ≤ k t ∧ k t < 1 ∧ 0 ≤ k t ∧ k t < 1 ∧ 0 ≤ k t ∧ k t < 1) ∧
      (∃ γbar < 1, ∀ t ≥ 0, min ((k t + k t) / (1 - k t)) ((k t + k t) / (1 - k t)) ≤ γbar) ∧
      IsNonemptyClosedMap BMetric.sqDist T ∧
      (∀ x y : ℝ, genHausdorffBDist BMetric.sqDist (T x) (T y) ≤
        ENNReal.ofReal
          (k (BMetric.sqDist x y) * BMetric.sqDist x y +
            k (BMetric.sqDist x y) * BMetric.ptSetDist BMetric.sqDist x (T x) +
            k (BMetric.sqDist x y) * BMetric.ptSetDist BMetric.sqDist y (T y))) ∧
      (IsHUpperSemicontinuous BMetric.sqDist T ∨
        2 * limsup k (𝓝[>] 0) < 1 ∨ 2 * limsup k (𝓝[>] 0) < 1) ∧
      ∃ z : ℝ, Function.IsMultivaluedFixedPt T z := by
  intro T k
  have hd := BMetric.isBMetric_two_sqDist
  have hcoeff : ∀ t ≥ 0, 0 ≤ k t ∧ k t < 1 ∧ 0 ≤ k t ∧ k t < 1 ∧ 0 ≤ k t ∧ k t < 1 :=
    fun _ _ ↦ by dsimp only [k]; norm_num
  have hunif : ∃ γbar < 1, ∀ t ≥ 0,
      min ((k t + k t) / (1 - k t)) ((k t + k t) / (1 - k t)) ≤ γbar :=
    ⟨2 / 15, by norm_num, fun _ _ ↦ by dsimp only [k]; rw [min_self]; norm_num⟩
  have hT := isNonemptyClosedMap_singleton hd BMetric.discontStepMap
  have hineq : ∀ x y : ℝ, genHausdorffBDist BMetric.sqDist (T x) (T y) ≤
      ENNReal.ofReal (k (BMetric.sqDist x y) * BMetric.sqDist x y +
        k (BMetric.sqDist x y) * BMetric.ptSetDist BMetric.sqDist x (T x) +
        k (BMetric.sqDist x y) * BMetric.ptSetDist BMetric.sqDist y (T y)) := fun x y ↦ by
    rw [genHausdorffBDist_singleton hd, BMetric.ptSetDist_singleton, BMetric.ptSetDist_singleton]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk := BMetric.isKannanContraction_two_sqDist_discontStepMap.2.2 x y
    have hnn := hd.nonneg x y
    dsimp only [k]; linarith
  have hcond : IsHUpperSemicontinuous BMetric.sqDist T ∨
      2 * limsup k (𝓝[>] 0) < 1 ∨ 2 * limsup k (𝓝[>] 0) < 1 :=
    Or.inr (Or.inl (by dsimp only [k]; rw [limsup_const (1 / 16 : ℝ)]; norm_num))
  exact ⟨hcoeff, hunif, hT, hineq, hcond,
    exists_fixedPt_reich hd BMetric.isComplete_sqDist hcoeff hunif hT hineq hcond⟩

/-- Non-vacuity witness for `exists_fixedPt_multivalued_kannan` on
$(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$ via $x \mapsto \{\mathrm{discontStepMap}(x)\}$ with
$\alpha \equiv 1/16$. -/
theorem witness_exists_fixedPt_multivalued_kannan :
    let T : ℝ → Set ℝ := fun x ↦ {BMetric.discontStepMap x}
    let α : ℝ → ℝ := fun _ ↦ 1 / 16
    (∀ t ≥ 0, 0 ≤ α t) ∧ (∃ αbar < (1 / 2 : ℝ), ∀ t ≥ 0, α t ≤ αbar) ∧
      IsNonemptyClosedMap BMetric.sqDist T ∧
      (∀ x y : ℝ, genHausdorffBDist BMetric.sqDist (T x) (T y) ≤
        ENNReal.ofReal (α (BMetric.sqDist x y) *
          (BMetric.ptSetDist BMetric.sqDist x (T x) + BMetric.ptSetDist BMetric.sqDist y (T y)))) ∧
      (IsHUpperSemicontinuous BMetric.sqDist T ∨ 2 * limsup α (𝓝[>] 0) < 1 ∨ (2 : ℝ) < 2) ∧
      ∃ z : ℝ, Function.IsMultivaluedFixedPt T z := by
  intro T α
  have hd := BMetric.isBMetric_two_sqDist
  have hα0 : ∀ t ≥ 0, 0 ≤ α t := fun _ _ ↦ by dsimp only [α]; norm_num
  have hunif : ∃ αbar < (1 / 2 : ℝ), ∀ t ≥ 0, α t ≤ αbar := ⟨1 / 16, by norm_num, fun _ _ ↦ le_rfl⟩
  have hT := isNonemptyClosedMap_singleton hd BMetric.discontStepMap
  have hineq : ∀ x y : ℝ, genHausdorffBDist BMetric.sqDist (T x) (T y) ≤
      ENNReal.ofReal (α (BMetric.sqDist x y) *
        (BMetric.ptSetDist BMetric.sqDist x (T x) + BMetric.ptSetDist BMetric.sqDist y (T y))) :=
    fun x y ↦ by
      rw [genHausdorffBDist_singleton hd, BMetric.ptSetDist_singleton, BMetric.ptSetDist_singleton]
      exact ENNReal.ofReal_le_ofReal (BMetric.isKannanContraction_two_sqDist_discontStepMap.2.2 x y)
  have hcond : IsHUpperSemicontinuous BMetric.sqDist T ∨
      2 * limsup α (𝓝[>] 0) < 1 ∨ (2 : ℝ) < 2 :=
    Or.inr (Or.inl (by dsimp only [α]; rw [limsup_const (1 / 16 : ℝ)]; norm_num))
  exact ⟨hα0, hunif, hT, hineq, hcond,
    exists_fixedPt_multivalued_kannan hd BMetric.isComplete_sqDist hα0 hunif hT hineq hcond⟩

/-- Non-vacuity witness for `exists_fixedPt_multivalued_chatterjea` on
$(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$ via $x \mapsto \{\mathrm{discontStepMap}(x)\}$ with
$\alpha \equiv 1/16$. -/
theorem witness_exists_fixedPt_multivalued_chatterjea :
    let T : ℝ → Set ℝ := fun x ↦ {BMetric.discontStepMap x}
    let α : ℝ → ℝ := fun _ ↦ 1 / 16
    (∀ t ≥ 0, 0 ≤ α t) ∧ (∃ αbar < 1 / (2 * (2 : ℝ)), ∀ t ≥ 0, α t ≤ αbar) ∧
      IsNonemptyClosedMap BMetric.sqDist T ∧
      (∀ x y : ℝ, genHausdorffBDist BMetric.sqDist (T x) (T y) ≤
        ENNReal.ofReal (α (BMetric.sqDist x y) *
          (BMetric.ptSetDist BMetric.sqDist x (T y) + BMetric.ptSetDist BMetric.sqDist y (T x)))) ∧
      ∃ z : ℝ, Function.IsMultivaluedFixedPt T z := by
  intro T α
  have hd := BMetric.isBMetric_two_sqDist
  have hα0 : ∀ t ≥ 0, 0 ≤ α t := fun _ _ ↦ by dsimp only [α]; norm_num
  have hunif : ∃ αbar < 1 / (2 * (2 : ℝ)), ∀ t ≥ 0, α t ≤ αbar :=
    ⟨1 / 16, by norm_num, fun _ _ ↦ le_rfl⟩
  have hT := isNonemptyClosedMap_singleton hd BMetric.discontStepMap
  have hineq : ∀ x y : ℝ, genHausdorffBDist BMetric.sqDist (T x) (T y) ≤
      ENNReal.ofReal (α (BMetric.sqDist x y) *
        (BMetric.ptSetDist BMetric.sqDist x (T y) + BMetric.ptSetDist BMetric.sqDist y (T x))) :=
    fun x y ↦ by
      rw [genHausdorffBDist_singleton hd, BMetric.ptSetDist_singleton, BMetric.ptSetDist_singleton]
      exact ENNReal.ofReal_le_ofReal
        (BMetric.isChatterjeaContraction_two_sqDist_discontStepMap.2.2 x y)
  exact ⟨hα0, hunif, hT, hineq,
    exists_fixedPt_multivalued_chatterjea hd BMetric.isComplete_sqDist hα0 hunif hT hineq⟩

end NonVacuityWitnesses

end Papers.arxiv_2608_13286
