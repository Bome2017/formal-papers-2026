module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Gonzalez-Carriedo, Kiko Kawamura,
   Jonathan Leung, R. Dániel Prokaj, "On the revolving structure of the Lévy dragon and its
   linear transforms", arXiv:2606.05565, https://arxiv.org/abs/2606.05565. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05565.LinearTransforms
public import Papers.arxiv_2606_05565.SymmetryAxis

/-!
# Geometric Characterization of Revolving Digit Counts for Linear Transforms of the Lévy Dragon

This module formalizes the geometric characterization of the revolving digit count
$d \in \{4, 5, 8\}$ of non-singular affine images $S(\Lambda) = \lambda \Lambda + \tau$
($\lambda \neq 0$) of the Lévy dragon $\Lambda$, together with an explicit counterexample and sharp
repair for the $d = 4$ case and concrete non-degenerate witnesses in all three regimes.

## Main declarations

- `transformedSymmetryAxis`, `isReflectionAxis_transformedSymmetryAxis`,
  `isReflectionAxis_transformed_iff`, `zero_mem_transformedSymmetryAxis_iff`: unique reflection
  symmetry axis of $S(\Lambda)$ as the perpendicular bisector of $\tau$ and $\lambda + \tau$, and
  criterion $\|\tau\| = \|\lambda + \tau\|$ for passing through the origin.
- `zero_mem_transformedSymmetryAxis_of_digitCount_eq_four`,
  `zero_mem_of_isReflectionAxis_of_digitCount_eq_four`,
  `exists_isReflectionAxis_zero_mem_of_digitCount_eq_four`: forward implication showing that when
  $d = 4$, the reflection symmetry axis of $S(\Lambda)$ passes through $0$.
- `IsQuarterTurnPair`, `digitCount_eq_four_iff_isQuarterTurnPair`,
  `digitCount_eq_four_iff_geometric`, `digitCount_eq_four_iff_quarterTurn`: sharp geometric
  equivalence for $d = 4$ requiring both origin crossing of the symmetry axis and quarter- or
  half-turn alignment $\tau \in \{i(\lambda + \tau), -(\lambda + \tau), -i(\lambda + \tau)\}$.
- `not_digitCount_eq_four_translation_counterexample`,
  `not_forall_digitCount_eq_four_of_zero_mem_axis`,
  `not_forall_digitCount_eq_four_of_exists_axis`: explicit pure-translation counterexample
  $(\lambda, \tau) = (1, -1/2 + i)$ refuting the unguarded converse for $d = 4$.
- `digitCount_eq_five_iff_zero_fixedPt`, `digitCount_one_zero`, `transformedF0_one_zero_zero`:
  exact geometric equivalence for $d = 5$ in terms of fixed points of $\widehat{f}_0$ or
  $\widehat{f}_1$ at $0$, instantiated on the original Lévy dragon ($\lambda = 1$, $\tau = 0$).
- `digitCount_eq_eight_iff_geometric`, `revolving_geometric_classification`: sharp geometric
  characterization for $d = 8$ and unified three-case classification theorem.
- `witness_four_digits`, `witness_four_digits_translated`, `witness_five_digits`,
  `witness_eight_digits_axis_zero`, `witness_eight_digits_general`: non-degenerate intended-domain
  witnesses for all three revolving digit regimes.

## Source correspondence

- Section 3 (Geometric characterization of linear transformations):
  `transformedSymmetryAxis`, `isReflectionAxis_transformedSymmetryAxis`,
  `isReflectionAxis_transformed_iff`, `zero_mem_transformedSymmetryAxis_iff`,
  `zero_mem_transformedSymmetryAxis_of_digitCount_eq_four`,
  `zero_mem_of_isReflectionAxis_of_digitCount_eq_four`,
  `exists_isReflectionAxis_zero_mem_of_digitCount_eq_four`,
  `IsQuarterTurnPair`, `digitCount_eq_four_iff_geometric`, `digitCount_eq_four_iff_quarterTurn`,
  `digitCount_eq_five_iff_zero_fixedPt`, `digitCount_one_zero`,
  `digitCount_eq_eight_iff_geometric`, `revolving_geometric_classification`.
-/

@[expose] public section

namespace Papers.arxiv_2606_05565

section SymmetryAxisOfTransformedDragon

open Set

private lemma dist_sq_eq_re_im (z w : ℂ) :
    dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]
  ring

/-- The reflection symmetry axis of the transformed Lévy dragon $S(\Lambda)$ for
$S(z) = \lambda z + \tau$, defined as the perpendicular bisector of the fixed points $\tau$ and
$\lambda + \tau$ of $\widehat{f}_0$ and $\widehat{f}_1$. -/
def transformedSymmetryAxis (lam tau : ℂ) : Set ℂ :=
  bisectorLine tau (lam + tau)

/-- Definitional equality for `transformedSymmetryAxis`. -/
lemma transformedSymmetryAxis_def (lam tau : ℂ) :
    transformedSymmetryAxis lam tau = bisectorLine tau (lam + tau) :=
  rfl

/-- Membership characterization for `transformedSymmetryAxis`. -/
@[simp, grind =]
lemma mem_transformedSymmetryAxis_iff {lam tau z : ℂ} :
    z ∈ transformedSymmetryAxis lam tau ↔ dist z tau = dist z (lam + tau) := by
  rw [transformedSymmetryAxis_def, mem_bisectorLine_iff]

/-- Existence of a reflection symmetry axis: for $\lambda \neq 0$, `transformedSymmetryAxis lam tau`
is a reflection symmetry axis of $S(\Lambda)$. -/
theorem isReflectionAxis_transformedSymmetryAxis {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    IsReflectionAxis (transformedSymmetryAxis lam tau) (affineMap lam tau '' levyDragon) := by
  rw [affineMap_def, transformedSymmetryAxis_def]
  exact (isReflectionAxis_image_mul_add_levyDragon_iff hlam tau _).mpr rfl

/-- Uniqueness of the reflection symmetry axis of $S(\Lambda)$ for $\lambda \neq 0$: a subset
$L \subseteq \mathbb{C}$ is a reflection symmetry axis of $S(\Lambda)$ iff
$L = \mathrm{transformedSymmetryAxis}\,\lambda\,\tau$. -/
theorem isReflectionAxis_transformed_iff {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) (L : Set ℂ) :
    IsReflectionAxis L (affineMap lam tau '' levyDragon) ↔
      L = transformedSymmetryAxis lam tau := by
  rw [affineMap_def, transformedSymmetryAxis_def]
  exact isReflectionAxis_image_mul_add_levyDragon_iff hlam tau L

/-- The symmetry axis of $S(\Lambda)$ passes through $0$ iff the fixed points $\tau$ and
$\lambda + \tau$ are equidistant from $0$: $\|\tau\| = \|\lambda + \tau\|$. -/
theorem zero_mem_transformedSymmetryAxis_iff (lam tau : ℂ) :
    (0 : ℂ) ∈ transformedSymmetryAxis lam tau ↔ ‖tau‖ = ‖lam + tau‖ := by
  rw [transformedSymmetryAxis_def, zero_mem_bisectorLine_iff]

/-- For $\lambda \neq 0$, $S(\Lambda)$ admits a reflection symmetry axis containing $0$ iff
$0 \in \mathrm{transformedSymmetryAxis}\,\lambda\,\tau$. -/
lemma exists_isReflectionAxis_zero_mem_iff {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    (∃ L : Set ℂ, IsReflectionAxis L (affineMap lam tau '' levyDragon) ∧ (0 : ℂ) ∈ L) ↔
      (0 : ℂ) ∈ transformedSymmetryAxis lam tau := by
  constructor
  · rintro ⟨L, hL, h0⟩
    rw [(isReflectionAxis_transformed_iff hlam tau L).mp hL] at h0
    exact h0
  · intro h0
    exact ⟨transformedSymmetryAxis lam tau, isReflectionAxis_transformedSymmetryAxis hlam tau, h0⟩

/-- For $\lambda \neq 0$, every reflection symmetry axis of $S(\Lambda)$ contains $0$ iff
$0 \in \mathrm{transformedSymmetryAxis}\,\lambda\,\tau$. -/
lemma forall_isReflectionAxis_zero_mem_iff {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    (∀ L : Set ℂ, IsReflectionAxis L (affineMap lam tau '' levyDragon) → (0 : ℂ) ∈ L) ↔
      (0 : ℂ) ∈ transformedSymmetryAxis lam tau := by
  constructor
  · intro h
    exact h _ (isReflectionAxis_transformedSymmetryAxis hlam tau)
  · intro h0 L hL
    rw [(isReflectionAxis_transformed_iff hlam tau L).mp hL]
    exact h0

end SymmetryAxisOfTransformedDragon

section GeometricCharacterizationFourDigits

open Set

/-- Forward implication of the four-digit characterization: if $\lambda \neq 0$ and the revolving
structure of $S(\Lambda)$ has $d = 4$ distinct digits, then its reflection symmetry axis passes
through the origin. -/
theorem zero_mem_transformedSymmetryAxis_of_digitCount_eq_four {lam : ℂ} (hlam : lam ≠ 0)
    {tau : ℂ} (hd : digitCount lam tau = 4) :
    (0 : ℂ) ∈ transformedSymmetryAxis lam tau :=
  (zero_mem_transformedSymmetryAxis_iff lam tau).mpr
    (norm_lam_add_tau_eq_norm_tau_of_digitCount_eq_four hlam hd).symm

/-- If $\lambda \neq 0$, $L$ is the reflection symmetry axis of $S(\Lambda)$, and $d = 4$, then
$0 \in L$. -/
theorem zero_mem_of_isReflectionAxis_of_digitCount_eq_four {lam : ℂ} (hlam : lam ≠ 0)
    {tau : ℂ} {L : Set ℂ} (hL : IsReflectionAxis L (affineMap lam tau '' levyDragon))
    (hd : digitCount lam tau = 4) :
    (0 : ℂ) ∈ L :=
  (forall_isReflectionAxis_zero_mem_iff hlam tau).mpr
    (zero_mem_transformedSymmetryAxis_of_digitCount_eq_four hlam hd) L hL

/-- Existential form of the forward implication for $d = 4$: if $\lambda \neq 0$ and
$d = 4$, then $S(\Lambda)$ has a reflection symmetry axis passing through $0$. -/
theorem exists_isReflectionAxis_zero_mem_of_digitCount_eq_four {lam : ℂ} (hlam : lam ≠ 0)
    {tau : ℂ} (hd : digitCount lam tau = 4) :
    ∃ L : Set ℂ, IsReflectionAxis L (affineMap lam tau '' levyDragon) ∧ (0 : ℂ) ∈ L :=
  (exists_isReflectionAxis_zero_mem_iff hlam tau).mpr
    (zero_mem_transformedSymmetryAxis_of_digitCount_eq_four hlam hd)

/-- Two distinct nonzero complex numbers $a, b \in \mathbb{C}$ form a quarter-turn or half-turn pair
centered at the origin if $\|a\| = \|b\|$ (so $0$ lies on the perpendicular bisector of $a$ and $b$)
and either $a + b = 0$ or $\mathrm{Re}(\overline{a} b) = 0$ (so the angle at $0$ between $a$ and $b$
is $\pi$ or $\pm \pi / 2$). -/
def IsQuarterTurnPair (a b : ℂ) : Prop :=
  a ≠ 0 ∧ b ≠ a ∧ ‖a‖ = ‖b‖ ∧ (a + b = 0 ∨ Complex.re (star a * b) = 0)

/-- Definitional equality for `IsQuarterTurnPair`. -/
lemma isQuarterTurnPair_def (a b : ℂ) :
    IsQuarterTurnPair a b =
      (a ≠ 0 ∧ b ≠ a ∧ ‖a‖ = ‖b‖ ∧ (a + b = 0 ∨ Complex.re (star a * b) = 0)) :=
  rfl

/-- Simp characterization of `IsQuarterTurnPair`. -/
@[simp, grind =]
lemma isQuarterTurnPair_iff {a b : ℂ} :
    IsQuarterTurnPair a b ↔
      a ≠ 0 ∧ b ≠ a ∧ ‖a‖ = ‖b‖ ∧ (a + b = 0 ∨ Complex.re (star a * b) = 0) :=
  Iff.rfl

private lemma star_mul_self_eq_norm_sq (a : ℂ) :
    star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm]
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp
    ring

private lemma norm_sq_star_mul (a b : ℂ) :
    (star a * b).re ^ 2 + (star a * b).im ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
  have h1 : (star a * b).re ^ 2 + (star a * b).im ^ 2 = ‖star a * b‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, norm_mul, norm_star]

/-- Algebraic equivalence for `IsQuarterTurnPair`: two complex numbers satisfy `IsQuarterTurnPair`
iff $b \neq a$ and $a = i^k b$ for some $k \in \{1, 2, 3\}$. -/
theorem isQuarterTurnPair_iff_exists_k (a b : ℂ) :
    IsQuarterTurnPair a b ↔
      b ≠ a ∧ ∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) ∧ a = Complex.I ^ k * b := by
  constructor
  · rintro ⟨ha0, hba, hnorm, horth⟩
    refine ⟨hba, ?_⟩
    rcases horth with hsum | hre
    · refine ⟨2, Or.inr (Or.inl rfl), ?_⟩
      rw [Complex.I_sq]
      linear_combination hsum
    · have him_sq : (star a * b).im ^ 2 = (‖a‖ ^ 2) ^ 2 := by
        have h := norm_sq_star_mul a b
        rw [hre, ← hnorm] at h
        nlinarith
      have hprod : star a * b = Complex.I * (((star a * b).im : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [hre]
          simp
        · simp
      have ha_star_ne : star a ≠ 0 := star_ne_zero.mpr ha0
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
      · have hb : b = Complex.I * a := by
          have hmul : star a * b = star a * (Complex.I * a) := by
            rw [hprod, him, ← star_mul_self_eq_norm_sq a]
            ring
          exact mul_left_cancel₀ ha_star_ne hmul
        refine ⟨3, Or.inr (Or.inr rfl), ?_⟩
        rw [I_pow_three, hb]
        calc
          a = -(Complex.I ^ 2) * a := by rw [Complex.I_sq]; ring
          _ = -Complex.I * (Complex.I * a) := by ring
      · have hb : b = -Complex.I * a := by
          have hmul : star a * b = star a * (-Complex.I * a) := by
            rw [hprod, him, Complex.ofReal_neg, ← star_mul_self_eq_norm_sq a]
            ring
          exact mul_left_cancel₀ ha_star_ne hmul
        refine ⟨1, Or.inl rfl, ?_⟩
        rw [pow_one, hb]
        calc
          a = -(Complex.I ^ 2) * a := by rw [Complex.I_sq]; ring
          _ = Complex.I * (-Complex.I * a) := by ring
  · rintro ⟨hba, k, hk_mem, hk_eq⟩
    have hnorm : ‖a‖ = ‖b‖ := by
      rw [hk_eq, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have ha0 : a ≠ 0 := by
      intro ha
      have hb0 : ‖b‖ = 0 := by rw [← hnorm, ha, norm_zero]
      exact hba ((norm_eq_zero.mp hb0).trans ha.symm)
    refine isQuarterTurnPair_iff.mpr ⟨ha0, hba, hnorm, ?_⟩
    rcases hk_mem with rfl | rfl | rfl
    · refine Or.inr ?_
      rw [hk_eq, pow_one, star_mul, Complex.star_def, Complex.conj_I]
      simp
      ring
    · refine Or.inl ?_
      rw [hk_eq, Complex.I_sq]
      ring
    · refine Or.inr ?_
      rw [hk_eq, I_pow_three, star_mul, star_neg, Complex.star_def, Complex.conj_I]
      simp
      ring

/-- Sharp characterization of $d = 4$ using `IsQuarterTurnPair`: for $\lambda \neq 0$,
`digitCount lam tau = 4` iff `IsQuarterTurnPair tau (lam + tau)`. -/
theorem digitCount_eq_four_iff_isQuarterTurnPair {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    digitCount lam tau = 4 ↔ IsQuarterTurnPair tau (lam + tau) := by
  have hba : lam + tau ≠ tau := by
    intro h
    exact hlam (add_right_cancel (h.trans (zero_add tau).symm))
  rw [isQuarterTurnPair_iff_exists_k]
  constructor
  · intro hd
    refine ⟨hba, ?_⟩
    rcases exists_k_mem_one_two_three_of_digitCount_eq_four hlam hd with ⟨k, hk_mem, hk_eq⟩
    exact ⟨k, hk_mem, by rw [add_comm lam tau]; exact hk_eq⟩
  · rintro ⟨_, k, hk_mem, hk_eq⟩
    exact (digitCount_eq_four_iff hlam tau).mpr ⟨k, hk_eq.symm⟩

/-- Repaired sharp geometric characterization for $d = 4$: for $\lambda \neq 0$, the revolving
structure of $S(\Lambda)$ has $4$ distinct digits iff its reflection symmetry axis passes through
$0$ and the fixed points $\tau, \lambda + \tau$ satisfy $\tau + (\lambda + \tau) = 0$ or
$\mathrm{Re}(\overline{\tau}(\lambda + \tau)) = 0$. -/
theorem digitCount_eq_four_iff_geometric {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    digitCount lam tau = 4 ↔
      (0 : ℂ) ∈ transformedSymmetryAxis lam tau ∧
        (tau + (lam + tau) = 0 ∨ Complex.re (star tau * (lam + tau)) = 0) := by
  rw [digitCount_eq_four_iff_isQuarterTurnPair hlam tau, isQuarterTurnPair_iff,
    zero_mem_transformedSymmetryAxis_iff]
  constructor
  · rintro ⟨_, _, hnorm, horth⟩
    exact ⟨hnorm, horth⟩
  · rintro ⟨hnorm, horth⟩
    have hba : lam + tau ≠ tau := by
      intro h
      exact hlam (add_right_cancel (h.trans (zero_add tau).symm))
    have htau0 : tau ≠ 0 := by
      intro h0
      rw [h0, norm_zero, add_zero] at hnorm
      exact hlam (norm_eq_zero.mp hnorm.symm)
    exact ⟨htau0, hba, hnorm, horth⟩

/-- Quarter-turn formulation of the sharp $d = 4$ characterization: for $\lambda \neq 0$,
`digitCount lam tau = 4` iff $0 \in \mathrm{transformedSymmetryAxis}\,\lambda\,\tau$ and
$\tau = i^k(\lambda + \tau)$ for some $k \in \{1, 2, 3\}$. -/
theorem digitCount_eq_four_iff_quarterTurn {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    digitCount lam tau = 4 ↔
      (0 : ℂ) ∈ transformedSymmetryAxis lam tau ∧
        (∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) ∧ tau = Complex.I ^ k * (lam + tau)) := by
  rw [digitCount_eq_four_iff_isQuarterTurnPair hlam tau, isQuarterTurnPair_iff_exists_k]
  constructor
  · rintro ⟨_, hk⟩
    refine ⟨(zero_mem_transformedSymmetryAxis_iff lam tau).mpr ?_, hk⟩
    rcases hk with ⟨k, _, hk_eq⟩
    conv_lhs => rw [hk_eq]
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  · rintro ⟨_, hk⟩
    refine ⟨?_, hk⟩
    intro h
    exact hlam (add_right_cancel (h.trans (zero_add tau).symm))

end GeometricCharacterizationFourDigits

section ConverseCounterexamples

open Set

/-- Explicit calculation of the reflection symmetry axis for the pure translation
$(\lambda, \tau) = (1, -1/2 + i)$: it is the imaginary axis $\{z \in \mathbb{C} \mid
\mathrm{Re}(z) = 0\}$, which passes through the origin. -/
theorem transformedSymmetryAxis_translation_counterexample_eq :
    transformedSymmetryAxis 1 (-(1 / 2) + Complex.I) = {z : ℂ | z.re = 0} := by
  ext z
  rw [mem_transformedSymmetryAxis_iff, Set.mem_ofPred_eq,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_re_im, dist_sq_eq_re_im]
  have h1re : (-(1 / 2) + Complex.I : ℂ).re = -(1 / 2) := by simp
  have h1im : (-(1 / 2) + Complex.I : ℂ).im = 1 := by simp
  have h2re : (1 + (-(1 / 2) + Complex.I) : ℂ).re = 1 / 2 := by
    simp
    norm_num
  have h2im : (1 + (-(1 / 2) + Complex.I) : ℂ).im = 1 := by simp
  rw [h1re, h1im, h2re, h2im]
  constructor <;> intro h <;> linarith

/-- Explicit pure-translation counterexample to the unguarded converse of the four-digit
characterization: for $(\lambda, \tau) = (1, -1/2 + i)$, the reflection symmetry axis passes
through $0$, yet `digitCount = 8 ≠ 4`. -/
theorem not_digitCount_eq_four_translation_counterexample :
    (1 : ℂ) ≠ 0 ∧
      (0 : ℂ) ∈ transformedSymmetryAxis 1 (-(1 / 2) + Complex.I) ∧
      (∀ L : Set ℂ,
        IsReflectionAxis L (affineMap 1 (-(1 / 2) + Complex.I) '' levyDragon) →
          (0 : ℂ) ∈ L) ∧
      digitCount 1 (-(1 / 2) + Complex.I) = 8 ∧
      digitCount 1 (-(1 / 2) + Complex.I) ≠ 4 := by
  have h0 : (0 : ℂ) ∈ transformedSymmetryAxis 1 (-(1 / 2) + Complex.I) := by
    rw [transformedSymmetryAxis_translation_counterexample_eq, Set.mem_ofPred_eq,
      Complex.zero_re]
  have hall : ∀ L : Set ℂ,
      IsReflectionAxis L (affineMap 1 (-(1 / 2) + Complex.I) '' levyDragon) → (0 : ℂ) ∈ L :=
    (forall_isReflectionAxis_zero_mem_iff one_ne_zero (-(1 / 2) + Complex.I)).mpr h0
  have hnk : ¬ ∃ k : ℕ, Complex.I ^ k * (1 + (-(1 / 2) + Complex.I)) = -(1 / 2) + Complex.I := by
    rintro ⟨k, hk⟩
    rw [i_pow_eq_zmod_val k] at hk
    have hk_lt : (k : ZMod 4).val < 4 := ZMod.val_lt (k : ZMod 4)
    interval_cases hval : (k : ZMod 4).val
    · have hre := congr_arg Complex.re hk
      simp at hre
    · have hre := congr_arg Complex.re hk
      simp at hre
    · have him := congr_arg Complex.im hk
      simp at him
      norm_num at him
    · have hre := congr_arg Complex.re hk
      rw [I_pow_three] at hre
      simp at hre
      norm_num at hre
  have ht0 : (-(1 / 2) + Complex.I : ℂ) ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp at him
  have htl : (-(1 / 2) + Complex.I : ℂ) ≠ -1 := by
    intro h
    have him := congr_arg Complex.im h
    simp at him
  have hd8 : digitCount 1 (-(1 / 2) + Complex.I) = 8 :=
    (digitCount_eq_eight_iff one_ne_zero (-(1 / 2) + Complex.I)).mpr ⟨hnk, ht0, htl⟩
  exact ⟨one_ne_zero, h0, hall, hd8, by omega⟩

/-- Refutation of the unguarded converse of the four-digit characterization in terms of
`transformedSymmetryAxis`. -/
theorem not_forall_digitCount_eq_four_of_zero_mem_axis :
    ¬ ∀ lam tau : ℂ, lam ≠ 0 →
      (0 : ℂ) ∈ transformedSymmetryAxis lam tau → digitCount lam tau = 4 := by
  intro hall
  rcases not_digitCount_eq_four_translation_counterexample with ⟨h1, h0, _, _, hne⟩
  exact hne (hall 1 (-(1 / 2) + Complex.I) h1 h0)

/-- Refutation of the unguarded converse of the four-digit characterization in terms of the
existence of a reflection symmetry axis passing through $0$. -/
theorem not_forall_digitCount_eq_four_of_exists_axis :
    ¬ ∀ lam tau : ℂ, lam ≠ 0 →
      (∃ L : Set ℂ, IsReflectionAxis L (affineMap lam tau '' levyDragon) ∧ (0 : ℂ) ∈ L) →
        digitCount lam tau = 4 := by
  intro hall
  rcases not_digitCount_eq_four_translation_counterexample with ⟨h1, h0, _, _, hne⟩
  exact hne (hall 1 (-(1 / 2) + Complex.I) h1
    ((exists_isReflectionAxis_zero_mem_iff h1 (-(1 / 2) + Complex.I)).mpr h0))

end ConverseCounterexamples

section FiveAndEightDigitsAndClassification

/-- Geometric characterization of $d = 5$: for $\lambda \neq 0$, the revolving structure of
$S(\Lambda)$ has $5$ distinct digits iff $0$ is a fixed point of $\widehat{f}_0$ or
$\widehat{f}_1$. -/
theorem digitCount_eq_five_iff_zero_fixedPt {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    digitCount lam tau = 5 ↔
      Function.IsFixedPt (transformedF0 lam tau) 0 ∨
        Function.IsFixedPt (transformedF1 lam tau) 0 := by
  rw [digitCount_eq_five_iff hlam tau, isFixedPt_transformedF0_iff, isFixedPt_transformedF1_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (add_neg_cancel lam).symm
  · rintro (h0 | h1)
    · exact Or.inl h0.symm
    · exact Or.inr (eq_neg_of_add_eq_zero_right h1.symm)

/-- The original Lévy dragon ($\lambda = 1$, $\tau = 0$) has $d = 5$ revolving digits. -/
theorem digitCount_one_zero : digitCount 1 0 = 5 :=
  (digitCount_eq_five_iff one_ne_zero 0).mpr (Or.inl rfl)

/-- For $\lambda = 1$, $\tau = 0$, the origin $0$ is a fixed point of `transformedF0 1 0`. -/
theorem transformedF0_one_zero_zero : transformedF0 1 0 0 = 0 :=
  transformedF0_fixedPoint 1 0

/-- `Function.IsFixedPt` form of `transformedF0_one_zero_zero`. -/
theorem isFixedPt_transformedF0_one_zero : Function.IsFixedPt (transformedF0 1 0) 0 :=
  (isFixedPt_transformedF0_iff 1 0 0).mpr rfl

/-- Sharp geometric characterization of $d = 8$: for $\lambda \neq 0$, the revolving structure of
$S(\Lambda)$ has $8$ distinct digits iff neither the $d = 4$ aligned-axis condition nor the $d = 5$
origin-fixed-point condition holds. -/
theorem digitCount_eq_eight_iff_geometric {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    digitCount lam tau = 8 ↔
      ¬ ((0 : ℂ) ∈ transformedSymmetryAxis lam tau ∧
          (tau + (lam + tau) = 0 ∨ Complex.re (star tau * (lam + tau)) = 0)) ∧
        ¬ (Function.IsFixedPt (transformedF0 lam tau) 0 ∨
            Function.IsFixedPt (transformedF1 lam tau) 0) := by
  have hcases := digitCount_cases hlam tau
  have h4 := digitCount_eq_four_iff_geometric hlam tau
  have h5 := digitCount_eq_five_iff_zero_fixedPt hlam tau
  constructor
  · intro hd
    refine ⟨?_, ?_⟩
    · rw [← h4]
      omega
    · rw [← h5]
      omega
  · rintro ⟨hn4, hn5⟩
    rw [← h4] at hn4
    rw [← h5] at hn5
    omega

/-- Unified sharp geometric classification of the revolving digit count $d$ of $S(\Lambda)$ for
every non-singular affine map $S(z) = \lambda z + \tau$ ($\lambda \neq 0$). -/
theorem revolving_geometric_classification {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    (digitCount lam tau = 4 ∨ digitCount lam tau = 5 ∨ digitCount lam tau = 8) ∧
      (digitCount lam tau = 4 ↔
        (0 : ℂ) ∈ transformedSymmetryAxis lam tau ∧
          (tau + (lam + tau) = 0 ∨ Complex.re (star tau * (lam + tau)) = 0)) ∧
      (digitCount lam tau = 5 ↔
        Function.IsFixedPt (transformedF0 lam tau) 0 ∨
          Function.IsFixedPt (transformedF1 lam tau) 0) ∧
      (digitCount lam tau = 8 ↔
        ¬ ((0 : ℂ) ∈ transformedSymmetryAxis lam tau ∧
            (tau + (lam + tau) = 0 ∨ Complex.re (star tau * (lam + tau)) = 0)) ∧
          ¬ (Function.IsFixedPt (transformedF0 lam tau) 0 ∨
              Function.IsFixedPt (transformedF1 lam tau) 0)) :=
  ⟨digitCount_cases hlam tau,
    digitCount_eq_four_iff_geometric hlam tau,
    digitCount_eq_five_iff_zero_fixedPt hlam tau,
    digitCount_eq_eight_iff_geometric hlam tau⟩

end FiveAndEightDigitsAndClassification

section IntendedDomainWitnesses

/-- Non-degenerate $d = 4$ witness for the translated Lévy dragon ($\lambda = 1$,
$\tau = -(1 - i)/2$): the symmetry axis passes through $0$, $\tau = i(\lambda + \tau)$,
`digitCount = 4`, and the transformed attractor admits a revolving structure with the same revolving
pattern as $\Lambda$. -/
theorem witness_four_digits :
    (1 : ℂ) ≠ 0 ∧
      (0 : ℂ) ∈ transformedSymmetryAxis 1 (-(1 - Complex.I) / 2) ∧
      (-(1 - Complex.I) / 2 : ℂ) = Complex.I * (1 + -(1 - Complex.I) / 2) ∧
      IsQuarterTurnPair (-(1 - Complex.I) / 2) (1 + -(1 - Complex.I) / 2) ∧
      digitCount 1 (-(1 - Complex.I) / 2) = 4 ∧
      HasRevolvingStructure (affineMap 1 (-(1 - Complex.I) / 2) '' levyDragon)
        (1 + Complex.I) (transformedDigitSet 1 (-(1 - Complex.I) / 2))
        (transformedLabeledDigraph 1 (-(1 - Complex.I) / 2)) ∧
      SameRevolvingPattern levyDragon (1 + Complex.I) levyDigitSet levyLabeledDigraph
        (affineMap 1 (-(1 - Complex.I) / 2) '' levyDragon) (1 + Complex.I)
        (transformedDigitSet 1 (-(1 - Complex.I) / 2))
        (transformedLabeledDigraph 1 (-(1 - Complex.I) / 2)) := by
  have hrot : (-(1 - Complex.I) / 2 : ℂ) = Complex.I * (1 + -(1 - Complex.I) / 2) := by
    calc
      (-(1 - Complex.I) / 2 : ℂ)
          = (Complex.I + Complex.I ^ 2) / 2 := by rw [Complex.I_sq]; ring
      _ = Complex.I * (1 + -(1 - Complex.I) / 2) := by ring
  exact ⟨one_ne_zero,
    zero_mem_transformedSymmetryAxis_of_digitCount_eq_four one_ne_zero digitCount_translated,
    hrot,
    (digitCount_eq_four_iff_isQuarterTurnPair one_ne_zero _).mp digitCount_translated,
    digitCount_translated,
    hasRevolvingStructure_transformed one_ne_zero _,
    sameRevolvingPattern_levyDragon_transformed one_ne_zero _⟩

/-- Translated-IFS witness for $d = 4$, connecting `translatedS '' levyDragon` directly to its
$4$-element digit set `{1, i, -1, -i}` and shared revolving pattern with $\Lambda$. -/
theorem witness_four_digits_translated :
    translatedS = affineMap 1 (-(1 - Complex.I) / 2) ∧
      digitCount 1 (-(1 - Complex.I) / 2) = 4 ∧
      HasRevolvingStructure (translatedS '' levyDragon) (1 + Complex.I)
        translatedDigitSet translatedLabeledDigraph ∧
      SameRevolvingPattern levyDragon (1 + Complex.I) levyDigitSet levyLabeledDigraph
        (translatedS '' levyDragon) (1 + Complex.I)
        translatedDigitSet translatedLabeledDigraph :=
  ⟨translatedS_def, digitCount_translated, hasRevolvingStructure_translated,
    sameRevolvingPattern_levyDragon_translated⟩

/-- Non-degenerate $d = 5$ witness on the original Lévy dragon ($\lambda = 1$, $\tau = 0$):
$0$ is a fixed point of $\widehat{f}_0$, the symmetry axis misses $0$, `digitCount = 5`, and
$S(\Lambda) = \Lambda$ carries the revolving structure and pattern. -/
theorem witness_five_digits :
    (1 : ℂ) ≠ 0 ∧
      affineMap 1 0 '' levyDragon = levyDragon ∧
      Function.IsFixedPt (transformedF0 1 0) 0 ∧
      (0 : ℂ) ∉ transformedSymmetryAxis 1 0 ∧
      digitCount 1 0 = 5 ∧
      HasRevolvingStructure (affineMap 1 0 '' levyDragon) (1 + Complex.I)
        (transformedDigitSet 1 0) (transformedLabeledDigraph 1 0) ∧
      SameRevolvingPattern levyDragon (1 + Complex.I) levyDigitSet levyLabeledDigraph
        (affineMap 1 0 '' levyDragon) (1 + Complex.I)
        (transformedDigitSet 1 0) (transformedLabeledDigraph 1 0) := by
  have hid : affineMap 1 0 '' levyDragon = levyDragon := by
    rw [affineMap_def]
    simp only [one_mul, add_zero, Set.image_id']
  have hnot0 : (0 : ℂ) ∉ transformedSymmetryAxis 1 0 := by
    intro h
    rw [zero_mem_transformedSymmetryAxis_iff, add_zero, norm_zero, norm_one] at h
    exact zero_ne_one h
  exact ⟨one_ne_zero, hid, isFixedPt_transformedF0_one_zero, hnot0, digitCount_one_zero,
    hasRevolvingStructure_transformed one_ne_zero 0,
    sameRevolvingPattern_levyDragon_transformed one_ne_zero 0⟩

/-- Non-degenerate $d = 8$ witness with origin-crossing symmetry axis ($\lambda = 1$,
$\tau = -1/2 + i$): `digitCount = 8` alongside `HasRevolvingStructure` and
`SameRevolvingPattern`. -/
theorem witness_eight_digits_axis_zero :
    (1 : ℂ) ≠ 0 ∧
      (0 : ℂ) ∈ transformedSymmetryAxis 1 (-(1 / 2) + Complex.I) ∧
      digitCount 1 (-(1 / 2) + Complex.I) = 8 ∧
      HasRevolvingStructure (affineMap 1 (-(1 / 2) + Complex.I) '' levyDragon) (1 + Complex.I)
        (transformedDigitSet 1 (-(1 / 2) + Complex.I))
        (transformedLabeledDigraph 1 (-(1 / 2) + Complex.I)) ∧
      SameRevolvingPattern levyDragon (1 + Complex.I) levyDigitSet levyLabeledDigraph
        (affineMap 1 (-(1 / 2) + Complex.I) '' levyDragon) (1 + Complex.I)
        (transformedDigitSet 1 (-(1 / 2) + Complex.I))
        (transformedLabeledDigraph 1 (-(1 / 2) + Complex.I)) := by
  rcases not_digitCount_eq_four_translation_counterexample with ⟨h1, h0, _, hd8, _⟩
  exact ⟨h1, h0, hd8,
    hasRevolvingStructure_transformed one_ne_zero (-(1 / 2) + Complex.I),
    sameRevolvingPattern_levyDragon_transformed one_ne_zero (-(1 / 2) + Complex.I)⟩

/-- Non-degenerate general-position $d = 8$ witness with scaling and translation ($\lambda = 2$,
$\tau = 3 + 5i$): the symmetry axis avoids $0$, neither $\widehat{f}_0$ nor $\widehat{f}_1$ fixes
$0$, `digitCount = 8`, and $S(\Lambda)$ shares the revolving pattern of $\Lambda$. -/
theorem witness_eight_digits_general :
    (2 : ℂ) ≠ 0 ∧
      (0 : ℂ) ∉ transformedSymmetryAxis 2 (3 + 5 * Complex.I) ∧
      ¬ Function.IsFixedPt (transformedF0 2 (3 + 5 * Complex.I)) 0 ∧
      ¬ Function.IsFixedPt (transformedF1 2 (3 + 5 * Complex.I)) 0 ∧
      digitCount 2 (3 + 5 * Complex.I) = 8 ∧
      HasRevolvingStructure (affineMap 2 (3 + 5 * Complex.I) '' levyDragon) (1 + Complex.I)
        (transformedDigitSet 2 (3 + 5 * Complex.I))
        (transformedLabeledDigraph 2 (3 + 5 * Complex.I)) ∧
      SameRevolvingPattern levyDragon (1 + Complex.I) levyDigitSet levyLabeledDigraph
        (affineMap 2 (3 + 5 * Complex.I) '' levyDragon) (1 + Complex.I)
        (transformedDigitSet 2 (3 + 5 * Complex.I))
        (transformedLabeledDigraph 2 (3 + 5 * Complex.I)) := by
  have hnot0 : (0 : ℂ) ∉ transformedSymmetryAxis 2 (3 + 5 * Complex.I) := by
    intro h
    rw [zero_mem_transformedSymmetryAxis_iff] at h
    have hsq : ‖(3 + 5 * Complex.I : ℂ)‖ ^ 2 = ‖(2 + (3 + 5 * Complex.I) : ℂ)‖ ^ 2 :=
      congrArg (· ^ 2) h
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
    simp at hsq
    norm_num at hsq
  have hnf0 : ¬ Function.IsFixedPt (transformedF0 2 (3 + 5 * Complex.I)) 0 := by
    rw [isFixedPt_transformedF0_iff]
    intro h
    have him := congr_arg Complex.im h
    simp at him
  have hnf1 : ¬ Function.IsFixedPt (transformedF1 2 (3 + 5 * Complex.I)) 0 := by
    rw [isFixedPt_transformedF1_iff]
    intro h
    have him := congr_arg Complex.im h
    simp at him
  have hd8 : digitCount 2 (3 + 5 * Complex.I) = 8 := by
    refine (digitCount_eq_eight_iff_geometric two_ne_zero (3 + 5 * Complex.I)).mpr ⟨?_, ?_⟩
    · exact fun h ↦ hnot0 h.1
    · rintro (h | h)
      · exact hnf0 h
      · exact hnf1 h
  exact ⟨two_ne_zero, hnot0, hnf0, hnf1, hd8,
    hasRevolvingStructure_transformed two_ne_zero (3 + 5 * Complex.I),
    sameRevolvingPattern_levyDragon_transformed two_ne_zero (3 + 5 * Complex.I)⟩

end IntendedDomainWitnesses

end Papers.arxiv_2606_05565
