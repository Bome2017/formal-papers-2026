module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari M. Srivastava, Pradip Das, Firdoshi
   Parveen, "Sharp Bounds for Higher-Order Schippers Functionals Associated with Lune and Bean
   Domains", arXiv:2608.06667, https://arxiv.org/abs/2608.06667. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact

/-!
# Choi–Kim–Sugawa Maximum Formula on the Closed Unit Disk

For real parameters $A, B, C \in \mathbb{R}$, this module formalizes under standard Lean axioms
the exact maximum over the closed unit disk $\overline{\mathbb{D}} = \{z \in \mathbb{C} :
|z| \le 1\}$ of the penalized quadratic modulus functional
$$z \longmapsto |A + B z + C z^2| + 1 - |z|^2,$$
together with its boundary maximum over the unit circle $\partial\mathbb{D} = \{z \in \mathbb{C} :
|z| = 1\}$ when $A C < 0$. This sharp extremal formula is originally due to J. H. Choi, Y. C. Kim,
and T. Sugawa, *A general approach to the Fekete–Szegö problem*, J. Math. Soc. Japan **59** (2007),
no. 3, 707–727.

## Main declarations

* `Papers.arxiv_2608_06667.choiKimSugawaObj`: the objective functional
  $z \mapsto \|A + B z + C z^2\| + 1 - \|z\|^2$ on $\mathbb{C}$.
* `Papers.arxiv_2608_06667.choiKimSugawaMax`: the maximum $Y(A, B, C)$ of
  `choiKimSugawaObj A B C` over `Metric.closedBall (0 : ℂ) 1`.
* `Papers.arxiv_2608_06667.choiKimSugawaBoundary`: the three-branch boundary value $R(A, B, C)$
  attained on the unit circle when $A C < 0$.
* `Papers.arxiv_2608_06667.isGreatest_choiKimSugawaObj`: compactness proof that
  `choiKimSugawaMax A B C` is the greatest element of the image on the closed unit disk.
* `Papers.arxiv_2608_06667.isGreatest_sphere_choiKimSugawaObj`: identification of
  `choiKimSugawaBoundary A B C` as the greatest element on the unit circle when $A C < 0$.
* `Papers.arxiv_2608_06667.choiKimSugawaBoundary_le_unconstrained`: universal upper bound
  $R(A, B, C) \le (|C| + |A|) \sqrt{1 - B^2 / (4 A C)}$ for $A C < 0$.
* `Papers.arxiv_2608_06667.choiKimSugawaMax_of_mul_nonneg`: explicit two-branch formula for
  $Y(A, B, C)$ when $0 \le A C$.
* `Papers.arxiv_2608_06667.choiKimSugawaMax_of_mul_neg`: explicit three-branch formula for
  $Y(A, B, C)$ when $A C < 0$.

## Source correspondence

* `\label{L2}`: `choiKimSugawaObj`, `choiKimSugawaMax`, `choiKimSugawaBoundary`,
  `choiKimSugawaMax_of_mul_nonneg`, and `choiKimSugawaMax_of_mul_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06667

/-! ### Objective Functional, Attained Disk Maximum, and Boundary Formula -/

/-- The Choi–Kim–Sugawa objective functional $z \mapsto \|A + B z + C z^2\| + 1 - \|z\|^2$ for
real parameters $A, B, C \in \mathbb{R}$ and $z \in \mathbb{C}$. -/
noncomputable def choiKimSugawaObj (A B C : ℝ) (z : ℂ) : ℝ :=
  ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2

/-- Function-level unfolding of `choiKimSugawaObj`. -/
theorem choiKimSugawaObj_def (A B C : ℝ) :
    choiKimSugawaObj A B C =
      fun z ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem choiKimSugawaObj_apply (A B C : ℝ) (z : ℂ) :
    choiKimSugawaObj A B C z = ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 := by
  rfl

/-- The Choi–Kim–Sugawa maximum $Y(A, B, C) = \sup_{|z| \le 1} (\|A + B z + C z^2\| + 1 - \|z\|^2)$
over the closed unit disk in $\mathbb{C}$. -/
noncomputable def choiKimSugawaMax (A B C : ℝ) : ℝ :=
  sSup (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1)

/-- Unfolding lemma for `choiKimSugawaMax`. -/
theorem choiKimSugawaMax_def (A B C : ℝ) :
    choiKimSugawaMax A B C = sSup (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1) := by
  rfl

/-- The Choi–Kim–Sugawa unit-circle boundary value $R(A, B, C)$ for real parameters
$A, B, C \in \mathbb{R}$. -/
noncomputable def choiKimSugawaBoundary (A B C : ℝ) : ℝ :=
  if |C| * (|B| + 4 * |A|) ≤ |A * B| then
    |A| + |B| - |C|
  else if |A * B| ≤ |C| * (|B| - 4 * |A|) then
    -|A| + |B| + |C|
  else
    (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))

/-- Unfolding lemma for `choiKimSugawaBoundary`. -/
theorem choiKimSugawaBoundary_def (A B C : ℝ) :
    choiKimSugawaBoundary A B C =
      if |C| * (|B| + 4 * |A|) ≤ |A * B| then
        |A| + |B| - |C|
      else if |A * B| ≤ |C| * (|B| - 4 * |A|) then
        -|A| + |B| + |C|
      else
        (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
  rfl

/-! ### Continuity, Compactness, and Variational Characterization -/

/-- For any real parameters $A, B, C$, the objective `choiKimSugawaObj A B C` is continuous on
$\mathbb{C}$. -/
theorem continuous_choiKimSugawaObj (A B C : ℝ) : Continuous (choiKimSugawaObj A B C) := by
  rw [choiKimSugawaObj_def]
  fun_prop

/-- The supremum `choiKimSugawaMax A B C` is the greatest element of the image of the closed unit
disk under `choiKimSugawaObj A B C`. -/
theorem isGreatest_choiKimSugawaObj (A B C : ℝ) :
    IsGreatest (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1)
      (choiKimSugawaMax A B C) := by
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩
    (continuous_choiKimSugawaObj A B C).continuousOn
  have hgreat : IsGreatest (choiKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1)
      (choiKimSugawaObj A B C z₀) :=
    ⟨⟨z₀, hz₀, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩
  rwa [choiKimSugawaMax_def, hgreat.csSup_eq]

/-- Any point $z \in \mathbb{C}$ in the closed unit disk $\|z\| \le 1$ satisfies
`choiKimSugawaObj A B C z ≤ choiKimSugawaMax A B C`. -/
theorem choiKimSugawaObj_le_choiKimSugawaMax {A B C : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    choiKimSugawaObj A B C z ≤ choiKimSugawaMax A B C :=
  (isGreatest_choiKimSugawaObj A B C).2 ⟨z, by simpa using hz, rfl⟩

/-- Direct upper bound on $\|A + B z + C z^2\| + 1 - \|z\|^2$ by `choiKimSugawaMax A B C` for
$\|z\| \le 1$. -/
theorem norm_quadratic_add_one_sub_sq_le_choiKimSugawaMax {A B C : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ choiKimSugawaMax A B C :=
  choiKimSugawaObj_le_choiKimSugawaMax hz

/-- The maximum `choiKimSugawaMax A B C` is attained at some $z \in \mathbb{C}$ with $\|z\| \le 1$.
-/
theorem exists_norm_le_one_choiKimSugawaObj_eq (A B C : ℝ) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ choiKimSugawaObj A B C z = choiKimSugawaMax A B C := by
  obtain ⟨z, hz, hval⟩ := (isGreatest_choiKimSugawaObj A B C).1
  exact ⟨z, by simpa using hz, hval⟩

/-- Variational characterization of `choiKimSugawaMax A B C`: it equals $M$ if and only if $M$
bounds `choiKimSugawaObj A B C z` above for all $\|z\| \le 1$ and is attained at some $\|z\| \le 1$.
-/
theorem choiKimSugawaMax_eq_iff {A B C M : ℝ} :
    choiKimSugawaMax A B C = M ↔
      (∀ z : ℂ, ‖z‖ ≤ 1 → choiKimSugawaObj A B C z ≤ M) ∧
        ∃ z : ℂ, ‖z‖ ≤ 1 ∧ choiKimSugawaObj A B C z = M := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨fun z hz ↦ choiKimSugawaObj_le_choiKimSugawaMax hz,
      exists_norm_le_one_choiKimSugawaObj_eq A B C⟩
  · rintro ⟨hub, z₀, hz₀, rfl⟩
    obtain ⟨z₁, hz₁, hval⟩ := exists_norm_le_one_choiKimSugawaObj_eq A B C
    exact le_antisymm (by linarith [hub z₁ hz₁]) (choiKimSugawaObj_le_choiKimSugawaMax hz₀)

/-! ### Parameter Symmetries and Boundary Properties -/

/-- Simultaneous negation of $(A, B, C)$ leaves `choiKimSugawaObj` unchanged at every $z$. -/
theorem choiKimSugawaObj_neg_neg_neg (A B C : ℝ) (z : ℂ) :
    choiKimSugawaObj (-A) (-B) (-C) z = choiKimSugawaObj A B C z := by
  have hneg : ((-A : ℝ) : ℂ) + ((-B : ℝ) : ℂ) * z + ((-C : ℝ) : ℂ) * z ^ 2 =
      -((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2) := by push_cast; ring
  rw [choiKimSugawaObj_apply, choiKimSugawaObj_apply, hneg, norm_neg]

/-- Negating the linear coefficient $B$ conjugates `choiKimSugawaObj` by $z \mapsto -z$. -/
theorem choiKimSugawaObj_neg_mid (A B C : ℝ) (z : ℂ) :
    choiKimSugawaObj A (-B) C z = choiKimSugawaObj A B C (-z) := by
  have hmid : (A : ℂ) + ((-B : ℝ) : ℂ) * z + (C : ℂ) * z ^ 2 =
      (A : ℂ) + (B : ℂ) * (-z) + (C : ℂ) * (-z) ^ 2 := by push_cast; ring
  rw [choiKimSugawaObj_apply, choiKimSugawaObj_apply, hmid, norm_neg]

/-- Simultaneous negation of $(A, B, C)$ leaves `choiKimSugawaMax` invariant. -/
theorem choiKimSugawaMax_neg_neg_neg (A B C : ℝ) :
    choiKimSugawaMax (-A) (-B) (-C) = choiKimSugawaMax A B C := by
  rw [choiKimSugawaMax_eq_iff]
  obtain ⟨z₀, hz₀, hval⟩ := exists_norm_le_one_choiKimSugawaObj_eq A B C
  exact ⟨fun z hz ↦ (choiKimSugawaObj_neg_neg_neg A B C z).trans_le
    (choiKimSugawaObj_le_choiKimSugawaMax hz),
    z₀, hz₀, (choiKimSugawaObj_neg_neg_neg A B C z₀).trans hval⟩

/-- Negating the linear coefficient $B$ leaves `choiKimSugawaMax` invariant. -/
theorem choiKimSugawaMax_neg_mid (A B C : ℝ) :
    choiKimSugawaMax A (-B) C = choiKimSugawaMax A B C := by
  rw [choiKimSugawaMax_eq_iff]
  obtain ⟨z₀, hz₀, hval⟩ := exists_norm_le_one_choiKimSugawaObj_eq A B C
  exact ⟨fun z hz ↦ (choiKimSugawaObj_neg_mid A B C z).trans_le
    (choiKimSugawaObj_le_choiKimSugawaMax (by simpa using hz)),
    -z₀, by simpa using hz₀, by rw [choiKimSugawaObj_neg_mid, neg_neg, hval]⟩

/-- Simultaneous negation of $(A, B, C)$ leaves `choiKimSugawaBoundary` invariant. -/
theorem choiKimSugawaBoundary_neg_neg_neg (A B C : ℝ) :
    choiKimSugawaBoundary (-A) (-B) (-C) = choiKimSugawaBoundary A B C := by
  have hab : |(-A) * (-B)| = |A * B| := by rw [neg_mul_neg]
  have hac : 4 * (-A) * (-C) = 4 * A * C := by ring
  simp only [choiKimSugawaBoundary_def, abs_neg, hab, neg_sq, hac]

/-- Negating the linear coefficient $B$ leaves `choiKimSugawaBoundary` invariant. -/
theorem choiKimSugawaBoundary_neg_mid (A B C : ℝ) :
    choiKimSugawaBoundary A (-B) C = choiKimSugawaBoundary A B C := by
  have hab : |A * (-B)| = |A * B| := by rw [mul_neg, abs_neg]
  simp only [choiKimSugawaBoundary_def, abs_neg, hab, neg_sq]

/-- First branch of `choiKimSugawaBoundary`: when $|C|(|B| + 4|A|) \le |A B|$, the boundary value
equals $|A| + |B| - |C|$. -/
theorem choiKimSugawaBoundary_of_le_first {A B C : ℝ}
    (h : |C| * (|B| + 4 * |A|) ≤ |A * B|) :
    choiKimSugawaBoundary A B C = |A| + |B| - |C| := by
  rw [choiKimSugawaBoundary_def]
  split_ifs
  rfl

/-- Second branch of `choiKimSugawaBoundary` when $A C < 0$: the condition
$|A B| \le |C|(|B| - 4|A|)$ automatically excludes $|C|(|B| + 4|A|) \le |A B|$ and yields
$-|A| + |B| + |C|$. -/
theorem choiKimSugawaBoundary_eq_second_of_mul_neg {A B C : ℝ} (hAC : A * C < 0)
    (h : |A * B| ≤ |C| * (|B| - 4 * |A|)) :
    choiKimSugawaBoundary A B C = -|A| + |B| + |C| := by
  have hA : 0 < |A| := abs_pos.mpr (fun h0 ↦ by simp [h0] at hAC)
  have hC : 0 < |C| := abs_pos.mpr (fun h0 ↦ by simp [h0] at hAC)
  rw [choiKimSugawaBoundary_def]
  split_ifs with h1
  · exfalso; nlinarith
  · rfl

/-- Third (interior-angle) branch of `choiKimSugawaBoundary`: when neither endpoint inequality
holds, the boundary value equals $(|C| + |A|) \sqrt{1 - B^2 / (4 A C)}$. -/
theorem choiKimSugawaBoundary_of_lt {A B C : ℝ}
    (h1 : |A * B| < |C| * (|B| + 4 * |A|)) (h2 : |C| * (|B| - 4 * |A|) < |A * B|) :
    choiKimSugawaBoundary A B C =
      (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
  rw [choiKimSugawaBoundary_def]
  split_ifs with hc1 hc2
  · linarith
  · linarith
  · rfl

/-- Universal upper bound on `choiKimSugawaBoundary A B C` when $A C < 0$: across all three
branches, `choiKimSugawaBoundary A B C` never exceeds $(|C| + |A|) \sqrt{1 - B^2 / (4 A C)}$. -/
theorem choiKimSugawaBoundary_le_unconstrained {A B C : ℝ} (hAC : A * C < 0) :
    choiKimSugawaBoundary A B C ≤ (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
  have hac_abs : |A| * |C| = -(A * C) := by rw [← abs_mul, abs_of_neg hAC]
  have h4pos : 0 < 4 * |A| * |C| := by linarith
  have hA_ne : |A| ≠ 0 := fun h0 ↦ by simp [h0] at h4pos
  have hC_ne : |C| ≠ 0 := fun h0 ↦ by simp [h0] at h4pos
  have hrad_eq : 1 - B ^ 2 / (4 * A * C) = 1 + |B| ^ 2 / (4 * |A| * |C|) := by
    have h4 : 4 * A * C = -(4 * |A| * |C|) := by linarith
    rw [sq_abs, h4]; ring
  have hrad_nn : 0 ≤ 1 - B ^ 2 / (4 * A * C) := by rw [hrad_eq]; positivity
  have hrhs_sq : ((|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) ^ 2 =
      (|C| + |A|) ^ 2 * (1 + |B| ^ 2 / (4 * |A| * |C|)) := by
    rw [mul_pow, Real.sq_sqrt hrad_nn, hrad_eq]
  have hbound : ∀ x : ℝ, (x = |A| + |B| - |C| ∨ x = -|A| + |B| + |C|) →
      x ≤ (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
    intro x hx
    have hsq : x ^ 2 ≤ ((|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) ^ 2 := by
      rw [hrhs_sq]
      suffices hmul : 4 * |A| * |C| * x ^ 2 ≤
          4 * |A| * |C| * ((|C| + |A|) ^ 2 * (1 + |B| ^ 2 / (4 * |A| * |C|))) by nlinarith
      have hexp : 4 * |A| * |C| * ((|C| + |A|) ^ 2 * (1 + |B| ^ 2 / (4 * |A| * |C|))) =
          (|C| + |A|) ^ 2 * (4 * |A| * |C| + |B| ^ 2) := by field_simp [hA_ne, hC_ne]
      rw [hexp]
      rcases hx with rfl | rfl
      · nlinarith [sq_nonneg (4 * |A| * |C| - |B| * (|A| - |C|))]
      · nlinarith [sq_nonneg (4 * |A| * |C| - |B| * (|C| - |A|))]
    have hrhs_nn : 0 ≤ (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by positivity
    nlinarith [abs_le.mp (sq_le_sq.mp hsq), le_abs_self x]
  rw [choiKimSugawaBoundary_def]
  split_ifs
  · exact hbound _ (Or.inl rfl)
  · exact hbound _ (Or.inr rfl)
  · exact le_rfl

/-! ### Nonnegative Product Case ($0 \le A C$) -/

private theorem choiKimSugawaObj_ofReal_nonneg {A B C r : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 ≤ r) :
    choiKimSugawaObj A B C (r : ℂ) = 1 + A + B * r - (1 - C) * r ^ 2 := by
  have hpoly_nn : 0 ≤ A + B * r + C * r ^ 2 := by positivity
  have hcast : (A : ℂ) + (B : ℂ) * (r : ℂ) + (C : ℂ) * (r : ℂ) ^ 2 =
      ((A + B * r + C * r ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [choiKimSugawaObj_apply, hcast, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hpoly_nn, Real.norm_of_nonneg hr]
  ring

private theorem choiKimSugawaMax_of_nonneg_triple {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    choiKimSugawaMax A B C =
      if 2 * (1 - C) ≤ B then A + B + C else 1 + A + B ^ 2 / (4 * (1 - C)) := by
  have hupper : ∀ z : ℂ, choiKimSugawaObj A B C z ≤ 1 + A + B * ‖z‖ - (1 - C) * ‖z‖ ^ 2 := by
    intro z
    have ht1 := norm_add_le ((A : ℂ) + (B : ℂ) * z) ((C : ℂ) * z ^ 2)
    have ht2 := norm_add_le (A : ℂ) ((B : ℂ) * z)
    have hnA : ‖(A : ℂ)‖ = A := by rw [Complex.norm_real, Real.norm_of_nonneg hA]
    have hnB : ‖(B : ℂ) * z‖ = B * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hB]
    have hnC : ‖(C : ℂ) * z ^ 2‖ = C * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hC]
    rw [choiKimSugawaObj_apply]; linarith
  rw [choiKimSugawaMax_eq_iff]
  split_ifs with hcond
  · refine ⟨fun z hz ↦ ?_, ⟨1, by simp, ?_⟩⟩
    · have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
      have hq := hupper z
      by_cases hC1 : 1 ≤ C
      · have h1 : 0 ≤ (1 - ‖z‖ ^ 2) * (C - 1) := mul_nonneg (by nlinarith) (by linarith)
        nlinarith
      · have h1 : (1 - C) * (1 + ‖z‖) ≤ 2 * (1 - C) := by nlinarith
        have h2 : 0 ≤ (1 - ‖z‖) * (B - (1 - C) * (1 + ‖z‖)) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
    · have h1 := choiKimSugawaObj_ofReal_nonneg hA hB hC zero_le_one
      norm_num at h1 ⊢; linarith
  · push Not at hcond
    have h1C : 0 < 1 - C := by linarith
    refine ⟨fun z _ ↦ ?_, ?_⟩
    · have hq := hupper z
      have hcomp : 1 + A + B ^ 2 / (4 * (1 - C)) - (1 + A + B * ‖z‖ - (1 - C) * ‖z‖ ^ 2) =
          (1 - C) * (‖z‖ - B / (2 * (1 - C))) ^ 2 := by field_simp [h1C.ne']; ring
      have hsq : 0 ≤ (1 - C) * (‖z‖ - B / (2 * (1 - C))) ^ 2 := by positivity
      linarith
    · let r₀ : ℝ := B / (2 * (1 - C))
      have hr₀_nn : 0 ≤ r₀ := by positivity
      have hr₀_le : r₀ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      refine ⟨(r₀ : ℂ), by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_nn]; exact hr₀_le, ?_⟩
      rw [choiKimSugawaObj_ofReal_nonneg hA hB hC hr₀_nn]
      dsimp [r₀]; field_simp [h1C.ne']; ring

/-- Explicit formula for `choiKimSugawaMax A B C` when $0 \le A C$:
if $2 (1 - |C|) \le |B|$, the maximum is $|A| + |B| + |C|$; if $|B| < 2 (1 - |C|)$, the maximum
is $1 + |A| + B^2 / (4 (1 - |C|))$. -/
theorem choiKimSugawaMax_of_mul_nonneg {A B C : ℝ} (hAC : 0 ≤ A * C) :
    choiKimSugawaMax A B C =
      if 2 * (1 - |C|) ≤ |B| then |A| + |B| + |C|
      else 1 + |A| + B ^ 2 / (4 * (1 - |C|)) := by
  have hB_red : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ c →
      choiKimSugawaMax a b c =
        if 2 * (1 - |c|) ≤ |b| then |a| + |b| + |c|
        else 1 + |a| + b ^ 2 / (4 * (1 - |c|)) := by
    intro a b c ha hc
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
      exact choiKimSugawaMax_of_nonneg_triple ha hb hc
    · rw [← choiKimSugawaMax_neg_mid, choiKimSugawaMax_of_nonneg_triple ha (neg_nonneg.mpr hb) hc,
        abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg hc, neg_sq]
  rcases mul_nonneg_iff.mp hAC with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · exact hB_red A B C hA hC
  · rw [← choiKimSugawaMax_neg_neg_neg,
      hB_red (-A) (-B) (-C) (neg_nonneg.mpr hA) (neg_nonneg.mpr hC)]
    simp only [abs_neg, neg_sq]

/-- Boundary-attained branch of `choiKimSugawaMax_of_mul_nonneg` when $0 \le A C$ and
$2 (1 - |C|) \le |B|$. -/
theorem choiKimSugawaMax_eq_of_mul_nonneg_of_le {A B C : ℝ} (hAC : 0 ≤ A * C)
    (hB : 2 * (1 - |C|) ≤ |B|) :
    choiKimSugawaMax A B C = |A| + |B| + |C| := by
  rw [choiKimSugawaMax_of_mul_nonneg hAC]
  split_ifs
  rfl

/-- Interior-attained branch of `choiKimSugawaMax_of_mul_nonneg` when $0 \le A C$ and
$|B| < 2 (1 - |C|)$. -/
theorem choiKimSugawaMax_eq_of_mul_nonneg_of_lt {A B C : ℝ} (hAC : 0 ≤ A * C)
    (hB : |B| < 2 * (1 - |C|)) :
    choiKimSugawaMax A B C = 1 + |A| + B ^ 2 / (4 * (1 - |C|)) := by
  rw [choiKimSugawaMax_of_mul_nonneg hAC]
  split_ifs with h
  · linarith
  · rfl

/-! ### Polar-Cosine Reduction for Opposite-Sign Terms ($A > 0$, $B \ge 0$, $C = -c < 0$) -/

private def polarQuad (A B c r t : ℝ) : ℝ :=
  (A + c * r ^ 2) ^ 2 + B ^ 2 * r ^ 2 + 2 * B * r * (A - c * r ^ 2) * t -
    4 * A * c * r ^ 2 * t ^ 2

private theorem norm_sq_eq_polarQuad_of_re {A B c r t : ℝ} {z : ℂ}
    (hr : ‖z‖ = r) (hre : z.re = r * t) :
    ‖(A : ℂ) + (B : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 = polarQuad A B c r t := by
  have hy_sq : z.im ^ 2 = r ^ 2 - (r * t) ^ 2 := by
    have hns := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hr, hre] at hns; linarith
  let w : ℂ := (A : ℂ) + (B : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2
  change ‖w‖ ^ 2 = polarQuad A B c r t
  have hw_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    have hns := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at hns; linarith
  have hw_re : w.re = A + B * z.re - c * (z.re ^ 2 - z.im ^ 2) := by simp [w, sq]; ring
  have hw_im : w.im = z.im * (B - 2 * c * z.re) := by simp [w, sq]; ring
  rw [hw_sq, hw_re, hw_im, mul_pow, hy_sq, hre]
  unfold polarQuad; ring

private theorem exists_mem_Icc_norm_sq_eq_polarQuad (A B c : ℝ) (z : ℂ) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖(A : ℂ) + (B : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 = polarQuad A B c ‖z‖ t := by
  by_cases hz : ‖z‖ = 0
  · refine ⟨0, by norm_num, ?_⟩
    rw [norm_eq_zero.mp hz]
    exact norm_sq_eq_polarQuad_of_re (by simp) (by simp)
  · have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    rcases abs_le.mp (Complex.abs_re_le_norm z) with ⟨hl, hu⟩
    refine ⟨z.re / ‖z‖, ⟨(le_div_iff₀ hpos).mpr (by linarith),
      (div_le_iff₀ hpos).mpr (by linarith)⟩,
      norm_sq_eq_polarQuad_of_re rfl (by field_simp [hpos.ne'])⟩

private theorem exists_complex_norm_eq_polarQuad {r t : ℝ} (hr : 0 ≤ r)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (A B c : ℝ) :
    ∃ z : ℂ, ‖z‖ = r ∧
      ‖(A : ℂ) + (B : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 = polarQuad A B c r t := by
  rcases ht with ⟨ht1, ht2⟩
  let z : ℂ := ⟨r * t, r * Real.sqrt (1 - t ^ 2)⟩
  have hnorm_sq : ‖z‖ ^ 2 = r ^ 2 := by
    have hns := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at hns
    have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    nlinarith
  have hnorm : ‖z‖ = r := by
    have h1 := congrArg Real.sqrt hnorm_sq
    rwa [Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq hr] at h1
  exact ⟨z, hnorm, norm_sq_eq_polarQuad_of_re hnorm rfl⟩

private theorem add_sub_sq_nonneg_of_le {A B c r : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hr : 0 ≤ r) (hcond : 4 * A * c * r ≤ B * (A - c * r ^ 2)) :
    0 ≤ A - c * r ^ 2 + B * r := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hr0 : r = 0 := by nlinarith [mul_pos hA hc]
    subst hr0; linarith
  · have hnn : 0 ≤ B * (A - c * r ^ 2) := le_trans (by positivity) hcond
    have hAc : 0 ≤ A - c * r ^ 2 := nonneg_of_mul_nonneg_right hnn hBpos
    nlinarith [mul_nonneg hB hr]

private theorem polarQuad_le_at_one {A B c r t : ℝ} (hA : 0 < A) (hc : 0 < c) (hr : 0 ≤ r)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hcond : 4 * A * c * r ≤ B * (A - c * r ^ 2)) :
    polarQuad A B c r t ≤ (A - c * r ^ 2 + B * r) ^ 2 := by
  rcases ht with ⟨ht1, ht2⟩
  have hid : (A - c * r ^ 2 + B * r) ^ 2 - polarQuad A B c r t =
      2 * r * (1 - t) * (B * (A - c * r ^ 2) - 2 * A * c * r * (1 + t)) := by
    unfold polarQuad; ring
  have hfac1 : 0 ≤ 2 * r * (1 - t) := mul_nonneg (by positivity) (by linarith)
  have hfac2 : 0 ≤ B * (A - c * r ^ 2) - 2 * A * c * r * (1 + t) := by
    have hacr : 0 ≤ 2 * A * c * r := by positivity
    nlinarith
  linarith [mul_nonneg hfac1 hfac2]

private theorem sub_add_sq_nonneg_of_le {A B c r : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hr : 0 < r) (hcond : 4 * A * c * r ≤ B * (c * r ^ 2 - A)) :
    0 ≤ c * r ^ 2 - A + B * r := by
  have h4pos : 0 < 4 * A * c * r := by positivity
  have hpos : 0 < B * (c * r ^ 2 - A) := lt_of_lt_of_le h4pos hcond
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · simp at hpos
  · have hcA : 0 < c * r ^ 2 - A := pos_of_mul_pos_right hpos hB
    nlinarith

private theorem polarQuad_le_at_neg_one {A B c r t : ℝ} (hA : 0 < A) (hc : 0 < c) (hr : 0 < r)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hcond : 4 * A * c * r ≤ B * (c * r ^ 2 - A)) :
    polarQuad A B c r t ≤ (c * r ^ 2 - A + B * r) ^ 2 := by
  rcases ht with ⟨ht1, ht2⟩
  have hid : (c * r ^ 2 - A + B * r) ^ 2 - polarQuad A B c r t =
      2 * r * (1 + t) * (B * (c * r ^ 2 - A) - 2 * A * c * r * (1 - t)) := by
    unfold polarQuad; ring
  have hfac1 : 0 ≤ 2 * r * (1 + t) := mul_nonneg (by positivity) (by linarith)
  have hfac2 : 0 ≤ B * (c * r ^ 2 - A) - 2 * A * c * r * (1 - t) := by
    have hacr : 0 ≤ 2 * A * c * r := by positivity
    nlinarith
  linarith [mul_nonneg hfac1 hfac2]

private theorem polarQuad_le_unconstrained {A B c r t : ℝ} (hA : 0 < A) (hc : 0 < c) :
    polarQuad A B c r t ≤
      ((A + c * r ^ 2) * Real.sqrt (1 + B ^ 2 / (4 * A * c))) ^ 2 := by
  have h4pos : 0 < 4 * A * c := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  suffices hmul : 4 * A * c * polarQuad A B c r t ≤
      4 * A * c * ((A + c * r ^ 2) ^ 2 * (1 + B ^ 2 / (4 * A * c))) by nlinarith
  have hId : 4 * A * c * ((A + c * r ^ 2) ^ 2 * (1 + B ^ 2 / (4 * A * c))) -
      4 * A * c * polarQuad A B c r t = (B * (A - c * r ^ 2) - 4 * A * c * r * t) ^ 2 := by
    unfold polarQuad; field_simp [h4pos.ne']; ring
  nlinarith [sq_nonneg (B * (A - c * r ^ 2) - 4 * A * c * r * t)]

private theorem polarQuad_eq_unconstrained_at_vertex {A B c r : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hr : 0 < r) :
    polarQuad A B c r (B * (A - c * r ^ 2) / (4 * A * c * r)) =
      ((A + c * r ^ 2) * Real.sqrt (1 + B ^ 2 / (4 * A * c))) ^ 2 := by
  have h4pos : 0 < 4 * A * c := by positivity
  have h4rpos : 0 < 4 * A * c * r := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  unfold polarQuad; field_simp [h4pos.ne', h4rpos.ne', hr.ne']; ring

private theorem choiKimSugawaObj_le_of_polarQuad_le {A B c M : ℝ} {z : ℂ} (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, polarQuad A B c ‖z‖ t ≤ M ^ 2) :
    choiKimSugawaObj A B (-c) z ≤ M + 1 - ‖z‖ ^ 2 := by
  obtain ⟨t, ht, hsq⟩ := exists_mem_Icc_norm_sq_eq_polarQuad A B c z
  have h1 := Real.sqrt_le_sqrt (hsq.trans_le (hbound t ht))
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hM] at h1
  rw [choiKimSugawaObj_apply]; linarith

private theorem exists_norm_eq_choiKimSugawaObj_eq {A B c r t M : ℝ} (hr : 0 ≤ r)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hM : 0 ≤ M) (heq : polarQuad A B c r t = M ^ 2) :
    ∃ z : ℂ, ‖z‖ = r ∧ choiKimSugawaObj A B (-c) z = M + 1 - r ^ 2 := by
  obtain ⟨z, hzr, hsq⟩ := exists_complex_norm_eq_polarQuad hr ht A B c
  have h1 := congrArg Real.sqrt (hsq.trans heq)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hM] at h1
  exact ⟨z, hzr, by rw [choiKimSugawaObj_apply, hzr, h1]⟩

/-! ### Unit-Circle Maximum ($|z| = 1$) for $A C < 0$ -/

private theorem isGreatest_sphere_pos {A B c : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c) :
    IsGreatest (choiKimSugawaObj A B (-c) '' Metric.sphere (0 : ℂ) 1)
      (choiKimSugawaBoundary A B (-c)) := by
  have habsC : |-c| = c := by rw [abs_neg, abs_of_pos hc]
  have hab : |A * B| = A * B := abs_of_nonneg (mul_nonneg hA.le hB)
  have hrad : 1 - B ^ 2 / (4 * A * (-c)) = 1 + B ^ 2 / (4 * A * c) := by ring
  have hBnd : choiKimSugawaBoundary A B (-c) =
      if c * (B + 4 * A) ≤ A * B then A + B - c
      else if A * B ≤ c * (B - 4 * A) then -A + B + c
      else (c + A) * Real.sqrt (1 + B ^ 2 / (4 * A * c)) := by
    rw [choiKimSugawaBoundary_def, habsC, abs_of_pos hA, abs_of_nonneg hB, hab, hrad]
  rw [hBnd]
  split_ifs with h1 h2
  · have hcond : 4 * A * c * 1 ≤ B * (A - c * 1 ^ 2) := by linarith
    have hM := add_sub_sq_nonneg_of_le hA hB hc zero_le_one hcond
    obtain ⟨z₀, hz₀, hval₀⟩ := exists_norm_eq_choiKimSugawaObj_eq (A := A) (B := B) (c := c)
      (r := 1) (t := 1) zero_le_one ⟨by norm_num, by norm_num⟩ hM (by unfold polarQuad; ring)
    refine ⟨⟨z₀, by simpa using hz₀, by linarith⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzr : ‖z‖ = 1 := by simpa using hz
    have hle := choiKimSugawaObj_le_of_polarQuad_le (z := z) hM
      (fun t ht ↦ by rw [hzr]; exact polarQuad_le_at_one hA hc zero_le_one ht hcond)
    rw [hzr] at hle; linarith
  · have hcond : 4 * A * c * 1 ≤ B * (c * 1 ^ 2 - A) := by linarith
    have hM := sub_add_sq_nonneg_of_le hA hB hc zero_lt_one hcond
    obtain ⟨z₀, hz₀, hval₀⟩ := exists_norm_eq_choiKimSugawaObj_eq (A := A) (B := B) (c := c)
      (r := 1) (t := -1) zero_le_one ⟨by norm_num, by norm_num⟩ hM (by unfold polarQuad; ring)
    refine ⟨⟨z₀, by simpa using hz₀, by linarith⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzr : ‖z‖ = 1 := by simpa using hz
    have hle := choiKimSugawaObj_le_of_polarQuad_le (z := z) hM
      (fun t ht ↦ by rw [hzr]; exact polarQuad_le_at_neg_one hA hc zero_lt_one ht hcond)
    rw [hzr] at hle; linarith
  · push Not at h1 h2
    have h4pos : 0 < 4 * A * c * 1 := by positivity
    let t₀ : ℝ := B * (A - c * 1 ^ 2) / (4 * A * c * 1)
    have ht₀ : t₀ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ h4pos).mpr (by linarith), (div_le_iff₀ h4pos).mpr (by linarith)⟩
    let M : ℝ := (A + c * 1 ^ 2) * Real.sqrt (1 + B ^ 2 / (4 * A * c))
    have hM : 0 ≤ M := by positivity
    obtain ⟨z₀, hz₀, hval₀⟩ := exists_norm_eq_choiKimSugawaObj_eq (A := A) (B := B) (c := c)
      (r := 1) (t := t₀) zero_le_one ht₀ hM (polarQuad_eq_unconstrained_at_vertex hA hc zero_lt_one)
    have hMeq : M + 1 - 1 ^ 2 = (c + A) * Real.sqrt (1 + B ^ 2 / (4 * A * c)) := by dsimp [M]; ring
    refine ⟨⟨z₀, by simpa using hz₀, hval₀.trans hMeq⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzr : ‖z‖ = 1 := by simpa using hz
    have hle := choiKimSugawaObj_le_of_polarQuad_le (z := z) hM
      (fun t _ ↦ by rw [hzr]; exact polarQuad_le_unconstrained hA hc)
    rwa [hzr, hMeq] at hle

/-- When $A C < 0$, the unit-circle boundary expression `choiKimSugawaBoundary A B C` is the
greatest value of `choiKimSugawaObj A B C` on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem isGreatest_sphere_choiKimSugawaObj {A B C : ℝ} (hAC : A * C < 0) :
    IsGreatest (choiKimSugawaObj A B C '' Metric.sphere (0 : ℂ) 1)
      (choiKimSugawaBoundary A B C) := by
  have hB_red : ∀ a b c : ℝ, 0 < a → 0 < c →
      IsGreatest (choiKimSugawaObj a b (-c) '' Metric.sphere (0 : ℂ) 1)
        (choiKimSugawaBoundary a b (-c)) := by
    intro a b c ha hc
    rcases le_total 0 b with hb | hb
    · exact isGreatest_sphere_pos ha hb hc
    · have himg : choiKimSugawaObj a b (-c) '' Metric.sphere (0 : ℂ) 1 =
          choiKimSugawaObj a (-b) (-c) '' Metric.sphere (0 : ℂ) 1 := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨-z, by simpa using hz, by rw [choiKimSugawaObj_neg_mid, neg_neg]⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨-z, by simpa using hz, (choiKimSugawaObj_neg_mid a b (-c) z).symm⟩
      rw [himg, ← choiKimSugawaBoundary_neg_mid]
      exact isGreatest_sphere_pos ha (neg_nonneg.mpr hb) hc
  rcases mul_neg_iff.mp hAC with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · simpa using hB_red A B (-C) hA (neg_pos.mpr hC)
  · have himg : choiKimSugawaObj A B C '' Metric.sphere (0 : ℂ) 1 =
        choiKimSugawaObj (-A) (-B) (-C) '' Metric.sphere (0 : ℂ) 1 := by
      ext y; simp only [Set.mem_image, choiKimSugawaObj_neg_neg_neg]
    rw [himg, ← choiKimSugawaBoundary_neg_neg_neg]
    exact hB_red (-A) (-B) C (neg_pos.mpr hA) hC

/-! ### Radial Profiles and Full Disk Maximum for $A C < 0$ -/

private def fPlus (A B c r : ℝ) : ℝ := 1 + A + B * r - (1 + c) * r ^ 2

private def fMinus (A B c r : ℝ) : ℝ := 1 - A + B * r - (1 - c) * r ^ 2

private noncomputable def fMid (A B c r : ℝ) : ℝ :=
  1 + (A + c * r ^ 2) * Real.sqrt (1 + B ^ 2 / (4 * A * c)) - r ^ 2

private noncomputable def deltaThresh (A c : ℝ) : ℝ := 4 * A * c * (c⁻¹ ^ 2 - 1)

private theorem deltaThresh_mul_eq {A c : ℝ} (hc : 0 < c) :
    c * deltaThresh A c = 4 * A * (1 - c ^ 2) := by
  unfold deltaThresh; field_simp [hc.ne']

private theorem choiKimSugawaMax_pos_zero_neg {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    choiKimSugawaMax A 0 (-c) =
      if deltaThresh A c ≤ 0 ∧ 0 < 2 * (1 - c) then 1 - A
      else if 0 < min (4 * (1 + c) ^ 2) (deltaThresh A c) then 1 + A
      else choiKimSugawaBoundary A 0 (-c) := by
  have hdel_iff : 0 < deltaThresh A c ↔ c < 1 := by
    have hmul := deltaThresh_mul_eq (A := A) hc
    refine ⟨fun hd ↦ ?_, fun hc1 ↦ ?_⟩
    · have : 0 < 1 - c ^ 2 := by nlinarith [mul_pos hc hd]
      nlinarith
    · have : 0 < 1 - c ^ 2 := by nlinarith
      nlinarith
  have hobj_bound : ∀ z : ℂ, choiKimSugawaObj A 0 (-c) z ≤ 1 + A + (c - 1) * ‖z‖ ^ 2 := by
    intro z
    have hM : 0 ≤ A + c * ‖z‖ ^ 2 := by positivity
    have hle := choiKimSugawaObj_le_of_polarQuad_le (A := A) (B := 0) (c := c) (z := z) hM
      (fun t _ ↦ by
        simpa using polarQuad_le_unconstrained (A := A) (B := 0) (c := c) (r := ‖z‖) (t := t) hA hc)
    linarith
  have hmin_iff : 0 < min (4 * (1 + c) ^ 2) (deltaThresh A c) ↔ c < 1 := by
    rw [lt_min_iff, hdel_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by positivity, h⟩⟩
  split_ifs with h1 h2
  · exfalso
    have : 0 < deltaThresh A c := hdel_iff.mpr (by linarith [h1.2])
    linarith [h1.1]
  · have hc1 : c < 1 := hmin_iff.mp h2
    rw [choiKimSugawaMax_eq_iff]
    refine ⟨fun z _ ↦ ?_, ⟨0, by simp, ?_⟩⟩
    · nlinarith [hobj_bound z, sq_nonneg ‖z‖]
    · simp only [choiKimSugawaObj_apply, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
        norm_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg hA.le]
      ring
  · have hc1 : 1 ≤ c := le_of_not_gt (mt hmin_iff.mpr h2)
    obtain ⟨z₁, hz₁, hval₁⟩ := (isGreatest_sphere_pos hA le_rfl hc).1
    have hz₁_norm : ‖z₁‖ = 1 := by simpa using hz₁
    have hbnd_eq : choiKimSugawaBoundary A 0 (-c) = A + c := by
      have habsC : |-c| = c := by rw [abs_neg, abs_of_pos hc]
      have hlt1 : |A * (0 : ℝ)| < |-c| * (|(0 : ℝ)| + 4 * |A|) := by
        rw [habsC, abs_of_pos hA]; norm_num; positivity
      have hlt2 : |-c| * (|(0 : ℝ)| - 4 * |A|) < |A * (0 : ℝ)| := by
        rw [habsC, abs_of_pos hA]; norm_num; nlinarith
      rw [choiKimSugawaBoundary_of_lt hlt1 hlt2, habsC, abs_of_pos hA]
      norm_num; ring
    rw [choiKimSugawaMax_eq_iff]
    refine ⟨fun z hz ↦ ?_, ⟨z₁, hz₁_norm.le, hval₁⟩⟩
    rw [hbnd_eq]
    have hsq_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    nlinarith [hobj_bound z]

private noncomputable def rPlus (A B c : ℝ) : ℝ :=
  (Real.sqrt (16 * A ^ 2 * c ^ 2 + 4 * B ^ 2 * A * c) - 4 * A * c) / (2 * B * c)

private noncomputable def rMinus (A B c : ℝ) : ℝ :=
  (Real.sqrt (16 * A ^ 2 * c ^ 2 + 4 * B ^ 2 * A * c) + 4 * A * c) / (2 * B * c)

private noncomputable def radialMax (A B c r : ℝ) : ℝ :=
  if r ≤ rPlus A B c then fPlus A B c r
  else if r ≤ rMinus A B c then fMid A B c r
  else fMinus A B c r

section PosPosNegHelpers

variable {A B c : ℝ}

private theorem rPlus_pos (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) : 0 < rPlus A B c := by
  unfold rPlus
  have h4pos : 0 < 4 * A * c := by positivity
  have hlt : (4 * A * c) ^ 2 < 16 * A ^ 2 * c ^ 2 + 4 * B ^ 2 * A * c := by
    have : 0 < 4 * B ^ 2 * A * c := by positivity
    linarith
  have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  rw [Real.sqrt_sq h4pos.le] at h1
  exact div_pos (by linarith) (by positivity)

private theorem rPlus_lt_rMinus (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    rPlus A B c < rMinus A B c := by
  unfold rPlus rMinus
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  have : 0 < 4 * A * c := by positivity
  linarith

private theorem rMinus_sub_rPlus (hB : 0 < B) (hc : 0 < c) :
    rMinus A B c - rPlus A B c = 4 * A / B := by
  unfold rMinus rPlus; field_simp [hB.ne', hc.ne']; ring

private theorem rPlus_mul_rMinus (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    rPlus A B c * rMinus A B c = A / c := by
  unfold rPlus rMinus
  have hsq : Real.sqrt (16 * A ^ 2 * c ^ 2 + 4 * B ^ 2 * A * c) ^ 2 =
      16 * A ^ 2 * c ^ 2 + 4 * B ^ 2 * A * c := Real.sq_sqrt (by positivity)
  have hnum : (Real.sqrt (16 * A ^ 2 * c ^ 2 + 4 * B ^ 2 * A * c) - 4 * A * c) *
      (Real.sqrt (16 * A ^ 2 * c ^ 2 + 4 * B ^ 2 * A * c) + 4 * A * c) = 4 * B ^ 2 * A * c := by
    nlinarith
  rw [div_mul_div_comm, hnum]
  field_simp [hB.ne', hc.ne']; ring

private theorem poly_plus_factor (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (r : ℝ) :
    B * c * r ^ 2 + 4 * A * c * r - B * A =
      B * c * (r - rPlus A B c) * (r + rMinus A B c) := by
  have hsub : B * (rMinus A B c - rPlus A B c) = 4 * A := by
    rw [rMinus_sub_rPlus hB hc]; field_simp [hB.ne']
  have hmul : c * (rPlus A B c * rMinus A B c) = A := by
    rw [rPlus_mul_rMinus hA hB hc]; field_simp [hc.ne']
  calc B * c * r ^ 2 + 4 * A * c * r - B * A
      = B * c * r ^ 2 + B * (rMinus A B c - rPlus A B c) * c * r -
          B * (c * (rPlus A B c * rMinus A B c)) := by rw [hsub, hmul]
    _ = B * c * (r - rPlus A B c) * (r + rMinus A B c) := by ring

private theorem poly_minus_factor (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (r : ℝ) :
    B * c * r ^ 2 - 4 * A * c * r - B * A =
      B * c * (r - rMinus A B c) * (r + rPlus A B c) := by
  have hsub : B * (rMinus A B c - rPlus A B c) = 4 * A := by
    rw [rMinus_sub_rPlus hB hc]; field_simp [hB.ne']
  have hmul : c * (rPlus A B c * rMinus A B c) = A := by
    rw [rPlus_mul_rMinus hA hB hc]; field_simp [hc.ne']
  calc B * c * r ^ 2 - 4 * A * c * r - B * A
      = B * c * r ^ 2 - B * (rMinus A B c - rPlus A B c) * c * r -
          B * (c * (rPlus A B c * rMinus A B c)) := by rw [hsub, hmul]
    _ = B * c * (r - rMinus A B c) * (r + rPlus A B c) := by ring

private theorem le_rPlus_iff (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ rPlus A B c ↔ 4 * A * c * r ≤ B * (A - c * r ^ 2) := by
  have hrM : 0 < r + rMinus A B c :=
    add_pos_of_nonneg_of_pos hr ((rPlus_pos hA hB hc).trans (rPlus_lt_rMinus hA hB hc))
  have hBc : 0 < B * c := mul_pos hB hc
  have hfac := poly_plus_factor hA hB hc r
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hnp := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hBc.le (by linarith : r - rPlus A B c ≤ 0)) hrM.le
    linarith
  · by_contra hgt; push Not at hgt
    have hpos := mul_pos (mul_pos hBc (by linarith : 0 < r - rPlus A B c)) hrM
    linarith

private theorem rMinus_le_iff (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r) :
    rMinus A B c ≤ r ↔ 4 * A * c * r ≤ B * (c * r ^ 2 - A) := by
  have hrP : 0 < r + rPlus A B c := add_pos_of_nonneg_of_pos hr (rPlus_pos hA hB hc)
  have hBc : 0 < B * c := mul_pos hB hc
  have hfac := poly_minus_factor hA hB hc r
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hnn := mul_nonneg (mul_nonneg hBc.le (by linarith : 0 ≤ r - rMinus A B c)) hrP.le
    linarith
  · by_contra hlt; push Not at hlt
    have hneg := mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hBc (by linarith : r - rMinus A B c < 0)) hrP
    linarith

private theorem fPlus_rPlus_eq_fMid (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    fPlus A B c (rPlus A B c) = fMid A B c (rPlus A B c) := by
  let r := rPlus A B c
  have hr : 0 < r := rPlus_pos hA hB hc
  have hroot : B * (A - c * r ^ 2) = 4 * A * c * r := by
    have hfac := poly_plus_factor hA hB hc r
    change B * c * r ^ 2 + 4 * A * c * r - B * A = B * c * (r - r) * (r + rMinus A B c) at hfac
    rw [sub_self, mul_zero, zero_mul] at hfac; linarith
  have hnn := add_sub_sq_nonneg_of_le hA hB.le hc hr.le hroot.symm.le
  have h4r : 0 < 4 * A * c * r := by positivity
  have hveq := polarQuad_eq_unconstrained_at_vertex (B := B) hA hc hr
  change polarQuad A B c r (B * (A - c * r ^ 2) / (4 * A * c * r)) = _ at hveq
  rw [hroot, div_self h4r.ne'] at hveq
  have hp1 : polarQuad A B c r 1 = (A - c * r ^ 2 + B * r) ^ 2 := by unfold polarQuad; ring
  rw [hp1] at hveq
  have hM : 0 ≤ (A + c * r ^ 2) * Real.sqrt (1 + B ^ 2 / (4 * A * c)) := by positivity
  have h1 := congrArg Real.sqrt hveq
  rw [Real.sqrt_sq hnn, Real.sqrt_sq hM] at h1
  unfold fPlus fMid
  change 1 + A + B * r - (1 + c) * r ^ 2 =
    1 + (A + c * r ^ 2) * Real.sqrt (1 + B ^ 2 / (4 * A * c)) - r ^ 2
  linarith

private theorem fMinus_rMinus_eq_fMid (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    fMinus A B c (rMinus A B c) = fMid A B c (rMinus A B c) := by
  let r := rMinus A B c
  have hr : 0 < r := (rPlus_pos hA hB hc).trans (rPlus_lt_rMinus hA hB hc)
  have hroot : B * (c * r ^ 2 - A) = 4 * A * c * r := by
    have hfac := poly_minus_factor hA hB hc r
    change B * c * r ^ 2 - 4 * A * c * r - B * A = B * c * (r - r) * (r + rPlus A B c) at hfac
    rw [sub_self, mul_zero, zero_mul] at hfac; linarith
  have hnn := sub_add_sq_nonneg_of_le hA hB.le hc hr hroot.symm.le
  have h4r : 0 < 4 * A * c * r := by positivity
  have hroot' : B * (A - c * r ^ 2) = -(4 * A * c * r) := by linarith
  have hveq := polarQuad_eq_unconstrained_at_vertex (B := B) hA hc hr
  change polarQuad A B c r (B * (A - c * r ^ 2) / (4 * A * c * r)) = _ at hveq
  rw [hroot', neg_div, div_self h4r.ne'] at hveq
  have hp1 : polarQuad A B c r (-1) = (c * r ^ 2 - A + B * r) ^ 2 := by unfold polarQuad; ring
  rw [hp1] at hveq
  have hM : 0 ≤ (A + c * r ^ 2) * Real.sqrt (1 + B ^ 2 / (4 * A * c)) := by positivity
  have h1 := congrArg Real.sqrt hveq
  rw [Real.sqrt_sq hnn, Real.sqrt_sq hM] at h1
  unfold fMinus fMid
  change 1 - A + B * r - (1 - c) * r ^ 2 =
    1 + (A + c * r ^ 2) * Real.sqrt (1 + B ^ 2 / (4 * A * c)) - r ^ 2
  linarith

private theorem choiKimSugawaObj_le_radialMax (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (z : ℂ) :
    choiKimSugawaObj A B (-c) z ≤ radialMax A B c ‖z‖ := by
  let r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  unfold radialMax
  split_ifs with h1 h2
  · have hcond := (le_rPlus_iff hA hB hc hr).mp h1
    have hM := add_sub_sq_nonneg_of_le hA hB.le hc hr hcond
    have hle := choiKimSugawaObj_le_of_polarQuad_le (z := z) hM
      (fun t ht ↦ polarQuad_le_at_one hA hc hr ht hcond)
    unfold fPlus; linarith
  · have hM : 0 ≤ (A + c * r ^ 2) * Real.sqrt (1 + B ^ 2 / (4 * A * c)) := by positivity
    have hle := choiKimSugawaObj_le_of_polarQuad_le (z := z) hM
      (fun t _ ↦ polarQuad_le_unconstrained hA hc)
    unfold fMid; linarith
  · push Not at h2
    have hr_pos : 0 < r := ((rPlus_pos hA hB hc).trans (rPlus_lt_rMinus hA hB hc)).trans h2
    have hcond := (rMinus_le_iff hA hB hc hr).mp h2.le
    have hM := sub_add_sq_nonneg_of_le hA hB.le hc hr_pos hcond
    have hle := choiKimSugawaObj_le_of_polarQuad_le (z := z) hM
      (fun t ht ↦ polarQuad_le_at_neg_one hA hc hr_pos ht hcond)
    unfold fMinus; linarith

private theorem exists_norm_eq_radialMax (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) {r : ℝ}
    (hr : 0 ≤ r) :
    ∃ z : ℂ, ‖z‖ = r ∧ choiKimSugawaObj A B (-c) z = radialMax A B c r := by
  unfold radialMax
  split_ifs with h1 h2
  · have hcond := (le_rPlus_iff hA hB hc hr).mp h1
    have hM := add_sub_sq_nonneg_of_le hA hB.le hc hr hcond
    obtain ⟨z, hzr, hval⟩ := exists_norm_eq_choiKimSugawaObj_eq (A := A) (B := B) (c := c)
      (r := r) (t := 1) hr ⟨by norm_num, by norm_num⟩ hM (by unfold polarQuad; ring)
    exact ⟨z, hzr, by unfold fPlus; linarith⟩
  · push Not at h1
    have hr_pos : 0 < r := (rPlus_pos hA hB hc).trans h1
    have h4r : 0 < 4 * A * c * r := by positivity
    have hcond1 : B * (A - c * r ^ 2) ≤ 4 * A * c * r := by
      by_contra hgt; push Not at hgt
      linarith [(le_rPlus_iff hA hB hc hr).mpr hgt.le]
    have hcond2 : B * (c * r ^ 2 - A) ≤ 4 * A * c * r := by
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · have hfac := poly_minus_factor hA hB hc (rMinus A B c)
        rw [sub_self, mul_zero, zero_mul] at hfac; linarith
      · by_contra hgt; push Not at hgt
        linarith [(rMinus_le_iff hA hB hc hr).mpr hgt.le]
    let t₀ : ℝ := B * (A - c * r ^ 2) / (4 * A * c * r)
    have ht₀ : t₀ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ h4r).mpr (by linarith), (div_le_iff₀ h4r).mpr (by linarith)⟩
    let M := (A + c * r ^ 2) * Real.sqrt (1 + B ^ 2 / (4 * A * c))
    have hM : 0 ≤ M := by positivity
    obtain ⟨z, hzr, hval⟩ := exists_norm_eq_choiKimSugawaObj_eq (A := A) (B := B) (c := c)
      (r := r) (t := t₀) hr ht₀ hM (polarQuad_eq_unconstrained_at_vertex hA hc hr_pos)
    exact ⟨z, hzr, by unfold fMid; linarith⟩
  · push Not at h2
    have hr_pos : 0 < r := ((rPlus_pos hA hB hc).trans (rPlus_lt_rMinus hA hB hc)).trans h2
    have hcond := (rMinus_le_iff hA hB hc hr).mp h2.le
    have hM := sub_add_sq_nonneg_of_le hA hB.le hc hr_pos hcond
    obtain ⟨z, hzr, hval⟩ := exists_norm_eq_choiKimSugawaObj_eq (A := A) (B := B) (c := c)
      (r := r) (t := -1) hr ⟨by norm_num, by norm_num⟩ hM (by unfold polarQuad; ring)
    exact ⟨z, hzr, by unfold fMinus; linarith⟩

private theorem radialMax_one_eq_boundary (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    radialMax A B c 1 = choiKimSugawaBoundary A B (-c) := by
  have hsphere := isGreatest_sphere_pos hA hB.le hc
  obtain ⟨z₁, hz₁, hval₁⟩ := exists_norm_eq_radialMax hA hB hc zero_le_one
  apply le_antisymm
  · rw [← hval₁]; exact hsphere.2 ⟨z₁, by simpa using hz₁, rfl⟩
  · obtain ⟨z₂, hz₂, hval₂⟩ := hsphere.1
    have hz₂_norm : ‖z₂‖ = 1 := by simpa using hz₂
    have hle := choiKimSugawaObj_le_radialMax hA hB hc z₂
    rwa [hval₂, hz₂_norm] at hle

private theorem poly_plus_at_vertex (hB : 0 < B) (hc : 0 < c) :
    B * c * (B / (2 * (1 + c))) ^ 2 + 4 * A * c * (B / (2 * (1 + c))) - B * A =
      B * c / (4 * (1 + c) ^ 2) * (B ^ 2 - deltaThresh A c) := by
  have h1c : (1 + c) ≠ 0 := by linarith
  have hcd := deltaThresh_mul_eq (A := A) hc
  calc B * c * (B / (2 * (1 + c))) ^ 2 + 4 * A * c * (B / (2 * (1 + c))) - B * A
      = B / (4 * (1 + c) ^ 2) * (c * B ^ 2 - 4 * A * (1 - c ^ 2)) := by field_simp [h1c]; ring
    _ = B / (4 * (1 + c) ^ 2) * (c * B ^ 2 - c * deltaThresh A c) := by rw [← hcd]
    _ = B * c / (4 * (1 + c) ^ 2) * (B ^ 2 - deltaThresh A c) := by ring

private theorem poly_minus_at_vertex (hB : 0 < B) (hc : 0 < c) (hc1 : c < 1) :
    B * c * (B / (2 * (1 - c))) ^ 2 - 4 * A * c * (B / (2 * (1 - c))) - B * A =
      B * c / (4 * (1 - c) ^ 2) * (B ^ 2 - deltaThresh A c) := by
  have h1c : (1 - c) ≠ 0 := by linarith
  have hcd := deltaThresh_mul_eq (A := A) hc
  calc B * c * (B / (2 * (1 - c))) ^ 2 - 4 * A * c * (B / (2 * (1 - c))) - B * A
      = B / (4 * (1 - c) ^ 2) * (c * B ^ 2 - 4 * A * (1 - c ^ 2)) := by field_simp [h1c]; ring
    _ = B / (4 * (1 - c) ^ 2) * (c * B ^ 2 - c * deltaThresh A c) := by rw [← hcd]
    _ = B * c / (4 * (1 - c) ^ 2) * (B ^ 2 - deltaThresh A c) := by ring

private theorem slope_fMid_nonneg_iff (hA : 0 < A) (hc : 0 < c) :
    1 ≤ c * Real.sqrt (1 + B ^ 2 / (4 * A * c)) ↔ deltaThresh A c ≤ B ^ 2 := by
  let S := Real.sqrt (1 + B ^ 2 / (4 * A * c))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hcS_pos : 0 < c * S := mul_pos hc hS_pos
  have hS_sq : S ^ 2 = 1 + B ^ 2 / (4 * A * c) := Real.sq_sqrt (by positivity)
  have hcd := deltaThresh_mul_eq (A := A) hc
  have hident : 4 * A * ((c * S) ^ 2 - 1) = c * (B ^ 2 - deltaThresh A c) := by
    rw [mul_pow, hS_sq]
    have hexp : 4 * A * (c ^ 2 * (1 + B ^ 2 / (4 * A * c)) - 1) =
        c * B ^ 2 - 4 * A * (1 - c ^ 2) := by field_simp [hA.ne', hc.ne']; ring
    rw [hexp, ← hcd]; ring
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hsq : 1 ≤ (c * S) ^ 2 := by
      change 1 ≤ c * S at hle
      nlinarith
    have hnn : 0 ≤ c * (B ^ 2 - deltaThresh A c) := by
      rw [← hident]
      exact mul_nonneg (by positivity) (by linarith)
    linarith [nonneg_of_mul_nonneg_right hnn hc]
  · have hnn : 0 ≤ 4 * A * ((c * S) ^ 2 - 1) := by
      rw [hident]; exact mul_nonneg hc.le (by linarith)
    have h4A : 0 < 4 * A := by positivity
    have hsq : 0 ≤ (c * S) ^ 2 - 1 := nonneg_of_mul_nonneg_right hnn h4A
    nlinarith

private theorem fMid_diff (A B c x y : ℝ) :
    fMid A B c y - fMid A B c x =
      (c * Real.sqrt (1 + B ^ 2 / (4 * A * c)) - 1) * (y ^ 2 - x ^ 2) := by
  unfold fMid; ring

private theorem fPlus_le_vertex (A B c : ℝ) (hc : 0 < c) (r : ℝ) :
    fPlus A B c r ≤ 1 + A + B ^ 2 / (4 * (1 + c)) := by
  have h1c : 0 < 1 + c := by linarith
  have hid : 1 + A + B ^ 2 / (4 * (1 + c)) - fPlus A B c r =
      (1 + c) * (r - B / (2 * (1 + c))) ^ 2 := by unfold fPlus; field_simp [h1c.ne']; ring
  nlinarith [sq_nonneg (r - B / (2 * (1 + c)))]

private theorem fMinus_le_vertex (A B c : ℝ) (hc1 : c < 1) (r : ℝ) :
    fMinus A B c r ≤ 1 - A + B ^ 2 / (4 * (1 - c)) := by
  have h1c : 0 < 1 - c := by linarith
  have hid : 1 - A + B ^ 2 / (4 * (1 - c)) - fMinus A B c r =
      (1 - c) * (r - B / (2 * (1 - c))) ^ 2 := by unfold fMinus; field_simp [h1c.ne']; ring
  nlinarith [sq_nonneg (r - B / (2 * (1 - c)))]

private theorem choiKimSugawaMax_radialMax_eq_iff (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (M : ℝ) :
    choiKimSugawaMax A B (-c) = M ↔
      (∀ r : ℝ, 0 ≤ r → r ≤ 1 → radialMax A B c r ≤ M) ∧
        ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ radialMax A B c r = M := by
  rw [choiKimSugawaMax_eq_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hub, z, hz, rfl⟩
    refine ⟨fun r hr0 hr1 ↦ ?_, ?_⟩
    · obtain ⟨w, hwr, hwval⟩ := exists_norm_eq_radialMax hA hB hc hr0
      rw [← hwval]; exact hub w (hwr.trans_le hr1)
    · obtain ⟨w, hwr, hwval⟩ := exists_norm_eq_radialMax hA hB hc (norm_nonneg z)
      exact ⟨‖z‖, norm_nonneg z, hz,
        le_antisymm (by rw [← hwval]; exact hub w (hwr.trans_le hz))
          (choiKimSugawaObj_le_radialMax hA hB hc z)⟩
  · rintro ⟨hub, r₀, hr₀_0, hr₀_1, rfl⟩
    obtain ⟨z₀, hz₀_r, hz₀_val⟩ := exists_norm_eq_radialMax hA hB hc hr₀_0
    exact ⟨fun z hz ↦ (choiKimSugawaObj_le_radialMax hA hB hc z).trans
      (hub ‖z‖ (norm_nonneg z) hz), z₀, hz₀_r.trans_le hr₀_1, hz₀_val⟩

private theorem choiKimSugawaMax_pos_pos_neg_of_le (hA : 0 < A) (hB : 0 < B) (hc : 0 < c)
    (hdel : deltaThresh A c ≤ B ^ 2) :
    choiKimSugawaMax A B (-c) =
      if deltaThresh A c ≤ B ^ 2 ∧ B < 2 * (1 - c) then
        1 - A + B ^ 2 / (4 * (1 - c))
      else if B ^ 2 < min (4 * (1 + c) ^ 2) (deltaThresh A c) then
        1 + A + B ^ 2 / (4 * (1 + c))
      else
        choiKimSugawaBoundary A B (-c) := by
  have hslope : 1 ≤ c * Real.sqrt (1 + B ^ 2 / (4 * A * c)) :=
    (slope_fMid_nonneg_iff hA hc).mpr hdel
  have hrP_le_rv : rPlus A B c ≤ B / (2 * (1 + c)) := by
    let rv := B / (2 * (1 + c))
    have hrv_pos : 0 ≤ rv := by positivity
    by_contra hgt; push Not at hgt
    have hp_le := (le_rPlus_iff hA hB hc hrv_pos).mp hgt.le
    have hp_val := poly_plus_at_vertex (A := A) hB hc
    have hfac_pos : 0 < B * c / (4 * (1 + c) ^ 2) := by positivity
    have hp_nn : 0 ≤ B * c * rv ^ 2 + 4 * A * c * rv - B * A := by
      dsimp [rv]; rw [hp_val]; exact mul_nonneg hfac_pos.le (by linarith)
    have heq0 : B * c * rv ^ 2 + 4 * A * c * rv - B * A = 0 := by linarith
    have hfac := poly_plus_factor hA hB hc rv
    rw [heq0] at hfac
    have hrM : 0 < rv + rMinus A B c := add_pos_of_nonneg_of_pos hrv_pos
      ((rPlus_pos hA hB hc).trans (rPlus_lt_rMinus hA hB hc))
    have hneg := mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hB hc) (by linarith : rv - rPlus A B c < 0)) hrM
    linarith
  have hfPlus_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ rPlus A B c →
      fPlus A B c x ≤ fPlus A B c y := by
    intro x y _ hxy hyP
    have hy_rv : y ≤ B / (2 * (1 + c)) := hyP.trans hrP_le_rv
    have h1c : 0 < 1 + c := by linarith
    have h2 : (1 + c) * (2 * (B / (2 * (1 + c)))) = B := by field_simp [h1c.ne']
    have hsum : (1 + c) * (x + y) ≤ B := by nlinarith
    have hdiff : fPlus A B c y - fPlus A B c x = (y - x) * (B - (1 + c) * (x + y)) := by
      unfold fPlus; ring
    nlinarith
  have hfMid_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → fMid A B c x ≤ fMid A B c y := by
    intro x y hx hxy
    have hdiff := fMid_diff A B c x y
    nlinarith [(by nlinarith : x ^ 2 ≤ y ^ 2)]
  split_ifs with h1 h2
  · rcases h1 with ⟨_, hB1c⟩
    have hc1 : c < 1 := by linarith
    let rv := B / (2 * (1 - c))
    have hrv_pos : 0 < rv := by positivity
    have hrv_lt1 : rv < 1 := by dsimp [rv]; rw [div_lt_one (by linarith)]; exact hB1c
    have hrM_le_rv : rMinus A B c ≤ rv := by
      apply (rMinus_le_iff hA hB hc hrv_pos.le).mpr
      have hp_val := poly_minus_at_vertex (A := A) hB hc hc1
      have hfac_pos : 0 < B * c / (4 * (1 - c) ^ 2) := by positivity
      have hp_nn : 0 ≤ B * c * rv ^ 2 - 4 * A * c * rv - B * A := by
        dsimp [rv]; rw [hp_val]; exact mul_nonneg hfac_pos.le (by linarith)
      linarith
    rw [choiKimSugawaMax_radialMax_eq_iff hA hB hc]
    refine ⟨fun r hr0 _ ↦ ?_, ⟨rv, hrv_pos.le, hrv_lt1.le, ?_⟩⟩
    · unfold radialMax
      split_ifs with hrP hrM
      · calc fPlus A B c r ≤ fPlus A B c (rPlus A B c) := hfPlus_mono r _ hr0 hrP le_rfl
          _ = fMid A B c (rPlus A B c) := fPlus_rPlus_eq_fMid hA hB hc
          _ ≤ fMid A B c (rMinus A B c) :=
            hfMid_mono _ _ (rPlus_pos hA hB hc).le (rPlus_lt_rMinus hA hB hc).le
          _ = fMinus A B c (rMinus A B c) := (fMinus_rMinus_eq_fMid hA hB hc).symm
          _ ≤ 1 - A + B ^ 2 / (4 * (1 - c)) := fMinus_le_vertex A B c hc1 _
      · calc fMid A B c r ≤ fMid A B c (rMinus A B c) := hfMid_mono r _ hr0 hrM
          _ = fMinus A B c (rMinus A B c) := (fMinus_rMinus_eq_fMid hA hB hc).symm
          _ ≤ 1 - A + B ^ 2 / (4 * (1 - c)) := fMinus_le_vertex A B c hc1 _
      · exact fMinus_le_vertex A B c hc1 r
    · have hval_rv : fMinus A B c rv = 1 - A + B ^ 2 / (4 * (1 - c)) := by
        unfold fMinus; dsimp [rv]; field_simp [(by linarith : (1 - c) ≠ 0)]; ring
      have hltP : rPlus A B c < rv := (rPlus_lt_rMinus hA hB hc).trans_le hrM_le_rv
      unfold radialMax
      split_ifs with hleP heqM
      · linarith
      · have h_eq : rv = rMinus A B c := le_antisymm heqM hrM_le_rv
        rw [h_eq, ← fMinus_rMinus_eq_fMid hA hB hc, ← h_eq, hval_rv]
      · exact hval_rv
  · exfalso; linarith [(lt_min_iff.mp h2).2]
  · have hB_ge : 2 * (1 - c) ≤ B := by
      by_contra hlt; push Not at hlt; exact h1 ⟨hdel, hlt⟩
    have hfMinus_mono_unit : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
        fMinus A B c x ≤ fMinus A B c y := by
      intro x y hx hxy hy1
      have hdiff : fMinus A B c y - fMinus A B c x = (y - x) * (B - (1 - c) * (x + y)) := by
        unfold fMinus; ring
      rcases le_or_gt 1 c with hc1 | hc1
      · have : (1 - c) * (x + y) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        nlinarith
      · have : (1 - c) * (x + y) ≤ 2 * (1 - c) := by nlinarith
        nlinarith
    rw [← radialMax_one_eq_boundary hA hB hc, choiKimSugawaMax_radialMax_eq_iff hA hB hc]
    refine ⟨fun r hr0 hr1 ↦ ?_, ⟨1, zero_le_one, le_rfl, rfl⟩⟩
    unfold radialMax
    split_ifs with hrP h1P h1M hrM h1P' h1M'
    · exact hfPlus_mono r 1 hr0 hr1 h1P
    · calc fPlus A B c r ≤ fPlus A B c (rPlus A B c) := hfPlus_mono r _ hr0 hrP le_rfl
        _ = fMid A B c (rPlus A B c) := fPlus_rPlus_eq_fMid hA hB hc
        _ ≤ fMid A B c 1 := hfMid_mono _ 1 (rPlus_pos hA hB hc).le (not_le.mp h1P).le
    · calc fPlus A B c r ≤ fPlus A B c (rPlus A B c) := hfPlus_mono r _ hr0 hrP le_rfl
        _ = fMid A B c (rPlus A B c) := fPlus_rPlus_eq_fMid hA hB hc
        _ ≤ fMid A B c (rMinus A B c) :=
          hfMid_mono _ _ (rPlus_pos hA hB hc).le (rPlus_lt_rMinus hA hB hc).le
        _ = fMinus A B c (rMinus A B c) := (fMinus_rMinus_eq_fMid hA hB hc).symm
        _ ≤ fMinus A B c 1 := hfMinus_mono_unit _ 1
          ((rPlus_pos hA hB hc).trans (rPlus_lt_rMinus hA hB hc)).le (not_le.mp h1M).le le_rfl
    · exfalso; exact hrP (hr1.trans h1P')
    · exact hfMid_mono r 1 hr0 hr1
    · calc fMid A B c r ≤ fMid A B c (rMinus A B c) := hfMid_mono r _ hr0 hrM
        _ = fMinus A B c (rMinus A B c) := (fMinus_rMinus_eq_fMid hA hB hc).symm
        _ ≤ fMinus A B c 1 := hfMinus_mono_unit _ 1
          ((rPlus_pos hA hB hc).trans (rPlus_lt_rMinus hA hB hc)).le (not_le.mp h1M').le le_rfl
    · exfalso; exact hrP (hr1.trans (by assumption))
    · exfalso; exact hrM (hr1.trans (by assumption))
    · exact hfMinus_mono_unit r 1 hr0 hr1 le_rfl

private theorem choiKimSugawaMax_pos_pos_neg_of_lt (hA : 0 < A) (hB : 0 < B) (hc : 0 < c)
    (hdel : B ^ 2 < deltaThresh A c) :
    choiKimSugawaMax A B (-c) =
      if deltaThresh A c ≤ B ^ 2 ∧ B < 2 * (1 - c) then
        1 - A + B ^ 2 / (4 * (1 - c))
      else if B ^ 2 < min (4 * (1 + c) ^ 2) (deltaThresh A c) then
        1 + A + B ^ 2 / (4 * (1 + c))
      else
        choiKimSugawaBoundary A B (-c) := by
  have hc1 : c < 1 := by
    have hd_pos : 0 < deltaThresh A c := lt_of_le_of_lt (sq_nonneg B) hdel
    have hcd := deltaThresh_mul_eq (A := A) hc
    have : 0 < 1 - c ^ 2 := by nlinarith [mul_pos hc hd_pos]
    nlinarith
  have hslope_le : c * Real.sqrt (1 + B ^ 2 / (4 * A * c)) ≤ 1 := by
    by_contra hgt; push Not at hgt
    linarith [(slope_fMid_nonneg_iff hA hc).mp hgt.le]
  let rv := B / (2 * (1 + c))
  have hrv_pos : 0 ≤ rv := by positivity
  have hrv_le_rP : rv ≤ rPlus A B c := by
    apply (le_rPlus_iff hA hB hc hrv_pos).mpr
    have hp_val := poly_plus_at_vertex (A := A) hB hc
    have hfac_pos : 0 < B * c / (4 * (1 + c) ^ 2) := by positivity
    have hp_np : B * c * rv ^ 2 + 4 * A * c * rv - B * A ≤ 0 := by
      dsimp [rv]; rw [hp_val]; exact mul_nonpos_of_nonneg_of_nonpos hfac_pos.le (by linarith)
    linarith
  have hrvM_le_rM : B / (2 * (1 - c)) ≤ rMinus A B c := by
    let rvM := B / (2 * (1 - c))
    have hrvM_pos : 0 ≤ rvM := by positivity
    by_contra hgt; push Not at hgt
    have hp_ge := (rMinus_le_iff hA hB hc hrvM_pos).mp hgt.le
    have hp_val := poly_minus_at_vertex (A := A) hB hc hc1
    have hfac_pos : 0 < B * c / (4 * (1 - c) ^ 2) := by positivity
    have hp_neg : B * c * rvM ^ 2 - 4 * A * c * rvM - B * A < 0 := by
      dsimp [rvM]; rw [hp_val]; exact mul_neg_of_pos_of_neg hfac_pos (by linarith)
    dsimp [rvM] at hp_ge; linarith
  have hfMid_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → fMid A B c y ≤ fMid A B c x := by
    intro x y hx hxy
    have hdiff := fMid_diff A B c x y
    nlinarith [(by nlinarith : x ^ 2 ≤ y ^ 2)]
  have hfMinus_anti : ∀ x y : ℝ, rMinus A B c ≤ x → x ≤ y →
      fMinus A B c y ≤ fMinus A B c x := by
    intro x y hx hxy
    have h1c : 0 < 1 - c := by linarith
    have hx_rv : B / (2 * (1 - c)) ≤ x := hrvM_le_rM.trans hx
    have h2 : (1 - c) * (2 * (B / (2 * (1 - c)))) = B := by field_simp [h1c.ne']
    have hsum : B ≤ (1 - c) * (x + y) := by nlinarith
    have hdiff : fMinus A B c y - fMinus A B c x = (y - x) * (B - (1 - c) * (x + y)) := by
      unfold fMinus; ring
    nlinarith
  split_ifs with h1 h2
  · exfalso; linarith [h1.1]
  · rcases lt_min_iff.mp h2 with ⟨hB_lt, _⟩
    have hB_lt' : B < 2 * (1 + c) := by
      have : 0 < 2 * (1 + c) := by linarith
      nlinarith
    have hrv_lt1 : rv < 1 := by dsimp [rv]; rw [div_lt_one (by linarith)]; exact hB_lt'
    rw [choiKimSugawaMax_radialMax_eq_iff hA hB hc]
    refine ⟨fun r _ _ ↦ ?_, ⟨rv, hrv_pos, hrv_lt1.le, ?_⟩⟩
    · unfold radialMax
      split_ifs with hrP hrM
      · exact fPlus_le_vertex A B c hc r
      · push Not at hrP
        calc fMid A B c r ≤ fMid A B c (rPlus A B c) :=
            hfMid_anti _ r (rPlus_pos hA hB hc).le hrP.le
          _ = fPlus A B c (rPlus A B c) := (fPlus_rPlus_eq_fMid hA hB hc).symm
          _ ≤ 1 + A + B ^ 2 / (4 * (1 + c)) := fPlus_le_vertex A B c hc _
      · push Not at hrM
        calc fMinus A B c r ≤ fMinus A B c (rMinus A B c) := hfMinus_anti _ r le_rfl hrM.le
          _ = fMid A B c (rMinus A B c) := fMinus_rMinus_eq_fMid hA hB hc
          _ ≤ fMid A B c (rPlus A B c) :=
            hfMid_anti _ _ (rPlus_pos hA hB hc).le (rPlus_lt_rMinus hA hB hc).le
          _ = fPlus A B c (rPlus A B c) := (fPlus_rPlus_eq_fMid hA hB hc).symm
          _ ≤ 1 + A + B ^ 2 / (4 * (1 + c)) := fPlus_le_vertex A B c hc _
    · simp only [radialMax, hrv_le_rP, ↓reduceIte]
      unfold fPlus; dsimp [rv]; field_simp [(by linarith : (1 + c) ≠ 0)]; ring
  · have hB_ge_sq : 4 * (1 + c) ^ 2 ≤ B ^ 2 := by
      by_contra hlt; push Not at hlt; exact h2 (lt_min hlt hdel)
    have hB_ge : 2 * (1 + c) ≤ B := by nlinarith
    have h1_le_rv : 1 ≤ rv := by dsimp [rv]; rw [one_le_div (by linarith)]; exact hB_ge
    have h1_le_rP : 1 ≤ rPlus A B c := h1_le_rv.trans hrv_le_rP
    rw [← radialMax_one_eq_boundary hA hB hc, choiKimSugawaMax_radialMax_eq_iff hA hB hc]
    refine ⟨fun r _ hr1 ↦ ?_, ⟨1, zero_le_one, le_rfl, rfl⟩⟩
    have hr_le_rP : r ≤ rPlus A B c := hr1.trans h1_le_rP
    simp only [radialMax, hr_le_rP, h1_le_rP, ↓reduceIte]
    have hdiff : fPlus A B c 1 - fPlus A B c r = (1 - r) * (B - (1 + c) * (r + 1)) := by
      unfold fPlus; ring
    have : (1 + c) * (r + 1) ≤ 2 * (1 + c) := by nlinarith
    nlinarith

private theorem choiKimSugawaMax_pos_pos_neg (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    choiKimSugawaMax A B (-c) =
      if deltaThresh A c ≤ B ^ 2 ∧ B < 2 * (1 - c) then
        1 - A + B ^ 2 / (4 * (1 - c))
      else if B ^ 2 < min (4 * (1 + c) ^ 2) (deltaThresh A c) then
        1 + A + B ^ 2 / (4 * (1 + c))
      else
        choiKimSugawaBoundary A B (-c) := by
  rcases le_or_gt (deltaThresh A c) (B ^ 2) with hdel | hdel
  · exact choiKimSugawaMax_pos_pos_neg_of_le hA hB hc hdel
  · exact choiKimSugawaMax_pos_pos_neg_of_lt hA hB hc hdel

end PosPosNegHelpers

private theorem choiKimSugawaMax_pos_nonneg_neg {A B c : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hc : 0 < c) :
    choiKimSugawaMax A B (-c) =
      if deltaThresh A c ≤ B ^ 2 ∧ B < 2 * (1 - c) then
        1 - A + B ^ 2 / (4 * (1 - c))
      else if B ^ 2 < min (4 * (1 + c) ^ 2) (deltaThresh A c) then
        1 + A + B ^ 2 / (4 * (1 + c))
      else
        choiKimSugawaBoundary A B (-c) := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · simpa using choiKimSugawaMax_pos_zero_neg hA hc
  · exact choiKimSugawaMax_pos_pos_neg hA hBpos hc

/-- Explicit three-branch formula for `choiKimSugawaMax A B C` when $A C < 0$:
* if $-4 A C (C^{-2} - 1) \le B^2$ and $|B| < 2 (1 - |C|)$, then
  $Y(A, B, C) = 1 - |A| + B^2 / (4 (1 - |C|))$;
* if $B^2 < \min\{4 (1 + |C|)^2,\, -4 A C (C^{-2} - 1)\}$, then
  $Y(A, B, C) = 1 + |A| + B^2 / (4 (1 + |C|))$;
* otherwise, $Y(A, B, C) = R(A, B, C)$ (`choiKimSugawaBoundary A B C`), attained on the unit
  circle. -/
theorem choiKimSugawaMax_of_mul_neg {A B C : ℝ} (hAC : A * C < 0) :
    choiKimSugawaMax A B C =
      if -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|) then
        1 - |A| + B ^ 2 / (4 * (1 - |C|))
      else if B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1)) then
        1 + |A| + B ^ 2 / (4 * (1 + |C|))
      else
        choiKimSugawaBoundary A B C := by
  have hB_red : ∀ a b c : ℝ, 0 < a → 0 < c →
      choiKimSugawaMax a b (-c) =
        if -4 * a * (-c) * ((-c)⁻¹ ^ 2 - 1) ≤ b ^ 2 ∧ |b| < 2 * (1 - |-c|) then
          1 - |a| + b ^ 2 / (4 * (1 - |-c|))
        else if b ^ 2 < min (4 * (1 + |-c|) ^ 2) (-4 * a * (-c) * ((-c)⁻¹ ^ 2 - 1)) then
          1 + |a| + b ^ 2 / (4 * (1 + |-c|))
        else
          choiKimSugawaBoundary a b (-c) := by
    intro a b c ha hc
    have hdel_eq : -4 * a * (-c) * ((-c)⁻¹ ^ 2 - 1) = deltaThresh a c := by
      unfold deltaThresh; rw [inv_neg, neg_sq]; ring
    have habsC : |-c| = c := by rw [abs_neg, abs_of_pos hc]
    rcases le_total 0 b with hb | hb
    · rw [hdel_eq, abs_of_pos ha, abs_of_nonneg hb, habsC]
      exact choiKimSugawaMax_pos_nonneg_neg ha hb hc
    · rw [← choiKimSugawaMax_neg_mid, ← choiKimSugawaBoundary_neg_mid, hdel_eq,
        abs_of_pos ha, abs_of_nonpos hb, habsC]
      simpa [neg_sq] using choiKimSugawaMax_pos_nonneg_neg ha (neg_nonneg.mpr hb) hc
  rcases mul_neg_iff.mp hAC with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · simpa using hB_red A B (-C) hA (neg_pos.mpr hC)
  · have h1 := hB_red (-A) (-B) C (neg_pos.mpr hA) hC
    rw [choiKimSugawaMax_neg_neg_neg, choiKimSugawaBoundary_neg_neg_neg] at h1
    have h4 : -4 * (-A) * (-C) * ((-C)⁻¹ ^ 2 - 1) = -4 * A * C * (C⁻¹ ^ 2 - 1) := by
      rw [inv_neg, neg_sq]; ring
    simpa [abs_neg, neg_sq, h4] using h1

/-- First interior branch of `choiKimSugawaMax_of_mul_neg` when $A C < 0$,
$-4 A C (C^{-2} - 1) \le B^2$, and $|B| < 2 (1 - |C|)$. -/
theorem choiKimSugawaMax_eq_first_of_mul_neg {A B C : ℝ} (hAC : A * C < 0)
    (h1 : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2) (h2 : |B| < 2 * (1 - |C|)) :
    choiKimSugawaMax A B C = 1 - |A| + B ^ 2 / (4 * (1 - |C|)) := by
  rw [choiKimSugawaMax_of_mul_neg hAC]
  split_ifs with hc1
  · rfl
  all_goals exfalso; exact hc1 ⟨h1, h2⟩

/-- Second interior branch of `choiKimSugawaMax_of_mul_neg` when $A C < 0$ and
$B^2 < \min\{4 (1 + |C|)^2,\, -4 A C (C^{-2} - 1)\}$. -/
theorem choiKimSugawaMax_eq_second_of_mul_neg {A B C : ℝ} (hAC : A * C < 0)
    (h : B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1))) :
    choiKimSugawaMax A B C = 1 + |A| + B ^ 2 / (4 * (1 + |C|)) := by
  rw [choiKimSugawaMax_of_mul_neg hAC]
  split_ifs with hc1
  · exfalso; linarith [hc1.1, (lt_min_iff.mp h).2]
  · rfl

/-- Unit-circle boundary branch of `choiKimSugawaMax_of_mul_neg` when $A C < 0$ and neither
interior condition holds. -/
theorem choiKimSugawaMax_eq_boundary_of_mul_neg {A B C : ℝ} (hAC : A * C < 0)
    (h1 : ¬ (-4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)))
    (h2 : ¬ (B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1)))) :
    choiKimSugawaMax A B C = choiKimSugawaBoundary A B C := by
  rw [choiKimSugawaMax_of_mul_neg hAC]
  split_ifs
  rfl

end Papers.arxiv_2608_06667
