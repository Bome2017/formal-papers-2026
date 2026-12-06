module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Cianchi, Reza Rahimi Baghbadorani,
   Anibal Sanjab, Sergio Grammatico, "Learning-Based Stackelberg Equilibrium Seeking with
   Application to Demand-Side Energy Management", arXiv:2605.00588,
   https://arxiv.org/abs/2605.00588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00588.Formulation
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Difference-of-Convex Reformulation, DCA Descent, and Data-Consistent Polyhedra

Formalization of Section III-C and the data-consistent inner approximation of Section IV of
`arXiv:2605.00588` under standard Lean axioms:

1. **Repaired DC decomposition and Proposition 1 (`main.tex:296–302`)**: `DCVar`,
   `dcFeasibleSet`, `convex_dcFeasibleSet`, `dcKKTSet`, `dcG`, `dcP`, `dcG_sub_dcP_eq`,
   `convexOn_dcG`, `convexOn_dcP`, `mem_dcKKTSet_iff_eq_paramResponse`,
   `proposition1_kkt_dc_equivalence`, and `proposition1_penalized_trustRegion_bound`.
2. **Literal paper DC functions and Note 3 counterexamples (`main.tex:296–302`)**:
   `dcFeasibleSetLiteral`, `dcGLiteral`, `dcPLiteral`,
   `erratum3_prop1_free_zeta_unbounded_counterexample`,
   `erratum3_prop1_sign_and_square_counterexample`, and
   `proposition1_penalized_trustRegion_bound_concrete_witness`.
3. **Algorithm 2 (DCA) and monotone descent (`main.tex:304–313`)**: `dcInner`, `dcPack`,
   `dcPGrad`, `hasFDerivAt_dcP`, `hasGradientAt_dcP`, `IsDCAStep`,
   `dca_step_monotone_descent`, and `dca_iterates_antitone`.
4. **Trust-region stopping criterion (`main.tex:315–322`) and data-consistent inner approximation
   (`main.tex:380–381`)**: `satisfiesDCAStoppingCrit`,
   `reducedLeaderObj_le_of_satisfiesDCAStoppingCrit`,
   `reducedLeaderObj_lt_of_satisfiesDCAStoppingCrit`, `dataConsistentRHS`,
   `mem_polyhedron_dataConsistentRHS`, `dataConsistentRHS_le`, and
   `polyhedron_dataConsistentRHS_subset`.

## Formalization notes

- In Proposition 1 (`main.tex`, line 301), leaving $\zeta \in \mathbb{R}$ free sends
  $g - p \to -\infty$ as $\zeta \to -\infty$ whenever $\langle \theta, h - G x \rangle > 0$
  (`erratum3_prop1_free_zeta_unbounded_counterexample`), and omitting squares while swapping signs
  in $\frac{1}{4}\|-A^\top\Lambda^\top y \mp x\|$ prevents $g - p$ from matching $J_0(y, x)$ on
  complementary KKT triples with $\zeta > 0$ (`erratum3_prop1_sign_and_square_counterexample`).
  Fixing $\zeta > 0$ and squaring both norm terms with matching signs yields `dcG_sub_dcP_eq`,
  exact KKT-DC equivalence over the complementary-slackness set `dcKKTSet`
  (`proposition1_kkt_dc_equivalence`), and an $O(1/\zeta)$ penalized trust-region bound over the
  linear feasible set `dcFeasibleSet` (`proposition1_penalized_trustRegion_bound`).
-/

public section

open Filter Set Topology Matrix
open scoped NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2605_00588

/-- Joint primal-tariff-multiplier decision space $(x, y, \theta)$ for the DC reformulation. -/
@[nolint defsWithUnderscore] abbrev DCVar (ι : Type*) (T q : ℕ) : Type _ :=
  EuclideanSpace ℝ ι × TariffSpace T × EuclideanSpace ℝ (Fin q)

/-! ### Part 1: Repaired DC Decomposition and KKT-Projection Equivalence -/

section DCBasic
variable {q T : ℕ} {ι : Type*} [Fintype ι]

/-- Linear KKT-constraint set
$\mathcal{Z}_0 = \{(x, y, \theta) \mid \Theta_A y - \Theta_b - x = G^\top \theta,\, G x \le h,\,
\theta \ge 0\}$. -/
@[nolint defsWithUnderscore] def dcFeasibleSet (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι) : Set (DCVar ι T q) :=
  {z | eucLin Θ_A z.2.1 - Θ_b - z.1 = eucLin Gᵀ z.2.2 ∧
    z.1 ∈ polyhedron G h ∧ ∀ r : Fin q, 0 ≤ z.2.2 r}

/-- Definitional unfolding of `dcFeasibleSet`. -/
theorem dcFeasibleSet_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι) :
    dcFeasibleSet G h Θ_A Θ_b =
      {z | eucLin Θ_A z.2.1 - Θ_b - z.1 = eucLin Gᵀ z.2.2 ∧
        z.1 ∈ polyhedron G h ∧ ∀ r : Fin q, 0 ≤ z.2.2 r} := by rfl

/-- Membership characterization for `dcFeasibleSet`. -/
@[simp, grind =] theorem mem_dcFeasibleSet_iff {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι} {z : DCVar ι T q} :
    z ∈ dcFeasibleSet G h Θ_A Θ_b ↔
      eucLin Θ_A z.2.1 - Θ_b - z.1 = eucLin Gᵀ z.2.2 ∧
        z.1 ∈ polyhedron G h ∧ ∀ r : Fin q, 0 ≤ z.2.2 r := by rfl

/-- `dcFeasibleSet` is convex over `ℝ`. -/
theorem convex_dcFeasibleSet (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι) :
    Convex ℝ (dcFeasibleSet G h Θ_A Θ_b) := by
  rintro z₁ ⟨heq₁, hx₁, hθ₁⟩ z₂ ⟨heq₂, hx₂, hθ₂⟩ a b ha hb hab
  refine ⟨?_, convex_polyhedron G h hx₁ hx₂ ha hb hab, fun r ↦ ?_⟩
  · have h1 := congrArg (fun v ↦ a • v) heq₁
    have h2 := congrArg (fun v ↦ b • v) heq₂
    have hθb : a • Θ_b + b • Θ_b = Θ_b := by rw [← add_smul, hab, one_smul]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, map_add, map_smul]
    calc a • eucLin Θ_A z₁.2.1 + b • eucLin Θ_A z₂.2.1 - Θ_b - (a • z₁.1 + b • z₂.1)
        = a • eucLin Θ_A z₁.2.1 + b • eucLin Θ_A z₂.2.1 - (a • Θ_b + b • Θ_b) -
            (a • z₁.1 + b • z₂.1) := by rw [hθb]
      _ = a • (eucLin Θ_A z₁.2.1 - Θ_b - z₁.1) +
            b • (eucLin Θ_A z₂.2.1 - Θ_b - z₂.1) := by module
      _ = a • eucLin Gᵀ z₁.2.2 + b • eucLin Gᵀ z₂.2.2 := by rw [h1, h2]
  · simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hθ₁ r)) (mul_nonneg hb (hθ₂ r))

/-- Repaired first convex component $g_\zeta(x, y, \theta)$ with fixed penalty $\zeta > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def dcG (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (ζ : ℝ)
    (z : DCVar ι T q) : ℝ :=
  μ * (⟪onesVec T, z.2.1⟫ - yBar) ^ 2 + lam * ‖z.2.1‖ ^ 2 +
    ζ * ⟪z.2.2, WithLp.toLp 2 h⟫ +
    (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) z.2.1 + z.1‖ ^ 2 +
    (ζ / 4 : ℝ) * ‖eucLin Gᵀ z.2.2 - z.1‖ ^ 2

/-- Definitional unfolding of `dcG`. -/
theorem dcG_def (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (ζ : ℝ)
    (z : DCVar ι T q) :
    dcG A Λ μ lam yBar G h ζ z =
      μ * (⟪onesVec T, z.2.1⟫ - yBar) ^ 2 + lam * ‖z.2.1‖ ^ 2 +
        ζ * ⟪z.2.2, WithLp.toLp 2 h⟫ +
        (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) z.2.1 + z.1‖ ^ 2 +
        (ζ / 4 : ℝ) * ‖eucLin Gᵀ z.2.2 - z.1‖ ^ 2 := by rfl

/-- Repaired second convex component $p_\zeta(x, y, \theta)$ with fixed penalty $\zeta > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def dcP (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) (ζ : ℝ) (z : DCVar ι T q) : ℝ :=
  (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) z.2.1 - z.1‖ ^ 2 +
    (ζ / 4 : ℝ) * ‖eucLin Gᵀ z.2.2 + z.1‖ ^ 2

/-- Definitional unfolding of `dcP`. -/
theorem dcP_def (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) (ζ : ℝ) (z : DCVar ι T q) :
    dcP A Λ G ζ z =
      (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) z.2.1 - z.1‖ ^ 2 +
        (ζ / 4 : ℝ) * ‖eucLin Gᵀ z.2.2 + z.1‖ ^ 2 := by rfl

private lemma norm_sq_convex_secant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    real_inner_smul_left, real_inner_smul_right]
  have hdiff : (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) -
      ((a * ‖u‖) ^ 2 + 2 * (a * (b * ⟪u, v⟫)) + (b * ‖v‖) ^ 2) = a * b * ‖u - v‖ ^ 2 := by
    rw [norm_sub_sq_real]
    have ha1 : a - a ^ 2 = a * b := by nlinarith
    have hb1 : b - b ^ 2 = a * b := by nlinarith
    calc (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) -
          ((a * ‖u‖) ^ 2 + 2 * (a * (b * ⟪u, v⟫)) + (b * ‖v‖) ^ 2)
        = (a - a ^ 2) * ‖u‖ ^ 2 + (b - b ^ 2) * ‖v‖ ^ 2 - 2 * a * b * ⟪u, v⟫ := by ring
      _ = a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2) := by rw [ha1, hb1]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖u - v‖)]

private lemma linear_norm_sq_secant {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : V →ₗ[ℝ] E) (z₁ z₂ : V)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖L (a • z₁ + b • z₂)‖ ^ 2 ≤ a * ‖L z₁‖ ^ 2 + b * ‖L z₂‖ ^ 2 := by
  rw [map_add, map_smul, map_smul]; exact norm_sq_convex_secant (L z₁) (L z₂) ha hb hab

/-- Global convexity of `dcG` whenever `0 ≤ μ`, `0 ≤ lam`, and `0 ≤ ζ`. -/
theorem convexOn_dcG (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (yBar : ℝ)
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ConvexOn ℝ Set.univ (dcG A Λ μ lam yBar G h ζ) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  let L₁ : DCVar ι T q →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun z ↦ -eucLin (Aᵀ * Λᵀ) z.2.1 + z.1,
      map_add' := fun u v ↦ by dsimp only [Prod.fst_add, Prod.snd_add]; rw [map_add]; module,
      map_smul' := fun c u ↦ by
        dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; rw [map_smul]; module }
  let L₂ : DCVar ι T q →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun z ↦ eucLin Gᵀ z.2.2 - z.1,
      map_add' := fun u v ↦ by dsimp only [Prod.fst_add, Prod.snd_add]; rw [map_add]; module,
      map_smul' := fun c u ↦ by
        dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; rw [map_smul]; module }
  have ht1 := norm_sq_convex_secant
    (⟪onesVec T, z₁.2.1⟫ - yBar) (⟪onesVec T, z₂.2.1⟫ - yBar) ha hb hab
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at ht1
  have hsplit : ⟪onesVec T, (a • z₁ + b • z₂).2.1⟫ - yBar =
      a * (⟪onesVec T, z₁.2.1⟫ - yBar) + b * (⟪onesVec T, z₂.2.1⟫ - yBar) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * ⟪onesVec T, z₁.2.1⟫ + b * ⟪onesVec T, z₂.2.1⟫ - yBar
        = a * ⟪onesVec T, z₁.2.1⟫ + b * ⟪onesVec T, z₂.2.1⟫ - (a + b) * yBar := by rw [hab, one_mul]
      _ = a * (⟪onesVec T, z₁.2.1⟫ - yBar) + b * (⟪onesVec T, z₂.2.1⟫ - yBar) := by ring
  rw [← hsplit] at ht1
  have ht2 := norm_sq_convex_secant z₁.2.1 z₂.2.1 ha hb hab
  have ht3 : ⟪(a • z₁ + b • z₂).2.2, WithLp.toLp 2 h⟫ =
      a * ⟪z₁.2.2, WithLp.toLp 2 h⟫ + b * ⟪z₂.2.2, WithLp.toLp 2 h⟫ := by
    simp only [Prod.snd_add, Prod.smul_snd, inner_add_left, real_inner_smul_left]
  have ht4 := linear_norm_sq_secant L₁ z₁ z₂ ha hb hab
  have ht5 := linear_norm_sq_secant L₂ z₁ z₂ ha hb hab
  dsimp only [L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk] at ht4 ht5
  have hm1 : μ * (⟪onesVec T, (a • z₁ + b • z₂).2.1⟫ - yBar) ^ 2 ≤
      a * (μ * (⟪onesVec T, z₁.2.1⟫ - yBar) ^ 2) +
        b * (μ * (⟪onesVec T, z₂.2.1⟫ - yBar) ^ 2) := by
    calc μ * (⟪onesVec T, (a • z₁ + b • z₂).2.1⟫ - yBar) ^ 2
        ≤ μ * (a * (⟪onesVec T, z₁.2.1⟫ - yBar) ^ 2 +
            b * (⟪onesVec T, z₂.2.1⟫ - yBar) ^ 2) := mul_le_mul_of_nonneg_left ht1 hμ
      _ = a * (μ * (⟪onesVec T, z₁.2.1⟫ - yBar) ^ 2) +
            b * (μ * (⟪onesVec T, z₂.2.1⟫ - yBar) ^ 2) := by ring
  have hm2 : lam * ‖(a • z₁ + b • z₂).2.1‖ ^ 2 ≤
      a * (lam * ‖z₁.2.1‖ ^ 2) + b * (lam * ‖z₂.2.1‖ ^ 2) := by
    simp only [Prod.snd_add, Prod.smul_snd]
    calc lam * ‖a • z₁.2.1 + b • z₂.2.1‖ ^ 2
        ≤ lam * (a * ‖z₁.2.1‖ ^ 2 + b * ‖z₂.2.1‖ ^ 2) := mul_le_mul_of_nonneg_left ht2 hlam
      _ = a * (lam * ‖z₁.2.1‖ ^ 2) + b * (lam * ‖z₂.2.1‖ ^ 2) := by ring
  have hm3 : ζ * ⟪(a • z₁ + b • z₂).2.2, WithLp.toLp 2 h⟫ =
      a * (ζ * ⟪z₁.2.2, WithLp.toLp 2 h⟫) + b * (ζ * ⟪z₂.2.2, WithLp.toLp 2 h⟫) := by
    rw [ht3]; ring
  have hm4 := mul_le_mul_of_nonneg_left ht4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hm5 : (ζ / 4 : ℝ) * ‖eucLin Gᵀ (a • z₁ + b • z₂).2.2 - (a • z₁ + b • z₂).1‖ ^ 2 ≤
      a * ((ζ / 4 : ℝ) * ‖eucLin Gᵀ z₁.2.2 - z₁.1‖ ^ 2) +
        b * ((ζ / 4 : ℝ) * ‖eucLin Gᵀ z₂.2.2 - z₂.1‖ ^ 2) := by
    calc (ζ / 4 : ℝ) * ‖eucLin Gᵀ (a • z₁ + b • z₂).2.2 - (a • z₁ + b • z₂).1‖ ^ 2
        ≤ (ζ / 4 : ℝ) * (a * ‖eucLin Gᵀ z₁.2.2 - z₁.1‖ ^ 2 +
            b * ‖eucLin Gᵀ z₂.2.2 - z₂.1‖ ^ 2) := mul_le_mul_of_nonneg_left ht5 (by linarith)
      _ = a * ((ζ / 4 : ℝ) * ‖eucLin Gᵀ z₁.2.2 - z₁.1‖ ^ 2) +
            b * ((ζ / 4 : ℝ) * ‖eucLin Gᵀ z₂.2.2 - z₂.1‖ ^ 2) := by ring
  simp only [dcG_def, smul_eq_mul]; linarith

/-- Global convexity of `dcP` whenever `0 ≤ ζ`. -/
theorem convexOn_dcP (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ConvexOn ℝ Set.univ (dcP A Λ G ζ) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  let L₁ : DCVar ι T q →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun z ↦ -eucLin (Aᵀ * Λᵀ) z.2.1 - z.1,
      map_add' := fun u v ↦ by dsimp only [Prod.fst_add, Prod.snd_add]; rw [map_add]; module,
      map_smul' := fun c u ↦ by
        dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; rw [map_smul]; module }
  let L₂ : DCVar ι T q →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun z ↦ eucLin Gᵀ z.2.2 + z.1,
      map_add' := fun u v ↦ by dsimp only [Prod.fst_add, Prod.snd_add]; rw [map_add]; module,
      map_smul' := fun c u ↦ by
        dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; rw [map_smul]; module }
  have ht1 := linear_norm_sq_secant L₁ z₁ z₂ ha hb hab
  have ht2 := linear_norm_sq_secant L₂ z₁ z₂ ha hb hab
  dsimp only [L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk] at ht1 ht2
  simp only [dcP_def, smul_eq_mul]; nlinarith [show 0 ≤ ζ / 4 by linarith]

end DCBasic

section DCKKTAndProp1
variable {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complementary KKT set $\mathcal{Z}_{\mathrm{KKT}} = \{(x, y, \theta) \in \mathcal{Z}_0 \mid
\langle \theta, h - G x \rangle = 0\}$. -/
@[nolint defsWithUnderscore] def dcKKTSet (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι) : Set (DCVar ι T q) :=
  {z | z ∈ dcFeasibleSet G h Θ_A Θ_b ∧ ⟪z.2.2, WithLp.toLp 2 h - eucLin G z.1⟫ = 0}

/-- Definitional unfolding of `dcKKTSet`. -/
theorem dcKKTSet_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι) :
    dcKKTSet G h Θ_A Θ_b =
      {z | z ∈ dcFeasibleSet G h Θ_A Θ_b ∧ ⟪z.2.2, WithLp.toLp 2 h - eucLin G z.1⟫ = 0} := by rfl

/-- Membership characterization for `dcKKTSet`. -/
@[simp, grind =] theorem mem_dcKKTSet_iff {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι} {z : DCVar ι T q} :
    z ∈ dcKKTSet G h Θ_A Θ_b ↔
      z ∈ dcFeasibleSet G h Θ_A Θ_b ∧ ⟪z.2.2, WithLp.toLp 2 h - eucLin G z.1⟫ = 0 := by rfl

/-- Every point in `dcFeasibleSet` satisfies $\langle \theta, h - G x \rangle \ge 0$. -/
theorem inner_multiplier_slack_nonneg_of_mem_dcFeasibleSet {G : Matrix (Fin q) ι ℝ}
    {h : Fin q → ℝ} {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι}
    {z : DCVar ι T q} (hz : z ∈ dcFeasibleSet G h Θ_A Θ_b) :
    0 ≤ ⟪z.2.2, WithLp.toLp 2 h - eucLin G z.1⟫ := by
  rw [PiLp.inner_apply]; refine Finset.sum_nonneg fun r _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  exact mul_nonneg (sub_nonneg.mpr (mem_polyhedron_iff_eucLin.mp hz.2.1 r)) (hz.2.2 r)

/-- Coordinatewise complementary slackness equivalence on `dcFeasibleSet`. -/
theorem mem_dcKKTSet_iff_forall_mul_eq_zero {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι} {z : DCVar ι T q} :
    z ∈ dcKKTSet G h Θ_A Θ_b ↔
      z ∈ dcFeasibleSet G h Θ_A Θ_b ∧ ∀ r : Fin q, z.2.2 r * (h r - eucLin G z.1 r) = 0 := by
  rw [mem_dcKKTSet_iff]; refine and_congr_right fun hz ↦ ?_
  rw [PiLp.inner_apply, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left, PiLp.sub_apply, RCLike.inner_apply,
      conj_trivial, mul_comm]
  · intro r _; simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    exact mul_nonneg (sub_nonneg.mpr (mem_polyhedron_iff_eucLin.mp hz.2.1 r)) (hz.2.2 r)

private lemma quarter_norm_add_sq_sub_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    (1 / 4 : ℝ) * ‖u + v‖ ^ 2 - (1 / 4 : ℝ) * ‖u - v‖ ^ 2 = ⟪u, v⟫ := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

private lemma zeta_penalty_norm_diff (G : Matrix (Fin q) ι ℝ) (ζ : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ (Fin q)) :
    (ζ / 4 : ℝ) * ‖eucLin Gᵀ θ - x‖ ^ 2 - (ζ / 4 : ℝ) * ‖eucLin Gᵀ θ + x‖ ^ 2 =
      -ζ * ⟪θ, eucLin G x⟫ := by
  have hq := quarter_norm_add_sq_sub_norm_sub_sq (eucLin Gᵀ θ) (-x)
  rw [← sub_eq_add_neg, sub_neg_eq_add, inner_neg_right, inner_eucLin_left,
    transpose_transpose] at hq
  calc (ζ / 4 : ℝ) * ‖eucLin Gᵀ θ - x‖ ^ 2 - (ζ / 4 : ℝ) * ‖eucLin Gᵀ θ + x‖ ^ 2
      = ζ * ((1 / 4 : ℝ) * ‖eucLin Gᵀ θ - x‖ ^ 2 - (1 / 4 : ℝ) * ‖eucLin Gᵀ θ + x‖ ^ 2) := by ring
    _ = -ζ * ⟪θ, eucLin G x⟫ := by rw [hq]; ring

/-- Exact algebraic DC identity
$g_\zeta(x, y, \theta) - p_\zeta(x, y, \theta) = J_0(y, x) + \zeta \langle \theta, h - G x \rangle$.
-/
theorem dcG_sub_dcP_eq (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (ζ : ℝ) (z : DCVar ι T q) :
    dcG A Λ μ lam yBar G h ζ z - dcP A Λ G ζ z =
      leaderObj A Λ μ lam yBar z.2.1 z.1 +
        ζ * ⟪z.2.2, WithLp.toLp 2 h - eucLin G z.1⟫ := by
  have h1 : (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) z.2.1 + z.1‖ ^ 2 -
      (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) z.2.1 - z.1‖ ^ 2 = -⟪z.2.1, eucLin (Λ * A) z.1⟫ := by
    rw [quarter_norm_add_sq_sub_norm_sub_sq, inner_neg_left, inner_eucLin_left, transpose_mul,
      transpose_transpose, transpose_transpose]
  have h2 := zeta_penalty_norm_diff G ζ z.1 z.2.2
  rw [dcG_def, dcP_def, leaderObj_def, inner_sub_right]; linarith

/-- On `dcKKTSet`, the DC difference `dcG - dcP` reduces identically to `leaderObj`. -/
theorem dcG_sub_dcP_eq_leaderObj_of_mem_dcKKTSet {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι}
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar ζ : ℝ)
    {z : DCVar ι T q} (hz : z ∈ dcKKTSet G h Θ_A Θ_b) :
    dcG A Λ μ lam yBar G h ζ z - dcP A Λ G ζ z = leaderObj A Λ μ lam yBar z.2.1 z.1 := by
  rw [dcG_sub_dcP_eq, hz.2, mul_zero, add_zero]

/-- KKT characterization of polyhedral projection via Farkas' lemma: there exists $\theta \ge 0$
with $(x, y, \theta) \in \mathrm{dcKKTSet}$ iff
$x = \mathrm{paramResponse}\ G\ h\ \mathrm{hne}\ \Theta_A\ \Theta_b\ y$. -/
theorem mem_dcKKTSet_iff_eq_paramResponse {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (y : TariffSpace T) :
    (∃ θ : EuclideanSpace ℝ (Fin q), (x, y, θ) ∈ dcKKTSet G h Θ_A Θ_b) ↔
      x = paramResponse G h hne Θ_A Θ_b y := by
  classical
  set w := eucLin Θ_A y - Θ_b
  rw [paramResponse_def, eq_projPolyhedron_iff hne]
  refine ⟨?_, ?_⟩
  · rintro ⟨θ, ⟨hstat, hx_mem, hθ_nonneg⟩, hcomp⟩
    refine ⟨hx_mem, fun z hz ↦ ?_⟩
    have hadj : ⟪w - x, z - x⟫ =
        ⟪θ, eucLin G z - WithLp.toLp 2 h⟫ + ⟪θ, WithLp.toLp 2 h - eucLin G x⟫ := by
      calc ⟪w - x, z - x⟫ = ⟪θ, eucLin G (z - x)⟫ := by
            rw [hstat, inner_eucLin_left, transpose_transpose]
        _ = ⟪θ, (eucLin G z - WithLp.toLp 2 h) + (WithLp.toLp 2 h - eucLin G x)⟫ := by
          rw [map_sub, sub_add_sub_cancel]
        _ = ⟪θ, eucLin G z - WithLp.toLp 2 h⟫ + ⟪θ, WithLp.toLp 2 h - eucLin G x⟫ :=
          inner_add_right _ _ _
    rw [hadj, hcomp, add_zero, PiLp.inner_apply]
    refine Finset.sum_nonpos fun r _ ↦ ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (mem_polyhedron_iff_eucLin.mp hz r)) (hθ_nonneg r)
  · rintro ⟨hx_mem, hvi⟩
    let κ := {r : Fin q // eucLin G x r = h r}
    let f : κ → StrongDual ℝ (EuclideanSpace ℝ ι) := fun k ↦
      -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 (G k.1)))
    let g : StrongDual ℝ (EuclideanSpace ℝ ι) :=
      -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (w - x))
    have hf_eval (k : κ) (d : EuclideanSpace ℝ ι) : f k d = -eucLin G d k.1 := by
      simp only [f, neg_apply, InnerProductSpace.toDual_apply_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, eucLin_apply, mulVec, dotProduct]
      rw [neg_inj]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hg_eval (d : EuclideanSpace ℝ ι) : g d = -⟪w - x, d⟫ := by
      simp only [g, neg_apply, InnerProductSpace.toDual_apply_apply]
    have hfarkas : ∀ d : EuclideanSpace ℝ ι, (∀ k : κ, 0 ≤ f k d) → 0 ≤ g d := by
      intro d hd; rw [hg_eval, Left.nonneg_neg_iff]
      let s : Fin q → ℝ := fun r ↦
        if eucLin G x r = h r then 1 else (h r - eucLin G x r) / (|eucLin G d r| + 1)
      have hs_pos (r : Fin q) : 0 < s r := by
        dsimp only [s]; split_ifs with hact
        · exact zero_lt_one
        · exact div_pos
            (sub_pos.mpr (lt_of_le_of_ne (mem_polyhedron_iff_eucLin.mp hx_mem r) hact))
            (by positivity)
      let t : ℝ := 1 / (1 + ∑ r : Fin q, 1 / s r)
      have hdenom_pos : 0 < 1 + ∑ r : Fin q, 1 / s r := by
        linarith [Finset.sum_nonneg (s := Finset.univ)
          (fun r _ ↦ one_div_nonneg.mpr (hs_pos r).le)]
      have ht_pos : 0 < t := one_div_pos.mpr hdenom_pos
      have ht_le (r : Fin q) : t ≤ s r := by
        have hinv_le : 1 / s r ≤ 1 + ∑ r' : Fin q, 1 / s r' := by
          linarith [Finset.single_le_sum (f := fun r' : Fin q ↦ 1 / s r')
            (fun r' _ ↦ one_div_nonneg.mpr (hs_pos r').le) (Finset.mem_univ r)]
        rw [div_le_iff₀ hdenom_pos]
        have hmul := mul_le_mul_of_nonneg_left hinv_le (hs_pos r).le
        rw [mul_one_div_cancel (hs_pos r).ne'] at hmul; linarith
      have hz_mem : x + t • d ∈ polyhedron G h := by
        rw [mem_polyhedron_iff_eucLin]; intro r
        rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hact : eucLin G x r = h r
        · have hdr : eucLin G d r ≤ 0 := by
            have hfk := hd ⟨r, hact⟩; rw [hf_eval] at hfk; linarith
          nlinarith
        · have htr : t ≤ (h r - eucLin G x r) / (|eucLin G d r| + 1) := by
            have hle := ht_le r; dsimp only [s] at hle
            rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hact] at hle
          have hmul := (le_div_iff₀ (by positivity : 0 < |eucLin G d r| + 1)).mp htr
          have hle1 : t * eucLin G d r ≤ t * (|eucLin G d r| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (eucLin G d r)]) ht_pos.le
          linarith
      have hvi_z := hvi (x + t • d) hz_mem
      rw [add_sub_cancel_left, real_inner_smul_right] at hvi_z; nlinarith
    obtain ⟨c, hc_nonneg, hc_sum⟩ :=
      Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f g hfarkas
    let θ : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 fun r : Fin q ↦
      if hr : eucLin G x r = h r then c ⟨r, hr⟩ else 0
    refine ⟨θ, ⟨?_, hx_mem, fun r ↦ ?_⟩, ?_⟩
    · refine ext_inner_right ℝ fun d ↦ ?_
      rw [inner_eucLin_left, transpose_transpose, PiLp.inner_apply]
      have hsum_eq : ∑ r : Fin q, ⟪θ r, eucLin G d r⟫ = ∑ k : κ, c k * eucLin G d k.1 := by
        simp only [θ, RCLike.inner_apply, conj_trivial]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q))
          (fun r ↦ eucLin G x r = h r)]
        have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ ¬eucLin G x r = h r),
            ((eucLin G) d).ofLp r *
              (if hr : eucLin G x r = h r then c ⟨r, hr⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            rw [dite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hr).2, mul_zero]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun r hr ↦ (⟨r, (Finset.mem_filter.mp hr).2⟩ : κ))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
          (fun k _ ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
          (fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2, mul_comm])
      have hcomb := congrArg (fun φ : StrongDual ℝ (EuclideanSpace ℝ ι) ↦ φ d) hc_sum
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, hf_eval, hg_eval, mul_neg, Finset.sum_neg_distrib] at hcomb
      change ⟪w - x, d⟫ = ∑ r : Fin q, ⟪θ r, eucLin G d r⟫; linarith
    · dsimp only [θ]; split_ifs with hr <;> [exact hc_nonneg ⟨r, hr⟩; exact le_rfl]
    · rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [θ, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      split_ifs with hr <;> simp [hr]

/-- Exact range equality between `reducedLeaderObj` and `dcG - dcP` on `dcKKTSet`. -/
theorem range_reducedLeaderObj_eq_image_dcKKTSet {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar ζ : ℝ) :
    Set.range (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar) =
      (fun z ↦ dcG A Λ μ lam yBar G h ζ z - dcP A Λ G ζ z) '' dcKKTSet G h Θ_A Θ_b := by
  ext v; simp only [Set.mem_range, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨θ, hθ⟩ := (mem_dcKKTSet_iff_eq_paramResponse hne Θ_A Θ_b
      (paramResponse G h hne Θ_A Θ_b y) y).mpr rfl
    exact ⟨(paramResponse G h hne Θ_A Θ_b y, y, θ), hθ,
      by rw [dcG_sub_dcP_eq_leaderObj_of_mem_dcKKTSet A Λ μ lam yBar ζ hθ, reducedLeaderObj_def]⟩
  · rintro ⟨⟨x, y, θ⟩, hmem, rfl⟩
    have hx := (mem_dcKKTSet_iff_eq_paramResponse hne Θ_A Θ_b x y).mp ⟨θ, hmem⟩
    exact ⟨y, by
      rw [dcG_sub_dcP_eq_leaderObj_of_mem_dcKKTSet A Λ μ lam yBar ζ hmem, reducedLeaderObj_def, hx]⟩

/-- **Repaired Proposition 1 (Exact KKT-DC equivalence)**: `yStar` is a global Stackelberg
equilibrium (`IsStackelbergEq`) iff there exist `xStar, θStar` with
`(xStar, yStar, θStar) ∈ dcKKTSet` minimizing `dcG - dcP` over `dcKKTSet`, with equal infima. -/
theorem proposition1_kkt_dc_equivalence {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar ζ : ℝ) (yStar : TariffSpace T) :
    (IsStackelbergEq G h hne Θ_A Θ_b A Λ μ lam yBar yStar ↔
      ∃ (xStar : EuclideanSpace ℝ ι) (θStar : EuclideanSpace ℝ (Fin q)),
        (xStar, yStar, θStar) ∈ dcKKTSet G h Θ_A Θ_b ∧
        ∀ z ∈ dcKKTSet G h Θ_A Θ_b,
          dcG A Λ μ lam yBar G h ζ (xStar, yStar, θStar) -
            dcP A Λ G ζ (xStar, yStar, θStar) ≤
          dcG A Λ μ lam yBar G h ζ z - dcP A Λ G ζ z) ∧
    sInf (Set.range (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar)) =
      sInf ((fun z ↦ dcG A Λ μ lam yBar G h ζ z - dcP A Λ G ζ z) '' dcKKTSet G h Θ_A Θ_b) := by
  refine ⟨⟨fun hse ↦ ?_, ?_⟩,
    congrArg sInf (range_reducedLeaderObj_eq_image_dcKKTSet hne Θ_A Θ_b A Λ μ lam yBar ζ)⟩
  · set xStar := paramResponse G h hne Θ_A Θ_b yStar
    obtain ⟨θStar, hmemStar⟩ :=
      (mem_dcKKTSet_iff_eq_paramResponse hne Θ_A Θ_b xStar yStar).mpr rfl
    refine ⟨xStar, θStar, hmemStar, fun ⟨x, y, θ⟩ hz ↦ ?_⟩
    have hx := (mem_dcKKTSet_iff_eq_paramResponse hne Θ_A Θ_b x y).mp ⟨θ, hz⟩
    rw [dcG_sub_dcP_eq_leaderObj_of_mem_dcKKTSet A Λ μ lam yBar ζ hmemStar,
      dcG_sub_dcP_eq_leaderObj_of_mem_dcKKTSet A Λ μ lam yBar ζ hz, hx]
    simpa only [reducedLeaderObj_def] using isStackelbergEq_iff.mp hse y
  · rintro ⟨xStar, θStar, hmemStar, hmin⟩
    rw [isStackelbergEq_iff]; intro y
    have hxStar := (mem_dcKKTSet_iff_eq_paramResponse hne Θ_A Θ_b xStar yStar).mp ⟨θStar, hmemStar⟩
    obtain ⟨θ, hmem⟩ := (mem_dcKKTSet_iff_eq_paramResponse hne Θ_A Θ_b
      (paramResponse G h hne Θ_A Θ_b y) y).mpr rfl
    have hle := hmin (paramResponse G h hne Θ_A Θ_b y, y, θ) hmem
    rw [dcG_sub_dcP_eq_leaderObj_of_mem_dcKKTSet A Λ μ lam yBar ζ hmemStar,
      dcG_sub_dcP_eq_leaderObj_of_mem_dcKKTSet A Λ μ lam yBar ζ hmem, hxStar] at hle
    simpa only [← reducedLeaderObj_def] using hle

/-- Quadratic projection residual bound $\|x - x^*(y)\|^2 \le \langle \theta, h - G x \rangle$ on
`dcFeasibleSet`. -/
theorem norm_sub_paramResponse_sq_le_inner {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    {z : DCVar ι T q} (hz : z ∈ dcFeasibleSet G h Θ_A Θ_b) :
    ‖z.1 - paramResponse G h hne Θ_A Θ_b z.2.1‖ ^ 2 ≤
      ⟪z.2.2, WithLp.toLp 2 h - eucLin G z.1⟫ := by
  set w := eucLin Θ_A z.2.1 - Θ_b; set xStar := paramResponse G h hne Θ_A Θ_b z.2.1
  have hvi : ⟪w - xStar, z.1 - xStar⟫ ≤ 0 := by
    dsimp only [xStar]; rw [paramResponse_def]
    exact inner_projPolyhedron_le_zero hne w hz.2.1
  have hsq : ‖z.1 - xStar‖ ^ 2 ≤ ⟪w - z.1, xStar - z.1⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have hsplit : ⟪z.1 - xStar, z.1 - xStar⟫ =
        ⟪w - xStar, z.1 - xStar⟫ + ⟪w - z.1, xStar - z.1⟫ := by
      rw [← sub_neg_eq_add, ← inner_neg_right, neg_sub, ← inner_sub_left]; congr 1; abel
    linarith
  have hadj : ⟪w - z.1, xStar - z.1⟫ =
      ⟪z.2.2, eucLin G xStar - WithLp.toLp 2 h⟫ + ⟪z.2.2, WithLp.toLp 2 h - eucLin G z.1⟫ := by
    calc ⟪w - z.1, xStar - z.1⟫ = ⟪z.2.2, eucLin G (xStar - z.1)⟫ := by
          rw [hz.1, inner_eucLin_left, transpose_transpose]
      _ = ⟪z.2.2, (eucLin G xStar - WithLp.toLp 2 h) + (WithLp.toLp 2 h - eucLin G z.1)⟫ := by
        rw [map_sub, sub_add_sub_cancel]
      _ = ⟪z.2.2, eucLin G xStar - WithLp.toLp 2 h⟫ + ⟪z.2.2, WithLp.toLp 2 h - eucLin G z.1⟫ :=
        inner_add_right _ _ _
  have hnonpos : ⟪z.2.2, eucLin G xStar - WithLp.toLp 2 h⟫ ≤ 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun r _ ↦ ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (mem_polyhedron_iff_eucLin.mp (paramResponse_mem G h hne Θ_A Θ_b z.2.1) r))
      (hz.2.2 r)
  linarith

/-- **Repaired Proposition 1 (Quantitative $O(1/\zeta)$ penalized trust-region bound)**: for
$\zeta > 0$ and $z = (x, y, \theta) \in \mathrm{dcFeasibleSet}$ with $y \in \bar{B}(y_K, \rho)$,
$J_0(y, x^*(y)) - \frac{L^2}{4\zeta} \le g_\zeta(z) - p_\zeta(z)$ where
$L = (\|y_K\| + \rho)\|\Lambda A\|$. -/
theorem proposition1_penalized_trustRegion_bound {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (y_K : TariffSpace T) (ρ : ℝ)
    {z : DCVar ι T q} (hz : z ∈ dcFeasibleSet G h Θ_A Θ_b)
    (hy : z.2.1 ∈ Metric.closedBall y_K ρ) :
    let L := (‖y_K‖ + ρ) * ‖eucLin (Λ * A)‖
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar z.2.1 - (L ^ 2) / (4 * ζ) ≤
      dcG A Λ μ lam yBar G h ζ z - dcP A Λ G ζ z := by
  intro L; set xStar := paramResponse G h hne Θ_A Θ_b z.2.1
  set s := ⟪z.2.2, WithLp.toLp 2 h - eucLin G z.1⟫
  have hs_bound := norm_sub_paramResponse_sq_le_inner hne Θ_A Θ_b hz
  have hy_norm : ‖z.2.1‖ ≤ ‖y_K‖ + ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    linarith [show ‖z.2.1‖ ≤ ‖y_K‖ + ‖z.2.1 - y_K‖ by
      simpa [add_sub_cancel] using norm_add_le y_K (z.2.1 - y_K)]
  have hobj_diff : -L * ‖z.1 - xStar‖ ≤
      leaderObj A Λ μ lam yBar z.2.1 z.1 -
        reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar z.2.1 := by
    rw [reducedLeaderObj_def, leaderObj_sub_right]
    have hcs : ⟪z.2.1, eucLin (Λ * A) (z.1 - xStar)⟫ ≤ L * ‖z.1 - xStar‖ := by
      calc ⟪z.2.1, eucLin (Λ * A) (z.1 - xStar)⟫
          ≤ ‖z.2.1‖ * (‖eucLin (Λ * A)‖ * ‖z.1 - xStar‖) :=
            (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left ((eucLin (Λ * A)).le_opNorm _) (norm_nonneg _))
        _ ≤ L * ‖z.1 - xStar‖ := by
            have hmul := mul_le_mul_of_nonneg_right hy_norm
              (by positivity : 0 ≤ ‖eucLin (Λ * A)‖ * ‖z.1 - xStar‖)
            dsimp only [L]; linarith
    linarith
  have hyoung : L * ‖z.1 - xStar‖ ≤ ζ * s + (L ^ 2) / (4 * ζ) := by
    have hsq := sq_nonneg (2 * ζ * ‖z.1 - xStar‖ - L)
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4 * ζ)]
    nlinarith [mul_le_mul_of_nonneg_left hs_bound hζ.le]
  rw [dcG_sub_dcP_eq]; linarith

end DCKKTAndProp1

/-! ### Part 2: Literal Paper DC Functions and Erratum 3 Counterexamples -/

section Erratum3Counterexamples
variable {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Literal feasible set $\mathcal{Z}$ in Proposition 1 (`main.tex`, line 301) with free
$\zeta \in \mathbb{R}$. -/
@[nolint defsWithUnderscore] def dcFeasibleSetLiteral (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι) : Set (DCVar ι T q × ℝ) :=
  {w | w.1 ∈ dcFeasibleSet G h Θ_A Θ_b}

/-- Literal first function $g(x, y, \theta, \zeta)$ from Proposition 1 (`main.tex`, line 301). -/
@[nolint defsWithUnderscore]
noncomputable def dcGLiteral (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (w : DCVar ι T q × ℝ) : ℝ :=
  μ * (⟪onesVec T, w.1.2.1⟫ - yBar) ^ 2 + lam * ‖w.1.2.1‖ ^ 2 +
    w.2 * ⟪w.1.2.2, WithLp.toLp 2 h⟫ +
    (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) w.1.2.1 - w.1.1‖ +
    (w.2 / 4 : ℝ) * ‖eucLin Gᵀ w.1.2.2 - w.1.1‖ ^ 2

/-- Literal second function $p(x, y, \theta, \zeta)$ from Proposition 1 (`main.tex`, line 301). -/
@[nolint defsWithUnderscore]
noncomputable def dcPLiteral (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) (w : DCVar ι T q × ℝ) : ℝ :=
  (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) w.1.2.1 + w.1.1‖ +
    (w.2 / 4 : ℝ) * ‖eucLin Gᵀ w.1.2.2 + w.1.1‖ ^ 2

/-- Exact dependence of `dcGLiteral - dcPLiteral` on the free scalar variable $\zeta$. -/
theorem dcGLiteral_sub_dcPLiteral_eq (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (w : DCVar ι T q × ℝ) :
    dcGLiteral A Λ μ lam yBar G h w - dcPLiteral A Λ G w =
      (μ * (⟪onesVec T, w.1.2.1⟫ - yBar) ^ 2 + lam * ‖w.1.2.1‖ ^ 2 +
        (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) w.1.2.1 - w.1.1‖ -
        (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) w.1.2.1 + w.1.1‖) +
      w.2 * ⟪w.1.2.2, WithLp.toLp 2 h - eucLin G w.1.1⟫ := by
  have h2 := zeta_penalty_norm_diff G w.2 w.1.1 w.1.2.2
  rw [dcGLiteral, dcPLiteral, inner_sub_right]; linarith

/-- Whenever $\langle \theta, h - G x \rangle > 0$, `dcGLiteral - dcPLiteral` diverges to $-\infty$
as $\zeta \to -\infty$. -/
theorem tendsto_dcGLiteral_sub_dcPLiteral_atBot (A : Matrix (Fin T) ι ℝ)
    (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (x : EuclideanSpace ℝ ι) (y : TariffSpace T) (θ : EuclideanSpace ℝ (Fin q))
    (hs : 0 < ⟪θ, WithLp.toLp 2 h - eucLin G x⟫) :
    Tendsto (fun ζ : ℝ ↦
      dcGLiteral A Λ μ lam yBar G h ((x, y, θ), ζ) - dcPLiteral A Λ G ((x, y, θ), ζ))
      atBot atBot := by
  rw [Filter.tendsto_atBot]; intro B
  let c := μ * (⟪onesVec T, y⟫ - yBar) ^ 2 + lam * ‖y‖ ^ 2 +
    (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) y - x‖ - (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) y + x‖
  let s := ⟪θ, WithLp.toLp 2 h - eucLin G x⟫
  filter_upwards [Filter.eventually_le_atBot ((B - c) / s)] with ζ hζ
  rw [dcGLiteral_sub_dcPLiteral_eq]
  have hmul := (le_div_iff₀ hs).mp hζ; dsimp only [c, s] at hmul; linarith

private def erratum3G : Matrix (Fin 2) (Fin 1) ℝ := fun r _ ↦ if r = 0 then 1 else -1
private def erratum3H : Fin 2 → ℝ := fun _ ↦ 10
private def erratum3A : Matrix (Fin 1) (Fin 1) ℝ := 1
private def erratum3Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
private def erratum3ΘA : Matrix (Fin 1) (Fin 1) ℝ := 0

private lemma erratum3_mem_polyhedron_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ polyhedron erratum3G erratum3H ↔ -10 ≤ x 0 ∧ x 0 ≤ 10 := by
  rw [mem_polyhedron_iff]; refine ⟨fun hx ↦ ?_, fun ⟨hlo, hhi⟩ r ↦ ?_⟩
  · have h0 : x 0 ≤ 10 := by simpa [erratum3G, erratum3H, mulVec, dotProduct] using hx 0
    have h1 : -x 0 ≤ 10 := by simpa [erratum3G, erratum3H, mulVec, dotProduct] using hx 1
    exact ⟨by linarith, h0⟩
  · fin_cases r <;> simp [erratum3G, erratum3H, mulVec, dotProduct] <;> linarith

private lemma erratum3_polyhedron_props :
    (polyhedron erratum3G erratum3H).Nonempty ∧
      IsCompact (polyhedron erratum3G erratum3H) ∧
      (interior (polyhedron erratum3G erratum3H)).Nonempty := by
  have hne : (polyhedron erratum3G erratum3H).Nonempty :=
    ⟨0, (erratum3_mem_polyhedron_iff 0).mpr (by norm_num)⟩
  have hbd : Bornology.IsBounded (polyhedron erratum3G erratum3H) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
    refine ⟨10, fun x hx ↦ ?_⟩; rw [Metric.mem_closedBall, dist_zero_right]
    have hx' := (erratum3_mem_polyhedron_iff x).mp hx
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]; nlinarith
  have hcomp : IsCompact (polyhedron erratum3G erratum3H) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polyhedron erratum3G erratum3H, hbd⟩
  have hint : (interior (polyhedron erratum3G erratum3H)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 5)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsq : |x 0| ^ 2 ≤ 5 ^ 2 := by
      have hle : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg x]
    have hcoord := abs_le.mp (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    exact (erratum3_mem_polyhedron_iff x).mpr ⟨by linarith, by linarith⟩
  exact ⟨hne, hcomp, hint⟩

/-- **Erratum 3 Counterexample (Free $\zeta$ unboundedness)**: on $[-10, 10]$ with
$\mu = \lambda = 1 > 0$, there exists a feasible triple $(x, y, \theta)$ with
$\langle \theta, h - G x \rangle > 0$ such that
$((x, y, \theta), \zeta) \in \mathcal{Z}_{\mathrm{lit}}$ for all $\zeta \in \mathbb{R}$ and
$g_{\mathrm{lit}} - p_{\mathrm{lit}} \to -\infty$ as $\zeta \to -\infty$. -/
theorem erratum3_prop1_free_zeta_unbounded_counterexample :
    ∃ (G : Matrix (Fin 2) (Fin 1) ℝ) (h : Fin 2 → ℝ)
      (Θ_A : Matrix (Fin 1) (Fin 1) ℝ) (Θ_b : EuclideanSpace ℝ (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℝ) (Λ : Matrix (Fin 1) (Fin 1) ℝ)
      (μ lam yBar : ℝ)
      (x : EuclideanSpace ℝ (Fin 1)) (y : TariffSpace 1) (θ : EuclideanSpace ℝ (Fin 2)),
      0 < μ ∧ 0 < lam ∧ (polyhedron G h).Nonempty ∧
      IsCompact (polyhedron G h) ∧ (interior (polyhedron G h)).Nonempty ∧
      (∀ ζ : ℝ, ((x, y, θ), ζ) ∈ dcFeasibleSetLiteral G h Θ_A Θ_b) ∧
      0 < ⟪θ, WithLp.toLp 2 h - eucLin G x⟫ ∧
      Tendsto (fun ζ : ℝ ↦
        dcGLiteral A Λ μ lam yBar G h ((x, y, θ), ζ) -
          dcPLiteral A Λ G ((x, y, θ), ζ))
        atBot atBot := by
  obtain ⟨hne, hcomp, hint⟩ := erratum3_polyhedron_props
  let Θ_b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let x : EuclideanSpace ℝ (Fin 1) := 0; let y : TariffSpace 1 := 0
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun r ↦ if r = 0 then (1 : ℝ) else 0)
  have hfeas : ∀ ζ : ℝ,
      ((x, y, θ), ζ) ∈ dcFeasibleSetLiteral erratum3G erratum3H erratum3ΘA Θ_b := by
    intro ζ; refine ⟨?_, (erratum3_mem_polyhedron_iff x).mpr (by simp [x]), fun r ↦ ?_⟩
    · ext i; fin_cases i
      simp [erratum3ΘA, Θ_b, x, y, θ, erratum3G, eucLin_apply, mulVec, dotProduct]
    · fin_cases r <;> simp [θ]
  have hs : 0 < ⟪θ, WithLp.toLp 2 erratum3H - eucLin erratum3G x⟫ := by
    simp [PiLp.inner_apply, θ, erratum3H, x]
  exact ⟨erratum3G, erratum3H, erratum3ΘA, Θ_b, erratum3A, erratum3Λ, 1, 1, 0, x, y, θ,
    zero_lt_one, zero_lt_one, hne, hcomp, hint, hfeas, hs,
    tendsto_dcGLiteral_sub_dcPLiteral_atBot erratum3A erratum3Λ 1 1 0 erratum3G erratum3H x y θ hs⟩

/-- **Erratum 3 Counterexample (Sign and missing-square mismatch)**: even for fixed $\zeta > 0$
and a complementary KKT triple $(x, y, \theta)$ with $x = x^*(y)$ and
$\langle \theta, h - G x \rangle = 0$, $g_{\mathrm{lit}}((x, y, \theta), \zeta) -
p_{\mathrm{lit}}((x, y, \theta), \zeta) \ne J_0(y, x)$. -/
theorem erratum3_prop1_sign_and_square_counterexample :
    ∃ (G : Matrix (Fin 2) (Fin 1) ℝ) (h : Fin 2 → ℝ)
      (Θ_A : Matrix (Fin 1) (Fin 1) ℝ) (Θ_b : EuclideanSpace ℝ (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℝ) (Λ : Matrix (Fin 1) (Fin 1) ℝ)
      (μ lam yBar : ℝ) (hne : (polyhedron G h).Nonempty)
      (x : EuclideanSpace ℝ (Fin 1)) (y : TariffSpace 1) (θ : EuclideanSpace ℝ (Fin 2)),
      0 < μ ∧ 0 < lam ∧ IsCompact (polyhedron G h) ∧ (interior (polyhedron G h)).Nonempty ∧
      (x, y, θ) ∈ dcKKTSet G h Θ_A Θ_b ∧ x = paramResponse G h hne Θ_A Θ_b y ∧
      ∀ ζ : ℝ, 0 < ζ →
        dcGLiteral A Λ μ lam yBar G h ((x, y, θ), ζ) -
          dcPLiteral A Λ G ((x, y, θ), ζ) ≠
          leaderObj A Λ μ lam yBar y x := by
  obtain ⟨hne, hcomp, hint⟩ := erratum3_polyhedron_props
  let Θ_b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let y : TariffSpace 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let θ : EuclideanSpace ℝ (Fin 2) := 0
  have hkkt : (x, y, θ) ∈ dcKKTSet erratum3G erratum3H erratum3ΘA Θ_b := by
    refine ⟨⟨?_, (erratum3_mem_polyhedron_iff x).mpr (by simp [x]; norm_num), fun _ ↦ le_rfl⟩,
      by simp [θ]⟩
    ext i; fin_cases i; simp [erratum3ΘA, Θ_b, x, y, θ]
  have hx_resp : x = paramResponse erratum3G erratum3H hne erratum3ΘA Θ_b y :=
    (mem_dcKKTSet_iff_eq_paramResponse hne erratum3ΘA Θ_b x y).mp ⟨θ, hkkt⟩
  refine ⟨erratum3G, erratum3H, erratum3ΘA, Θ_b, erratum3A, erratum3Λ, 1, 1, 0, hne, x, y, θ,
    zero_lt_one, zero_lt_one, hcomp, hint, hkkt, hx_resp, fun ζ _ ↦ ?_⟩
  rw [dcGLiteral_sub_dcPLiteral_eq, hkkt.2, mul_zero, add_zero, leaderObj_def]
  have h1 : ⟪onesVec 1, y⟫ = 1 := by simp [y]
  have h2 : ‖y‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [y]
  have h3 : ⟪y, eucLin (erratum3Λ * erratum3A) x⟫ = 1 := by
    have hx_eq : eucLin (erratum3Λ * erratum3A) x = y := by
      ext i; fin_cases i; simp [y, x, erratum3Λ, erratum3A]
    rw [hx_eq, real_inner_self_eq_norm_sq, h2]
  have h4 : ‖-eucLin (erratum3Aᵀ * erratum3Λᵀ) y - x‖ = 2 := by
    have hvec : -eucLin (erratum3Aᵀ * erratum3Λᵀ) y - x = WithLp.toLp 2 (fun _ ↦ (-2 : ℝ)) := by
      ext i; fin_cases i; simp [y, x, erratum3A, erratum3Λ]; norm_num
    rw [hvec, EuclideanSpace.norm_eq]; simp
  have h5 : ‖-eucLin (erratum3Aᵀ * erratum3Λᵀ) y + x‖ = 0 := by
    have hvec : -eucLin (erratum3Aᵀ * erratum3Λᵀ) y + x = 0 := by
      ext i; fin_cases i; simp [y, x, erratum3A, erratum3Λ]
    rw [hvec, norm_zero]
  rw [h1, h2, h3, h4, h5]; norm_num

/-- Concrete standalone non-vacuous witness instantiating `proposition1_penalized_trustRegion_bound`
at a strictly non-KKT feasible point `z ∈ dcFeasibleSet \ dcKKTSet` with positive complementarity
slack `⟪θ, h - G x⟫ > 0`, `ζ = 2`, and `ρ = 1`. -/
theorem proposition1_penalized_trustRegion_bound_concrete_witness :
    ∃ (G : Matrix (Fin 2) (Fin 1) ℝ) (h : Fin 2 → ℝ) (hne : (polyhedron G h).Nonempty)
      (Θ_A : Matrix (Fin 1) (Fin 1) ℝ) (Θ_b : EuclideanSpace ℝ (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℝ) (Λ : Matrix (Fin 1) (Fin 1) ℝ)
      (μ lam yBar ζ ρ : ℝ) (y_K : TariffSpace 1) (z : DCVar (Fin 1) 1 2),
      0 < μ ∧ 0 < lam ∧ 0 < ζ ∧ 0 < ρ ∧
      IsCompact (polyhedron G h) ∧ (interior (polyhedron G h)).Nonempty ∧
      z ∈ dcFeasibleSet G h Θ_A Θ_b ∧
      z ∉ dcKKTSet G h Θ_A Θ_b ∧
      z.2.1 ∈ Metric.closedBall y_K ρ ∧
      let L := (‖y_K‖ + ρ) * ‖eucLin (Λ * A)‖
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar z.2.1 - (L ^ 2) / (4 * ζ) ≤
        dcG A Λ μ lam yBar G h ζ z - dcP A Λ G ζ z := by
  obtain ⟨hne, hcomp, hint⟩ := erratum3_polyhedron_props
  let Θ_b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let y_K : TariffSpace 1 := onesVec 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun r ↦ if r = 0 then (1 : ℝ) else 0)
  let z : DCVar (Fin 1) 1 2 := (0, y_K, θ)
  have hfeas : z ∈ dcFeasibleSet erratum3G erratum3H erratum3ΘA Θ_b := by
    refine ⟨?_, (erratum3_mem_polyhedron_iff 0).mpr (by simp), fun r ↦ ?_⟩
    · ext i; fin_cases i
      simp [z, erratum3ΘA, Θ_b, θ, erratum3G, eucLin_apply, mulVec, dotProduct]
    · fin_cases r <;> simp [z, θ]
  have hnot_kkt : z ∉ dcKKTSet erratum3G erratum3H erratum3ΘA Θ_b := by
    intro hkkt
    have hcomp_eq := hkkt.2
    simp [z, θ, erratum3H, PiLp.inner_apply] at hcomp_eq
  have hy_mem : z.2.1 ∈ Metric.closedBall y_K 1 := Metric.mem_closedBall_self zero_le_one
  exact ⟨erratum3G, erratum3H, hne, erratum3ΘA, Θ_b, erratum3A, erratum3Λ,
    1, 1, 0, 2, 1, y_K, z, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one,
    hcomp, hint, hfeas, hnot_kkt, hy_mem,
    proposition1_penalized_trustRegion_bound hne erratum3ΘA Θ_b erratum3A erratum3Λ
      1 1 0 (by norm_num : (0 : ℝ) < 2) y_K 1 hfeas hy_mem⟩

end Erratum3Counterexamples

/-! ### Part 3: Algorithm 2 (DCA) Gradient and Monotone Descent -/

section DCInnerBasic
variable {q T : ℕ} {ι : Type*} [Fintype ι]

/-- Canonical Euclidean product inner product on $(x, y, \theta)$. -/
@[nolint defsWithUnderscore] noncomputable def dcInner (z₁ z₂ : DCVar ι T q) : ℝ :=
  ⟪z₁.1, z₂.1⟫ + ⟪z₁.2.1, z₂.2.1⟫ + ⟪z₁.2.2, z₂.2.2⟫

/-- Definitional unfolding of `dcInner`. -/
theorem dcInner_def (z₁ z₂ : DCVar ι T q) :
    dcInner z₁ z₂ = ⟪z₁.1, z₂.1⟫ + ⟪z₁.2.1, z₂.2.1⟫ + ⟪z₁.2.2, z₂.2.2⟫ := by rfl

/-- Linearity of `dcInner` in its right argument. -/
theorem dcInner_sub_right (z z₁ z₂ : DCVar ι T q) :
    dcInner z (z₁ - z₂) = dcInner z z₁ - dcInner z z₂ := by
  simp only [dcInner_def, Prod.fst_sub, Prod.snd_sub, inner_sub_right]; ring

/-- Linear isometric packing of `(x, y, θ)` into `EuclideanSpace ℝ (ι ⊕ Fin T ⊕ Fin q)`. -/
@[nolint defsWithUnderscore]
def dcPack : DCVar ι T q ≃ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ Fin T ⊕ Fin q) where
  toFun z := WithLp.toLp 2 (Sum.elim z.1.ofLp (Sum.elim z.2.1.ofLp z.2.2.ofLp))
  invFun w := (WithLp.toLp 2 (fun i ↦ w (Sum.inl i)),
    WithLp.toLp 2 (fun t ↦ w (Sum.inr (Sum.inl t))),
    WithLp.toLp 2 (fun r ↦ w (Sum.inr (Sum.inr r))))
  left_inv z := by ext <;> rfl
  right_inv w := by ext idx; rcases idx with i | t | r <;> rfl
  map_add' z₁ z₂ := by ext idx; rcases idx with i | t | r <;> rfl
  map_smul' c z := by ext idx; rcases idx with i | t | r <;> rfl

/-- Inner product on `EuclideanSpace ℝ (ι ⊕ Fin T ⊕ Fin q)` agrees with `dcInner`. -/
theorem inner_dcPack (z₁ z₂ : DCVar ι T q) : ⟪dcPack z₁, dcPack z₂⟫ = dcInner z₁ z₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dcPack, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    dcInner_def]
  ring

end DCInnerBasic

section DCAAlgorithm
variable {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gradient $\nabla p_\zeta(z)$ of `dcP` with respect to `dcInner`. -/
@[nolint defsWithUnderscore]
noncomputable def dcPGrad (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) (ζ : ℝ) (z : DCVar ι T q) : DCVar ι T q :=
  (-(1 / 2 : ℝ) • (-eucLin (Aᵀ * Λᵀ) z.2.1 - z.1) +
      (ζ / 2 : ℝ) • (eucLin Gᵀ z.2.2 + z.1),
    -(1 / 2 : ℝ) • eucLin (Λ * A) (-eucLin (Aᵀ * Λᵀ) z.2.1 - z.1),
    (ζ / 2 : ℝ) • eucLin G (eucLin Gᵀ z.2.2 + z.1))

/-- Definitional unfolding of `dcPGrad`. -/
theorem dcPGrad_def (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) (ζ : ℝ) (z : DCVar ι T q) :
    dcPGrad A Λ G ζ z =
      (-(1 / 2 : ℝ) • (-eucLin (Aᵀ * Λᵀ) z.2.1 - z.1) +
          (ζ / 2 : ℝ) • (eucLin Gᵀ z.2.2 + z.1),
        -(1 / 2 : ℝ) • eucLin (Λ * A) (-eucLin (Aᵀ * Λᵀ) z.2.1 - z.1),
        (ζ / 2 : ℝ) • eucLin G (eucLin Gᵀ z.2.2 + z.1)) := by rfl

private lemma dcP_linearized_parts (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) (ζ : ℝ) (z d : DCVar ι T q) :
    (1 / 4 : ℝ) * (2 * ⟪-eucLin (Aᵀ * Λᵀ) z.2.1 - z.1, -eucLin (Aᵀ * Λᵀ) d.2.1 - d.1⟫) +
      (ζ / 4 : ℝ) * (2 * ⟪eucLin Gᵀ z.2.2 + z.1, eucLin Gᵀ d.2.2 + d.1⟫) =
      dcInner (dcPGrad A Λ G ζ z) d := by
  have h1 : (1 / 4 : ℝ) * (2 * ⟪-eucLin (Aᵀ * Λᵀ) z.2.1 - z.1,
      -eucLin (Aᵀ * Λᵀ) d.2.1 - d.1⟫) =
      ⟪-(1 / 2 : ℝ) • (-eucLin (Aᵀ * Λᵀ) z.2.1 - z.1), d.1⟫ +
        ⟪-(1 / 2 : ℝ) • eucLin (Λ * A) (-eucLin (Aᵀ * Λᵀ) z.2.1 - z.1), d.2.1⟫ := by
    rw [inner_sub_right, inner_neg_right, inner_eucLin_right, transpose_mul,
      transpose_transpose, transpose_transpose, real_inner_smul_left, real_inner_smul_left]
    ring
  have h2 : (ζ / 4 : ℝ) * (2 * ⟪eucLin Gᵀ z.2.2 + z.1, eucLin Gᵀ d.2.2 + d.1⟫) =
      ⟪(ζ / 2 : ℝ) • (eucLin Gᵀ z.2.2 + z.1), d.1⟫ +
        ⟪(ζ / 2 : ℝ) • eucLin G (eucLin Gᵀ z.2.2 + z.1), d.2.2⟫ := by
    rw [inner_add_right, inner_eucLin_right, transpose_transpose, real_inner_smul_left,
      real_inner_smul_left]
    ring
  rw [dcInner_def, dcPGrad_def]; dsimp only; conv_rhs => rw [inner_add_left]
  linarith

/-- Exact second-order Taylor expansion of `dcP` around `z_t`. -/
theorem dcP_sub_eq (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) (ζ : ℝ) (z z_t : DCVar ι T q) :
    dcP A Λ G ζ z - dcP A Λ G ζ z_t =
      dcInner (dcPGrad A Λ G ζ z_t) (z - z_t) +
        (1 / 4 : ℝ) * ‖-eucLin (Aᵀ * Λᵀ) (z.2.1 - z_t.2.1) - (z.1 - z_t.1)‖ ^ 2 +
        (ζ / 4 : ℝ) * ‖eucLin Gᵀ (z.2.2 - z_t.2.2) + (z.1 - z_t.1)‖ ^ 2 := by
  set u := -eucLin (Aᵀ * Λᵀ) z.2.1 - z.1; set u_t := -eucLin (Aᵀ * Λᵀ) z_t.2.1 - z_t.1
  set du := -eucLin (Aᵀ * Λᵀ) (z.2.1 - z_t.2.1) - (z.1 - z_t.1)
  set v := eucLin Gᵀ z.2.2 + z.1; set v_t := eucLin Gᵀ z_t.2.2 + z_t.1
  set dv := eucLin Gᵀ (z.2.2 - z_t.2.2) + (z.1 - z_t.1)
  have hu : u = u_t + du := by dsimp only [u, u_t, du]; rw [map_sub]; module
  have hv : v = v_t + dv := by dsimp only [v, v_t, dv]; rw [map_sub]; module
  have h1 : (1 / 4 : ℝ) * ‖u‖ ^ 2 - (1 / 4 : ℝ) * ‖u_t‖ ^ 2 =
      (1 / 4 : ℝ) * (2 * ⟪u_t, du⟫) + (1 / 4 : ℝ) * ‖du‖ ^ 2 := by
    rw [hu, norm_add_sq_real]; ring
  have h2 : (ζ / 4 : ℝ) * ‖v‖ ^ 2 - (ζ / 4 : ℝ) * ‖v_t‖ ^ 2 =
      (ζ / 4 : ℝ) * (2 * ⟪v_t, dv⟫) + (ζ / 4 : ℝ) * ‖dv‖ ^ 2 := by
    rw [hv, norm_add_sq_real]; ring
  have hlin := dcP_linearized_parts A Λ G ζ z_t (z - z_t)
  rw [dcP_def, dcP_def]; dsimp only [Prod.fst_sub, Prod.snd_sub] at hlin
  change (1 / 4 : ℝ) * ‖u‖ ^ 2 + (ζ / 4 : ℝ) * ‖v‖ ^ 2 -
      ((1 / 4 : ℝ) * ‖u_t‖ ^ 2 + (ζ / 4 : ℝ) * ‖v_t‖ ^ 2) =
    dcInner (dcPGrad A Λ G ζ z_t) (z - z_t) + (1 / 4 : ℝ) * ‖du‖ ^ 2 + (ζ / 4 : ℝ) * ‖dv‖ ^ 2
  linarith

/-- Subgradient lower bound for `dcP` when `0 ≤ ζ`. -/
theorem dcP_subgradient_ineq (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) (z z_t : DCVar ι T q) :
    dcP A Λ G ζ z_t + dcInner (dcPGrad A Λ G ζ z_t) (z - z_t) ≤ dcP A Λ G ζ z := by
  have h := dcP_sub_eq A Λ G ζ z z_t
  nlinarith [sq_nonneg ‖-eucLin (Aᵀ * Λᵀ) (z.2.1 - z_t.2.1) - (z.1 - z_t.1)‖,
    mul_nonneg (show 0 ≤ ζ / 4 by linarith)
      (sq_nonneg ‖eucLin Gᵀ (z.2.2 - z_t.2.2) + (z.1 - z_t.1)‖)]

/-- Continuous linear functional dual to `dcPGrad A Λ G ζ z` under `dcInner`. -/
@[nolint defsWithUnderscore]
noncomputable def dcPDual (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) (ζ : ℝ) (z : DCVar ι T q) : StrongDual ℝ (DCVar ι T q) :=
  let g := dcPGrad A Λ G ζ z
  (innerSL ℝ g.1).comp (ContinuousLinearMap.fst ℝ _ _) +
    ((innerSL ℝ g.2.1).comp (ContinuousLinearMap.fst ℝ _ _)).comp
      (ContinuousLinearMap.snd ℝ _ _) +
    ((innerSL ℝ g.2.2).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.snd ℝ _ _)

/-- Strict Fréchet derivative of `dcP` at `z` is `dcPDual A Λ G ζ z`. -/
theorem hasStrictFDerivAt_dcP (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) (ζ : ℝ) (z : DCVar ι T q) :
    HasStrictFDerivAt (dcP A Λ G ζ) (dcPDual A Λ G ζ z) z := by
  let L₁ : DCVar ι T q →L[ℝ] EuclideanSpace ℝ ι :=
    -(eucLin (Aᵀ * Λᵀ)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) -
      ContinuousLinearMap.fst ℝ _ _
  let L₂ : DCVar ι T q →L[ℝ] EuclideanSpace ℝ ι :=
    (eucLin Gᵀ).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
      ContinuousLinearMap.fst ℝ _ _
  have hq₁ := (hasStrictFDerivAt_norm_sq (L₁ z)).comp z L₁.hasStrictFDerivAt
  have hq₂ := (hasStrictFDerivAt_norm_sq (L₂ z)).comp z L₂.hasStrictFDerivAt
  refine ((hq₁.const_smul (1 / 4 : ℝ)).add (hq₂.const_smul (ζ / 4 : ℝ))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun d ↦ ?_
  have hlin := dcP_linearized_parts A Λ G ζ z d
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dcPDual,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_apply,
    sub_apply, L₁, L₂, dcInner_def] at hlin ⊢
  exact hlin

/-- Fréchet derivative of `dcP` at `z` is `dcPDual A Λ G ζ z`. -/
theorem hasFDerivAt_dcP (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) (ζ : ℝ) (z : DCVar ι T q) :
    HasFDerivAt (dcP A Λ G ζ) (dcPDual A Λ G ζ z) z :=
  (hasStrictFDerivAt_dcP A Λ G ζ z).hasFDerivAt

/-- Hilbert gradient of `dcP ∘ dcPack.symm` on `EuclideanSpace ℝ (ι ⊕ Fin T ⊕ Fin q)` equals
`dcPack (dcPGrad A Λ G ζ z)`. -/
theorem hasGradientAt_dcP (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (G : Matrix (Fin q) ι ℝ) (ζ : ℝ) (z : DCVar ι T q) :
    HasGradientAt (fun w : EuclideanSpace ℝ (ι ⊕ Fin T ⊕ Fin q) ↦ dcP A Λ G ζ (dcPack.symm w))
      (dcPack (dcPGrad A Λ G ζ z)) (dcPack z) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let invCLM : EuclideanSpace ℝ (ι ⊕ Fin T ⊕ Fin q) →L[ℝ] DCVar ι T q :=
    dcPack.symm.toContinuousLinearMap
  refine ((hasFDerivAt_dcP A Λ G ζ z).comp (dcPack z) invCLM.hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun d ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  change dcPDual A Λ G ζ z (dcPack.symm d) = ⟪dcPack (dcPGrad A Λ G ζ z), d⟫
  have h1 := inner_dcPack (dcPGrad A Λ G ζ z) (dcPack.symm d)
  rw [dcPack.apply_symm_apply] at h1; rw [h1]
  simp [dcPDual, dcInner_def, innerSL_apply_apply]

/-- Linearized convex subproblem optimality condition for Algorithm 2 (DCA, `main.tex`,
lines 304–313):
$z_{t+1} \in \arg\min_{z \in \mathcal{Z}_0}
\{g_\zeta(z) - \langle \nabla p_\zeta(z_t), z \rangle\}$. -/
@[nolint defsWithUnderscore] def IsDCAStep (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar ζ : ℝ) (z_t z_next : DCVar ι T q) : Prop :=
  z_next ∈ dcFeasibleSet G h Θ_A Θ_b ∧
    ∀ z ∈ dcFeasibleSet G h Θ_A Θ_b,
      dcG A Λ μ lam yBar G h ζ z_next - dcInner (dcPGrad A Λ G ζ z_t) z_next ≤
        dcG A Λ μ lam yBar G h ζ z - dcInner (dcPGrad A Λ G ζ z_t) z

/-- **Algorithm 2 Single-Step Monotone Descent**: for $\zeta \ge 0$ and $z_t \in \mathcal{Z}_0$,
any DCA minimizer $z_{t+1}$ satisfies
$g_\zeta(z_{t+1}) - p_\zeta(z_{t+1}) \le g_\zeta(z_t) - p_\zeta(z_t)$. -/
theorem dca_step_monotone_descent {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι}
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) {z_t z_next : DCVar ι T q}
    (hz_t : z_t ∈ dcFeasibleSet G h Θ_A Θ_b)
    (hstep : IsDCAStep G h Θ_A Θ_b A Λ μ lam yBar ζ z_t z_next) :
    dcG A Λ μ lam yBar G h ζ z_next - dcP A Λ G ζ z_next ≤
      dcG A Λ μ lam yBar G h ζ z_t - dcP A Λ G ζ z_t := by
  have hsub_min := hstep.2 z_t hz_t
  have hp_sub := dcP_subgradient_ineq A Λ G hζ z_next z_t
  rw [dcInner_sub_right] at hp_sub; linarith

/-- **Algorithm 2 Iterate Antitonicity**: along any feasible DCA sequence
$(z_t)_{t \le t_{\max}}$ with $\zeta \ge 0$, every iterate remains in $\mathcal{Z}_0$ and
$t \mapsto g_\zeta(z_t) - p_\zeta(z_t)$ is nonincreasing on $\{0, \dots, t_{\max}\}$. -/
theorem dca_iterates_antitone {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι}
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (z : ℕ → DCVar ι T q) (t_max : ℕ) (hz₀ : z 0 ∈ dcFeasibleSet G h Θ_A Θ_b)
    (hsteps : ∀ t < t_max, IsDCAStep G h Θ_A Θ_b A Λ μ lam yBar ζ (z t) (z (t + 1))) :
    (∀ t ≤ t_max, z t ∈ dcFeasibleSet G h Θ_A Θ_b) ∧
      AntitoneOn (fun t ↦ dcG A Λ μ lam yBar G h ζ (z t) - dcP A Λ G ζ (z t))
        (Set.Iic t_max) := by
  have hfeas : ∀ t ≤ t_max, z t ∈ dcFeasibleSet G h Θ_A Θ_b := by
    intro t ht; induction t with
    | zero => exact hz₀
    | succ k ih => exact (hsteps k (Nat.lt_of_succ_le ht)).1
  refine ⟨hfeas, fun s _ t ht hst ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction k with
  | zero => exact le_rfl
  | succ m ih =>
    have h1 := ih (Nat.le_of_succ_le ht) (Nat.le_add_right s m)
    have h2 := dca_step_monotone_descent A Λ μ lam yBar hζ
      (hfeas (s + m) (Nat.le_of_succ_le ht)) (hsteps (s + m) (Nat.lt_of_succ_le ht))
    rw [← Nat.add_assoc]; exact h2.trans h1

end DCAAlgorithm

/-! ### Part 4: Trust-Region Stopping Criterion and Data-Consistent Polyhedra -/

section StoppingCriterion
variable {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trust-region stopping criterion (Eq. (15)): strict decrease
$J_0(y_t, x^*(y_t)) < J_0(y_{t-1}, x^*(y_{t-1}))$ for all $t \in \{1, \dots, t_{\max}\}$. -/
@[nolint defsWithUnderscore] def satisfiesDCAStoppingCrit (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (y : ℕ → TariffSpace T) (t_max : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ t_max →
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar (y t) <
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar (y (t - 1))

/-- Definitional unfolding of `satisfiesDCAStoppingCrit`. -/
theorem satisfiesDCAStoppingCrit_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (y : ℕ → TariffSpace T) (t_max : ℕ) :
    satisfiesDCAStoppingCrit G h hne Θ_A Θ_b A Λ μ lam yBar y t_max =
      (∀ t : ℕ, 1 ≤ t → t ≤ t_max →
        reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar (y t) <
          reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar (y (t - 1))) := by rfl

/-- Logical characterization of `satisfiesDCAStoppingCrit`. -/
@[simp, grind =] theorem satisfiesDCAStoppingCrit_iff {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {hne : (polyhedron G h).Nonempty}
    {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι}
    {A : Matrix (Fin T) ι ℝ} {Λ : Matrix (Fin T) (Fin T) ℝ}
    {μ lam yBar : ℝ} {y : ℕ → TariffSpace T} {t_max : ℕ} :
    satisfiesDCAStoppingCrit G h hne Θ_A Θ_b A Λ μ lam yBar y t_max ↔
      ∀ t : ℕ, 1 ≤ t → t ≤ t_max →
        reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar (y t) <
          reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar (y (t - 1)) := by rfl

/-- Under `satisfiesDCAStoppingCrit`, the true reduced objective at every step $t \le t_{\max}$
does not exceed $J_0(y_0, x^*(y_0))$. -/
theorem reducedLeaderObj_le_of_satisfiesDCAStoppingCrit {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {hne : (polyhedron G h).Nonempty}
    {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι}
    {A : Matrix (Fin T) ι ℝ} {Λ : Matrix (Fin T) (Fin T) ℝ}
    {μ lam yBar : ℝ} {y : ℕ → TariffSpace T} {t_max : ℕ}
    (hcrit : satisfiesDCAStoppingCrit G h hne Θ_A Θ_b A Λ μ lam yBar y t_max)
    {t : ℕ} (ht : t ≤ t_max) :
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar (y t) ≤
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar (y 0) := by
  induction t with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep := hcrit (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) ht
    exact hstep.le.trans (ih (Nat.le_of_succ_le ht))

/-- Under `satisfiesDCAStoppingCrit` with $1 \le t_{\max}$, the candidate tariff $y_{t_{\max}}$
achieves a strict reduction $J_0(y_{t_{\max}}, x^*(y_{t_{\max}})) < J_0(y_0, x^*(y_0))$. -/
theorem reducedLeaderObj_lt_of_satisfiesDCAStoppingCrit {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {hne : (polyhedron G h).Nonempty}
    {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι}
    {A : Matrix (Fin T) ι ℝ} {Λ : Matrix (Fin T) (Fin T) ℝ}
    {μ lam yBar : ℝ} {y : ℕ → TariffSpace T} {t_max : ℕ}
    (hcrit : satisfiesDCAStoppingCrit G h hne Θ_A Θ_b A Λ μ lam yBar y t_max)
    (ht : 1 ≤ t_max) :
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar (y t_max) <
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar (y 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [Nat.add_comm]
  have hstep := hcrit (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (by omega)
  exact lt_of_lt_of_le hstep
    (reducedLeaderObj_le_of_satisfiesDCAStoppingCrit hcrit (by omega))

end StoppingCriterion

section DataConsistentPolyhedron
variable {q T : ℕ} {ι : Type*} [Fintype ι]

/-- Data-consistent right-hand side vector $\hat{h}_r = \max_{k \in [M]} (G x_k)_r$ learned from
a nonempty finite dataset $\mathcal{D} = \{(y_k, x_k)\}_{k=1}^M$ (`main.tex`, lines 380–381). -/
@[nolint defsWithUnderscore] def dataConsistentRHS {M : ℕ} (G : Matrix (Fin q) ι ℝ)
    (D : Fin M → TariffSpace T × EuclideanSpace ℝ ι) (hM : 0 < M) : Fin q → ℝ :=
  fun r ↦ Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun k : Fin M ↦
    (G *ᵥ (D k).2.ofLp) r

/-- Every observed follower response $x_k \in \mathcal{D}$ lies in the data-consistent
polyhedron `polyhedron G (dataConsistentRHS G D hM)`. -/
theorem mem_polyhedron_dataConsistentRHS {M : ℕ} (G : Matrix (Fin q) ι ℝ)
    (D : Fin M → TariffSpace T × EuclideanSpace ℝ ι) (hM : 0 < M) (k : Fin M) :
    (D k).2 ∈ polyhedron G (dataConsistentRHS G D hM) := by
  rw [mem_polyhedron_iff]; intro r
  exact Finset.le_sup' (f := fun j : Fin M ↦ (G *ᵥ (D j).2.ofLp) r) (Finset.mem_univ k)

/-- Nonemptiness of the data-consistent polyhedron $\{x \mid G x \le \hat{h}\}$. -/
theorem nonempty_polyhedron_dataConsistentRHS {M : ℕ} (G : Matrix (Fin q) ι ℝ)
    (D : Fin M → TariffSpace T × EuclideanSpace ℝ ι) (hM : 0 < M) :
    (polyhedron G (dataConsistentRHS G D hM)).Nonempty :=
  ⟨(D ⟨0, hM⟩).2, mem_polyhedron_dataConsistentRHS G D hM ⟨0, hM⟩⟩

/-- When every sample in $\mathcal{D}$ satisfies $G x_k \le h$, $\hat{h} \le h$ componentwise. -/
theorem dataConsistentRHS_le {M : ℕ} {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {D : Fin M → TariffSpace T × EuclideanSpace ℝ ι} (hM : 0 < M)
    (hD : ∀ k : Fin M, (D k).2 ∈ polyhedron G h) (r : Fin q) :
    dataConsistentRHS G D hM r ≤ h r :=
  Finset.sup'_le _ _ fun k _ ↦ mem_polyhedron_iff.mp (hD k) r

/-- Whenever all dataset samples satisfy $G x_k \le h$, the data-consistent polyhedron
$\{x \mid G x \le \hat{h}\}$ is contained in $\{x \mid G x \le h\}$. -/
theorem polyhedron_dataConsistentRHS_subset {M : ℕ} {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {D : Fin M → TariffSpace T × EuclideanSpace ℝ ι} (hM : 0 < M)
    (hD : ∀ k : Fin M, (D k).2 ∈ polyhedron G h) :
    polyhedron G (dataConsistentRHS G D hM) ⊆ polyhedron G h :=
  fun _ hx ↦ mem_polyhedron_iff.mpr fun r ↦
    (mem_polyhedron_iff.mp hx r).trans (dataConsistentRHS_le hM hD r)

end DataConsistentPolyhedron

end Papers.arxiv_2605_00588
