module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Mahboubeh
   Nezhadmoghaddam, Jesús Guillermo Falcón Cardona, "Exact Uniform L1 Spacing for
   Solow-Polasky Diversity on Lines and Ordered Pareto Fronts", arXiv:2605.21922,
   https://arxiv.org/abs/2605.21922v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21922.LineSpacing
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrete Ordered $\ell_1$ Reductions and Finite-Front Examples

This module formalizes the discrete ordered $\ell_1$ isometric reduction and the two finite
Pareto-front examples of Emmerich, Nezhadmoghaddam, and Falcón Cardona (`arXiv:2605.21922`,
`ENF2026L1v1.tex`) under standard Lean axioms:

- **Discrete ordered $\ell_1$ candidate sets** (`IsOrderedL1Finset`,
  `isometryOn_orderedL1Finset`, `solowPolaskyDiversity_orderedL1Finset_subset`): any finite
  subset of $\ell_1(\mathrm{Fin}\, m)$ whose coordinates admit consistent signs
  $\sigma_r \in \{-1, +1\}$ making all points comparable componentwise embeds isometrically into
  $\mathbb{R}$ via $p \mapsto \sum_r \sigma_r p_r$, preserving Solow--Polasky diversity for every
  subset $S \subseteq C$.
- **Monotone biobjective finite fronts** (`IsMonotoneBiobjectiveFinset`,
  `IsMonotoneBiobjectiveFinset.isOrderedL1Finset`,
  `IsMonotoneBiobjectiveFinset.solowPolaskyDiversity_eq_image`): specialization to
  $\sigma = (1, -1)$ and the induced scalar coordinate $s(p) = p_0 - p_1$.
- **Dense connected quadratic front** (`denseQuadraticFront`, `denseQuadraticLineCoord`,
  `denseQuadraticFront_continuous_upper_bound`, `denseQuadraticFront_mean_gap`): the $70$-point
  uniformly sampled front on $f_2 = 1 - f_1^2$ reduces to
  $\{t_1, \ldots, t_{70}\} \subset [-1, 1]$ with $t_i = x_i^2 + x_i - 1$, where every $10$-point
  subset has diversity at most $1 + 9 \tanh(\beta / 9)$ and every endpoint-preserving
  $10$-point selection has mean gap $2 / 9$.
- **Disconnected ZDT3 Pareto front** (`zdt3SecondObj`, `zdt3Point`,
  `zdt3_ordered_subset_reduction`): on any finite abscissa set where
  $f_2(x) = 1 - \sqrt{x} - x \sin(10 \pi x)$ is antitone, the image front is monotone biobjective
  and reduces isometrically to the induced line coordinate $s = f_1 - f_2$.
-/

namespace Papers.arxiv_2605_21922

public section

/-! ### Discrete Ordered $\ell_1$ Sets and Isometric Reduction to 1D -/

/-- A finite subset `C` of `ℓ₁(Fin m)` is ordered in the `ℓ₁` sense if there exist coordinate
signs `σ_r ∈ {-1, +1}` such that for any two points `p, q ∈ C`, the signed coordinates
`σ_r * p_r` and `σ_r * q_r` are ordered uniformly across all coordinates `r`. -/
def IsOrderedL1Finset {m : ℕ} (C : Finset (PiLp 1 (fun _ : Fin m ↦ ℝ))) : Prop :=
  ∃ σ : Fin m → ℝ, (∀ r, σ r = 1 ∨ σ r = -1) ∧
    ∀ p ∈ C, ∀ q ∈ C, (∀ r, σ r * p r ≤ σ r * q r) ∨ (∀ r, σ r * q r ≤ σ r * p r)

/-- Definitional unfolding of `IsOrderedL1Finset`. -/
theorem isOrderedL1Finset_def {m : ℕ} (C : Finset (PiLp 1 (fun _ : Fin m ↦ ℝ))) :
    IsOrderedL1Finset C ↔
      ∃ σ : Fin m → ℝ, (∀ r, σ r = 1 ∨ σ r = -1) ∧
        ∀ p ∈ C, ∀ q ∈ C, (∀ r, σ r * p r ≤ σ r * q r) ∨ (∀ r, σ r * q r ≤ σ r * p r) :=
  Iff.rfl

/-- Simplification characterization of `IsOrderedL1Finset`. -/
@[simp]
theorem isOrderedL1Finset_iff {m : ℕ} (C : Finset (PiLp 1 (fun _ : Fin m ↦ ℝ))) :
    IsOrderedL1Finset C ↔
      ∃ σ : Fin m → ℝ, (∀ r, σ r = 1 ∨ σ r = -1) ∧
        ∀ p ∈ C, ∀ q ∈ C, (∀ r, σ r * p r ≤ σ r * q r) ∨ (∀ r, σ r * q r ≤ σ r * p r) :=
  Iff.rfl

private theorem dist_piLp_one_eq_sum {m : ℕ} (p q : PiLp 1 (fun _ : Fin m ↦ ℝ)) :
    dist p q = ∑ r : Fin m, |p r - q r| := by
  rw [PiLp.dist_eq_sum (p := 1) (by norm_num)]
  simp [Real.dist_eq]

private theorem abs_sub_eq_abs_signed_sub {s a b : ℝ} (hs : s = 1 ∨ s = -1) :
    |a - b| = |s * a - s * b| := by
  rcases hs with rfl | rfl
  · simp
  · rw [show (-1 : ℝ) * a - (-1 : ℝ) * b = -(a - b) by ring, abs_neg]

/-- On an ordered `ℓ₁` finite set `C` with coordinate signs `σ`, the linear projection
`p ↦ ∑ r, σ r * p r` is an isometry from `↥C` into `ℝ`. -/
theorem isometryOn_orderedL1Finset {m : ℕ} {C : Finset (PiLp 1 (fun _ : Fin m ↦ ℝ))}
    {σ : Fin m → ℝ} (hσ : ∀ r, σ r = 1 ∨ σ r = -1)
    (hord : ∀ p ∈ C, ∀ q ∈ C, (∀ r, σ r * p r ≤ σ r * q r) ∨ (∀ r, σ r * q r ≤ σ r * p r)) :
    Isometry (fun p : ↥C ↦ ∑ r : Fin m, σ r * p.1 r) := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  rw [Real.dist_eq]
  change |∑ r : Fin m, σ r * p.1 r - ∑ r : Fin m, σ r * q.1 r| = dist p.1 q.1
  rw [dist_piLp_one_eq_sum]
  rcases hord p.1 p.2 q.1 q.2 with hpq | hqp
  · have hnonneg : ∀ r : Fin m, 0 ≤ σ r * q.1 r - σ r * p.1 r := fun r ↦ sub_nonneg.mpr (hpq r)
    have hsum_nonneg : 0 ≤ ∑ r : Fin m, (σ r * q.1 r - σ r * p.1 r) :=
      Finset.sum_nonneg fun r _ ↦ hnonneg r
    have hsub : ∑ r : Fin m, σ r * p.1 r - ∑ r : Fin m, σ r * q.1 r =
        -(∑ r : Fin m, (σ r * q.1 r - σ r * p.1 r)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsub, abs_neg, abs_of_nonneg hsum_nonneg]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← abs_of_nonneg (hnonneg r), abs_sub_comm, ← abs_sub_eq_abs_signed_sub (hσ r)]
  · have hnonneg : ∀ r : Fin m, 0 ≤ σ r * p.1 r - σ r * q.1 r := fun r ↦ sub_nonneg.mpr (hqp r)
    have hsum_nonneg : 0 ≤ ∑ r : Fin m, (σ r * p.1 r - σ r * q.1 r) :=
      Finset.sum_nonneg fun r _ ↦ hnonneg r
    rw [← Finset.sum_sub_distrib, abs_of_nonneg hsum_nonneg]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← abs_of_nonneg (hnonneg r), ← abs_sub_eq_abs_signed_sub (hσ r)]

/-- For any subset `S` of an ordered `ℓ₁` finite set `C`, Solow--Polasky diversity at scale `β`
is preserved under the isometric projection `p ↦ ∑ r, σ r * p r` into `ℝ`. -/
theorem solowPolaskyDiversity_orderedL1Finset_subset {m : ℕ}
    {C : Finset (PiLp 1 (fun _ : Fin m ↦ ℝ))} {σ : Fin m → ℝ}
    (hσ : ∀ r, σ r = 1 ∨ σ r = -1)
    (hord : ∀ p ∈ C, ∀ q ∈ C, (∀ r, σ r * p r ≤ σ r * q r) ∨ (∀ r, σ r * q r ≤ σ r * p r))
    {S : Finset (PiLp 1 (fun _ : Fin m ↦ ℝ))} (hSC : S ⊆ C) (β : ℝ) :
    solowPolaskyDiversity β S =
      solowPolaskyDiversity β (S.image (fun p ↦ ∑ r : Fin m, σ r * p r)) := by
  classical
  let S' : Finset ↥C := S.subtype (fun p ↦ p ∈ C)
  let embC : ↥C ↪ PiLp 1 (fun _ : Fin m ↦ ℝ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hS_map : S'.map embC = S := by
    ext p
    simp only [S', embC, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hSC hp, hp⟩⟩
  let φ : ↥C → ℝ := fun p ↦ ∑ r : Fin m, σ r * p.1 r
  have hφ_iso : Isometry φ := isometryOn_orderedL1Finset hσ hord
  let embφ : ↥C ↪ ℝ := ⟨φ, hφ_iso.injective⟩
  have himg_map : S'.map embφ = S.image (fun p ↦ ∑ r : Fin m, σ r * p r) := by
    ext t
    simp only [S', embφ, φ, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
      Subtype.exists, exists_and_right, Finset.mem_image]
    constructor
    · rintro ⟨p, ⟨_, hpS⟩, rfl⟩
      exact ⟨p, hpS, rfl⟩
    · rintro ⟨p, hpS, rfl⟩
      exact ⟨p, ⟨hSC hpS, hpS⟩, rfl⟩
  rw [solowPolaskyDiversity_def, solowPolaskyDiversity_def]
  conv_lhs => rw [← hS_map]
  conv_rhs => rw [← himg_map]
  rw [isometry_subtype_coe.finiteMagAt_map Subtype.val_injective S' β,
    hφ_iso.finiteMagAt_map hφ_iso.injective S' β]

/-- A finite set `C ⊆ ℓ₁(Fin 2)` is a monotone biobjective front if any two points `p, q ∈ C` are
weakly Pareto-ordered (`p 0 ≤ q 0` and `q 1 ≤ p 1`, or vice versa). -/
def IsMonotoneBiobjectiveFinset (C : Finset (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, (p 0 ≤ q 0 ∧ q 1 ≤ p 1) ∨ (q 0 ≤ p 0 ∧ p 1 ≤ q 1)

/-- Definitional unfolding of `IsMonotoneBiobjectiveFinset`. -/
theorem isMonotoneBiobjectiveFinset_def (C : Finset (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) :
    IsMonotoneBiobjectiveFinset C ↔
      ∀ p ∈ C, ∀ q ∈ C, (p 0 ≤ q 0 ∧ q 1 ≤ p 1) ∨ (q 0 ≤ p 0 ∧ p 1 ≤ q 1) :=
  Iff.rfl

/-- Simplification characterization of `IsMonotoneBiobjectiveFinset`. -/
@[simp]
theorem isMonotoneBiobjectiveFinset_iff (C : Finset (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) :
    IsMonotoneBiobjectiveFinset C ↔
      ∀ p ∈ C, ∀ q ∈ C, (p 0 ≤ q 0 ∧ q 1 ≤ p 1) ∨ (q 0 ≤ p 0 ∧ p 1 ≤ q 1) :=
  Iff.rfl

private theorem monotoneBiobjective_sign_cond {C : Finset (PiLp 1 (fun _ : Fin 2 ↦ ℝ))}
    (hC : IsMonotoneBiobjectiveFinset C) :
    let σ : Fin 2 → ℝ := ![1, -1]
    (∀ r, σ r = 1 ∨ σ r = -1) ∧
      ∀ p ∈ C, ∀ q ∈ C, (∀ r, σ r * p r ≤ σ r * q r) ∨ (∀ r, σ r * q r ≤ σ r * p r) := by
  intro σ
  refine ⟨fun r ↦ ?_, fun p hp q hq ↦ ?_⟩
  · fin_cases r <;> simp [σ]
  · rcases hC p hp q hq with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      intro r
      fin_cases r <;> simp [σ] <;> linarith
    · right
      intro r
      fin_cases r <;> simp [σ] <;> linarith

/-- Every monotone biobjective finite set in `ℓ₁(Fin 2)` is an ordered `ℓ₁` finite set with
signs `σ = ![1, -1]`. -/
theorem IsMonotoneBiobjectiveFinset.isOrderedL1Finset
    {C : Finset (PiLp 1 (fun _ : Fin 2 ↦ ℝ))} (hC : IsMonotoneBiobjectiveFinset C) :
    IsOrderedL1Finset C :=
  ⟨![1, -1], monotoneBiobjective_sign_cond hC⟩

/-- On any monotone biobjective finite front `C ⊆ ℓ₁(Fin 2)`, the Solow--Polasky diversity of
every subset `S ⊆ C` equals the diversity of its image under the induced line coordinate
`p ↦ p 0 - p 1`. -/
theorem IsMonotoneBiobjectiveFinset.solowPolaskyDiversity_eq_image
    {C : Finset (PiLp 1 (fun _ : Fin 2 ↦ ℝ))} (hC : IsMonotoneBiobjectiveFinset C)
    {S : Finset (PiLp 1 (fun _ : Fin 2 ↦ ℝ))} (hSC : S ⊆ C) (β : ℝ) :
    solowPolaskyDiversity β S = solowPolaskyDiversity β (S.image (fun p ↦ p 0 - p 1)) := by
  obtain ⟨hσ, hord⟩ := monotoneBiobjective_sign_cond hC
  have heq := solowPolaskyDiversity_orderedL1Finset_subset hσ hord hSC β
  have hsum : (fun p : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦
      ∑ r : Fin 2, (![1, -1] : Fin 2 → ℝ) r * p r) = fun p ↦ p 0 - p 1 := by
    ext p
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rwa [hsum] at heq

/-! ### Dense Connected Quadratic Finite-Front Example -/

/-- The `i`-th uniformly spaced abscissa `x_i = i / 69` (`0 ≤ i < 70`) for the `70`-point
quadratic Pareto-front sample. -/
@[expose]
noncomputable def denseQuadraticAbscissa (i : Fin 70) : ℝ :=
  (i : ℝ) / 69

/-- Definitional unfolding of `denseQuadraticAbscissa`. -/
theorem denseQuadraticAbscissa_def (i : Fin 70) :
    denseQuadraticAbscissa i = (i : ℝ) / 69 :=
  rfl

/-- Evaluation of `denseQuadraticAbscissa`. -/
@[simp]
theorem denseQuadraticAbscissa_apply (i : Fin 70) :
    denseQuadraticAbscissa i = (i : ℝ) / 69 :=
  rfl

private theorem denseQuadraticAbscissa_strictMono : StrictMono denseQuadraticAbscissa := by
  intro i j hij
  simp only [denseQuadraticAbscissa_apply]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)

private theorem denseQuadraticAbscissa_nonneg (i : Fin 70) : 0 ≤ denseQuadraticAbscissa i := by
  simp only [denseQuadraticAbscissa_apply]
  positivity

/-- The `i`-th candidate point `(x_i, 1 - x_i^2)` in `ℓ₁(Fin 2)` on the quadratic Pareto front
`f₂ = 1 - f₁²`. -/
@[expose]
noncomputable def denseQuadraticPoint (i : Fin 70) : PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 1 ![denseQuadraticAbscissa i, 1 - (denseQuadraticAbscissa i) ^ 2]

/-- Definitional unfolding of `denseQuadraticPoint`. -/
theorem denseQuadraticPoint_def (i : Fin 70) :
    denseQuadraticPoint i =
      WithLp.toLp 1 ![denseQuadraticAbscissa i, 1 - (denseQuadraticAbscissa i) ^ 2] :=
  rfl

/-- Evaluation of `denseQuadraticPoint`. -/
@[simp]
theorem denseQuadraticPoint_apply (i : Fin 70) :
    denseQuadraticPoint i =
      WithLp.toLp 1 ![denseQuadraticAbscissa i, 1 - (denseQuadraticAbscissa i) ^ 2] :=
  rfl

private theorem denseQuadraticPoint_injective : Function.Injective denseQuadraticPoint := by
  intro i j hij
  have h0 : denseQuadraticPoint i 0 = denseQuadraticPoint j 0 := congrArg (fun p ↦ p 0) hij
  simp only [denseQuadraticPoint_apply, PiLp.toLp_apply, Matrix.cons_val_zero] at h0
  exact denseQuadraticAbscissa_strictMono.injective h0

/-- The `70`-point finite candidate set `{p_i = (x_i, 1 - x_i^2) : 0 ≤ i < 70}` in `ℓ₁(Fin 2)`. -/
@[expose]
noncomputable def denseQuadraticFront : Finset (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  Finset.image denseQuadraticPoint Finset.univ

/-- Definitional unfolding of `denseQuadraticFront`. -/
theorem denseQuadraticFront_def :
    denseQuadraticFront = Finset.image denseQuadraticPoint Finset.univ :=
  rfl

/-- The induced `1`-dimensional line coordinate `t_i = x_i^2 + x_i - 1` of the `i`-th quadratic
front candidate. -/
@[expose]
noncomputable def denseQuadraticLineCoord (i : Fin 70) : ℝ :=
  (denseQuadraticAbscissa i) ^ 2 + denseQuadraticAbscissa i - 1

/-- Definitional unfolding of `denseQuadraticLineCoord`. -/
theorem denseQuadraticLineCoord_def (i : Fin 70) :
    denseQuadraticLineCoord i = (denseQuadraticAbscissa i) ^ 2 + denseQuadraticAbscissa i - 1 :=
  rfl

/-- Evaluation of `denseQuadraticLineCoord`. -/
@[simp]
theorem denseQuadraticLineCoord_apply (i : Fin 70) :
    denseQuadraticLineCoord i = (denseQuadraticAbscissa i) ^ 2 + denseQuadraticAbscissa i - 1 :=
  rfl

/-- The `70`-point quadratic candidate set has cardinality `70`. -/
theorem denseQuadraticFront_card : denseQuadraticFront.card = 70 := by
  rw [denseQuadraticFront_def, Finset.card_image_of_injective _ denseQuadraticPoint_injective,
    Finset.card_fin]

/-- The `70`-point quadratic candidate set is a monotone biobjective front. -/
theorem denseQuadraticFront_isMonotoneBiobjective :
    IsMonotoneBiobjectiveFinset denseQuadraticFront := by
  rw [isMonotoneBiobjectiveFinset_iff]
  intro p hp q hq
  rw [denseQuadraticFront_def, Finset.mem_image] at hp hq
  rcases hp with ⟨i, _, rfl⟩
  rcases hq with ⟨j, _, rfl⟩
  rcases le_total i j with hij | hji
  · left
    have hx : denseQuadraticAbscissa i ≤ denseQuadraticAbscissa j :=
      denseQuadraticAbscissa_strictMono.monotone hij
    have hxi : 0 ≤ denseQuadraticAbscissa i := denseQuadraticAbscissa_nonneg i
    have hxj : 0 ≤ denseQuadraticAbscissa j := denseQuadraticAbscissa_nonneg j
    have hsq : (denseQuadraticAbscissa i) ^ 2 ≤ (denseQuadraticAbscissa j) ^ 2 := by
      nlinarith
    simp only [denseQuadraticPoint_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨hx, by linarith⟩
  · right
    have hx : denseQuadraticAbscissa j ≤ denseQuadraticAbscissa i :=
      denseQuadraticAbscissa_strictMono.monotone hji
    have hxi : 0 ≤ denseQuadraticAbscissa i := denseQuadraticAbscissa_nonneg i
    have hxj : 0 ≤ denseQuadraticAbscissa j := denseQuadraticAbscissa_nonneg j
    have hsq : (denseQuadraticAbscissa j) ^ 2 ≤ (denseQuadraticAbscissa i) ^ 2 := by
      nlinarith
    simp only [denseQuadraticPoint_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨hx, by linarith⟩

/-- For every `i : Fin 70`, `denseQuadraticLineCoord i` equals the induced biobjective line
coordinate `p_i 0 - p_i 1`. -/
theorem denseQuadraticLineCoord_eq (i : Fin 70) :
    denseQuadraticLineCoord i = denseQuadraticPoint i 0 - denseQuadraticPoint i 1 := by
  simp only [denseQuadraticLineCoord_apply, denseQuadraticPoint_apply, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The induced line coordinates `t_i = x_i^2 + x_i - 1` are strictly increasing with `i`. -/
theorem denseQuadraticLineCoord_strictMono : StrictMono denseQuadraticLineCoord := by
  intro i j hij
  have hx : denseQuadraticAbscissa i < denseQuadraticAbscissa j :=
    denseQuadraticAbscissa_strictMono hij
  have hxi : 0 ≤ denseQuadraticAbscissa i := denseQuadraticAbscissa_nonneg i
  have hxj : 0 ≤ denseQuadraticAbscissa j := denseQuadraticAbscissa_nonneg j
  simp only [denseQuadraticLineCoord_apply]
  nlinarith

/-- The induced line coordinates of the quadratic front span `[-1, 1]`: `t_0 = -1` and
`t_{69} = 1`. -/
theorem denseQuadraticLineCoord_bounds :
    denseQuadraticLineCoord 0 = -1 ∧ denseQuadraticLineCoord ⟨69, by decide⟩ = 1 := by
  simp only [denseQuadraticLineCoord_apply, denseQuadraticAbscissa_apply, Fin.val_zero,
    CharP.cast_eq_zero]
  norm_num

private theorem symmetric_unit_line_uniform_spacing_le {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 0 < β)
    {T : Finset ℝ} (hT_sub : (T : Set ℝ) ⊆ Set.Icc (-1) 1) (hT_card : T.card = k) :
    solowPolaskyDiversity β T ≤
      1 + ((k - 1 : ℕ) : ℝ) * Real.tanh (β / ((k - 1 : ℕ) : ℝ)) := by
  let iso : Fin k ≃o T := T.orderIsoOfFin hT_card
  let x : Fin k → ℝ := fun r ↦ (iso r).1
  have hx_mono : StrictMono x := fun r₁ r₂ hr ↦ iso.strictMono hr
  have hx_img : Finset.image x Finset.univ = T := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
    constructor
    · rintro ⟨r, rfl⟩
      exact (iso r).2
    · intro ht
      exact ⟨iso.symm ⟨t, ht⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨t, ht⟩)⟩
  let y : Fin k → ℝ := fun r ↦ (x r + 1) / 2
  have hy_mono : StrictMono y := by
    intro r₁ r₂ hr
    have hlt := hx_mono hr
    dsimp only [y]
    linarith
  let U : Finset ℝ := Finset.image y Finset.univ
  have hU_card : U.card = k := by
    rw [Finset.card_image_of_injective _ hy_mono.injective, Finset.card_fin]
  have hU_sub : (U : Set ℝ) ⊆ Set.Icc 0 1 := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_image] at hu
    rcases hu with ⟨r, _, rfl⟩
    have hmem := hT_sub (iso r).2
    simp only [Set.mem_Icc] at hmem ⊢
    dsimp only [y, x]
    constructor <;> linarith [hmem.1, hmem.2]
  have hdiv_eq : solowPolaskyDiversity β T = solowPolaskyDiversity (2 * β) U := by
    rw [← hx_img, line_gap_formula (by omega) hx_mono β,
      line_gap_formula (by omega) hy_mono (2 * β)]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    dsimp only [y]
    ring
  rw [hdiv_eq]
  have hle := unit_line_uniform_spacing_le hk (by linarith : 0 < 2 * β) hU_sub hU_card
  rw [solowPolaskyDiversity_uniformLineGrid hk (2 * β)] at hle
  have hm_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have harg : (2 * β) / (2 * ((k - 1 : ℕ) : ℝ)) = β / ((k - 1 : ℕ) : ℝ) := by
    field_simp [hm_ne]
  rwa [harg] at hle

/-- **Continuous upper bound on the quadratic front (`k = 10`)**: for `β > 0`, every `10`-point
subset `S ⊆ denseQuadraticFront` has Solow--Polasky diversity at most `1 + 9 tanh(β / 9)`. -/
theorem denseQuadraticFront_continuous_upper_bound
    {S : Finset (PiLp 1 (fun _ : Fin 2 ↦ ℝ))} (hSC : S ⊆ denseQuadraticFront)
    (hScard : S.card = 10) {β : ℝ} (hβ : 0 < β) :
    solowPolaskyDiversity β S ≤ 1 + 9 * Real.tanh (β / 9) := by
  let coord : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun p ↦ p 0 - p 1
  have hinjOn : Set.InjOn coord (S : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) := by
    intro p hp q hq hpq
    have hpC : p ∈ denseQuadraticFront := hSC hp
    have hqC : q ∈ denseQuadraticFront := hSC hq
    rw [denseQuadraticFront_def, Finset.mem_image] at hpC hqC
    rcases hpC with ⟨i, _, rfl⟩
    rcases hqC with ⟨j, _, rfl⟩
    have hcoord : denseQuadraticLineCoord i = denseQuadraticLineCoord j := by
      rw [denseQuadraticLineCoord_eq i, denseQuadraticLineCoord_eq j]
      exact hpq
    exact congrArg denseQuadraticPoint (denseQuadraticLineCoord_strictMono.injective hcoord)
  let T : Finset ℝ := S.image coord
  have hT_card : T.card = 10 := by
    rw [Finset.card_image_of_injOn hinjOn, hScard]
  have hT_sub : (T : Set ℝ) ⊆ Set.Icc (-1) 1 := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_image] at ht
    rcases ht with ⟨p, hpS, rfl⟩
    have hpC : p ∈ denseQuadraticFront := hSC hpS
    rw [denseQuadraticFront_def, Finset.mem_image] at hpC
    rcases hpC with ⟨i, _, rfl⟩
    change denseQuadraticPoint i 0 - denseQuadraticPoint i 1 ∈ Set.Icc (-1) 1
    rw [← denseQuadraticLineCoord_eq i, Set.mem_Icc]
    have hmono := denseQuadraticLineCoord_strictMono.monotone
    have h0 : (0 : Fin 70) ≤ i := Fin.zero_le i
    have h69 : i ≤ ⟨69, by decide⟩ := Nat.le_of_lt_succ i.isLt
    obtain ⟨hb0, hb69⟩ := denseQuadraticLineCoord_bounds
    exact ⟨hb0 ▸ hmono h0, hb69 ▸ hmono h69⟩
  rw [denseQuadraticFront_isMonotoneBiobjective.solowPolaskyDiversity_eq_image hSC β]
  have hle := symmetric_unit_line_uniform_spacing_le (by decide : 2 ≤ 10) hβ hT_sub hT_card
  norm_num at hle
  exact hle

/-- **Mean consecutive gap (`k = 10`)**: for any `10`-point index selection
`idx : Fin 10 → Fin 70` anchored at the two endpoints (`idx 0 = 0` and `idx 9 = 69`), the mean
of the `9` consecutive induced gaps in `denseQuadraticLineCoord` equals `2 / 9`. -/
theorem denseQuadraticFront_mean_gap (idx : Fin 10 → Fin 70)
    (h0 : idx 0 = 0) (h9 : idx 9 = ⟨69, by decide⟩) :
    (1 / 9 : ℝ) * ∑ r : Fin 9,
      (denseQuadraticLineCoord (idx ⟨r.1 + 1, by omega⟩) -
        denseQuadraticLineCoord (idx ⟨r.1, by omega⟩)) = 2 / 9 := by
  let t : Fin 10 → ℝ := fun r ↦ denseQuadraticLineCoord (idx r)
  have hsum : ∑ r : Fin 9, (t ⟨r.1 + 1, by omega⟩ - t ⟨r.1, by omega⟩) = t 9 - t 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, zero_add,
      Nat.reduceAdd, add_zero]
    ring_nf
    change -t 0 + t 9 = t 9 - t 0
    ring
  change (1 / 9 : ℝ) * ∑ r : Fin 9, (t ⟨r.1 + 1, by omega⟩ - t ⟨r.1, by omega⟩) = 2 / 9
  rw [hsum]
  have ht0 : t 0 = -1 := by
    simp only [t, h0, denseQuadraticLineCoord_bounds.1]
  have ht9 : t 9 = 1 := by
    simp only [t, h9, denseQuadraticLineCoord_bounds.2]
  rw [ht0, ht9]
  norm_num

/-! ### Disconnected ZDT3 Pareto-Front Example -/

/-- The second ZDT3 objective function `f₂(x) = 1 - √x - x sin(10 π x)`. -/
@[expose]
noncomputable def zdt3SecondObj (x : ℝ) : ℝ :=
  1 - Real.sqrt x - x * Real.sin (10 * Real.pi * x)

/-- Definitional unfolding of `zdt3SecondObj`. -/
theorem zdt3SecondObj_def (x : ℝ) :
    zdt3SecondObj x = 1 - Real.sqrt x - x * Real.sin (10 * Real.pi * x) :=
  rfl

/-- Evaluation of `zdt3SecondObj`. -/
@[simp]
theorem zdt3SecondObj_apply (x : ℝ) :
    zdt3SecondObj x = 1 - Real.sqrt x - x * Real.sin (10 * Real.pi * x) :=
  rfl

/-- The biobjective point `(x, zdt3SecondObj x)` in `ℓ₁(Fin 2)`. -/
@[expose]
noncomputable def zdt3Point (x : ℝ) : PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 1 ![x, zdt3SecondObj x]

/-- Definitional unfolding of `zdt3Point`. -/
theorem zdt3Point_def (x : ℝ) :
    zdt3Point x = WithLp.toLp 1 ![x, zdt3SecondObj x] :=
  rfl

/-- Evaluation of `zdt3Point`. -/
@[simp]
theorem zdt3Point_apply (x : ℝ) :
    zdt3Point x = WithLp.toLp 1 ![x, zdt3SecondObj x] :=
  rfl

/-- At `x = 0`, the ZDT3 point evaluates to `(0, 1)`. -/
theorem zdt3Point_zero : zdt3Point 0 = WithLp.toLp 1 ![0, 1] := by
  simp [zdt3Point_apply, zdt3SecondObj_apply]

/-- At `x = 0`, the induced line coordinate `s = f₁ - f₂` of `zdt3Point 0` equals `-1`. -/
theorem zdt3_lineCoord_at_zero : (zdt3Point 0) 0 - (zdt3Point 0) 1 = -1 := by
  rw [zdt3Point_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- For every `x : ℝ`, the induced line coordinate of `zdt3Point x` equals
`x - zdt3SecondObj x`. -/
theorem zdt3_lineCoord_eq (x : ℝ) : (zdt3Point x) 0 - (zdt3Point x) 1 = x - zdt3SecondObj x := by
  simp [zdt3Point_apply]

/-- For any finite set `X ⊆ ℝ` on which `zdt3SecondObj` is antitone (such as points sampled from
the five Pareto-optimal components of ZDT3), the image `X.image zdt3Point` is a monotone
biobjective finite front. -/
theorem zdt3_isMonotoneBiobjective {X : Finset ℝ}
    (hX : AntitoneOn zdt3SecondObj (X : Set ℝ)) :
    IsMonotoneBiobjectiveFinset (X.image zdt3Point) := by
  rw [isMonotoneBiobjectiveFinset_iff]
  intro p hp q hq
  rw [Finset.mem_image] at hp hq
  rcases hp with ⟨x, hx, rfl⟩
  rcases hq with ⟨y, hy, rfl⟩
  rcases le_total x y with hxy | hyx
  · left
    simp only [zdt3Point_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨hxy, hX hx hy hxy⟩
  · right
    simp only [zdt3Point_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨hyx, hX hy hx hyx⟩

/-- **ZDT3 ordered subset reduction**: for any finite set `X ⊆ ℝ` on which `zdt3SecondObj` is
antitone, the candidate front `C = X.image zdt3Point` is monotone biobjective and every subset
`S ⊆ C` has the same Solow--Polasky diversity at any scale `β` as its 1D projection under
`p ↦ p 0 - p 1`. -/
theorem zdt3_ordered_subset_reduction {X : Finset ℝ}
    (hX : AntitoneOn zdt3SecondObj (X : Set ℝ))
    {S : Finset (PiLp 1 (fun _ : Fin 2 ↦ ℝ))} (hSC : S ⊆ X.image zdt3Point) (β : ℝ) :
    IsMonotoneBiobjectiveFinset (X.image zdt3Point) ∧
      solowPolaskyDiversity β S = solowPolaskyDiversity β (S.image (fun p ↦ p 0 - p 1)) := by
  have hC := zdt3_isMonotoneBiobjective hX
  exact ⟨hC, hC.solowPolaskyDiversity_eq_image hSC β⟩

end

end Papers.arxiv_2605_21922
