module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brieuc Le roux Tardif, "Price Information
   Is Not Enough: Ordering and Decision Rules in Storage Bidding", arXiv:2608.08377 (v1),
   https://arxiv.org/abs/2608.08377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import PaperLib.Optimization.Minimax.OrthantL1Decomposition.Basic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Feasible Storage Schedules and Support Functions

This module formalizes the feasible-set optimization framework of Section III.A of Brieuc Le
Roux-Tardif, *Price Information Is Not Enough: Ordering and Decision Rules in Storage Bidding*
(`arXiv:2608.08377v1`), verified under standard Lean axioms. It reuses the canonical
`Optimization.l1Norm`, `VariationalAnalysis.supportFun`, and
`MeasureTheory.measurableArgmaxSelector` APIs from `PaperLib`.

## Main declarations

* `Papers.arxiv_2608_08377.revenue`: daily grid revenue $\langle x, p \rangle = \sum_t x_t p_t$
  (Equation 1, ).
* `Papers.arxiv_2608_08377.throughput`: asset daily throughput
  $L(X) = \max_{x \in X} \|x\|_1$ (Equation 2, ).
* `Papers.arxiv_2608_08377.supportFun`: real-valued daily support function
  $h_X(p) = \sup_{x \in X} \langle x, p \rangle$ (Equation 3, ),
  instantiating `VariationalAnalysis.supportFun` with `dotProductBilin ℝ ℝ`.
* `Papers.arxiv_2608_08377.optSchedule`: Borel measurable optimal schedule selector
  $p \mapsto x^\star(p) \in \arg\max_{x \in X} \langle x, p \rangle$ via Kuratowski–Ryll-Nardzewski
  selection (`MeasureTheory.measurableArgmaxSelector`), attaining `supportFun` (instantiating
  `VariationalAnalysis.supportFun`), together with convexity, positive homogeneity, and
  $L(X)$-Lipschitz continuity with respect to the supremum norm on `Fin n → ℝ`.
-/

public section

open MeasureTheory Set Filter PaperLib
open scoped ENNReal NNReal Topology BigOperators Matrix

namespace Papers.arxiv_2608_08377

/-! ### Section III.A: Revenue, throughput, measurable optimal selection, and support function -/

section DecisionProblem

variable {n : ℕ}

/-- Daily settlement revenue $\langle x, p \rangle = \sum_{t=1}^n x_t p_t$ of a committed storage
schedule $x : \mathrm{Fin}\,n \to \mathbb{R}$ against a settlement price vector
$p : \mathrm{Fin}\,n \to \mathbb{R}$ (Equation 1, ). -/
def revenue (x p : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ p

/-- Definitional unfolding of `revenue` as `x ⬝ᵥ p`. -/
theorem revenue_def (x p : Fin n → ℝ) : revenue x p = x ⬝ᵥ p := by rfl

/-- Explicit coordinate-sum representation $\langle x, p \rangle = \sum_t x_t p_t$. -/
theorem revenue_eq_sum (x p : Fin n → ℝ) : revenue x p = ∑ t : Fin n, x t * p t := by rfl

/-- Symmetry of the revenue inner product $\langle x, p \rangle = \langle p, x \rangle$. -/
theorem revenue_comm (x p : Fin n → ℝ) : revenue x p = revenue p x :=
  dotProduct_comm x p

/-- Revenue of the zero schedule vanishes identically. -/
@[simp, grind =]
theorem revenue_zero_left (p : Fin n → ℝ) : revenue 0 p = 0 :=
  zero_dotProduct p

/-- Revenue against the zero price vector vanishes identically. -/
@[simp, grind =]
theorem revenue_zero_right (x : Fin n → ℝ) : revenue x 0 = 0 :=
  dotProduct_zero x

/-- Left additivity of `revenue` in the schedule argument. -/
theorem revenue_add_left (x y p : Fin n → ℝ) :
    revenue (x + y) p = revenue x p + revenue y p :=
  add_dotProduct x y p

/-- Right additivity of `revenue` in the price argument. -/
theorem revenue_add_right (x p q : Fin n → ℝ) :
    revenue x (p + q) = revenue x p + revenue x q :=
  dotProduct_add x p q

/-- Left subtractivity of `revenue` in the schedule argument. -/
theorem revenue_sub_left (x y p : Fin n → ℝ) :
    revenue (x - y) p = revenue x p - revenue y p :=
  sub_dotProduct x y p

/-- Right subtractivity of `revenue` in the price argument. -/
theorem revenue_sub_right (x p q : Fin n → ℝ) :
    revenue x (p - q) = revenue x p - revenue x q :=
  dotProduct_sub x p q

/-- Left scalar homogeneity of `revenue` in the schedule argument. -/
theorem revenue_smul_left (c : ℝ) (x p : Fin n → ℝ) :
    revenue (c • x) p = c * revenue x p :=
  smul_dotProduct c x p

/-- Right scalar homogeneity of `revenue` in the price argument. -/
theorem revenue_smul_right (c : ℝ) (x p : Fin n → ℝ) :
    revenue x (c • p) = c * revenue x p :=
  dotProduct_smul c x p

/-- Continuity of `x ↦ revenue x p` for fixed price vector `p`. -/
theorem continuous_revenue_left (p : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ revenue x p) := by
  have heq : (fun x : Fin n → ℝ ↦ revenue x p) = fun x ↦ ∑ t : Fin n, x t * p t := rfl
  rw [heq]
  fun_prop

/-- Continuity of `p ↦ revenue x p` for fixed schedule `x`. -/
theorem continuous_revenue_right (x : Fin n → ℝ) :
    Continuous (fun p : Fin n → ℝ ↦ revenue x p) := by
  have heq : (fun p : Fin n → ℝ ↦ revenue x p) = fun p ↦ ∑ t : Fin n, x t * p t := rfl
  rw [heq]
  fun_prop

private theorem continuous_uncurry_revenue :
    Continuous (Function.uncurry (fun p x : Fin n → ℝ ↦ revenue x p)) := by
  have heq : Function.uncurry (fun p x : Fin n → ℝ ↦ revenue x p) =
      fun px ↦ ∑ t : Fin n, px.2 t * px.1 t := rfl
  rw [heq]
  fun_prop

/-- Hölder duality between the schedule $\ell_1$ energy norm $\|x\|_1$ and the price supremum
norm $\|p\|_\infty = \|p\|$: $|\langle x, p \rangle| \le \|x\|_1 \|p\|_\infty$. -/
theorem abs_revenue_le_l1Norm_mul_norm (x p : Fin n → ℝ) :
    |revenue x p| ≤ Optimization.l1Norm x * ‖p‖ := by
  calc |revenue x p| = |∑ t : Fin n, x t * p t| := by rfl
    _ ≤ ∑ t : Fin n, |x t * p t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : Fin n, |x t| * |p t| := by simp_rw [abs_mul]
    _ ≤ ∑ t : Fin n, |x t| * ‖p‖ := Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm p t)
          (abs_nonneg (x t))
    _ = Optimization.l1Norm x * ‖p‖ := by rw [← Finset.sum_mul, Optimization.l1Norm_def]

/-- Daily support function $h_X(p) = \sup_{x \in X} \langle x, p \rangle$ (Equation 3,
), instantiating `VariationalAnalysis.supportFun` with `dotProductBilin ℝ ℝ`. -/
noncomputable abbrev supportFun (X : Set (Fin n → ℝ)) (p : Fin n → ℝ) : ℝ :=
  (VariationalAnalysis.supportFun (dotProductBilin ℝ ℝ) X p).toReal

/-- Identification of `supportFun` (instantiating `VariationalAnalysis.supportFun`) with the
supremum of `revenue` over `X` (Equation 3, ). -/
theorem supportFun_eq_sSup_revenue (X : Set (Fin n → ℝ)) (p : Fin n → ℝ) :
    supportFun X p = sSup ((fun x : Fin n → ℝ ↦ revenue x p) '' X) := by
  have hdot : ∀ x : Fin n → ℝ, dotProductBilin ℝ ℝ x p = revenue x p := fun _ ↦ rfl
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · simp [supportFun]
  · have hsup_ne_bot : VariationalAnalysis.supportFun (dotProductBilin ℝ ℝ) X p ≠ ⊥ := by
      obtain ⟨x₀, hx₀⟩ := hX_ne
      intro hbot
      have hle := VariationalAnalysis.le_supportFun (dotProductBilin ℝ ℝ) hx₀ p
      rw [hbot, le_bot_iff] at hle
      exact EReal.coe_ne_bot _ hle
    by_cases hbdd : BddAbove ((fun x : Fin n → ℝ ↦ revenue x p) '' X)
    · have hne_im : ((fun x : Fin n → ℝ ↦ revenue x p) '' X).Nonempty := hX_ne.image _
      set s : ℝ := sSup ((fun x : Fin n → ℝ ↦ revenue x p) '' X)
      have hsup_le : VariationalAnalysis.supportFun (dotProductBilin ℝ ℝ) X p ≤ (s : EReal) :=
        (VariationalAnalysis.supportFun_le_iff (dotProductBilin ℝ ℝ)).2 fun x hx ↦ by
          rw [hdot, EReal.coe_le_coe_iff]
          exact le_csSup hbdd ⟨x, hx, rfl⟩
      have hsup_ne_top : VariationalAnalysis.supportFun (dotProductBilin ℝ ℝ) X p ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top s) hsup_le
      refine le_antisymm ?_ ?_
      · simpa [supportFun] using EReal.toReal_le_toReal hsup_le hsup_ne_bot (EReal.coe_ne_top s)
      · refine csSup_le hne_im ?_
        rintro _ ⟨x, hx, rfl⟩
        have hle := VariationalAnalysis.le_supportFun (dotProductBilin ℝ ℝ) hx p
        simpa [supportFun, hdot] using EReal.toReal_le_toReal hle (EReal.coe_ne_bot _) hsup_ne_top
    · have htop : VariationalAnalysis.supportFun (dotProductBilin ℝ ℝ) X p = ⊤ := by
        by_contra hne_top
        obtain ⟨_, ⟨x, hx, rfl⟩, hx_gt⟩ :=
          not_bddAbove_iff.mp hbdd
            (VariationalAnalysis.supportFun (dotProductBilin ℝ ℝ) X p).toReal
        have hle := VariationalAnalysis.le_supportFun (dotProductBilin ℝ ℝ) hx p
        rw [hdot, ← EReal.coe_toReal hne_top hsup_ne_bot, EReal.coe_le_coe_iff] at hle
        exact hx_gt.not_ge hle
      rw [supportFun, htop, EReal.toReal_top, Real.sSup_of_not_bddAbove hbdd]

/-- Daily throughput $L(X) = \max_{x \in X} \|x\|_1$ of a feasible schedule set
$X \subseteq \mathbb{R}^n$ (Equation 2, ). -/
noncomputable def throughput (X : Set (Fin n → ℝ)) : ℝ :=
  sSup (Optimization.l1Norm '' X)

/-- Definitional unfolding of `throughput`. -/
theorem throughput_def (X : Set (Fin n → ℝ)) :
    throughput X = sSup (Optimization.l1Norm '' X) := by rfl

/-- Boundedness above of the $\ell_1$-norm image of a compact feasible set. -/
theorem bddAbove_image_l1Norm_of_isCompact {X : Set (Fin n → ℝ)} (hX : IsCompact X) :
    BddAbove (Optimization.l1Norm '' X) :=
  (hX.image Optimization.continuous_l1Norm).bddAbove

/-- On a nonempty compact feasible set $X$, the maximum throughput $L(X) = \max_{x \in X} \|x\|_1$
is attained by a feasible schedule $x \in X$. -/
theorem exists_mem_l1Norm_eq_throughput {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) : ∃ x ∈ X, Optimization.l1Norm x = throughput X := by
  obtain ⟨y, hy⟩ :=
    (hX_comp.image Optimization.continuous_l1Norm).exists_isGreatest
      (hX_ne.image Optimization.l1Norm)
  rcases hy.1 with ⟨x, hx, rfl⟩
  exact ⟨x, hx, (IsGreatest.csSup_eq hy).symm⟩

/-- Every schedule in a compact set `X` has $\ell_1$ norm at most `throughput X`. -/
theorem l1Norm_le_throughput {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    {x : Fin n → ℝ} (hx : x ∈ X) : Optimization.l1Norm x ≤ throughput X :=
  le_csSup (bddAbove_image_l1Norm_of_isCompact hX_comp) ⟨x, hx, rfl⟩

/-- Nonnegativity of `throughput X` on nonempty compact sets `X`. -/
theorem throughput_nonneg {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty) :
    0 ≤ throughput X := by
  obtain ⟨x, hx⟩ := hX_ne
  exact (Optimization.l1Norm_nonneg x).trans (l1Norm_le_throughput hX_comp hx)

/-- Monotonicity of `throughput` under set inclusion. -/
theorem throughput_mono {X Y : Set (Fin n → ℝ)} (hY_comp : IsCompact Y) (hX_ne : X.Nonempty)
    (hXY : X ⊆ Y) : throughput X ≤ throughput Y :=
  csSup_le_csSup (bddAbove_image_l1Norm_of_isCompact hY_comp)
    (hX_ne.image Optimization.l1Norm) (image_mono hXY)

/-- Boundedness above of the revenue image of a compact feasible set. -/
theorem bddAbove_image_revenue_of_isCompact {X : Set (Fin n → ℝ)} (hX : IsCompact X)
    (p : Fin n → ℝ) : BddAbove ((fun x : Fin n → ℝ ↦ revenue x p) '' X) :=
  (hX.image (continuous_revenue_left p)).bddAbove

/-- On a nonempty compact feasible set $X$, the optimal revenue $h_X(p)$ is attained by some
schedule $x \in X$. -/
theorem exists_mem_revenue_eq_supportFun {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) (p : Fin n → ℝ) :
    ∃ x ∈ X, revenue x p = supportFun X p := by
  obtain ⟨y, hy⟩ :=
    (hX_comp.image (continuous_revenue_left p)).exists_isGreatest (hX_ne.image _)
  rcases hy.1 with ⟨x, hx, rfl⟩
  exact ⟨x, hx, (IsGreatest.csSup_eq hy).symm.trans (supportFun_eq_sSup_revenue X p).symm⟩

private lemma isContinuousCorrespondence_const {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) : MeasureTheory.IsContinuousCorrespondence (fun _ : Fin n → ℝ ↦ X) := by
  rw [MeasureTheory.isContinuousCorrespondence_iff]
  refine ⟨fun _ ↦ hX_ne, fun _ ↦ hX_comp, ?_, ?_⟩
  · intro _ _ ht
    exact Filter.Eventually.of_forall fun _ ↦ ht
  · intro _ _ ht
    exact Filter.Eventually.of_forall fun _ ↦ ht

/-- Borel measurable optimal schedule selector $p \mapsto x^\star(p) \in \arg\max_{x \in X}
\langle x, p \rangle$ on a nonempty compact feasible set $X$ (or `0` otherwise), constructed via
`MeasureTheory.measurableArgmaxSelector`. -/
noncomputable def optSchedule (X : Set (Fin n → ℝ)) (p : Fin n → ℝ) : Fin n → ℝ :=
  @dite _ (IsCompact X ∧ X.Nonempty) (Classical.propDecidable _)
    (fun h ↦ MeasureTheory.measurableArgmaxSelector
      (Γ := fun _ : Fin n → ℝ ↦ X) (F := fun q x ↦ revenue x q)
      (isContinuousCorrespondence_const h.1 h.2)
      continuous_uncurry_revenue.continuousOn p)
    (fun _ ↦ 0)

private lemma optSchedule_eq_measurableArgmaxSelector {X : Set (Fin n → ℝ)}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) :
    optSchedule X = MeasureTheory.measurableArgmaxSelector
      (Γ := fun _ : Fin n → ℝ ↦ X) (F := fun q x ↦ revenue x q)
      (isContinuousCorrespondence_const hX_comp hX_ne)
      continuous_uncurry_revenue.continuousOn := by
  funext p
  simp only [optSchedule, hX_comp, hX_ne, and_self, dite_true]

/-- Borel measurability of the selected optimal schedule map `optSchedule X` on nonempty compact
feasible sets. -/
theorem measurable_optSchedule {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) : Measurable (optSchedule X) := by
  rw [optSchedule_eq_measurableArgmaxSelector hX_comp hX_ne]
  exact MeasureTheory.measurable_measurableArgmaxSelector _ _

/-- Feasibility of `optSchedule X p` on nonempty compact sets `X`. -/
theorem optSchedule_mem {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (p : Fin n → ℝ) : optSchedule X p ∈ X := by
  rw [optSchedule_eq_measurableArgmaxSelector hX_comp hX_ne]
  exact MeasureTheory.measurableArgmaxSelector_mem
    (isContinuousCorrespondence_const hX_comp hX_ne) continuous_uncurry_revenue.continuousOn p

/-- Optimal revenue attainment of `optSchedule X p` against `supportFun`
(instantiating `VariationalAnalysis.supportFun`). -/
@[simp, grind =]
theorem revenue_optSchedule {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (p : Fin n → ℝ) :
    revenue (optSchedule X p) p = supportFun X p := by
  rw [optSchedule_eq_measurableArgmaxSelector hX_comp hX_ne]
  have hsup := MeasureTheory.measurableArgmaxSelector_apply_eq_correspondenceSup
    (isContinuousCorrespondence_const hX_comp hX_ne)
    continuous_uncurry_revenue.continuousOn p
  rw [MeasureTheory.correspondenceSup_apply] at hsup
  exact hsup.trans (supportFun_eq_sSup_revenue X p).symm

/-- Revenue of any schedule in a compact set `X` is bounded above by the support function. -/
theorem revenue_le_supportFun {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    {x : Fin n → ℝ} (hx : x ∈ X) (p : Fin n → ℝ) :
    revenue x p ≤ supportFun X p := by
  rw [supportFun_eq_sSup_revenue]
  exact le_csSup (bddAbove_image_revenue_of_isCompact hX_comp p) ⟨x, hx, rfl⟩

/-- Equivalence between `supportFun X p ≤ c` and `∀ x ∈ X, revenue x p ≤ c`. -/
theorem supportFun_le_iff {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {p : Fin n → ℝ} {c : ℝ} :
    supportFun X p ≤ c ↔ ∀ x ∈ X, revenue x p ≤ c :=
  ⟨fun h x hx ↦ (revenue_le_supportFun hX_comp hx p).trans h,
    fun h ↦ by
      rw [supportFun_eq_sSup_revenue]
      exact csSup_le (hX_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)⟩

/-- Vanishing of the support function at the zero price vector for nonempty `X`. -/
theorem supportFun_zero_eq {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) :
    supportFun X 0 = 0 := by
  simp [supportFun, VariationalAnalysis.supportFun_zero_right (dotProductBilin ℝ ℝ) hX_ne]

/-- Nonnegativity of `supportFun X p` when `0 ∈ X`. -/
theorem supportFun_nonneg_of_zero_mem {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (h0 : (0 : Fin n → ℝ) ∈ X) (p : Fin n → ℝ) :
    0 ≤ supportFun X p := by
  simpa using revenue_le_supportFun hX_comp h0 p

/-- Monotonicity of `supportFun` under set inclusion. -/
theorem supportFun_mono_set {X Y : Set (Fin n → ℝ)} (hY_comp : IsCompact Y)
    (hX_ne : X.Nonempty) (hXY : X ⊆ Y) (p : Fin n → ℝ) :
    supportFun X p ≤ supportFun Y p := by
  rw [supportFun_eq_sSup_revenue, supportFun_eq_sSup_revenue]
  exact csSup_le_csSup (bddAbove_image_revenue_of_isCompact hY_comp p) (hX_ne.image _)
    (image_mono hXY)

/-- Subadditivity of the support function: $h_X(p + q) \le h_X(p) + h_X(q)$. -/
theorem supportFun_add_le {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (p q : Fin n → ℝ) :
    supportFun X (p + q) ≤ supportFun X p + supportFun X q := by
  rw [supportFun_le_iff hX_comp hX_ne]
  intro x hx
  rw [revenue_add_right]
  exact add_le_add (revenue_le_supportFun hX_comp hx p) (revenue_le_supportFun hX_comp hx q)

/-- Positive homogeneity of the support function: $h_X(c \cdot p) = c \, h_X(p)$ for $c \ge 0$
(Section III.A, line 215). -/
theorem supportFun_smul {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (p : Fin n → ℝ) :
    supportFun X (c • p) = c * supportFun X p := by
  rcases eq_or_lt_of_le hc with rfl | _
  · simp [supportFun_zero_eq hX_ne]
  · refine le_antisymm ?_ ?_
    · rw [supportFun_le_iff hX_comp hX_ne]
      intro x hx
      rw [revenue_smul_right]
      exact mul_le_mul_of_nonneg_left (revenue_le_supportFun hX_comp hx p) hc
    · obtain ⟨x, hx, hrev⟩ := exists_mem_revenue_eq_supportFun hX_comp hX_ne p
      rw [← hrev, ← revenue_smul_right]
      exact revenue_le_supportFun hX_comp hx (c • p)

/-- Convexity of the support function $h_X$ on $\mathbb{R}^n$, requiring no convexity assumption on
the feasible schedule set $X$ (Section III.A, lines 194 and 214). -/
theorem convexOn_supportFun {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty) :
    ConvexOn ℝ univ (supportFun X) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb _ ↦ ?_⟩
  calc supportFun X (a • p + b • q)
      ≤ supportFun X (a • p) + supportFun X (b • q) :=
        supportFun_add_le hX_comp hX_ne _ _
    _ = a * supportFun X p + b * supportFun X q := by
        rw [supportFun_smul hX_comp hX_ne ha, supportFun_smul hX_comp hX_ne hb]

/-- Growth bound $|h_X(p)| \le L(X) \|p\|_\infty$ for the support function. -/
theorem abs_supportFun_le_throughput_mul_norm {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) (p : Fin n → ℝ) :
    |supportFun X p| ≤ throughput X * ‖p‖ := by
  obtain ⟨x, hx, hrev⟩ := exists_mem_revenue_eq_supportFun hX_comp hX_ne p
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : -(Optimization.l1Norm x * ‖p‖) ≤ revenue x p :=
      (abs_le.mp (abs_revenue_le_l1Norm_mul_norm x p)).1
    have h2 : Optimization.l1Norm x * ‖p‖ ≤ throughput X * ‖p‖ :=
      mul_le_mul_of_nonneg_right (l1Norm_le_throughput hX_comp hx) (norm_nonneg p)
    linarith [revenue_le_supportFun hX_comp hx p]
  · rw [← hrev]
    exact (le_abs_self _).trans ((abs_revenue_le_l1Norm_mul_norm x p).trans
      (mul_le_mul_of_nonneg_right (l1Norm_le_throughput hX_comp hx) (norm_nonneg p)))

/-- The support function $h_X$ is $L(X)$-Lipschitz with respect to the supremum norm on price
vectors: $|h_X(p) - h_X(q)| \le L(X) \|p - q\|_\infty$ (Section III.A, line 215 and Appendix A,
lines 857–860). -/
theorem abs_supportFun_sub_le {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (p q : Fin n → ℝ) :
    |supportFun X p - supportFun X q| ≤ throughput X * ‖p - q‖ := by
  have h1 : supportFun X p - supportFun X q ≤ throughput X * ‖p - q‖ := by
    have hadd := supportFun_add_le hX_comp hX_ne q (p - q)
    rw [add_sub_cancel] at hadd
    have hsub :=
      (le_abs_self _).trans (abs_supportFun_le_throughput_mul_norm hX_comp hX_ne (p - q))
    linarith
  have h2 : supportFun X q - supportFun X p ≤ throughput X * ‖p - q‖ := by
    have hadd := supportFun_add_le hX_comp hX_ne p (q - p)
    rw [add_sub_cancel] at hadd
    have hsub :=
      (le_abs_self _).trans (abs_supportFun_le_throughput_mul_norm hX_comp hX_ne (q - p))
    rw [norm_sub_rev q p] at hsub
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Bundled `LipschitzWith` statement that $h_X$ is $L(X)$-Lipschitz on
$(\mathbb{R}^n, \|\cdot\|_\infty)$. -/
theorem lipschitzWith_supportFun {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) :
    LipschitzWith (Real.toNNReal (throughput X)) (supportFun X) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (throughput_nonneg hX_comp hX_ne)]
  exact abs_supportFun_sub_le hX_comp hX_ne p q

/-- Continuity of `supportFun X` (instantiating `VariationalAnalysis.supportFun`) on nonempty
compact sets. -/
theorem continuous_supportFun {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty) :
    Continuous (supportFun X) :=
  (lipschitzWith_supportFun hX_comp hX_ne).continuous

/-- Borel measurability of `supportFun X` (instantiating `VariationalAnalysis.supportFun`) on
nonempty compact sets. -/
theorem measurable_supportFun {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty) :
    Measurable (supportFun X) :=
  (continuous_supportFun hX_comp hX_ne).measurable

end DecisionProblem

end Papers.arxiv_2608_08377
