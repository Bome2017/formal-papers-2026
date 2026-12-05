module

/- Source paper attribution (adapted work):
   Adapted from: Hibiki Kato, Tamotsu Onozaki, Yoshitaka Saiki, and Yasumasa Sugita,
   "Finite Invariant Sets with Bridging Points in Logistic IFS", arXiv:2604.13124 (v2),
   https://arxiv.org/abs/2604.13124. Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13124.Defs

/-!
# Two- and Three-Point Toss-and-Catch and Bridging Obstructions in Logistic IFS

This module formalizes the $2$-point and $3$-point toss-and-catch structures and the
bridging-point necessity theorem in a two-map logistic iterated function system
$\{L_\alpha, L_\beta\}$ where $L_\gamma(x) = \gamma x (1 - x)$:

1. **Two-point toss-and-catch (`Papers.arxiv_2604_13124.LogisticCondC2`)**: symmetry of
   $\alpha = \beta / (\beta - 1)$ ($\beta \ne 1$), necessity and sufficiency for
   $\{x_\alpha^*, x_\beta^*\}$ to form a $2$-point toss-and-catch structure for distinct nonzero
   parameters, absence of bridging points, and the benchmark $(\alpha, \beta) = (3/2, 3)$ on
   $\{1/3, 2/3\}$.
2. **Three-point periodic-only obstruction**: no subset $\{x_\alpha^*, x_1, x_2\}$ formed from the
   nontrivial fixed point of $L_\alpha$ and a minimal-period-$2$ orbit $\{x_1, x_2\}$ of $L_\beta$
   ($\alpha \ne \beta$) is forward invariant under $L_\alpha$ or forms an IFS invariant set.
3. **Three-point toss-and-catch with bridging point (`Papers.arxiv_2604_13124.LogisticCondC3`)**:
   Cardano radicals `logisticAlphaC3` and `logisticBetaC3`, cubic relations and rational bounds,
   unique solvability of `(Cond. 3a)`–`(Cond. 3c)` for $\beta > 3$, $3$-point toss-and-catch
   realization on `logisticThreePointSet`, and unique bridging point $\{1 / \alpha\}$.

## Main declarations

- `Papers.arxiv_2604_13124.LogisticCondC2`, `Papers.arxiv_2604_13124.LogisticCondC2.symm_iff`,
  `Papers.arxiv_2604_13124.isNPointTossAndCatch_two_logistic_iff_logisticCondC2`,
  `Papers.arxiv_2604_13124.bridgingPoints_logistic_twoPoint_eq_empty`,
  `Papers.arxiv_2604_13124.isNPointTossAndCatch_two_logistic_three_halves_three`.
- `Papers.arxiv_2604_13124.not_mapsTo_logistic_threePoint_fixed_periodTwo`,
  `Papers.arxiv_2604_13124.not_isTwoMapIFSInvariant_logistic_threePoint_fixed_periodTwo`,
  `Papers.arxiv_2604_13124.not_isNPointTossAndCatch_three_logistic_fixed_periodTwo`.
- `Papers.arxiv_2604_13124.logisticAlphaC3`, `Papers.arxiv_2604_13124.logisticBetaC3`,
  `Papers.arxiv_2604_13124.LogisticCondC3`, `Papers.arxiv_2604_13124.logisticCondC3_iff_eq`,
  `Papers.arxiv_2604_13124.logisticThreePointTuple`,
  `Papers.arxiv_2604_13124.logisticThreePointSet`,
  `Papers.arxiv_2604_13124.isNPointTossAndCatch_three_logisticC3`,
  `Papers.arxiv_2604_13124.bridgingPoints_logisticThreePointSet`.

## Source correspondence

- Preprint version: `arXiv:2604.13124v2`.
- `main.tex`, Section II (`Sec:logistic-IFS`, `eq: C2`, `(Cond. 2)`, `fig:bif_compare`,
  `fig: 2points`, `fig:2p-tac`): `LogisticCondC2`, `LogisticCondC2.ne_one_left`,
  `LogisticCondC2.symm_iff`, `logisticFixedPt_right_of_logisticCondC2`,
  `isNPointTossAndCatch_two_logistic_iff_logisticCondC2`,
  `bridgingPoints_logistic_twoPoint_eq_empty`, `bridgingPoints_logistic_twoPoint_inv_eq_empty`,
  `logisticCondC2_three_halves_three`, `isNPointTossAndCatch_two_logistic_three_halves_three`.
- `SI.tex`, Section II (and `main.tex`, Section IV):
  `not_mapsTo_logistic_threePoint_fixed_periodTwo`,
  `not_isTwoMapIFSInvariant_logistic_threePoint_fixed_periodTwo`,
  `not_isNPointTossAndCatch_three_logistic_fixed_periodTwo`.
- `main.tex`, Section II (`fig:3points`, `fig:3p-tac`, `(Cond. 3)`, `(Cond. 3a)`–`(Cond. 3c)`):
  `logisticAlphaC3`, `logisticBetaC3`, `logisticAlphaC3_sub_one_cubed`,
  `sub_one_cubed_sub_eq_zero_iff`, `logisticBetaC3_eq_mul_sub_one`, `logisticAlphaC3_bounds`,
  `logisticBetaC3_bounds`, `LogisticCondC3`, `logisticCondC3_iff_eq`, `logisticThreePointTuple`,
  `logisticThreePointSet`, `isNPointTossAndCatch_three_logisticC3`,
  `bridgingPoints_logisticThreePointSet`, `nonempty_bridgingPoints_logisticThreePointSet`.
-/

@[expose] public section

namespace Papers.arxiv_2604_13124

open Dynamics Set Function

/-! ### 1. Two-point toss-and-catch in the logistic IFS (`LogisticCondC2`) -/

section TwoPointLogistic

/-- Parameter condition $\beta \ne 1 \wedge \alpha = \beta / (\beta - 1)$ characterizing $2$-point
toss-and-catch dynamics on the nontrivial fixed points $\{x_\alpha^*, x_\beta^*\}$ of
$\{L_\alpha, L_\beta\}$. -/
def LogisticCondC2 (α β : ℝ) : Prop := β ≠ 1 ∧ α = β / (β - 1)

/-- Definitional equality for `LogisticCondC2`. -/
theorem logisticCondC2_def (α β : ℝ) : LogisticCondC2 α β = (β ≠ 1 ∧ α = β / (β - 1)) := rfl

@[simp, grind =]
theorem logisticCondC2_iff {α β : ℝ} : LogisticCondC2 α β ↔ β ≠ 1 ∧ α = β / (β - 1) := Iff.rfl

/-- Under `LogisticCondC2 α β`, the left parameter automatically satisfies $\alpha \ne 1$. -/
theorem LogisticCondC2.ne_one_left {α β : ℝ} (h : LogisticCondC2 α β) : α ≠ 1 := by
  rcases h with ⟨hβ1, hα⟩; intro h1
  linarith [(eq_div_iff (sub_ne_zero.mpr hβ1)).mp (h1.symm.trans hα)]

/-- Bilinear form $\alpha + \beta = \alpha \beta$ of `LogisticCondC2 α β`. -/
theorem LogisticCondC2.add_eq_mul {α β : ℝ} (h : LogisticCondC2 α β) : α + β = α * β := by
  rcases h with ⟨hβ1, hα⟩; linarith [(eq_div_iff (sub_ne_zero.mpr hβ1)).mp hα]

/-- Symmetry of `LogisticCondC2` under exchanging $\alpha$ and $\beta$. -/
theorem LogisticCondC2.symm {α β : ℝ} (h : LogisticCondC2 α β) : LogisticCondC2 β α :=
  ⟨h.ne_one_left, (eq_div_iff (sub_ne_zero.mpr h.ne_one_left)).mpr (by linarith [h.add_eq_mul])⟩

/-- Equivalence of `LogisticCondC2 α β` and `LogisticCondC2 β α` without extra hypotheses. -/
theorem LogisticCondC2.symm_iff {α β : ℝ} : LogisticCondC2 α β ↔ LogisticCondC2 β α :=
  ⟨LogisticCondC2.symm, LogisticCondC2.symm⟩

/-- Under `LogisticCondC2 α β`, $\alpha$ is nonzero if and only if $\beta$ is nonzero. -/
theorem LogisticCondC2.ne_zero_iff {α β : ℝ} (h : LogisticCondC2 α β) : α ≠ 0 ↔ β ≠ 0 := by
  have hadd := h.add_eq_mul
  exact ⟨fun hα hβ ↦ hα (by subst hβ; linarith), fun hβ hα ↦ hβ (by subst hα; linarith)⟩

/-- Under `LogisticCondC2 α β` with $\beta \ne 0$, the nontrivial fixed point of $L_\beta$ equals
$1 / \alpha$, so $\{x_\alpha^*, x_\beta^*\} = \{(\alpha - 1) / \alpha, 1 / \alpha\}$. -/
theorem logisticFixedPt_right_of_logisticCondC2 {α β : ℝ} (h : LogisticCondC2 α β)
    (hβ : β ≠ 0) : logisticFixedPt β = 1 / α := by
  have hα : α ≠ 0 := h.ne_zero_iff.mpr hβ
  rw [logisticFixedPt_apply, div_eq_div_iff hβ hα]; linarith [h.add_eq_mul]

private lemma logisticFixedPt_eq_iff {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    logisticFixedPt α = logisticFixedPt β ↔ α = β := by
  rw [logisticFixedPt_apply, logisticFixedPt_apply, div_eq_div_iff hα hβ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]⟩

private lemma eq_zero_of_transGen_logisticMap_zero {α β y : ℝ}
    (ht : Relation.TransGen (TwoMapStep (logisticMap α) (logisticMap β)) 0 y) : y = 0 := by
  induction ht with
  | single hs => rcases hs with rfl | rfl <;> simp
  | tail _ hs ih => subst ih; rcases hs with rfl | rfl <;> simp

/-- **Necessary and sufficient condition for a $2$-point toss-and-catch on logistic fixed points**:
for nonzero distinct parameters $\alpha, \beta \in \mathbb{R}$, $\{x_\alpha^*, x_\beta^*\}$ forms a
$2$-point toss-and-catch structure of $\{L_\alpha, L_\beta\}$ if and only if `LogisticCondC2 α β`
holds. -/
theorem isNPointTossAndCatch_two_logistic_iff_logisticCondC2
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) :
    IsNPointTossAndCatch (logisticMap α) (logisticMap β) 2
      {logisticFixedPt α, logisticFixedPt β} ↔ LogisticCondC2 α β := by
  have hx_ne : logisticFixedPt α ≠ logisticFixedPt β := mt (logisticFixedPt_eq_iff hα hβ).mp hαβ
  refine ⟨fun htc ↦ ?_, fun hC2 ↦ ?_⟩
  · rw [isNPointTossAndCatch_iff, isTossAndCatch_iff] at htc
    rcases htc with ⟨⟨_, _, hinv, hsc⟩, _⟩
    have hxh0 : logisticFixedPt β ≠ 0 := fun h0 ↦
      hx_ne ((eq_zero_of_transGen_logisticMap_zero
        (hsc 0 (Or.inr h0.symm) (logisticFixedPt α) (Or.inl rfl))).trans h0.symm)
    have hβ1 : β ≠ 1 := by rintro rfl; apply hxh0; rw [logisticFixedPt_apply]; norm_num
    have hnot_self : logisticMap α (logisticFixedPt β) ≠ logisticFixedPt β := by
      rw [Ne, logisticMap_eq_self_iff hα]
      rintro (h0 | heq) <;> [exact hxh0 h0; exact hx_ne heq.symm]
    have hg_xh : logisticMap α (logisticFixedPt β) = logisticFixedPt α :=
      (hinv.mapsTo_left (Or.inr rfl)).resolve_right hnot_self
    have hxh_inv : logisticFixedPt β = 1 / α :=
      ((logisticMap_eq_logisticFixedPt_iff hα).mp hg_xh).resolve_right fun h ↦ hx_ne h.symm
    rw [logisticCondC2_iff]; refine ⟨hβ1, (eq_div_iff (sub_ne_zero.mpr hβ1)).mpr ?_⟩
    rw [logisticFixedPt_apply, div_eq_div_iff hβ hα] at hxh_inv; linarith
  · have hg_xg : logisticMap α (logisticFixedPt α) = logisticFixedPt α :=
      isFixedPt_logisticMap_logisticFixedPt hα
    have hg_xh : logisticMap α (logisticFixedPt β) = logisticFixedPt α := by
      rw [logisticFixedPt_right_of_logisticCondC2 hC2 hβ]
      exact (logisticMap_eq_logisticFixedPt_iff hα).mpr (Or.inl rfl)
    have hh_xh : logisticMap β (logisticFixedPt β) = logisticFixedPt β :=
      isFixedPt_logisticMap_logisticFixedPt hβ
    have hh_xg : logisticMap β (logisticFixedPt α) = logisticFixedPt β := by
      rw [logisticFixedPt_right_of_logisticCondC2 hC2.symm hα]
      exact (logisticMap_eq_logisticFixedPt_iff hβ).mpr (Or.inl rfl)
    rw [isNPointTossAndCatch_iff, isTossAndCatch_iff]
    refine ⟨⟨⟨logisticFixedPt α, Or.inl rfl⟩, (finite_singleton _).insert _, ?_, ?_⟩,
      ncard_pair hx_ne⟩
    · rw [isTwoMapIFSInvariant_iff]
      ext z; simp only [mem_insert_iff, mem_singleton_iff, mem_union, mem_image]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl) <;>
          [exact Or.inl ⟨_, Or.inl rfl, hg_xg⟩; exact Or.inr ⟨_, Or.inr rfl, hh_xh⟩]
      · rintro (⟨_, rfl | rfl, rfl⟩ | ⟨_, rfl | rfl, rfl⟩) <;>
          [exact Or.inl hg_xg; exact Or.inl hg_xh; exact Or.inr hh_xg; exact Or.inr hh_xh]
    · rw [isTwoMapStronglyConnected_iff]
      rintro x (rfl | rfl) y (rfl | rfl) <;>
        [exact Relation.TransGen.single (Or.inl hg_xg.symm);
         exact Relation.TransGen.single (Or.inr hh_xg.symm);
         exact Relation.TransGen.single (Or.inl hg_xh.symm);
         exact Relation.TransGen.single (Or.inr hh_xh.symm)]

/-- For any $\alpha \ne 0$ and $\beta \ne 0$, $\{x_\alpha^*, x_\beta^*\}$ contains no bridging
points under $\{L_\alpha, L_\beta\}$. -/
theorem bridgingPoints_logistic_twoPoint_eq_empty {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    bridgingPoints (logisticMap α) (logisticMap β) {logisticFixedPt α, logisticFixedPt β} = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx; rw [mem_bridgingPoints_iff] at hx
  rcases hx with ⟨rfl | rfl, hng, hnh⟩
  · exact hng (mem_periodicPts_of_isFixedPt (isFixedPt_logisticMap_logisticFixedPt hα))
  · exact hnh (mem_periodicPts_of_isFixedPt (isFixedPt_logisticMap_logisticFixedPt hβ))

/-- Under `LogisticCondC2 α β` with $\beta \ne 0$, $\{(\alpha - 1) / \alpha, 1 / \alpha\}$
contains no bridging points under $\{L_\alpha, L_\beta\}$. -/
theorem bridgingPoints_logistic_twoPoint_inv_eq_empty {α β : ℝ} (hβ : β ≠ 0)
    (hC2 : LogisticCondC2 α β) :
    bridgingPoints (logisticMap α) (logisticMap β) {logisticFixedPt α, 1 / α} = ∅ := by
  rw [← logisticFixedPt_right_of_logisticCondC2 hC2 hβ]
  exact bridgingPoints_logistic_twoPoint_eq_empty (hC2.ne_zero_iff.mpr hβ) hβ

/-- Concrete parameter pair $(\alpha, \beta) = (3/2, 3)$ (arising at $\gamma = 9/4$ and gap
$\delta = 1/3$ via $\alpha = \gamma(1 - \delta)$ and $\beta = \gamma(1 + \delta)$) satisfies
`LogisticCondC2`. -/
theorem logisticCondC2_three_halves_three : LogisticCondC2 (3 / 2) 3 := by
  rw [logisticCondC2_iff]; norm_num

/-- At $(\alpha, \beta) = (3/2, 3)$, $\{1/3, 2/3\}$ is a $2$-point toss-and-catch structure of
$\{L_{3/2}, L_3\}$. -/
theorem isNPointTossAndCatch_two_logistic_three_halves_three :
    IsNPointTossAndCatch (logisticMap (3 / 2)) (logisticMap 3) 2 {1 / 3, 2 / 3} := by
  have heq : ({1 / 3, 2 / 3} : Set ℝ) = {logisticFixedPt (3 / 2), logisticFixedPt 3} := by
    rw [logisticFixedPt_apply, logisticFixedPt_apply]; norm_num
  rw [heq]
  exact (isNPointTossAndCatch_two_logistic_iff_logisticCondC2 (by norm_num) (by norm_num)
    (by norm_num)).mpr logisticCondC2_three_halves_three

end TwoPointLogistic

/-! ### 2. Obstruction to bridging-point-free $3$-point logistic toss-and-catch -/

section ThreePointObstruction

/-- **Quadratic preimage obstruction for $3$-point periodic-only logistic sets**: for $\alpha \ne 0$
and $\alpha \ne \beta$, if $x_1$ has minimal period $2$ under $L_\beta$ with $x_2 = L_\beta(x_1)$
and both $x_1, x_2$ are distinct from $x_\alpha^*$, then $\{x_\alpha^*, x_1, x_2\}$ is not mapped
into itself by $L_\alpha$. -/
theorem not_mapsTo_logistic_threePoint_fixed_periodTwo {α β x₁ x₂ : ℝ}
    (hα : α ≠ 0) (hαβ : α ≠ β) (hper : minimalPeriod (logisticMap β) x₁ = 2)
    (hx₂ : x₂ = logisticMap β x₁) (hne₁ : logisticFixedPt α ≠ x₁)
    (hne₂ : logisticFixedPt α ≠ x₂) :
    ¬ MapsTo (logisticMap α) {logisticFixedPt α, x₁, x₂} {logisticFixedPt α, x₁, x₂} := by
  intro hmaps
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hper2, hnfix1⟩ := minimalPeriod_eq_prime_iff.mp hper
  have hx₁_img : logisticMap β x₂ = x₁ := by
    change logisticMap β (logisticMap β x₁) = x₁ at hper2; rwa [← hx₂] at hper2
  have hx₁_ne_x₂ : x₁ ≠ x₂ := fun heq ↦ hnfix1 (by rw [IsFixedPt, ← hx₂, heq])
  have hx₁_ne_zero : x₁ ≠ 0 := fun h0 ↦ hnfix1 (by rw [IsFixedPt, h0, logisticMap_zero])
  have hx₂_ne_zero : x₂ ≠ 0 := fun h0 ↦ hx₁_ne_zero (by rw [← hx₁_img, h0, logisticMap_zero])
  have hx₁_ne_one : x₁ ≠ 1 := fun h1 ↦ hx₂_ne_zero (by rw [hx₂, h1, logisticMap_one])
  have hx₂_ne_one : x₂ ≠ 1 := fun h1 ↦ hx₁_ne_zero (by rw [← hx₁_img, h1, logisticMap_one])
  have hnot_self : ∀ z : ℝ, z ≠ 0 → logisticFixedPt α ≠ z → logisticMap α z ≠ z := by
    intro z hz0 hzne; rw [Ne, logisticMap_eq_self_iff hα]
    rintro (h0 | heq) <;> [exact hz0 h0; exact hzne heq.symm]
  have hnot_other : ∀ z : ℝ, z ≠ 0 → z ≠ 1 → logisticMap α z ≠ logisticMap β z := by
    intro z hz0 hz1; rw [logisticMap_apply, logisticMap_apply]; intro heq
    exact hαβ (mul_right_cancel₀ (mul_ne_zero hz0 (sub_ne_zero.mpr hz1.symm)) (by linarith))
  have hgx₁ : logisticMap α x₁ = logisticFixedPt α := by
    rcases hmaps (Or.inr (Or.inl rfl)) with h0 | h1 | h2
    · exact h0
    · exact absurd h1 (hnot_self x₁ hx₁_ne_zero hne₁)
    · exact absurd (h2.trans hx₂) (hnot_other x₁ hx₁_ne_zero hx₁_ne_one)
  have hgx₂ : logisticMap α x₂ = logisticFixedPt α := by
    rcases hmaps (Or.inr (Or.inr rfl)) with h0 | h1 | h2
    · exact h0
    · exact absurd (h1.trans hx₁_img.symm) (hnot_other x₂ hx₂_ne_zero hx₂_ne_one)
    · exact absurd h2 (hnot_self x₂ hx₂_ne_zero hne₂)
  have hx₁_inv : x₁ = 1 / α :=
    ((logisticMap_eq_logisticFixedPt_iff hα).mp hgx₁).resolve_right fun h ↦ hne₁ h.symm
  have hx₂_inv : x₂ = 1 / α :=
    ((logisticMap_eq_logisticFixedPt_iff hα).mp hgx₂).resolve_right fun h ↦ hne₂ h.symm
  exact hx₁_ne_x₂ (hx₁_inv.trans hx₂_inv.symm)

/-- Under the hypotheses of `not_mapsTo_logistic_threePoint_fixed_periodTwo`, the set
$\{x_\alpha^*, x_1, x_2\}$ cannot be a two-map IFS invariant set of $\{L_\alpha, L_\beta\}$. -/
theorem not_isTwoMapIFSInvariant_logistic_threePoint_fixed_periodTwo {α β x₁ x₂ : ℝ}
    (hα : α ≠ 0) (hαβ : α ≠ β) (hper : minimalPeriod (logisticMap β) x₁ = 2)
    (hx₂ : x₂ = logisticMap β x₁) (hne₁ : logisticFixedPt α ≠ x₁)
    (hne₂ : logisticFixedPt α ≠ x₂) :
    ¬ IsTwoMapIFSInvariant (logisticMap α) (logisticMap β) {logisticFixedPt α, x₁, x₂} :=
  fun hinv ↦ not_mapsTo_logistic_threePoint_fixed_periodTwo hα hαβ hper hx₂ hne₁ hne₂
    hinv.mapsTo_left

/-- **Non-existence of bridging-point-free $3$-point logistic toss-and-catch on a fixed point and a
period-$2$ orbit**: for $\alpha \ne 0$ and $\alpha \ne \beta$, if $x_1$ has minimal period $2$ under
$L_\beta$ and $x_2 = L_\beta(x_1)$, then $\{x_\alpha^*, x_1, x_2\}$ is not a $3$-point
toss-and-catch structure of $\{L_\alpha, L_\beta\}$. -/
theorem not_isNPointTossAndCatch_three_logistic_fixed_periodTwo {α β x₁ x₂ : ℝ}
    (hα : α ≠ 0) (hαβ : α ≠ β) (hper : minimalPeriod (logisticMap β) x₁ = 2)
    (hx₂ : x₂ = logisticMap β x₁) :
    ¬ IsNPointTossAndCatch (logisticMap α) (logisticMap β) 3 {logisticFixedPt α, x₁, x₂} := by
  intro htc; rw [isNPointTossAndCatch_iff, isTossAndCatch_iff] at htc
  rcases htc with ⟨⟨_, _, hinv, _⟩, hcard⟩
  have hpair_le : ({x₁, x₂} : Set ℝ).ncard ≤ 2 := by
    by_cases h12 : x₁ = x₂ <;> [simp [h12]; rw [ncard_pair h12]]
  have hne₁ : logisticFixedPt α ≠ x₁ := fun heq ↦ by
    rw [heq, insert_eq_of_mem (Or.inl rfl)] at hcard; omega
  have hne₂ : logisticFixedPt α ≠ x₂ := fun heq ↦ by
    rw [heq, insert_eq_of_mem (Or.inr rfl)] at hcard; omega
  exact not_isTwoMapIFSInvariant_logistic_threePoint_fixed_periodTwo
    hα hαβ hper hx₂ hne₁ hne₂ hinv

end ThreePointObstruction

/-! ### 3. Three-point toss-and-catch with bridging point (`LogisticCondC3`) -/

section ThreePointLogistic

/-- Exact Cardano parameter $\alpha = \frac{1}{3}\bigl(3 + \sqrt[3]{(27 - 3\sqrt{69})/2} +
\sqrt[3]{(27 + 3\sqrt{69})/2}\bigr)$ for the $3$-point logistic toss-and-catch structure. -/
noncomputable def logisticAlphaC3 : ℝ :=
  (1 / 3 : ℝ) * (3 + ((27 - 3 * √69) / 2) ^ (1 / 3 : ℝ) + ((27 + 3 * √69) / 2) ^ (1 / 3 : ℝ))

/-- Definitional equality for `logisticAlphaC3`. -/
theorem logisticAlphaC3_def :
    logisticAlphaC3 =
      (1 / 3 : ℝ) *
        (3 + ((27 - 3 * √69) / 2) ^ (1 / 3 : ℝ) + ((27 + 3 * √69) / 2) ^ (1 / 3 : ℝ)) := rfl

/-- Exact Cardano parameter $\beta = \frac{1}{3}\bigl(2 + \sqrt[3]{(97 - 3\sqrt{69})/2} +
\sqrt[3]{(97 + 3\sqrt{69})/2}\bigr)$ for the $3$-point logistic toss-and-catch structure. -/
noncomputable def logisticBetaC3 : ℝ :=
  (1 / 3 : ℝ) * (2 + ((97 - 3 * √69) / 2) ^ (1 / 3 : ℝ) + ((97 + 3 * √69) / 2) ^ (1 / 3 : ℝ))

/-- Definitional equality for `logisticBetaC3`. -/
theorem logisticBetaC3_def :
    logisticBetaC3 =
      (1 / 3 : ℝ) *
        (2 + ((97 - 3 * √69) / 2) ^ (1 / 3 : ℝ) + ((97 + 3 * √69) / 2) ^ (1 / 3 : ℝ)) := rfl

private lemma three_mul_sqrt_69_bounds : 24 < 3 * √69 ∧ 3 * √69 < 25 := by
  have hsq : √69 ^ 2 = 69 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √69 := Real.sqrt_nonneg 69
  constructor <;> nlinarith

/-- Minimal cubic equation $(\alpha - 1)^3 - (\alpha - 1) - 1 = 0$ satisfied by `logisticAlphaC3`.
-/
theorem logisticAlphaC3_sub_one_cubed :
    (logisticAlphaC3 - 1) ^ 3 - (logisticAlphaC3 - 1) - 1 = 0 := by
  obtain ⟨_, hlt⟩ := three_mul_sqrt_69_bounds
  have hnn : 0 ≤ √69 := Real.sqrt_nonneg 69
  have hsq : √69 ^ 2 = 69 := Real.sq_sqrt (by norm_num)
  have hc := add_rpow_one_third_cubed (a := (27 - 3 * √69) / 2) (b := (27 + 3 * √69) / 2)
    (p := 3) (by linarith) (by linarith) (by norm_num) (by nlinarith)
  rw [logisticAlphaC3_def]; linear_combination (1 / 27 : ℝ) * hc

private lemma two_lt_logisticAlphaC3 : 2 < logisticAlphaC3 := by
  obtain ⟨hgt, hlt⟩ := three_mul_sqrt_69_bounds
  have hu₁ : 1 ≤ ((27 - 3 * √69) / 2) ^ (1 / 3 : ℝ) := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h (Real.rpow_nonneg (by linarith) _) (by decide : 3 ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at hp
    norm_num at hp; linarith
  have hu₂ : 2 < ((27 + 3 * √69) / 2) ^ (1 / 3 : ℝ) :=
    lt_of_pow_three_lt (by norm_num) (Real.rpow_nonneg (by linarith) _)
      (by rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by linarith)]; norm_num; linarith)
  rw [logisticAlphaC3_def]; linarith

/-- Tight four-decimal rational enclosure $2.3247 < \alpha < 2.3248$ for `logisticAlphaC3`. -/
theorem logisticAlphaC3_bounds :
    23247 / 10000 < logisticAlphaC3 ∧ logisticAlphaC3 < 23248 / 10000 := by
  have htgt : 1 < logisticAlphaC3 - 1 := by linarith [two_lt_logisticAlphaC3]
  have hb := depressed_cubic_bounds (c := 1) (d := 1)
    (a := 13247 / 10000) (b := 13248 / 10000) (t := logisticAlphaC3 - 1)
    (by nlinarith) (by nlinarith) (by linear_combination logisticAlphaC3_sub_one_cubed)
    (by norm_num) (by norm_num)
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Uniqueness of the real root of $t^3 - t - 1 = 0$: the unique real solution is
`logisticAlphaC3 - 1`. -/
theorem sub_one_cubed_sub_eq_zero_iff {t : ℝ} :
    t ^ 3 - t - 1 = 0 ↔ t = logisticAlphaC3 - 1 :=
  ⟨fun ht ↦ eq_of_depressed_cubic_eq (c := 1) (d := 1)
      (by nlinarith [logisticAlphaC3_bounds.1]) (by linarith)
      (by linarith [logisticAlphaC3_sub_one_cubed]),
    fun h ↦ h ▸ logisticAlphaC3_sub_one_cubed⟩

private lemma logisticBetaC3_cubic :
    logisticBetaC3 ^ 3 - 2 * logisticBetaC3 ^ 2 - 3 * logisticBetaC3 - 1 = 0 := by
  obtain ⟨_, hlt⟩ := three_mul_sqrt_69_bounds
  have hnn : 0 ≤ √69 := Real.sqrt_nonneg 69
  have hsq : √69 ^ 2 = 69 := Real.sq_sqrt (by norm_num)
  have hc := add_rpow_one_third_cubed (a := (97 - 3 * √69) / 2) (b := (97 + 3 * √69) / 2)
    (p := 13) (by linarith) (by linarith) (by norm_num) (by nlinarith)
  rw [logisticBetaC3_def]; linear_combination (1 / 27 : ℝ) * hc

/-- Exact polynomial relation `logisticBetaC3 = logisticAlphaC3 * (logisticAlphaC3 - 1)` linking the
two Cardano parameters of the $3$-point logistic toss-and-catch structure. -/
theorem logisticBetaC3_eq_mul_sub_one :
    logisticBetaC3 = logisticAlphaC3 * (logisticAlphaC3 - 1) := by
  let b₀ : ℝ := logisticAlphaC3 * (logisticAlphaC3 - 1)
  have hb₀_cub : b₀ ^ 3 - 2 * b₀ ^ 2 - 3 * b₀ - 1 = 0 := by
    dsimp [b₀]
    linear_combination ((logisticAlphaC3 - 1) ^ 3 + 3 * (logisticAlphaC3 - 1) ^ 2 +
      2 * (logisticAlphaC3 - 1) + 1) * logisticAlphaC3_sub_one_cubed
  have hs₀_gt : 723 / 100 < 3 * b₀ - 2 := by dsimp [b₀]; nlinarith [logisticAlphaC3_bounds.1]
  have heq := eq_of_depressed_cubic_eq (c := 39) (d := 97)
    (t := 3 * logisticBetaC3 - 2) (t₀ := 3 * b₀ - 2) (by nlinarith)
    (by linear_combination 27 * logisticBetaC3_cubic) (by linear_combination 27 * hb₀_cub)
  linarith

/-- Tight rational enclosure $3.0795 < \beta < 3.0797$ for `logisticBetaC3`. -/
theorem logisticBetaC3_bounds :
    30795 / 10000 < logisticBetaC3 ∧ logisticBetaC3 < 30797 / 10000 := by
  have hlo : 30795 / 10000 < logisticBetaC3 := by
    rw [logisticBetaC3_eq_mul_sub_one]; nlinarith [logisticAlphaC3_bounds.1]
  have hb := depressed_cubic_bounds (c := 39) (d := 97)
    (a := 3 * (30795 / 10000) - 2) (b := 3 * (30797 / 10000) - 2) (t := 3 * logisticBetaC3 - 2)
    (by nlinarith) (by nlinarith) (by linear_combination 27 * logisticBetaC3_cubic)
    (by norm_num) (by norm_num)
  exact ⟨hlo, by linarith [hb.2]⟩

/-- Ordering `logisticAlphaC3 < logisticBetaC3`. -/
theorem logisticAlphaC3_lt_logisticBetaC3 : logisticAlphaC3 < logisticBetaC3 := by
  linarith [logisticAlphaC3_bounds.2, logisticBetaC3_bounds.1]

/-- Lower period-$2$ threshold $3 < \beta$ for `logisticBetaC3`. -/
theorem three_lt_logisticBetaC3 : 3 < logisticBetaC3 := by linarith [logisticBetaC3_bounds.1]

/-- Upper unit-interval invariance bound $\beta < 4$ for `logisticBetaC3`. -/
theorem logisticBetaC3_lt_four : logisticBetaC3 < 4 := by linarith [logisticBetaC3_bounds.2]

/-- System of three transition equations characterizing the $3$-point logistic toss-and-catch
structure: $x_-(\beta) = x_\alpha^*$, $L_\beta(1 / \alpha) = x_+(\beta)$, and
$L_\alpha(x_+(\beta)) = 1 / \alpha$. -/
def LogisticCondC3 (α β : ℝ) : Prop :=
  logisticPeriodTwoMinus β = logisticFixedPt α ∧
    logisticMap β (1 / α) = logisticPeriodTwoPlus β ∧
    logisticMap α (logisticPeriodTwoPlus β) = 1 / α

/-- Definitional equality for `LogisticCondC3`. -/
theorem logisticCondC3_def (α β : ℝ) :
    LogisticCondC3 α β =
      (logisticPeriodTwoMinus β = logisticFixedPt α ∧
        logisticMap β (1 / α) = logisticPeriodTwoPlus β ∧
        logisticMap α (logisticPeriodTwoPlus β) = 1 / α) := rfl

@[simp, grind =]
theorem logisticCondC3_iff {α β : ℝ} :
    LogisticCondC3 α β ↔
      logisticPeriodTwoMinus β = logisticFixedPt α ∧
        logisticMap β (1 / α) = logisticPeriodTwoPlus β ∧
        logisticMap α (logisticPeriodTwoPlus β) = 1 / α := Iff.rfl

/-- At `logisticBetaC3`, the lower period-$2$ endpoint coincides with
`logisticFixedPt logisticAlphaC3`. -/
theorem logisticPeriodTwoMinus_logisticBetaC3 :
    logisticPeriodTwoMinus logisticBetaC3 = logisticFixedPt logisticAlphaC3 := by
  obtain ⟨hα_lo, hα_hi⟩ := logisticAlphaC3_bounds
  have hβ : 3 < logisticBetaC3 := three_lt_logisticBetaC3
  have hα0 : logisticAlphaC3 ≠ 0 := by linarith
  have hquad : logisticBetaC3 ^ 2 * (logisticFixedPt logisticAlphaC3) ^ 2 -
      logisticBetaC3 * (logisticBetaC3 + 1) * logisticFixedPt logisticAlphaC3 +
      (logisticBetaC3 + 1) = 0 := by
    rw [logisticFixedPt_apply]; field_simp; rw [logisticBetaC3_eq_mul_sub_one]
    linear_combination -logisticAlphaC3 ^ 2 * logisticAlphaC3_sub_one_cubed
  rcases eq_periodTwoMinus_or_plus_of_quad hβ hquad with hm | hp
  · exact hm.symm
  · exfalso
    have hlt_mid : logisticFixedPt logisticAlphaC3 <
        (logisticBetaC3 + 1) / (2 * logisticBetaC3) := by
      rw [logisticFixedPt_apply, div_lt_div_iff₀ (by linarith) (by linarith),
        logisticBetaC3_eq_mul_sub_one]
      have hmul : 0 < logisticAlphaC3 * (-logisticAlphaC3 ^ 2 + 3 * logisticAlphaC3 - 1) :=
        mul_pos (by linarith) (by nlinarith)
      linarith [show (logisticAlphaC3 * (logisticAlphaC3 - 1) + 1) * logisticAlphaC3 -
        (logisticAlphaC3 - 1) * (2 * (logisticAlphaC3 * (logisticAlphaC3 - 1))) =
        logisticAlphaC3 * (-logisticAlphaC3 ^ 2 + 3 * logisticAlphaC3 - 1) by ring]
    have hmid_lt : (logisticBetaC3 + 1) / (2 * logisticBetaC3) <
        logisticPeriodTwoPlus logisticBetaC3 := by
      rw [logisticPeriodTwoPlus_apply]
      have hrad : 0 < √((logisticBetaC3 + 1) * (logisticBetaC3 - 3)) :=
        Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
      exact div_lt_div_of_pos_right (by linarith) (by linarith)
    linarith [hp]

/-- At `logisticBetaC3`, the upper period-$2$ endpoint simplifies rationally to $1 / (\alpha - 1)$
where $\alpha =$ `logisticAlphaC3`. -/
theorem logisticPeriodTwoPlus_logisticBetaC3 :
    logisticPeriodTwoPlus logisticBetaC3 = 1 / (logisticAlphaC3 - 1) := by
  have hβ0 : logisticBetaC3 ≠ 0 := by linarith [three_lt_logisticBetaC3]
  have hα0 : logisticAlphaC3 ≠ 0 := by linarith [logisticAlphaC3_bounds.1]
  have hα1 : logisticAlphaC3 - 1 ≠ 0 := by linarith [logisticAlphaC3_bounds.1]
  have hsum := logisticPeriodTwo_sum hβ0
  rw [logisticPeriodTwoMinus_logisticBetaC3, logisticFixedPt_apply] at hsum
  rw [show logisticPeriodTwoPlus logisticBetaC3 =
      (logisticBetaC3 + 1) / logisticBetaC3 - (logisticAlphaC3 - 1) / logisticAlphaC3 by linarith]
  field_simp; rw [logisticBetaC3_eq_mul_sub_one]; ring

/-- The Cardano pair `(logisticAlphaC3, logisticBetaC3)` satisfies `LogisticCondC3`. -/
theorem logisticCondC3_logisticAlphaC3_logisticBetaC3 :
    LogisticCondC3 logisticAlphaC3 logisticBetaC3 := by
  have hα0 : logisticAlphaC3 ≠ 0 := by linarith [logisticAlphaC3_bounds.1]
  have hα1 : logisticAlphaC3 - 1 ≠ 0 := by linarith [logisticAlphaC3_bounds.1]
  rw [logisticCondC3_iff]; refine ⟨logisticPeriodTwoMinus_logisticBetaC3, ?_, ?_⟩
  · rw [← one_sub_logisticFixedPt hα0, logisticMap_one_sub,
      ← logisticPeriodTwoMinus_logisticBetaC3,
      logisticMap_logisticPeriodTwoMinus three_lt_logisticBetaC3]
  · rw [logisticPeriodTwoPlus_logisticBetaC3, logisticMap_apply]
    field_simp; linear_combination logisticAlphaC3_sub_one_cubed

/-- **Exact solution and uniqueness of `LogisticCondC3`**: for $\alpha \ne 0$ and $\beta > 3$,
`LogisticCondC3 α β` holds if and only if $\alpha =$ `logisticAlphaC3` and
$\beta =$ `logisticBetaC3`. -/
theorem logisticCondC3_iff_eq {α β : ℝ} (hα : α ≠ 0) (hβ : 3 < β) :
    LogisticCondC3 α β ↔ α = logisticAlphaC3 ∧ β = logisticBetaC3 := by
  refine ⟨fun hC3 ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ logisticCondC3_logisticAlphaC3_logisticBetaC3⟩
  rw [logisticCondC3_iff] at hC3; rcases hC3 with ⟨ha, _, hc⟩
  have hβ0 : β ≠ 0 := by linarith
  have heq1 : (α - 1) * β ^ 2 - α * β - α ^ 2 = 0 := by
    have hq := logisticPeriodTwoMinus_quad hβ; rw [ha, logisticFixedPt_apply] at hq
    have hid : α ^ 2 * (β ^ 2 * ((α - 1) / α) ^ 2 -
        β * (β + 1) * ((α - 1) / α) + (β + 1)) = -((α - 1) * β ^ 2 - α * β - α ^ 2) := by
      field_simp; ring
    rw [hq, mul_zero] at hid; linarith
  have hxplus : logisticPeriodTwoPlus β = (α + β) / (α * β) := by
    have hsum := logisticPeriodTwo_sum hβ0; rw [ha, logisticFixedPt_apply] at hsum
    rw [show logisticPeriodTwoPlus β = (β + 1) / β - (α - 1) / α by linarith]
    field_simp; ring
  have heq2 : (α - 2) * β ^ 2 + (α ^ 2 - 2 * α) * β - α ^ 2 = 0 := by
    rw [hxplus, logisticMap_apply] at hc
    have hsub : α * ((α + β) / (α * β)) * (1 - (α + β) / (α * β)) - 1 / α = 0 :=
      sub_eq_zero.mpr hc
    have hid : α * β ^ 2 * (α * ((α + β) / (α * β)) * (1 - (α + β) / (α * β)) - 1 / α) =
        (α - 2) * β ^ 2 + (α ^ 2 - 2 * α) * β - α ^ 2 := by field_simp; ring
    rw [hsub, mul_zero] at hid; exact hid.symm
  have hβ_rel : β = α * (α - 1) := by
    have hdiff : β * (β - α * (α - 1)) = 0 := by linear_combination heq1 - heq2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hβ0)
  have hcub : (α - 1) ^ 3 - (α - 1) - 1 = 0 := by
    rw [hβ_rel] at heq1
    have hfac : α ^ 2 * ((α - 1) ^ 3 - (α - 1) - 1) = 0 := by linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hα)
  have hα_eq : α = logisticAlphaC3 := by linarith [sub_one_cubed_sub_eq_zero_iff.mp hcub]
  exact ⟨hα_eq, by rw [hβ_rel, hα_eq, logisticBetaC3_eq_mul_sub_one]⟩

/-- Ordered $3$-tuple $\bigl(1 / \alpha,\; x_\alpha^*,\; x_+(\beta)\bigr)$ indexing the $3$-point
logistic toss-and-catch invariant set at `(logisticAlphaC3, logisticBetaC3)`. -/
noncomputable def logisticThreePointTuple : Fin 3 → ℝ :=
  ![1 / logisticAlphaC3, logisticFixedPt logisticAlphaC3, logisticPeriodTwoPlus logisticBetaC3]

/-- Definitional equality for `logisticThreePointTuple`. -/
theorem logisticThreePointTuple_def :
    logisticThreePointTuple =
      ![1 / logisticAlphaC3, logisticFixedPt logisticAlphaC3,
        logisticPeriodTwoPlus logisticBetaC3] := rfl

@[simp, grind =]
theorem logisticThreePointTuple_zero : logisticThreePointTuple 0 = 1 / logisticAlphaC3 := rfl

@[simp, grind =]
theorem logisticThreePointTuple_one :
    logisticThreePointTuple 1 = logisticFixedPt logisticAlphaC3 := rfl

@[simp, grind =]
theorem logisticThreePointTuple_two :
    logisticThreePointTuple 2 = logisticPeriodTwoPlus logisticBetaC3 := rfl

/-- The $3$-point logistic toss-and-catch set $\{1 / \alpha,\; x_\alpha^*,\; x_+(\beta)\}$ at
`(logisticAlphaC3, logisticBetaC3)`. -/
noncomputable def logisticThreePointSet : Set ℝ :=
  {1 / logisticAlphaC3, logisticFixedPt logisticAlphaC3, logisticPeriodTwoPlus logisticBetaC3}

/-- Definitional equality for `logisticThreePointSet`. -/
theorem logisticThreePointSet_def :
    logisticThreePointSet =
      {1 / logisticAlphaC3, logisticFixedPt logisticAlphaC3,
        logisticPeriodTwoPlus logisticBetaC3} := rfl

@[simp, grind =]
theorem mem_logisticThreePointSet_iff {x : ℝ} :
    x ∈ logisticThreePointSet ↔
      x = 1 / logisticAlphaC3 ∨ x = logisticFixedPt logisticAlphaC3 ∨
        x = logisticPeriodTwoPlus logisticBetaC3 := by
  rw [logisticThreePointSet_def, mem_insert_iff, mem_insert_iff, mem_singleton_iff]

/-- The indexed family `logisticThreePointTuple` is strictly increasing:
$1 / \alpha < x_\alpha^* < x_+(\beta)$. -/
theorem strictMono_logisticThreePointTuple : StrictMono logisticThreePointTuple := by
  obtain ⟨hα_lo, hα_hi⟩ := logisticAlphaC3_bounds
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i
  · change logisticThreePointTuple 0 < logisticThreePointTuple 1
    rw [logisticThreePointTuple_zero, logisticThreePointTuple_one, logisticFixedPt_apply]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · change logisticThreePointTuple 1 < logisticThreePointTuple 2
    rw [logisticThreePointTuple_one, logisticThreePointTuple_two, logisticFixedPt_apply,
      logisticPeriodTwoPlus_logisticBetaC3, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Injectivity of `logisticThreePointTuple`. -/
theorem injective_logisticThreePointTuple : Injective logisticThreePointTuple :=
  strictMono_logisticThreePointTuple.injective

/-- The range of `logisticThreePointTuple` is `logisticThreePointSet`. -/
theorem range_logisticThreePointTuple :
    range logisticThreePointTuple = logisticThreePointSet := by
  ext x; rw [mem_range, mem_logisticThreePointSet_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst hi; fin_cases i <;>
      [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  · rcases hx with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

/-- Every point of `logisticThreePointSet` lies strictly inside $(0, 1)$. -/
theorem logisticThreePointSet_subset_Ioo : logisticThreePointSet ⊆ Ioo 0 1 := by
  obtain ⟨hα_lo, _⟩ := logisticAlphaC3_bounds
  rw [← range_logisticThreePointTuple]
  refine subset_Ioo_of_strictMono strictMono_logisticThreePointTuple
    (div_pos one_pos (by linarith)) ?_
  change logisticPeriodTwoPlus logisticBetaC3 < 1
  rw [logisticPeriodTwoPlus_logisticBetaC3, div_lt_one (by linarith)]; linarith

/-- One-step transitions of $L_\alpha$ on `logisticThreePointTuple`. -/
theorem logisticMap_alphaC3_threePointTuple :
    logisticMap logisticAlphaC3 (logisticThreePointTuple 0) = logisticThreePointTuple 1 ∧
      logisticMap logisticAlphaC3 (logisticThreePointTuple 1) = logisticThreePointTuple 1 ∧
      logisticMap logisticAlphaC3 (logisticThreePointTuple 2) = logisticThreePointTuple 0 :=
  ⟨(logisticMap_eq_logisticFixedPt_iff (by linarith [logisticAlphaC3_bounds.1])).mpr (Or.inl rfl),
    isFixedPt_logisticMap_logisticFixedPt (by linarith [logisticAlphaC3_bounds.1]),
    (logisticCondC3_iff.mp logisticCondC3_logisticAlphaC3_logisticBetaC3).2.2⟩

/-- One-step transitions of $L_\beta$ on `logisticThreePointTuple`. -/
theorem logisticMap_betaC3_threePointTuple :
    logisticMap logisticBetaC3 (logisticThreePointTuple 0) = logisticThreePointTuple 2 ∧
      logisticMap logisticBetaC3 (logisticThreePointTuple 1) = logisticThreePointTuple 2 ∧
      logisticMap logisticBetaC3 (logisticThreePointTuple 2) = logisticThreePointTuple 1 := by
  refine ⟨(logisticCondC3_iff.mp logisticCondC3_logisticAlphaC3_logisticBetaC3).2.1, ?_, ?_⟩
  · rw [logisticThreePointTuple_one, ← logisticPeriodTwoMinus_logisticBetaC3]
    exact logisticMap_logisticPeriodTwoMinus three_lt_logisticBetaC3
  · rw [logisticThreePointTuple_two, logisticThreePointTuple_one,
      ← logisticPeriodTwoMinus_logisticBetaC3]
    exact logisticMap_logisticPeriodTwoPlus three_lt_logisticBetaC3

/-- **Three-point toss-and-catch realization**: `logisticThreePointSet` is a $3$-point
toss-and-catch structure of $\{L_\alpha, L_\beta\}$ at `(logisticAlphaC3, logisticBetaC3)`. -/
theorem isNPointTossAndCatch_three_logisticC3 :
    IsNPointTossAndCatch (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3) 3
      logisticThreePointSet := by
  obtain ⟨hg0, hg1, hg2⟩ := logisticMap_alphaC3_threePointTuple
  obtain ⟨hh0, hh1, hh2⟩ := logisticMap_betaC3_threePointTuple
  rw [← range_logisticThreePointTuple]
  refine isNPointTossAndCatch_range_of_cycle (by decide) logisticThreePointTuple
    injective_logisticThreePointTuple ?_ ?_ ?_ id surjective_id ?_
  · intro i; fin_cases i <;> [exact ⟨1, hg0.symm⟩; exact ⟨1, hg1.symm⟩; exact ⟨0, hg2.symm⟩]
  · intro i; fin_cases i <;> [exact ⟨2, hh0.symm⟩; exact ⟨2, hh1.symm⟩; exact ⟨1, hh2.symm⟩]
  · intro i; fin_cases i <;>
      [exact ⟨2, Or.inl hg2⟩; exact ⟨1, Or.inl hg1⟩; exact ⟨1, Or.inr hh1⟩]
  · intro i; rw [twoMapStep_iff]; fin_cases i <;>
      [exact Or.inl hg0.symm; exact Or.inr hh1.symm; exact Or.inl hg2.symm]

/-- **Exact bridging-point set in the $3$-point logistic toss-and-catch**: the unique bridging
point of `logisticThreePointSet` under `{logisticMap logisticAlphaC3, logisticMap logisticBetaC3}`
is $1 / \alpha$. -/
theorem bridgingPoints_logisticThreePointSet :
    bridgingPoints (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3)
      logisticThreePointSet = {1 / logisticAlphaC3} := by
  obtain ⟨hg0, hg1, _⟩ := logisticMap_alphaC3_threePointTuple
  obtain ⟨hh0, hh1, _⟩ := logisticMap_betaC3_threePointTuple
  have h1_g : logisticThreePointTuple 1 ∈ periodicPts (logisticMap logisticAlphaC3) :=
    mem_periodicPts_of_isFixedPt hg1
  have h1_h : logisticThreePointTuple 1 ∈ periodicPts (logisticMap logisticBetaC3) := by
    rw [logisticThreePointTuple_one, ← logisticPeriodTwoMinus_logisticBetaC3]
    exact mem_periodicPts_of_minimalPeriod_pos
      (by rw [minimalPeriod_logisticMap_logisticPeriodTwoMinus three_lt_logisticBetaC3]; decide)
  have h2_h : logisticThreePointTuple 2 ∈ periodicPts (logisticMap logisticBetaC3) := by
    rw [logisticThreePointTuple_two]
    exact mem_periodicPts_of_minimalPeriod_pos
      (by rw [minimalPeriod_logisticMap_logisticPeriodTwoPlus three_lt_logisticBetaC3]; decide)
  have h01_ne : logisticThreePointTuple 0 ≠ logisticThreePointTuple 1 :=
    injective_logisticThreePointTuple.ne (by decide)
  have h0_ng : logisticThreePointTuple 0 ∉ periodicPts (logisticMap logisticAlphaC3) :=
    notMem_periodicPts_of_iterate_eq h01_ne h1_g (r := 1)
      (by change logisticMap logisticAlphaC3 (logisticThreePointTuple 0) =
            logisticMap logisticAlphaC3 (logisticThreePointTuple 1); rw [hg0, hg1])
  have h0_nh : logisticThreePointTuple 0 ∉ periodicPts (logisticMap logisticBetaC3) :=
    notMem_periodicPts_of_iterate_eq h01_ne h1_h (r := 1)
      (by change logisticMap logisticBetaC3 (logisticThreePointTuple 0) =
            logisticMap logisticBetaC3 (logisticThreePointTuple 1); rw [hh0, hh1])
  ext x
  rw [mem_bridgingPoints_iff, ← range_logisticThreePointTuple, mem_singleton_iff,
    ← logisticThreePointTuple_zero]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, rfl⟩, h0_ng, h0_nh⟩⟩
  rintro ⟨⟨i, rfl⟩, hng, hnh⟩; fin_cases i <;> [rfl; exact absurd h1_g hng; exact absurd h2_h hnh]

/-- `logisticThreePointSet` possesses at least one bridging point under
`{logisticMap logisticAlphaC3, logisticMap logisticBetaC3}`. -/
theorem nonempty_bridgingPoints_logisticThreePointSet :
    (bridgingPoints (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3)
      logisticThreePointSet).Nonempty := by
  rw [bridgingPoints_logisticThreePointSet]; exact singleton_nonempty _

end ThreePointLogistic

end Papers.arxiv_2604_13124
