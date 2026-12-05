module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Sebastian Pokutta, "Joint-Range
   Inequalities for Nonconvex QCQPs", arXiv:2608.03318, https://arxiv.org/abs/2608.03318.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2608_03318.Defs

import Mathlib.Basic.ENNReal.Real

/-!
# Secant Mixed-Joint-Range Inequalities

Formalization of Section 5 of Liding Xu and Sebastian Pokutta,
*Joint-Range Inequalities for Nonconvex QCQPs* (`arXiv:2608.03318`).

## Main declarations

- `affineMP`, `mixedSlack`, `mixedSlack_affineMP`, `coneMP`, `mixedRay`, `coneMP_ray_decomp`,
  `mixedCylinder`, `interior_mixedCylinder`: four-dimensional mixed-projection space, slack
  coordinates, simplicial cone, and cylinder geometry (Section 5).
- `mixed_freeSet_and_apex`: cylinder $S_{\mathrm{MP}}$-freeness and apex interior condition under
  (A1) and (A2) (Lemma `lem:free-set-apex-condition`).
- `secantMixedJointRange_cut_valid`, `secantMixedJointRange_valid`,
  `secantMixedJointRange_generalized_valid`: four-dimensional and generalized
  $(2 + m)$-dimensional secant mixed-joint-range intersection cuts
  (`eq:mixed-intersection-cut`, `eq:mixed-lifted-intersection-cut`,
  Theorem `thm:mixed-joint-range-secant`, Remark `rem:mixed-generalization`).

## Source correspondence

- `main.tex`, Section 5 (`lem:free-set-apex-condition`,
  `eq:mixed-slack`, `eq:mixed-step-length`, `eq:mixed-intersection-cut`,
  `eq:mixed-lifted-intersection-cut`, `thm:mixed-joint-range-secant`, `rem:mixed-generalization`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_03318

open scoped InnerProductSpace RealInnerProductSpace ENNReal

noncomputable section

public section

/-! ### Section 5: Secant Mixed-Joint-Range Inequalities -/

private lemma inner_eq_quadEval_of_isSparseLifted {n : ℕ} {E : Set (Fin n × Fin n)}
    {Θ X : Matrix.SymmFrobenius (Fin n)} (hΘ : Θ ∈ sparseSymmSubmodule E)
    (θ : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hX : IsSparseLifted E X x) :
    inner ℝ Θ X + inner ℝ θ x = quadEval Θ θ x := by
  rw [inner_eq_quadHomogEval_of_isSparseLifted hΘ hX, quadEval_def, quadHomogEval_def]

/-- Four-dimensional mixed-projection affine map
$\mathcal{A}_{\mathrm{MP}}(X, x) = (y_1, y_2, y_3, y_4)$ extracting two nonnegative slack rows
$y_3, y_4$ from the two base inequalities (`eq:mixed-base-rewrite`). -/
def affineMP {n : ℕ}
    (Θ₁ Θ₂ Θ₃ Θ₄ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ θ₃ θ₄ : EuclideanSpace ℝ (Fin n))
    (φ₃ φ₄ a₁₃ a₁₄ a₂₃ a₂₄ : ℝ)
    (p : Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ℝ × ℝ × ℝ × ℝ :=
  let y₃ := φ₃ + inner ℝ Θ₃ p.1 + inner ℝ θ₃ p.2
  let y₄ := φ₄ + inner ℝ Θ₄ p.1 + inner ℝ θ₄ p.2
  (inner ℝ Θ₁ p.1 + inner ℝ θ₁ p.2 - a₁₃ * y₃ - a₁₄ * y₄,
   inner ℝ Θ₂ p.1 + inner ℝ θ₂ p.2 - a₂₃ * y₃ - a₂₄ * y₄,
   y₃, y₄)

@[simp]
theorem affineMP_apply {n : ℕ}
    (Θ₁ Θ₂ Θ₃ Θ₄ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ θ₃ θ₄ : EuclideanSpace ℝ (Fin n))
    (φ₃ φ₄ a₁₃ a₁₄ a₂₃ a₂₄ : ℝ)
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    affineMP Θ₁ Θ₂ Θ₃ Θ₄ θ₁ θ₂ θ₃ θ₄ φ₃ φ₄ a₁₃ a₁₄ a₂₃ a₂₄ (X, x) =
      (inner ℝ Θ₁ X + inner ℝ θ₁ x - a₁₃ * (φ₃ + inner ℝ Θ₃ X + inner ℝ θ₃ x) -
        a₁₄ * (φ₄ + inner ℝ Θ₄ X + inner ℝ θ₄ x),
       inner ℝ Θ₂ X + inner ℝ θ₂ x - a₂₃ * (φ₃ + inner ℝ Θ₃ X + inner ℝ θ₃ x) -
        a₂₄ * (φ₄ + inner ℝ Θ₄ X + inner ℝ θ₄ x),
       φ₃ + inner ℝ Θ₃ X + inner ℝ θ₃ x,
       φ₄ + inner ℝ Θ₄ X + inner ℝ θ₄ x) := by
  delta affineMP; rfl

/-- Four-dimensional slack coordinates $(\eta_1, \eta_2, \eta_3, \eta_4)$ of the mixed cone
$K_{\mathrm{MP}}$ (`eq:mixed-slack`). -/
def mixedSlack (φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ : ℝ) (y : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  (y.1 + a₁₃ * y.2.2.1 + a₁₄ * y.2.2.2 + φ₁,
   y.2.1 + a₂₃ * y.2.2.1 + a₂₄ * y.2.2.2 + φ₂,
   y.2.2.1,
   y.2.2.2)

@[simp]
theorem mixedSlack_apply (φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ : ℝ) (y : ℝ × ℝ × ℝ × ℝ) :
    mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ y =
      (y.1 + a₁₃ * y.2.2.1 + a₁₄ * y.2.2.2 + φ₁,
       y.2.1 + a₂₃ * y.2.2.1 + a₂₄ * y.2.2.2 + φ₂,
       y.2.2.1,
       y.2.2.2) := by
  delta mixedSlack; rfl

/-- Cancellation of extracted mixed slacks along $y = \mathcal{A}_{\mathrm{MP}}(X, x)$. -/
theorem mixedSlack_affineMP {n : ℕ}
    (Θ₁ Θ₂ Θ₃ Θ₄ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ θ₃ θ₄ : EuclideanSpace ℝ (Fin n))
    (φ₁ φ₂ φ₃ φ₄ a₁₃ a₁₄ a₂₃ a₂₄ : ℝ)
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄
        (affineMP Θ₁ Θ₂ Θ₃ Θ₄ θ₁ θ₂ θ₃ θ₄ φ₃ φ₄ a₁₃ a₁₄ a₂₃ a₂₄ (X, x)) =
      (inner ℝ Θ₁ X + inner ℝ θ₁ x + φ₁,
       inner ℝ Θ₂ X + inner ℝ θ₂ x + φ₂,
       φ₃ + inner ℝ Θ₃ X + inner ℝ θ₃ x,
       φ₄ + inner ℝ Θ₄ X + inner ℝ θ₄ x) := by
  ext <;> simp <;> ring

/-- Four-dimensional simplicial mixed cone
$K_{\mathrm{MP}} = \{y \in \mathbb{R}^4 : \eta(y) \ge 0\}$. -/
def coneMP (φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {y | 0 ≤ (mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ y).1 ∧
       0 ≤ (mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ y).2.1 ∧
       0 ≤ (mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ y).2.2.1 ∧
       0 ≤ (mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ y).2.2.2}

@[simp]
theorem mem_coneMP_iff {φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ : ℝ} {y : ℝ × ℝ × ℝ × ℝ} :
    y ∈ coneMP φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ ↔
      0 ≤ y.1 + a₁₃ * y.2.2.1 + a₁₄ * y.2.2.2 + φ₁ ∧
      0 ≤ y.2.1 + a₂₃ * y.2.2.1 + a₂₄ * y.2.2.2 + φ₂ ∧
      0 ≤ y.2.2.1 ∧
      0 ≤ y.2.2.2 := by
  delta coneMP; simp

/-- Extreme ray directions $r_1, r_2, r_3, r_4 \in \mathbb{R}^4$ of $K_{\mathrm{MP}}$
(`eq:mixed-step-length`). -/
def mixedRay (a₁₃ a₁₄ a₂₃ a₂₄ : ℝ) : Fin 4 → ℝ × ℝ × ℝ × ℝ
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (-a₁₃, -a₂₃, 1, 0)
  | 3 => (-a₁₄, -a₂₄, 0, 1)

/-- Ray expansion $y = y' + \sum_{j=1}^4 \eta_j r_j$ around $y' = (-\phi_1, -\phi_2, 0, 0)$. -/
theorem coneMP_ray_decomp (φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ : ℝ) (y : ℝ × ℝ × ℝ × ℝ) :
    let η := mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ y
    let r := mixedRay a₁₃ a₁₄ a₂₃ a₂₄
    y = (-φ₁, -φ₂, 0, 0) + η.1 • r 0 + η.2.1 • r 1 + η.2.2.1 • r 2 + η.2.2.2 • r 3 := by
  ext <;> simp [mixedSlack, mixedRay] <;> ring

/-- Four-dimensional cylinder
$C \times \mathbb{R}^2 = \{y \in \mathbb{R}^4 : (y_1, y_2) \in C\}$. -/
def mixedCylinder (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {y | (y.1, y.2.1) ∈ C}

@[simp]
theorem mem_mixedCylinder_iff {C : Set (ℝ × ℝ)} {y : ℝ × ℝ × ℝ × ℝ} :
    y ∈ mixedCylinder C ↔ (y.1, y.2.1) ∈ C := by
  delta mixedCylinder; rfl

/-- Interior commutes with cylindrical extension:
$\mathrm{int}(C \times \mathbb{R}^2) = \mathrm{int}(C) \times \mathbb{R}^2$. -/
theorem interior_mixedCylinder (C : Set (ℝ × ℝ)) :
    interior (mixedCylinder C) = mixedCylinder (interior C) := by
  ext y
  rw [mem_mixedCylinder_iff, mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · let lift : ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun z ↦ (z.1, z.2, y.2.2.1, y.2.2.2)
    have hcont : Continuous lift :=
      continuous_fst.prodMk (continuous_snd.prodMk (continuous_const.prodMk continuous_const))
    have hpre : lift ⁻¹' mixedCylinder C = C := by ext z; simp [lift]
    rw [← hpre]
    exact hcont.continuousAt.preimage_mem_nhds hy
  · let proj : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, z.2.1)
    have hcont : Continuous proj := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    exact hcont.continuousAt.preimage_mem_nhds hy

/-- Under assumptions (A1) and (A2), $C_{\mathrm{MP}} = \widehat{C} \times \mathbb{R}^2$ is
$(S_{\mathrm{MP}} \times \mathbb{R}^2)$-free and contains the apex $(-\phi_1, -\phi_2, 0, 0)$ in
its interior (Lemma `lem:free-set-apex-condition`). -/
theorem mixed_freeSet_and_apex {C_hat S_MP : Set (ℝ × ℝ)} {φ₁ φ₂ : ℝ}
    (hClosed : IsClosed C_hat) (hConv : Convex ℝ C_hat)
    (hA1 : S_MP = frontier C_hat ∨ S_MP = closure C_hatᶜ)
    (hA2 : (-φ₁, -φ₂) ∈ interior C_hat) :
    IsSFree (mixedCylinder C_hat) {y : ℝ × ℝ × ℝ × ℝ | (y.1, y.2.1) ∈ S_MP} ∧
      (-φ₁, -φ₂, 0, 0) ∈ interior (mixedCylinder C_hat) := by
  let proj : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun y ↦ (y.1, y.2.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hprojCont : Continuous proj := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hdisj2 : Disjoint (interior C_hat) S_MP := by
    rcases hA1 with rfl | rfl
    · exact Set.disjoint_left.mpr fun z hzInt hzFr ↦ hzFr.2 hzInt
    · rw [closure_compl]; exact disjoint_compl_right
  rw [isSFree_def]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact hClosed.preimage hprojCont
  · exact hConv.linear_preimage proj
  · rw [interior_mixedCylinder, Set.disjoint_left]
    intro y hyInt hyS
    exact Set.disjoint_left.mp hdisj2 hyInt hyS
  · rw [interior_mixedCylinder]; exact hA2

private lemma ray_intersection_cut_abstract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hConv : Convex ℝ C) {y' : E} (hy' : y' ∈ interior C)
    {p : ℕ} (r : Fin p → E) (η : Fin p → ℝ) (hη : ∀ j, 0 ≤ η j)
    (hy_notInt : y' + ∑ j : Fin p, η j • r j ∉ interior C) :
    1 ≤ ∑ j : Fin p, ((rayStepLength C y' (r j))⁻¹).toReal * η j := by
  let α : Fin p → ℝ := fun j ↦ ((rayStepLength C y' (r j))⁻¹).toReal
  by_contra hlt
  push Not at hlt
  set s : ℝ := ∑ j : Fin p, α j * η j
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (hη j)
  by_cases hAllZero : ∀ j : Fin p, η j = 0
  · apply hy_notInt; simpa [hAllZero] using hy'
  · push Not at hAllZero
    set θ : ℝ := (s + 1) / 2
    have hs_lt_θ : s < θ := by dsimp [θ]; linarith
    have hθ_lt_one : θ < 1 := by dsimp [θ]; linarith
    let β : Fin p → ℝ := fun j ↦ α j + (θ - s) / ((p + 1 : ℝ) * η j)
    have hstep : ∀ j : Fin p, 0 < η j → y' + (1 / β j) • r j ∈ C := by
      intro j hjPos
      have hp1 : (0 : ℝ) < (p + 1 : ℝ) := by positivity
      have hdiff_pos : 0 < (θ - s) / ((p + 1 : ℝ) * η j) :=
        div_pos (sub_pos.mpr hs_lt_θ) (mul_pos hp1 hjPos)
      have hα_lt_β : α j < β j := lt_add_of_pos_right _ hdiff_pos
      have hβ_pos : 0 < β j := lt_of_le_of_lt ENNReal.toReal_nonneg hα_lt_β
      set t : ℝ := 1 / β j
      have ht_pos : 0 < t := one_div_pos.mpr hβ_pos
      have hexists : ∃ u : ℝ, t ≤ u ∧ y' + u • r j ∈ C := by
        cases htop : rayStepLength C y' (r j) with
        | top =>
          have htop' : sSup ((fun c : NNReal ↦ (c : ENNReal)) ''
              {c : NNReal | y' + (c : ℝ) • r j ∈ C}) = ⊤ := by
            simpa [rayStepLength_def] using htop
          rw [sSup_eq_top] at htop'
          obtain ⟨_, ⟨c, hcC, rfl⟩, hcgt⟩ := htop' (ENNReal.ofReal t) ENNReal.ofReal_lt_top
          exact ⟨(c : ℝ), (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hcgt.le, hcC⟩
        | coe c =>
          have hα_eq : α j = (c : ℝ)⁻¹ := by simp [α, htop, ENNReal.toReal_inv]
          have hc_pos : 0 < (c : ℝ) := by
            by_contra hc0
            have hc_zero : (c : ℝ) = 0 := le_antisymm (not_lt.mp hc0) c.coe_nonneg
            have hmem : ∀ᶠ u : ℝ in nhds 0, y' + u • r j ∈ C := by
              have hcont : Continuous (fun u : ℝ ↦ y' + u • r j) :=
                continuous_const.add (continuous_id.smul continuous_const)
              exact hcont.continuousAt.preimage_mem_nhds
                (by simpa using mem_interior_iff_mem_nhds.mp hy')
            obtain ⟨ε, hεPos, hεMem⟩ := Metric.eventually_nhds_iff.mp hmem
            have hhalf : (⟨ε / 2, by linarith⟩ : NNReal) ∈
                {u : NNReal | y' + (u : ℝ) • r j ∈ C} := by
              apply hεMem
              change dist (ε / 2) 0 < ε
              rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hεPos)]
              exact half_lt_self hεPos
            have hle := coe_le_rayStepLength hhalf
            rw [htop] at hle
            have : ε / 2 ≤ (c : ℝ) := ENNReal.coe_le_coe.mp hle
            linarith
          have ht_lt_c : t < (c : ℝ) := by
            have hinv_lt : (c : ℝ)⁻¹ < β j := hα_eq ▸ hα_lt_β
            have h1 : (β j)⁻¹ < (c : ℝ) := (inv_lt_comm₀ hc_pos hβ_pos).mp hinv_lt
            simpa [t, one_div] using h1
          have htop' : sSup ((fun u : NNReal ↦ (u : ENNReal)) ''
              {u : NNReal | y' + (u : ℝ) • r j ∈ C}) = (c : ENNReal) := by
            simpa [rayStepLength_def] using htop
          have hlt_sup : (ENNReal.ofReal t) <
              sSup ((fun u : NNReal ↦ (u : ENNReal)) ''
                {u : NNReal | y' + (u : ℝ) • r j ∈ C}) := by
            rw [htop', ENNReal.ofReal_lt_coe_iff ht_pos.le]
            exact ht_lt_c
          obtain ⟨_, ⟨u, huC, rfl⟩, hugt⟩ := lt_sSup_iff.mp hlt_sup
          exact ⟨(u : ℝ), (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hugt.le, huC⟩
      obtain ⟨u, htu, huC⟩ := hexists
      have hu_pos : 0 < u := lt_of_lt_of_le ht_pos htu
      have hcombo := hConv (interior_subset hy') huC
        (a := 1 - t / u) (b := t / u)
        (sub_nonneg.mpr ((div_le_one hu_pos).mpr htu))
        (div_nonneg ht_pos.le hu_pos.le)
        (sub_add_cancel 1 (t / u))
      have hpt : (1 - t / u) • y' + (t / u) • (y' + u • r j) = y' + t • r j := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
          div_mul_cancel₀ _ hu_pos.ne']
      rwa [hpt] at hcombo
    let Spos : Finset (Fin p) := Finset.univ.filter (fun j ↦ 0 < η j)
    have hSpos_nonempty : Spos.Nonempty := by
      obtain ⟨j, hjne⟩ := hAllZero
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne (hη j) (Ne.symm hjne)⟩⟩
    let w : Fin p → ℝ := fun j ↦ β j * η j
    have hw_pos : ∀ j ∈ Spos, 0 < w j := by
      intro j hj
      have hjPos : 0 < η j := (Finset.mem_filter.mp hj).2
      have hp1 : (0 : ℝ) < (p + 1 : ℝ) := by positivity
      have hβ_pos : 0 < β j := lt_of_le_of_lt ENNReal.toReal_nonneg
        (lt_add_of_pos_right _ (div_pos (sub_pos.mpr hs_lt_θ) (mul_pos hp1 hjPos)))
      exact mul_pos hβ_pos hjPos
    set W : ℝ := ∑ j ∈ Spos, w j
    have hW_pos : 0 < W := Finset.sum_pos hw_pos hSpos_nonempty
    have hW_lt_θ : W < θ := by
      have hterm : ∀ j ∈ Spos, w j = α j * η j + (θ - s) / (p + 1 : ℝ) := by
        intro j hj
        have hjPos : 0 < η j := (Finset.mem_filter.mp hj).2
        dsimp [w, β]; rw [add_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hjPos.ne']
      have hsum_α : ∑ j ∈ Spos, α j * η j = s := by
        dsimp [s]
        refine Finset.sum_subset (Finset.subset_univ Spos) fun j _ hjNot ↦ ?_
        have hj0 : η j = 0 := le_antisymm (not_lt.mp (fun h ↦ hjNot
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))) (hη j)
        simp [hj0]
      have hcard_le : (Spos.card : ℝ) ≤ p := by
        have h1 : Spos.card ≤ p := by simpa using Finset.card_le_univ Spos
        exact_mod_cast h1
      have hp1 : (0 : ℝ) < (p + 1 : ℝ) := by positivity
      calc W = ∑ j ∈ Spos, (α j * η j + (θ - s) / (p + 1 : ℝ)) :=
            Finset.sum_congr rfl hterm
        _ = (∑ j ∈ Spos, α j * η j) + (Spos.card : ℝ) * ((θ - s) / (p + 1 : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = s + (Spos.card : ℝ) * ((θ - s) / (p + 1 : ℝ)) := by rw [hsum_α]
        _ ≤ s + (p : ℝ) * ((θ - s) / (p + 1 : ℝ)) := by gcongr
        _ < θ := by
            have hmul : (p : ℝ) * ((θ - s) / (p + 1 : ℝ)) < (θ - s) * 1 := by
              rw [mul_div_left_comm]
              exact mul_lt_mul_of_pos_left ((div_lt_one hp1).mpr (by linarith))
                (sub_pos.mpr hs_lt_θ)
            linarith
    let zAvg : E := ∑ j ∈ Spos, (w j / W) • (y' + (1 / β j) • r j)
    have hzAvg_mem : zAvg ∈ C := by
      refine hConv.sum_mem (fun j hj ↦ div_nonneg (hw_pos j hj).le hW_pos.le) ?_ ?_
      · rw [← Finset.sum_div, div_self hW_pos.ne']
      · intro j hj; exact hstep j (Finset.mem_filter.mp hj).2
    have hy_decomp : (1 - W) • y' + W • zAvg = y' + ∑ j : Fin p, η j • r j := by
      have hsmul : W • zAvg = ∑ j ∈ Spos, w j • (y' + (1 / β j) • r j) := by
        dsimp [zAvg]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hW_pos.ne']
      rw [hsmul]
      have hsplit : ∑ j ∈ Spos, w j • (y' + (1 / β j) • r j) =
          W • y' + ∑ j ∈ Spos, η j • r j := by
        simp_rw [smul_add, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_smul]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjPos : 0 < η j := (Finset.mem_filter.mp hj).2
          have hp1 : (0 : ℝ) < (p + 1 : ℝ) := by positivity
          have hβ_pos : 0 < β j := lt_of_le_of_lt ENNReal.toReal_nonneg
            (lt_add_of_pos_right _ (div_pos (sub_pos.mpr hs_lt_θ) (mul_pos hp1 hjPos)))
          rw [smul_smul]; congr 1; dsimp [w]; field_simp [hβ_pos.ne']
      rw [hsplit, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
      congr 1
      refine Finset.sum_subset (Finset.subset_univ Spos) fun j _ hjNot ↦ ?_
      have hj0 : η j = 0 := le_antisymm (not_lt.mp (fun h ↦ hjNot
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))) (hη j)
      simp [hj0]
    apply hy_notInt
    rw [← hy_decomp]
    exact hConv.combo_interior_self_mem_interior hy' hzAvg_mem (by linarith) hW_pos.le
      (sub_add_cancel 1 W)

/-- Validity of the four-dimensional secant mixed-joint-range intersection cut on
$\mathrm{cl}(\mathrm{conv}(K_{\mathrm{MP}} \setminus \mathrm{int}(C_{\mathrm{MP}})))$
(`eq:mixed-intersection-cut`, Theorem `thm:mixed-joint-range-secant`). -/
theorem secantMixedJointRange_cut_valid {C_hat : Set (ℝ × ℝ)}
    {φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ : ℝ}
    (hConv : Convex ℝ C_hat) (hA2 : (-φ₁, -φ₂) ∈ interior C_hat)
    {y : ℝ × ℝ × ℝ × ℝ}
    (hy : y ∈ closedConvexHull ℝ
      (coneMP φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ \ interior (mixedCylinder C_hat))) :
    let η := mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ y
    let r := mixedRay a₁₃ a₁₄ a₂₃ a₂₄
    let y' : ℝ × ℝ × ℝ × ℝ := (-φ₁, -φ₂, 0, 0)
    1 ≤ ((rayStepLength (mixedCylinder C_hat) y' (r 0))⁻¹).toReal * η.1 +
        ((rayStepLength (mixedCylinder C_hat) y' (r 1))⁻¹).toReal * η.2.1 +
        ((rayStepLength (mixedCylinder C_hat) y' (r 2))⁻¹).toReal * η.2.2.1 +
        ((rayStepLength (mixedCylinder C_hat) y' (r 3))⁻¹).toReal * η.2.2.2 := by
  intro η r y'
  let α : Fin 4 → ℝ := fun j ↦ ((rayStepLength (mixedCylinder C_hat) y' (r j))⁻¹).toReal
  let L : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦
        α 0 * (z.1 + a₁₃ * z.2.2.1 + a₁₄ * z.2.2.2) +
        α 1 * (z.2.1 + a₂₃ * z.2.2.1 + a₂₄ * z.2.2.2) +
        α 2 * z.2.2.1 + α 3 * z.2.2.2
      map_add' := fun u v ↦ by simp; ring
      map_smul' := fun c u ↦ by simp; ring }
  let c₀ : ℝ := α 0 * φ₁ + α 1 * φ₂
  have hLcont : Continuous L := L.continuous_of_finiteDimensional
  have hHalfClosed : IsClosed {z : ℝ × ℝ × ℝ × ℝ | 1 ≤ L z + c₀} :=
    isClosed_le continuous_const (hLcont.add continuous_const)
  have hHalfConv : Convex ℝ {z : ℝ × ℝ × ℝ × ℝ | 1 ≤ L z + c₀} := by
    intro u hu v hv a b ha hb hab
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hc : c₀ = (a + b) * c₀ := by rw [hab, one_mul]
    nlinarith
  have hsub : coneMP φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ \ interior (mixedCylinder C_hat) ⊆
      {z : ℝ × ℝ × ℝ × ℝ | 1 ≤ L z + c₀} := by
    rintro z ⟨hzCone, hzNotInt⟩
    rw [mem_coneMP_iff] at hzCone
    let ηz : Fin 4 → ℝ
      | 0 => (mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ z).1
      | 1 => (mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ z).2.1
      | 2 => (mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ z).2.2.1
      | 3 => (mixedSlack φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ z).2.2.2
    have hηz : ∀ j, 0 ≤ ηz j := fun j ↦ by fin_cases j <;> simp [ηz, hzCone]
    have hdecomp : y' + ∑ j : Fin 4, ηz j • r j = z := by
      rw [Fin.sum_univ_four]
      dsimp [y', ηz, r]
      ext <;> simp [mixedSlack, mixedRay] <;> ring
    let hprojLin : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun w ↦ (w.1, w.2.1)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hCylConv : Convex ℝ (mixedCylinder C_hat) := hConv.linear_preimage hprojLin
    have hy'Int : y' ∈ interior (mixedCylinder C_hat) := by
      rw [interior_mixedCylinder]; exact hA2
    have hcut := ray_intersection_cut_abstract hCylConv hy'Int r ηz hηz (by rwa [hdecomp])
    rw [Fin.sum_univ_four] at hcut
    rw [Set.mem_ofPred_eq]
    dsimp [L, c₀, ηz, α, mixedSlack] at hcut ⊢
    linarith
  have hmem := closedConvexHull_min hsub hHalfConv hHalfClosed hy
  rw [Set.mem_ofPred_eq] at hmem
  dsimp [L, c₀, α, η, mixedSlack] at hmem ⊢
  linarith

/-- Pullback validity of the secant mixed-joint-range inequality on sparsely lifted feasible
points (`eq:mixed-lifted-intersection-cut`, Theorem `thm:mixed-joint-range-secant`). -/
theorem secantMixedJointRange_valid {n : ℕ} {E : Set (Fin n × Fin n)}
    {Θ₁ Θ₂ Θ₃ Θ₄ : Matrix.SymmFrobenius (Fin n)}
    (hΘ₁ : Θ₁ ∈ sparseSymmSubmodule E) (hΘ₂ : Θ₂ ∈ sparseSymmSubmodule E)
    (hΘ₃ : Θ₃ ∈ sparseSymmSubmodule E) (hΘ₄ : Θ₄ ∈ sparseSymmSubmodule E)
    (θ₁ θ₂ θ₃ θ₄ : EuclideanSpace ℝ (Fin n))
    {φ₁ φ₂ φ₃ φ₄ a₁₃ a₁₄ a₂₃ a₂₄ : ℝ}
    {C_hat S_MP : Set (ℝ × ℝ)}
    (hClosed : IsClosed C_hat) (hConv : Convex ℝ C_hat)
    (hA1 : S_MP = frontier C_hat ∨ S_MP = closure C_hatᶜ)
    (hA2 : (-φ₁, -φ₂) ∈ interior C_hat)
    (hSMP : ∀ x : EuclideanSpace ℝ (Fin n),
      (quadEval Θ₁ θ₁ x - a₁₃ * (φ₃ + quadEval Θ₃ θ₃ x) - a₁₄ * (φ₄ + quadEval Θ₄ θ₄ x),
       quadEval Θ₂ θ₂ x - a₂₃ * (φ₃ + quadEval Θ₃ θ₃ x) - a₂₄ * (φ₄ + quadEval Θ₄ θ₄ x)) ∈
        S_MP)
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hLift : IsSparseLifted E X x)
    (hBase₁ : 0 ≤ φ₁ + inner ℝ Θ₁ X + inner ℝ θ₁ x)
    (hBase₂ : 0 ≤ φ₂ + inner ℝ Θ₂ X + inner ℝ θ₂ x)
    (hSlack₃ : 0 ≤ φ₃ + inner ℝ Θ₃ X + inner ℝ θ₃ x)
    (hSlack₄ : 0 ≤ φ₄ + inner ℝ Θ₄ X + inner ℝ θ₄ x) :
    let r := mixedRay a₁₃ a₁₄ a₂₃ a₂₄
    let y' : ℝ × ℝ × ℝ × ℝ := (-φ₁, -φ₂, 0, 0)
    1 ≤ ((rayStepLength (mixedCylinder C_hat) y' (r 0))⁻¹).toReal *
          (inner ℝ Θ₁ X + inner ℝ θ₁ x + φ₁) +
        ((rayStepLength (mixedCylinder C_hat) y' (r 1))⁻¹).toReal *
          (inner ℝ Θ₂ X + inner ℝ θ₂ x + φ₂) +
        ((rayStepLength (mixedCylinder C_hat) y' (r 2))⁻¹).toReal *
          (φ₃ + inner ℝ Θ₃ X + inner ℝ θ₃ x) +
        ((rayStepLength (mixedCylinder C_hat) y' (r 3))⁻¹).toReal *
          (φ₄ + inner ℝ Θ₄ X + inner ℝ θ₄ x) := by
  intro r y'
  let y := affineMP Θ₁ Θ₂ Θ₃ Θ₄ θ₁ θ₂ θ₃ θ₄ φ₃ φ₄ a₁₃ a₁₄ a₂₃ a₂₄ (X, x)
  have hslack := mixedSlack_affineMP Θ₁ Θ₂ Θ₃ Θ₄ θ₁ θ₂ θ₃ θ₄ φ₁ φ₂ φ₃ φ₄ a₁₃ a₁₄ a₂₃ a₂₄ X x
  have hyCone : y ∈ coneMP φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ := by
    rw [mem_coneMP_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := congrArg Prod.fst hslack; simp only [mixedSlack_apply] at h1; linarith
    · have h2 := congrArg (fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.1) hslack
      simp only [mixedSlack_apply] at h2; linarith
    · simp [y, affineMP_apply, hSlack₃]
    · simp [y, affineMP_apply, hSlack₄]
  have hyCore : (y.1, y.2.1) ∈ S_MP := by
    have h1 := inner_eq_quadEval_of_isSparseLifted hΘ₁ θ₁ hLift
    have h2 := inner_eq_quadEval_of_isSparseLifted hΘ₂ θ₂ hLift
    have h3 := inner_eq_quadEval_of_isSparseLifted hΘ₃ θ₃ hLift
    have h4 := inner_eq_quadEval_of_isSparseLifted hΘ₄ θ₄ hLift
    have hxy : (y.1, y.2.1) =
        (quadEval Θ₁ θ₁ x - a₁₃ * (φ₃ + quadEval Θ₃ θ₃ x) - a₁₄ * (φ₄ + quadEval Θ₄ θ₄ x),
         quadEval Θ₂ θ₂ x - a₂₃ * (φ₃ + quadEval Θ₃ θ₃ x) - a₂₄ * (φ₄ + quadEval Θ₄ θ₄ x)) := by
      ext <;> simp only [y, affineMP_apply, ← h1, ← h2, ← h3, ← h4] <;> ring
    rw [hxy]; exact hSMP x
  obtain ⟨hFree, _⟩ := mixed_freeSet_and_apex hClosed hConv hA1 hA2
  rw [isSFree_def] at hFree
  have hyNotInt : y ∉ interior (mixedCylinder C_hat) := Set.disjoint_right.mp hFree.2.2 hyCore
  have hyHull : y ∈ closedConvexHull ℝ
      (coneMP φ₁ φ₂ a₁₃ a₁₄ a₂₃ a₂₄ \ interior (mixedCylinder C_hat)) :=
    subset_closedConvexHull ⟨hyCone, hyNotInt⟩
  have hcut := secantMixedJointRange_cut_valid hConv hA2 hyHull
  dsimp at hcut
  rw [hslack] at hcut
  exact hcut

/-- Generalized $(2 + m)$-dimensional secant mixed-joint-range intersection cut for any `m : ℕ`
additional nonnegative affine slacks (Remark `rem:mixed-generalization`). -/
theorem secantMixedJointRange_generalized_valid {n m : ℕ} {E : Set (Fin n × Fin n)}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {Θ_ext : Fin m → Matrix.SymmFrobenius (Fin n)}
    (hΘ₁ : Θ₁ ∈ sparseSymmSubmodule E) (hΘ₂ : Θ₂ ∈ sparseSymmSubmodule E)
    (hΘ_ext : ∀ k : Fin m, Θ_ext k ∈ sparseSymmSubmodule E)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (θ_ext : Fin m → EuclideanSpace ℝ (Fin n))
    {φ₁ φ₂ : ℝ} {φ_ext a₁ a₂ : Fin m → ℝ}
    {C_hat S_MP : Set (ℝ × ℝ)}
    (hClosed : IsClosed C_hat) (hConv : Convex ℝ C_hat)
    (hA1 : S_MP = frontier C_hat ∨ S_MP = closure C_hatᶜ)
    (hA2 : (-φ₁, -φ₂) ∈ interior C_hat)
    (hSMP : ∀ x : EuclideanSpace ℝ (Fin n),
      (quadEval Θ₁ θ₁ x - ∑ k : Fin m, a₁ k * (φ_ext k + quadEval (Θ_ext k) (θ_ext k) x),
       quadEval Θ₂ θ₂ x - ∑ k : Fin m, a₂ k * (φ_ext k + quadEval (Θ_ext k) (θ_ext k) x)) ∈
        S_MP)
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hLift : IsSparseLifted E X x)
    (hBase₁ : 0 ≤ φ₁ + inner ℝ Θ₁ X + inner ℝ θ₁ x)
    (hBase₂ : 0 ≤ φ₂ + inner ℝ Θ₂ X + inner ℝ θ₂ x)
    (hSlack : ∀ k : Fin m, 0 ≤ φ_ext k + inner ℝ (Θ_ext k) X + inner ℝ (θ_ext k) x) :
    let cyl : Set ((ℝ × ℝ) × (Fin m → ℝ)) := {z | z.1 ∈ C_hat}
    let y' : (ℝ × ℝ) × (Fin m → ℝ) := ((-φ₁, -φ₂), 0)
    let r : Fin (2 + m) → (ℝ × ℝ) × (Fin m → ℝ) :=
      Fin.addCases (fun i : Fin 2 ↦ if i = 0 then ((1, 0), 0) else ((0, 1), 0))
        (fun k : Fin m ↦ ((-a₁ k, -a₂ k), Pi.single k 1))
    1 ≤ ((rayStepLength cyl y' (r (Fin.castAdd m 0)))⁻¹).toReal *
          (inner ℝ Θ₁ X + inner ℝ θ₁ x + φ₁) +
        ((rayStepLength cyl y' (r (Fin.castAdd m 1)))⁻¹).toReal *
          (inner ℝ Θ₂ X + inner ℝ θ₂ x + φ₂) +
        ∑ k : Fin m, ((rayStepLength cyl y' (r (Fin.natAdd 2 k)))⁻¹).toReal *
          (φ_ext k + inner ℝ (Θ_ext k) X + inner ℝ (θ_ext k) x) := by
  intro cyl y' r
  let proj : ((ℝ × ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ℝ × ℝ := LinearMap.fst ℝ (ℝ × ℝ) (Fin m → ℝ)
  have hCylClosed : IsClosed cyl := hClosed.preimage continuous_fst
  have hCylConv : Convex ℝ cyl := hConv.linear_preimage proj
  have hy'Int : y' ∈ interior cyl := by
    rw [mem_interior_iff_mem_nhds]
    exact continuous_fst.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hA2)
  let s : Fin m → ℝ := fun k ↦ φ_ext k + inner ℝ (Θ_ext k) X + inner ℝ (θ_ext k) x
  let y : (ℝ × ℝ) × (Fin m → ℝ) :=
    ((inner ℝ Θ₁ X + inner ℝ θ₁ x - ∑ k : Fin m, a₁ k * s k,
      inner ℝ Θ₂ X + inner ℝ θ₂ x - ∑ k : Fin m, a₂ k * s k), s)
  let η : Fin (2 + m) → ℝ :=
    Fin.addCases (fun i : Fin 2 ↦ if i = 0 then inner ℝ Θ₁ X + inner ℝ θ₁ x + φ₁
      else inner ℝ Θ₂ X + inner ℝ θ₂ x + φ₂) s
  have hη : ∀ j : Fin (2 + m), 0 ≤ η j := by
    intro j
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · fin_cases i <;> simp [η] <;> linarith
    · simp [η, s, hSlack k]
  have hdecomp : y' + ∑ j : Fin (2 + m), η j • r j = y := by
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Fin.addCases_left, ↓reduceIte,
        one_ne_zero, mul_one, mul_zero, add_zero, y', η, r, y]
      have hsum1 : (∑ x : Fin m, η (Fin.natAdd 2 x) • r (Fin.natAdd 2 x)).1.1 =
          -(∑ k : Fin m, a₁ k * s k) := by
        simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, η, r, Fin.addCases_right,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum1]; ring
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
        Fin.addCases_left, ↓reduceIte, one_ne_zero, mul_one, mul_zero, zero_add, y', η, r, y]
      have hsum2 : (∑ x : Fin m, η (Fin.natAdd 2 x) • r (Fin.natAdd 2 x)).1.2 =
          -(∑ k : Fin m, a₂ k * s k) := by
        simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, η, r,
          Fin.addCases_right, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum2]; ring
    · rename_i k
      simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply,
        Fin.addCases_left, ↓reduceIte, Pi.zero_apply, zero_add,
        Finset.sum_apply, Fin.addCases_right, y', η, r, y]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hdisj2 : Disjoint (interior C_hat) S_MP := by
    rcases hA1 with rfl | rfl
    · exact Set.disjoint_left.mpr fun z hzInt hzFr ↦ hzFr.2 hzInt
    · rw [closure_compl]; exact disjoint_compl_right
  have hyCore : y.1 ∈ S_MP := by
    have h1 := inner_eq_quadEval_of_isSparseLifted hΘ₁ θ₁ hLift
    have h2 := inner_eq_quadEval_of_isSparseLifted hΘ₂ θ₂ hLift
    have hsk : ∀ k : Fin m, s k = φ_ext k + quadEval (Θ_ext k) (θ_ext k) x := fun k ↦ by
      have hk := inner_eq_quadEval_of_isSparseLifted (hΘ_ext k) (θ_ext k) hLift
      dsimp [s]; linarith
    have hy1eq : y.1 =
        (quadEval Θ₁ θ₁ x - ∑ k : Fin m, a₁ k * (φ_ext k + quadEval (Θ_ext k) (θ_ext k) x),
         quadEval Θ₂ θ₂ x - ∑ k : Fin m, a₂ k * (φ_ext k + quadEval (Θ_ext k) (θ_ext k) x)) := by
      ext <;> simp only [y, h1, h2, hsk]
    rw [hy1eq]; exact hSMP x
  have hFreeCyl : IsSFree cyl {z : (ℝ × ℝ) × (Fin m → ℝ) | z.1 ∈ S_MP} := by
    rw [isSFree_def]
    refine ⟨hCylClosed, hCylConv, Set.disjoint_left.mpr fun z hzInt hzS ↦ ?_⟩
    have hz1Int : z.1 ∈ interior C_hat := by
      rw [mem_interior_iff_mem_nhds] at hzInt ⊢
      let lift : ℝ × ℝ → (ℝ × ℝ) × (Fin m → ℝ) := fun w ↦ (w, z.2)
      have hcont : Continuous lift := continuous_id.prodMk continuous_const
      have hpre : lift ⁻¹' cyl = C_hat := by ext w; simp [lift, cyl]
      rw [← hpre]
      exact hcont.continuousAt.preimage_mem_nhds hzInt
    exact Set.disjoint_left.mp hdisj2 hz1Int hzS
  rw [isSFree_def] at hFreeCyl
  have hyNotInt : y ∉ interior cyl := Set.disjoint_right.mp hFreeCyl.2.2 hyCore
  have hcut := ray_intersection_cut_abstract hCylConv hy'Int r η hη (by rwa [hdecomp])
  rw [Fin.sum_univ_add, Fin.sum_univ_two] at hcut
  dsimp [η, s] at hcut
  simp only [Fin.addCases_left, ↓reduceIte, one_ne_zero, Fin.addCases_right] at hcut
  linarith

end

end

end Papers.arxiv_2608_03318
