module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Ali Darijani, Jürgen
   Beyerer, Steffen Staab, "Compositional Boundaries for Density Fusion", arXiv:2606.05871 (v2),
   https://arxiv.org/abs/2606.05871, DOI: https://doi.org/10.1007/978-3-032-43514-9_9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2606_05871.SegmentBalance
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Algebraic Characterization of Weighted Linear Pooling and Effective Weights

Formalization of Section 3 (`sec:algebra`) and the corresponding extended proofs in Appendix
`app:proofs` of *Compositional Boundaries for Density Fusion*: the continuous multiplicative
cocycle representation on $\mathbb{R}_{>0}^2$, Cauchy's functional equation on
$\mathbb{R}_{>0}$, the algebraic uniqueness theorem forcing $\alpha(w_a, w_b) = w_b / (w_a +
w_b)$ under additive output weights, and the commutative monoid structure of transformed-weight
pooling rules $\oplus_g$.

## Main declarations

- `lem_cocycle_representation_exists`, `lem_cocycle_representation_unique`: existence and
  uniqueness up to a positive constant factor of a continuous positive representation $m(a, b) =
  F(a) / F(a + b)$ for continuous $(0, 1)$-valued multiplicative cocycles
  (`lem:cocycle-representation`).
- `cauchy_pos_continuous_linear`: every continuous positive additive function $F : (0, \infty)
  \to (0, \infty)$ satisfies $F(x) = c x$ for some $c > 0$.
- `weightOnlyOp`, `thm_converse_of_witness`, `thm_converse`: algebraic characterization proving
  that commutativity and associativity of a continuous weight-only segment rule with additive
  output weights force $\alpha(w_a, w_b) = w_b / (w_a + w_b)$ (`thm:converse`).
- `transformedPoolRep`, `transformedPoolRep_op`, `transformedPoolOp_comm`,
  `transformedPoolOp_assoc`, `commMonoid_transformedPoolOp`, `prop_effective_weight_tree_eval`:
  additive representation $\eta_g$, commutative monoid $(\widehat{\mathcal{P}}, \oplus_g,
  \mathbf{e})$, and tree-independent evaluation for transformed weights (`prop:effective-weight`).

## Source correspondence

- `main.tex`, Section 3 (`sec:algebra`): Lemma 1, Theorem 3.1 (Equation (10)), Proposition 2
  (Equations (11) and (12)).
- `main.tex`, Appendix A: Extended proofs of Lemma 1, Theorem 3.1, and Proposition 2.
-/

public section

namespace Papers.arxiv_2606_05871

section CocycleAndCauchy

private theorem continuousAt_of_tendsto_Iio_Ioi {f : ℝ → ℝ} {x₀ : ℝ}
    (hleft : Filter.Tendsto f (nhdsWithin x₀ (Set.Iio x₀)) (nhds (f x₀)))
    (hright : Filter.Tendsto f (nhdsWithin x₀ (Set.Ioi x₀)) (nhds (f x₀))) :
    ContinuousAt f x₀ := by
  rw [ContinuousAt, ← nhdsWithin_univ]
  have huniv : (Set.univ : Set ℝ) = Set.Iio x₀ ∪ ({x₀} ∪ Set.Ioi x₀) := by
    ext y
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
      true_iff]
    rcases lt_trichotomy y x₀ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rw [huniv, nhdsWithin_union, nhdsWithin_union, nhdsWithin_singleton]
  exact hleft.sup ((tendsto_pure_nhds f x₀).sup hright)

private theorem tendsto_add_cocycle_right_zero {h : ℝ × ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hh_add : ∀ a > 0, ∀ b > 0, ∀ c > 0, h (a, b) + h (a + b, c) = h (a, b + c))
    {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun b ↦ h (a, b)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hcont_a1 : ContinuousAt h (a, 1) :=
    hh_cont.continuousAt (hopen.mem_nhds ⟨ha, zero_lt_one⟩)
  have ht1 : Filter.Tendsto (fun b : ℝ ↦ h (a, b + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (h (a, 1))) := by
    have hmap : Filter.Tendsto (fun b : ℝ ↦ (a, b + 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (a, 1)) := by
      have : Filter.Tendsto (fun b : ℝ ↦ (a, b + 1)) (nhds 0) (nhds (a, 0 + 1)) :=
        continuous_const.prodMk (continuous_id.add continuous_const) |>.continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hcont_a1.tendsto.comp hmap
  have ht2 : Filter.Tendsto (fun b : ℝ ↦ h (a + b, 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (h (a, 1))) := by
    have hmap : Filter.Tendsto (fun b : ℝ ↦ (a + b, (1 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (a, (1 : ℝ))) := by
      have : Filter.Tendsto (fun b : ℝ ↦ (a + b, (1 : ℝ))) (nhds 0) (nhds (a + 0, (1 : ℝ))) :=
        (continuous_const.add continuous_id).prodMk continuous_const |>.continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hcont_a1.tendsto.comp hmap
  have heq : (fun b : ℝ ↦ h (a, b)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun b : ℝ ↦ h (a, b + 1) - h (a + b, 1)) := by
    filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    have hcoc := hh_add a ha b hb 1 zero_lt_one
    linarith
  have hsub : Filter.Tendsto (fun b : ℝ ↦ h (a, b + 1) - h (a + b, 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (h (a, 1) - h (a, 1))) :=
    ht1.sub ht2
  rw [sub_self] at hsub
  exact hsub.congr' heq.symm

private theorem add_cocycle_potential {h : ℝ × ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hh_add : ∀ a > 0, ∀ b > 0, ∀ c > 0, h (a, b) + h (a + b, c) = h (a, b + c)) :
    ∃ H : ℝ → ℝ, ContinuousOn H (Set.Ioi 0) ∧
      ∀ a > 0, ∀ b > 0, h (a, b) = H (a + b) - H a := by
  let H : ℝ → ℝ := fun x ↦
    if 1 < x then h (1, x - 1) else if x < 1 then -h (x, 1 - x) else 0
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hH_gt : ∀ x > 1, ContinuousAt H x := by
    intro x hx
    have hmem : Set.Ioi (1 : ℝ) ∈ nhds x := isOpen_Ioi.mem_nhds hx
    have hcont_sub : ContinuousOn (fun y : ℝ ↦ h (1, y - 1)) (Set.Ioi 1) := by
      refine hh_cont.comp
        (continuous_const.prodMk (continuous_id.sub continuous_const)).continuousOn ?_
      intro y (hy : 1 < y)
      exact ⟨zero_lt_one, sub_pos.mpr hy⟩
    refine (hcont_sub.continuousAt hmem).congr ?_
    filter_upwards [hmem] with y (hy : 1 < y)
    simp [H, hy]
  have hH_lt : ∀ x, 0 < x → x < 1 → ContinuousAt H x := by
    intro x hx0 hx1
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩
    have hcont_sub : ContinuousOn (fun y : ℝ ↦ -h (y, 1 - y)) (Set.Ioo 0 1) := by
      refine ContinuousOn.neg (hh_cont.comp
        (continuous_id.prodMk (continuous_const.sub continuous_id)).continuousOn ?_)
      intro y ⟨hy0, hy1⟩
      exact ⟨hy0, sub_pos.mpr hy1⟩
    refine (hcont_sub.continuousAt hmem).congr ?_
    filter_upwards [hmem] with y ⟨_, hy1⟩
    simp [H, not_lt.mpr hy1.le, hy1]
  have hH_one : ContinuousAt H 1 := by
    have hright : Filter.Tendsto H (nhdsWithin 1 (Set.Ioi 1)) (nhds (H 1)) := by
      have h1 : H 1 = 0 := by simp [H]
      rw [h1]
      have hmap : Filter.Tendsto (fun y : ℝ ↦ y - 1) (nhdsWithin 1 (Set.Ioi 1))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : Filter.Tendsto (fun y : ℝ ↦ y - 1) (nhds 1) (nhds (1 - 1)) :=
            (continuous_id.sub continuous_const).continuousAt
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
          exact sub_pos.mpr hy
      have heq : H =ᶠ[nhdsWithin 1 (Set.Ioi 1)] (fun y : ℝ ↦ h (1, y - 1)) := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
        simp [H, hy]
      exact ((tendsto_add_cocycle_right_zero hh_cont hh_add zero_lt_one).comp hmap).congr' heq.symm
    have hleft : Filter.Tendsto H (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (H 1)) := by
      have h1 : H 1 = 0 := by simp [H]
      rw [h1]
      have hcont_11 : ContinuousAt h (1, 1) :=
        hh_cont.continuousAt (hopen.mem_nhds ⟨zero_lt_one, zero_lt_one⟩)
      have hmap : Filter.Tendsto (fun y : ℝ ↦ (y, 2 - y))
          (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (1, 1)) := by
        have : Filter.Tendsto (fun y : ℝ ↦ (y, 2 - y)) (nhds 1) (nhds (1, 2 - 1)) :=
          (continuous_id.prodMk (continuous_const.sub continuous_id)).continuousAt
        norm_num at this
        exact this.mono_left nhdsWithin_le_nhds
      have hsub : Filter.Tendsto (fun y : ℝ ↦ -(h (y, 2 - y) - h (1, 1)))
          (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (-(h (1, 1) - h (1, 1)))) :=
        ((hcont_11.tendsto.comp hmap).sub tendsto_const_nhds).neg
      rw [sub_self, neg_zero] at hsub
      have heq : H =ᶠ[nhdsWithin 1 (Set.Ioo 0 1)] (fun y : ℝ ↦ -(h (y, 2 - y) - h (1, 1))) := by
        filter_upwards [self_mem_nhdsWithin] with y ⟨hy0, hy1⟩
        have hcoc := hh_add y hy0 (1 - y) (sub_pos.mpr hy1) 1 zero_lt_one
        have h1 : y + (1 - y) = 1 := by ring
        have h2 : (1 - y) + 1 = 2 - y := by ring
        rw [h1, h2] at hcoc
        simp only [H, not_lt.mpr hy1.le, hy1, ↓reduceIte]
        linarith
      exact hsub.congr' heq.symm
    have hleft_iio : Filter.Tendsto H (nhdsWithin 1 (Set.Iio 1)) (nhds (H 1)) := by
      have heq_nhds : nhdsWithin (1 : ℝ) (Set.Ioo 0 1) = nhdsWithin 1 (Set.Iio 1) := by
        rw [← Set.Ioi_inter_Iio, Set.inter_comm,
          nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))]
      rwa [← heq_nhds]
    exact continuousAt_of_tendsto_Iio_Ioi hleft_iio hright
  refine ⟨H, ?_, ?_⟩
  · intro x (hx : 0 < x)
    rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · exact (hH_lt x hx hx1).continuousWithinAt
    · exact hH_one.continuousWithinAt
    · exact (hH_gt x hx1).continuousWithinAt
  · intro a ha b hb
    have hab : 0 < a + b := add_pos ha hb
    rcases lt_trichotomy a 1 with ha1 | rfl | ha1
    · rcases lt_trichotomy (a + b) 1 with hab1 | hab1 | hab1
      · have hcoc := hh_add a ha b hb (1 - (a + b)) (sub_pos.mpr hab1)
        have hsum2 : b + (1 - (a + b)) = 1 - a := by ring
        rw [hsum2] at hcoc
        simp only [H, not_lt.mpr ha1.le, ha1, not_lt.mpr hab1.le, hab1, ↓reduceIte]
        linarith
      · have hb_eq : b = 1 - a := by linarith
        rw [hab1]
        simp [H, not_lt.mpr ha1.le, ha1, hb_eq]
      · have hcoc := hh_add a ha (1 - a) (sub_pos.mpr ha1) (a + b - 1) (sub_pos.mpr hab1)
        have hsum1 : a + (1 - a) = 1 := by ring
        have hsum2 : 1 - a + (a + b - 1) = b := by ring
        rw [hsum1, hsum2] at hcoc
        simp only [H, not_lt.mpr ha1.le, ha1, hab1, ↓reduceIte]
        linarith
    · have h1b : 1 < 1 + b := by linarith
      simp only [H, lt_irrefl, ↓reduceIte, h1b, add_sub_cancel_left, sub_zero]
    · have hab1 : 1 < a + b := by linarith
      have hcoc := hh_add 1 zero_lt_one (a - 1) (sub_pos.mpr ha1) b hb
      have hsum1 : 1 + (a - 1) = a := by ring
      have hsum2 : a - 1 + b = a + b - 1 := by ring
      rw [hsum1, hsum2] at hcoc
      simp only [H, ha1, hab1, ↓reduceIte]
      linarith

/-- Existence of a positive continuous cocycle representation (`lem:cocycle-representation`):
any continuous function $m : (0, \infty)^2 \to (0, 1)$ satisfying $m(a, b) m(a + b, c) =
m(a, b + c)$ has the form $m(a, b) = F(a) / F(a + b)$ for some continuous $F : (0, \infty) \to
(0, \infty)$. -/
theorem lem_cocycle_representation_exists {m : ℝ × ℝ → ℝ}
    (hm_cont : ContinuousOn m (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hm_mem : ∀ a > 0, ∀ b > 0, 0 < m (a, b) ∧ m (a, b) < 1)
    (hm_cocycle : ∀ a > 0, ∀ b > 0, ∀ c > 0, m (a, b) * m (a + b, c) = m (a, b + c)) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Ioi 0) ∧ (∀ x > 0, 0 < F x) ∧
      ∀ a > 0, ∀ b > 0, m (a, b) = F a / F (a + b) := by
  let h : ℝ × ℝ → ℝ := fun p ↦ -Real.log (m p)
  have hh_cont : ContinuousOn h (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.neg (hm_cont.log ?_)
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact (hm_mem a ha b hb).1.ne'
  have hh_add : ∀ a > 0, ∀ b > 0, ∀ c > 0, h (a, b) + h (a + b, c) = h (a, b + c) := by
    intro a ha b hb c hc
    have h1 : 0 < m (a, b) := (hm_mem a ha b hb).1
    have h2 : 0 < m (a + b, c) := (hm_mem (a + b) (add_pos ha hb) c hc).1
    have hcoc := congrArg Real.log (hm_cocycle a ha b hb c hc)
    rw [Real.log_mul h1.ne' h2.ne'] at hcoc
    simp only [h]
    linarith
  rcases add_cocycle_potential hh_cont hh_add with ⟨H, hH_cont, hH_rep⟩
  refine ⟨fun x ↦ Real.exp (H x), Real.continuous_exp.comp_continuousOn hH_cont,
    fun x _ ↦ Real.exp_pos _, ?_⟩
  intro a ha b hb
  have h1 : 0 < m (a, b) := (hm_mem a ha b hb).1
  rw [← Real.exp_sub, ← neg_sub, ← hH_rep a ha b hb]
  simp only [h, neg_neg, Real.exp_log h1]

/-- Uniqueness up to a positive constant factor in `lem:cocycle-representation`. -/
theorem lem_cocycle_representation_unique {m : ℝ × ℝ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (hF₁_pos : ∀ x > 0, 0 < F₁ x) (hF₂_pos : ∀ x > 0, 0 < F₂ x)
    (hrep : ∀ a > 0, ∀ b > 0, m (a, b) = F₁ a / F₁ (a + b) ∧ m (a, b) = F₂ a / F₂ (a + b)) :
    ∃ c > 0, ∀ x > 0, F₂ x = c * F₁ x := by
  refine ⟨F₂ 1 / F₁ 1, div_pos (hF₂_pos 1 zero_lt_one) (hF₁_pos 1 zero_lt_one), ?_⟩
  have hratio : ∀ a > 0, ∀ b > 0, F₂ a / F₁ a = F₂ (a + b) / F₁ (a + b) := by
    intro a ha b hb
    rcases hrep a ha b hb with ⟨h1, h2⟩
    have hEq : F₁ a / F₁ (a + b) = F₂ a / F₂ (a + b) := h1.symm.trans h2
    have hF₁a : F₁ a ≠ 0 := (hF₁_pos a ha).ne'
    have hF₁ab : F₁ (a + b) ≠ 0 := (hF₁_pos (a + b) (add_pos ha hb)).ne'
    have hF₂ab : F₂ (a + b) ≠ 0 := (hF₂_pos (a + b) (add_pos ha hb)).ne'
    rw [div_eq_div_iff hF₁a hF₁ab]
    rw [div_eq_div_iff hF₁ab hF₂ab] at hEq
    linarith
  intro x hx
  have hF₁x : F₁ x ≠ 0 := (hF₁_pos x hx).ne'
  rw [← div_eq_iff hF₁x]
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have h := hratio x hx (1 - x) (sub_pos.mpr hx1)
    have hsum : x + (1 - x) = 1 := by ring
    rwa [hsum] at h
  · rfl
  · have h := hratio 1 zero_lt_one (x - 1) (sub_pos.mpr hx1)
    have hsum : 1 + (x - 1) = x := by ring
    rw [hsum] at h
    exact h.symm

/-- Cauchy's functional equation on $(0, \infty)$: any continuous positive additive function
$F : (0, \infty) \to (0, \infty)$ has the linear form $F(x) = c x$ with $c > 0$. -/
theorem cauchy_pos_continuous_linear {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hF_pos : ∀ x > 0, 0 < F x)
    (hF_add : ∀ a > 0, ∀ b > 0, F (a + b) = F a + F b) :
    ∃ c > 0, ∀ x > 0, F x = c * x := by
  have hF_zero : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont_1 : ContinuousAt F 1 := hF_cont.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    have ht1 : Filter.Tendsto (fun x : ℝ ↦ F (x + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 1)) := by
      have hmap : Filter.Tendsto (fun x : ℝ ↦ x + 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have : Filter.Tendsto (fun x : ℝ ↦ x + (1 : ℝ)) (nhds 0) (nhds (0 + 1)) :=
          (continuous_id.add continuous_const).continuousAt
        simpa using this.mono_left nhdsWithin_le_nhds
      exact hcont_1.tendsto.comp hmap
    have heq : F =ᶠ[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ ↦ F (x + 1) - F 1) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have h := hF_add x hx 1 zero_lt_one
      linarith
    have hsub := ht1.sub (tendsto_const_nhds (x := F 1))
    rw [sub_self] at hsub
    exact hsub.congr' heq.symm
  let G : ℝ → ℝ := fun x ↦ if 0 < x then F x else if x < 0 then -F (-x) else 0
  have hG_neg : ∀ x : ℝ, G (-x) = -G x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnx : 0 < -x := neg_pos.mpr hx
      simp [G, hx, hnx, not_lt.mpr hx.le]
    · simp [G]
    · have hnx : -x < 0 := neg_lt_zero.mpr hx
      simp [G, hx, hnx, not_lt.mpr hnx.le]
  have hG_add : ∀ x y : ℝ, G (x + y) = G x + G y := by
    intro x y
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rcases lt_trichotomy y 0 with hy | rfl | hy
      · have hxy : x + y < 0 := add_neg hx hy
        have hnx : 0 < -x := neg_pos.mpr hx
        have hny : 0 < -y := neg_pos.mpr hy
        have hnxy : -(x + y) = -x + -y := by ring
        simp only [G, hxy, hx, hy, not_lt.mpr hxy.le, not_lt.mpr hx.le, not_lt.mpr hy.le,
          ↓reduceIte, hnxy, hF_add (-x) hnx (-y) hny]
        ring
      · simp [G]
      · rcases lt_trichotomy (x + y) 0 with hxy | hxy | hxy
        · have hny : 0 < -x := neg_pos.mpr hx
          have hnxy : 0 < -(x + y) := neg_pos.mpr hxy
          have hdecomp : -x = -(x + y) + y := by ring
          have h := hF_add (-(x + y)) hnxy y hy
          rw [← hdecomp] at h
          simp only [G, hxy, hx, hy, not_lt.mpr hxy.le, not_lt.mpr hx.le, ↓reduceIte]
          linarith
        · have hy_eq : y = -x := by linarith
          rw [hxy, hy_eq, hG_neg]
          simp [G]
        · have hnx : 0 < -x := neg_pos.mpr hx
          have hdecomp : y = (x + y) + -x := by ring
          have h := hF_add (x + y) hxy (-x) hnx
          rw [← hdecomp] at h
          simp only [G, hxy, hx, hy, not_lt.mpr hx.le, ↓reduceIte]
          linarith
    · simp [G]
    · rcases lt_trichotomy y 0 with hy | rfl | hy
      · rcases lt_trichotomy (x + y) 0 with hxy | hxy | hxy
        · have hny : 0 < -y := neg_pos.mpr hy
          have hnxy : 0 < -(x + y) := neg_pos.mpr hxy
          have hdecomp : -y = -(x + y) + x := by ring
          have h := hF_add (-(x + y)) hnxy x hx
          rw [← hdecomp] at h
          simp only [G, hxy, hx, hy, not_lt.mpr hxy.le, not_lt.mpr hy.le, ↓reduceIte]
          linarith
        · have hy_eq : y = -x := by linarith
          rw [hxy, hy_eq, hG_neg]
          simp [G]
        · have hny : 0 < -y := neg_pos.mpr hy
          have hdecomp : x = (x + y) + -y := by ring
          have h := hF_add (x + y) hxy (-y) hny
          rw [← hdecomp] at h
          simp only [G, hxy, hx, hy, not_lt.mpr hy.le, ↓reduceIte]
          linarith
      · simp [G]
      · have hxy : 0 < x + y := add_pos hx hy
        simp only [G, hxy, hx, hy, ↓reduceIte, hF_add x hx y hy]
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hmem : Set.Iio (0 : ℝ) ∈ nhds x := isOpen_Iio.mem_nhds hx
      have hcont_neg : ContinuousOn (fun y : ℝ ↦ -F (-y)) (Set.Iio 0) := by
        refine ContinuousOn.neg (hF_cont.comp continuous_neg.continuousOn ?_)
        intro y (hy : y < 0)
        exact neg_pos.mpr hy
      refine (hcont_neg.continuousAt hmem).congr ?_
      filter_upwards [hmem] with y (hy : y < 0)
      simp [G, hy, not_lt.mpr hy.le]
    · have hright : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 0)) := by
        have h0 : G 0 = 0 := by simp [G]
        rw [h0]
        refine hF_zero.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        simp [G, hy]
      have hleft : Filter.Tendsto G (nhdsWithin 0 (Set.Iio 0)) (nhds (G 0)) := by
        have h0 : G 0 = 0 := by simp [G]
        have hmap : Filter.Tendsto (fun y : ℝ ↦ -y) (nhdsWithin 0 (Set.Iio 0))
            (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have : Filter.Tendsto (fun y : ℝ ↦ -y) (nhds 0) (nhds (-0)) :=
              continuous_neg.continuousAt
            simpa using this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
            exact neg_pos.mpr hy
        have hneg0 : Filter.Tendsto (fun y : ℝ ↦ -G (-y))
            (nhdsWithin 0 (Set.Iio 0)) (nhds (-G 0)) :=
          (hright.comp hmap).neg
        rw [h0, neg_zero] at hneg0
        rw [h0]
        refine hneg0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y _
        rw [hG_neg y, neg_neg]
      exact continuousAt_of_tendsto_Iio_Ioi hleft hright
    · have hmem : Set.Ioi (0 : ℝ) ∈ nhds x := isOpen_Ioi.mem_nhds hx
      refine (hF_cont.continuousAt hmem).congr ?_
      filter_upwards [hmem] with y (hy : 0 < y)
      simp [G, hy]
  let φ : ℝ →+ ℝ :=
    { toFun := G
      map_zero' := by simp [G]
      map_add' := hG_add }
  let L : ℝ →L[ℝ] ℝ := φ.toRealLinearMap hG_cont
  refine ⟨L 1, ?_, ?_⟩
  · have hL1 : L 1 = F 1 := by simp [L, φ, G, zero_lt_one]
    rw [hL1]
    exact hF_pos 1 zero_lt_one
  · intro x hx
    have hLx : L x = F x := by simp [L, φ, G, hx]
    have hlin : L x = L 1 * x := by
      calc
        L x = L (x • (1 : ℝ)) := by simp
        _ = x • L 1 := L.map_smul x 1
        _ = L 1 * x := by rw [smul_eq_mul, mul_comm]
    linarith

end CocycleAndCauchy

section ConverseTheorem

/-- Segment-valued binary fusion rule with additive output weights and weight-only mixing
coefficient $\alpha(w_a, w_b)$ (`thm:converse`, Eq. `(eq:general-rule)`). -/
def weightOnlyOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ × ℝ → ℝ) (wa wb : ℝ) (pa pb : E) : ℝ × E :=
  (wa + wb, segment pa pb (α (wa, wb)))

/-- Definitional expansion of `weightOnlyOp`. -/
theorem weightOnlyOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ × ℝ → ℝ) (wa wb : ℝ) (pa pb : E) :
    weightOnlyOp α wa wb pa pb = (wa + wb, segment pa pb (α (wa, wb))) := by
  simp [weightOnlyOp]

/-- Evaluation of `weightOnlyOp`. -/
@[simp]
theorem weightOnlyOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ × ℝ → ℝ) (wa wb : ℝ) (pa pb : E) :
    weightOnlyOp α wa wb pa pb = (wa + wb, segment pa pb (α (wa, wb))) := by
  simp [weightOnlyOp]

/-- Single-space witness version of `thm:converse`: if `weightOnlyOp α` is commutative and
associative on `(0, ∞) × P` for a single real vector space `E`, convex `P : Set E`, and three
affinely independent points in `P`, then $\alpha(a, b) = b / (a + b)$ for all $a, b > 0$. -/
theorem thm_converse_of_witness {α : ℝ × ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hα_mem : ∀ a > 0, ∀ b > 0, α (a, b) ∈ Set.Ioo (0 : ℝ) 1)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E}
    {p : Fin 3 → E} (hp_mem : ∀ i, p i ∈ P) (hp_ind : AffineIndependent ℝ p)
    (hcomm : ∀ a > 0, ∀ b > 0, ∀ x ∈ P, ∀ y ∈ P,
      weightOnlyOp α a b x y = weightOnlyOp α b a y x)
    (hassoc : ∀ a > 0, ∀ b > 0, ∀ c > 0, ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
      let ab := weightOnlyOp α a b x y
      let bc := weightOnlyOp α b c y z
      weightOnlyOp α ab.1 c ab.2 z = weightOnlyOp α a bc.1 x bc.2) :
    ∀ a > 0, ∀ b > 0, α (a, b) = b / (a + b) := by
  let m : ℝ × ℝ → ℝ := fun q ↦ 1 - α q
  have hm_cont : ContinuousOn m (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    continuousOn_const.sub hα_cont
  have hm_mem : ∀ a > 0, ∀ b > 0, 0 < m (a, b) ∧ m (a, b) < 1 := by
    intro a ha b hb
    rcases hα_mem a ha b hb with ⟨h0, h1⟩
    exact ⟨sub_pos.mpr h1, by linarith⟩
  have hm_cocycle : ∀ a > 0, ∀ b > 0, ∀ c > 0, m (a, b) * m (a + b, c) = m (a, b + c) := by
    intro a ha b hb c hc
    have hass := hassoc a ha b hb c hc (p 0) (hp_mem 0) (p 1) (hp_mem 1) (p 2) (hp_mem 2)
    have hsnd := congrArg Prod.snd hass
    simp only [weightOnlyOp_apply, segment_def] at hsnd
    let w : Fin 3 → ℝ
      | 0 => m (a, b) * m (a + b, c) - m (a, b + c)
      | 1 => α (a, b) * m (a + b, c) - α (a, b + c) * m (b, c)
      | 2 => α (a + b, c) - α (a, b + c) * α (b, c)
    have hw_sum : ∑ i : Fin 3, w i = 0 := by
      simp only [Fin.sum_univ_three, w, m]
      ring
    have hw_vec : ∑ i : Fin 3, w i • p i = 0 := by
      simp only [Fin.sum_univ_three, w, m]
      have hcomb :
          (1 - α (a + b, c)) • ((1 - α (a, b)) • p 0 + α (a, b) • p 1) + α (a + b, c) • p 2 -
          ((1 - α (a, b + c)) • p 0 +
            α (a, b + c) • ((1 - α (b, c)) • p 1 + α (b, c) • p 2)) = 0 :=
        sub_eq_zero.mpr hsnd
      rw [← hcomb]
      module
    have hw0 : w 0 = 0 := hp_ind.eq_zero_of_sum_eq_zero hw_sum hw_vec 0 (Finset.mem_univ 0)
    simp only [w] at hw0
    exact sub_eq_zero.mp hw0
  have hm_symm : ∀ a > 0, ∀ b > 0, m (a, b) + m (b, a) = 1 := by
    intro a ha b hb
    have hc := hcomm a ha b hb (p 0) (hp_mem 0) (p 1) (hp_mem 1)
    have hsnd := congrArg Prod.snd hc
    simp only [weightOnlyOp_apply, segment_def] at hsnd
    have hdiff : (m (a, b) - α (b, a)) • (p 0 - p 1) = 0 := by
      have h0 : (1 - α (a, b)) • p 0 + α (a, b) • p 1 -
          ((1 - α (b, a)) • p 1 + α (b, a) • p 0) = 0 := sub_eq_zero.mpr hsnd
      rw [← h0]
      simp only [m]
      module
    have hp01 : p 0 - p 1 ≠ 0 := sub_ne_zero.mpr (hp_ind.injective.ne (by decide))
    rcases smul_eq_zero.mp hdiff with hcoeff | hvec
    · simp only [m] at hcoeff ⊢
      linarith
    · exact absurd hvec hp01
  rcases lem_cocycle_representation_exists hm_cont hm_mem hm_cocycle with
    ⟨F, hF_cont, hF_pos, hF_rep⟩
  have hF_add : ∀ a > 0, ∀ b > 0, F (a + b) = F a + F b := by
    intro a ha b hb
    have hab : 0 < a + b := add_pos ha hb
    have hFab : F (a + b) ≠ 0 := (hF_pos (a + b) hab).ne'
    have h1 := hF_rep a ha b hb
    have h2 := hF_rep b hb a ha
    rw [add_comm b a] at h2
    have hsum := hm_symm a ha b hb
    rw [h1, h2, ← add_div, div_eq_one_iff_eq hFab] at hsum
    exact hsum.symm
  rcases cauchy_pos_continuous_linear hF_cont hF_pos hF_add with ⟨c, hc_pos, hF_lin⟩
  intro a ha b hb
  have hab : 0 < a + b := add_pos ha hb
  have hm_val : m (a, b) = a / (a + b) := by
    rw [hF_rep a ha b hb, hF_lin a ha, hF_lin (a + b) hab,
      mul_div_mul_left _ _ hc_pos.ne']
  have hab_ne : a + b ≠ 0 := hab.ne'
  simp only [m] at hm_val
  have halpha : α (a, b) = 1 - a / (a + b) := by linarith
  rw [halpha]
  field_simp [hab_ne]
  ring

/-- Algebraic characterization theorem (`thm:converse`, Eq. `(eq:forced-alpha)`): any continuous
segment-valued binary fusion rule with additive output weights and weight-only mixing
coefficients that is commutative and associative across all convex density classes containing
three affinely independent densities must use $\alpha(w_a, w_b) = w_b / (w_a + w_b)$. -/
theorem thm_converse.{u} {α : ℝ × ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hα_mem : ∀ a > 0, ∀ b > 0, α (a, b) ∈ Set.Ioo (0 : ℝ) 1)
    (h_univ : ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] (P : Set E),
      Convex ℝ P → (∃ p : Fin 3 → E, (∀ i, p i ∈ P) ∧ AffineIndependent ℝ p) →
      (∀ a > 0, ∀ b > 0, ∀ x ∈ P, ∀ y ∈ P,
        weightOnlyOp α a b x y = weightOnlyOp α b a y x) ∧
      (∀ a > 0, ∀ b > 0, ∀ c > 0, ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
        let ab := weightOnlyOp α a b x y
        let bc := weightOnlyOp α b c y z
        weightOnlyOp α ab.1 c ab.2 z = weightOnlyOp α a bc.1 x bc.2)) :
    ∀ a > 0, ∀ b > 0, α (a, b) = b / (a + b) := by
  let E₀ := Fin 3 → ULift.{u} ℝ
  let e : Fin 3 → E₀ := fun i j ↦ if i = j then ⟨1⟩ else ⟨0⟩
  let P₀ : Set E₀ := convexHull ℝ (Set.range e)
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hgi := congrArg (fun f : E₀ ↦ (f i).down) hg
    dsimp only [E₀] at hgi
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, ULift.add_down,
      ULift.smul_down, smul_eq_mul, e] at hgi
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
        add_zero] at hgi
      exact hgi
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
        add_zero, zero_add] at hgi
      exact hgi
    · change g 0 * (if (0 : Fin 3) = 2 then (1 : ℝ) else 0) +
        g 1 * (if (1 : Fin 3) = 2 then (1 : ℝ) else 0) +
        g 2 * (if (2 : Fin 3) = 2 then (1 : ℝ) else 0) = 0 at hgi
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add] at hgi
      exact hgi
    · omega
  have hp_mem : ∀ i : Fin 3, e i ∈ P₀ := fun i ↦ subset_convexHull ℝ _ (Set.mem_range_self i)
  rcases h_univ E₀ P₀ (convex_convexHull ℝ _) ⟨e, hp_mem, hli.affineIndependent⟩ with
    ⟨hcomm, hassoc⟩
  exact thm_converse_of_witness hα_cont hα_mem hp_mem hli.affineIndependent hcomm hassoc

/-- Measure-space PDF-class formulation of `thm:converse`: even when commutativity and
associativity are assumed only for genuine convex classes of probability density functions
(`IsPDF μ`) on measure spaces `(Ω, μ)` containing three affinely independent densities, the
mixing coefficient is forced to satisfy $\alpha(w_a, w_b) = w_b / (w_a + w_b)$. -/
theorem thm_converse_pdfClass.{u} {α : ℝ × ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hα_mem : ∀ a > 0, ∀ b > 0, α (a, b) ∈ Set.Ioo (0 : ℝ) 1)
    (h_pdf : ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (P : Set (Ω → ℝ)),
      Convex ℝ P → (∀ p ∈ P, IsPDF μ p) →
      (∃ p : Fin 3 → Ω → ℝ, (∀ i, p i ∈ P) ∧ AffineIndependent ℝ p) →
      (∀ a > 0, ∀ b > 0, ∀ x ∈ P, ∀ y ∈ P,
        weightOnlyOp α a b x y = weightOnlyOp α b a y x) ∧
      (∀ a > 0, ∀ b > 0, ∀ c > 0, ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
        let ab := weightOnlyOp α a b x y
        let bc := weightOnlyOp α b c y z
        weightOnlyOp α ab.1 c ab.2 z = weightOnlyOp α a bc.1 x bc.2)) :
    ∀ a > 0, ∀ b > 0, α (a, b) = b / (a + b) := by
  let Ω₀ := ULift.{u} (Fin 3)
  let : MeasurableSpace Ω₀ := ⊤
  let μ₀ : MeasureTheory.Measure Ω₀ := MeasureTheory.Measure.count
  let e : Fin 3 → Ω₀ → ℝ := fun i x ↦ if x.down = i then 1 else 0
  let P₀ : Set (Ω₀ → ℝ) := convexHull ℝ (Set.range e)
  have he_nonneg : ∀ (i : Fin 3) (x : Ω₀), 0 ≤ e i x := fun i x ↦ by
    dsimp [e]; split_ifs <;> norm_num
  have he_pdf : ∀ i : Fin 3, IsPDF μ₀ (e i) := by
    intro i
    rw [isPDF_iff]
    refine ⟨Measurable.aestronglyMeasurable (Measurable.of_discrete),
      Filter.Eventually.of_forall (he_nonneg i), ?_⟩
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (he_nonneg i))
      (Measurable.aestronglyMeasurable (Measurable.of_discrete))]
    simp only [μ₀, MeasureTheory.lintegral_count, tsum_fintype]
    have hfin : (∑ x : Ω₀, ENNReal.ofReal (e i x)) = ENNReal.ofReal (e i (⟨i⟩ : Ω₀)) := by
      refine Finset.sum_eq_single (⟨i⟩ : Ω₀) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro x _ hx
      have hne : x.down ≠ i := fun h ↦ hx (ULift.ext h)
      simp [e, hne]
    rw [hfin]
    simp [e]
  have hP₀_pdf : ∀ p ∈ P₀, IsPDF μ₀ p := by
    intro p hp
    dsimp [P₀] at hp
    rw [convexHull_range_eq_exists_affineCombination] at hp
    rcases hp with ⟨s, w, hw0, hw1, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination s e w hw1, isPDF_iff]
    refine ⟨Measurable.aestronglyMeasurable (Measurable.of_discrete),
      Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (he_nonneg i x)
    · have hsum_nonneg : ∀ x : Ω₀, 0 ≤ (∑ i ∈ s, w i • e i) x := fun x ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (he_nonneg i x)
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall hsum_nonneg)
        (Measurable.aestronglyMeasurable (Measurable.of_discrete))]
      simp only [μ₀, MeasureTheory.lintegral_count, tsum_fintype,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (he_nonneg i _)]
      rw [Finset.sum_comm]
      have hterm : ∀ i ∈ s,
          (∑ x : Ω₀, ENNReal.ofReal (w i * e i x)) = ENNReal.ofReal (w i) := by
        intro i _
        have hfin : (∑ x : Ω₀, ENNReal.ofReal (w i * e i x)) =
            ENNReal.ofReal (w i * e i (⟨i⟩ : Ω₀)) := by
          refine Finset.sum_eq_single (⟨i⟩ : Ω₀) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
          intro x _ hx
          have hne : x.down ≠ i := fun h ↦ hx (ULift.ext h)
          simp [e, hne]
        rw [hfin]
        simp [e]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one,
        ENNReal.toReal_one]
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hgi := congrFun hg ⟨i⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, e] at hgi
    fin_cases i <;> simpa using hgi
  have hp_mem : ∀ i : Fin 3, e i ∈ P₀ := fun i ↦ subset_convexHull ℝ _ (Set.mem_range_self i)
  rcases h_pdf Ω₀ μ₀ P₀ (convex_convexHull ℝ _) hP₀_pdf ⟨e, hp_mem, hli.affineIndependent⟩ with
    ⟨hcomm, hassoc⟩
  exact thm_converse_of_witness hα_cont hα_mem hp_mem hli.affineIndependent hcomm hassoc

end ConverseTheorem

section EffectiveWeightPooling

/-- Transformed additive coordinate representation $\eta_g(\mathbf{e}) = (0, 0)$,
$\eta_g(w, p) = (g(w), g(w) p)$ (`prop:effective-weight`). -/
def transformedPoolRep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) : WeightedState E → ℝ × E
  | .identity => (0, 0)
  | .state w hw p => ((g ⟨w, Set.mem_Ioi.mpr hw⟩).1, (g ⟨w, Set.mem_Ioi.mpr hw⟩).1 • p)

/-- Value of `transformedPoolRep` on the formal identity element. -/
@[simp]
theorem transformedPoolRep_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) :
    (transformedPoolRep g (.identity : WeightedState E)) = (0, 0) := by
  simp [transformedPoolRep]

/-- Value of `transformedPoolRep` on a positive weighted state. -/
@[simp]
theorem transformedPoolRep_state {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) (w : ℝ) (hw : 0 < w) (p : E) :
    transformedPoolRep g (.state w hw p) =
      ((g ⟨w, Set.mem_Ioi.mpr hw⟩).1, (g ⟨w, Set.mem_Ioi.mpr hw⟩).1 • p) := by
  simp [transformedPoolRep]

/-- Additive coordinate representation homomorphism property (`prop:effective-weight`):
$\eta_g(x \oplus_g y) = \eta_g(x) + \eta_g(y)$. -/
theorem transformedPoolRep_op {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) (x y : WeightedState E) :
    transformedPoolRep g (transformedPoolOp g x y) =
      transformedPoolRep g x + transformedPoolRep g y := by
  cases x with
  | identity => simp
  | state wa hwa pa =>
    cases y with
    | identity => simp
    | state wb hwb pb =>
      have hga : 0 < (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).1 := (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).2
      have hgb : 0 < (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).1 := (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).2
      have hgab : (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).1 + (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).1 ≠ 0 :=
        (add_pos hga hgb).ne'
      simp only [transformedPoolOp_state_state, transformedPoolRep, Prod.mk_add_mk]
      have hsub :
          (⟨(g.symm ⟨(g ⟨wa, Set.mem_Ioi.mpr hwa⟩).1 + (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).1,
            add_pos (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).2 (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).2⟩).1,
            Set.mem_Ioi.mpr (g.symm ⟨(g ⟨wa, Set.mem_Ioi.mpr hwa⟩).1 +
              (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).1,
              add_pos (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).2
                (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).2⟩).2⟩ : Set.Ioi (0 : ℝ)) =
          g.symm ⟨(g ⟨wa, Set.mem_Ioi.mpr hwa⟩).1 + (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).1,
            add_pos (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).2 (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).2⟩ :=
        Subtype.ext rfl
      have hval : (g ⟨(g.symm ⟨(g ⟨wa, Set.mem_Ioi.mpr hwa⟩).1 + (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).1,
          add_pos (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).2 (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).2⟩).1,
          Set.mem_Ioi.mpr (g.symm ⟨(g ⟨wa, Set.mem_Ioi.mpr hwa⟩).1 +
            (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).1,
            add_pos (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).2
              (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).2⟩).2⟩).1 =
          (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).1 + (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).1 :=
        congrArg Subtype.val ((congrArg g hsub).trans (g.apply_symm_apply _))
      rw [hval, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hgab, mul_div_cancel₀ _ hgab]

/-- Injectivity of the transformed coordinate representation $\eta_g$. -/
theorem transformedPoolRep_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) :
    Function.Injective (transformedPoolRep g : WeightedState E → ℝ × E) := by
  intro x y hxy
  cases x with
  | identity =>
    cases y with
    | identity => rfl
    | state wb hwb pb =>
      simp only [transformedPoolRep_identity, transformedPoolRep_state, Prod.mk.injEq] at hxy
      exact absurd hxy.1 (g ⟨wb, Set.mem_Ioi.mpr hwb⟩).2.ne
  | state wa hwa pa =>
    cases y with
    | identity =>
      simp only [transformedPoolRep_state, transformedPoolRep_identity, Prod.mk.injEq] at hxy
      exact absurd hxy.1 (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).2.ne'
    | state wb hwb pb =>
      simp only [transformedPoolRep_state, Prod.mk.injEq] at hxy
      rcases hxy with ⟨hw_eq, hsmul⟩
      have hsub : (⟨wa, Set.mem_Ioi.mpr hwa⟩ : Set.Ioi (0 : ℝ)) =
          ⟨wb, Set.mem_Ioi.mpr hwb⟩ := g.injective (Subtype.ext hw_eq)
      have hw : wa = wb := congrArg Subtype.val hsub
      subst hw
      rw [WeightedState.state_inj]
      refine ⟨rfl, ?_⟩
      have hga : (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).1 ≠ 0 := (g ⟨wa, Set.mem_Ioi.mpr hwa⟩).2.ne'
      have hinv := congrArg (fun v : E ↦ ((g ⟨wa, Set.mem_Ioi.mpr hwa⟩).1)⁻¹ • v) hsmul
      simpa [smul_smul, hga] using hinv

/-- Commutativity of transformed-weight pooling $\oplus_g$ (`prop:effective-weight`). -/
theorem transformedPoolOp_comm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) (x y : WeightedState E) :
    transformedPoolOp g x y = transformedPoolOp g y x := by
  apply transformedPoolRep_injective g
  rw [transformedPoolRep_op, transformedPoolRep_op, add_comm]

/-- Associativity of transformed-weight pooling $\oplus_g$ (`prop:effective-weight`). -/
theorem transformedPoolOp_assoc {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) (x y z : WeightedState E) :
    transformedPoolOp g (transformedPoolOp g x y) z =
      transformedPoolOp g x (transformedPoolOp g y z) := by
  apply transformedPoolRep_injective g
  simp only [transformedPoolRep_op, add_assoc]

/-- Commutative monoid structure $(\widehat{\mathcal{P}}, \oplus_g, \mathbf{e})$ induced by
transformed-weight pooling (`prop:effective-weight`). -/
@[expose, instance_reducible]
noncomputable def commMonoid_transformedPoolOp (E : Type*) [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) : CommMonoid (WeightedState E) where
  mul := transformedPoolOp g
  mul_assoc := transformedPoolOp_assoc g
  one := .identity
  one_mul := transformedPoolOp_identity_left g
  mul_one := transformedPoolOp_identity_right g
  mul_comm := transformedPoolOp_comm g

/-- Multiplication in `commMonoid_transformedPoolOp` is `transformedPoolOp g`. -/
@[simp]
theorem commMonoid_transformedPoolOp_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) (x y : WeightedState E) :
    @HMul.hMul _ _ _ (@instHMul _ (commMonoid_transformedPoolOp E g).toMul) x y =
      transformedPoolOp g x y :=
  rfl

/-- Identity element in `commMonoid_transformedPoolOp` is `WeightedState.identity`. -/
@[simp]
theorem commMonoid_transformedPoolOp_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) :
    @OfNat.ofNat (WeightedState E) 1
      (@One.toOfNat1 _ (commMonoid_transformedPoolOp E g).toOne) = .identity :=
  rfl

private theorem transformedPoolRep_tree_eval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) (T : AggTree ({w : ℝ // 0 < w} × E)) :
    transformedPoolRep g
        ((T.map (fun x ↦ WeightedState.state x.1.1 x.1.2 x.2)).eval (transformedPoolOp g)) =
      ((T.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1)).sum,
        (T.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1 • x.2)).sum) := by
  induction T with
  | leaf x => simp
  | node l r ihl ihr =>
    rw [AggTree.map_node, AggTree.eval_node, transformedPoolRep_op, ihl, ihr, Prod.mk_add_mk,
      AggTree.leaves_node, List.map_append, List.map_append, List.sum_append, List.sum_append]

private theorem sum_transformed_pos {E : Type*} (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) :
    ∀ (l : List ({w : ℝ // 0 < w} × E)), l ≠ [] →
      0 < (l.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1)).sum
  | [], h => False.elim (h rfl)
  | [a], _ => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact (g ⟨a.1.1, Set.mem_Ioi.mpr a.1.2⟩).2
  | a :: b :: rest, _ => by
    have hrest : 0 < ((b :: rest).map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1)).sum :=
      sum_transformed_pos g (b :: rest) (List.cons_ne_nil b rest)
    simp only [List.map_cons, List.sum_cons]
    exact add_pos (g ⟨a.1.1, Set.mem_Ioi.mpr a.1.2⟩).2 hrest

/-- Total transformed leaf weight $\sum_i g(w_i)$ is strictly positive for any non-empty
aggregation tree. -/
theorem totalTransformedWeight_pos {E : Type*} (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ))
    (T : AggTree ({w : ℝ // 0 < w} × E)) :
    0 < (T.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1)).sum :=
  sum_transformed_pos g T.leaves T.leaves_ne_nil

/-- Closed-form evaluation of an arbitrary binary aggregation tree of positive weighted states
under transformed-weight pooling $\oplus_g$ (`prop:effective-weight`, Eq.
`(eq:effective-weight-finite)`). -/
theorem prop_effective_weight_tree_eval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) (T : AggTree ({w : ℝ // 0 < w} × E)) :
    (T.map (fun x ↦ WeightedState.state x.1.1 x.1.2 x.2)).eval (transformedPoolOp g) =
      let G := (T.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1)).sum
      let wout := g.symm ⟨G, Set.mem_Ioi.mpr (totalTransformedWeight_pos g T)⟩
      .state wout.1 (Set.mem_Ioi.mp wout.2)
        (G⁻¹ • (T.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1 • x.2)).sum) := by
  dsimp only
  apply transformedPoolRep_injective g
  have hG : (T.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1)).sum ≠ 0 :=
    (totalTransformedWeight_pos g T).ne'
  rw [transformedPoolRep_tree_eval, transformedPoolRep_state, Subtype.coe_eta,
    OrderIso.apply_symm_apply, smul_smul, mul_inv_cancel₀ hG, one_smul]

/-- Order and parenthesization invariance for $\oplus_g$ (`prop:effective-weight`). -/
theorem prop_effective_weight_tree_eval_perm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ))
    {T₁ T₂ : AggTree ({w : ℝ // 0 < w} × E)} (hperm : T₁.leaves.Perm T₂.leaves) :
    (T₁.map (fun x ↦ WeightedState.state x.1.1 x.1.2 x.2)).eval (transformedPoolOp g) =
      (T₂.map (fun x ↦ WeightedState.state x.1.1 x.1.2 x.2)).eval (transformedPoolOp g) := by
  rw [prop_effective_weight_tree_eval g T₁, prop_effective_weight_tree_eval g T₂]
  dsimp only
  have hG : (T₁.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1)).sum =
      (T₂.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1)).sum :=
    (hperm.map _).sum_eq
  have hS : (T₁.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1 • x.2)).sum =
      (T₂.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1 • x.2)).sum :=
    (hperm.map _).sum_eq
  have hwout :
      g.symm ⟨(T₁.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1)).sum,
        Set.mem_Ioi.mpr (totalTransformedWeight_pos g T₁)⟩ =
      g.symm ⟨(T₂.leaves.map (fun x ↦ (g ⟨x.1.1, Set.mem_Ioi.mpr x.1.2⟩).1)).sum,
        Set.mem_Ioi.mpr (totalTransformedWeight_pos g T₂)⟩ := by
    congr 1
    exact Subtype.ext hG
  rw [WeightedState.state_inj]
  exact ⟨congrArg Subtype.val hwout, by rw [hG, hS]⟩

/-- Square-root order isomorphism $g(w) = \sqrt{w}$ on $(0, \infty)$ with inverse
$g^{-1}(s) = s^2$ (`main.tex`, Section 3, line 425). -/
noncomputable def sqrtOrderIso : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ) where
  toFun x := ⟨Real.sqrt x.1, Real.sqrt_pos.mpr x.2⟩
  invFun s := ⟨s.1 ^ 2, sq_pos_of_pos s.2⟩
  left_inv x := Subtype.ext (Real.sq_sqrt x.2.le)
  right_inv s := Subtype.ext (Real.sqrt_sq s.2.le)
  map_rel_iff' {_ y} := Real.sqrt_le_sqrt_iff y.2.le

/-- Evaluation of any binary aggregation tree under square-root weight transformation
$g(w) = \sqrt{w}$ (`main.tex`, Section 3, line 425): output weight $(\sum_i \sqrt{w_i})^2$ and
output density $(\sum_i \sqrt{w_i})^{-1} \sum_i \sqrt{w_i} p_i$. -/
theorem prop_effective_weight_sqrt_tree_eval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : AggTree ({w : ℝ // 0 < w} × E)) :
    (T.map (fun x ↦ WeightedState.state x.1.1 x.1.2 x.2)).eval (transformedPoolOp sqrtOrderIso) =
      let G := (T.leaves.map (fun x ↦ Real.sqrt x.1.1)).sum
      .state (G ^ 2) (sq_pos_of_pos (by
        dsimp only [G, sqrtOrderIso]
        exact totalTransformedWeight_pos sqrtOrderIso T))
        (G⁻¹ • (T.leaves.map (fun x ↦ Real.sqrt x.1.1 • x.2)).sum) := by
  rw [prop_effective_weight_tree_eval sqrtOrderIso T]
  rfl

end EffectiveWeightPooling

end Papers.arxiv_2606_05871
