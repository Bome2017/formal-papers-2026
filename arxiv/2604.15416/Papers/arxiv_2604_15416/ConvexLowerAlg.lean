module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou,
   Tong Zhang, "StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large
   Language Models", arXiv:2604.15416 (v2), https://arxiv.org/abs/2604.15416. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15416.ConvexUpperBase
public import Papers.arxiv_2604_15416.ConvexLower

/-!
# Algorithm-Level Online Convex Optimization Lower Bounds

Instantiation of the matching online convex optimization lower bound (`thm:lower-bound`)
directly on Online StoSignSGD (`onlineStoSignSGDTraj`) for `arXiv:2604.15416v2`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2604.15416v2`):
- Section 2.3 (`arxiv.tex:166-172`): `\label{thm:lower-bound}` applied to
  `\label{alg:online-stosignsgd}` (`arxiv.tex:113-127`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2604_15416

open scoped Papers.arxiv_2604_15416

private abbrev RVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Matching lower-bound instantiation on Online StoSignSGD (`thm:lower-bound`) -/

section LowerBound

/-- Matching OCO lower bound (`thm:lower-bound`) instantiated directly on `onlineStoSignSGDTraj`
for any schedule `η` and initial point `x₁ ∈ X`. -/
theorem thm_lower_bound_alg_of_schedule {d T : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf)
    {L : Fin d → ℝ} (hL : ∀ i : Fin d, 0 ≤ L i) :
    ∃ X : Set (EuclideanSpace ℝ (Fin d)),
      IsConvexDomain X DInf ∧
        ∀ (x₁ : EuclideanSpace ℝ (Fin d)), x₁ ∈ X → ∀ (η : ℕ → ℝ),
          ∃ (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
            (g : Fin T → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)),
            (∀ t, ConvexOn ℝ Set.univ (f t)) ∧ (∀ t x, IsSubgradientAt (f t) x (g t)) ∧
            HasCoordGradHistBound (Measure.pi fun _ : Fin T ↦ unifCubeMeasure d)
              (fun t _ ↦ g t) L ∧ xStar ∈ X ∧
            DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) ≤
              ∫ n, ∑ t : Fin T,
                (f t ((onlineStoSignSGDTraj X x₁ (padSeq g) η (padSeq n) t.1).1) - f t xStar)
                ∂(Measure.pi fun _ : Fin T ↦ unifCubeMeasure d) ∧
            DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) ≤
              ∫ n, sSup ((fun x ↦ ∑ t : Fin T,
                (f t ((onlineStoSignSGDTraj X x₁ (padSeq g) η (padSeq n) t.1).1) - f t x)) '' X)
                ∂(Measure.pi fun _ : Fin T ↦ unifCubeMeasure d) := by
  let P := Measure.pi fun _ : Fin T ↦ unifCubeMeasure d
  obtain ⟨X, hX, hbound⟩ := thm_lower_bound_of_mem P (T := T) hD hL
  refine ⟨X, hX, fun x₁ hx₁ η ↦ ?_⟩
  let play (t : Fin T) (n : Fin T → RVec d) (hist : Fin t → RVec d) :=
    (onlineStoSignSGDTrajFrom X x₁ 0 (padSeq hist) η (padSeq n) t.1).1
  have hplay_eq g (t : Fin T) n : play t n (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩) =
      (onlineStoSignSGDTrajFrom X x₁ 0 (padSeq g) η (padSeq n) t.1).1 := congrArg Prod.fst <|
    onlineStoSignSGDTrajFrom_eq_of_prefix X x₁ 0 η
      (fun s hs ↦ by simp [padSeq_of_lt, hs, lt_trans hs t.2]) fun _ _ ↦ rfl
  have hmeas_g g (t : Fin T) : AEStronglyMeasurable (fun n ↦
      (onlineStoSignSGDTrajFrom X x₁ 0 (padSeq g) η (padSeq n) t.1).1) P :=
    (measurable_fst.comp
      ((measurable_onlineStoSignSGDTrajFrom_fin (T := T) hX η t.1).comp
        (measurable_const.prodMk (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))))).aestronglyMeasurable
  have hmem (g n : Fin T → RVec d) (t : Fin T) :
      (onlineStoSignSGDTrajFrom X x₁ 0 (padSeq g) η (padSeq n) t.1).1 ∈ X :=
    onlineStoSignSGDTrajFrom_mem hX hx₁ _ η _ t.1
  obtain ⟨f, g, xStar, hf_c, hf_s, hg_b, hxS, hr1, hr2⟩ := hbound play
    (fun g _ t ↦ by simp_rw [hplay_eq]; exact hmeas_g g t)
    (fun g _ t n ↦ by rw [hplay_eq]; exact hmem g n t)
  simp_rw [hplay_eq, ← onlineStoSignSGDTraj_def] at hr1 hr2
  exact ⟨f, g, xStar, hf_c, hf_s, hg_b, hxS, hr1, hr2⟩

/-- **Main OCO lower bound (`thm:lower-bound`)** for Online StoSignSGD (`alg:online-stosignsgd`)
with `η t = DInf / √(2(t + 1))`. -/
theorem thm_lower_bound_alg {d T : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf)
    {L : Fin d → ℝ} (hL : ∀ i : Fin d, 0 ≤ L i) :
    ∃ X : Set (EuclideanSpace ℝ (Fin d)),
      IsConvexDomain X DInf ∧
        ∀ (x₁ : EuclideanSpace ℝ (Fin d)), x₁ ∈ X →
          ∃ (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
            (g : Fin T → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)),
            (∀ t, ConvexOn ℝ Set.univ (f t)) ∧ (∀ t x, IsSubgradientAt (f t) x (g t)) ∧
            HasCoordGradHistBound (Measure.pi fun _ : Fin T ↦ unifCubeMeasure d)
              (fun t _ ↦ g t) L ∧ xStar ∈ X ∧
            DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) ≤
              ∫ n, ∑ t : Fin T, (f t ((onlineStoSignSGDTraj X x₁ (padSeq g)
                (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq n) t.1).1) - f t xStar)
                ∂(Measure.pi fun _ : Fin T ↦ unifCubeMeasure d) ∧
            DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) ≤
              ∫ n, sSup ((fun x ↦ ∑ t : Fin T, (f t ((onlineStoSignSGDTraj X x₁ (padSeq g)
                (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq n) t.1).1) - f t x)) '' X)
                ∂(Measure.pi fun _ : Fin T ↦ unifCubeMeasure d) :=
  have ⟨X, hX, hsched⟩ := thm_lower_bound_alg_of_schedule (T := T) hD hL
  ⟨X, hX, fun x₁ hx₁ ↦ hsched x₁ hx₁ _⟩

end LowerBound

end Papers.arxiv_2604_15416

end
