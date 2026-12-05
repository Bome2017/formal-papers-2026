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

public import Papers.arxiv_2604_15416.Defs
public import Papers.arxiv_2604_15416.StochasticSign
public import PaperLib.Optimization.FirstOrder.WeightedProjection.Semidefinite

import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Online StoSignSGD Algorithm and Deterministic Telescoping Bounds

Formalization of Online StoSignSGD (`alg:online-stosignsgd`, `eq:online-stosignsgd`,
`eq:convex-stosignsgd`), trajectory measurability, and the deterministic weighted-projection
telescoping bounds (`eq:convex-telescoping`) for `arXiv:2604.15416v2`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2604.15416v2`):
- Section 2.2–2.3 (`arxiv.tex:113-172`): `\label{alg:online-stosignsgd}`,
  `\label{eq:online-stosignsgd}`.
- Appendix C.1 (`arxiv.tex:1233-1273`): `\label{eq:convex-stosignsgd}`,
  `\label{eq:convex-telescoping}`.
- Appendix C.2 (`arxiv.tex:1275-1351`): deterministic step-size coefficient bounds used in
  `\label{thm:oco-bound-pseudo}` and `\label{thm:oco-bound-expected}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open PaperLib
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2604_15416

open scoped Papers.arxiv_2604_15416

private abbrev RVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma measurable_piLp_eval {d : ℕ} (i : Fin d) : Measurable fun v : RVec d ↦ v i :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

/-! ### Online StoSignSGD algorithm and trajectory API -/

section Algorithm

/-- Zero-padded extension of a finite sequence `u : Fin T → α` to `ℕ → α`. -/
def padSeq {T : ℕ} {α : Type*} [Zero α] (u : Fin T → α) (t : ℕ) : α :=
  if h : t < T then u ⟨t, h⟩ else 0
theorem padSeq_def {T : ℕ} {α : Type*} [Zero α] (u : Fin T → α) (t : ℕ) :
    padSeq u t = if h : t < T then u ⟨t, h⟩ else 0 := by rfl
@[simp] theorem padSeq_of_lt {T : ℕ} {α : Type*} [Zero α] (u : Fin T → α) {t : ℕ}
    (ht : t < T) : padSeq u t = u ⟨t, ht⟩ := by simp [padSeq_def, ht]
@[simp] theorem padSeq_of_le {T : ℕ} {α : Type*} [Zero α] (u : Fin T → α) {t : ℕ}
    (ht : T ≤ t) : padSeq u t = 0 := by simp [padSeq_def, not_lt.mpr ht]
theorem padSeq_fin {T : ℕ} {α : Type*} [Zero α] (u : Fin T → α) (t : Fin T) :
    padSeq u t.1 = u t := padSeq_of_lt u t.2
theorem measurable_padSeq_eval {T : ℕ} {α : Type*} [MeasurableSpace α] [Zero α] (t : ℕ) :
    Measurable (fun u : Fin T → α ↦ padSeq u t) := by
  by_cases ht : t < T
  · simp_rw [padSeq_of_lt _ ht]; exact measurable_pi_apply (⟨t, ht⟩ : Fin T)
  · simp_rw [padSeq_of_le _ (not_lt.mp ht)]; exact measurable_const
theorem measurable_padSeq {T : ℕ} {α : Type*} [MeasurableSpace α] [Zero α] :
    Measurable (padSeq (T := T) (α := α)) := Measurable.of_eval measurable_padSeq_eval

/-- Single update step of Online StoSignSGD (`alg:online-stosignsgd`, `eq:online-stosignsgd`),
returning `(x_{t+1}, G_t)` from `(x_t, G_{t-1})`, `g_t`, `η_t`, and `n_t`. -/
def onlineStoSignSGDStep {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (η : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let G' := Optimization.coordMax st.2 (coordAbs g)
  (Optimization.weightedSemidefProj X (Matrix.diagonal (fun i ↦ G' i))
    (st.1 - η • stochasticSign G' g n), G')
theorem onlineStoSignSGDStep_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    onlineStoSignSGDStep X st g η n =
      (Optimization.weightedSemidefProj X
        (Matrix.diagonal (fun i ↦ Optimization.coordMax st.2 (coordAbs g) i))
        (st.1 - η • stochasticSign (Optimization.coordMax st.2 (coordAbs g)) g n),
        Optimization.coordMax st.2 (coordAbs g)) := by rfl
@[simp] theorem onlineStoSignSGDStep_fst {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    (onlineStoSignSGDStep X st g η n).1 =
      Optimization.weightedSemidefProj X
        (Matrix.diagonal (fun i ↦ Optimization.coordMax st.2 (coordAbs g) i))
        (st.1 - η • stochasticSign (Optimization.coordMax st.2 (coordAbs g)) g n) := by rfl
@[simp] theorem onlineStoSignSGDStep_snd {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    (onlineStoSignSGDStep X st g η n).2 = Optimization.coordMax st.2 (coordAbs g) := by rfl
theorem onlineStoSignSGDStep_snd_apply {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (onlineStoSignSGDStep X st g η n).2 i = max (st.2 i) |g i| := by
  rw [onlineStoSignSGDStep_snd, Optimization.coordMax_apply, coordAbs_apply]

/-- Trajectory of Online StoSignSGD starting from arbitrary state `(x₁, G₀)`. -/
def onlineStoSignSGDTrajFrom {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  unrollTraj (fun t st ↦ onlineStoSignSGDStep X st (g t) (η t) (n t)) (x₁, G₀)
theorem onlineStoSignSGDTrajFrom_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) :
    onlineStoSignSGDTrajFrom X x₁ G₀ g η n =
      unrollTraj (fun t st ↦ onlineStoSignSGDStep X st (g t) (η t) (n t)) (x₁, G₀) := by rfl
@[simp] theorem onlineStoSignSGDTrajFrom_zero {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) :
    onlineStoSignSGDTrajFrom X x₁ G₀ g η n 0 = (x₁, G₀) := by
  rw [onlineStoSignSGDTrajFrom_def, unrollTraj_zero]
@[simp] theorem onlineStoSignSGDTrajFrom_succ {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    onlineStoSignSGDTrajFrom X x₁ G₀ g η n (t + 1) =
      onlineStoSignSGDStep X (onlineStoSignSGDTrajFrom X x₁ G₀ g η n t) (g t) (η t) (n t) := by
  rw [onlineStoSignSGDTrajFrom_def, unrollTraj_succ, ← onlineStoSignSGDTrajFrom_def]

/-- Standard trajectory of Online StoSignSGD (`alg:online-stosignsgd`) initialized at
`(x₁, 0)`. -/
def onlineStoSignSGDTraj {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  onlineStoSignSGDTrajFrom X x₁ 0 g η n
theorem onlineStoSignSGDTraj_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) :
    onlineStoSignSGDTraj X x₁ g η n = onlineStoSignSGDTrajFrom X x₁ 0 g η n := by rfl
@[simp] theorem onlineStoSignSGDTraj_zero {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) :
    onlineStoSignSGDTraj X x₁ g η n 0 = (x₁, 0) := by
  rw [onlineStoSignSGDTraj_def, onlineStoSignSGDTrajFrom_zero]
@[simp] theorem onlineStoSignSGDTraj_succ {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    onlineStoSignSGDTraj X x₁ g η n (t + 1) =
      onlineStoSignSGDStep X (onlineStoSignSGDTraj X x₁ g η n t) (g t) (η t) (n t) := by
  rw [onlineStoSignSGDTraj_def, onlineStoSignSGDTrajFrom_succ]

theorem onlineStoSignSGDTrajFrom_G_succ_nonneg {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    0 ≤ (onlineStoSignSGDTrajFrom X x₁ G₀ g η n (t + 1)).2 i := by
  simp [le_max_of_le_right (abs_nonneg _)]
theorem onlineStoSignSGDTrajFrom_G_nonneg {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    {x₁ G₀ : EuclideanSpace ℝ (Fin d)} (hG₀ : ∀ i : Fin d, 0 ≤ G₀ i)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (n : ℕ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin d) : 0 ≤ (onlineStoSignSGDTrajFrom X x₁ G₀ g η n t).2 i :=
  Nat.casesOn t (by simpa using hG₀ i) (onlineStoSignSGDTrajFrom_G_succ_nonneg X x₁ G₀ g η n · i)
theorem onlineStoSignSGDTrajFrom_mem {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) {x₁ G₀ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (n : ℕ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) : (onlineStoSignSGDTrajFrom X x₁ G₀ g η n t).1 ∈ X :=
  Nat.casesOn t (by simpa using hx₁) fun k ↦ by
    rw [onlineStoSignSGDTrajFrom_succ, onlineStoSignSGDStep_fst]
    exact Optimization.weightedSemidefProj_mem hX.nonempty hX.isCompact hX.convex
      ((Optimization.diagonal_posSemidef_iff _).mpr fun i ↦ by
        simp [le_max_of_le_right (abs_nonneg _)]) _
theorem onlineStoSignSGDTrajFrom_G_mono {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) {s t : ℕ} (hst : s ≤ t) (i : Fin d) :
    (onlineStoSignSGDTrajFrom X x₁ G₀ g η n s).2 i ≤
      (onlineStoSignSGDTrajFrom X x₁ G₀ g η n t).2 i := by
  induction hst with | refl => rfl | @step _ _ ih => exact ih.trans (by simp)
theorem onlineStoSignSGDTrajFrom_coord_le {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    |g t i| ≤ (onlineStoSignSGDTrajFrom X x₁ G₀ g η n (t + 1)).2 i := by simp
theorem onlineStoSignSGDTrajFrom_coord_le_of_lt {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) {t s : ℕ} (hts : t < s) (i : Fin d) :
    |g t i| ≤ (onlineStoSignSGDTrajFrom X x₁ G₀ g η n s).2 i :=
  (onlineStoSignSGDTrajFrom_coord_le X x₁ G₀ g η n t i).trans
    (onlineStoSignSGDTrajFrom_G_mono X x₁ G₀ g η n hts i)
theorem onlineStoSignSGDTrajFrom_G_le_coordHistNorm {d T : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (x₁ G₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (n : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : t ≤ T) (i : Fin d) :
    (onlineStoSignSGDTrajFrom X x₁ G₀ g η n t).2 i ≤
      max (G₀ i) (coordHistNorm (fun s : Fin T ↦ g s.1) i) := by
  induction t with | zero => simp | succ k ih =>
    simp only [onlineStoSignSGDTrajFrom_succ, onlineStoSignSGDStep_snd_apply]
    exact max_le (ih (Nat.le_of_succ_le ht))
      (le_max_of_le_right (abs_apply_le_coordHistNorm (fun s : Fin T ↦ g s.1) ⟨k, ht⟩ i))
theorem onlineStoSignSGDTraj_G_le_coordHistNorm {d T : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (n : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : t ≤ T) (i : Fin d) :
    (onlineStoSignSGDTraj X x₁ g η n t).2 i ≤ coordHistNorm (fun s : Fin T ↦ g s.1) i := by
  simpa [onlineStoSignSGDTraj_def, max_eq_right (coordHistNorm_nonneg _ i)] using
    onlineStoSignSGDTrajFrom_G_le_coordHistNorm X x₁ 0 g η n ht i
theorem onlineStoSignSGDTrajFrom_eq_of_prefix {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (x₁ G₀ : EuclideanSpace ℝ (Fin d))
    {g g' : ℕ → EuclideanSpace ℝ (Fin d)} (η : ℕ → ℝ) {n n' : ℕ → EuclideanSpace ℝ (Fin d)}
    {t : ℕ} (hg : ∀ s < t, g s = g' s) (hn : ∀ s < t, n s = n' s) :
    onlineStoSignSGDTrajFrom X x₁ G₀ g η n t = onlineStoSignSGDTrajFrom X x₁ G₀ g' η n' t := by
  induction t with | zero => simp | succ k ih => simp [ih (fun _ h ↦ hg _ (by omega))
    (fun _ h ↦ hn _ (by omega)), hg k (by omega), hn k (by omega)]
theorem onlineStoSignSGDTrajFrom_G_eq_of_prefix {d : ℕ}
    (X X' : Set (EuclideanSpace ℝ (Fin d))) (x₁ x₁' G₀ : EuclideanSpace ℝ (Fin d))
    {g g' : ℕ → EuclideanSpace ℝ (Fin d)} (η η' : ℕ → ℝ)
    (n n' : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (hg : ∀ s < t, g s = g' s) :
    (onlineStoSignSGDTrajFrom X x₁ G₀ g η n t).2 =
      (onlineStoSignSGDTrajFrom X' x₁' G₀ g' η' n' t).2 := by
  induction t with | zero => simp | succ k ih =>
    simp [ih (fun _ h ↦ hg _ (Nat.lt_succ_of_lt h)), hg k (Nat.lt_succ_self k)]

theorem measurable_onlineStoSignSGDStep {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) (η : ℝ) :
    Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      onlineStoSignSGDStep X p.1 p.2.1 η p.2.2 := by
  have hG' : Measurable fun p : (RVec d × RVec d) × RVec d × RVec d ↦
      Optimization.coordMax p.1.2 (coordAbs p.2.1) := by
    simp_rw [Optimization.coordMax_def, coordAbs_apply]
    exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
      (Measurable.of_eval fun i ↦
        ((measurable_piLp_eval i).comp measurable_fst.snd).max
          (continuous_abs.measurable.comp ((measurable_piLp_eval i).comp measurable_snd.fst)))
  have hdiag : Measurable fun G' : RVec d ↦ Matrix.diagonal fun i ↦ G' i :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
      by_cases hij : i = j <;> simp [hij, measurable_piLp_eval, measurable_const]
  simp_rw [onlineStoSignSGDStep_def]
  exact ((Optimization.measurable_weightedSemidefProj hX.nonempty hX.isCompact hX.convex).comp
    ((hdiag.comp hG').prodMk (measurable_fst.fst.sub ((measurable_stochasticSign.comp
      (hG'.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))).const_smul η)))).prodMk hG'

theorem measurable_onlineStoSignSGDTrajFrom_eval {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    (η : ℕ → ℝ) (t : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      onlineStoSignSGDTrajFrom X p.1 p.2.1 p.2.2.1 η p.2.2.2 t := by
  induction t with | zero => simpa using measurable_fst.prodMk measurable_snd.fst | succ k ih =>
    simp only [onlineStoSignSGDTrajFrom_succ]
    exact (measurable_onlineStoSignSGDStep hX (η k)).comp (ih.prodMk
      (((measurable_pi_apply k).comp measurable_snd.snd.fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd.snd.snd)))

theorem measurable_onlineStoSignSGDTrajFrom_fin {d T : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    (η : ℕ → ℝ) (t : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin T → EuclideanSpace ℝ (Fin d)) × (Fin T → EuclideanSpace ℝ (Fin d)) ↦
      onlineStoSignSGDTrajFrom X p.1 p.2.1 (padSeq p.2.2.1) η (padSeq p.2.2.2) t :=
  (measurable_onlineStoSignSGDTrajFrom_eval hX η t).comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk ((measurable_padSeq.comp measurable_snd.snd.fst).prodMk
      (measurable_padSeq.comp measurable_snd.snd.snd))))

end Algorithm

/-! ### Pointwise deterministic telescoping bound -/

section Telescoping

private lemma fin_telescoping_sum_sub (m : ℕ) (u v : Fin (m + 1) → ℝ) :
    ∑ t : Fin (m + 1), (u t - v t) =
      u 0 + ∑ k : Fin m, (u k.succ - v k.castSucc) - v (Fin.last m) := by
  induction m with | zero => simp | succ m ih =>
    rw [Fin.sum_univ_castSucc, ih (u ·.castSucc) (v ·.castSucc), Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_zero, Fin.succ_last, Fin.castSucc_succ]; ring

/-- **Pointwise deterministic telescoping bound** for `onlineStoSignSGDTrajFrom` under any
positive antitone schedule `η` and upper bound `G_ub` on `G_T`. -/
theorem onlineStoSignSGDTrajFrom_telescoping {d T : ℕ} (hT : 1 ≤ T)
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    {x₁ G₀ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X) (g : ℕ → EuclideanSpace ℝ (Fin d))
    {η : ℕ → ℝ} (hη_pos : ∀ t : Fin T, 0 < η t.1)
    (hη_anti : ∀ s t : Fin T, s ≤ t → η t.1 ≤ η s.1)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) {G_ub : EuclideanSpace ℝ (Fin d)}
    (hG_ub : ∀ i : Fin d, (onlineStoSignSGDTrajFrom X x₁ G₀ g η n T).2 i ≤ G_ub i)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) :
    let traj := onlineStoSignSGDTrajFrom X x₁ G₀ g η n
    ∑ t : Fin T, ⟪Optimization.hadamardProd (traj (t.1 + 1)).2
        (stochasticSign (traj (t.1 + 1)).2 (g t.1) (n t.1)), (traj t.1).1 - xStar⟫_ℝ ≤
      (DInf ^ 2 / (2 * η (T - 1)) + (∑ t : Fin T, η t.1) / 2) * Convex.lpNorm 1 G_ub := by
  intro traj; obtain ⟨m, rfl⟩ : ∃ m : ℕ, T = m + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  let W (t : Fin (m + 1)) := Matrix.diagonal fun i ↦ (traj (t.1 + 1)).2 i
  let q (t : Fin (m + 1)) k :=
    Optimization.weightedNormSq (W t) ((traj k).1 - xStar) / (2 * η t.1)
  let S (t : Fin (m + 1)) := (∑ i : Fin d, (traj (t.1 + 1)).2 i) / (2 * η t.1)
  have hG_nn (t : Fin (m + 1)) i : 0 ≤ (traj (t.1 + 1)).2 i :=
    onlineStoSignSGDTrajFrom_G_succ_nonneg X x₁ G₀ g η n t.1 i
  have h2η (t : Fin (m + 1)) : 0 < 2 * η t.1 := mul_pos zero_lt_two (hη_pos t)
  have hG_ub_l1 : Convex.lpNorm 1 G_ub = ∑ i : Fin d, G_ub i := Convex.lpNorm_one_eq G_ub ▸
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg ((hG_nn (Fin.last m) i).trans (hG_ub i))
  have hstep (t : Fin (m + 1)) : ⟪Optimization.hadamardProd (traj (t.1 + 1)).2
      (stochasticSign (traj (t.1 + 1)).2 (g t.1) (n t.1)), (traj t.1).1 - xStar⟫_ℝ ≤
      (q t t.1 - q t (t.1 + 1)) + (η t.1 / 2) * Optimization.weightedNormSq (W t)
        (stochasticSign (traj (t.1 + 1)).2 (g t.1) (n t.1)) := by
    let s := stochasticSign (traj (t.1 + 1)).2 (g t.1) (n t.1)
    have hne := Optimization.weightedNormSq_weightedSemidefProj_sub_le hX.nonempty hX.isCompact
      hX.convex ((Optimization.diagonal_posSemidef_iff _).mpr (hG_nn t))
      ((traj t.1).1 - η t.1 • s) hxStar
    rw [show Optimization.weightedSemidefProj X (W t) ((traj t.1).1 - η t.1 • s) =
        (traj (t.1 + 1)).1 by simp [traj, s, W],
      show Optimization.weightedNormSq (W t) (((traj t.1).1 - η t.1 • s) - xStar) =
        Optimization.weightedNormSq (W t) ((traj t.1).1 - xStar) - 2 * η t.1 *
          ⟪Optimization.hadamardProd (traj (t.1 + 1)).2 s, (traj t.1).1 - xStar⟫_ℝ +
          2 * η t.1 * (η t.1 / 2 * Optimization.weightedNormSq (W t) s) by
        simp only [W, Optimization.weightedNormSq_diagonal, PiLp.inner_apply, Finset.mul_sum,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.inner_apply,
          Optimization.hadamardProd_apply, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring] at hne
    dsimp only [q, W] at hne ⊢
    rw [← sub_div, ← mul_le_mul_iff_right₀ (h2η t), mul_add, mul_div_cancel₀ _ (h2η t).ne']
    linarith
  have hsum_step := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hstep t
  rw [Finset.sum_add_distrib, fin_telescoping_sum_sub, Fin.val_zero] at hsum_step
  have hdiff_bd k i : ((traj k).1 i - xStar i) ^ 2 ≤ DInf ^ 2 := sq_le_sq.mpr
    (((Convex.abs_apply_le_lpNorm ENNReal.zero_lt_top _ i).trans (hX.lpNorm_sub_le
      (onlineStoSignSGDTrajFrom_mem hX hx₁ g η n k) hxStar)).trans (le_abs_self DInf))
  have hu0 : q 0 0 ≤ DInf ^ 2 * S 0 := by
    simp only [q, S, W, Fin.val_zero, zero_add, Optimization.weightedNormSq_diagonal,
      PiLp.sub_apply, mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left
      (hdiff_bd 0 i) (hG_nn 0 i)).trans_eq (mul_comm _ _)) (h2η 0).le
  have hmid (k : Fin m) : q k.succ k.succ.1 - q k.castSucc (k.castSucc.1 + 1) ≤
      DInf ^ 2 * (S k.succ - S k.castSucc) := by
    simp only [q, S, W, Optimization.weightedNormSq_diagonal, PiLp.sub_apply, Finset.sum_div,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Fin.val_succ, Fin.val_castSucc]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← div_mul_eq_mul_div, ← div_mul_eq_mul_div, ← sub_mul, mul_comm (DInf ^ 2)]
    exact mul_le_mul_of_nonneg_left (hdiff_bd (k.1 + 1) i) <| sub_nonneg.mpr <|
      (div_le_div_of_nonneg_left (hG_nn k.castSucc i) (h2η k.succ) (mul_le_mul_of_nonneg_left
        (hη_anti k.castSucc k.succ (Nat.le_succ _)) zero_le_two)).trans
        (div_le_div_of_nonneg_right (onlineStoSignSGDTrajFrom_G_mono X x₁ G₀ g η n
          (by simp) i) (h2η k.succ).le)
  have htel_le : q 0 0 + ∑ k : Fin m, (q k.succ k.succ.1 - q k.castSucc (k.castSucc.1 + 1)) -
      q (Fin.last m) ((Fin.last m).1 + 1) ≤ DInf ^ 2 / (2 * η m) * Convex.lpNorm 1 G_ub := by
    have htel_S : S 0 + ∑ k : Fin m, (S k.succ - S k.castSucc) = S (Fin.last m) :=
      sub_eq_zero.mp <| by simpa using (fin_telescoping_sum_sub m S S).symm
    refine (sub_le_self _ <| div_nonneg (Optimization.weightedNormSq_nonneg
      ((Optimization.diagonal_posSemidef_iff _).mpr (hG_nn _)) _) (h2η _).le).trans
      ((add_le_add hu0 (Finset.sum_le_sum fun k _ ↦ hmid k)).trans ?_)
    rw [← Finset.mul_sum, ← mul_add, htel_S]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
      hG_ub i) (h2η _).le) (sq_nonneg _)).trans_eq (by rw [hG_ub_l1, Fin.val_last]; ring)
  have hstep_sq_le : ∑ t : Fin (m + 1), (η t.1 / 2) * Optimization.weightedNormSq (W t)
        (stochasticSign (traj (t.1 + 1)).2 (g t.1) (n t.1)) ≤
      ((∑ t : Fin (m + 1), η t.1) / 2) * Convex.lpNorm 1 G_ub := by
    simp only [W, Optimization.weightedNormSq_diagonal, hG_ub_l1, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (mul_le_of_le_one_right (hG_nn t i) (stochasticSign_sq_le_one _ _ _ i)).trans
      ((onlineStoSignSGDTrajFrom_G_mono X x₁ G₀ g η n t.2 i).trans (hG_ub i)))
      (div_nonneg (hη_pos t).le zero_le_two)
  exact hsum_step.trans (by
    simpa only [Nat.add_sub_cancel] using (add_le_add htel_le hstep_sq_le).trans_eq (by ring))

theorem eta_sqrt_coeff_le {T : ℕ} (hT : 1 ≤ T) {DInf : ℝ} (hD : 0 < DInf) :
    let η : ℕ → ℝ := fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))
    (∀ t : Fin T, 0 < η t.1) ∧ (∀ s t : Fin T, s ≤ t → η t.1 ≤ η s.1) ∧
    DInf ^ 2 / (2 * η (T - 1)) + (∑ t : Fin T, η t.1) / 2 ≤ Real.sqrt 2 * DInf * Real.sqrt T := by
  intro η; refine ⟨fun _ ↦ div_pos hD (by positivity), fun s t hst ↦ div_le_div_of_nonneg_left
    hD.le (by positivity) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr hst) le_rfl) zero_le_two)), ?_⟩
  have hsum : (∑ t : Fin T, η t.1) / 2 ≤ Real.sqrt 2 / 2 * DInf * Real.sqrt T := by
    simp_rw [show ∀ t : Fin T, η t.1 = (DInf / Real.sqrt 2) * (1 / Real.sqrt ((t : ℝ) + 1)) from
      fun t ↦ by dsimp only [η]; rw [Real.sqrt_mul zero_le_two]; ring, ← Finset.mul_sum]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sum_one_div_sqrt_fin_le T hT
      ).trans (sub_le_self _ zero_le_one)) (by positivity)) zero_le_two).trans_eq
      (by field_simp; rw [Real.sq_sqrt zero_le_two])
  linarith [show DInf ^ 2 / (2 * η (T - 1)) = Real.sqrt 2 / 2 * DInf * Real.sqrt T by
    dsimp only [η]; rw [show ((T - 1 : ℕ) : ℝ) + 1 = T by rw [Nat.cast_sub hT]; ring,
      Real.sqrt_mul zero_le_two]; field_simp [hD.ne']]

theorem eta_const_coeff_eq {T : ℕ} (hT : 1 ≤ T) {DInf : ℝ} (hD : 0 < DInf) :
    let η : ℕ → ℝ := fun _ ↦ DInf / Real.sqrt T
    (∀ t : Fin T, 0 < η t.1) ∧ (∀ s t : Fin T, s ≤ t → η t.1 ≤ η s.1) ∧
    DInf ^ 2 / (2 * η (T - 1)) + (∑ t : Fin T, η t.1) / 2 = DInf * Real.sqrt T := by
  intro η; have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hT)
  refine ⟨fun _ ↦ div_pos hD (by positivity), fun _ _ _ ↦ le_rfl, ?_⟩
  dsimp only [η]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hD.ne', (Real.sqrt_pos.mpr hTpos).ne']; rw [Real.sq_sqrt hTpos.le]; ring

/-- Pointwise deterministic telescoping bound specialized to `η t = DInf / √(2(t + 1))`. -/
theorem onlineStoSignSGDTrajFrom_telescoping_sqrt {d T : ℕ} (hT : 1 ≤ T)
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf) (hD : 0 < DInf)
    {x₁ G₀ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X) (g n : ℕ → EuclideanSpace ℝ (Fin d))
    {G_ub : EuclideanSpace ℝ (Fin d)}
    (hG_ub : ∀ i : Fin d, (onlineStoSignSGDTrajFrom X x₁ G₀ g
      (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) n T).2 i ≤ G_ub i)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) :
    let η : ℕ → ℝ := fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))
    let traj := onlineStoSignSGDTrajFrom X x₁ G₀ g η n
    ∑ t : Fin T, ⟪Optimization.hadamardProd (traj (t.1 + 1)).2
        (stochasticSign (traj (t.1 + 1)).2 (g t.1) (n t.1)), (traj t.1).1 - xStar⟫_ℝ ≤
      Real.sqrt 2 * DInf * Convex.lpNorm 1 G_ub * Real.sqrt T := by
  intro η traj; obtain ⟨hpos, hanti, hcoeff⟩ := eta_sqrt_coeff_le hT hD
  exact ((onlineStoSignSGDTrajFrom_telescoping hT hX hx₁ g hpos hanti n hG_ub hxStar).trans
    (mul_le_mul_of_nonneg_right hcoeff (Convex.lpNorm_nonneg 1 G_ub))).trans_eq (by ring)

/-- Pointwise deterministic telescoping bound specialized to `η t = DInf / √T`. -/
theorem onlineStoSignSGDTrajFrom_telescoping_const {d T : ℕ} (hT : 1 ≤ T)
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf) (hD : 0 < DInf)
    {x₁ G₀ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X) (g n : ℕ → EuclideanSpace ℝ (Fin d))
    {G_ub : EuclideanSpace ℝ (Fin d)}
    (hG_ub : ∀ i : Fin d,
      (onlineStoSignSGDTrajFrom X x₁ G₀ g (fun _ ↦ DInf / Real.sqrt T) n T).2 i ≤ G_ub i)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) :
    let η : ℕ → ℝ := fun _ ↦ DInf / Real.sqrt T
    let traj := onlineStoSignSGDTrajFrom X x₁ G₀ g η n
    ∑ t : Fin T, ⟪Optimization.hadamardProd (traj (t.1 + 1)).2
        (stochasticSign (traj (t.1 + 1)).2 (g t.1) (n t.1)), (traj t.1).1 - xStar⟫_ℝ ≤
      DInf * Convex.lpNorm 1 G_ub * Real.sqrt T := by
  intro η traj; obtain ⟨hpos, hanti, hcoeff⟩ := eta_const_coeff_eq hT hD
  exact ((onlineStoSignSGDTrajFrom_telescoping hT hX hx₁ g hpos hanti n hG_ub hxStar).trans_eq
    (by rw [hcoeff])).trans_eq (by ring)

end Telescoping

end Papers.arxiv_2604_15416

end
