module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_22488.SparseCover
public import Papers.arxiv_2608_22488.Texp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Padded Decompositions in $\ell_\infty^d$ (Sections 1 & 2.3)

Unconditional formalization of the Conroy–Filtser (STOC 2025) neighborhood-cover-to-padded-
decomposition reduction (`main.tex:938-988`) and Theorem 1.3 (`thm:fast-padded-decom`,
`main.tex:464-467`) under standard Lean axioms.

## Main definitions

- `cfScore`, `activeRectIdx`, `cfWinner`, `cfPartition`: the Conroy–Filtser maximum-score
  partition induced by a rectangle neighborhood cover (`main.tex:964-979`).
- `fastPaddedRho`, `fastPaddedDecompSteps`: parameter choice $\rho = \ln\ln n / \ln n$ and
  real-RAM running time for Theorem 1.3 (`main.tex:987`).

## Main results

- `paddedDecomp_of_rectCover`: unconditional proof of the Conroy–Filtser reduction yielding a
  $(6\beta \ln(2 + 2s), \frac{1}{4\beta}, \Delta)$-padded decomposition from any rectangle
  $(\beta, s, \Delta)$-neighborhood cover using $\lambda = 2 \ln(2 + 2s)$.
- `thm_fast_padded_decom`: Theorem 1.3 (`thm:fast-padded-decom`, `main.tex:464-467`), achieving
  quality $O(\log n \cdot \log\log d)$ in real-RAM time $\tilde{O}(n d^2)$.
-/

public section

namespace Papers.arxiv_2608_22488

open MeasureTheory
open scoped ENNReal

/-! ### Conroy–Filtser maximum-score partition and unconditional proof (`main.tex:962-985`) -/

/-- Score $f_{C(R_i)}(x) = \delta_i \cdot (\Delta / \beta) + \partial_{C(R_i)}(x)$ for the
$i$-th rectangle in `rects` (`main.tex:966`). -/
noncomputable def cfScore {d : ℕ} (rects : List (AxisRect d)) (Δ β : ℝ) (ω : Fin rects.length → ℝ)
    (i : Fin rects.length) (x : LInfty d) : ℝ :=
  ω i * (Δ / β) + rects[i].boundaryDist x

/-- Indices of rectangles in `rects` containing `x`. -/
noncomputable def activeRectIdx {d : ℕ} (rects : List (AxisRect d)) (x : LInfty d) :
    Finset (Fin rects.length) := by
  classical
  exact Finset.univ.filter (fun i => x ∈ rects[i].toSet)

/-- Fast cluster selection scanning only the $\le s$ rectangles containing `x` (`main.tex:970-978`):
returns the smallest index in `activeRectIdx rects x` maximizing `cfScore`. -/
noncomputable def cfWinner {d : ℕ} (rects : List (AxisRect d)) (Δ β : ℝ)
    (ω : Fin rects.length → ℝ) (x : LInfty d) : Option (Fin rects.length) := by
  classical
  exact if hne : (activeRectIdx rects x).Nonempty then
    let vmax := (activeRectIdx rects x).sup' hne (fun i => cfScore rects Δ β ω i x)
    let winners := (activeRectIdx rects x).filter (fun i => cfScore rects Δ β ω i x = vmax)
    have hwin : winners.Nonempty := by
      obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hne (fun i => cfScore rects Δ β ω i x)
      exact ⟨i, Finset.mem_filter.2 ⟨hi, heq.symm⟩⟩
    some (winners.min' hwin)
  else none

/-- The Conroy–Filtser partition $\mathcal{P} = \{P_C\}_{C \in \mathcal{C}(\mathcal{R})}$ on a
finite dataset `X` (`main.tex:968`). -/
noncomputable def cfPartition {d : ℕ} (X : Finset (LInfty d)) (rects : List (AxisRect d))
    (Δ β : ℝ) (ω : Fin rects.length → ℝ) : MetricPartition ↥(X : Set (LInfty d)) :=
  MetricPartition.ofFun (fun x => cfWinner rects Δ β ω x.1)

theorem cfWinner_mem_active {d : ℕ} {rects : List (AxisRect d)} {Δ β : ℝ}
    {ω : Fin rects.length → ℝ} {x : LInfty d} {i : Fin rects.length}
    (h : cfWinner rects Δ β ω x = some i) : x ∈ rects[i].toSet := by
  classical
  unfold cfWinner at h
  split_ifs at h with hne
  · simp only [Option.some.injEq] at h
    set vmax := (activeRectIdx rects x).sup' hne (fun j => cfScore rects Δ β ω j x)
    set winners := (activeRectIdx rects x).filter (fun j => cfScore rects Δ β ω j x = vmax)
    have hwin : winners.Nonempty := by
      obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup' hne (fun j => cfScore rects Δ β ω j x)
      exact ⟨k, Finset.mem_filter.2 ⟨hk, heq.symm⟩⟩
    have hi_win : i ∈ winners := h ▸ Finset.min'_mem winners hwin
    have hmem : i ∈ activeRectIdx rects x := (Finset.mem_filter.1 hi_win).1
    exact (Finset.mem_filter.1 hmem).2

theorem cfWinner_eq_of_strict_max {d : ℕ} {rects : List (AxisRect d)} {Δ β : ℝ}
    {ω : Fin rects.length → ℝ} {x : LInfty d} {i : Fin rects.length}
    (hi : x ∈ rects[i].toSet)
    (hmax : ∀ j : Fin rects.length, j ≠ i →
      cfScore rects Δ β ω j x < cfScore rects Δ β ω i x) :
    cfWinner rects Δ β ω x = some i := by
  classical
  have hi_act : i ∈ activeRectIdx rects x :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
  have hne : (activeRectIdx rects x).Nonempty := ⟨i, hi_act⟩
  unfold cfWinner
  simp only [hne, ↓reduceDIte]
  congr 1
  set vmax := (activeRectIdx rects x).sup' hne (fun j => cfScore rects Δ β ω j x)
  have hvmax_eq : vmax = cfScore rects Δ β ω i x := by
    apply le_antisymm
    · refine Finset.sup'_le hne _ (fun j _ => ?_)
      by_cases hji : j = i
      · subst hji; exact le_rfl
      · exact (hmax j hji).le
    · exact Finset.le_sup' (f := fun j => cfScore rects Δ β ω j x) hi_act
  set winners := (activeRectIdx rects x).filter (fun j => cfScore rects Δ β ω j x = vmax)
  have hwin_eq : winners = {i} := by
    ext j
    simp only [winners, Finset.mem_filter, Finset.mem_singleton, hvmax_eq]
    constructor
    · rintro ⟨_, heq⟩
      by_contra hne_ji
      linarith [hmax j hne_ji]
    · rintro rfl
      exact ⟨hi_act, rfl⟩
  have hwin_ne : winners.Nonempty := ⟨i, by rw [hwin_eq]; exact Finset.mem_singleton_self i⟩
  have hmem : winners.min' hwin_ne ∈ ({i} : Finset (Fin rects.length)) :=
    hwin_eq ▸ Finset.min'_mem winners hwin_ne
  exact Finset.mem_singleton.1 hmem

theorem cfPartition_isBounded {d : ℕ} {X : Finset (LInfty d)} {rects : List (AxisRect d)}
    {Δ β : ℝ} (_hΔ : 0 ≤ Δ) (hdiam : ∀ R ∈ rects, R.width ≤ Δ)
    (hcov : ∀ x ∈ X, ∃ R ∈ rects, x ∈ R.toSet) (ω : Fin rects.length → ℝ) :
    (cfPartition X rects Δ β ω).IsBounded Δ := by
  rw [MetricPartition.isBounded_iff]
  intro x y hsame
  rw [cfPartition, MetricPartition.sameCluster_ofFun] at hsame
  cases hwx : cfWinner rects Δ β ω x.1 with
  | none =>
    exfalso
    obtain ⟨R, hR, hxR⟩ := hcov x.1 x.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hR
    have hne : (activeRectIdx rects x.1).Nonempty :=
      ⟨⟨i, hi⟩, by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hxR⟩⟩
    unfold cfWinner at hwx
    simp only [hne, ↓reduceDIte] at hwx
    cases hwx
  | some i =>
    have hwy : cfWinner rects Δ β ω y.1 = some i := hsame.symm.trans hwx
    have hxR := cfWinner_mem_active hwx
    have hyR := cfWinner_mem_active hwy
    exact (AxisRect.dist_le_width hxR hyR).trans (hdiam _ (List.getElem_mem i.2))


/-- Off-diagonal score tie `{ω | score ω i x = score ω j x}` ($i \neq j$) has measure $0$. -/
private theorem texpPiMeasure_tie_zero {d : ℕ} {rects : List (AxisRect d)} {Δ β lam : ℝ}
    (hΔ : 0 < Δ) (hβ : 0 < β) (hlam : 0 < lam) (x : LInfty d)
    {i j : Fin rects.length} (hij : i ≠ j) :
    texpPiMeasure rects.length lam
      {ω | cfScore rects Δ β ω i x = cfScore rects Δ β ω j x} = 0 := by
  have := isProbabilityMeasure_texpMeasure hlam
  cases rects with
  | nil => exact Fin.elim0 i
  | cons R0 rest =>
    let rects := R0 :: rest
    let m := rest.length
    have := isProbabilityMeasure_texpPiMeasure m hlam
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp : MeasurePreserving e (texpPiMeasure (m + 1) lam)
        ((texpMeasure lam).prod (texpPiMeasure m lam)) := by
      rw [texpPiMeasure_eq_pi, texpPiMeasure_eq_pi]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => texpMeasure lam) i
    set E : Set (Fin (m + 1) → ℝ) :=
      {ω | cfScore rects Δ β ω i x = cfScore rects Δ β ω j x}
    have hE_meas : MeasurableSet E := by
      refine measurableSet_eq_fun ?_ ?_
      · exact ((measurable_pi_apply i).mul_const _).add measurable_const
      · exact ((measurable_pi_apply j).mul_const _).add measurable_const
    let E' : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' E
    have hE'_meas : MeasurableSet E' := hE_meas.preimage e.symm.measurable
    have hμE : texpPiMeasure (m + 1) lam E =
        ((texpMeasure lam).prod (texpPiMeasure m lam)) E' := by
      rw [← hmp.measure_preimage hE'_meas.nullMeasurableSet]
      congr 1; ext ω; simp [E', e]
    change texpPiMeasure (m + 1) lam E = 0
    rw [hμE, Measure.prod_apply_symm hE'_meas]
    have hzero : ∀ ω' : Fin m → ℝ, texpMeasure lam ((Prod.mk · ω') ⁻¹' E') = 0 := by
      intro ω'
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
      set c : ℝ := (ω' j' * (Δ / β) + rects[i.succAbove j'].boundaryDist x -
        rects[i].boundaryDist x) / (Δ / β)
      have hsub : (Prod.mk · ω') ⁻¹' E' ⊆ {c} := by
        intro z hz
        simp only [Set.mem_preimage, E', e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, E, Set.mem_ofPred_eq, cfScore, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove] at hz
        simp only [Set.mem_singleton_iff, c]
        have hdb : (Δ / β) ≠ 0 := (div_pos hΔ hβ).ne'
        exact eq_div_of_mul_eq hdb (by linarith)
      exact measure_mono_null hsub (texpMeasure_singleton lam c)
    simp [hzero]

/-- Elementary exponential algebra for the Conroy–Filtser padding probability lower bound:
for $s \ge 1$, $\beta > 0$, $\gamma \in [0, \frac{1}{4\beta}]$, $\lambda = 2\ln(2 + 2s)$, and
$a = 2\beta\gamma \le \frac{1}{2}$,
$$e^{-6\beta \ln(2+2s)\gamma} \le e^{-\lambda a} -
  s \cdot \frac{e^{-\lambda}(1 - e^{-\lambda a})}{1 - e^{-\lambda}}.$$ -/
private theorem paddedDecomp_exp_ineq {s : ℕ} (hs : 1 ≤ s) {β γ : ℝ}
    (hβ : 0 < β) (hγ0 : 0 ≤ γ) (hγδ : γ ≤ 1 / (4 * β)) :
    let lam := 2 * Real.log (2 + 2 * (s : ℝ))
    let a := 2 * β * γ
    let pen := Real.exp (-lam) * (1 - Real.exp (-(lam * a))) / (1 - Real.exp (-lam))
    Real.exp (-(6 * β * Real.log (2 + 2 * (s : ℝ)) * γ)) ≤
      Real.exp (-(lam * a)) - (s : ℝ) * pen := by
  set lam : ℝ := 2 * Real.log (2 + 2 * (s : ℝ))
  set a : ℝ := 2 * β * γ
  set pen : ℝ := Real.exp (-lam) * (1 - Real.exp (-(lam * a))) / (1 - Real.exp (-lam))
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlog_pos : 0 < Real.log (2 + 2 * (s : ℝ)) := Real.log_pos (by linarith)
  have hlam : 0 < lam := by positivity
  have ha0 : 0 ≤ a := by positivity
  have ha_half : a ≤ 1 / 2 := by
    have h1 : β * γ ≤ β * (1 / (4 * β)) := mul_le_mul_of_nonneg_left hγδ hβ.le
    have h2 : β * (1 / (4 * β)) = 1 / 4 := by field_simp [hβ.ne']
    linarith
  have hexp_half : Real.exp (-(lam / 2)) = 1 / (2 + 2 * (s : ℝ)) := by
    have : -(lam / 2) = -Real.log (2 + 2 * (s : ℝ)) := by simp only [lam]; ring
    rw [this, Real.exp_neg, Real.exp_log (by linarith), one_div]
  have hexp_full : Real.exp (-lam) = 1 / (2 + 2 * (s : ℝ)) ^ 2 := by
    have : -lam = -(lam / 2) + -(lam / 2) := by ring
    rw [this, Real.exp_add, hexp_half]
    have hpos2 : (2 + 2 * (s : ℝ)) ≠ 0 := by linarith
    field_simp [hpos2]
  have hfactor : Real.exp (-lam) ≤ Real.exp (-(lam * a)) * Real.exp (-(lam / 2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hratio : (s : ℝ) * Real.exp (-(lam / 2)) / (1 - Real.exp (-lam)) ≤ 1 / 2 := by
    rw [hexp_half, hexp_full]
    have hpos2 : (0 : ℝ) < 2 + 2 * (s : ℝ) := by linarith
    have hden2 : 0 < 1 - 1 / (2 + 2 * (s : ℝ)) ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    rw [div_le_iff₀ hden2]
    field_simp [hpos2.ne']
    nlinarith
  have h1m_nn : 0 ≤ 1 - Real.exp (-(lam * a)) := by
    have : Real.exp (-(lam * a)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    linarith
  have hspen_le : (s : ℝ) * pen ≤
      (1 / 2) * Real.exp (-(lam * a)) * (1 - Real.exp (-(lam * a))) := by
    have h1 : (s : ℝ) * pen =
        ((s : ℝ) * Real.exp (-lam) / (1 - Real.exp (-lam))) *
          (1 - Real.exp (-(lam * a))) := by
      simp only [pen]; ring
    rw [h1]
    have h2 : (s : ℝ) * Real.exp (-lam) / (1 - Real.exp (-lam)) ≤
        (1 / 2) * Real.exp (-(lam * a)) := by
      calc (s : ℝ) * Real.exp (-lam) / (1 - Real.exp (-lam))
          ≤ (s : ℝ) * (Real.exp (-(lam * a)) * Real.exp (-(lam / 2))) /
              (1 - Real.exp (-lam)) := by
            apply div_le_div_of_nonneg_right _ (one_sub_exp_neg_pos hlam).le
            exact mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg s)
        _ = Real.exp (-(lam * a)) *
              ((s : ℝ) * Real.exp (-(lam / 2)) / (1 - Real.exp (-lam))) := by ring
        _ ≤ Real.exp (-(lam * a)) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
        _ = (1 / 2) * Real.exp (-(lam * a)) := by ring
    calc ((s : ℝ) * Real.exp (-lam) / (1 - Real.exp (-lam))) * (1 - Real.exp (-(lam * a)))
        ≤ ((1 / 2) * Real.exp (-(lam * a))) * (1 - Real.exp (-(lam * a))) :=
          mul_le_mul_of_nonneg_right h2 h1m_nn
      _ = (1 / 2) * Real.exp (-(lam * a)) * (1 - Real.exp (-(lam * a))) := by ring
  have hamgm : Real.exp (-(lam * a / 2)) ≤ (1 + Real.exp (-(lam * a))) / 2 := by
    have hsq : Real.exp (-(lam * a)) = Real.exp (-(lam * a / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    nlinarith [sq_nonneg (1 - Real.exp (-(lam * a / 2)))]
  have hexp_eq : -(6 * β * Real.log (2 + 2 * (s : ℝ)) * γ) =
      -(lam * a) + -(lam * a / 2) := by
    simp only [lam, a]; ring
  rw [hexp_eq, Real.exp_add]
  have hmul := mul_le_mul_of_nonneg_left hamgm (Real.exp_pos (-(lam * a))).le
  linarith

/-- Unconditional Conroy–Filtser (STOC 2025) reduction (`main.tex:938-985`):
given any finite rectangle collection `rects` in $\ell_\infty^d$ ($d \ge 1$) of width $\le \Delta$
covering $B_\infty(x, \Delta / \beta)$ for all $x \in X$ with point sparsity $\le s$ ($s \ge 1$),
sampling i.i.d. $\delta_R \sim \mathrm{Texp}(2 \ln(2 + 2s))$ yields a
$(6\beta \ln(2 + 2s), \frac{1}{4\beta}, \Delta)$-padded decomposition of $X$. -/
theorem paddedDecomp_of_rectCover {d : ℕ} (hd : 0 < d) (X : Finset (LInfty d))
    (rects : List (AxisRect d)) {Δ β : ℝ} {s : ℕ}
    (hΔ : 0 < Δ) (hβ : 0 < β) (hs : 1 ≤ s)
    (hdiam : ∀ R ∈ rects, R.width ≤ Δ)
    (hcov : ∀ x ∈ X, ∃ R ∈ rects, Metric.closedBall x (Δ / β) ⊆ R.toSet)
    (hsp : ∀ x ∈ X, Nat.card {i : Fin rects.length // x ∈ rects[i].toSet} ≤ s) :
    let lam := 2 * Real.log (2 + 2 * (s : ℝ))
    IsPaddedDecomp (texpPiMeasure rects.length lam) (cfPartition X rects Δ β)
      (6 * β * Real.log (2 + 2 * (s : ℝ))) (1 / (4 * β)) Δ := by
  classical
  set lam : ℝ := 2 * Real.log (2 + 2 * (s : ℝ))
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h2s_gt : (1 : ℝ) < 2 + 2 * (s : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (2 + 2 * (s : ℝ)) := Real.log_pos h2s_gt
  have hlam : 0 < lam := by positivity
  have := isProbabilityMeasure_texpMeasure hlam
  have := isProbabilityMeasure_texpPiMeasure rects.length hlam
  set μ := texpPiMeasure rects.length lam
  have hcov_pt : ∀ x ∈ X, ∃ R ∈ rects, x ∈ R.toSet := by
    intro x hx
    obtain ⟨R, hR, hball⟩ := hcov x hx
    exact ⟨R, hR, hball (Metric.mem_closedBall_self (div_nonneg hΔ.le hβ.le))⟩
  have hmeas_winner : ∀ (x : LInfty d) (i : Fin rects.length),
      MeasurableSet {ω : Fin rects.length → ℝ | cfWinner rects Δ β ω x = some i} := by
    intro x i
    unfold cfWinner
    split_ifs with hne
    · have heq : {ω : Fin rects.length → ℝ |
          some (((activeRectIdx rects x).filter (fun j =>
            cfScore rects Δ β ω j x =
              (activeRectIdx rects x).sup' hne (fun k => cfScore rects Δ β ω k x))).min'
              (by
                obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' hne
                  (fun k => cfScore rects Δ β ω k x)
                exact ⟨k, Finset.mem_filter.2 ⟨hk, hkeq.symm⟩⟩)) =
          some i} =
          if hi : i ∈ activeRectIdx rects x then
            (⋂ j ∈ activeRectIdx rects x,
              {ω | cfScore rects Δ β ω j x ≤ cfScore rects Δ β ω i x}) ∩
            (⋂ j ∈ activeRectIdx rects x,
              if j < i then {ω | cfScore rects Δ β ω j x < cfScore rects Δ β ω i x}
              else Set.univ)
          else ∅ := by
        ext ω
        simp only [Option.some.injEq]
        split_ifs with hi
        · set vmax := (activeRectIdx rects x).sup' hne (fun k => cfScore rects Δ β ω k x)
          set winners := (activeRectIdx rects x).filter (fun j => cfScore rects Δ β ω j x = vmax)
          have hwin_ne : winners.Nonempty := by
            obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' hne
              (fun k => cfScore rects Δ β ω k x)
            exact ⟨k, Finset.mem_filter.2 ⟨hk, hkeq.symm⟩⟩
          simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
          constructor
          · intro hmin
            have hi_win : i ∈ winners := hmin ▸ Finset.min'_mem winners hwin_ne
            have hi_max : cfScore rects Δ β ω i x = vmax := (Finset.mem_filter.1 hi_win).2
            refine ⟨fun j hj => hi_max ▸ Finset.le_sup' (f := fun k => cfScore rects Δ β ω k x) hj,
              fun j hj => ?_⟩
            split_ifs with hjlt
            · by_contra hge
              have hge' : cfScore rects Δ β ω i x ≤ cfScore rects Δ β ω j x := not_lt.1 hge
              have hj_le : cfScore rects Δ β ω j x ≤ vmax :=
                Finset.le_sup' (f := fun k => cfScore rects Δ β ω k x) hj
              have hj_eq : cfScore rects Δ β ω j x = vmax := le_antisymm hj_le (hi_max ▸ hge')
              have hj_win : j ∈ winners := Finset.mem_filter.2 ⟨hj, hj_eq⟩
              have hle : i ≤ j := hmin ▸ Finset.min'_le winners j hj_win
              exact not_lt.2 hle hjlt
            · trivial
          · rintro ⟨hle_all, hlt_prev⟩
            have hi_max : cfScore rects Δ β ω i x = vmax :=
              le_antisymm (Finset.le_sup' (f := fun k => cfScore rects Δ β ω k x) hi)
                (Finset.sup'_le hne _ hle_all)
            have hi_win : i ∈ winners := Finset.mem_filter.2 ⟨hi, hi_max⟩
            apply le_antisymm (Finset.min'_le winners i hi_win)
            refine Finset.le_min' winners hwin_ne i (fun j hj => ?_)
            by_contra hlt
            push Not at hlt
            have hj_act : j ∈ activeRectIdx rects x := (Finset.mem_filter.1 hj).1
            have hj_eq : cfScore rects Δ β ω j x = vmax := (Finset.mem_filter.1 hj).2
            have hstrict := hlt_prev j hj_act
            rw [ite_eq_left_iff.2 (fun h => absurd hlt h)] at hstrict
            simp only [Set.mem_ofPred_eq] at hstrict
            linarith
        · simp only [Set.mem_empty_iff_false, iff_false]
          intro hmin
          have hi_win := hmin ▸ Finset.min'_mem _ _
          exact hi (Finset.mem_filter.1 hi_win).1
      rw [heq]
      split_ifs
      · refine (Finset.measurableSet_biInter _ (fun j _ => ?_)).inter
          (Finset.measurableSet_biInter _ (fun j _ => ?_))
        · exact measurableSet_le (((measurable_pi_apply j).mul_const _).add measurable_const)
            (((measurable_pi_apply i).mul_const _).add measurable_const)
        · split_ifs
          · exact measurableSet_lt (((measurable_pi_apply j).mul_const _).add measurable_const)
              (((measurable_pi_apply i).mul_const _).add measurable_const)
          · exact MeasurableSet.univ
      · exact MeasurableSet.empty
    · simp
  have hmeas_same : ∀ x y : ↥(X : Set (LInfty d)),
      MeasurableSet {ω | (cfPartition X rects Δ β ω).sameCluster x y} := by
    intro x y
    have heq : {ω | (cfPartition X rects Δ β ω).sameCluster x y} =
        ⋃ i : Fin rects.length,
          {ω | cfWinner rects Δ β ω x.1 = some i} ∩ {ω | cfWinner rects Δ β ω y.1 = some i} := by
      ext ω
      simp only [cfPartition, MetricPartition.sameCluster_ofFun, Set.mem_ofPred_eq,
        Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        cases hwx : cfWinner rects Δ β ω x.1 with
        | none =>
          exfalso
          obtain ⟨R, hR, hxR⟩ := hcov_pt x.1 x.2
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hR
          have hne : (activeRectIdx rects x.1).Nonempty :=
            ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxR⟩⟩
          unfold cfWinner at hwx
          simp only [hne, ↓reduceDIte] at hwx
          cases hwx
        | some i => exact ⟨i, rfl, h.symm.trans hwx⟩
      · rintro ⟨i, hx, hy⟩; rw [hx, hy]
    rw [heq]
    exact MeasurableSet.iUnion (fun i => (hmeas_winner x.1 i).inter (hmeas_winner y.1 i))
  refine ⟨hΔ, by positivity, cfPartition_isBounded hΔ.le hdiam hcov_pt, ?_, ?_⟩
  · -- Measurability of padding event (finite intersection over `y ∈ X`).
    intro x γ _
    have heq : {ω | Metric.closedBall x (γ * Δ) ⊆ (cfPartition X rects Δ β ω).cluster x} =
        ⋂ y : ↥(X : Set (LInfty d)),
          if dist y x ≤ γ * Δ then {ω | (cfPartition X rects Δ β ω).sameCluster x y}
          else Set.univ := by
      ext ω
      simp only [MetricPartition.closedBall_subset_cluster_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' (fun y => ?_)
      split_ifs with hy
      · simp [hy]
      · simp [hy]
    rw [heq]
    exact MeasurableSet.iInter (fun y => by
      split_ifs
      · exact hmeas_same x y
      · exact MeasurableSet.univ)
  · -- Padding probability lower bound.
    intro x γ hγ
    have hγ0 : 0 ≤ γ := hγ.1
    have hγδ : γ ≤ 1 / (4 * β) := hγ.2
    set r : ℝ := γ * Δ
    set a : ℝ := 2 * β * γ
    have hr0 : 0 ≤ r := mul_nonneg hγ0 hΔ.le
    have ha0 : 0 ≤ a := by positivity
    have ha_half : a ≤ 1 / 2 := by
      dsimp only [a]
      have h1 : β * γ ≤ 1 / 4 := by
        have hmul := mul_le_mul_of_nonneg_left hγδ hβ.le
        have heq : β * (1 / (4 * β)) = 1 / 4 := by field_simp [hβ.ne']
        linarith
      linarith
    have ha1 : a ≤ 1 := by linarith
    -- Case split on `rects.length`.
    rcases Nat.eq_zero_or_pos rects.length with hm | hlen_pos
    · exfalso
      obtain ⟨R, hR, _⟩ := hcov_pt x.1 x.2
      have : rects = [] := List.eq_nil_of_length_eq_zero hm
      subst this; simp at hR
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlen_pos) with hlen1 | hlen2
      · -- Only 1 rectangle covers everything in X.
        have hm : rects.length = 1 := hlen1.symm
        have hall : ∀ ω, Metric.closedBall x r ⊆ (cfPartition X rects Δ β ω).cluster x := by
          intro ω y _
          rw [cfPartition, MetricPartition.mem_cluster_iff, MetricPartition.sameCluster_ofFun]
          obtain ⟨R1, hR1, hx1⟩ := hcov_pt x.1 x.2
          obtain ⟨R2, hR2, hy2⟩ := hcov_pt y.1 y.2
          let i0 : Fin rects.length := ⟨0, hm ▸ Nat.zero_lt_one⟩
          have hx0 : x.1 ∈ rects[i0].toSet := by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hR1
            have hj0 : j = 0 := by omega
            subst hj0; exact hx1
          have hy0 : y.1 ∈ rects[i0].toSet := by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hR2
            have hj0 : j = 0 := by omega
            subst hj0; exact hy2
          rw [cfWinner_eq_of_strict_max hx0 (fun j hj => absurd (Fin.ext (by omega)) hj),
            cfWinner_eq_of_strict_max hy0 (fun j hj => absurd (Fin.ext (by omega)) hj)]
        have hset : {ω : Fin rects.length → ℝ |
            Metric.closedBall x r ⊆ (cfPartition X rects Δ β ω).cluster x} = Set.univ := by
          ext ω; simp [hall ω]
        rw [hset, probReal_univ]
        rw [Real.exp_le_one_iff]
        have : 0 ≤ 6 * β * Real.log (2 + 2 * (s : ℝ)) * γ := by positivity
        linarith
      · -- General case: `rects.length = k + 2 ≥ 2`.
        let k := rects.length - 2
        let n := k + 1
        have hlen : rects.length = n + 1 := by omega
        -- Define strict-winner events `W i` and margin-winner events `E i` for `i : Fin
        -- rects.length`.
        let box : Set (Fin rects.length → ℝ) := {ω | ∀ j, ω j ∈ Set.Ico (0 : ℝ) 1}
        let W : Fin rects.length → Set (Fin rects.length → ℝ) := fun i =>
          {ω | ω ∈ box ∧ ∀ j ≠ i, cfScore rects Δ β ω j x.1 < cfScore rects Δ β ω i x.1}
        let E : Fin rects.length → Set (Fin rects.length → ℝ) := fun i =>
          {ω | ω ∈ box ∧ ∀ j ≠ i, cfScore rects Δ β ω j x.1 + 2 * r < cfScore rects Δ β ω i x.1}
        -- Step 1: Every `E i` (for `i ∈ activeRectIdx rects x.1`) implies `closedBall x r ⊆ cluster
        -- x`.
        have hE_sub : ∀ i ∈ activeRectIdx rects x.1,
            E i ⊆ {ω | Metric.closedBall x r ⊆ (cfPartition X rects Δ β ω).cluster x} := by
          intro i hi_act ω hω y hy
          have hi_mem : x.1 ∈ rects[i].toSet := (Finset.mem_filter.1 hi_act).2
          have hω_box : ∀ j, ω j ∈ Set.Ico (0 : ℝ) 1 := hω.1
          have hω_gap : ∀ j ≠ i, cfScore rects Δ β ω j x.1 + 2 * r < cfScore rects Δ β ω i x.1 :=
            hω.2
          have hwx : cfWinner rects Δ β ω x.1 = some i :=
            cfWinner_eq_of_strict_max hi_mem (fun j hj => by linarith [hω_gap j hj])
          have hscore_y : ∀ j ≠ i, cfScore rects Δ β ω j y.1 < cfScore rects Δ β ω i y.1 := by
            intro j hj
            have hlip_i := (abs_le.1 (AxisRect.abs_boundaryDist_sub_le rects[i] y.1 x.1)).1
            have hlip_j := (abs_le.1 (AxisRect.abs_boundaryDist_sub_le rects[j] y.1 x.1)).2
            have hdyx : dist y.1 x.1 ≤ r := hy
            have hg := hω_gap j hj
            simp only [cfScore] at hg ⊢
            linarith
          -- Prove `y.1 ∈ rects[i].toSet` using covering of `y`.
          have hy_mem : y.1 ∈ rects[i].toSet := by
            by_contra hnot
            obtain ⟨R0, hR0, hball0⟩ := hcov y.1 y.2
            obtain ⟨j0, hj0, rfl⟩ := List.mem_iff_getElem.1 hR0
            let j0f : Fin rects.length := ⟨j0, hj0⟩
            have hbd0 : Δ / β ≤ rects[j0f].boundaryDist y.1 :=
              AxisRect.le_boundaryDist_of_closedBall_subset hd (div_nonneg hΔ.le hβ.le) hball0
            have hsc0 : Δ / β ≤ cfScore rects Δ β ω j0f y.1 := by
              simp only [cfScore]
              have h0 : 0 ≤ ω j0f * (Δ / β) :=
                mul_nonneg (hω_box j0f).1 (div_nonneg hΔ.le hβ.le)
              linarith
            have hbdi : rects[i].boundaryDist y.1 = 0 :=
              AxisRect.boundaryDist_eq_zero_of_notMem hnot
            have hsci : cfScore rects Δ β ω i y.1 < Δ / β := by
              simp only [cfScore, hbdi, add_zero]
              have hlt1 : ω i < 1 := (hω_box i).2
              nlinarith [div_pos hΔ hβ]
            by_cases heq : j0f = i
            · rw [heq] at hsc0; linarith
            · linarith [hscore_y j0f heq]
          have hwy : cfWinner rects Δ β ω y.1 = some i :=
            cfWinner_eq_of_strict_max hy_mem hscore_y
          rw [cfPartition, MetricPartition.mem_cluster_iff, MetricPartition.sameCluster_ofFun,
            hwx, hwy]
        -- Step 2: Fubini shift inequality `μ.real (E i) ≥ e^{-λa} μ.real (W i) - penalty`.
        have hFubini : ∀ i : Fin rects.length, MeasurableSet (E i) ∧ MeasurableSet (W i) ∧
            Real.exp (-(lam * a)) * μ.real (W i) -
              Real.exp (-lam) * (1 - Real.exp (-(lam * a))) / (1 - Real.exp (-lam)) ≤
              μ.real (E i) := by
          intro i
          -- Transport `Fin rects.length` to `Fin (n + 1)` via `hm : rects.length = n + 1`.
          let i' : Fin (n + 1) := i.cast hlen
          have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
            Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.succ_pos k⟩⟩
          let gW : (Fin n → ℝ) → ℝ := fun ω' =>
            (Finset.univ.sup' hne_fin (fun j : Fin n =>
              ω' j * (Δ / β) + rects[(i'.succAbove j).cast hlen.symm].boundaryDist x.1) -
              rects[i].boundaryDist x.1) / (Δ / β)
          let gE : (Fin n → ℝ) → ℝ := fun ω' => gW ω' + a
          have hgW_meas : Measurable gW := by
            have hsup : Measurable (fun ω' : Fin n → ℝ => Finset.univ.sup' hne_fin (fun j : Fin n =>
                ω' j * (Δ / β) + rects[(i'.succAbove j).cast hlen.symm].boundaryDist x.1)) := by
              have h := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin n))) hne_fin
                (f := fun j (ω' : Fin n → ℝ) =>
                  ω' j * (Δ / β) + rects[(i'.succAbove j).cast hlen.symm].boundaryDist x.1)
                (fun j _ => ((measurable_pi_apply j).mul_const _).add measurable_const)
              convert h using 1
              ext ω'; simp [Finset.sup'_apply]
            exact (hsup.sub measurable_const).div_const _
          have hgE_meas : Measurable gE := hgW_meas.add measurable_const
          have hW_fub := texpPiMeasure_piFinSuccAbove_threshold hlam i' gW hgW_meas
          have hE_fub := texpPiMeasure_piFinSuccAbove_threshold hlam i' gE hgE_meas
          -- Identify `W i` and `E i` via `Fin.cast hlen` equivalence.
          let castEq : (Fin rects.length → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
            MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hlen)
          have hcast_apply : ∀ (ω : Fin rects.length → ℝ) (k : Fin (n + 1)),
              castEq ω k = ω (k.cast hlen.symm) := fun ω k => by
            change Equiv.piCongrLeft (fun _ => ℝ) (finCongr hlen) ω k = ω (k.cast hlen.symm)
            have hk : k = (finCongr hlen) (k.cast hlen.symm) := by ext; rfl
            conv_lhs => rw [hk, Equiv.piCongrLeft_apply_apply]
          have hcast_mp : MeasurePreserving castEq μ (texpPiMeasure (n + 1) lam) := by
            change MeasurePreserving castEq
              (texpPiMeasure rects.length lam) (texpPiMeasure (n + 1) lam)
            rw [texpPiMeasure_eq_pi, texpPiMeasure_eq_pi]
            exact measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => texpMeasure lam)
              (finCongr hlen)
          have hW_pre : W i = castEq ⁻¹' {ω | (∀ j, ω j ∈ Set.Ico (0 : ℝ) 1) ∧
              gW (i'.removeNth ω) < ω i'} := by
            ext ω
            simp only [W, box, Set.mem_ofPred_eq, Set.mem_preimage]
            have hbox_iff : (∀ j : Fin rects.length, ω j ∈ Set.Ico (0 : ℝ) 1) ↔
                (∀ j : Fin (n + 1), castEq ω j ∈ Set.Ico (0 : ℝ) 1) := by
              constructor
              · intro h j; rw [hcast_apply]; exact h (j.cast hlen.symm)
              · intro h j
                have hj := h (j.cast hlen)
                rw [hcast_apply] at hj
                simpa using hj
            have hlt_iff : (∀ j ≠ i, cfScore rects Δ β ω j x.1 < cfScore rects Δ β ω i x.1) ↔
                gW (i'.removeNth (castEq ω)) < castEq ω i' := by
              have hdb : 0 < Δ / β := div_pos hΔ hβ
              have hi_val : castEq ω i' = ω i := by
                rw [hcast_apply]; simp [i']
              rw [hi_val]
              dsimp only [gW]
              rw [div_lt_iff₀ hdb, sub_lt_iff_lt_add, Finset.sup'_lt_iff hne_fin]
              constructor
              · intro hall j _
                have hne_ji : (i'.succAbove j).cast hlen.symm ≠ i := by
                  intro h
                  have h' : i'.succAbove j = i' := by
                    simpa [i'] using congrArg (Fin.cast hlen) h
                  exact Fin.succAbove_ne i' j h'
                have hj_val : i'.removeNth (castEq ω) j = ω ((i'.succAbove j).cast hlen.symm) := by
                  simpa [Fin.removeNth] using hcast_apply ω (i'.succAbove j)
                rw [hj_val]
                exact hall _ hne_ji
              · intro hall j hji
                have hji' : j.cast hlen ≠ i' := by
                  intro h; exact hji (by simpa [i'] using congrArg (Fin.cast hlen.symm) h)
                obtain ⟨j0, hj0⟩ := Fin.exists_succAbove_eq hji'
                have hspec := hall j0 (Finset.mem_univ j0)
                have hcast_eq : (i'.succAbove j0).cast hlen.symm = j := by
                  rw [hj0]; simp
                have hj_val : i'.removeNth (castEq ω) j0 = ω j := by
                  rw [Fin.removeNth, hcast_apply, hcast_eq]
                have hbd_eq : rects[(i'.succAbove j0).cast hlen.symm].boundaryDist x.1 =
                    rects[j].boundaryDist x.1 := by
                  congr 1; exact congrArg (fun idx : Fin rects.length => rects[idx]) hcast_eq
                rw [hj_val, hbd_eq] at hspec
                exact hspec
            rw [hbox_iff, hlt_iff]
          have hE_pre : E i = castEq ⁻¹' {ω | (∀ j, ω j ∈ Set.Ico (0 : ℝ) 1) ∧
              gE (i'.removeNth ω) < ω i'} := by
            ext ω
            simp only [E, box, Set.mem_ofPred_eq, Set.mem_preimage]
            have hbox_iff : (∀ j : Fin rects.length, ω j ∈ Set.Ico (0 : ℝ) 1) ↔
                (∀ j : Fin (n + 1), castEq ω j ∈ Set.Ico (0 : ℝ) 1) := by
              constructor
              · intro h j; rw [hcast_apply]; exact h (j.cast hlen.symm)
              · intro h j
                have hj := h (j.cast hlen)
                rw [hcast_apply] at hj
                simpa using hj
            have hlt_iff : (∀ j ≠ i,
                  cfScore rects Δ β ω j x.1 + 2 * r < cfScore rects Δ β ω i x.1) ↔
                gE (i'.removeNth (castEq ω)) < castEq ω i' := by
              have hdb : 0 < Δ / β := div_pos hΔ hβ
              have hi_val : castEq ω i' = ω i := by rw [hcast_apply]; simp [i']
              rw [hi_val]
              dsimp only [gE, gW]
              have ha_db : a * (Δ / β) = 2 * r := by
                simp only [a, r]; field_simp [hβ.ne']
              rw [← lt_sub_iff_add_lt, div_lt_iff₀ hdb, sub_lt_iff_lt_add,
                Finset.sup'_lt_iff hne_fin]
              constructor
              · intro hall j _
                have hne_ji : (i'.succAbove j).cast hlen.symm ≠ i := by
                  intro h
                  have h' : i'.succAbove j = i' := by
                    simpa [i'] using congrArg (Fin.cast hlen) h
                  exact Fin.succAbove_ne i' j h'
                have hj_val : i'.removeNth (castEq ω) j = ω ((i'.succAbove j).cast hlen.symm) := by
                  simpa [Fin.removeNth] using hcast_apply ω (i'.succAbove j)
                rw [hj_val]
                have := hall _ hne_ji
                simp only [cfScore] at this
                nlinarith
              · intro hall j hji
                have hji' : j.cast hlen ≠ i' := by
                  intro h; exact hji (by simpa [i'] using congrArg (Fin.cast hlen.symm) h)
                obtain ⟨j0, hj0⟩ := Fin.exists_succAbove_eq hji'
                have hspec := hall j0 (Finset.mem_univ j0)
                have hcast_eq : (i'.succAbove j0).cast hlen.symm = j := by
                  rw [hj0]; simp
                have hj_val : i'.removeNth (castEq ω) j0 = ω j := by
                  rw [Fin.removeNth, hcast_apply, hcast_eq]
                have hbd_eq : rects[(i'.succAbove j0).cast hlen.symm].boundaryDist x.1 =
                    rects[j].boundaryDist x.1 := by
                  congr 1; exact congrArg (fun idx : Fin rects.length => rects[idx]) hcast_eq
                rw [hj_val, hbd_eq] at hspec
                simp only [cfScore]
                nlinarith
            rw [hbox_iff, hlt_iff]
          have hW_meas : MeasurableSet (W i) := hW_pre ▸ hW_fub.1.preimage castEq.measurable
          have hE_meas : MeasurableSet (E i) := hE_pre ▸ hE_fub.1.preimage castEq.measurable
          have hW_real : μ.real (W i) = ∫ ω', texpTail lam (gW ω') ∂texpPiMeasure n lam := by
            rw [hW_pre, Measure.real, hcast_mp.measure_preimage hW_fub.1.nullMeasurableSet]
            exact hW_fub.2
          have hE_real : μ.real (E i) = ∫ ω', texpTail lam (gE ω') ∂texpPiMeasure n lam := by
            rw [hE_pre, Measure.real, hcast_mp.measure_preimage hE_fub.1.nullMeasurableSet]
            exact hE_fub.2
          refine ⟨hE_meas, hW_meas, ?_⟩
          rw [hW_real, hE_real]
          have := isProbabilityMeasure_texpPiMeasure n hlam
          have htailW_int : Integrable (fun ω' => texpTail lam (gW ω')) (texpPiMeasure n lam) := by
            have hm1 : Measurable (texpTail lam) := measurable_texpTail lam
            exact Integrable.of_bound (hm1.comp hgW_meas).aestronglyMeasurable 1
              (ae_of_all _ (fun ω' => by
                have hnn : 0 ≤ texpTail lam (gW ω') := by
                  rw [← texpMeasure_real_Ioi hlam]; exact measureReal_nonneg
                rw [Real.norm_of_nonneg hnn, ← texpMeasure_real_Ioi hlam]; simp))
          have htailE_int : Integrable (fun ω' => texpTail lam (gE ω')) (texpPiMeasure n lam) := by
            have hm1 : Measurable (texpTail lam) := measurable_texpTail lam
            exact Integrable.of_bound (hm1.comp hgE_meas).aestronglyMeasurable 1
              (ae_of_all _ (fun ω' => by
                have hnn : 0 ≤ texpTail lam (gE ω') := by
                  rw [← texpMeasure_real_Ioi hlam]; exact measureReal_nonneg
                rw [Real.norm_of_nonneg hnn, ← texpMeasure_real_Ioi hlam]; simp))
          set pen : ℝ := Real.exp (-lam) * (1 - Real.exp (-(lam * a))) / (1 - Real.exp (-lam))
          calc Real.exp (-(lam * a)) * (∫ ω', texpTail lam (gW ω') ∂texpPiMeasure n lam) - pen
              = ∫ ω', (Real.exp (-(lam * a)) * texpTail lam (gW ω') - pen)
                  ∂texpPiMeasure n lam := by
                rw [integral_sub (htailW_int.const_mul _) (integrable_const pen),
                  integral_const_mul, integral_const]
                simp [Measure.real]
            _ ≤ ∫ ω', texpTail lam (gE ω') ∂texpPiMeasure n lam :=
                integral_mono ((htailW_int.const_mul _).sub (integrable_const pen)) htailE_int
                  (fun ω' => texpTail_add_ge hlam (gW ω') ha0 ha1)
        -- Step 3: `∑ i ∈ activeRectIdx rects x.1, μ.real (W i) = 1`.
        have hW_disj :
            Set.PairwiseDisjoint (activeRectIdx rects x.1 : Set (Fin rects.length)) W := by
          intro i _ j _ hij
          change Disjoint (W i) (W j)
          rw [Set.disjoint_left]
          intro ω hi hj
          linarith [hi.2 j hij.symm, hj.2 i hij]
        have hE_disj :
            Set.PairwiseDisjoint (activeRectIdx rects x.1 : Set (Fin rects.length)) E := by
          intro i _ j _ hij
          change Disjoint (E i) (E j)
          rw [Set.disjoint_left]
          intro ω hi hj
          linarith [hi.2 j hij.symm, hj.2 i hij]
        have hW_sum_one : ∑ i ∈ activeRectIdx rects x.1, μ.real (W i) = 1 := by
          rw [← measureReal_biUnion_finset hW_disj (fun i _ => (hFubini i).2.1)]
          apply le_antisymm (by simp)
          -- Show the complement of `⋃ i ∈ active, W i` has measure 0.
          have hcompl_zero : μ (⋃ i ∈ activeRectIdx rects x.1, W i)ᶜ = 0 := by
            let ties : Set (Fin rects.length → ℝ) :=
              ⋃ (i : Fin rects.length), ⋃ (j : Fin rects.length),
                if i ≠ j then {ω | cfScore rects Δ β ω i x.1 = cfScore rects Δ β ω j x.1} else ∅
            have hsub : (⋃ i ∈ activeRectIdx rects x.1, W i)ᶜ ⊆ boxᶜ ∪ ties := by
              intro ω hω
              by_cases hbox : ω ∈ box
              · right
                by_contra hnotie
                -- Unique global maximizer must lie in `activeRectIdx rects x.1`!
                have hne_u : (Finset.univ : Finset (Fin rects.length)).Nonempty :=
                  ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne_u
                  (fun j => cfScore rects Δ β ω j x.1)
                have hstrict : ∀ j ≠ i, cfScore rects Δ β ω j x.1 < cfScore rects Δ β ω i x.1 := by
                  intro j hji
                  have hle : cfScore rects Δ β ω j x.1 ≤ cfScore rects Δ β ω i x.1 :=
                    hi ▸ Finset.le_sup' (f :=
                      fun l => cfScore rects Δ β ω l x.1) (Finset.mem_univ j)
                  have hne_sc : cfScore rects Δ β ω j x.1 ≠ cfScore rects Δ β ω i x.1 := by
                    intro heq
                    apply hnotie
                    simp only [ties, Set.mem_iUnion]
                    exact ⟨j, i, by rw [ite_eq_left_iff.2 (fun h => absurd hji h)]; exact heq⟩
                  exact lt_of_le_of_ne hle hne_sc
                have hi_act : i ∈ activeRectIdx rects x.1 := by
                  rw [activeRectIdx, Finset.mem_filter]
                  refine ⟨Finset.mem_univ i, ?_⟩
                  by_contra hnot
                  obtain ⟨R0, hR0, hball0⟩ := hcov x.1 x.2
                  obtain ⟨j0, hj0, rfl⟩ := List.mem_iff_getElem.1 hR0
                  let j0f : Fin rects.length := ⟨j0, hj0⟩
                  have hbd0 : Δ / β ≤ rects[j0f].boundaryDist x.1 :=
                    AxisRect.le_boundaryDist_of_closedBall_subset hd (div_nonneg hΔ.le hβ.le) hball0
                  have hsc0 : Δ / β ≤ cfScore rects Δ β ω j0f x.1 := by
                    simp only [cfScore]
                    have h0 : 0 ≤ ω j0f * (Δ / β) :=
                      mul_nonneg (hbox j0f).1 (div_nonneg hΔ.le hβ.le)
                    linarith
                  have hbdi : rects[i].boundaryDist x.1 = 0 :=
                    AxisRect.boundaryDist_eq_zero_of_notMem hnot
                  have hsci : cfScore rects Δ β ω i x.1 < Δ / β := by
                    simp only [cfScore, hbdi, add_zero]
                    nlinarith [(hbox i).2, div_pos hΔ hβ]
                  by_cases heq : j0f = i
                  · rw [heq] at hsc0; linarith
                  · linarith [hstrict j0f heq]
                exact hω (Set.mem_biUnion hi_act ⟨hbox, hstrict⟩)
              · exact Or.inl hbox
            have hbox_compl : μ boxᶜ = 0 := by
              have hbox_meas : MeasurableSet box := by
                have : box = ⋂ j : Fin rects.length, (fun ω => ω j) ⁻¹' Set.Ico (0 : ℝ) 1 := by
                  ext ω; simp [box]
                rw [this]
                exact MeasurableSet.iInter (fun j =>
                  measurableSet_Ico.preimage (measurable_pi_apply j))
              have hbox1 : μ box = 1 := by
                have : box = Set.univ.pi (fun _ : Fin rects.length => Set.Ico (0 : ℝ) 1) := by
                  ext ω; simp [box]
                rw [this, show μ = Measure.pi (fun _ : Fin rects.length => texpMeasure lam) from
                  texpPiMeasure_eq_pi rects.length lam, Measure.pi_pi]
                simp [texpMeasure_Ico_zero_one hlam]
              rw [prob_compl_eq_one_sub hbox_meas, hbox1, tsub_self]
            have hties_zero : μ ties = 0 := by
              refine measure_iUnion_null (fun i => measure_iUnion_null (fun j => ?_))
              split_ifs with hij
              · exact texpPiMeasure_tie_zero hΔ hβ hlam x.1 hij
              · simp
            exact measure_mono_null hsub (measure_union_null hbox_compl hties_zero)
          have hU_meas : MeasurableSet (⋃ i ∈ activeRectIdx rects x.1, W i) :=
            Finset.measurableSet_biUnion _ (fun i _ => (hFubini i).2.1)
          have h1 : μ.real (⋃ i ∈ activeRectIdx rects x.1, W i) = 1 := by
            have h := probReal_compl_eq_one_sub (μ := μ) hU_meas
            simp only [Measure.real, hcompl_zero, ENNReal.toReal_zero] at h
            simp only [Measure.real]
            linarith
          linarith
        -- Step 4: Sum the Fubini inequality over `i ∈ activeRectIdx rects x.1` and conclude!
        have hact_card : (activeRectIdx rects x.1).card ≤ s := by
          have h1 := hsp x.1 x.2
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
          simpa [activeRectIdx] using h1
        have hU_sub : (⋃ i ∈ activeRectIdx rects x.1, E i) ⊆
            {ω | Metric.closedBall x r ⊆ (cfPartition X rects Δ β ω).cluster x} :=
          Set.iUnion₂_subset hE_sub
        have hE_sum_le : ∑ i ∈ activeRectIdx rects x.1, μ.real (E i) ≤
            μ.real {ω | Metric.closedBall x r ⊆ (cfPartition X rects Δ β ω).cluster x} := by
          rw [← measureReal_biUnion_finset hE_disj (fun i _ => (hFubini i).1)]
          exact measureReal_mono hU_sub
        set pen : ℝ := Real.exp (-lam) * (1 - Real.exp (-(lam * a))) / (1 - Real.exp (-lam))
        have hpen_nn : 0 ≤ pen := by
          apply div_nonneg (mul_nonneg (Real.exp_pos _).le _) (one_sub_exp_neg_pos hlam).le
          have : Real.exp (-(lam * a)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
          linarith
        have hsum_ge : Real.exp (-(lam * a)) - (s : ℝ) * pen ≤
            ∑ i ∈ activeRectIdx rects x.1, μ.real (E i) := by
          have h1 : ∑ i ∈ activeRectIdx rects x.1, (Real.exp (-(lam * a)) * μ.real (W i) - pen) ≤
              ∑ i ∈ activeRectIdx rects x.1, μ.real (E i) :=
            Finset.sum_le_sum (fun i _ => (hFubini i).2.2)
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hW_sum_one, mul_one,
            Finset.sum_const, nsmul_eq_mul] at h1
          have hcard_r : ((activeRectIdx rects x.1).card : ℝ) ≤ (s : ℝ) := by
            exact_mod_cast hact_card
          have hpen_le : ((activeRectIdx rects x.1).card : ℝ) * pen ≤ (s : ℝ) * pen :=
            mul_le_mul_of_nonneg_right hcard_r hpen_nn
          linarith
        have hfinal_exp : Real.exp (-(6 * β * Real.log (2 + 2 * (s : ℝ)) * γ)) ≤
            Real.exp (-(lam * a)) - (s : ℝ) * pen :=
          paddedDecomp_exp_ineq hs hβ hγ0 hγδ
        exact hfinal_exp.trans (hsum_ge.trans hE_sum_le)


/-! ### Theorem 1.3: Fast padded decomposition in $\ell_\infty^d$ (`main.tex:464-467`, `985-988`) -/

/-- Choice $\rho = \ln\ln n / \ln n$ for $n \ge 16$ (`main.tex:987`), and $1/2$ otherwise. -/
noncomputable def fastPaddedRho (n : ℕ) : ℝ :=
  if 16 ≤ n then Real.log (Real.log n) / Real.log n else 1 / 2

theorem fastPaddedRho_pos (n : ℕ) : 0 < fastPaddedRho n := by
  unfold fastPaddedRho
  split_ifs with hn
  · have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog16 : (1 : ℝ) < Real.log 16 := by
      have h : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h
    have hlogn : 1 < Real.log n := hlog16.trans_le (Real.log_le_log (by norm_num) hn16)
    exact div_pos (Real.log_pos hlogn) (by linarith)
  · norm_num

theorem fastPaddedRho_lt_one (n : ℕ) : fastPaddedRho n < 1 := by
  unfold fastPaddedRho
  split_ifs with hn
  · have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
    rw [div_lt_one hlogn_pos]
    linarith [Real.log_le_sub_one_of_pos hlogn_pos]
  · norm_num

/-- Total real-RAM running time of the fast padded-decomposition algorithm (cover computation +
boundary-distance maximization over the $\le s$ active rectangles per point, `main.tex:970-987`). -/
noncomputable def fastPaddedDecompSteps {d : ℕ} (hd : 0 < d) (X : Finset (LInfty d))
    {Δ : ℝ} (hΔ : 0 < Δ) : ℕ :=
  let ρ := fastPaddedRho X.card
  let coverRes :=
    sparseCoverAlg hd X Δ ρ hΔ (fastPaddedRho_pos X.card) (fastPaddedRho_lt_one X.card)
  let s := Nat.ceil ((X.card : ℝ) ^ ρ / ρ) * (Nat.log 2 X.card + 1)
  coverRes.steps + X.card * (s * (3 * d + 2))

/-- Theorem 1.3 (`thm:fast-padded-decom`, `main.tex:464-467`, `938-988`):
for any $n$-point dataset $X \subseteq \ell_\infty^d$ ($d \ge 3$, $n \ge 16$) and diameter bound
$\Delta > 0$, combining `sparseCoverAlg` at $\rho = \ln\ln n / \ln n$ with the Conroy–Filtser
reduction (`paddedDecomp_of_rectCover`) yields a $(\beta', \delta, \Delta)$-padded decomposition
with quality $\max\{\beta', \delta^{-1}\} = O(\log n \cdot \log\log d)$ and real-RAM running
time $\tilde{O}(n d^2)$ (specifically $O(n d^2 (\log n)^4)$). -/
theorem thm_fast_padded_decom {d : ℕ} (hd : 3 ≤ d) (X : Finset (LInfty d)) (hn : 16 ≤ X.card)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    let hd0 : 0 < d := by omega
    let ρ := fastPaddedRho X.card
    let hρ0 := fastPaddedRho_pos X.card
    let hρ1 := fastPaddedRho_lt_one X.card
    let rects := (sparseCoverAlg hd0 X Δ ρ hΔ hρ0 hρ1).val
    let β := coverBeta d ρ
    let s := Nat.ceil ((X.card : ℝ) ^ ρ / ρ) * (Nat.log 2 X.card + 1)
    let lam := 2 * Real.log (2 + 2 * (s : ℝ))
    let β' := 6 * β * Real.log (2 + 2 * (s : ℝ))
    let δ := 1 / (4 * β)
    IsPaddedDecomp (texpPiMeasure rects.length lam) (cfPartition X rects Δ β) β' δ Δ ∧
    max β' δ⁻¹ ≤ 45000 * (Real.log (X.card : ℝ) * Real.log (Real.log d)) ∧
    (fastPaddedDecompSteps hd0 X hΔ : ℝ) ≤
      600 * (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log (X.card : ℝ)) ^ 4 := by
  have hd0 : 0 < d := by omega
  have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
  set ρ := fastPaddedRho X.card
  have hρ0 : 0 < ρ := fastPaddedRho_pos X.card
  have hρ1 : ρ < 1 := fastPaddedRho_lt_one X.card
  have hρ_eq : ρ = Real.log (Real.log X.card) / Real.log X.card := by
    simp [ρ, fastPaddedRho, hn]
  have hsc := thm_sparse_cover_ell_infty hd0 X hΔ hρ0 hρ1
  rcases hsc with ⟨hdiam, hcov, hsp, _, htime⟩
  set rects := (sparseCoverAlg hd0 X Δ ρ hΔ hρ0 hρ1).val
  set β := coverBeta d ρ
  set rounds := Nat.ceil ((X.card : ℝ) ^ ρ / ρ)
  set s := rounds * (Nat.log 2 X.card + 1)
  have hrounds_pos : 1 ≤ rounds := by
    refine Nat.one_le_iff_ne_zero.2 ?_
    rw [ne_eq, Nat.ceil_eq_zero]
    push Not
    exact div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hXne.card_pos) ρ) hρ0
  have hs_pos : 1 ≤ s := Nat.mul_pos hrounds_pos (Nat.succ_pos _)
  have hpad := paddedDecomp_of_rectCover hd0 X rects hΔ (coverBeta_pos d ρ) hs_pos hdiam hcov
    (fun x _ => hsp x)
  -- Quantitative bounds for `n ≥ 16`, `d ≥ 3`.
  have hn16 : (16 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hn
  have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_ge : (2.76 : ℝ) ≤ Real.log X.card := by
    have h16 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
    calc (2.76 : ℝ) = 4 * 0.69 := by norm_num
      _ ≤ 4 * Real.log 2 := by linarith
      _ = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow]; ring
      _ = Real.log 16 := by rw [h16]
      _ ≤ Real.log X.card := Real.log_le_log (by norm_num) hn16
  have hlogn_pos : 0 < Real.log X.card := by linarith
  have hloglogn_ge : (1 : ℝ) ≤ Real.log (Real.log X.card) := by
    have he : Real.exp 1 ≤ Real.log X.card := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log X.card) := Real.log_le_log (Real.exp_pos 1) he
  have hloglogn_pos : 0 < Real.log (Real.log X.card) := by linarith
  have hnrpow : (X.card : ℝ) ^ ρ = Real.log X.card := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < X.card), hρ_eq,
      mul_div_cancel₀ _ hlogn_pos.ne', Real.exp_log hlogn_pos]
  have hrounds_le : (rounds : ℝ) ≤ (Real.log X.card) ^ 2 / Real.log (Real.log X.card) + 1 := by
    have hceil := Nat.ceil_lt_add_one (a := (X.card : ℝ) ^ ρ / ρ)
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hρ0.le)
    have hval : (X.card : ℝ) ^ ρ / ρ = (Real.log X.card) ^ 2 / Real.log (Real.log X.card) := by
      rw [hnrpow, hρ_eq, div_div_eq_mul_div, sq]
    linarith
  have hrounds_le2 : (rounds : ℝ) ≤ 2 * (Real.log X.card) ^ 2 := by
    have h1 : (Real.log X.card) ^ 2 / Real.log (Real.log X.card) ≤ (Real.log X.card) ^ 2 :=
      div_le_self (sq_nonneg _) hloglogn_ge
    nlinarith
  have hnatlog_le : (Nat.log 2 X.card : ℝ) + 1 ≤ 2 * Real.log X.card := by
    have hpow : (2 : ℝ) ^ Nat.log 2 X.card ≤ (X.card : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hXne.card_pos.ne'
    have hlog : (Nat.log 2 X.card : ℝ) * Real.log 2 ≤ Real.log X.card := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    nlinarith
  have hs_le : (s : ℝ) ≤ 4 * (Real.log X.card) ^ 3 := by
    have hs_cast : (s : ℝ) = (rounds : ℝ) * ((Nat.log 2 X.card : ℝ) + 1) := by
      simp only [s, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hs_cast]
    calc (rounds : ℝ) * ((Nat.log 2 X.card : ℝ) + 1)
        ≤ (2 * (Real.log X.card) ^ 2) * (2 * Real.log X.card) :=
          mul_le_mul hrounds_le2 hnatlog_le (by positivity) (by positivity)
      _ = 4 * (Real.log X.card) ^ 3 := by ring
  have h2plus2s : 2 + 2 * (s : ℝ) ≤ 10 * (Real.log X.card) ^ 3 := by
    have hcube : (1 : ℝ) ≤ (Real.log X.card) ^ 3 := by nlinarith
    linarith
  have hlog10 : Real.log 10 ≤ 3 := by
    have h10 : (10 : ℝ) ≤ Real.exp 3 := by
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith
    calc Real.log 10 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h10
      _ = 3 := Real.log_exp 3
  have hlog_s_le : Real.log (2 + 2 * (s : ℝ)) ≤ 6 * Real.log (Real.log X.card) := by
    calc Real.log (2 + 2 * (s : ℝ))
        ≤ Real.log (10 * (Real.log X.card) ^ 3) := Real.log_le_log (by positivity) h2plus2s
      _ = Real.log 10 + Real.log ((Real.log X.card) ^ 3) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 10 + 3 * Real.log (Real.log X.card) := by rw [Real.log_pow]; ring
      _ ≤ 6 * Real.log (Real.log X.card) := by linarith
  have hβ_le : β ≤ 650 * (Real.log (Real.log d) / ρ) :=
    coverBeta_le_asymptotic hd hρ0 hρ1.le
  have hloglogd_pos : 0 < Real.log (Real.log d) := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog3 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1)
        (by linarith [Real.exp_one_lt_d9])
    exact Real.log_pos (hlog3.trans_le (Real.log_le_log (by norm_num) hd3))
  have hβ_eq : Real.log (Real.log d) / ρ =
      Real.log (Real.log d) * Real.log X.card / Real.log (Real.log X.card) := by
    rw [hρ_eq, div_div_eq_mul_div]
  have hβ'_le : 6 * β * Real.log (2 + 2 * (s : ℝ)) ≤
      45000 * (Real.log (X.card : ℝ) * Real.log (Real.log d)) := by
    have h1 : 6 * β * Real.log (2 + 2 * (s : ℝ)) ≤
        6 * (650 * (Real.log (Real.log d) * Real.log X.card / Real.log (Real.log X.card))) *
          (6 * Real.log (Real.log X.card)) := by
      rw [← hβ_eq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hβ_le (by norm_num)) hlog_s_le
        (Real.log_nonneg (by linarith)) (by positivity)
    have hcancel : 6 * (650 * (Real.log (Real.log d) * Real.log X.card /
        Real.log (Real.log X.card))) * (6 * Real.log (Real.log X.card)) =
        23400 * (Real.log X.card * Real.log (Real.log d)) := by
      field_simp [hloglogn_pos.ne']
      ring
    rw [hcancel] at h1
    nlinarith [mul_pos hlogn_pos hloglogd_pos]
  have hδinv_le : (1 / (4 * β))⁻¹ ≤ 45000 * (Real.log (X.card : ℝ) * Real.log (Real.log d)) := by
    rw [one_div, inv_inv]
    have h1 : 4 * β ≤ 4 * (650 * (Real.log (Real.log d) * Real.log X.card /
        Real.log (Real.log X.card))) := by rw [← hβ_eq]; linarith
    have h2 : Real.log (Real.log d) * Real.log X.card / Real.log (Real.log X.card) ≤
        Real.log (Real.log d) * Real.log X.card :=
      div_le_self (mul_nonneg hloglogd_pos.le hlogn_pos.le) hloglogn_ge
    nlinarith [mul_pos hlogn_pos hloglogd_pos]
  refine ⟨hpad, max_le hβ'_le hδinv_le, ?_⟩
  -- Running time bound `≤ 600 * n * d^2 * (log n)^4`.
  have hsteps_sc := htime hXne
  clear hpad hdiam hcov hsp htime hβ_le hβ_eq hβ'_le hδinv_le hlog_s_le h2plus2s hlog10 hloglogd_pos
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1_le_logn : (1 : ℝ) ≤ Real.log X.card := by linarith
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by linarith
  have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hlog3_le_log4 : (Real.log X.card) ^ 3 ≤ (Real.log X.card) ^ 4 := by
    calc (Real.log X.card) ^ 3 = (Real.log X.card) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (Real.log X.card) ^ 3 * Real.log X.card :=
          mul_le_mul_of_nonneg_left h1_le_logn (by positivity)
      _ = (Real.log X.card) ^ 4 := by ring
  have h1_le_log4 : (1 : ℝ) ≤ (Real.log X.card) ^ 4 :=
    one_le_pow₀ h1_le_logn
  have hpart1 : (rounds : ℝ) * (112 * (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log X.card +
      30 * (d : ℝ) * (X.card : ℝ)) ≤
      300 * (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 := by
    have h30 : 30 * (d : ℝ) * (X.card : ℝ) ≤
        30 * (X.card : ℝ) * (d : ℝ) ^ 2 * Real.log X.card := by
      have h1 : (d : ℝ) ≤ (d : ℝ) ^ 2 * Real.log X.card :=
        hd_le_sq.trans (le_mul_of_one_le_right (sq_nonneg _) h1_le_logn)
      have h2 := mul_le_mul_of_nonneg_right h1 hXpos.le
      linarith
    have hinner : 112 * (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log X.card +
        30 * (d : ℝ) * (X.card : ℝ) ≤
        142 * (X.card : ℝ) * (d : ℝ) ^ 2 * Real.log X.card := by linarith
    calc (rounds : ℝ) * (112 * (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log X.card +
          30 * (d : ℝ) * (X.card : ℝ))
        ≤ (2 * (Real.log X.card) ^ 2) * (142 * (X.card : ℝ) * (d : ℝ) ^ 2 * Real.log X.card) :=
          mul_le_mul hrounds_le2 hinner (by positivity) (by positivity)
      _ = 284 * (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 3 := by ring
      _ ≤ 284 * (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 := by
          have hnn : 0 ≤ 284 * (X.card : ℝ) * (d : ℝ) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hlog3_le_log4 hnn
      _ ≤ 300 * (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 := by
          have hnn : 0 ≤ (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 := by positivity
          linarith
  have hpart2 : (X.card : ℝ) * ((s : ℝ) * (3 * (d : ℝ) + 2)) ≤
      200 * (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 := by
    have h3d2 : 3 * (d : ℝ) + 2 ≤ 5 * (d : ℝ) ^ 2 := by nlinarith
    calc (X.card : ℝ) * ((s : ℝ) * (3 * (d : ℝ) + 2))
        ≤ (X.card : ℝ) * ((4 * (Real.log X.card) ^ 3) * (5 * (d : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hXpos.le
          exact mul_le_mul hs_le h3d2 (by positivity) (by positivity)
      _ = 20 * (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 3 := by ring
      _ ≤ 20 * (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 := by
          have hnn : 0 ≤ 20 * (X.card : ℝ) * (d : ℝ) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hlog3_le_log4 hnn
      _ ≤ 200 * (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 := by
          have hnn : 0 ≤ (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 := by positivity
          linarith
  have hpart3 : 2 * (d : ℝ) * (X.card : ℝ) ≤
      100 * (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 := by
    have h1 : (d : ℝ) ≤ (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 :=
      hd_le_sq.trans (le_mul_of_one_le_right (sq_nonneg _) h1_le_log4)
    have h2 : 2 * (d : ℝ) * (X.card : ℝ) ≤
        2 * (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 := by
      have h3 := mul_le_mul_of_nonneg_right h1 hXpos.le
      linarith
    have hnn : 0 ≤ (X.card : ℝ) * (d : ℝ) ^ 2 * (Real.log X.card) ^ 4 := by positivity
    linarith
  have hsteps_eq : fastPaddedDecompSteps hd0 X hΔ =
      (sparseCoverAlg hd0 X Δ ρ hΔ hρ0 hρ1).steps + X.card * (s * (3 * d + 2)) := rfl
  rw [hsteps_eq]
  push_cast
  linarith


end Papers.arxiv_2608_22488
