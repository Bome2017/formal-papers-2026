module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_26603.SplittingHolder

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Basewise Hölder Regularity of Restricted Splitting Operators

This module establishes exponent-monotonicity and projection-composition laws for basewise Hölder
linear bundle automorphisms (`IsBaseHolderAuto`) and fiberwise maps (`IsBaseHolderFiberMap`) over a
compact metric base. Combining these with `exists_baseHolder_splittingProj` from
`SplittingHolder.lean`, it proves that the stable and unstable components `A^s`, `A^u` of a
basewise `β`-Hölder hyperbolic bundle automorphism `A`, its inverse step `bundleInvStep f A`, and
the stable and unstable components `φ^s`, `φ^u` of any linearly bounded basewise `β`-Hölder
fiberwise map `φ` are all basewise `γ`-Hölder for a common exponent `0 < γ ≤ β` (`γ < 1`).

All declarations live in `namespace Papers.arxiv_2607_26603` and rely only on standard Lean
axioms.

## Main declarations

- `IsBaseHolderAuto.mono_exp`: lowers the basewise Hölder exponent of a linear bundle map on a
  compact pseudometric base from `β` to any `0 < γ ≤ β`.
- `IsBaseHolderFiberMap.mono_exp`: lowers the basewise Hölder exponent of a fiberwise map on a
  compact pseudometric base from `β` to any `0 < γ ≤ β`.
- `IsBaseHolderAuto.proj_comp`: proves basewise `γ`-Hölder regularity of `(Q (f x)).comp (B x)`
  when `Q` covers `id` and `B` covers a Lipschitz map `f`.
- `IsBaseHolderFiberMap.proj_comp`: proves basewise `γ`-Hölder regularity of `Q (f x) (φ x v)`
  when `Q` covers `id` and `φ` covers a Lipschitz map `f` with linear fiber growth.
- `exists_baseHolder_bundleInvStep`: derives basewise `β`-Hölder regularity of `bundleInvStep f A`
  along `f.symm` on a finite linear trivializing cover.
- `exists_baseHolder_proj_fiberMap`: deduces basewise `γ`-Hölder regularity of `φ^s` and `φ^u` at
  any already-established splitting exponent `0 < γ ≤ β`.
- `exists_baseHolder_restrictedOps`: packages a common exponent `0 < γ ≤ β` (`γ < 1`) together
  with basewise `γ`-Hölder bounds for `P`, `id - P`, `A^s`, `A^u`, `φ^s`, and `φ^u`.

## Source correspondence

- Section 1, Theorem 2 (`thm2`, `arXiv:2607.26603`, lines 240–260): basewise `β`-Hölder hypotheses
  `(1.7)`–`(1.8)` for `A` and `φ`.
- Section 3, Lemma 3.2 (`lm-Holder-along.base`, `arXiv:2607.26603`, lines 656–868): basewise
  Hölder estimates for the stable and unstable projected components `A^s`, `A^u`, `φ^s`, `φ^u`,
  and `ψ^s`, `ψ^u`.

## Formalization Notes

- None.
-/

public section

open Bundle Function Metric Set Topology

namespace Papers.arxiv_2607_26603

section ExponentMonotonicity

private lemma dist_rpow_le_of_le_exp {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {γ β : ℝ} (hγ0 : 0 < γ) (hγβ : γ ≤ β) :
    ∃ C_exp : ℝ, 0 < C_exp ∧ ∀ x x' : X, dist x x' ^ β ≤ C_exp * dist x x' ^ γ := by
  let D : ℝ := max 1 (Metric.diam (Set.univ : Set X))
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨D ^ (β - γ), Real.rpow_pos_of_pos hD_pos (β - γ), fun x x' ↦ ?_⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := x')) with hd0 | hd_pos
  · rw [← hd0, Real.zero_rpow (hγ0.trans_le hγβ).ne', Real.zero_rpow hγ0.ne', mul_zero]
  · have hdD : dist x x' ≤ D :=
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x)
        (Set.mem_univ x')).trans (le_max_right _ _)
    calc dist x x' ^ β
        = dist x x' ^ (β - γ + γ) := by rw [sub_add_cancel]
      _ = dist x x' ^ (β - γ) * dist x x' ^ γ := Real.rpow_add hd_pos (β - γ) γ
      _ ≤ D ^ (β - γ) * dist x x' ^ γ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hdD (sub_nonneg.mpr hγβ))
            (Real.rpow_nonneg hd_pos.le γ)

/-- On a compact pseudometric base, basewise `β`-Hölder regularity of a linear bundle map implies
basewise `γ`-Hölder regularity for every smaller positive exponent `0 < γ ≤ β`. -/
theorem IsBaseHolderAuto.mono_exp
    {X F : Type*} {E : X → Type*} [PseudoMetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X → X} {A : ∀ x : X, E x →L[ℝ] E (f x)}
    {ι : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {M_A β γ : ℝ} (hA : IsBaseHolderAuto f A e M_A β) (hγ0 : 0 < γ) (hγβ : γ ≤ β) :
    ∃ M_A' : ℝ, IsBaseHolderAuto f A e M_A' γ := by
  rcases isBaseHolderAuto_iff.mp hA with ⟨hMA, _, hβ1, hA_hold⟩
  obtain ⟨C_exp, hCexp, hdist⟩ := dist_rpow_le_of_le_exp (X := X) hγ0 hγβ
  refine ⟨M_A * C_exp, isBaseHolderAuto_iff.mpr ⟨mul_pos hMA hCexp, hγ0, hγβ.trans_lt hβ1,
    fun i j x x' hxi hx'i hfxj hfx'j ↦ ?_⟩⟩
  calc _ ≤ M_A * dist x x' ^ β := hA_hold i j x x' hxi hx'i hfxj hfx'j
    _ ≤ M_A * (C_exp * dist x x' ^ γ) := mul_le_mul_of_nonneg_left (hdist x x') hMA.le
    _ = (M_A * C_exp) * dist x x' ^ γ := (mul_assoc _ _ _).symm

/-- On a compact pseudometric base, basewise `β`-Hölder regularity of a fiberwise map implies
basewise `γ`-Hölder regularity for every smaller positive exponent `0 < γ ≤ β`. -/
theorem IsBaseHolderFiberMap.mono_exp
    {X F : Type*} {E : X → Type*} [PseudoMetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X → X} {φ : ∀ x : X, E x → E (f x)}
    {ι : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {M_φ β γ : ℝ} (hφ : IsBaseHolderFiberMap f φ e M_φ β) (hγ0 : 0 < γ) (hγβ : γ ≤ β) :
    ∃ M_φ' : ℝ, IsBaseHolderFiberMap f φ e M_φ' γ := by
  rcases isBaseHolderFiberMap_iff.mp hφ with ⟨hMφ, _, hβ1, hφ_hold⟩
  obtain ⟨C_exp, hCexp, hdist⟩ := dist_rpow_le_of_le_exp (X := X) hγ0 hγβ
  refine ⟨M_φ * C_exp, isBaseHolderFiberMap_iff.mpr ⟨mul_pos hMφ hCexp, hγ0, hγβ.trans_lt hβ1,
    fun i j x x' v hxi hx'i hfxj hfx'j ↦ ?_⟩⟩
  calc _ ≤ M_φ * dist x x' ^ β * ‖v‖ := hφ_hold i j x x' v hxi hx'i hfxj hfx'j
    _ ≤ M_φ * (C_exp * dist x x' ^ γ) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdist x x') hMφ.le) (norm_nonneg v)
    _ = (M_φ * C_exp) * dist x x' ^ γ * ‖v‖ := by ring

end ExponentMonotonicity

section ProjectionComposition

/-- Post-composing a basewise `γ`-Hölder linear bundle map `B` covering a Lipschitz base map `f`
with a basewise `γ`-Hölder fiberwise endomorphism `Q` yields a basewise `γ`-Hölder linear bundle
map `x ↦ (Q (f x)).comp (B x)`, provided `Q`, `B`, and the trivializations are uniformly bounded
in norm. -/
theorem IsBaseHolderAuto.proj_comp
    {X F : Type*} {E : X → Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X → X} {Q : ∀ x : X, E x →L[ℝ] E x} {B : ∀ x : X, E x →L[ℝ] E (f x)}
    {ι : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {M_Q M_B γ Lf C_all C_Q C_B : ℝ}
    (hQ : IsBaseHolderAuto id Q e M_Q γ) (hB : IsBaseHolderAuto f B e M_B γ)
    (hLf : 0 ≤ Lf) (hfLip : ∀ x y : X, dist (f x) (f y) ≤ Lf * dist x y)
    (hCall : 0 ≤ C_all) (hCQ : 0 ≤ C_Q) (hCB : 0 ≤ C_B)
    (hSymm : ∀ k, ∀ y ∈ (e k).baseSet, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_all * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ (e k).baseSet, ∀ w : E y,
      ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_all * ‖w‖)
    (hQBd : ∀ (x : X) (w : E x), ‖Q x w‖ ≤ C_Q * ‖w‖)
    (hBBd : ∀ (x : X) (w : E x), ‖B x w‖ ≤ C_B * ‖w‖) :
    ∃ M_QB : ℝ, IsBaseHolderAuto f (fun x ↦ (Q (f x)).comp (B x)) e M_QB γ := by
  rcases isBaseHolderAuto_iff.mp hQ with ⟨hMQ, hγ0, hγ1, hQ_hold⟩
  rcases isBaseHolderAuto_iff.mp hB with ⟨hMB, _, _, hB_hold⟩
  have hLfγ : 0 ≤ Lf ^ γ := Real.rpow_nonneg hLf γ
  let M_QB : ℝ := 1 + M_Q * Lf ^ γ * (C_all ^ 2 * C_B) + C_all ^ 2 * C_Q * M_B
  have hMQB_pos : 0 < M_QB := by positivity
  refine ⟨M_QB, isBaseHolderAuto_iff.mpr ⟨hMQB_pos, hγ0, hγ1,
    fun i j x x' hxi hx'i hfxj hfx'j ↦ ?_⟩⟩
  let Qhat : X → (F →L[ℝ] F) := fun y ↦
    ((e j).continuousLinearMapAt ℝ y).comp ((Q y).comp ((e j).symmL ℝ y))
  let Bhat : X → (F →L[ℝ] F) := fun y ↦
    ((e j).continuousLinearMapAt ℝ (f y)).comp ((B y).comp ((e i).symmL ℝ y))
  have hfac : ∀ y : X, f y ∈ (e j).baseSet →
      ((e j).continuousLinearMapAt ℝ (f y)).comp
        (((Q (f y)).comp (B y)).comp ((e i).symmL ℝ y)) = (Qhat (f y)).comp (Bhat y) := by
    intro y hfy; ext v
    simp only [Qhat, Bhat, ContinuousLinearMap.comp_apply]
    rw [(e j).symmL_continuousLinearMapAt (R := ℝ) hfy]
  rw [hfac x hfxj, hfac x' hfx'j]
  have hsplit : (Qhat (f x)).comp (Bhat x) - (Qhat (f x')).comp (Bhat x') =
      (Qhat (f x) - Qhat (f x')).comp (Bhat x) + (Qhat (f x')).comp (Bhat x - Bhat x') := by
    ext v; simp
  have hQ_diff : ‖Qhat (f x) - Qhat (f x')‖ ≤ M_Q * Lf ^ γ * dist x x' ^ γ := by
    have h1 := hQ_hold j j (f x) (f x') hfxj hfx'j hfxj hfx'j
    dsimp only [id_eq] at h1
    calc ‖Qhat (f x) - Qhat (f x')‖
        ≤ M_Q * dist (f x) (f x') ^ γ := h1
      _ ≤ M_Q * (Lf * dist x x') ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hfLip x x') hγ0.le) hMQ.le
      _ = M_Q * Lf ^ γ * dist x x' ^ γ := by rw [Real.mul_rpow hLf dist_nonneg]; ring
  have hBx_bd : ‖Bhat x‖ ≤ C_all ^ 2 * C_B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [Bhat, ContinuousLinearMap.comp_apply]
    calc ‖(e j).continuousLinearMapAt ℝ (f x) (B x ((e i).symmL ℝ x v))‖
        ≤ C_all * ‖B x ((e i).symmL ℝ x v)‖ := hCLM j (f x) hfxj _
      _ ≤ C_all * (C_B * ‖(e i).symmL ℝ x v‖) := mul_le_mul_of_nonneg_left (hBBd x _) hCall
      _ ≤ C_all * (C_B * (C_all * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSymm i x hxi v) hCB) hCall
      _ = C_all ^ 2 * C_B * ‖v‖ := by ring
  have hQx'_bd : ‖Qhat (f x')‖ ≤ C_all ^ 2 * C_Q := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [Qhat, ContinuousLinearMap.comp_apply]
    calc ‖(e j).continuousLinearMapAt ℝ (f x') (Q (f x') ((e j).symmL ℝ (f x') v))‖
        ≤ C_all * ‖Q (f x') ((e j).symmL ℝ (f x') v)‖ := hCLM j (f x') hfx'j _
      _ ≤ C_all * (C_Q * ‖(e j).symmL ℝ (f x') v‖) :=
          mul_le_mul_of_nonneg_left (hQBd (f x') _) hCall
      _ ≤ C_all * (C_Q * (C_all * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSymm j (f x') hfx'j v) hCQ) hCall
      _ = C_all ^ 2 * C_Q * ‖v‖ := by ring
  have hB_diff : ‖Bhat x - Bhat x'‖ ≤ M_B * dist x x' ^ γ := hB_hold i j x x' hxi hx'i hfxj hfx'j
  rw [hsplit]
  calc ‖(Qhat (f x) - Qhat (f x')).comp (Bhat x) + (Qhat (f x')).comp (Bhat x - Bhat x')‖
      ≤ ‖Qhat (f x) - Qhat (f x')‖ * ‖Bhat x‖ + ‖Qhat (f x')‖ * ‖Bhat x - Bhat x'‖ :=
        (norm_add_le _ _).trans
          (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ (M_Q * Lf ^ γ * dist x x' ^ γ) * (C_all ^ 2 * C_B) +
          (C_all ^ 2 * C_Q) * (M_B * dist x x' ^ γ) :=
        add_le_add (mul_le_mul hQ_diff hBx_bd (norm_nonneg _) (by positivity))
          (mul_le_mul hQx'_bd hB_diff (norm_nonneg _) (by positivity))
    _ = (M_Q * Lf ^ γ * (C_all ^ 2 * C_B) + C_all ^ 2 * C_Q * M_B) * dist x x' ^ γ := by ring
    _ ≤ M_QB * dist x x' ^ γ :=
        mul_le_mul_of_nonneg_right (by dsimp only [M_QB]; linarith)
          (Real.rpow_nonneg dist_nonneg γ)

/-- Post-composing a basewise `γ`-Hölder fiberwise map `φ` covering a Lipschitz base map `f`
with a basewise `γ`-Hölder linear fiberwise endomorphism `Q` yields a basewise `γ`-Hölder
fiberwise map `(x, v) ↦ Q (f x) (φ x v)`, provided `Q`, `φ`, and the trivializations satisfy
uniform linear-growth norm bounds. -/
theorem IsBaseHolderFiberMap.proj_comp
    {X F : Type*} {E : X → Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X → X} {Q : ∀ x : X, E x →L[ℝ] E x} {φ : ∀ x : X, E x → E (f x)}
    {ι : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {M_Q M_φ γ Lf C_all C_Q C_φ : ℝ}
    (hQ : IsBaseHolderAuto id Q e M_Q γ) (hφ : IsBaseHolderFiberMap f φ e M_φ γ)
    (hLf : 0 ≤ Lf) (hfLip : ∀ x y : X, dist (f x) (f y) ≤ Lf * dist x y)
    (hCall : 0 ≤ C_all) (hCQ : 0 ≤ C_Q) (hCφ : 0 ≤ C_φ)
    (hSymm : ∀ k, ∀ y ∈ (e k).baseSet, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_all * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ (e k).baseSet, ∀ w : E y,
      ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_all * ‖w‖)
    (hQBd : ∀ (x : X) (w : E x), ‖Q x w‖ ≤ C_Q * ‖w‖)
    (hφBd : ∀ (x : X) (w : E x), ‖φ x w‖ ≤ C_φ * ‖w‖) :
    ∃ M_Qφ : ℝ, IsBaseHolderFiberMap f (fun x v ↦ Q (f x) (φ x v)) e M_Qφ γ := by
  rcases isBaseHolderAuto_iff.mp hQ with ⟨hMQ, hγ0, hγ1, hQ_hold⟩
  rcases isBaseHolderFiberMap_iff.mp hφ with ⟨hMφ, _, _, hφ_hold⟩
  have hLfγ : 0 ≤ Lf ^ γ := Real.rpow_nonneg hLf γ
  let M_Qφ : ℝ := 1 + M_Q * Lf ^ γ * (C_all ^ 2 * C_φ) + C_all ^ 2 * C_Q * M_φ
  have hMQφ_pos : 0 < M_Qφ := by positivity
  refine ⟨M_Qφ, isBaseHolderFiberMap_iff.mpr ⟨hMQφ_pos, hγ0, hγ1,
    fun i j x x' v hxi hx'i hfxj hfx'j ↦ ?_⟩⟩
  let Qhat : X → (F →L[ℝ] F) := fun y ↦
    ((e j).continuousLinearMapAt ℝ y).comp ((Q y).comp ((e j).symmL ℝ y))
  let φhat : X → F := fun y ↦ (e j).continuousLinearMapAt ℝ (f y) (φ y ((e i).symmL ℝ y v))
  have hfac : ∀ y : X, f y ∈ (e j).baseSet →
      (e j).continuousLinearMapAt ℝ (f y) (Q (f y) (φ y ((e i).symmL ℝ y v))) =
        Qhat (f y) (φhat y) := by
    intro y hfy
    simp only [Qhat, φhat, ContinuousLinearMap.comp_apply]
    rw [(e j).symmL_continuousLinearMapAt (R := ℝ) hfy]
  rw [hfac x hfxj, hfac x' hfx'j]
  have hsplit : Qhat (f x) (φhat x) - Qhat (f x') (φhat x') =
      (Qhat (f x) - Qhat (f x')) (φhat x) + Qhat (f x') (φhat x - φhat x') := by
    simp only [FunLike.coe_sub, Pi.sub_apply, map_sub]
    abel
  have hQ_diff : ‖Qhat (f x) - Qhat (f x')‖ ≤ M_Q * Lf ^ γ * dist x x' ^ γ := by
    have h1 := hQ_hold j j (f x) (f x') hfxj hfx'j hfxj hfx'j
    dsimp only [id_eq] at h1
    calc ‖Qhat (f x) - Qhat (f x')‖
        ≤ M_Q * dist (f x) (f x') ^ γ := h1
      _ ≤ M_Q * (Lf * dist x x') ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hfLip x x') hγ0.le) hMQ.le
      _ = M_Q * Lf ^ γ * dist x x' ^ γ := by rw [Real.mul_rpow hLf dist_nonneg]; ring
  have hφx_bd : ‖φhat x‖ ≤ C_all ^ 2 * C_φ * ‖v‖ := by
    calc ‖(e j).continuousLinearMapAt ℝ (f x) (φ x ((e i).symmL ℝ x v))‖
        ≤ C_all * ‖φ x ((e i).symmL ℝ x v)‖ := hCLM j (f x) hfxj _
      _ ≤ C_all * (C_φ * ‖(e i).symmL ℝ x v‖) := mul_le_mul_of_nonneg_left (hφBd x _) hCall
      _ ≤ C_all * (C_φ * (C_all * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSymm i x hxi v) hCφ) hCall
      _ = C_all ^ 2 * C_φ * ‖v‖ := by ring
  have hQx'_app : ∀ u : F, ‖Qhat (f x') u‖ ≤ C_all ^ 2 * C_Q * ‖u‖ := fun u ↦ by
    simp only [Qhat, ContinuousLinearMap.comp_apply]
    calc ‖(e j).continuousLinearMapAt ℝ (f x') (Q (f x') ((e j).symmL ℝ (f x') u))‖
        ≤ C_all * ‖Q (f x') ((e j).symmL ℝ (f x') u)‖ := hCLM j (f x') hfx'j _
      _ ≤ C_all * (C_Q * ‖(e j).symmL ℝ (f x') u‖) :=
          mul_le_mul_of_nonneg_left (hQBd (f x') _) hCall
      _ ≤ C_all * (C_Q * (C_all * ‖u‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSymm j (f x') hfx'j u) hCQ) hCall
      _ = C_all ^ 2 * C_Q * ‖u‖ := by ring
  have hφ_diff : ‖φhat x - φhat x'‖ ≤ M_φ * dist x x' ^ γ * ‖v‖ :=
    hφ_hold i j x x' v hxi hx'i hfxj hfx'j
  rw [hsplit]
  calc ‖(Qhat (f x) - Qhat (f x')) (φhat x) + Qhat (f x') (φhat x - φhat x')‖
      ≤ ‖Qhat (f x) - Qhat (f x')‖ * ‖φhat x‖ + C_all ^ 2 * C_Q * ‖φhat x - φhat x'‖ :=
        (norm_add_le _ _).trans
          (add_le_add (ContinuousLinearMap.le_opNorm _ _) (hQx'_app (φhat x - φhat x')))
    _ ≤ (M_Q * Lf ^ γ * dist x x' ^ γ) * (C_all ^ 2 * C_φ * ‖v‖) +
          C_all ^ 2 * C_Q * (M_φ * dist x x' ^ γ * ‖v‖) :=
        add_le_add (mul_le_mul hQ_diff hφx_bd (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hφ_diff (by positivity))
    _ = (M_Q * Lf ^ γ * (C_all ^ 2 * C_φ) + C_all ^ 2 * C_Q * M_φ) * dist x x' ^ γ * ‖v‖ := by
        ring
    _ ≤ M_Qφ * dist x x' ^ γ * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [M_Qφ]; linarith)
            (Real.rpow_nonneg dist_nonneg γ))
          (norm_nonneg v)

end ProjectionComposition

section RestrictedOperators

/-- For a continuous linear bundle automorphism `A` covering a bi-Lipschitz homeomorphism `f` over
a compact metric base `X` that is basewise `β`-Hölder on a finite linear trivializing cover `e`,
the inverse bundle step `bundleInvStep f A` covering `f.symm` is also basewise `β`-Hölder on `e`. -/
theorem exists_baseHolder_bundleInvStep
    {X F : Type*} {E : X → Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    (hA_cont : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A β : ℝ} (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β) :
    ∃ M_inv : ℝ,
      IsBaseHolderAuto f.symm (fun x ↦ (bundleInvStep f A x).toContinuousLinearMap) e M_inv β := by
  rcases isBiLipschitzHomeomorph_iff.mp hf with ⟨hℓf, _, _, hfSymm⟩
  rcases isBaseHolderAuto_iff.mp hHolderA with ⟨hMA, hβ0, hβ1, hA_hold⟩
  obtain ⟨C_all, hCall, hSymm, hCLM⟩ := exists_chart_norm_bounds_on_baseSet hA_cont hcover hHolderA
  obtain ⟨C_inv, hCinv, hInvBd⟩ := exists_uniform_opBound_on_bundle f.symm
    (fun x ↦ (bundleInvStep f A x).toContinuousLinearMap) (continuous_bundleInvStep f A hA_cont)
  let M_inv : ℝ := (C_all ^ 2 * C_inv) ^ 2 * M_A * ℓf ^ β
  have hMinv : 0 < M_inv := by positivity
  refine ⟨M_inv, isBaseHolderAuto_iff.mpr ⟨hMinv, hβ0, hβ1,
    fun i j x x' hxi hx'i hfxj hfx'j ↦ ?_⟩⟩
  let B : X → (F →L[ℝ] F) := fun y ↦
    ((e j).continuousLinearMapAt ℝ (f.symm y)).comp
      ((bundleInvStep f A y).toContinuousLinearMap.comp ((e i).symmL ℝ y))
  let T : X → (F →L[ℝ] F) := fun y ↦
    ((e i).continuousLinearMapAt ℝ (f (f.symm y))).comp
      ((A (f.symm y)).toContinuousLinearMap.comp ((e j).symmL ℝ (f.symm y)))
  have hB_bd : ∀ y : X, y ∈ (e i).baseSet → f.symm y ∈ (e j).baseSet →
      ‖B y‖ ≤ C_all ^ 2 * C_inv := by
    intro y hy hfy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    calc ‖(e j).continuousLinearMapAt ℝ (f.symm y) (bundleInvStep f A y ((e i).symmL ℝ y v))‖
        ≤ C_all * ‖bundleInvStep f A y ((e i).symmL ℝ y v)‖ := hCLM j (f.symm y) hfy _
      _ ≤ C_all * (C_inv * ‖(e i).symmL ℝ y v‖) :=
          mul_le_mul_of_nonneg_left (hInvBd y _) (by positivity)
      _ ≤ C_all * (C_inv * (C_all * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hSymm i y hy v) hCinv.le) (by positivity)
      _ = C_all ^ 2 * C_inv * ‖v‖ := by ring
  have hclm_tr : ∀ {a b : X} (hab : a = b) (w : E a),
      (e i).continuousLinearMapAt ℝ b (bundleFiberTransport E hab w) =
        (e i).continuousLinearMapAt ℝ a w := by
    rintro _ _ rfl _; rfl
  have hTB : ∀ y : X, y ∈ (e i).baseSet → f.symm y ∈ (e j).baseSet →
      (T y).comp (B y) = ContinuousLinearMap.id ℝ F := by
    intro y hy hfy; ext v
    simp only [T, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [(e j).symmL_continuousLinearMapAt (R := ℝ) hfy, A_apply_bundleInvStep,
      hclm_tr, (e i).continuousLinearMapAt_symmL (R := ℝ) hy]
  have hBT : ∀ y : X, y ∈ (e i).baseSet → f.symm y ∈ (e j).baseSet →
      (B y).comp (T y) = ContinuousLinearMap.id ℝ F := by
    intro y hy hfy; ext v
    simp only [T, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe]
    have hstep1 : (e i).symmL ℝ y ((e i).continuousLinearMapAt ℝ (f (f.symm y))
        (A (f.symm y) ((e j).symmL ℝ (f.symm y) v))) =
        bundleFiberTransport E (f.apply_symm_apply y)
          (A (f.symm y) ((e j).symmL ℝ (f.symm y) v)) := by
      rw [← hclm_tr (f.apply_symm_apply y), (e i).symmL_continuousLinearMapAt (R := ℝ) hy]
    rw [hstep1]
    have hinv : bundleInvStep f A y
        (bundleFiberTransport E (f.apply_symm_apply y)
          (A (f.symm y) ((e j).symmL ℝ (f.symm y) v))) = (e j).symmL ℝ (f.symm y) v := by
      apply (A (f.symm y)).injective
      rw [A_apply_bundleInvStep, bundleFiberTransport_trans]; rfl
    rw [hinv, (e j).continuousLinearMapAt_symmL (R := ℝ) hfy]
  have hresolvent : B x - B x' = (B x).comp ((T x' - T x).comp (B x')) := by
    have h1 : (B x).comp ((T x' - T x).comp (B x')) =
        (B x).comp ((T x').comp (B x')) - ((B x).comp (T x)).comp (B x') := by ext v; simp
    rw [h1, hTB x' hx'i hfx'j, hBT x hxi hfxj,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  have hT_diff : ‖T x' - T x‖ ≤ M_A * ℓf ^ β * dist x x' ^ β := by
    have hf1 : f (f.symm x') ∈ (e i).baseSet := by rwa [f.apply_symm_apply]
    have hf2 : f (f.symm x) ∈ (e i).baseSet := by rwa [f.apply_symm_apply]
    calc ‖T x' - T x‖
        ≤ M_A * dist (f.symm x') (f.symm x) ^ β :=
          hA_hold j i (f.symm x') (f.symm x) hfx'j hfxj hf1 hf2
      _ = M_A * dist (f.symm x) (f.symm x') ^ β := by rw [dist_comm]
      _ ≤ M_A * (ℓf * dist x x') ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hfSymm x x') hβ0.le) hMA.le
      _ = M_A * ℓf ^ β * dist x x' ^ β := by rw [Real.mul_rpow hℓf.le dist_nonneg]; ring
  change ‖B x - B x'‖ ≤ M_inv * dist x x' ^ β
  rw [hresolvent]
  calc ‖(B x).comp ((T x' - T x).comp (B x'))‖
      ≤ ‖B x‖ * (‖T x' - T x‖ * ‖B x'‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (C_all ^ 2 * C_inv) * ((M_A * ℓf ^ β * dist x x' ^ β) * (C_all ^ 2 * C_inv)) :=
        mul_le_mul (hB_bd x hxi hfxj)
          (mul_le_mul hT_diff (hB_bd x' hx'i hfx'j) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = M_inv * dist x x' ^ β := by dsimp only [M_inv]; ring

/-- Given basewise `γ`-Hölder regularity (`0 < γ ≤ β`) for a continuous bundle projection `P` and
its complement `id - P`, any linearly bounded basewise `β`-Hölder fiberwise map `φ` covering the
bi-Lipschitz homeomorphism `f` has basewise `γ`-Hölder stable and unstable projections
`φ^s x v = P (f x) (φ x v)` and `φ^u x v = φ x v - P (f x) (φ x v)` at the same exponent `γ`. -/
theorem exists_baseHolder_proj_fiberMap
    {X F : Type*} {E : X → Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
    (hA_cont : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A β : ℝ} (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    {M_P γ : ℝ} (hγ0 : 0 < γ) (hγβ : γ ≤ β)
    (hHolderP : IsBaseHolderAuto id P e M_P γ)
    (hHolderQ : IsBaseHolderAuto id (fun x ↦ ContinuousLinearMap.id ℝ (E x) - P x) e M_P γ)
    {φ : ∀ x : X, E x → E (f x)} {M_φ C_φ : ℝ}
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β)
    (hCφ : 0 ≤ C_φ) (hφBd : ∀ (x : X) (w : E x), ‖φ x w‖ ≤ C_φ * ‖w‖) :
    ∃ M_φs M_φu : ℝ,
      IsBaseHolderFiberMap f (fun x v ↦ P (f x) (φ x v)) e M_φs γ ∧
      IsBaseHolderFiberMap f (fun x v ↦ φ x v - P (f x) (φ x v)) e M_φu γ := by
  rcases isBiLipschitzHomeomorph_iff.mp hf with ⟨_, hLf, hfLip, _⟩
  obtain ⟨M_φ', hφ_γ⟩ := hHolderφ.mono_exp hγ0 hγβ
  obtain ⟨C_all, hCall, hSymm, hCLM⟩ := exists_chart_norm_bounds_on_baseSet hA_cont hcover hHolderA
  obtain ⟨C_P, hCP, hPBd⟩ := exists_uniform_opBound_on_bundle id P hP_cont
  have hQBd : ∀ (x : X) (w : E x),
      ‖(ContinuousLinearMap.id ℝ (E x) - P x) w‖ ≤ (1 + C_P) * ‖w‖ := fun x w ↦ by
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply]
    calc ‖w - P x w‖ ≤ ‖w‖ + ‖P x w‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + C_P * ‖w‖ := add_le_add le_rfl (hPBd x w)
      _ = (1 + C_P) * ‖w‖ := by ring
  obtain ⟨M_φs, hφs⟩ := IsBaseHolderFiberMap.proj_comp hHolderP hφ_γ hLf.le hfLip
    (zero_le_one.trans hCall) hCP.le hCφ hSymm hCLM hPBd hφBd
  obtain ⟨M_φu, hφu⟩ := IsBaseHolderFiberMap.proj_comp hHolderQ hφ_γ hLf.le hfLip
    (zero_le_one.trans hCall) (by positivity) hCφ hSymm hCLM hQBd hφBd
  refine ⟨M_φs, M_φu, hφs, ?_⟩
  simpa only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply] using hφu

/-- For a hyperbolic vector bundle automorphism `A` covering a bi-Lipschitz homeomorphism `f` over
a compact metric base `X` that is basewise `β`-Hölder on a finite linear trivializing cover `e`,
and any linearly bounded basewise `β`-Hölder fiberwise map `φ` covering `f`, there exists a common
exponent `0 < γ ≤ β` (`γ < 1`) at which `P`, `id - P`, the restricted linear parts
`A^s x = (P (f x)).comp (A x)` and `A^u x = (id - P (f x)).comp (A x)`, and the projected fiberwise
maps `φ^s x v = P (f x) (φ x v)` and `φ^u x v = φ x v - P (f x) (φ x v)` are all basewise
`γ`-Hölder. -/
theorem exists_baseHolder_restrictedOps
    {X F : Type*} {E : X → Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x} {C lam : ℝ}
    (hwith : IsHyperbolicBundleAutoWith F E f A P C lam)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A β : ℝ} (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    {φ : ∀ x : X, E x → E (f x)} {M_φ C_φ : ℝ}
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β)
    (hCφ : 0 ≤ C_φ) (hφBd : ∀ (x : X) (w : E x), ‖φ x w‖ ≤ C_φ * ‖w‖) :
    ∃ γ M_P M_As M_Au M_φs M_φu : ℝ,
      0 < γ ∧ γ ≤ β ∧ γ < 1 ∧
      IsBaseHolderAuto id P e M_P γ ∧
      IsBaseHolderAuto id (fun x ↦ ContinuousLinearMap.id ℝ (E x) - P x) e M_P γ ∧
      IsBaseHolderAuto f (fun x ↦ (P (f x)).comp (A x).toContinuousLinearMap) e M_As γ ∧
      IsBaseHolderAuto f
        (fun x ↦ (ContinuousLinearMap.id ℝ (E (f x)) - P (f x)).comp
          (A x).toContinuousLinearMap) e M_Au γ ∧
      IsBaseHolderFiberMap f (fun x v ↦ P (f x) (φ x v)) e M_φs γ ∧
      IsBaseHolderFiberMap f (fun x v ↦ φ x v - P (f x) (φ x v)) e M_φu γ := by
  rcases isHyperbolicBundleAutoWith_iff.mp hwith with ⟨_, _, _, hA_cont, _, _, hP_cont, _, _⟩
  rcases isBiLipschitzHomeomorph_iff.mp hf with ⟨_, hLf, hfLip, _⟩
  obtain ⟨M_P, γ, _, hγ0, hγβ, hγ1, hHolderP, hHolderQ⟩ :=
    exists_baseHolder_splittingProj hwith hf hcover hHolderA
  obtain ⟨M_A', hA_γ⟩ := hHolderA.mono_exp hγ0 hγβ
  obtain ⟨C_all, hCall, hSymm, hCLM⟩ := exists_chart_norm_bounds_on_baseSet hA_cont hcover hHolderA
  obtain ⟨C_A, hCA, hABd⟩ :=
    exists_uniform_opBound_on_bundle f (fun x ↦ (A x).toContinuousLinearMap) hA_cont
  obtain ⟨C_P, hCP, hPBd⟩ := exists_uniform_opBound_on_bundle id P hP_cont
  have hQBd : ∀ (x : X) (w : E x),
      ‖(ContinuousLinearMap.id ℝ (E x) - P x) w‖ ≤ (1 + C_P) * ‖w‖ := fun x w ↦ by
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply]
    calc ‖w - P x w‖ ≤ ‖w‖ + ‖P x w‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + C_P * ‖w‖ := add_le_add le_rfl (hPBd x w)
      _ = (1 + C_P) * ‖w‖ := by ring
  obtain ⟨M_As, hAs⟩ := IsBaseHolderAuto.proj_comp hHolderP hA_γ hLf.le hfLip
    (zero_le_one.trans hCall) hCP.le hCA.le hSymm hCLM hPBd hABd
  obtain ⟨M_Au, hAu⟩ := IsBaseHolderAuto.proj_comp hHolderQ hA_γ hLf.le hfLip
    (zero_le_one.trans hCall) (by positivity) hCA.le hSymm hCLM hQBd hABd
  obtain ⟨M_φs, M_φu, hφs, hφu⟩ := exists_baseHolder_proj_fiberMap hA_cont hP_cont hf hcover
    hHolderA hγ0 hγβ hHolderP hHolderQ hHolderφ hCφ hφBd
  exact ⟨γ, M_P, M_As, M_Au, M_φs, M_φu, hγ0, hγβ, hγ1, hHolderP, hHolderQ, hAs, hAu, hφs, hφu⟩

end RestrictedOperators

end Papers.arxiv_2607_26603
