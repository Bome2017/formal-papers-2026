module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam
   Ho-Nguyen, "Auto-Conditioned Frank-Wolfe Algorithms", arXiv:2605.15512,
   https://arxiv.org/abs/2605.15512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15512.ActiveSet

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finsupp.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Away-Step Frank-Wolfe Subroutine

Formalization of the away-step Frank-Wolfe (`AFW`) direction-finding subroutine
(`\label{alg:away-sub}`) and its admissibility and iteration lower bound (`\label{lem:away-sub}`,
`\label{eq:afw:lb}`) from Section 2.4 (`\label{sec:AFW-subroutine}`) of
*Auto-Conditioned Frank-Wolfe Algorithms* (`arXiv:2605.15512`).

At each step, `afwSubroutine` compares `⟪gradf x_t, x_t - v_t⟫` against `⟪gradf x_t, s_t - x_t⟫`,
maintaining a proper finitely supported representation `IsActiveSetRep A x_t α_t` without requiring
`A.Finite`. Every non-good significant-descent step (`k ∈ \mathcal{I}_η \setminus \mathcal{G}`,
`η < 2`) is shown to be an accepted drop step that strictly decreases `α_k.support.card`, bounding
bad significant-descent steps by `(t + 1) / 2`.

## Main declarations

- `Papers.«arxiv-2605.15512».afwFwUpdateWeights`,
  `Papers.«arxiv-2605.15512».afwAwUpdateWeights`: weight updates for accepted Frank-Wolfe and away
  steps (`unified.tex:666-679`), with support cardinality bounds and `IsActiveSetRep` preservation.
- `Papers.«arxiv-2605.15512».afwSubroutine`: away-step Frank-Wolfe subroutine
  (`\label{alg:away-sub}`).
- `Papers.«arxiv-2605.15512».afw_weight_lt_one_of_aw`: strict bound `α s < 1` in the away branch.
- `Papers.«arxiv-2605.15512».afw_isActiveSetRep`: inductive active-set representation invariant.
- `Papers.«arxiv-2605.15512».afw_good_sig_card_ge`: cardinality lower bound `\label{eq:afw:lb}`.
- `Papers.«arxiv-2605.15512».afw_goodIterSet_infinite`,
  `Papers.«arxiv-2605.15512».afw_convex_gap_one`,
  `Papers.«arxiv-2605.15512».afw_isAdmissibleSubroutine`: `\label{lem:away-sub}`.

## Source correspondence

- `unified.tex` (`arXiv:2605.15512`): `\label{alg:away-sub}`, `\label{sec:AFW-subroutine}`,
  `\label{lem:away-sub}`, `\label{eq:afw:lb}` (`unified.tex:158-177`, `unified.tex:660-758`).

## Formalization notes

The `0 < L₀ ≤ L` and `IsAdmissibleDamping` requirements in `\label{lem:away-sub}` come from invoking
`\label{lemma:index}`, as noted in `Papers/arxiv-2605.15512/Framework.lean`.
-/

public section

namespace Papers.arxiv_2605_15512

open Set
open scoped RealInnerProductSpace

section WeightUpdates

/-- Accepted Frank-Wolfe step weight update (`unified.tex:666-670`):
`α_{u, t+1} = (1 - γ) α_{u, t} + γ 1_{u = v}`. -/
noncomputable def afwFwUpdateWeights {E : Type*} (α : E →₀ ℝ) (v : E) (γ : ℝ) : E →₀ ℝ :=
  (1 - γ) • α + Finsupp.single v γ

/-- Accepted away step weight update (`unified.tex:673-679`):
`α_{u, t+1} = (1 + γ) α_{u, t} - γ 1_{u = s}`. -/
noncomputable def afwAwUpdateWeights {E : Type*} (α : E →₀ ℝ) (s : E) (γ : ℝ) : E →₀ ℝ :=
  (1 + γ) • α - Finsupp.single s γ

theorem afwFwUpdateWeights_def {E : Type*} (α : E →₀ ℝ) (v : E) (γ : ℝ) :
    afwFwUpdateWeights α v γ = (1 - γ) • α + Finsupp.single v γ := by
  simp [afwFwUpdateWeights]

theorem afwAwUpdateWeights_def {E : Type*} (α : E →₀ ℝ) (s : E) (γ : ℝ) :
    afwAwUpdateWeights α s γ = (1 + γ) • α - Finsupp.single s γ := by
  simp [afwAwUpdateWeights]

@[simp]
theorem afwFwUpdateWeights_apply {E : Type*} (α : E →₀ ℝ) (v : E) (γ : ℝ) (u : E) :
    afwFwUpdateWeights α v γ u = (1 - γ) * α u + Finsupp.single v γ u := by
  simp [afwFwUpdateWeights]

@[simp]
theorem afwAwUpdateWeights_apply {E : Type*} (α : E →₀ ℝ) (s : E) (γ : ℝ) (u : E) :
    afwAwUpdateWeights α s γ u = (1 + γ) * α u - Finsupp.single s γ u := by
  simp [afwAwUpdateWeights]

theorem afwFwUpdateWeights_apply_same {E : Type*} (α : E →₀ ℝ) (v : E) (γ : ℝ) :
    afwFwUpdateWeights α v γ v = (1 - γ) * α v + γ := by
  simp [afwFwUpdateWeights]

theorem afwFwUpdateWeights_apply_of_ne {E : Type*} (α : E →₀ ℝ) {v u : E} (γ : ℝ) (huv : u ≠ v) :
    afwFwUpdateWeights α v γ u = (1 - γ) * α u := by
  classical simp [huv.symm]

theorem afwAwUpdateWeights_apply_same {E : Type*} (α : E →₀ ℝ) (s : E) (γ : ℝ) :
    afwAwUpdateWeights α s γ s = (1 + γ) * α s - γ := by
  simp [afwAwUpdateWeights]

theorem afwAwUpdateWeights_apply_of_ne {E : Type*} (α : E →₀ ℝ) {s u : E} (γ : ℝ) (hus : u ≠ s) :
    afwAwUpdateWeights α s γ u = (1 + γ) * α u := by
  classical simp [hus.symm]

/-- Support of a Frank-Wolfe weight update is contained in `insert v α.support`. -/
theorem support_afwFwUpdateWeights_subset {E : Type*} [DecidableEq E] (α : E →₀ ℝ) (v : E)
    (γ : ℝ) :
    (afwFwUpdateWeights α v γ).support ⊆ insert v α.support := by
  intro u hu
  by_cases huv : u = v
  · exact huv ▸ Finset.mem_insert_self v α.support
  · refine Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr fun hαu ↦ ?_)
    rw [Finsupp.mem_support_iff, afwFwUpdateWeights_apply_of_ne α γ huv, hαu, mul_zero] at hu
    exact hu rfl

/-- A Frank-Wolfe weight update increases active-set cardinality by at most `1`. -/
theorem card_support_afwFwUpdateWeights_le {E : Type*} (α : E →₀ ℝ) (v : E) (γ : ℝ) :
    (afwFwUpdateWeights α v γ).support.card ≤ α.support.card + 1 := by
  classical
  exact (Finset.card_le_card (support_afwFwUpdateWeights_subset α v γ)).trans
    (Finset.card_insert_le v α.support)

/-- Support of an away weight update at an active atom `s ∈ α.support` stays inside `α.support`. -/
theorem support_afwAwUpdateWeights_subset {E : Type*} {α : E →₀ ℝ} {s : E} (hs : s ∈ α.support)
    (γ : ℝ) :
    (afwAwUpdateWeights α s γ).support ⊆ α.support := by
  intro u hu
  by_cases hus : u = s
  · exact hus ▸ hs
  · refine Finsupp.mem_support_iff.mpr fun hαu ↦ ?_
    rw [Finsupp.mem_support_iff, afwAwUpdateWeights_apply_of_ne α γ hus, hαu, mul_zero] at hu
    exact hu rfl

/-- An away weight update at `s ∈ α.support` never increases active-set cardinality. -/
theorem card_support_afwAwUpdateWeights_le {E : Type*} {α : E →₀ ℝ} {s : E} (hs : s ∈ α.support)
    (γ : ℝ) :
    (afwAwUpdateWeights α s γ).support.card ≤ α.support.card :=
  Finset.card_le_card (support_afwAwUpdateWeights_subset hs γ)

/-- At maximal away stepsize `γ = α s / (1 - α s)` (`α s < 1`), atom `s` is dropped from the
support: `(afwAwUpdateWeights α s (α s / (1 - α s))).support = α.support.erase s`. -/
theorem support_afwAwUpdateWeights_drop {E : Type*} [DecidableEq E] {α : E →₀ ℝ} {s : E}
    (hlt : α s < 1) :
    (afwAwUpdateWeights α s (α s / (1 - α s))).support = α.support.erase s := by
  have h1m : 0 < 1 - α s := sub_pos.mpr hlt
  have h1p : 0 < 1 + α s / (1 - α s) := by
    have heq : 1 + α s / (1 - α s) = 1 / (1 - α s) := by field_simp [h1m.ne']; ring
    rw [heq]; positivity
  ext u
  rw [Finsupp.mem_support_iff, Finset.mem_erase]
  by_cases hus : u = s
  · subst hus
    have hzero : afwAwUpdateWeights α u (α u / (1 - α u)) u = 0 := by
      rw [afwAwUpdateWeights_apply_same]; field_simp [h1m.ne']; ring
    simp [hzero]
  · rw [afwAwUpdateWeights_apply_of_ne _ _ hus]
    simp [hus, h1p.ne', Finsupp.mem_support_iff]

/-- Cardinality form of `support_afwAwUpdateWeights_drop`: a maximal away step at `s ∈ α.support`
drops active-set size by `1`. -/
theorem card_support_afwAwUpdateWeights_drop {E : Type*} {α : E →₀ ℝ} {s : E}
    (hs : s ∈ α.support) (hlt : α s < 1) :
    (afwAwUpdateWeights α s (α s / (1 - α s))).support.card = α.support.card - 1 := by
  classical
  rw [support_afwAwUpdateWeights_drop hlt, Finset.card_erase_of_mem hs]

/-- Preservation of `IsActiveSetRep` under a Frank-Wolfe step `x - γ • (x - v)` for `γ ∈ [0, 1]`. -/
theorem isActiveSetRep_afwFwUpdateWeights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {x v : E} {α : E →₀ ℝ} {γ : ℝ}
    (hrep : IsActiveSetRep A x α) (hv : v ∈ A) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsActiveSetRep A (x - γ • (x - v)) (afwFwUpdateWeights α v γ) := by
  classical
  set β := afwFwUpdateWeights α v γ
  have h1m : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hsub : β.support ⊆ insert v α.support := support_afwFwUpdateWeights_subset α v γ
  have hα_sum : ∑ u ∈ insert v α.support, α u = 1 := by
    rw [← hrep.sum_eq_one]
    exact (Finset.sum_subset (Finset.subset_insert v α.support)
      (fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu)).symm
  have hα_combo : ∑ u ∈ insert v α.support, α u • u = x := by
    rw [← hrep.combo_eq]
    exact (Finset.sum_subset (Finset.subset_insert v α.support)
      (fun u _ hu ↦ by rw [Finsupp.notMem_support_iff.mp hu, zero_smul])).symm
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, ?_, ?_⟩
  · by_cases huv : u = v
    · subst huv; rw [afwFwUpdateWeights_apply_same]
      exact add_nonneg (mul_nonneg h1m (hrep.nonneg u)) hγ0
    · rw [afwFwUpdateWeights_apply_of_ne α γ huv]; exact mul_nonneg h1m (hrep.nonneg u)
  · rcases Finset.mem_insert.mp (hsub hu) with rfl | huα
    · exact hv
    · exact hrep.support_subset huα
  · calc ∑ u ∈ β.support, β u
        = ∑ u ∈ insert v α.support, β u :=
          Finset.sum_subset hsub (fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu)
      _ = ∑ u ∈ insert v α.support, ((1 - γ) * α u + if u = v then γ else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases huv : u = v
          · subst huv; simp [β]
          · simp [β, huv, afwFwUpdateWeights_apply_of_ne α γ huv]
      _ = (1 - γ) * (∑ u ∈ insert v α.support, α u) + γ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ = 1 := by rw [hα_sum]; ring
  · calc ∑ u ∈ β.support, β u • u
        = ∑ u ∈ insert v α.support, β u • u :=
          Finset.sum_subset hsub (fun u _ hu ↦ by
            rw [Finsupp.notMem_support_iff.mp hu, zero_smul])
      _ = ∑ u ∈ insert v α.support, (((1 - γ) * α u) • u + if u = v then γ • v else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases huv : u = v
          · subst huv; simp [β, add_smul]
          · simp [β, huv, afwFwUpdateWeights_apply_of_ne α γ huv]
      _ = (1 - γ) • (∑ u ∈ insert v α.support, α u • u) + γ • v := by
          rw [Finset.sum_add_distrib]; congr 1
          · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun u _ ↦ mul_smul _ _ _
          · simp
      _ = x - γ • (x - v) := by rw [hα_combo]; module

/-- Preservation of `IsActiveSetRep` under an away step `x - γ • (s - x)` for
`γ ∈ [0, α s / (1 - α s)]` (`α s < 1`, `unified.tex:703-710`). -/
theorem isActiveSetRep_afwAwUpdateWeights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {x s : E} {α : E →₀ ℝ} {γ : ℝ}
    (hrep : IsActiveSetRep A x α) (hs : s ∈ α.support) (hlt : α s < 1)
    (hγ0 : 0 ≤ γ) (hγmax : γ ≤ α s / (1 - α s)) :
    IsActiveSetRep A (x - γ • (s - x)) (afwAwUpdateWeights α s γ) := by
  classical
  set β := afwAwUpdateWeights α s γ
  have h1m : 0 < 1 - α s := sub_pos.mpr hlt
  have h1p : 0 ≤ 1 + γ := by linarith
  have hsub : β.support ⊆ α.support := support_afwAwUpdateWeights_subset hs γ
  refine ⟨fun u ↦ ?_, fun u hu ↦ hrep.support_subset (hsub hu), ?_, ?_⟩
  · by_cases hus : u = s
    · subst hus; rw [afwAwUpdateWeights_apply_same]
      linarith [(le_div_iff₀ h1m).mp hγmax]
    · rw [afwAwUpdateWeights_apply_of_ne α γ hus]; exact mul_nonneg h1p (hrep.nonneg u)
  · calc ∑ u ∈ β.support, β u
        = ∑ u ∈ α.support, β u :=
          Finset.sum_subset hsub (fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu)
      _ = ∑ u ∈ α.support, ((1 + γ) * α u - if u = s then γ else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hus : u = s
          · subst hus; simp [β]
          · simp [β, hus, afwAwUpdateWeights_apply_of_ne α γ hus]
      _ = (1 + γ) * (∑ u ∈ α.support, α u) - γ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [hs]
      _ = 1 := by rw [hrep.sum_eq_one]; ring
  · calc ∑ u ∈ β.support, β u • u
        = ∑ u ∈ α.support, β u • u :=
          Finset.sum_subset hsub (fun u _ hu ↦ by
            rw [Finsupp.notMem_support_iff.mp hu, zero_smul])
      _ = ∑ u ∈ α.support, (((1 + γ) * α u) • u - if u = s then γ • s else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hus : u = s
          · subst hus; simp [β, sub_smul]
          · simp [β, hus, afwAwUpdateWeights_apply_of_ne α γ hus]
      _ = (1 + γ) • (∑ u ∈ α.support, α u • u) - γ • s := by
          rw [Finset.sum_sub_distrib]; congr 1
          · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun u _ ↦ mul_smul _ _ _
          · simp [hs]
      _ = x - γ • (s - x) := by rw [hrep.combo_eq]; module

end WeightUpdates

section SubroutineAndInvariant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Away-step Frank-Wolfe subroutine (`\label{alg:away-sub}`, `unified.tex:158-177`):
maintains finitely supported weights `α : E →₀ ℝ`, selects `s_t = amo t x_t α_t.support`, chooses
the Frank-Wolfe step `(x_t - v_t, 1)` when `⟪gradf x_t, s_t - x_t⟫ ≤ ⟪gradf x_t, x_t - v_t⟫` and
the away step `(s_t - x_t, α_t s_t / (1 - α_t s_t))` otherwise, and updates `α_t` whenever the
trial point is accepted. -/
noncomputable def afwSubroutine (gradf : E → E) (amo : ℕ → E → Finset E → E) :
    AcFwSubroutine E (E →₀ ℝ) where
  init x₀ := Finsupp.single x₀ 1
  step t x v α :=
    let s := amo t x α.support
    if ⟪gradf x, s - x⟫ ≤ ⟪gradf x, x - v⟫ then
      (x - v, (1 : WithTop ℝ))
    else
      (s - x, ((α s / (1 - α s) : ℝ) : WithTop ℝ))
  advance t x v γ accepted α :=
    if accepted then
      let s := amo t x α.support
      if ⟪gradf x, s - x⟫ ≤ ⟪gradf x, x - v⟫ then
        afwFwUpdateWeights α v γ
      else
        afwAwUpdateWeights α s γ
    else
      α

@[simp]
theorem afwSubroutine_init (gradf : E → E) (amo : ℕ → E → Finset E → E) (x₀ : E) :
    (afwSubroutine gradf amo).init x₀ = Finsupp.single x₀ 1 := by
  simp [afwSubroutine]

theorem afwSubroutine_step_fw {gradf : E → E} {amo : ℕ → E → Finset E → E}
    {t : ℕ} {x v : E} {α : E →₀ ℝ}
    (hfw : ⟪gradf x, amo t x α.support - x⟫ ≤ ⟪gradf x, x - v⟫) :
    (afwSubroutine gradf amo).step t x v α = (x - v, (1 : WithTop ℝ)) := by
  simp [afwSubroutine, hfw]

theorem afwSubroutine_step_aw {gradf : E → E} {amo : ℕ → E → Finset E → E}
    {t : ℕ} {x v : E} {α : E →₀ ℝ}
    (haw : ¬ ⟪gradf x, amo t x α.support - x⟫ ≤ ⟪gradf x, x - v⟫) :
    (afwSubroutine gradf amo).step t x v α =
      (amo t x α.support - x,
        ((α (amo t x α.support) / (1 - α (amo t x α.support)) : ℝ) : WithTop ℝ)) := by
  simp [afwSubroutine, haw]

theorem afwSubroutine_advance_eq (gradf : E → E) (amo : ℕ → E → Finset E → E)
    (t : ℕ) (x v : E) (γ : ℝ) (accepted : Bool) (α : E →₀ ℝ) :
    (afwSubroutine gradf amo).advance t x v γ accepted α =
      if accepted then
        if ⟪gradf x, amo t x α.support - x⟫ ≤ ⟪gradf x, x - v⟫ then
          afwFwUpdateWeights α v γ
        else
          afwAwUpdateWeights α (amo t x α.support) γ
      else
        α := by
  simp [afwSubroutine]

/-- The directional inner product selected by `afwSubroutine` equals the maximum of the away and
Frank-Wolfe directional inner products (`unified.tex:1515-1520`). -/
theorem afwSubroutine_inner_dir (gradf : E → E) (amo : ℕ → E → Finset E → E)
    (t : ℕ) (x v : E) (α : E →₀ ℝ) :
    ⟪gradf x, ((afwSubroutine gradf amo).step t x v α).1⟫ =
      max ⟪gradf x, amo t x α.support - x⟫ ⟪gradf x, x - v⟫ := by
  by_cases hfw : ⟪gradf x, amo t x α.support - x⟫ ≤ ⟪gradf x, x - v⟫
  · rw [afwSubroutine_step_fw hfw, max_eq_right hfw]
  · rw [afwSubroutine_step_aw hfw, max_eq_left (le_of_not_ge hfw)]

/-- In the away branch (`¬ ⟪gradf x, s - x⟫ ≤ ⟪gradf x, x - v⟫`), the active atom `s` necessarily
has weight `α s < 1`: if `α s = 1`, then `x = s` so `⟪gradf x, s - x⟫ = 0 ≤ ⟪gradf x, x - v⟫`. -/
theorem afw_weight_lt_one_of_aw {A : Set E} {x v s : E} {α : E →₀ ℝ} {gradf : E → E}
    (hrep : IsActiveSetRep A x α) (hs : s ∈ α.support)
    (hlmo : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v)
    (haw : ¬ ⟪gradf x, s - x⟫ ≤ ⟪gradf x, x - v⟫) :
    α s < 1 := by
  classical
  by_contra hnot_lt
  have hαs_eq : α s = 1 := le_antisymm (hrep.le_one s) (not_lt.mp hnot_lt)
  have herase_empty : α.support.erase s = ∅ := by
    by_contra hne
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hu_pos : 0 < α u := hrep.pos_of_mem_support (Finset.mem_of_mem_erase hu)
    have hrest_ge : α u ≤ ∑ z ∈ α.support.erase s, α z :=
      Finset.single_le_sum (fun z _ ↦ hrep.nonneg z) hu
    have hsum := Finset.add_sum_erase α.support α hs
    rw [hrep.sum_eq_one, hαs_eq] at hsum
    linarith
  have hx_eq : x = s := by
    have hcombo := Finset.add_sum_erase α.support (fun z ↦ α z • z) hs
    rw [hrep.combo_eq, herase_empty, Finset.sum_empty, add_zero, hαs_eq, one_smul] at hcombo
    exact hcombo.symm
  subst hx_eq
  have hfw_nonneg : 0 ≤ ⟪gradf x, x - v⟫ := lmo_inner_sub_nonneg hrep.mem_convexHull hlmo
  simp only [sub_self, inner_zero_right] at haw
  exact haw hfw_nonneg

private lemma afw_step_fw_dir_gmax {f : E → ℝ} {gradf : E → E} {rSeq : ℕ → ℝ}
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ} {t : ℕ}
    (hfw : ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
      amo t (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t)
        (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t).support -
        acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫ ≤
      ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
        acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t -
          acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫) :
    acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t =
      acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t -
        acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t ∧
      acFwGammaMax f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t = (1 : WithTop ℝ) := by
  rw [acFwDir_def, acFwGammaMax_def, afwSubroutine_step_fw hfw]
  exact ⟨rfl, rfl⟩

private lemma afw_step_aw_dir_gmax {f : E → ℝ} {gradf : E → E} {rSeq : ℕ → ℝ}
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ} {t : ℕ}
    (haw : ¬ ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
      amo t (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t)
        (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t).support -
        acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫ ≤
      ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
        acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t -
          acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫) :
    let x_t := acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t
    let α_t := acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t
    let s_t := amo t x_t α_t.support
    acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t = s_t - x_t ∧
      acFwGammaMax f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t =
        ((α_t s_t / (1 - α_t s_t) : ℝ) : WithTop ℝ) := by
  dsimp only
  rw [acFwDir_def, acFwGammaMax_def, afwSubroutine_step_aw haw]
  exact ⟨rfl, rfl⟩

/-- Along the `AC-FW` trace, `⟪gradf x_t, d_t⟫` for `afwSubroutine` equals the maximum of the away
and Frank-Wolfe directional inner products. -/
theorem afw_inner_dir_eq_max (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
      acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫ =
      max ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
            amo t (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t)
              (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t).support -
              acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫
          ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
            acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t -
              acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫ := by
  rw [acFwDir_def]
  exact afwSubroutine_inner_dir gradf amo t _ _ _

/-- The away-step directional inner product always dominates `⟪gradf x_t, x_t - v_t⟫`
(`unified.tex:773-775`). -/
theorem afw_inner_fw_le_dir (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
      acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t -
        acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫ ≤
      ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
        acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫ := by
  rw [afw_inner_dir_eq_max]
  exact le_max_right _ _

private lemma afw_gmax_nn_and_seg_of_rep {f : E → ℝ} {gradf : E → E} {rSeq : ℕ → ℝ}
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ : E} {L₀ : ℝ} {t : ℕ}
    (hrep : IsActiveSetRep A
      (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t)
      (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t))
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hamo : IsAmoFor gradf amo) :
    (0 : WithTop ℝ) ≤ acFwGammaMax f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t ∧
      ∀ (γ : ℝ), 0 ≤ γ →
        (γ : WithTop ℝ) ≤ acFwGammaMax f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t →
        IsActiveSetRep A
          (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t -
            γ • acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t)
          ((afwSubroutine gradf amo).advance t
            (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t)
            (acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t) γ true
            (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t)) := by
  set x_t := acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t
  set α_t := acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t
  set v_t := acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t
  have hv_k := hlmo t x_t
  have hv_min : IsMinOn (fun u ↦ ⟪gradf x_t, u⟫) A v_t := by
    change IsMinOn _ _ (acFwV _ _ _ _ _ _ _ _); rw [acFwV_def]; exact hv_k.2
  have hs_k := (isAmoFor_iff.mp hamo t x_t α_t.support hrep.support_nonempty).1
  by_cases hfw : ⟪gradf x_t, amo t x_t α_t.support - x_t⟫ ≤ ⟪gradf x_t, x_t - v_t⟫
  · obtain ⟨hdir, hgmax⟩ := afw_step_fw_dir_gmax hfw
    refine ⟨by rw [hgmax]; simp, fun γ hγ0 hγmax ↦ ?_⟩
    rw [hgmax] at hγmax
    rw [afwSubroutine_advance_eq, hdir]
    simp only [↓reduceIte, hfw]
    have hv_memA : v_t ∈ A := by change acFwV _ _ _ _ _ _ _ _ ∈ A; rw [acFwV_def]; exact hv_k.1
    exact isActiveSetRep_afwFwUpdateWeights hrep hv_memA hγ0 (WithTop.coe_le_coe.mp hγmax)
  · obtain ⟨hdir, hgmax⟩ := afw_step_aw_dir_gmax hfw
    have hlt := afw_weight_lt_one_of_aw hrep hs_k hv_min hfw
    have hgmax_nn : (0 : WithTop ℝ) ≤
        acFwGammaMax f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t := by
      rw [hgmax]
      exact WithTop.coe_le_coe.mpr (div_nonneg (hrep.nonneg _) (sub_pos.mpr hlt).le)
    refine ⟨hgmax_nn, fun γ hγ0 hγmax ↦ ?_⟩
    rw [hgmax] at hγmax
    rw [afwSubroutine_advance_eq, hdir]
    simp only [↓reduceIte, hfw]
    exact isActiveSetRep_afwAwUpdateWeights hrep hs_k hlt hγ0 (WithTop.coe_le_coe.mp hγmax)

/-- Inductive invariant: at every iteration `t`, `acFwState` is a valid active-set representation
of `acFwX` over `A`. -/
theorem afw_isActiveSetRep (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ : E} {L₀ : ℝ}
    (hx₀ : x₀ ∈ A) (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hamo : IsAmoFor gradf amo) (hL₀ : 0 ≤ L₀) (t : ℕ) :
    IsActiveSetRep A
      (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t)
      (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t) := by
  induction t with
  | zero => simpa [acFwX_zero, acFwState_zero] using isActiveSetRep_single hx₀
  | succ k ih =>
    obtain ⟨hgmax_nn, hseg⟩ := afw_gmax_nn_and_seg_of_rep ih hlmo hamo
    have hfw_nn : 0 ≤ ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k),
        acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k -
          acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k⟫ := by
      rw [acFwV_def]; exact lmo_inner_sub_nonneg ih.mem_convexHull (hlmo k _).2
    have hdir_nn := hfw_nn.trans (afw_inner_fw_le_dir f gradf rSeq amo lmo x₀ L₀ k)
    have hL_nn := acFwL_nonneg f gradf rSeq (afwSubroutine gradf amo) lmo x₀ hL₀ k
    have hγ0 : 0 ≤ acFwGamma f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k := by
      rw [acFwGamma_def]
      exact cappedStep_nonneg (div_nonneg hdir_nn (mul_nonneg hL_nn (sq_nonneg _))) hgmax_nn
    have hγmax : (acFwGamma f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k : WithTop ℝ) ≤
        acFwGammaMax f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k := by
      rw [acFwGamma_def]; exact cappedStep_le_right _ _
    rw [acFwX_succ, acFwState_succ]
    by_cases hacc :
        f (acFwXBar f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k) <
          f (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k)
    · simp only [hacc, ↓reduceIte, decide_true]
      rw [acFwXBar_def]
      exact hseg _ hγ0 hγmax
    · simp only [hacc, ↓reduceIte, decide_false]
      simpa [afwSubroutine_advance_eq] using ih

/-- Nonnegativity of `⟪gradf x_t, d_t⟫` along `afwSubroutine`. -/
theorem afw_dir_nonneg (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ : E} {L₀ : ℝ}
    (hx₀ : x₀ ∈ A) (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hamo : IsAmoFor gradf amo) (hL₀ : 0 ≤ L₀) (t : ℕ) :
    0 ≤ ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
      acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫ := by
  have hrep := afw_isActiveSetRep f gradf rSeq amo lmo hx₀ hlmo hamo hL₀ t
  have hfw_nn : 0 ≤ ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
      acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t -
        acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫ := by
    rw [acFwV_def]; exact lmo_inner_sub_nonneg hrep.mem_convexHull (hlmo t _).2
  exact hfw_nn.trans (afw_inner_fw_le_dir f gradf rSeq amo lmo x₀ L₀ t)

end SubroutineAndInvariant

section AdmissibilityAndCounting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma afw_card_support_succ_le (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ : E} {L₀ : ℝ}
    (hx₀ : x₀ ∈ A) (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hamo : IsAmoFor gradf amo) (hL₀ : 0 ≤ L₀) (k : ℕ) :
    (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ (k + 1)).support.card ≤
      (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k).support.card + 1 := by
  have hrep := afw_isActiveSetRep f gradf rSeq amo lmo hx₀ hlmo hamo hL₀ k
  have hs := (isAmoFor_iff.mp hamo k
    (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k)
    (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k).support
    hrep.support_nonempty).1
  rw [acFwState_succ, afwSubroutine_advance_eq]
  split_ifs
  · exact card_support_afwFwUpdateWeights_le _ _ _
  · exact (card_support_afwAwUpdateWeights_le hs _).trans (Nat.le_succ _)
  · exact Nat.le_succ _

private lemma afw_card_support_succ_lt_of_sig_not_good (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ : E} {L₀ η : ℝ} {k : ℕ}
    (hx₀ : x₀ ∈ A) (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hamo : IsAmoFor gradf amo) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hr_pos : ∀ j, 0 < rSeq j)
    (hkI : k ∈ sigDescentSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ η)
    (hkG : k ∉ goodIterSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀) :
    (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ (k + 1)).support.card <
      (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k).support.card := by
  set x_k := acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k
  set α_k := acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k
  set v_k := acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k
  have hrep := afw_isActiveSetRep f gradf rSeq amo lmo hx₀ hlmo hamo hL₀_pos.le k
  have hs_k := (isAmoFor_iff.mp hamo k x_k α_k.support hrep.support_nonempty).1
  have hv_k : IsMinOn (fun u ↦ ⟪gradf x_k, u⟫) A v_k := by
    change IsMinOn _ _ (acFwV _ _ _ _ _ _ _ _); rw [acFwV_def]; exact (hlmo k _).2
  have haw : ¬ ⟪gradf x_k, amo k x_k α_k.support - x_k⟫ ≤ ⟪gradf x_k, x_k - v_k⟫ := fun hfw ↦
    hkG (mem_goodIterSet_iff.mpr (Or.inl (by rw [(afw_step_fw_dir_gmax hfw).2])))
  have hlt := afw_weight_lt_one_of_aw hrep hs_k hv_k haw
  have hm_pos := div_pos (hrep.pos_of_mem_support hs_k) (sub_pos.mpr hlt)
  have hgmax_eq := (afw_step_aw_dir_gmax haw).2
  have hgmax_pos : (0 : WithTop ℝ) <
      acFwGammaMax f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k := by
    rw [hgmax_eq]; exact WithTop.coe_pos.mpr hm_pos
  have hLk_pos := acFwL_pos f gradf rSeq (afwSubroutine gradf amo) lmo x₀ hL₀_pos hr_pos k
  obtain ⟨hacc, hγ_eq⟩ := accepted_of_sigDescent_not_good f gradf rSeq (afwSubroutine gradf amo)
    lmo x₀ L₀ η hη2 hLk_pos hgmax_pos hkI hkG
  rw [hgmax_eq] at hγ_eq
  have hst : acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ (k + 1) =
      afwAwUpdateWeights α_k (amo k x_k α_k.support)
        (α_k (amo k x_k α_k.support) / (1 - α_k (amo k x_k α_k.support))) := by
    rw [acFwState_succ, decide_eq_true hacc, afwSubroutine_advance_eq, WithTop.coe_inj.mp hγ_eq]
    simp only [↓reduceIte, show ¬ ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k),
      amo k (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k)
        (acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k).support -
        acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k⟫ ≤
      ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k),
        acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k -
          acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k⟫ from haw]
    rfl
  rw [hst, card_support_afwAwUpdateWeights_drop hs_k hlt]
  have hcard_pos : 0 < α_k.support.card := Finset.card_pos.mpr hrep.support_nonempty
  omega

private lemma afw_bad_sig_card_le (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ : E} {L₀ η : ℝ}
    (hx₀ : x₀ ∈ A) (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hamo : IsAmoFor gradf amo)
    (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hr_pos : ∀ j, 0 < rSeq j) (t : ℕ) :
    2 * ((goodIterSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀)ᶜ ∩
      sigDescentSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ η ∩ Set.Iic t).ncard ≤
      t + 1 := by
  classical
  set sub := afwSubroutine gradf amo
  set c : ℕ → ℕ := fun k ↦ (acFwState f gradf rSeq sub lmo x₀ L₀ k).support.card
  have hc0 : c 0 = 1 := by simp [c, sub, acFwState_zero]
  have hc_pos : 1 ≤ c (t + 1) := Finset.card_pos.mpr
    (afw_isActiveSetRep f gradf rSeq amo lmo hx₀ hlmo hamo hL₀_pos.le (t + 1)).support_nonempty
  have hc_step : ∀ k, c (k + 1) ≤ c k + 1 :=
    afw_card_support_succ_le f gradf rSeq amo lmo hx₀ hlmo hamo hL₀_pos.le
  set inc := (Finset.range (t + 1)).filter (fun k ↦ c k < c (k + 1))
  set dec := (Finset.range (t + 1)).filter (fun k ↦ c (k + 1) < c k)
  have hpt : ∀ k, ((c (k + 1) : ℤ) - (c k : ℤ)) ≤
      (if c k < c (k + 1) then (1 : ℤ) else 0) - (if c (k + 1) < c k then (1 : ℤ) else 0) := by
    intro k; have := hc_step k; split_ifs <;> omega
  have hsum_le : ((c (t + 1) : ℤ) - (c 0 : ℤ)) ≤ (inc.card : ℤ) - (dec.card : ℤ) := by
    rw [← Finset.sum_range_sub (fun k ↦ (c k : ℤ)) (t + 1)]
    refine (Finset.sum_le_sum fun k _ ↦ hpt k).trans_eq ?_
    rw [Finset.sum_sub_distrib]; simp [inc, dec]
  have hinc_dec : inc.card + dec.card ≤ t + 1 := by
    have h1 : dec.card ≤ ((Finset.range (t + 1)).filter (fun k ↦ ¬ c k < c (k + 1))).card :=
      Finset.card_le_card fun k hk ↦ by rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, by omega⟩
    have h2 : inc.card + ((Finset.range (t + 1)).filter (fun k ↦ ¬ c k < c (k + 1))).card =
        t + 1 := by rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
    omega
  set badFin := (Finset.range (t + 1)).filter (fun k ↦
    k ∉ goodIterSet f gradf rSeq sub lmo x₀ L₀ ∧
      k ∈ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η)
  have hbad_le : badFin.card ≤ dec.card := Finset.card_le_card fun k hk ↦ by
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, afw_card_support_succ_lt_of_sig_not_good f gradf rSeq amo lmo hx₀ hlmo hamo
      hη2 hL₀_pos hr_pos hk.2.2 hk.2.1⟩
  have hbad_set : (goodIterSet f gradf rSeq sub lmo x₀ L₀)ᶜ ∩
      sigDescentSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t = (badFin : Set ℕ) := by
    ext k; simp [badFin, Set.mem_Iic, and_comm]
  rw [hbad_set, Set.ncard_coe_finset]; omega

/-- Natural-number form of `\label{eq:afw:lb}`:
`t + 1 ≤ 2 * |\mathcal{G} ∩ \mathcal{I}_η ∩ [t]| + 2 * ⌊log_η(L / (r L_0))⌋`. -/
theorem afw_good_sig_card_ge_nat {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ : E} {L₀ η : ℝ}
    (hx₀ : x₀ ∈ A) (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hamo : IsAmoFor gradf amo)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    t + 1 ≤
      2 * (goodIterSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ ∩
        sigDescentSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ η ∩ Set.Iic t).ncard +
      2 * Nat.floor (Real.logb η (L / (r * L₀))) := by
  classical
  set sub := afwSubroutine gradf amo
  set G := fun k : ℕ ↦ k ∈ goodIterSet f gradf rSeq sub lmo x₀ L₀
  set I := fun k : ℕ ↦ k ∈ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η
  set S := Finset.range (t + 1)
  have hbad := afw_bad_sig_card_le f gradf rSeq amo lmo hx₀ hlmo hamo hη2 hL₀_pos
    (fun j ↦ (hdamp.1 j).1) t
  have hcompl := card_compl_sigDescentSet_inter_le hsmooth hdamp sub lmo x₀ hη1 hL₀_pos hL₀_le t
  have hset_good : goodIterSet f gradf rSeq sub lmo x₀ L₀ ∩
      sigDescentSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t =
      ((S.filter (fun k ↦ G k ∧ I k) : Finset ℕ) : Set ℕ) := by
    ext k; simp [S, G, I, Set.mem_Iic, and_comm]
  have hset_bad : (goodIterSet f gradf rSeq sub lmo x₀ L₀)ᶜ ∩
      sigDescentSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t =
      ((S.filter (fun k ↦ ¬ G k ∧ I k) : Finset ℕ) : Set ℕ) := by
    ext k; simp [S, G, I, Set.mem_Iic, and_comm]
  have hset_compl : (sigDescentSet f gradf rSeq sub lmo x₀ L₀ η)ᶜ ∩ Set.Iic t =
      ((S.filter (fun k ↦ ¬ I k) : Finset ℕ) : Set ℕ) := by
    ext k; simp [S, I, Set.mem_Iic, and_comm]
  rw [hset_good, Set.ncard_coe_finset]
  rw [hset_bad, Set.ncard_coe_finset] at hbad
  rw [hset_compl, Set.ncard_coe_finset] at hcompl
  have hpartI : (S.filter (fun k ↦ G k ∧ I k)).card + (S.filter (fun k ↦ ¬ G k ∧ I k)).card =
      (S.filter I).card := by
    have h1 : S.filter (fun k ↦ G k ∧ I k) = (S.filter I).filter G := by
      ext k; simp only [Finset.mem_filter]; tauto
    have h2 : S.filter (fun k ↦ ¬ G k ∧ I k) = (S.filter I).filter (fun k ↦ ¬ G k) := by
      ext k; simp only [Finset.mem_filter]; tauto
    rw [h1, h2, Finset.card_filter_add_card_filter_not]
  have hpartAll : (S.filter I).card + (S.filter (fun k ↦ ¬ I k)).card = t + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  omega

/-- **Cardinality lower bound (`\label{eq:afw:lb}` in `\label{lem:away-sub}`):**
`((t + 1) / 2) - ⌊log_η(L / (r L_0))⌋ ≤ |\mathcal{G} ∩ \mathcal{I}_η ∩ [t]|`. -/
theorem afw_good_sig_card_ge {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ : E} {L₀ η : ℝ}
    (hx₀ : x₀ ∈ A) (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hamo : IsAmoFor gradf amo)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    ((t : ℝ) + 1) / 2 - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) ≤
      ((goodIterSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ ∩
        sigDescentSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ η ∩ Set.Iic t).ncard :
          ℝ) := by
  have hnat : (t + 1 : ℝ) ≤
      2 * ((goodIterSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ ∩
          sigDescentSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ η ∩ Set.Iic t).ncard :
            ℝ) + 2 * (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) := by
    exact_mod_cast afw_good_sig_card_ge_nat hsmooth hdamp amo lmo hx₀ hlmo hamo hη1 hη2 hL₀_pos
      hL₀_le t
  linarith

/-- For `afwSubroutine`, the set of good iterations `\mathcal{G}` is infinite
(`\label{lem:away-sub}`, Condition 2(ii)). -/
theorem afw_goodIterSet_infinite {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ : E} {L₀ : ℝ}
    (hx₀ : x₀ ∈ A) (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hamo : IsAmoFor gradf amo) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    (goodIterSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀).Infinite := by
  obtain ⟨hr_bounds, r, hr_mem, hprod⟩ := isAdmissibleDamping_iff.mp hdamp
  have hη1 : (1 : ℝ) < 3 / 2 := by norm_num
  have hη2 : (3 / 2 : ℝ) < 2 := by norm_num
  by_contra hfin_not
  have hfin : (goodIterSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀).Finite :=
    Set.not_infinite.mp hfin_not
  let M := (goodIterSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀).ncard
  let C := Nat.floor (Real.logb (3 / 2) (L / (r * L₀)))
  let T := 2 * M + 2 * C + 2
  have hle_M :
      (goodIterSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ ∩
        sigDescentSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ (3 / 2) ∩
          Set.Iic T).ncard ≤ M := Set.ncard_le_ncard (fun _ hk ↦ hk.1.1) hfin
  have hlb := afw_good_sig_card_ge_nat hsmooth ⟨hr_bounds, hr_mem, hprod⟩ amo lmo hx₀ hlmo hamo
    hη1 hη2 hL₀_pos hL₀_le T
  dsimp only [M, C, T] at hle_M hlb
  omega

/-- Convex gap bound (`R = 1`) for `afwSubroutine` (`unified.tex:754-756`): when `f` is convex on
`Set.univ`, `f x_t - f xStar ≤ ⟪gradf x_t, d_t⟫`. -/
theorem afw_convex_gap_one {f : E → ℝ} {gradf : E → E} (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} (x₀ : E) {xStar : E} (L₀ : ℝ)
    (hf : ConvexOn ℝ Set.univ f) (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hxStar : xStar ∈ convexHull ℝ A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x)) (t : ℕ) :
    f (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t) - f xStar ≤
      ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
        acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫ := by
  have hfw_gap : f (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t) - f xStar ≤
      ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t),
        acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t -
          acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t⟫ := by
    rw [acFwV_def]; exact frankWolfeGap_convex_ge hf hgrad hxStar (hlmo t _).2
  exact hfw_gap.trans (afw_inner_fw_le_dir f gradf rSeq amo lmo x₀ L₀ t)

/-- **Lemma (`\label{lem:away-sub}`):** under `L`-smoothness, admissible damping, bounded dictionary
diameter `D_A`, and active-set / LMO oracles, `afwSubroutine` satisfies Condition 2
(`IsAdmissibleSubroutine`) over `convexHull ℝ A` with `R = 1` in the convex case. -/
theorem afw_isAdmissibleSubroutine {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {D_A : ℝ} {x₀ xStar : E} {L₀ : ℝ}
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hamo : IsAmoFor gradf amo) (hx₀ : x₀ ∈ A) (hxStar : xStar ∈ convexHull ℝ A)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    IsAdmissibleSubroutine f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀
      (convexHull ℝ A) D_A xStar := by
  have hDA_nonneg : 0 ≤ D_A := by simpa using hAdiam x₀ hx₀ x₀ hx₀
  have hAbdd : Bornology.IsBounded A :=
    Metric.isBounded_iff.mpr ⟨D_A, fun x hx y hy ↦ by simpa [dist_eq_norm] using hAdiam x hx y hy⟩
  have hdiam_le : Metric.diam (convexHull ℝ A) ≤ D_A := by
    rw [convexHull_diam]
    exact Metric.diam_le_of_forall_dist_le hDA_nonneg fun x hx y hy ↦ by
      simpa [dist_eq_norm] using hAdiam x hx y hy
  have hdist_le : ∀ {u w : E}, u ∈ convexHull ℝ A → w ∈ convexHull ℝ A → ‖u - w‖ ≤ D_A := by
    intro u w hu hw; rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem (isBounded_convexHull.mpr hAbdd) hu hw).trans hdiam_le
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t γ hγ0 hγmax ↦ ?_,
    afw_dir_nonneg f gradf rSeq amo lmo hx₀ hlmo hamo hL₀_pos.le,
    afw_goodIterSet_infinite hsmooth hdamp amo lmo hx₀ hlmo hamo hL₀_pos hL₀_le,
    fun hf ↦ ⟨1, le_rfl, fun t ↦ by
      rw [div_one]
      exact afw_convex_gap_one rSeq amo lmo x₀ L₀ hf hsmooth.hasFDerivAt hxStar hlmo t⟩⟩
  · set x_t := acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t
    set α_t := acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t
    set v_t := acFwV f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t
    have hrep := afw_isActiveSetRep f gradf rSeq amo lmo hx₀ hlmo hamo hL₀_pos.le t
    have hv_mem : v_t ∈ convexHull ℝ A := by
      change acFwV _ _ _ _ _ _ _ _ ∈ _; rw [acFwV_def]; exact subset_convexHull ℝ A (hlmo t _).1
    have hs_mem := subset_convexHull ℝ A
      (hrep.support_subset (isAmoFor_iff.mp hamo t x_t α_t.support hrep.support_nonempty).1)
    by_cases hfw : ⟪gradf x_t, amo t x_t α_t.support - x_t⟫ ≤ ⟪gradf x_t, x_t - v_t⟫
    · rw [(afw_step_fw_dir_gmax hfw).1]; exact hdist_le hrep.mem_convexHull hv_mem
    · rw [(afw_step_aw_dir_gmax hfw).1]; exact hdist_le hs_mem hrep.mem_convexHull
  · exact (afw_gmax_nn_and_seg_of_rep
      (afw_isActiveSetRep f gradf rSeq amo lmo hx₀ hlmo hamo hL₀_pos.le t) hlmo hamo).1
  · exact ((afw_gmax_nn_and_seg_of_rep
      (afw_isActiveSetRep f gradf rSeq amo lmo hx₀ hlmo hamo hL₀_pos.le t) hlmo hamo).2
      γ hγ0 hγmax).mem_convexHull

end AdmissibilityAndCounting

end Papers.arxiv_2605_15512
