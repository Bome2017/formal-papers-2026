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

public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2605_15512.ActiveSet

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin

/-!
# Pairwise Frank-Wolfe Subroutine and Combinatorial Bad-Step Bound

Formalization of Section 2.3 (`\label{sec:PFW-subroutine}`, `unified.tex:514-658`) of
*Auto-Conditioned Frank-Wolfe Algorithms* (`arXiv:2605.15512`).

## Main declarations

- `Papers.«arxiv-2605.15512».pfwUpdateWeights`,
  `Papers.«arxiv-2605.15512».isActiveSetRep_pfwUpdateWeights`,
  `Papers.«arxiv-2605.15512».support_pfwUpdateWeights_drop`,
  `Papers.«arxiv-2605.15512».pfwUpdateWeights_swap_spec`,
  `Papers.«arxiv-2605.15512».support_pfwUpdateWeights_merge`
- `Papers.«arxiv-2605.15512».pfwSubroutine`, `Papers.«arxiv-2605.15512».pfw_isActiveSetRep`
- `Papers.«arxiv-2605.15512».acFwAcceptedSet`,
  `Papers.«arxiv-2605.15512».pfw_accepted_bad_card_le`,
  `Papers.«arxiv-2605.15512».pfw_accepted_good_card_ge`
- `Papers.«arxiv-2605.15512».pfw_good_sig_card_ge`,
  `Papers.«arxiv-2605.15512».pfw_goodIterSet_infinite`,
  `Papers.«arxiv-2605.15512».pfw_convex_gap_one`,
  `Papers.«arxiv-2605.15512».pfw_isAdmissibleSubroutine`

## Source correspondence

- `unified.tex` (`arXiv:2605.15512`): `\label{alg:pairwise-sub}`, `\label{sec:PFW-subroutine}`,
  `\label{ass:atom}`, `\label{lem:pairwise-sub}`, `\label{eq:pfw:lb}`, `\label{eq:pairwise-count}`.

## Formalization notes

The `0 < L₀ ≤ L` and `IsAdmissibleDamping` requirements in `\label{lem:pairwise-sub}` come from
invoking `\label{lemma:index}`, as noted in `Papers/arxiv-2605.15512/Framework.lean`.
-/

public section

namespace Papers.arxiv_2605_15512

open Set
open scoped RealInnerProductSpace

section WeightUpdate

/-- Pairwise Frank-Wolfe weight update (`unified.tex:521-525`): transfers mass `γ` from `s` to
`v`. -/
noncomputable def pfwUpdateWeights {E : Type*} (α : E →₀ ℝ) (s v : E) (γ : ℝ) : E →₀ ℝ :=
  α - Finsupp.single s γ + Finsupp.single v γ

theorem pfwUpdateWeights_def {E : Type*} (α : E →₀ ℝ) (s v : E) (γ : ℝ) :
    pfwUpdateWeights α s v γ = α - Finsupp.single s γ + Finsupp.single v γ := by
  simp [pfwUpdateWeights]

@[simp]
theorem pfwUpdateWeights_apply {E : Type*} (α : E →₀ ℝ) (s v : E) (γ : ℝ) (u : E) :
    pfwUpdateWeights α s v γ u = α u - Finsupp.single s γ u + Finsupp.single v γ u := by
  simp [pfwUpdateWeights]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Transferring mass `γ ∈ [0, α s]` from `s` to `v ∈ A` preserves `IsActiveSetRep` at
`x - γ • (s - v)` (`unified.tex:553-555`). -/
theorem isActiveSetRep_pfwUpdateWeights {A : Set E} {x : E} {α : E →₀ ℝ} {s v : E} {γ : ℝ}
    (hrep : IsActiveSetRep A x α) (hv : v ∈ A) (hγ0 : 0 ≤ γ) (hγs : γ ≤ α s) :
    IsActiveSetRep A (x - γ • (s - v)) (pfwUpdateWeights α s v γ) := by
  classical
  set α' := pfwUpdateWeights α s v γ
  have hnonneg : ∀ u, 0 ≤ α' u := fun u ↦ by
    simp only [α', pfwUpdateWeights_apply, Finsupp.single_apply]
    by_cases hs : s = u
    · subst hs; split_ifs <;> linarith [hrep.nonneg s]
    · simp only [hs, ↓reduceIte]; split_ifs <;> linarith [hrep.nonneg u]
  set F : Finset E := insert s (insert v α.support)
  have hsF : s ∈ F := Finset.mem_insert_self s _
  have hvF : v ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
  have hsub_old : α.support ⊆ F := fun _ h ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hsub_new : α'.support ⊆ F := fun u hu ↦ by
    by_contra hnot
    simp only [F, Finset.mem_insert, Finsupp.mem_support_iff, not_or, not_not] at hnot
    exact Finsupp.mem_support_iff.mp hu (by
      simp [α', pfwUpdateWeights_apply, Ne.symm hnot.1, Ne.symm hnot.2.1, hnot.2.2])
  refine ⟨hnonneg, fun u hu ↦ ?_, ?_, ?_⟩
  · by_cases huv : u = v
    · exact huv ▸ hv
    · by_cases hus : u = s
      · subst hus
        have hpos' : 0 < α' u := lt_of_le_of_ne (hnonneg u) (Finsupp.mem_support_iff.mp hu).symm
        have hval : α' u = α u - γ := by simp [α', pfwUpdateWeights_apply, Ne.symm huv]
        exact hrep.support_subset (hrep.mem_support_iff_pos.mpr (by linarith))
      · have hval : α' u = α u := by simp [α', pfwUpdateWeights_apply, Ne.symm hus, Ne.symm huv]
        exact hrep.support_subset
          (Finsupp.mem_support_iff.mpr (hval ▸ Finsupp.mem_support_iff.mp hu))
  · rw [Finset.sum_subset hsub_new fun _ _ h ↦ Finsupp.notMem_support_iff.mp h]
    simp only [α', pfwUpdateWeights_apply, Finsupp.single_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, hsF, hvF, ↓reduceIte, sub_add_cancel]
    rw [← Finset.sum_subset hsub_old fun _ _ h ↦ Finsupp.notMem_support_iff.mp h, hrep.sum_eq_one]
  · have hsmul : ∀ w ∈ F, ∑ u ∈ F, (Finsupp.single w γ u) • u = γ • w := fun w hw ↦ by
      have hite : ∀ u, (Finsupp.single w γ u) • u = if w = u then γ • w else 0 := fun u ↦ by
        rw [Finsupp.single_apply]; split_ifs with h <;> simp [h]
      simp [hite, hw]
    rw [Finset.sum_subset hsub_new fun _ _ h ↦ by rw [Finsupp.notMem_support_iff.mp h, zero_smul]]
    simp only [α', pfwUpdateWeights_apply, sub_smul, add_smul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hsmul s hsF, hsmul v hvF]
    rw [← Finset.sum_subset hsub_old fun _ _ h ↦ by
      rw [Finsupp.notMem_support_iff.mp h, zero_smul], hrep.combo_eq, smul_sub]
    abel

/-- Full drop/swap support formula (`γ = α s`, `s ∈ α.support`, `v ≠ s`, `unified.tex:579-581`). -/
theorem support_pfwUpdateWeights_drop [DecidableEq E] {A : Set E} {x : E} {α : E →₀ ℝ} {s v : E}
    (hrep : IsActiveSetRep A x α) (hs : s ∈ α.support) (hvs : v ≠ s) :
    (pfwUpdateWeights α s v (α s)).support = insert v (α.support.erase s) := by
  have hs_pos : 0 < α s := hrep.pos_of_mem_support hs
  ext u
  simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_erase, pfwUpdateWeights_apply,
    Finsupp.single_apply]
  by_cases huv : u = v
  · subst huv; simp only [hvs.symm, ↓reduceIte, sub_zero, true_or, iff_true]
    linarith [hrep.nonneg u]
  · by_cases hus : u = s
    · subst hus; simp [Ne.symm huv, huv]
    · simp [Ne.symm hus, Ne.symm huv, hus, huv]

/-- Pure-swap weight and cardinality properties (`v ∉ α.support`, `unified.tex:581`). -/
theorem pfwUpdateWeights_swap_spec {A : Set E} {x : E} {α : E →₀ ℝ} {s v : E}
    (hrep : IsActiveSetRep A x α) (hs : s ∈ α.support) (hv : v ∉ α.support) :
    pfwUpdateWeights α s v (α s) v = α s ∧
      (∀ u, u ≠ s → u ≠ v → pfwUpdateWeights α s v (α s) u = α u) ∧
      (pfwUpdateWeights α s v (α s)).support.card = α.support.card := by
  classical
  have hvs : v ≠ s := fun h ↦ hv (h ▸ hs)
  have hv0 : α v = 0 := Finsupp.notMem_support_iff.mp hv
  have hv_er : v ∉ α.support.erase s := fun h ↦ hv (Finset.mem_of_mem_erase h)
  have hpos : 1 ≤ α.support.card := Finset.one_le_card.mpr ⟨s, hs⟩
  refine ⟨by simp [pfwUpdateWeights_apply, hvs.symm, hv0], fun u hus huv ↦ ?_, ?_⟩
  · simp [pfwUpdateWeights_apply, hus.symm, huv.symm]
  · rw [support_pfwUpdateWeights_drop hrep hs hvs, Finset.card_insert_of_notMem hv_er,
      Finset.card_erase_of_mem hs]; omega

/-- Merge-drop support and cardinality decrease (`v ∈ α.support`, `v ≠ s`, `unified.tex:580`). -/
theorem support_pfwUpdateWeights_merge [DecidableEq E] {A : Set E} {x : E} {α : E →₀ ℝ} {s v : E}
    (hrep : IsActiveSetRep A x α) (hs : s ∈ α.support) (hv : v ∈ α.support) (hvs : v ≠ s) :
    (pfwUpdateWeights α s v (α s)).support = α.support.erase s ∧
      (pfwUpdateWeights α s v (α s)).support.card = α.support.card - 1 := by
  have heq : (pfwUpdateWeights α s v (α s)).support = α.support.erase s := by
    rw [support_pfwUpdateWeights_drop hrep hs hvs,
      Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hvs, hv⟩)]
  exact ⟨heq, by rw [heq, Finset.card_erase_of_mem hs]⟩

/-- Drop/swap steps never increase active-set cardinality, and preserve it only on pure swaps. -/
theorem card_support_pfwUpdateWeights_drop_le {A : Set E} {x : E} {α : E →₀ ℝ} {s v : E}
    (hrep : IsActiveSetRep A x α) (hs : s ∈ α.support) (hvs : v ≠ s) :
    (pfwUpdateWeights α s v (α s)).support.card ≤ α.support.card ∧
      ((pfwUpdateWeights α s v (α s)).support.card = α.support.card → v ∉ α.support) := by
  classical
  have hpos : 1 ≤ α.support.card := Finset.one_le_card.mpr ⟨s, hs⟩
  by_cases hv : v ∈ α.support
  · have hm := (support_pfwUpdateWeights_merge hrep hs hv hvs).2
    exact ⟨by omega, fun hc ↦ by omega⟩
  · exact ⟨(pfwUpdateWeights_swap_spec hrep hs hv).2.2.le, fun _ ↦ hv⟩

end WeightUpdate

section SubroutineAndInvariant

/-- Pairwise Frank-Wolfe direction subroutine (`\label{alg:pairwise-sub}`). -/
noncomputable def pfwSubroutine {E : Type*} [Sub E]
    (amo : ℕ → E → Finset E → E) : AcFwSubroutine E (E →₀ ℝ) where
  init x₀ := Finsupp.single x₀ 1
  step t x v α := let s := amo t x α.support; (s - v, (α s : WithTop ℝ))
  advance t x v γ accepted α :=
    if accepted then pfwUpdateWeights α (amo t x α.support) v γ else α

theorem pfwSubroutine_def {E : Type*} [Sub E] (amo : ℕ → E → Finset E → E) :
    pfwSubroutine amo =
      ⟨fun x₀ ↦ Finsupp.single x₀ 1,
       fun t x v α ↦ (amo t x α.support - v, (α (amo t x α.support) : WithTop ℝ)),
       fun t x v γ accepted α ↦
         if accepted then pfwUpdateWeights α (amo t x α.support) v γ else α⟩ := by
  simp [pfwSubroutine]

@[simp]
theorem pfwSubroutine_init {E : Type*} [Sub E] (amo : ℕ → E → Finset E → E) (x₀ : E) :
    (pfwSubroutine amo).init x₀ = Finsupp.single x₀ 1 := by simp [pfwSubroutine]

@[simp]
theorem pfwSubroutine_step {E : Type*} [Sub E] (amo : ℕ → E → Finset E → E)
    (t : ℕ) (x v : E) (α : E →₀ ℝ) :
    (pfwSubroutine amo).step t x v α =
      (amo t x α.support - v, (α (amo t x α.support) : WithTop ℝ)) := by simp [pfwSubroutine]

@[simp]
theorem pfwSubroutine_advance {E : Type*} [Sub E] (amo : ℕ → E → Finset E → E)
    (t : ℕ) (x v : E) (γ : ℝ) (accepted : Bool) (α : E →₀ ℝ) :
    (pfwSubroutine amo).advance t x v γ accepted α =
      if accepted then pfwUpdateWeights α (amo t x α.support) v γ else α := by
  simp [pfwSubroutine]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp]
theorem pfwSubroutine_dir (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwDir f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t =
      amo t (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t)
        (acFwState f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t).support -
      acFwV f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t := by
  rw [acFwDir_def, pfwSubroutine_step]

@[simp]
theorem pfwSubroutine_gammaMax (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwGammaMax f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t =
      ((acFwState f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t)
        (amo t (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t)
          (acFwState f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t).support) : WithTop ℝ) := by
  rw [acFwGammaMax_def, pfwSubroutine_step]

private lemma pfw_dir_nonneg_of_rep {A : Set E} {gradf : E → E}
    {amo : ℕ → E → Finset E → E} {x v : E} {α : E →₀ ℝ} {t : ℕ}
    (hrep : IsActiveSetRep A x α) (hamo : IsAmoFor gradf amo)
    (hmin : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v) :
    0 ≤ ⟪gradf x, amo t x α.support - v⟫ := by
  have h1 := inner_amo_sub_nonneg hrep
    ((isAmoFor_iff.mp hamo) t x α.support hrep.support_nonempty).2
  have h2 := lmo_inner_sub_nonneg hrep.mem_convexHull hmin
  have hsplit : amo t x α.support - v = (amo t x α.support - x) + (x - v) := by abel
  rw [hsplit, inner_add_right]; linarith

/-- Active-set representation invariant along the outer-loop trace for `pfwSubroutine`
(`unified.tex:518-532`). -/
theorem pfw_isActiveSetRep (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ : E} {L₀ : ℝ}
    (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ A) (hL₀ : 0 ≤ L₀) (t : ℕ) :
    IsActiveSetRep A (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t)
      (acFwState f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t) := by
  induction t with
  | zero =>
    simpa [acFwX_zero, acFwState_zero, pfwSubroutine_init] using isActiveSetRep_single hx₀
  | succ k ih =>
    rw [acFwX_succ, acFwState_succ, pfwSubroutine_advance]
    by_cases hacc : f (acFwXBar f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k) <
        f (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k)
    · simp only [hacc, ↓reduceIte, decide_true]
      rw [acFwXBar_def, pfwSubroutine_dir, acFwV_def]
      set x_k := acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k
      set α_k := acFwState f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k
      have hdir_nonneg : 0 ≤ ⟪gradf x_k, acFwDir f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k⟫ := by
        rw [pfwSubroutine_dir, acFwV_def]; exact pfw_dir_nonneg_of_rep ih hamo (hlmo k x_k).2
      have hγ0 : 0 ≤ acFwGamma f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k := by
        rw [acFwGamma_def]
        refine cappedStep_nonneg (div_nonneg hdir_nonneg (mul_nonneg
          (acFwL_nonneg f gradf rSeq (pfwSubroutine amo) lmo x₀ hL₀ k) (sq_nonneg _))) ?_
        rw [pfwSubroutine_gammaMax]; exact WithTop.coe_nonneg.mpr (ih.nonneg _)
      have hγs : acFwGamma f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k ≤
          α_k (amo k x_k α_k.support) := by
        have hle : (acFwGamma f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k : WithTop ℝ) ≤
            acFwGammaMax f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k := by
          rw [acFwGamma_def]; exact cappedStep_le_right _ _
        rw [pfwSubroutine_gammaMax] at hle; exact WithTop.coe_le_coe.mp hle
      exact isActiveSetRep_pfwUpdateWeights ih (hlmo k x_k).1 hγ0 hγs
    · simp only [hacc, ↓reduceIte, decide_false]; exact ih

/-- Strict positivity of `γ_t^{\max} = α_{s_t, t}` at every iteration of `pfwSubroutine`. -/
theorem pfw_gammaMax_pos (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ : E} {L₀ : ℝ}
    (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ A) (hL₀ : 0 ≤ L₀) (t : ℕ) :
    (0 : WithTop ℝ) < acFwGammaMax f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t := by
  have hrep := pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀ t
  have hs := ((isAmoFor_iff.mp hamo) t
    (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t) _ hrep.support_nonempty).1
  rw [pfwSubroutine_gammaMax]; exact WithTop.coe_pos.mpr (hrep.pos_of_mem_support hs)

/-- Nonnegativity of `⟪gradf x_t, d_t⟫` along `pfwSubroutine`. -/
theorem pfw_dir_nonneg (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ : E} {L₀ : ℝ}
    (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ A) (hL₀ : 0 ≤ L₀) (t : ℕ) :
    0 ≤ ⟪gradf (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t),
      acFwDir f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t⟫ := by
  have hrep := pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀ t
  rw [pfwSubroutine_dir, acFwV_def]; exact pfw_dir_nonneg_of_rep hrep hamo (hlmo t _).2

end SubroutineAndInvariant

section CombinatorialBadRunBound

private lemma sum_Icc_descFactorial_lt_three_mul_factorial (N : ℕ) :
    ∑ c ∈ Finset.Icc 2 N, N.descFactorial c < 3 * N.factorial := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · suffices hstrong : (∑ c ∈ Finset.Icc 2 N, N.descFactorial c) + N + 2 ≤ 3 * N.factorial by omega
    induction N with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hmap : Finset.Icc 2 (m + 1) =
            (Finset.Icc 1 m).map ⟨(· + 1), add_left_injective 1⟩ := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun hk ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩, fun ⟨j, _, _⟩ ↦ by omega⟩
        have hins : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hrec : ∑ c ∈ Finset.Icc 2 (m + 1), (m + 1).descFactorial c =
            (m + 1) * m + (m + 1) * ∑ c ∈ Finset.Icc 2 m, m.descFactorial c := by
          rw [hmap, Finset.sum_map, hins, Finset.sum_insert (by simp)]
          simp only [Function.Embedding.coeFn_mk, Nat.succ_descFactorial_succ,
            Nat.descFactorial_one, Finset.mul_sum]
        rw [hrec, Nat.factorial_succ]
        nlinarith [Nat.mul_le_mul_left (m + 1) (ih hm)]

private lemma card_bad_le_mul_card_good_of_run_bound {M K : ℕ} (P : ℕ → Prop)
    [DecidablePred P] (h0 : 0 < M → P 0)
    (hrun : ∀ a L, a + L ≤ M → (∀ j, a ≤ j → j < a + L → ¬ P j) → L ≤ K) :
    ((Finset.range M).filter (fun j ↦ ¬ P j)).card ≤ K * ((Finset.range M).filter P).card := by
  suffices h : ∀ m ≤ M,
      ((Finset.range m).filter (fun j ↦ ¬ P j)).card ≤ K * ((Finset.range m).filter P).card from
    h M le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmM
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · set Gm := (Finset.range m).filter P
      have h0_mem : 0 ∈ Gm := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, h0 (by omega)⟩
      set g := Gm.max' ⟨0, h0_mem⟩
      have hg_mem := Finset.max'_mem Gm ⟨0, h0_mem⟩
      have hg_lt : g < m := Finset.mem_range.mp (Finset.mem_filter.mp hg_mem).1
      have hg_P : P g := (Finset.mem_filter.mp hg_mem).2
      have htail_bad : ∀ j, g + 1 ≤ j → j < m → ¬ P j := fun j _ hj2 hPj ↦ by
        have := Finset.le_max' Gm j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj2, hPj⟩); omega
      have hlen_le : m - (g + 1) ≤ K :=
        hrun (g + 1) (m - (g + 1)) (by omega) fun j hj1 _ ↦ htail_bad j hj1 (by omega)
      have hsplit : Finset.range m = Finset.range (g + 1) ∪ Finset.Ico (g + 1) m := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (g + 1)) (Finset.Ico (g + 1) m) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      have hgt : (Finset.Ico (g + 1) m).filter P = ∅ := Finset.filter_eq_empty_iff.mpr fun j hj ↦
        htail_bad j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
      have hbt : (Finset.Ico (g + 1) m).filter (fun j ↦ ¬ P j) = Finset.Ico (g + 1) m :=
        Finset.filter_eq_self.mpr fun j hj ↦
          htail_bad j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
      have hgood_eq : Gm.card = ((Finset.range g).filter P).card + 1 := by
        change ((Finset.range m).filter P).card = _
        rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint
            (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          hgt, Finset.card_empty, add_zero, Finset.range_add_one, Finset.filter_insert]
        simp only [hg_P, ↓reduceIte]; exact Finset.card_insert_of_notMem (by simp)
      have hbad_eq : ((Finset.range m).filter (fun j ↦ ¬ P j)).card =
          ((Finset.range g).filter (fun j ↦ ¬ P j)).card + (m - (g + 1)) := by
        rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint
            (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          hbt, Nat.card_Ico, Finset.range_add_one, Finset.filter_insert]
        simp [hg_P]
      have := ih g hg_lt (by omega)
      rw [hbad_eq, hgood_eq, mul_add, mul_one]; omega

section PureSwapEmbeddings

private def SwapWeightWitness {E : Type*} (S_A : Finset E) {c : ℕ} (w : Fin c → ℝ)
    (α : E →₀ ℝ) (u : Fin c ↪ S_A) : Prop :=
  (∀ i : Fin c, (u i : E) ∈ α.support) ∧ (∀ i : Fin c, α (u i : E) = w i)

private lemma swapWeightWitness_image_eq {E : Type*} [DecidableEq E] {S_A : Finset E} {c : ℕ}
    {w : Fin c → ℝ} {α : E →₀ ℝ} {u : Fin c ↪ S_A} (hcard : α.support.card = c)
    (hw : SwapWeightWitness S_A w α u) :
    Finset.univ.image (fun i : Fin c ↦ (u i : E)) = α.support := by
  have hinj : Function.Injective (fun i : Fin c ↦ (u i : E)) :=
    Subtype.val_injective.comp u.injective
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hw.1 i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard]

private lemma swapWeightWitness_init {E : Type*} {S_A : Finset E} {c : ℕ} {α : E →₀ ℝ}
    (hsub : α.support ⊆ S_A) (hcard : α.support.card = c) :
    ∃ (w : Fin c → ℝ) (u : Fin c ↪ S_A), SwapWeightWitness S_A w α u := by
  let e : Fin c ≃ α.support := (Finset.equivFinOfCardEq hcard).symm
  let u : Fin c ↪ S_A := ⟨fun i ↦ ⟨(e i).1, hsub (e i).2⟩, fun _ _ h ↦
    e.injective (Subtype.ext (congrArg (Subtype.val : S_A → E) h))⟩
  exact ⟨fun i ↦ α (u i : E), u, ⟨fun i ↦ (e i).2, fun _ ↦ rfl⟩⟩

private lemma swapWeightWitness_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {S_A : Finset E} {c : ℕ} {w : Fin c → ℝ}
    {x s v : E} {α : E →₀ ℝ} {u : Fin c ↪ S_A}
    (hrep : IsActiveSetRep A x α) (hcard : α.support.card = c) (hs : s ∈ α.support)
    (hvA : v ∈ S_A) (hv_not : v ∉ α.support) (hw : SwapWeightWitness S_A w α u) :
    ∃ u' : Fin c ↪ S_A, SwapWeightWitness S_A w (pfwUpdateWeights α s v (α s)) u' := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (swapWeightWitness_image_eq hcard hw |>.symm ▸ hs)
  have hvs : v ≠ s := fun h ↦ hv_not (h ▸ hs)
  have hswap := pfwUpdateWeights_swap_spec hrep hs hv_not
  let f' : Fin c → S_A := fun i ↦ if i = i₀ then ⟨v, hvA⟩ else u i
  have hf'_inj : Function.Injective f' := fun i j hij ↦ by
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact hi.trans hj.symm
    · simp only [f', hi, hj, ↓reduceIte] at hij
      have hv_eq : v = (u j : E) := congrArg Subtype.val hij
      exact absurd (hv_eq ▸ hw.1 j) hv_not
    · simp only [f', hi, hj, ↓reduceIte] at hij
      have hv_eq : v = (u i : E) := congrArg Subtype.val hij.symm
      exact absurd (hv_eq ▸ hw.1 i) hv_not
    · simp only [f', hi, hj, ↓reduceIte] at hij; exact u.injective hij
  have hne_s : ∀ {i}, i ≠ i₀ → (u i : E) ≠ s := fun hi h ↦
    hi (u.injective (Subtype.ext (h.trans hi₀.symm)))
  refine ⟨⟨f', hf'_inj⟩, ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rw [support_pfwUpdateWeights_drop hrep hs hvs, Finset.mem_insert, Finset.mem_erase]
    by_cases hi : i = i₀
    · left; simp [f', hi]
    · right; simp [f', hi, hne_s hi, Finsupp.mem_support_iff.mp (hw.1 i)]
  · by_cases hi : i = i₀
    · subst hi; simp only [Function.Embedding.coeFn_mk, f', ↓reduceIte]; rw [hswap.1, ← hi₀, hw.2 i]
    · simp only [Function.Embedding.coeFn_mk, f', hi, ↓reduceIte]
      rw [hswap.2.1 _ (hne_s hi) (fun h ↦ hv_not (h ▸ hw.1 i)), hw.2 i]

private lemma swapWeightWitness_combo_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {S_A : Finset E} {c : ℕ} {w : Fin c → ℝ}
    {x : E} {α : E →₀ ℝ} {u : Fin c ↪ S_A}
    (hrep : IsActiveSetRep A x α) (hcard : α.support.card = c)
    (hw : SwapWeightWitness S_A w α u) :
    x = ∑ i : Fin c, w i • (u i : E) := by
  classical
  have hinj : ∀ i ∈ (Finset.univ : Finset (Fin c)), ∀ j ∈ (Finset.univ : Finset (Fin c)),
      (u i : E) = (u j : E) → i = j := fun _ _ _ _ h ↦ u.injective (Subtype.ext h)
  rw [← hrep.combo_eq, ← swapWeightWitness_image_eq hcard hw, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hw.2 i]

end PureSwapEmbeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Accepted-trial index set `\mathcal{H} := \{ k \ge 0 : f(\bar x_{k+1}) < f(x_k) \}`
(`unified.tex:559-561`). -/
def acFwAcceptedSet (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ) {St : Type*}
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) : Set ℕ :=
  {k : ℕ | f (acFwXBar f gradf rSeq sub lmo x₀ L₀ k) < f (acFwX f gradf rSeq sub lmo x₀ L₀ k)}

@[simp]
theorem mem_acFwAcceptedSet_iff {f : E → ℝ} {gradf : E → E} {rSeq : ℕ → ℝ} {St : Type*}
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ} {k : ℕ} :
    k ∈ acFwAcceptedSet f gradf rSeq sub lmo x₀ L₀ ↔
      f (acFwXBar f gradf rSeq sub lmo x₀ L₀ k) < f (acFwX f gradf rSeq sub lmo x₀ L₀ k) := Iff.rfl

private lemma pfw_unchanged_of_rejected_Ico (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) {a b : ℕ} (hab : a ≤ b)
    (hrej : ∀ k, a ≤ k → k < b →
      k ∉ acFwAcceptedSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀) :
    acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ b =
        acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ a ∧
      acFwState f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ b =
        acFwState f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | _
    · exact ⟨rfl, rfl⟩
    · have ⟨hx, hst⟩ := ih (by omega) fun m hm1 hm2 ↦ hrej m hm1 (by omega)
      have hk_not : ¬ f (acFwXBar f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k) <
          f (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k) := hrej k (by omega) (by omega)
      rw [acFwX_succ, acFwState_succ, pfwSubroutine_advance]
      simp only [hk_not, ↓reduceIte, decide_false, Bool.false_eq_true]; exact ⟨hx, hst⟩

private lemma pfw_strictAnti_on_accepted (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ)
    (Ht : Finset ℕ) (hHt_mem : ∀ k, k ∈ Ht ↔ k ≤ t ∧
      f (acFwXBar f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k) <
        f (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k))
    (ℓ : Fin Ht.card ↪o ℕ) (hℓ : ℓ = Ht.orderEmbOfFin rfl) :
    (∀ {j : ℕ} (hj1 : j + 1 < Ht.card),
      acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ (ℓ ⟨j + 1, hj1⟩) =
        acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ (ℓ ⟨j, by omega⟩ + 1) ∧
      acFwState f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ (ℓ ⟨j + 1, hj1⟩) =
        acFwState f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ (ℓ ⟨j, by omega⟩ + 1)) ∧
    Function.Injective (fun i : Fin Ht.card ↦
      acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ (ℓ i)) := by
  subst hℓ
  set sub := pfwSubroutine amo
  have hℓ_mem : ∀ i : Fin Ht.card, Ht.orderEmbOfFin rfl i ∈ Ht := fun i ↦
    Ht.orderEmbOfFin_mem rfl i
  have hℓ_H : ∀ i : Fin Ht.card,
      f (acFwXBar f gradf rSeq sub lmo x₀ L₀ (Ht.orderEmbOfFin rfl i)) <
        f (acFwX f gradf rSeq sub lmo x₀ L₀ (Ht.orderEmbOfFin rfl i)) := fun i ↦
    ((hHt_mem _).mp (hℓ_mem i)).2
  have hstep_gap : ∀ {j : ℕ} (hj1 : j + 1 < Ht.card),
      acFwX f gradf rSeq sub lmo x₀ L₀ (Ht.orderEmbOfFin rfl ⟨j + 1, hj1⟩) =
        acFwX f gradf rSeq sub lmo x₀ L₀ (Ht.orderEmbOfFin rfl ⟨j, by omega⟩ + 1) ∧
      acFwState f gradf rSeq sub lmo x₀ L₀ (Ht.orderEmbOfFin rfl ⟨j + 1, hj1⟩) =
        acFwState f gradf rSeq sub lmo x₀ L₀ (Ht.orderEmbOfFin rfl ⟨j, by omega⟩ + 1) := by
    intro j hj1
    refine pfw_unchanged_of_rejected_Ico f gradf rSeq amo lmo x₀ L₀
      ((Ht.orderEmbOfFin rfl).strictMono (by simp)) fun k hk1 hk2 hkH ↦ ?_
    have hk_le : k ≤ t := by
      have hk1_le : Ht.orderEmbOfFin rfl ⟨j + 1, hj1⟩ ≤ t :=
        ((hHt_mem _).mp (hℓ_mem ⟨j + 1, hj1⟩)).1
      omega
    have hk_Ht : k ∈ (Ht : Set ℕ) := Finset.mem_coe.mpr ((hHt_mem k).mpr ⟨hk_le, hkH⟩)
    rw [← Finset.range_orderEmbOfFin Ht rfl] at hk_Ht; obtain ⟨i, rfl⟩ := hk_Ht
    have hi1 : j < i.1 := by
      exact_mod_cast (Ht.orderEmbOfFin rfl).lt_iff_lt.mp (Nat.lt_of_succ_le hk1)
    have hi2 : i.1 < j + 1 := by exact_mod_cast (Ht.orderEmbOfFin rfl).lt_iff_lt.mp hk2
    omega
  refine ⟨hstep_gap, ?_⟩
  have hsucc_lt : ∀ {j : ℕ} (hj1 : j + 1 < Ht.card),
      f (acFwX f gradf rSeq sub lmo x₀ L₀ (Ht.orderEmbOfFin rfl ⟨j + 1, hj1⟩)) <
        f (acFwX f gradf rSeq sub lmo x₀ L₀ (Ht.orderEmbOfFin rfl ⟨j, by omega⟩)) := by
    intro j hj1
    have hi₀_acc := hℓ_H ⟨j, by omega⟩
    rw [(hstep_gap hj1).1, acFwX_succ]; simp only [hi₀_acc, ↓reduceIte]
  have hfx_anti : StrictAnti (fun i : Fin Ht.card ↦
      f (acFwX f gradf rSeq sub lmo x₀ L₀ (Ht.orderEmbOfFin rfl i))) := fun a b hab ↦ by
    obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + (d + 1) := ⟨b.1 - a.1 - 1, by omega⟩
    have hchain : ∀ m (hm : a.1 + (m + 1) < Ht.card),
        f (acFwX f gradf rSeq sub lmo x₀ L₀ (Ht.orderEmbOfFin rfl ⟨a.1 + (m + 1), hm⟩)) <
          f (acFwX f gradf rSeq sub lmo x₀ L₀ (Ht.orderEmbOfFin rfl ⟨a.1, a.2⟩)) := fun m hm ↦ by
      induction m with
      | zero => exact hsucc_lt hm
      | succ r ihr => exact (hsucc_lt hm).trans (ihr (by omega))
    simpa [show (⟨a.1 + (d + 1), hd ▸ b.2⟩ : Fin Ht.card) = b from Fin.ext hd.symm] using
      hchain d (hd ▸ b.2)
  exact fun _ _ hij ↦ hfx_anti.injective (congrArg f hij)

/-- Combinatorial upper bound on bad accepted iterations (`unified.tex:593-600`):
`|\mathcal{H} ∩ \mathcal{G}^c ∩ [t]| ≤ 3 |A|! |\mathcal{H} ∩ \mathcal{G} ∩ [t]|`. -/
theorem pfw_accepted_bad_card_le (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ : E} {L₀ : ℝ}
    (hAfin : A.Finite) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hL₀ : 0 ≤ L₀) (t : ℕ) :
    (acFwAcceptedSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩
        (goodIterSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀)ᶜ ∩ Set.Iic t).ncard ≤
      3 * A.ncard.factorial *
        (acFwAcceptedSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩
          goodIterSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩ Set.Iic t).ncard := by
  classical
  set sub := pfwSubroutine amo; set H := acFwAcceptedSet f gradf rSeq sub lmo x₀ L₀
  set G := goodIterSet f gradf rSeq sub lmo x₀ L₀; set x := acFwX f gradf rSeq sub lmo x₀ L₀
  set xBar := acFwXBar f gradf rSeq sub lmo x₀ L₀; set α := acFwState f gradf rSeq sub lmo x₀ L₀
  set Ht : Finset ℕ := (Finset.range (t + 1)).filter (· ∈ H); set M := Ht.card
  set ℓ : Fin M ↪o ℕ := Ht.orderEmbOfFin rfl; set S_A : Finset E := hAfin.toFinset; set N := A.ncard
  have hN_eq : S_A.card = N := (Set.ncard_eq_toFinset_card A hAfin).symm
  have hℓ_mem : ∀ i : Fin M, ℓ i ∈ Ht := fun i ↦ Ht.orderEmbOfFin_mem rfl i
  have hHt_mem : ∀ k, k ∈ Ht ↔ k ≤ t ∧ f (xBar k) < f (x k) := fun k ↦ by
    simp only [Ht, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]; rfl
  obtain ⟨hstep_gap, hx_inj⟩ := pfw_strictAnti_on_accepted f gradf rSeq amo lmo x₀ L₀ t Ht
    hHt_mem ℓ rfl
  set P : ℕ → Prop := fun j ↦ ∀ hj : j < M, ℓ ⟨j, hj⟩ ∈ G
  have hP0 : 0 < M → P 0 := fun hM _ ↦ by
    have h0_unch : α (ℓ ⟨0, hM⟩) = α 0 :=
      (pfw_unchanged_of_rejected_Ico f gradf rSeq amo lmo x₀ L₀ (Nat.zero_le _) fun k _ hk2 hkH ↦ by
        have hk_le : k ≤ t := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (hℓ_mem ⟨0, hM⟩)).1; omega
        have hk_Ht : k ∈ Ht := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkH⟩
        have hmin_le : ℓ ⟨0, hM⟩ ≤ k := by
          rw [Finset.orderEmbOfFin_zero rfl hM]; exact Finset.min'_le Ht k hk_Ht
        omega).2
    have hα0 : α 0 = Finsupp.single x₀ 1 := by simp [α, sub]
    rw [mem_goodIterSet_iff]; left; rw [pfwSubroutine_gammaMax]
    change (1 : WithTop ℝ) ≤ (α (ℓ ⟨0, hM⟩) (amo (ℓ ⟨0, hM⟩) (x (ℓ ⟨0, hM⟩))
      (α (ℓ ⟨0, hM⟩)).support) : WithTop ℝ)
    rw [h0_unch, hα0]
    have hsupp : (Finsupp.single x₀ (1 : ℝ)).support = {x₀} := by simp
    have hs_ne : (Finsupp.single x₀ (1 : ℝ)).support.Nonempty := by
      rw [hsupp]; exact Finset.singleton_nonempty x₀
    have hs_mem := ((isAmoFor_iff.mp hamo) (ℓ ⟨0, hM⟩) (x (ℓ ⟨0, hM⟩)) _ hs_ne).1
    rw [hsupp, Finset.mem_singleton] at hs_mem; simp [hs_mem]
  have hbad_props : ∀ {j : ℕ} (hj : j < M), ¬ P j →
      2 ≤ (α (ℓ ⟨j, hj⟩)).support.card ∧ (α (ℓ ⟨j, hj⟩)).support.card ≤ N ∧
        amo (ℓ ⟨j, hj⟩) (x (ℓ ⟨j, hj⟩)) (α (ℓ ⟨j, hj⟩)).support ∈ (α (ℓ ⟨j, hj⟩)).support ∧
        lmo (ℓ ⟨j, hj⟩) (x (ℓ ⟨j, hj⟩)) ≠
          amo (ℓ ⟨j, hj⟩) (x (ℓ ⟨j, hj⟩)) (α (ℓ ⟨j, hj⟩)).support ∧
        α (ℓ ⟨j, hj⟩ + 1) = pfwUpdateWeights (α (ℓ ⟨j, hj⟩))
          (amo (ℓ ⟨j, hj⟩) (x (ℓ ⟨j, hj⟩)) (α (ℓ ⟨j, hj⟩)).support)
          (lmo (ℓ ⟨j, hj⟩) (x (ℓ ⟨j, hj⟩)))
          (α (ℓ ⟨j, hj⟩) (amo (ℓ ⟨j, hj⟩) (x (ℓ ⟨j, hj⟩)) (α (ℓ ⟨j, hj⟩)).support)) := by
    intro j hj hnotP
    have hk_notG : ℓ ⟨j, hj⟩ ∉ G := fun hG ↦ hnotP (fun _ ↦ hG)
    set k := ℓ ⟨j, hj⟩; have hrep := pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀ k
    set s_k := amo k (x k) (α k).support; set v_k := lmo k (x k)
    have hs_mem := ((isAmoFor_iff.mp hamo) k (x k) (α k).support hrep.support_nonempty).1
    rw [mem_goodIterSet_iff] at hk_notG; push Not at hk_notG
    obtain ⟨hlt1, hγ_ge⟩ := hk_notG; rw [pfwSubroutine_gammaMax] at hlt1 hγ_ge
    have h2_le := (hrep.lt_one_iff_two_le_card hs_mem).mp (WithTop.coe_lt_coe.mp hlt1)
    have hsub_SA : (α k).support ⊆ S_A := fun _ hu ↦ hAfin.mem_toFinset.mpr (hrep.support_subset hu)
    have hγ_le : (acFwGamma f gradf rSeq sub lmo x₀ L₀ k : WithTop ℝ) ≤ (α k s_k : WithTop ℝ) := by
      rw [acFwGamma_def, ← pfwSubroutine_gammaMax]; exact cappedStep_le_right _ _
    have hγ_eq := WithTop.coe_injective (le_antisymm hγ_le hγ_ge)
    have hk_acc : f (xBar k) < f (x k) := (Finset.mem_filter.mp (hℓ_mem ⟨j, hj⟩)).2
    have hvs : v_k ≠ s_k := fun heq ↦ by
      have hxBar_eq : xBar k = x k := by
        change acFwXBar f gradf rSeq sub lmo x₀ L₀ k = x k
        rw [acFwXBar_def, pfwSubroutine_dir, acFwV_def]
        change x k - acFwGamma f gradf rSeq sub lmo x₀ L₀ k • (s_k - v_k) = x k
        rw [heq, sub_self, smul_zero, sub_zero]
      exact lt_irrefl _ (hxBar_eq ▸ hk_acc)
    have hα_succ : α (k + 1) = pfwUpdateWeights (α k) s_k v_k (α k s_k) := by
      change acFwState f gradf rSeq sub lmo x₀ L₀ (k + 1) = _
      rw [acFwState_succ, decide_eq_true (show f (acFwXBar f gradf rSeq sub lmo x₀ L₀ k) <
        f (acFwX f gradf rSeq sub lmo x₀ L₀ k) from hk_acc), acFwV_def, hγ_eq]
      simp [sub, x, α, s_k, v_k]
    exact ⟨h2_le, hN_eq ▸ Finset.card_le_card hsub_SA, hs_mem, hvs, hα_succ⟩
  have hrun : ∀ a L, a + L ≤ M → (∀ j, a ≤ j → j < a + L → ¬ P j) → L ≤ 3 * N.factorial := by
    intro a L haL hbad
    set B := Finset.Ico a (a + L)
    set cFun : ℕ → ℕ := fun j ↦ if hj : j < M then (α (ℓ ⟨j, hj⟩)).support.card else 0
    have hc_mem : ∀ j ∈ B, cFun j ∈ Finset.Icc 2 N := fun j hjB ↦ by
      rw [Finset.mem_Ico] at hjB; have hjM : j < M := by omega
      obtain ⟨h2, hN, _, _, _⟩ := hbad_props hjM (hbad j hjB.1 hjB.2); simp [cFun, hjM, h2, hN]
    have hc_step_le : ∀ j, a ≤ j → j + 1 < a + L → cFun (j + 1) ≤ cFun j := fun j hj1 _ ↦ by
      have hjM : j < M := by omega
      have hj1M : j + 1 < M := by omega
      obtain ⟨_, _, hs_mem, hvs, hα_succ⟩ := hbad_props hjM (hbad j hj1 (by omega))
      have hrep := pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀ (ℓ ⟨j, hjM⟩)
      simp only [cFun, hjM, hj1M, ↓reduceDIte]
      change (acFwState f gradf rSeq sub lmo x₀ L₀ (ℓ ⟨j + 1, hj1M⟩)).support.card ≤ _
      rw [(hstep_gap hj1M).2]
      change (α (ℓ ⟨j, hjM⟩ + 1)).support.card ≤ _
      rw [hα_succ]
      exact (card_support_pfwUpdateWeights_drop_le hrep hs_mem hvs).1
    have hc_anti : ∀ {j₁ j₂}, a ≤ j₁ → j₁ ≤ j₂ → j₂ < a + L → cFun j₂ ≤ cFun j₁ := by
      intro j₁ j₂ hj1 hle hj2
      induction j₂ with
      | zero =>
        obtain rfl : j₁ = 0 := by omega
        exact le_rfl
      | succ m ih =>
        rcases eq_or_lt_of_le hle with rfl | _
        · exact le_rfl
        · exact (hc_step_le m (by omega) hj2).trans (ih (by omega) (by omega))
    have hfiber_le : ∀ c ∈ Finset.Icc 2 N,
        (B.filter (fun j ↦ cFun j = c)).card ≤ N.descFactorial c := fun c _ ↦ by
      set Fc := B.filter (fun j ↦ cFun j = c)
      by_cases hFc : Fc.Nonempty
      · set p := Fc.min' hFc; set q := Fc.max' hFc
        have hp_B : a ≤ p ∧ p < a + L :=
          Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem Fc hFc)).1
        have hq_B : a ≤ q ∧ q < a + L :=
          Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem Fc hFc)).1
        have hp_c : cFun p = c := (Finset.mem_filter.mp (Finset.min'_mem Fc hFc)).2
        have hq_c : cFun q = c := (Finset.mem_filter.mp (Finset.max'_mem Fc hFc)).2
        have hc_const : ∀ j, p ≤ j → j ≤ q → cFun j = c := fun j hjp hjq ↦ by
          have h1 := hc_anti (by omega) hjq hq_B.2
          have h2 := hc_anti hp_B.1 hjp (by omega); omega
        have hpM : p < M := by omega
        have hrep_p := pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀ (ℓ ⟨p, hpM⟩)
        have hcard_p : (α (ℓ ⟨p, hpM⟩)).support.card = c := by simpa [cFun, hpM] using hp_c
        obtain ⟨w, u_p, hw_p⟩ := swapWeightWitness_init
          (fun _ hu ↦ hAfin.mem_toFinset.mpr (hrep_p.support_subset hu)) hcard_p
        have hex_emb : ∀ j, p ≤ j → j ≤ q →
            ∃ u : Fin c ↪ S_A, ∀ hj : j < M, SwapWeightWitness S_A w (α (ℓ ⟨j, hj⟩)) u := by
          intro j hjp hjq
          induction j with
          | zero =>
            have hp0 : p = 0 := by omega
            exact ⟨u_p, fun _ ↦ by simpa [hp0] using hw_p⟩
          | succ m ih =>
            rcases eq_or_lt_of_le hjp with hp_eq | _
            · exact ⟨u_p, fun _ ↦ by simpa [hp_eq] using hw_p⟩
            · have hmM : m < M := by omega
              have hm1M : m + 1 < M := by omega
              obtain ⟨u_m, hu_m⟩ := ih (by omega) (by omega)
              obtain ⟨_, _, hs_m, hvs_m, hα_succ⟩ := hbad_props hmM (hbad m (by omega) (by omega))
              have hrep_m := pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀ (ℓ ⟨m, hmM⟩)
              have hcm : (α (ℓ ⟨m, hmM⟩)).support.card = c := by
                simpa [cFun, hmM] using hc_const m (by omega) (by omega)
              have hcm1 : (α (ℓ ⟨m + 1, hm1M⟩)).support.card = c := by
                simpa [cFun, hm1M] using hc_const (m + 1) (by omega) hjq
              have hv_not := (card_support_pfwUpdateWeights_drop_le hrep_m hs_m hvs_m).2 (by
                rw [← hα_succ]
                change (acFwState f gradf rSeq sub lmo x₀ L₀ (ℓ ⟨m, hmM⟩ + 1)).support.card = _
                rw [← (hstep_gap hm1M).2]; change (α (ℓ ⟨m + 1, hm1M⟩)).support.card = _
                rw [hcm1, hcm])
              obtain ⟨u', hu'⟩ := swapWeightWitness_step hrep_m hcm hs_m
                (hAfin.mem_toFinset.mpr (hlmo _ _).1) hv_not (hu_m hmM)
              refine ⟨u', fun hj ↦ ?_⟩
              change SwapWeightWitness S_A w
                (acFwState f gradf rSeq sub lmo x₀ L₀ (ℓ ⟨m + 1, hj⟩)) u'
              rw [(hstep_gap hj).2]; change SwapWeightWitness S_A w (α (ℓ ⟨m, hmM⟩ + 1)) u'
              rw [hα_succ]; exact hu'
        let embOf : Finset.Icc p q → (Fin c ↪ S_A) := fun z ↦
          (hex_emb z.1 (Finset.mem_Icc.mp z.2).1 (Finset.mem_Icc.mp z.2).2).choose
        have hemb_inj : Function.Injective embOf := fun z₁ z₂ heq ↦ by
          have hz1 := Finset.mem_Icc.mp z₁.2; have hz2 := Finset.mem_Icc.mp z₂.2
          have hz1M : z₁.1 < M := by omega
          have hz2M : z₂.1 < M := by omega
          have hx1 := swapWeightWitness_combo_eq
            (pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀ (ℓ ⟨z₁.1, hz1M⟩))
            (by simpa [cFun, hz1M] using hc_const z₁.1 hz1.1 hz1.2)
            ((hex_emb z₁.1 hz1.1 hz1.2).choose_spec hz1M)
          have hx2 := swapWeightWitness_combo_eq
            (pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀ (ℓ ⟨z₂.1, hz2M⟩))
            (by simpa [cFun, hz2M] using hc_const z₂.1 hz2.1 hz2.2)
            ((hex_emb z₂.1 hz2.1 hz2.2).choose_spec hz2M)
          have hx_eq : x (ℓ ⟨z₁.1, hz1M⟩) = x (ℓ ⟨z₂.1, hz2M⟩) := by
            change acFwX f gradf rSeq sub lmo x₀ L₀ (ℓ ⟨z₁.1, hz1M⟩) =
              acFwX f gradf rSeq sub lmo x₀ L₀ (ℓ ⟨z₂.1, hz2M⟩)
            rw [hx1, hx2]
            exact Finset.sum_congr rfl fun i _ ↦
              congrArg (w i • ·) (congrArg Subtype.val (congrFun (congrArg DFunLike.coe heq) i))
          exact Subtype.ext (congrArg Fin.val (hx_inj hx_eq))
        have hle := Fintype.card_le_of_injective embOf hemb_inj
        rw [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
          hN_eq] at hle
        exact (Finset.card_le_card fun _ hj ↦
          Finset.mem_Icc.mpr ⟨Finset.min'_le Fc _ hj, Finset.le_max' Fc _ hj⟩).trans hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFc, Finset.card_empty]; exact Nat.zero_le _
    rw [show L = B.card by simp [B], Finset.card_eq_sum_card_fiberwise hc_mem]
    exact (Finset.sum_le_sum hfiber_le).trans (sum_Icc_descFactorial_lt_three_mul_factorial N).le
  have hbij : ∀ (Q : Set ℕ) [DecidablePred (· ∈ Q)],
      ((Finset.range M).filter (fun j ↦ ∀ hj : j < M, ℓ ⟨j, hj⟩ ∈ Q)).card =
        (H ∩ Q ∩ Set.Iic t).ncard := fun Q _ ↦ by
    have hset : H ∩ Q ∩ Set.Iic t = ((Ht.filter (· ∈ Q) : Finset ℕ) : Set ℕ) := by
      ext k; simp only [Ht, Set.mem_inter_iff, Set.mem_Iic, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_range]
      exact ⟨fun ⟨⟨hH, hQ⟩, _⟩ ↦ ⟨⟨by omega, hH⟩, hQ⟩, fun ⟨⟨_, hH⟩, hQ⟩ ↦ ⟨⟨hH, hQ⟩, by omega⟩⟩
    rw [hset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun j hj ↦ ℓ ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
      (fun _ hj ↦ Finset.mem_filter.mpr ⟨hℓ_mem _, (Finset.mem_filter.mp hj).2 _⟩)
      (fun _ _ _ _ heq ↦ congrArg Fin.val (ℓ.injective heq)) fun k hk ↦ ?_
    obtain ⟨hkHt, hkQ⟩ := Finset.mem_filter.mp hk
    obtain ⟨i, rfl⟩ : k ∈ Set.range ℓ := by rwa [Finset.range_orderEmbOfFin Ht rfl]
    exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, fun _ ↦ hkQ⟩, rfl⟩
  have hbad_eq : (Finset.range M).filter (fun j ↦ ¬ P j) =
      (Finset.range M).filter (fun j ↦ ∀ hj : j < M, ℓ ⟨j, hj⟩ ∈ Gᶜ) :=
    Finset.filter_congr fun j hj ↦ by
      have hjM := Finset.mem_range.mp hj
      exact ⟨fun hn _ hG ↦ hn (fun _ ↦ hG), fun hc hp ↦ hc hjM (hp hjM)⟩
  have hcount := card_bad_le_mul_card_good_of_run_bound P hP0 hrun
  rwa [hbad_eq, hbij Gᶜ, hbij G] at hcount

/-- **Accepted good-step frequency bound (`\label{eq:pairwise-count}`, `unified.tex:564-567`):**
`|\mathcal{H} ∩ \mathcal{G} ∩ [t]| ≥ |\mathcal{H} ∩ [t]| / (3 |A|! + 1)`. -/
theorem pfw_accepted_good_card_ge (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ : E} {L₀ : ℝ}
    (hAfin : A.Finite) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hL₀ : 0 ≤ L₀) (t : ℕ) :
    ((acFwAcceptedSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩ Set.Iic t).ncard : ℝ) /
        (3 * (Nat.factorial A.ncard : ℝ) + 1) ≤
      ((acFwAcceptedSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩
        goodIterSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩ Set.Iic t).ncard : ℝ) := by
  set H := acFwAcceptedSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀
  set G := goodIterSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀
  have hbad := pfw_accepted_bad_card_le f gradf rSeq hAfin hamo hlmo hx₀ hL₀ t
  have hunion : H ∩ Set.Iic t = (H ∩ G ∩ Set.Iic t) ∪ (H ∩ Gᶜ ∩ Set.Iic t) := by
    ext k; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]; tauto
  have hle_sum : (H ∩ Set.Iic t).ncard ≤
      (H ∩ G ∩ Set.Iic t).ncard + (H ∩ Gᶜ ∩ Set.Iic t).ncard := hunion ▸ Set.ncard_union_le _ _
  have hnat : (H ∩ Set.Iic t).ncard ≤ (3 * A.ncard.factorial + 1) * (H ∩ G ∩ Set.Iic t).ncard := by
    nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (Nat.factorial A.ncard : ℝ) + 1)]
  have hreal : ((H ∩ Set.Iic t).ncard : ℝ) ≤
      (3 * (Nat.factorial A.ncard : ℝ) + 1) * ((H ∩ G ∩ Set.Iic t).ncard : ℝ) := by
    exact_mod_cast hnat
  linarith

end CombinatorialBadRunBound

section AdmissibilityAndLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Natural-number form of `\label{eq:pfw:lb}` (`unified.tex:641-647`):
`t + 1 ≤ (3 |A|! + 1) * (|\mathcal{G} ∩ \mathcal{I}_η ∩ [t]| + ⌊log_η(L / (r L_0))⌋)`. -/
theorem pfw_good_sig_card_ge_nat {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ : E} {L₀ η : ℝ}
    (hAfin : A.Finite) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hη_gt : 1 < η) (hη_lt : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    (t : ℕ) :
    t + 1 ≤ (3 * A.ncard.factorial + 1) *
      ((goodIterSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩
          sigDescentSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ η ∩ Set.Iic t).ncard +
        Nat.floor (Real.logb η (L / (r * L₀)))) := by
  set sub := pfwSubroutine amo; set G := goodIterSet f gradf rSeq sub lmo x₀ L₀
  set Iη := sigDescentSet f gradf rSeq sub lmo x₀ L₀ η
  set H := acFwAcceptedSet f gradf rSeq sub lmo x₀ L₀
  have hfin_Iic : ∀ S : Set ℕ, (S ∩ Set.Iic t).Finite := fun _ ↦
    (Set.finite_Iic t).subset Set.inter_subset_right
  have hIGc_le : (Iη ∩ Gᶜ ∩ Set.Iic t).ncard ≤ (H ∩ Gᶜ ∩ Set.Iic t).ncard := by
    refine Set.ncard_le_ncard ?_ (hfin_Iic _)
    rintro k ⟨⟨hkI, hkG⟩, hkt⟩
    have hLk_pos := acFwL_pos f gradf rSeq sub lmo x₀ hL₀_pos (fun m ↦ (hdamp.1 m).1) k
    have hgmax_pos := pfw_gammaMax_pos f gradf rSeq hamo hlmo hx₀ hL₀_pos.le k
    exact ⟨⟨(accepted_of_sigDescent_not_good f gradf rSeq sub lmo x₀ L₀ η hη_lt hLk_pos
      hgmax_pos hkI hkG).1, hkG⟩, hkt⟩
  have hHGc_le := pfw_accepted_bad_card_le f gradf rSeq hAfin hamo hlmo hx₀ hL₀_pos.le t
  have hHG_le : (H ∩ G ∩ Set.Iic t).ncard ≤
      (G ∩ Iη ∩ Set.Iic t).ncard + (Iηᶜ ∩ Set.Iic t).ncard := by
    refine (Set.ncard_le_ncard ?_ ((hfin_Iic _).union (hfin_Iic _))).trans (Set.ncard_union_le _ _)
    rintro k ⟨⟨_, hkG⟩, hkt⟩
    by_cases hkI : k ∈ Iη <;> [exact Or.inl ⟨⟨hkG, hkI⟩, hkt⟩; exact Or.inr ⟨hkI, hkt⟩]
  have hpart_t : Set.Iic t = (G ∩ Iη ∩ Set.Iic t) ∪ (Iη ∩ Gᶜ ∩ Set.Iic t) ∪ (Iηᶜ ∩ Set.Iic t) := by
    ext k; simp only [Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases hkI : k ∈ Iη <;> by_cases hkG : k ∈ G <;> tauto
  have hIic_card : (Set.Iic t).ncard = t + 1 := by
    have heq : Set.Iic t = ((Finset.range (t + 1) : Finset ℕ) : Set ℕ) := by ext k; simp
    rw [heq, Set.ncard_coe_finset, Finset.card_range]
  have hsum_t : t + 1 ≤ (G ∩ Iη ∩ Set.Iic t).ncard + (Iη ∩ Gᶜ ∩ Set.Iic t).ncard +
      (Iηᶜ ∩ Set.Iic t).ncard :=
    calc t + 1 = (Set.Iic t).ncard := hIic_card.symm
      _ = ((G ∩ Iη ∩ Set.Iic t) ∪ (Iη ∩ Gᶜ ∩ Set.Iic t) ∪ (Iηᶜ ∩ Set.Iic t)).ncard :=
          congrArg Set.ncard hpart_t
      _ ≤ ((G ∩ Iη ∩ Set.Iic t) ∪ (Iη ∩ Gᶜ ∩ Set.Iic t)).ncard + (Iηᶜ ∩ Set.Iic t).ncard :=
          Set.ncard_union_le _ _
      _ ≤ (G ∩ Iη ∩ Set.Iic t).ncard + (Iη ∩ Gᶜ ∩ Set.Iic t).ncard + (Iηᶜ ∩ Set.Iic t).ncard :=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
  have hcompl := card_compl_sigDescentSet_inter_le hsmooth hdamp sub lmo x₀ hη_gt hL₀_pos hL₀_le t
  nlinarith

/-- **Cardinality lower bound (`\label{eq:pfw:lb}` in `\label{lem:pairwise-sub}`):**
`|\mathcal{G} ∩ \mathcal{I}_η ∩ [t]| ≥ (t + 1) / (3 |A|! + 1) - ⌊log_η(L / (r L_0))⌋`. -/
theorem pfw_good_sig_card_ge {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ : E} {L₀ η : ℝ}
    (hAfin : A.Finite) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hη_gt : 1 < η) (hη_lt : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    (t : ℕ) :
    ((t : ℝ) + 1) / (3 * (Nat.factorial A.ncard : ℝ) + 1) -
        (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) ≤
      ((goodIterSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩
        sigDescentSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ η ∩ Set.Iic t).ncard : ℝ) := by
  have hnat := pfw_good_sig_card_ge_nat hsmooth hdamp hAfin hamo hlmo hx₀ hη_gt hη_lt hL₀_pos
    hL₀_le t
  have hpos : (0 : ℝ) < 3 * (Nat.factorial A.ncard : ℝ) + 1 := by positivity
  have hreal : ((t : ℝ) + 1) ≤ (3 * (Nat.factorial A.ncard : ℝ) + 1) *
      (((goodIterSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩
          sigDescentSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ η ∩ Set.Iic t).ncard : ℝ) +
        (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ)) := by exact_mod_cast hnat
  have hdiv : ((t : ℝ) + 1) / (3 * (Nat.factorial A.ncard : ℝ) + 1) ≤
      ((goodIterSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩
          sigDescentSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ η ∩ Set.Iic t).ncard : ℝ) +
        (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) := (div_le_iff₀ hpos).mpr (by linarith)
  linarith

/-- For any `η ∈ (1, 2)`, `\mathcal{G} ∩ \mathcal{I}_η` is infinite under `pfwSubroutine`
(`unified.tex:647`). -/
theorem pfw_good_sig_infinite {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ : E} {L₀ η : ℝ}
    (hAfin : A.Finite) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hη_gt : 1 < η) (hη_lt : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    (goodIterSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩
      sigDescentSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ η).Infinite := by
  obtain ⟨hr_mem, r, hr_Ioc, hprod⟩ := isAdmissibleDamping_iff.mp hdamp
  set S := goodIterSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ ∩
    sigDescentSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ η
  set C := Nat.floor (Real.logb η (L / (r * L₀)))
  intro hfin
  set T := (3 * A.ncard.factorial + 1) * (S.ncard + C)
  have hsub_le : (S ∩ Set.Iic T).ncard ≤ S.ncard := Set.ncard_le_ncard Set.inter_subset_left hfin
  have hlb := pfw_good_sig_card_ge_nat hsmooth ⟨hr_mem, hr_Ioc, hprod⟩ hAfin hamo hlmo hx₀
    hη_gt hη_lt hL₀_pos hL₀_le T
  change T + 1 ≤ (3 * A.ncard.factorial + 1) * ((S ∩ Set.Iic T).ncard + C) at hlb
  have hle_T : (3 * A.ncard.factorial + 1) * ((S ∩ Set.Iic T).ncard + C) ≤ T :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hsub_le C)
  omega

/-- Infinitude of `\mathcal{G}` for `pfwSubroutine` (`\label{cond:sub}` part (ii) in
`\label{lem:pairwise-sub}`). -/
theorem pfw_goodIterSet_infinite {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ : E} {L₀ : ℝ}
    (hAfin : A.Finite) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    (goodIterSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀).Infinite :=
  (pfw_good_sig_infinite hsmooth hdamp hAfin hamo hlmo hx₀ (η := 3 / 2) (by norm_num) (by norm_num)
    hL₀_pos hL₀_le).mono Set.inter_subset_left

/-- Convex Frank-Wolfe gap bound with `R = 1` for `pfwSubroutine` (`unified.tex:649-657`). -/
theorem pfw_convex_gap_one {f : E → ℝ} {gradf : E → E} (rSeq : ℕ → ℝ)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ xStar : E} {L₀ : ℝ}
    (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hxStar : xStar ∈ convexHull ℝ A) (hL₀ : 0 ≤ L₀)
    (hf : ConvexOn ℝ Set.univ f) (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (t : ℕ) :
    f (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t) - f xStar ≤
      ⟪gradf (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t),
        acFwDir f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t⟫ := by
  have hrep := pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀ t
  set x_t := acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t
  set α_t := acFwState f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t
  have hamo_ge := inner_amo_sub_nonneg hrep
    ((isAmoFor_iff.mp hamo) t x_t α_t.support hrep.support_nonempty).2
  have hfw_ge := frankWolfeGap_convex_ge hf hgrad hxStar (hlmo t x_t).2
  rw [pfwSubroutine_dir, acFwV_def]
  have hsplit : amo t x_t α_t.support - lmo t x_t =
      (amo t x_t α_t.support - x_t) + (x_t - lmo t x_t) := by abel
  rw [hsplit, inner_add_right]; linarith

/-- **Lemma (`\label{lem:pairwise-sub}`, `unified.tex:538-549`):** under `L`-Lipschitz gradient
smoothness, admissible damping `rSeq`, `0 < L₀ ≤ L`, and finite dictionary `A` of diameter `≤ D_A`,
the pairwise Frank-Wolfe subroutine `pfwSubroutine amo` satisfies Condition 2
(`IsAdmissibleSubroutine`) on `X = convexHull ℝ A` with `R = 1` in the convex case. -/
theorem pfw_isAdmissibleSubroutine {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {D_A : ℝ} {x₀ xStar : E} {L₀ : ℝ}
    (hAfin : A.Finite) (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hxStar : xStar ∈ convexHull ℝ A)
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    IsAdmissibleSubroutine f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀
      (convexHull ℝ A) D_A xStar := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t γ hγ0 hγ_le ↦ ?_,
    pfw_dir_nonneg f gradf rSeq hamo hlmo hx₀ hL₀_pos.le,
    pfw_goodIterSet_infinite hsmooth hdamp hAfin hamo hlmo hx₀ hL₀_pos hL₀_le, fun hf ↦ ?_⟩
  · have hrep := pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀_pos.le t
    have hs_mem := ((isAmoFor_iff.mp hamo) t
      (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t) _ hrep.support_nonempty).1
    rw [pfwSubroutine_dir, acFwV_def]; exact hAdiam _ (hrep.support_subset hs_mem) _ (hlmo t _).1
  · exact (pfw_gammaMax_pos f gradf rSeq hamo hlmo hx₀ hL₀_pos.le t).le
  · have hrep := pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀_pos.le t
    rw [pfwSubroutine_gammaMax] at hγ_le; rw [pfwSubroutine_dir, acFwV_def]
    exact (isActiveSetRep_pfwUpdateWeights hrep (hlmo t _).1 hγ0
      (WithTop.coe_le_coe.mp hγ_le)).mem_convexHull
  · refine ⟨1, le_rfl, fun t ↦ ?_⟩
    rw [div_one]; exact pfw_convex_gap_one rSeq hamo hlmo hx₀ hxStar hL₀_pos.le hf hgrad t

end AdmissibilityAndLowerBound

end Papers.arxiv_2605_15512
