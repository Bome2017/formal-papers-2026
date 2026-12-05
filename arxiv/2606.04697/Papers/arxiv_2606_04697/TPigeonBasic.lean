module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kiselev, "Randomized separations in
   black-box TFNP", arXiv:2606.04697, https://arxiv.org/abs/2606.04697. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04697.Symmetry
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations, Parameter Reductions, and Hard Inputs for `t-Pigeon` (`t-PPP`)

This module formalizes the foundational definitions, parameter-padding reductions, hard input set,
and non-witnessing/refinement properties for `t-Pigeon` and `t-PPP` (Section 4.3,
`arxiv_1.tex:612-748`):

* `tPigeonInst`, `tPigeonProblem`, `InTPPP`, `tPigeonProblem_inTFNP`: the `t-Pigeon` search
  problem and black-box complexity class `t-PPP` (Definition 12).
* `tPigeon_reducible_of_le`: unconditional depth-1 padding reduction between `t₁-Pigeon` and
  `t₂-Pigeon` (establishing the parameter equivalence `arxiv_1.tex:620` without external axioms).
* `IsTPigeonValid`, `IsTPigeonFullGroup`, `tPigeonHard`, `tPigeonP`: non-witnessing
  characterization (`tPigeon_not_isWitnessing_iff`) and refinement into `tPigeonP`
  (`tPigeon_exists_refine`).
-/

public section

namespace Papers.arxiv_2606_04697

/-! ### Definition of `t-Pigeon` and `t-PPP` -/

/-- The size-`N` instance of `t-Pigeon` (`arxiv_1.tex:615-617`): `(t - 1) * N + 1` pigeons mapped
into `N` holes (`Fin N`) or `⊥ = none`. A solution is either a homeless pigeon (`inl i` with
`x i = none`) or a `t`-collision (`inr ⟨f, hinj⟩` with `x (f a) = x (f b)` for all `a, b`). -/
abbrev tPigeonInst (N t : ℕ) : SearchProblemInstance where
  Alphabet := Option (Fin N)
  inputLen := (t - 1) * N + 1
  Sol := Fin ((t - 1) * N + 1) ⊕ { f : Fin t → Fin ((t - 1) * N + 1) // Function.Injective f }
  rel x o :=
    match o with
    | .inl i => x i = none
    | .inr ⟨f, _⟩ => ∀ a b : Fin t, x (f a) = x (f b)

/-- The black-box search problem `t-Pigeon = {t(N)-Pigeon_N}`. -/
abbrev tPigeonProblem (t : ℕ → ℕ) : SearchProblem where
  inst N := tPigeonInst N (t N)

/-- The black-box complexity class `t-PPP`: `TFNP` problems reducible to `t-Pigeon`
(Section 4.3, `arxiv_1.tex:614-618`). -/
@[expose] def InTPPP (t : ℕ → ℕ) (R : SearchProblem) : Prop :=
  R.InTFNP ∧ Reducible R (tPigeonProblem t)

/-- `t-Pigeon_N` is total for all `N` and `t`. -/
theorem tPigeonInst_isTotal {N t : ℕ} : (tPigeonInst N t).IsTotal := by
  classical
  intro x
  by_cases hnone : ∃ i : Fin ((t - 1) * N + 1), x i = none
  · obtain ⟨i, hi⟩ := hnone
    exact ⟨Sum.inl i, hi⟩
  · push Not at hnone
    let g : Fin ((t - 1) * N + 1) → Fin N := fun i ↦
      (x i).get (Option.isSome_iff_ne_none.mpr (hnone i))
    have hlt : (Finset.univ : Finset (Fin N)).card * (t - 1) <
        (Finset.univ : Finset (Fin ((t - 1) * N + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      nlinarith
    obtain ⟨h, _, hcard⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := g)
        (fun _ _ ↦ Finset.mem_univ _) hlt
    have hle : t ≤ (Finset.univ.filter fun i ↦ g i = h).card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
    have hcard_eq : Fintype.card (Fin t) = Fintype.card S := by
      rw [Fintype.card_fin, Fintype.card_coe, hScard]
    let e : Fin t ≃ S := Fintype.equivOfCardEq hcard_eq
    let f : Fin t → Fin ((t - 1) * N + 1) := fun a ↦ (e a).val
    have hinj : Function.Injective f := Subtype.val_injective.comp e.injective
    refine ⟨Sum.inr ⟨f, hinj⟩, fun a b ↦ ?_⟩
    have ha : g (f a) = h := (Finset.mem_filter.mp (hSsub (e a).property)).2
    have hb : g (f b) = h := (Finset.mem_filter.mp (hSsub (e b).property)).2
    have hxa : x (f a) = some (g (f a)) := (Option.some_get _).symm
    have hxb : x (f b) = some (g (f b)) := (Option.some_get _).symm
    rw [hxa, hxb, ha, hb]

/-- Query tree checking whether `x (f k) = v` for all `k : Fin m` in depth at most `m`. -/
private def allEqValTree {ι σ : Type*} [DecidableEq σ] :
    ∀ m : ℕ, (Fin m → ι) → σ → QueryTree ι σ Bool
  | 0, _, _ => .leaf true
  | m + 1, f, v =>
    .branch (f 0) fun a ↦
      if a = v then allEqValTree m (fun k ↦ f k.succ) v else .leaf false

private theorem allEqValTree_depth_le {ι σ : Type*} [DecidableEq σ] [Fintype σ] :
    ∀ (m : ℕ) (f : Fin m → ι) (v : σ), (allEqValTree m f v).depth ≤ m
  | 0, _, _ => by simp [allEqValTree]
  | m + 1, f, v => by
    simp only [allEqValTree]
    refine QueryTree.depth_branch_le fun a ↦ ?_
    split_ifs
    · exact allEqValTree_depth_le m (fun k ↦ f k.succ) v
    · simp

private theorem allEqValTree_eval_iff {ι σ : Type*} [DecidableEq σ] :
    ∀ (m : ℕ) (f : Fin m → ι) (v : σ) (x : ι → σ),
      (allEqValTree m f v).eval x = true ↔ ∀ k : Fin m, x (f k) = v
  | 0, _, _, _ => by simp [allEqValTree]
  | m + 1, f, v, x => by
    simp only [allEqValTree, QueryTree.eval_branch]
    constructor
    · intro h k
      split_ifs at h with h0
      · refine Fin.cases h0 ?_ k
        exact (allEqValTree_eval_iff m (fun j ↦ f j.succ) v x).mp h
      · simp at h
    · intro hall
      have h0 : x (f 0) = v := hall 0
      simp only [h0, ↓reduceIte]
      exact (allEqValTree_eval_iff m (fun j ↦ f j.succ) v x).mpr fun j ↦ hall j.succ

/-- `t-Pigeon` belongs to black-box `TFNP` whenever `2 ≤ t N` and `t` is polylogarithmic. -/
theorem tPigeonProblem_inTFNP {t : ℕ → ℕ} (ht2 : ∀ N, 2 ≤ t N) (ht : IsPolyLog t) :
    (tPigeonProblem t).InTFNP := by
  refine ⟨fun _ ↦ tPigeonInst_isTotal, t, ht, fun N ↦ ?_⟩
  have htpos : 0 < t N := by have := ht2 N; omega
  let T : (tPigeonInst N (t N)).Sol →
      QueryTree (Fin ((t N - 1) * N + 1)) (Option (Fin N)) Bool := fun o ↦
    match o with
    | .inl i => QueryTree.queryCoord i fun a ↦ a.isNone
    | .inr ⟨f, _⟩ =>
      .branch (f ⟨0, htpos⟩) fun v ↦
        allEqValTree (t N - 1) (fun k ↦ f ⟨k.val + 1, by omega⟩) v
  refine ⟨T, fun o ↦ ?_⟩
  cases o with
  | inl i =>
    refine ⟨(QueryTree.depth_queryCoord_le i _).trans (by have := ht2 N; omega), fun x ↦ ?_⟩
    simp [T, Option.isNone_iff_eq_none]
  | inr p =>
    rcases p with ⟨f, hinj⟩
    refine ⟨?_, fun x ↦ ?_⟩
    · simp only [T]
      have hd :
          (QueryTree.branch (f ⟨0, htpos⟩) fun v ↦
            allEqValTree (t N - 1) (fun k : Fin (t N - 1) ↦ f ⟨k.val + 1, by omega⟩) v).depth ≤
              (t N - 1) + 1 :=
        QueryTree.depth_branch_le fun v ↦
          allEqValTree_depth_le (σ := Option (Fin N)) (t N - 1)
            (fun k : Fin (t N - 1) ↦ f ⟨k.val + 1, by omega⟩) v
      exact hd.trans (by omega)
    · simp only [T, QueryTree.eval_branch, allEqValTree_eval_iff]
      constructor
      · intro hall k
        exact hall ⟨k.val + 1, by omega⟩ ⟨0, htpos⟩
      · intro h a b
        have hEq : ∀ c : Fin (t N), x (f c) = x (f ⟨0, htpos⟩) := fun c ↦ by
          rcases Nat.eq_zero_or_pos c.val with hc0 | hcpos
          · have : c = ⟨0, htpos⟩ := Fin.ext hc0
            rw [this]
          · have hc : c = ⟨(c.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hc]
            exact h ⟨c.val - 1, by omega⟩
        exact (hEq a).trans (hEq b).symm

/-! ### Unconditional Depth-1 Padding Reduction Between `t₁-Pigeon` and `t₂-Pigeon` -/

/-- Exact arithmetic identity for padding `(t₁ - 1) * N + 1` real pigeons with `(t₂ - t₁)` dummy
pigeons per original hole and `(t₂ - 1)` dummy pigeons per extra hole (`arxiv_1.tex:620, 757`). -/
private theorem tPigeon_pad_len {N M t₁ t₂ : ℕ} (hNM : N ≤ M) (ht1 : 1 ≤ t₁) (ht12 : t₁ ≤ t₂) :
    ((t₁ - 1) * N + 1) + N * (t₂ - t₁) + (M - N) * (t₂ - 1) = (t₂ - 1) * M + 1 := by
  have h1 : (t₁ - 1) + (t₂ - t₁) = t₂ - 1 := by omega
  have h2 : N + (M - N) = M := Nat.add_sub_of_le hNM
  calc
    ((t₁ - 1) * N + 1) + N * (t₂ - t₁) + (M - N) * (t₂ - 1)
        = ((t₁ - 1) + (t₂ - t₁)) * N + (t₂ - 1) * (M - N) + 1 := by ring
    _ = (t₂ - 1) * N + (t₂ - 1) * (M - N) + 1 := by rw [h1]
    _ = (t₂ - 1) * (N + (M - N)) + 1 := by ring
    _ = (t₂ - 1) * M + 1 := by rw [h2]

/-- Static hole assignment for dummy coordinates in `Fin ((t₂ - 1) * M + 1)` above
`l₁ = (t₁ - 1) * N + 1`: assigns `(t₂ - t₁)` dummies to each `h < N` and `(t₂ - 1)` dummies to
each `N ≤ h < M`. -/
private def padDummyHole {N M t₁ t₂ : ℕ} (hNM : N ≤ M) (ht1 : 1 ≤ t₁) (ht12 : t₁ ≤ t₂)
    (i : Fin ((t₂ - 1) * M + 1)) (hi : ¬ i.val < (t₁ - 1) * N + 1) : Fin M :=
  let off := i.val - ((t₁ - 1) * N + 1)
  if hoff : off < N * (t₂ - t₁) then
    ⟨off / (t₂ - t₁), by
      have hpos : 0 < t₂ - t₁ := by
        by_contra h0
        have : t₂ - t₁ = 0 := by omega
        rw [this, mul_zero] at hoff
        omega
      have hlt : off / (t₂ - t₁) < N := (Nat.div_lt_iff_lt_mul hpos).mpr hoff
      omega⟩
  else
    ⟨N + (off - N * (t₂ - t₁)) / (t₂ - 1), by
      have hpos : 0 < t₂ - 1 := by
        by_contra h0
        have hzero : t₂ - 1 = 0 := by omega
        have hmul : (t₂ - 1) * M = 0 := by rw [hzero, zero_mul]
        have hlt := i.isLt
        omega
      have hlen := tPigeon_pad_len hNM ht1 ht12
      have hlt_off : off - N * (t₂ - t₁) < (M - N) * (t₂ - 1) := by omega
      have hdiv : (off - N * (t₂ - t₁)) / (t₂ - 1) < M - N :=
        (Nat.div_lt_iff_lt_mul hpos).mpr hlt_off
      omega⟩

private theorem card_padDummyHole_lt {N M t₁ t₂ : ℕ} (hNM : N ≤ M) (ht1 : 1 ≤ t₁) (ht12 : t₁ ≤ t₂)
    (h : Fin M) (hh : h.val < N) :
    (Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
      ∃ hi : ¬ i.val < (t₁ - 1) * N + 1, padDummyHole hNM ht1 ht12 i hi = h).card ≤ t₂ - t₁ := by
  classical
  let l₁ := (t₁ - 1) * N + 1
  have hsub :
      (Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
        ∃ hi : ¬ i.val < l₁, padDummyHole hNM ht1 ht12 i hi = h).image
        (fun i ↦ i.val - l₁ - h.val * (t₂ - t₁)) ⊆
      Finset.range (t₂ - t₁) := by
    intro r hr
    obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hi, heq⟩ := (Finset.mem_filter.mp hi_mem).2
    simp only [Finset.mem_range]
    dsimp only [padDummyHole] at heq
    split_ifs at heq with hoff
    · have hdiv : (i.val - l₁) / (t₂ - t₁) = h.val := congrArg Fin.val heq
      have hpos : 0 < t₂ - t₁ := by
        by_contra h0
        have hzero : t₂ - t₁ = 0 := by omega
        rw [hzero, mul_zero] at hoff
        omega
      have hmod := Nat.div_add_mod (i.val - l₁) (t₂ - t₁)
      have hmod_lt := Nat.mod_lt (i.val - l₁) hpos
      rw [hdiv, mul_comm] at hmod
      omega
    · have hval : N + (i.val - l₁ - N * (t₂ - t₁)) / (t₂ - 1) = h.val := congrArg Fin.val heq
      have hge : N ≤ h.val := hval ▸ Nat.le_add_right N _
      omega
  have hinj : Set.InjOn (fun i : Fin ((t₂ - 1) * M + 1) ↦ i.val - l₁ - h.val * (t₂ - t₁))
      (Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
        ∃ hi : ¬ i.val < l₁, padDummyHole hNM ht1 ht12 i hi = h) := by
    intro i₁ h₁ i₂ h₂ heq
    obtain ⟨hi₁, heq₁⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨hi₂, heq₂⟩ := (Finset.mem_filter.mp h₂).2
    dsimp only at heq
    dsimp only [padDummyHole] at heq₁ heq₂
    split_ifs at heq₁ with hoff₁
    · split_ifs at heq₂ with hoff₂
      · have hd1 : (i₁.val - l₁) / (t₂ - t₁) = h.val := congrArg Fin.val heq₁
        have hd2 : (i₂.val - l₁) / (t₂ - t₁) = h.val := congrArg Fin.val heq₂
        have hge1 : h.val * (t₂ - t₁) ≤ i₁.val - l₁ := by
          rw [← hd1, mul_comm]; exact Nat.mul_div_le _ _
        have hge2 : h.val * (t₂ - t₁) ≤ i₂.val - l₁ := by
          rw [← hd2, mul_comm]; exact Nat.mul_div_le _ _
        exact Fin.ext (by omega)
      · have hval : N + (i₂.val - l₁ - N * (t₂ - t₁)) / (t₂ - 1) = h.val := congrArg Fin.val heq₂
        have hge : N ≤ h.val := hval ▸ Nat.le_add_right N _
        omega
    · have hval : N + (i₁.val - l₁ - N * (t₂ - t₁)) / (t₂ - 1) = h.val := congrArg Fin.val heq₁
      have hge : N ≤ h.val := hval ▸ Nat.le_add_right N _
      omega
  calc
    (Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
        ∃ hi : ¬ i.val < l₁, padDummyHole hNM ht1 ht12 i hi = h).card
        = ((Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
            ∃ hi : ¬ i.val < l₁, padDummyHole hNM ht1 ht12 i hi = h).image
            (fun i ↦ i.val - l₁ - h.val * (t₂ - t₁))).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (t₂ - t₁)).card := Finset.card_le_card hsub
    _ = t₂ - t₁ := Finset.card_range _

private theorem card_padDummyHole_ge {N M t₁ t₂ : ℕ} (hNM : N ≤ M) (ht1 : 1 ≤ t₁) (ht12 : t₁ ≤ t₂)
    (h : Fin M) (hh : N ≤ h.val) :
    (Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
      ∃ hi : ¬ i.val < (t₁ - 1) * N + 1, padDummyHole hNM ht1 ht12 i hi = h).card ≤ t₂ - 1 := by
  classical
  let l₁ := (t₁ - 1) * N + 1
  let base := l₁ + N * (t₂ - t₁) + (h.val - N) * (t₂ - 1)
  have hsub :
      (Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
        ∃ hi : ¬ i.val < l₁, padDummyHole hNM ht1 ht12 i hi = h).image (fun i ↦ i.val - base) ⊆
      Finset.range (t₂ - 1) := by
    intro r hr
    obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hi, heq⟩ := (Finset.mem_filter.mp hi_mem).2
    simp only [Finset.mem_range]
    dsimp only [padDummyHole] at heq
    split_ifs at heq with hoff
    · have hval : (i.val - l₁) / (t₂ - t₁) = h.val := congrArg Fin.val heq
      have hpos : 0 < t₂ - t₁ := by
        by_contra h0
        have hzero : t₂ - t₁ = 0 := by omega
        rw [hzero, mul_zero] at hoff
        omega
      have hlt : (i.val - l₁) / (t₂ - t₁) < N := (Nat.div_lt_iff_lt_mul hpos).mpr hoff
      omega
    · have hval : N + (i.val - l₁ - N * (t₂ - t₁)) / (t₂ - 1) = h.val := congrArg Fin.val heq
      have hdiv : (i.val - l₁ - N * (t₂ - t₁)) / (t₂ - 1) = h.val - N := by omega
      have hpos : 0 < t₂ - 1 := by
        by_contra h0
        have hzero : t₂ - 1 = 0 := by omega
        have hmul : (t₂ - 1) * M = 0 := by rw [hzero, zero_mul]
        have hlt := i.isLt
        omega
      have hmod := Nat.div_add_mod (i.val - l₁ - N * (t₂ - t₁)) (t₂ - 1)
      have hmod_lt := Nat.mod_lt (i.val - l₁ - N * (t₂ - t₁)) hpos
      rw [hdiv, mul_comm] at hmod
      omega
  have hinj : Set.InjOn (fun i : Fin ((t₂ - 1) * M + 1) ↦ i.val - base)
      (Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
        ∃ hi : ¬ i.val < l₁, padDummyHole hNM ht1 ht12 i hi = h) := by
    intro i₁ h₁ i₂ h₂ heq
    obtain ⟨hi₁, heq₁⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨hi₂, heq₂⟩ := (Finset.mem_filter.mp h₂).2
    dsimp only at heq
    dsimp only [padDummyHole] at heq₁ heq₂
    split_ifs at heq₁ with hoff₁
    · have hval : (i₁.val - l₁) / (t₂ - t₁) = h.val := congrArg Fin.val heq₁
      have hpos : 0 < t₂ - t₁ := by
        by_contra h0
        have hzero : t₂ - t₁ = 0 := by omega
        rw [hzero, mul_zero] at hoff₁
        omega
      have hlt : (i₁.val - l₁) / (t₂ - t₁) < N := (Nat.div_lt_iff_lt_mul hpos).mpr hoff₁
      omega
    · split_ifs at heq₂ with hoff₂
      · have hval : (i₂.val - l₁) / (t₂ - t₁) = h.val := congrArg Fin.val heq₂
        have hpos : 0 < t₂ - t₁ := by
          by_contra h0
          have hzero : t₂ - t₁ = 0 := by omega
          rw [hzero, mul_zero] at hoff₂
          omega
        have hlt : (i₂.val - l₁) / (t₂ - t₁) < N := (Nat.div_lt_iff_lt_mul hpos).mpr hoff₂
        omega
      · have hval₁ : N + (i₁.val - l₁ - N * (t₂ - t₁)) / (t₂ - 1) = h.val := congrArg Fin.val heq₁
        have hval₂ : N + (i₂.val - l₁ - N * (t₂ - t₁)) / (t₂ - 1) = h.val := congrArg Fin.val heq₂
        have hd1 : (i₁.val - l₁ - N * (t₂ - t₁)) / (t₂ - 1) = h.val - N := by omega
        have hd2 : (i₂.val - l₁ - N * (t₂ - t₁)) / (t₂ - 1) = h.val - N := by omega
        have hge1 : base ≤ i₁.val := by
          have : (h.val - N) * (t₂ - 1) ≤ i₁.val - l₁ - N * (t₂ - t₁) := by
            rw [← hd1, mul_comm]; exact Nat.mul_div_le _ _
          omega
        have hge2 : base ≤ i₂.val := by
          have : (h.val - N) * (t₂ - 1) ≤ i₂.val - l₁ - N * (t₂ - t₁) := by
            rw [← hd2, mul_comm]; exact Nat.mul_div_le _ _
          omega
        exact Fin.ext (by omega)
  calc
    (Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
        ∃ hi : ¬ i.val < l₁, padDummyHole hNM ht1 ht12 i hi = h).card
        = ((Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
            ∃ hi : ¬ i.val < l₁, padDummyHole hNM ht1 ht12 i hi = h).image
            (fun i ↦ i.val - base)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (t₂ - 1)).card := Finset.card_le_card hsub
    _ = t₂ - 1 := Finset.card_range _

/-- Depth-1 instance pseudo-reduction from `tPigeonInst N t₁` to `tPigeonInst M t₂` whenever
`N ≤ M`, `2 ≤ t₁`, and `t₁ ≤ t₂` (`arxiv_1.tex:620`). -/
noncomputable def tPigeonPadPR {N M t₁ t₂ : ℕ} (hNM : N ≤ M) (ht1 : 2 ≤ t₁) (ht12 : t₁ ≤ t₂) :
    PseudoReduction (tPigeonInst N t₁) (tPigeonInst M t₂) := by
  classical
  let l₁ := (t₁ - 1) * N + 1
  let mapSym : Option (Fin N) → Option (Fin M) := Option.map fun h ↦ ⟨h.val, by omega⟩
  let fallback : (tPigeonInst N t₁).Sol := Sum.inl ⟨0, by omega⟩
  exact
    { f := fun i ↦
        if hi : i.val < l₁ then
          QueryTree.queryCoord ⟨i.val, hi⟩ mapSym
        else
          .leaf (some (padDummyHole hNM (by omega) ht12 i hi))
      g := fun o ↦ QueryTree.leaf <|
        match o with
        | .inl i => if hi : i.val < l₁ then Sum.inl ⟨i.val, hi⟩ else fallback
        | .inr ⟨f, hinj⟩ =>
          let S : Finset (Fin t₂) := Finset.univ.filter fun a ↦ (f a).val < l₁
          if hS : t₁ ≤ S.card then
            let T := (Finset.exists_subset_card_eq hS).choose
            have hTcard : T.card = t₁ := (Finset.exists_subset_card_eq hS).choose_spec.2
            have hTsub : T ⊆ S := (Finset.exists_subset_card_eq hS).choose_spec.1
            let e : Fin t₁ ≃ T :=
              Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hTcard])
            Sum.inr ⟨fun a ↦ ⟨(f (e a).val).val, (Finset.mem_filter.mp (hTsub (e a).property)).2⟩,
              fun a b hab ↦ by
                have hval : (f (e a).val).val = (f (e b).val).val :=
                  congrArg (Fin.val (n := (t₁ - 1) * N + 1)) hab
                exact e.injective (Subtype.ext (hinj (Fin.ext hval)))⟩
          else fallback }

theorem tPigeonPadPR_depth_le {N M t₁ t₂ : ℕ} (hNM : N ≤ M) (ht1 : 2 ≤ t₁) (ht12 : t₁ ≤ t₂) :
    (tPigeonPadPR hNM ht1 ht12).depth ≤ 1 := by
  rw [PseudoReduction.depth_le_iff]
  refine ⟨fun i ↦ ?_, fun _ ↦ by simp [tPigeonPadPR]⟩
  dsimp only [tPigeonPadPR]
  split_ifs
  · exact QueryTree.depth_queryCoord_le _ _
  · simp

theorem tPigeonPadPR_succeedsOn {N M t₁ t₂ : ℕ} (hNM : N ≤ M) (ht1 : 2 ≤ t₁) (ht12 : t₁ ≤ t₂)
    (x : (tPigeonInst N t₁).Input) :
    (tPigeonPadPR hNM ht1 ht12).SucceedsOn x := by
  classical
  let l₁ := (t₁ - 1) * N + 1
  let mapSym : Option (Fin N) → Option (Fin M) := Option.map fun h ↦ ⟨h.val, by omega⟩
  have hmapSym_inj : Function.Injective mapSym :=
    Option.map_injective fun h₁ h₂ h ↦ Fin.ext (congrArg (Fin.val (n := M)) h)
  have hev : ∀ i : Fin ((t₂ - 1) * M + 1),
      (tPigeonPadPR hNM ht1 ht12).evalF x i =
        if hi : i.val < l₁ then mapSym (x ⟨i.val, hi⟩)
        else some (padDummyHole hNM (by omega) ht12 i hi) := fun i ↦ by
    rw [PseudoReduction.evalF_apply]
    dsimp only [tPigeonPadPR]
    split_ifs <;> simp [mapSym]
  intro o ho
  cases o with
  | inl i =>
    change (tPigeonPadPR hNM ht1 ht12).evalF x i = none at ho
    rw [hev i] at ho
    by_cases hi : i.val < l₁
    · simp only [hi, ↓reduceDIte] at ho
      have hxnone : x ⟨i.val, hi⟩ = none := by
        cases hval : x ⟨i.val, hi⟩
        · rfl
        · simp [mapSym, hval] at ho
      rw [PseudoReduction.evalG_apply]
      dsimp only [tPigeonPadPR]
      rw [QueryTree.eval_leaf]
      have hi' : i.val < (t₁ - 1) * N + 1 := hi
      simp only [hi', ↓reduceDIte]
      exact hxnone
    · simp [hi] at ho
  | inr p =>
    rcases p with ⟨f, hinj⟩
    change ∀ a b : Fin t₂,
      (tPigeonPadPR hNM ht1 ht12).evalF x (f a) = (tPigeonPadPR hNM ht1 ht12).evalF x (f b) at ho
    let S : Finset (Fin t₂) := Finset.univ.filter fun a ↦ (f a).val < l₁
    have hS : t₁ ≤ S.card := by
      have ht2pos : 0 < t₂ := by omega
      cases hv : (tPigeonPadPR hNM ht1 ht12).evalF x (f ⟨0, ht2pos⟩) with
      | none =>
        have hSeq : S = Finset.univ := by
          ext a
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have ha := (ho a ⟨0, ht2pos⟩).trans hv
          rw [hev (f a)] at ha
          by_contra hnot
          simp [hnot] at ha
        rw [hSeq, Finset.card_univ, Fintype.card_fin]
        exact ht12
      | some h =>
        let D : Finset (Fin t₂) := Finset.univ.filter fun a ↦ ¬ (f a).val < l₁
        have hSD : S.card + D.card = t₂ := by
          have := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin t₂))) (p := fun a ↦ (f a).val < l₁)
          simpa [S, D, Fintype.card_fin] using this
        have hD_le : D.card ≤
            (Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
              ∃ hi : ¬ i.val < l₁, padDummyHole hNM (by omega) ht12 i hi = h).card := by
          have hsub : D.image f ⊆ Finset.univ.filter fun i : Fin ((t₂ - 1) * M + 1) ↦
              ∃ hi : ¬ i.val < l₁, padDummyHole hNM (by omega) ht12 i hi = h := by
            intro i hi_mem
            obtain ⟨a, haD, rfl⟩ := Finset.mem_image.mp hi_mem
            have hnot : ¬ (f a).val < l₁ := (Finset.mem_filter.mp haD).2
            have ha := (ho a ⟨0, ht2pos⟩).trans hv
            rw [hev (f a)] at ha
            simp only [hnot, ↓reduceDIte] at ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, Option.some.inj ha⟩
          calc
            D.card = (D.image f).card := (Finset.card_image_of_injective D hinj).symm
            _ ≤ _ := Finset.card_le_card hsub
        by_cases hh : h.val < N
        · have hle := hD_le.trans (card_padDummyHole_lt hNM (by omega) ht12 h hh)
          omega
        · exfalso
          have hle := hD_le.trans (card_padDummyHole_ge hNM (by omega) ht12 h (by omega))
          have hS0 : S.card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro a haS
            have hlt : (f a).val < l₁ := (Finset.mem_filter.mp haS).2
            have ha := (ho a ⟨0, ht2pos⟩).trans hv
            rw [hev (f a)] at ha
            simp only [hlt, ↓reduceDIte] at ha
            cases hval : x ⟨(f a).val, hlt⟩ with
            | none => simp [mapSym, hval] at ha
            | some h0 =>
              simp only [mapSym, hval, Option.map_some, Option.some.injEq] at ha
              have := congrArg Fin.val ha
              dsimp only at this
              omega
          omega
    rw [PseudoReduction.evalG_apply]
    dsimp only [tPigeonPadPR]
    rw [QueryTree.eval_leaf]
    simp only [show (Finset.univ.filter fun a : Fin t₂ ↦ (f a).val < (t₁ - 1) * N + 1) = S from rfl,
      hS, ↓reduceDIte]
    intro a b
    let T := (Finset.exists_subset_card_eq hS).choose
    have hTsub : T ⊆ S := (Finset.exists_subset_card_eq hS).choose_spec.1
    have hTcard : T.card = t₁ := (Finset.exists_subset_card_eq hS).choose_spec.2
    let e : Fin t₁ ≃ T :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hTcard])
    have ha_lt : (f (e a).val).val < l₁ := (Finset.mem_filter.mp (hTsub (e a).property)).2
    have hb_lt : (f (e b).val).val < l₁ := (Finset.mem_filter.mp (hTsub (e b).property)).2
    have hab := ho (e a).val (e b).val
    rw [hev (f (e a).val), hev (f (e b).val)] at hab
    simp only [ha_lt, hb_lt, ↓reduceDIte] at hab
    exact hmapSym_inj hab

/-- Unconditional depth-1 reducibility `t₁-Pigeon ≤ t₂-Pigeon` whenever `N ≤ M N`, `2 ≤ t₁ N ≤
t₂ (M N)`, and `log₂ (M N)` is polylogarithmic (`arxiv_1.tex:620`). -/
theorem tPigeon_reducible_of_le {t₁ t₂ M : ℕ → ℕ}
    (ht1 : ∀ N, 2 ≤ t₁ N) (hNM : ∀ N, N ≤ M N) (ht12 : ∀ N, t₁ N ≤ t₂ (M N))
    (hlog : IsPolyLog (fun N ↦ Nat.log 2 (M N))) :
    Reducible (tPigeonProblem t₁) (tPigeonProblem t₂) := by
  refine ⟨M, fun N ↦ max 1 (Nat.log 2 (M N)), (isPolyLog_const 1).max hlog, fun N ↦ ?_⟩
  refine ⟨tPigeonPadPR (hNM N) (ht1 N) (ht12 N), fun _ _ ↦ Set.mem_univ _,
    fun x _ ↦ tPigeonPadPR_succeedsOn (hNM N) (ht1 N) (ht12 N) x, ?_⟩
  rw [PseudoReduction.complexity_le_iff]
  exact ⟨(tPigeonPadPR_depth_le (hNM N) (ht1 N) (ht12 N)).trans (le_max_left _ _), le_max_right _ _⟩

/-! ### Fibers, Hard Inputs `X_{N, t}`, Partial Assignment Families, and Symmetry -/

/-- Pigeons assigned to hole `h : Fin N` by a partial assignment `ρ` for `tPigeonInst N t`. -/
def tPigeonFiber {N t : ℕ} (ρ : (tPigeonInst N t).PA) (h : Fin N) :
    Finset (Fin ((t - 1) * N + 1)) :=
  Finset.univ.filter fun i ↦ ρ i = some (some h)

/-- Pigeons assigned to hole `h : Fin N` by an input `x` for `tPigeonInst N t`. -/
def tPigeonFiberInput {N t : ℕ} (x : (tPigeonInst N t).Input) (h : Fin N) :
    Finset (Fin ((t - 1) * N + 1)) :=
  Finset.univ.filter fun i ↦ x i = some h

/-- Set of holes used by at least one pigeon in a partial assignment `ρ`. -/
def tPigeonUsedHoles {N t : ℕ} (ρ : (tPigeonInst N t).PA) : Finset (Fin N) :=
  Finset.univ.filter fun h ↦ ∃ i : Fin ((t - 1) * N + 1), ρ i = some (some h)

/-- A partial assignment `ρ` for `tPigeonInst N t` is valid (non-witnessing) iff no pigeon maps to
`⊥ = none` and every hole receives at most `t - 1` pigeons. -/
@[expose] def IsTPigeonValid (N t : ℕ) (ρ : (tPigeonInst N t).PA) : Prop :=
  (∀ i : Fin ((t - 1) * N + 1), ρ i ≠ some none) ∧
  (∀ h : Fin N, (tPigeonFiber ρ h).card ≤ t - 1)

/-- A partial assignment `ρ` has full groups (`arxiv_1.tex:622`) if no pigeon maps to `⊥` and every
hole receives either `0` or `t - 1` pigeons. -/
@[expose] def IsTPigeonFullGroup (N t : ℕ) (ρ : (tPigeonInst N t).PA) : Prop :=
  (∀ i : Fin ((t - 1) * N + 1), ρ i ≠ some none) ∧
  (∀ h : Fin N, (tPigeonFiber ρ h).card = 0 ∨ (tPigeonFiber ρ h).card = t - 1)

/-- Hard input subset `X_{N, t}` (`arxiv_1.tex:622`): exactly one pigeon maps to `⊥ = none`, and
every hole `h : Fin N` receives exactly `t - 1` pigeons. -/
@[expose] def tPigeonHard (N t : ℕ) : Set (tPigeonInst N t).Input :=
  { x | (∃! i : Fin ((t - 1) * N + 1), x i = none) ∧
        ∀ h : Fin N, (tPigeonFiberInput x h).card = t - 1 }

/-- Family of full-group partial assignments with `m` filled holes (`arxiv_1.tex:622`). -/
noncomputable def tPigeonP (N t m : ℕ) : Finset (tPigeonInst N t).PA :=
  cfilter Finset.univ fun ρ ↦ IsTPigeonFullGroup N t ρ ∧ (tPigeonUsedHoles ρ).card = m

@[simp] theorem mem_tPigeonP_iff {N t m : ℕ} {ρ : (tPigeonInst N t).PA} :
    ρ ∈ tPigeonP N t m ↔ IsTPigeonFullGroup N t ρ ∧ (tPigeonUsedHoles ρ).card = m := by
  simp [tPigeonP]

theorem mem_tPigeonFiber_iff {N t : ℕ} {ρ : (tPigeonInst N t).PA} {h : Fin N}
    {i : Fin ((t - 1) * N + 1)} :
    i ∈ tPigeonFiber ρ h ↔ ρ i = some (some h) := by
  simp [tPigeonFiber]

theorem mem_tPigeonFiberInput_iff {N t : ℕ} {x : (tPigeonInst N t).Input} {h : Fin N}
    {i : Fin ((t - 1) * N + 1)} :
    i ∈ tPigeonFiberInput x h ↔ x i = some h := by
  simp [tPigeonFiberInput]

theorem mem_tPigeonUsedHoles_iff {N t : ℕ} {ρ : (tPigeonInst N t).PA} {h : Fin N} :
    h ∈ tPigeonUsedHoles ρ ↔ ∃ i, ρ i = some (some h) := by
  simp [tPigeonUsedHoles]

theorem tPigeonFiber_nonempty_iff {N t : ℕ} {ρ : (tPigeonInst N t).PA} {h : Fin N} :
    (tPigeonFiber ρ h).Nonempty ↔ h ∈ tPigeonUsedHoles ρ := by
  simp [Finset.Nonempty, mem_tPigeonFiber_iff, mem_tPigeonUsedHoles_iff]

theorem tPigeon_support_eq_biUnion_fiber {N t : ℕ} {ρ : (tPigeonInst N t).PA}
    (hnone : ∀ i, ρ i ≠ some none) :
    ρ.support = Finset.univ.biUnion (tPigeonFiber ρ) := by
  ext i
  simp only [PartialAssignment.mem_support_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_tPigeonFiber_iff]
  cases hρi : ρ i with
  | none => simp
  | some a =>
    cases a with
    | none => exact False.elim (hnone i hρi)
    | some h => simp

theorem tPigeon_size_eq_sum_fiber {N t : ℕ} {ρ : (tPigeonInst N t).PA}
    (hnone : ∀ i, ρ i ≠ some none) :
    ρ.size = ∑ h : Fin N, (tPigeonFiber ρ h).card := by
  rw [PartialAssignment.size_eq_card_support, tPigeon_support_eq_biUnion_fiber hnone,
    Finset.card_biUnion]
  intro h₁ _ h₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_tPigeonFiber_iff] at h1 h2
  exact hne (Option.some.inj (Option.some.inj (h1.symm.trans h2)))

theorem tPigeon_usedHoles_card_le_size {N t : ℕ} {ρ : (tPigeonInst N t).PA}
    (hnone : ∀ i, ρ i ≠ some none) :
    (tPigeonUsedHoles ρ).card ≤ ρ.size := by
  rw [tPigeon_size_eq_sum_fiber hnone]
  calc
    (tPigeonUsedHoles ρ).card = ∑ _h ∈ tPigeonUsedHoles ρ, 1 := by simp
    _ ≤ ∑ h ∈ tPigeonUsedHoles ρ, (tPigeonFiber ρ h).card := by
      refine Finset.sum_le_sum fun h hh ↦ Finset.card_pos.mpr (tPigeonFiber_nonempty_iff.mpr hh)
    _ ≤ ∑ h : Fin N, (tPigeonFiber ρ h).card :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

theorem tPigeonFullGroup_fiber_card {N t : ℕ} {ρ : (tPigeonInst N t).PA}
    (hρ : IsTPigeonFullGroup N t ρ) {h : Fin N} (hh : h ∈ tPigeonUsedHoles ρ) :
    (tPigeonFiber ρ h).card = t - 1 := by
  rcases hρ.2 h with h0 | ht
  · exfalso
    have hpos := Finset.card_pos.mpr (tPigeonFiber_nonempty_iff.mpr hh)
    omega
  · exact ht

theorem tPigeonFullGroup_size {N t : ℕ} {ρ : (tPigeonInst N t).PA}
    (hρ : IsTPigeonFullGroup N t ρ) :
    ρ.size = (t - 1) * (tPigeonUsedHoles ρ).card := by
  rw [tPigeon_size_eq_sum_fiber hρ.1]
  have hsum :
      ∑ h : Fin N, (tPigeonFiber ρ h).card =
      ∑ h ∈ tPigeonUsedHoles ρ, (tPigeonFiber ρ h).card := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun h _ hnot ↦ ?_
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact hnot (mem_tPigeonUsedHoles_iff.mpr ⟨i, mem_tPigeonFiber_iff.mp hi⟩)
  rw [hsum, Finset.sum_congr rfl fun h hh ↦ tPigeonFullGroup_fiber_card hρ hh, Finset.sum_const,
    smul_eq_mul, mul_comm]

theorem IsTPigeonFullGroup.isValid {N t : ℕ} {ρ : (tPigeonInst N t).PA}
    (hρ : IsTPigeonFullGroup N t ρ) : IsTPigeonValid N t ρ :=
  ⟨hρ.1, fun h ↦ by rcases hρ.2 h with h0 | ht <;> omega⟩

/-- Every valid partial assignment `ρ` for `tPigeonInst N t` extends to some hard input
`x ∈ tPigeonHard N t` (`arxiv_1.tex:622`). -/
theorem tPigeon_exists_hard_extends {N t : ℕ} {ρ : (tPigeonInst N t).PA}
    (hρ : IsTPigeonValid N t ρ) :
    ∃ x ∈ tPigeonHard N t, PartialAssignment.Extends x ρ := by
  classical
  let Slots := Option (Σ h : Fin N, Fin ((t - 1) - (tPigeonFiber ρ h).card))
  have hcard_slots : Fintype.card Slots = (t - 1) * N + 1 - ρ.size := by
    simp only [Slots, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
    have hsum :
        ∑ h : Fin N, ((t - 1) - (tPigeonFiber ρ h).card) +
        ∑ h : Fin N, (tPigeonFiber ρ h).card = (t - 1) * N := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ h : Fin N, (((t - 1) - (tPigeonFiber ρ h).card) + (tPigeonFiber ρ h).card)
            = ∑ _h : Fin N, (t - 1) :=
              Finset.sum_congr rfl fun h _ ↦ Nat.sub_add_cancel (hρ.2 h)
        _ = N * (t - 1) := by simp [Fintype.card_fin]
        _ = (t - 1) * N := mul_comm _ _
    rw [tPigeon_size_eq_sum_fiber hρ.1]
    omega
  have hcard_free :
      Fintype.card { i : Fin ((t - 1) * N + 1) // i ∉ ρ.support } = Fintype.card Slots := by
    have hc : (Finset.univ \ ρ.support).card = (t - 1) * N + 1 - ρ.size := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        PartialAssignment.size_eq_card_support]
    rw [hcard_slots, ← hc, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)
  let e : { i : Fin ((t - 1) * N + 1) // i ∉ ρ.support } ≃ Slots :=
    Fintype.equivOfCardEq hcard_free
  let x : (tPigeonInst N t).Input := fun i ↦
    if hi : i ∈ ρ.support then
      (ρ i).get (PartialAssignment.mem_support_iff.mp hi)
    else
      match e ⟨i, hi⟩ with
      | none => none
      | some ⟨h, _⟩ => some h
  have hext : PartialAssignment.Extends x ρ := by
    rw [PartialAssignment.extends_iff]
    intro i a hρi
    have hi : i ∈ ρ.support := PartialAssignment.mem_support_iff.mpr (by simp [hρi])
    simp only [x, hi, ↓reduceDIte, hρi, Option.get_some]
  refine ⟨x, ⟨?_, ?_⟩, hext⟩
  · let i₀ := e.symm none
    refine ⟨i₀.val, ?_, fun j hj ↦ ?_⟩
    · simp only [x, i₀.property, ↓reduceDIte]
      have heq : e ⟨i₀.val, i₀.property⟩ = none := e.apply_symm_apply none
      rw [heq]
    · by_cases hjS : j ∈ ρ.support
      · exfalso
        simp only [x, hjS, ↓reduceDIte] at hj
        exact hρ.1 j (by rw [← hj, Option.some_get])
      · simp only [x, hjS, ↓reduceDIte] at hj
        cases he : e ⟨j, hjS⟩ with
        | none =>
          have hsub : (⟨j, hjS⟩ : { i // i ∉ ρ.support }) = i₀ :=
            e.injective (he.trans (e.apply_symm_apply none).symm)
          exact congrArg Subtype.val hsub
        | some s => simp [he] at hj
  · intro h
    let extra : Finset (Fin ((t - 1) * N + 1)) :=
      (Finset.univ : Finset (Fin ((t - 1) - (tPigeonFiber ρ h).card))).image
        fun k ↦ (e.symm (some ⟨h, k⟩)).val
    have hdisj : Disjoint (tPigeonFiber ρ h) extra := by
      rw [Finset.disjoint_left]
      intro i hi hex
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hex
      have hiS : (e.symm (some ⟨h, k⟩)).val ∈ ρ.support :=
        PartialAssignment.mem_support_iff.mpr (by rw [mem_tPigeonFiber_iff.mp hi]; simp)
      exact (e.symm (some ⟨h, k⟩)).property hiS
    have hEq : tPigeonFiberInput x h = tPigeonFiber ρ h ∪ extra := by
      ext i
      simp only [mem_tPigeonFiberInput_iff, Finset.mem_union, mem_tPigeonFiber_iff, extra,
        Finset.mem_image, Finset.mem_univ, true_and]
      by_cases hiS : i ∈ ρ.support
      · have hnotex : ¬ ∃ k, (e.symm (some ⟨h, k⟩)).val = i := by
          rintro ⟨k, rfl⟩
          exact (e.symm (some ⟨h, k⟩)).property hiS
        simp only [hnotex, or_false, x, hiS, ↓reduceDIte]
        constructor
        · intro hget
          rw [← Option.some_get (PartialAssignment.mem_support_iff.mp hiS), hget]
        · intro hEq'
          exact Option.some.inj (by rw [Option.some_get, hEq'])
      · have hnotf : ρ i ≠ some (some h) := fun h1 ↦
          hiS (PartialAssignment.mem_support_iff.mpr (by simp [h1]))
        simp only [hnotf, false_or, x, hiS, ↓reduceDIte]
        constructor
        · intro hx
          cases he : e ⟨i, hiS⟩ with
          | none => simp [he] at hx
          | some s =>
            rcases s with ⟨h', k⟩
            simp only [he, Option.some.injEq] at hx
            subst hx
            refine ⟨k, ?_⟩
            have hsub : e.symm (some ⟨h', k⟩) = ⟨i, hiS⟩ := by
              rw [← he, Equiv.symm_apply_apply]
            exact congrArg Subtype.val hsub
        · rintro ⟨k, rfl⟩
          have heq : e ⟨(e.symm (some ⟨h, k⟩)).val, (e.symm (some ⟨h, k⟩)).property⟩ =
              some ⟨h, k⟩ := e.apply_symm_apply _
          rw [heq]
    have hcard_extra : extra.card = (t - 1) - (tPigeonFiber ρ h).card := by
      rw [Finset.card_image_of_injective]
      · simp [Fintype.card_fin]
      · intro k₁ k₂ hEq'
        have h1 := e.symm.injective (Subtype.ext hEq')
        have h2 := Option.some.inj h1
        exact eq_of_heq (Sigma.ext_iff.mp h2).2
    rw [hEq, Finset.card_union_of_disjoint hdisj, hcard_extra]
    exact Nat.add_sub_of_le (hρ.2 h)

/-- Non-witnessing characterization for `tPigeonInst N t` (`1 ≤ N`, `2 ≤ t`): a partial assignment
`ρ` is non-witnessing iff `IsTPigeonValid N t ρ`. -/
theorem tPigeon_not_isWitnessing_iff {N t : ℕ} (hN : 1 ≤ N) (ht : 2 ≤ t)
    (ρ : (tPigeonInst N t).PA) :
    ¬ (tPigeonInst N t).IsWitnessing ρ ↔ IsTPigeonValid N t ρ := by
  classical
  constructor
  · intro hnw
    refine ⟨fun i hnone ↦ hnw ⟨Sum.inl i, fun x hx ↦
        PartialAssignment.extends_iff.mp hx i none hnone⟩, fun h ↦ ?_⟩
    by_contra hgt
    have hle : t ≤ (tPigeonFiber ρ h).card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
    let e : Fin t ≃ S :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hScard])
    apply hnw
    refine ⟨Sum.inr ⟨fun a ↦ (e a).val, Subtype.val_injective.comp e.injective⟩,
      fun x hx a b ↦ ?_⟩
    have ha := PartialAssignment.extends_iff.mp hx (e a).val (some h)
      (mem_tPigeonFiber_iff.mp (hSsub (e a).property))
    have hb := PartialAssignment.extends_iff.mp hx (e b).val (some h)
      (mem_tPigeonFiber_iff.mp (hSsub (e b).property))
    exact ha.trans hb.symm
  · rintro hρ ⟨o, ho⟩
    cases o with
    | inl i =>
      let h₀ : Fin N := ⟨0, by omega⟩
      let x : (tPigeonInst N t).Input := fun j ↦ (ρ j).getD (some h₀)
      have hext : PartialAssignment.Extends x ρ :=
        PartialAssignment.extends_iff.mpr fun j a hj ↦ by simp [x, hj]
      have hrel : x i = none := ho x hext
      cases hρi : ρ i with
      | none => simp [x, hρi] at hrel
      | some a =>
        simp only [x, hρi, Option.getD_some] at hrel
        exact hρ.1 i (hrel ▸ hρi)
    | inr p =>
      rcases p with ⟨f, hinj⟩
      obtain ⟨x, hxHard, hext⟩ := tPigeon_exists_hard_extends hρ
      have hrel : ∀ a b : Fin t, x (f a) = x (f b) := ho x hext
      have htpos : 0 < t := by omega
      cases hv : x (f ⟨0, htpos⟩) with
      | none =>
        have h1 : x (f ⟨1, by omega⟩) = none := (hrel ⟨1, by omega⟩ ⟨0, htpos⟩).trans hv
        obtain ⟨i₀, _, huniq⟩ := hxHard.1
        have hEq0 : f ⟨0, htpos⟩ = i₀ := huniq _ hv
        have hEq1 : f ⟨1, by omega⟩ = i₀ := huniq _ h1
        have := congrArg Fin.val (hinj (hEq0.trans hEq1.symm))
        dsimp only at this
        omega
      | some h =>
        have hsub : (Finset.univ : Finset (Fin t)).image f ⊆ tPigeonFiberInput x h := by
          intro i hi
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
          exact mem_tPigeonFiberInput_iff.mpr ((hrel a ⟨0, htpos⟩).trans hv)
        have hcard : t ≤ (tPigeonFiberInput x h).card := by
          calc
            t = (Finset.univ : Finset (Fin t)).card := by simp [Fintype.card_fin]
            _ = ((Finset.univ : Finset (Fin t)).image f).card :=
              (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (tPigeonFiberInput x h).card := Finset.card_le_card hsub
        have := hxHard.2 h
        omega

/-- Refine any valid partial assignment `ρ` extending to `x ∈ tPigeonHard N t` with at most `m`
used holes (`m ≤ N`) into a full-group `τ ∈ tPigeonP N t m` with `ρ ⊑ τ ⊑ x`. -/
theorem tPigeon_exists_refine {N t m : ℕ} {ρ : (tPigeonInst N t).PA} {x : (tPigeonInst N t).Input}
    (ht : 2 ≤ t) (hx : x ∈ tPigeonHard N t) (hρ : IsTPigeonValid N t ρ)
    (hm_lo : (tPigeonUsedHoles ρ).card ≤ m) (hm_hi : m ≤ N)
    (hext : PartialAssignment.Extends x ρ) :
    ∃ τ ∈ tPigeonP N t m, PartialAssignment.ExtendsPA τ ρ ∧ PartialAssignment.Extends x τ := by
  classical
  obtain ⟨H, hρH, _, hHcard⟩ :=
    exists_subset_between_card_eq (B := (Finset.univ : Finset (Fin N))) (Finset.subset_univ _)
      hm_lo (by simpa [Fintype.card_fin] using hm_hi)
  let τ : (tPigeonInst N t).PA := fun i ↦
    match x i with
    | none => none
    | some h => if h ∈ H then some (some h) else none
  have hτ_fiber : ∀ h : Fin N,
      tPigeonFiber τ h = if h ∈ H then tPigeonFiberInput x h else ∅ := fun h ↦ by
    ext i
    by_cases hh : h ∈ H
    · simp only [hh, ↓reduceIte, mem_tPigeonFiber_iff, mem_tPigeonFiberInput_iff, τ]
      cases hxi : x i with
      | none => simp
      | some h' =>
        by_cases hh' : h' ∈ H
        · simp [hh']
        · simp only [hh', ↓reduceIte, reduceCtorEq, false_iff]
          intro hEq
          exact hh' (Option.some.inj hEq ▸ hh)
    · simp only [hh, ↓reduceIte, Finset.notMem_empty, iff_false, mem_tPigeonFiber_iff, τ]
      cases hxi : x i with
      | none => simp
      | some h' =>
        by_cases hh' : h' ∈ H
        · simp only [hh', ↓reduceIte, Option.some.injEq]
          rintro rfl
          exact hh hh'
        · simp [hh']
  have hτ_full : IsTPigeonFullGroup N t τ := by
    refine ⟨fun i hnone ↦ ?_, fun h ↦ ?_⟩
    · simp only [τ] at hnone
      cases hxi : x i with
      | none => simp [hxi] at hnone
      | some h' => by_cases hh' : h' ∈ H <;> simp [hxi, hh'] at hnone
    · rw [hτ_fiber h]
      by_cases hh : h ∈ H
      · right; simp [hh, hx.2 h]
      · left; simp [hh]
  have hτ_used : tPigeonUsedHoles τ = H := by
    ext h
    rw [← tPigeonFiber_nonempty_iff, hτ_fiber h]
    by_cases hh : h ∈ H
    · simp only [hh, ↓reduceIte, iff_true]
      exact Finset.card_pos.mp (by rw [hx.2 h]; omega)
    · simp [hh]
  refine ⟨τ, mem_tPigeonP_iff.mpr ⟨hτ_full, by rw [hτ_used, hHcard]⟩, ?_, ?_⟩
  · rw [PartialAssignment.extendsPA_iff]
    intro i a hρi
    have hxa : x i = a := PartialAssignment.extends_iff.mp hext i a hρi
    cases a with
    | none => exact False.elim (hρ.1 i hρi)
    | some h =>
      have hhH : h ∈ H := hρH (mem_tPigeonUsedHoles_iff.mpr ⟨i, hρi⟩)
      simp [τ, hxa, hhH]
  · rw [PartialAssignment.extends_iff]
    intro i a hτi
    simp only [τ] at hτi
    cases hxi : x i with
    | none => simp [hxi] at hτi
    | some h =>
      by_cases hh : h ∈ H
      · simp only [hxi, hh, ↓reduceIte, Option.some.injEq] at hτi
        exact hτi
      · simp [hxi, hh] at hτi


end Papers.arxiv_2606_04697
