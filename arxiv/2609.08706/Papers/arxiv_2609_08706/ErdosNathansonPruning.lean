module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08706.PruningHelpers

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős–Nathanson Pruning Lemma (Lemma 1)

Formalizes Lemma 1 (`\label{lem1}`, Erdős–Nathanson 1988, Theorem 1) in Shi-Qiang Chen and
Quan-Hui Yang, *On a problem of Erdős and Nathanson related to minimal asymptotic bases of order
$h$* (`arXiv:2609.08706`), under standard Lean axioms, building on the lacunary counting bounds,
$\Omega(w)$ estimates, and essentiality criteria in `PruningHelpers`.

## Main declarations

* `Papers.arxiv_2609_08706.erdos_nathanson_pruning`

## Source correspondence

Corresponds to Section 2, Lemma 1 (`\label{lem1}`, `lines 122–169`) of
`Chenyang20260908.tex` (`arXiv:2609.08706`).

## Formalization Notes

In `Chenyang20260908.tex` (`\label{lem1}`, `line 149`), condition (4)(a) quantifies existentially
over `c ∈ C` rather than requiring infinitely many distinct `c ∈ C` (i.e., `c ∉ E` for every
finite `E ⊆ C`), as needed when earlier pruning steps have already removed finitely many
elements of `C` (and satisfied directly in the proof of Theorem 1 via `c > 2 b_t - b_u → ∞`).
`erdos_nathanson_pruning` makes this cofinality condition explicit via `hcond4_cofinal`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2609_08706

/-! ### 1. Inductive Pruning Construction and Main Theorem -/

section PruningConstruction

private structure PruningState (h : ℕ) (B C : Set ℕ) where
  E : Finset ℕ
  Δ : Finset ℕ
  F : Finset ℕ
  w : ℕ
  N : ℕ
  hEC : (E : Set ℕ) ⊆ C
  hΔC : (Δ : Set ℕ) ⊆ C
  hFC : (F : Set ℕ) ⊆ C
  hEF : Disjoint E F
  hFN : (F : Set ℕ) ⊆ Set.Iic N
  hwN : w < N
  hrep : ∀ n ≥ N, E.card + 2 ≤ disjointRepCount h B C n

private lemma exists_rep_avoiding {h : ℕ} {B C : Set ℕ} {b : ℕ → ℕ}
    (hb : StrictMono b) (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1))
    (hB : Set.range b = B) {E Δ : Finset ℕ} {w n : ℕ}
    (hΔΩ : (Δ : Set ℕ) ⊆ omegaSet h B C w)
    (hnw : n ≠ w) (hrep : E.card + 2 ≤ disjointRepCount h B C n) :
    ∃ c ∈ C \ ((E ∪ Δ : Finset ℕ) : Set ℕ), c ≤ n ∧ n - c ∈ (h - 1) • B := by
  classical
  obtain ⟨ℱ, hℱ, hℱcard⟩ := exists_isDisjointRepFamily_card_eq h B C n
  let ℱE := ℱ.filter (fun p ↦ p.2 ∈ E)
  let ℱΩ := ℱ.filter (fun p ↦ p.2 ∈ omegaSet h B C w)
  let ℱbad := ℱ.filter (fun p ↦ p.2 ∈ E ∪ Δ)
  have hsub_bad : ℱbad ⊆ ℱE ∪ ℱΩ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases Finset.mem_union.mp hp.2 with hpE | hpΔ
    · exact Or.inl ⟨hp.1, hpE⟩
    · exact Or.inr ⟨hp.1, hΔΩ (Finset.mem_coe.mpr hpΔ)⟩
  have hℱE_le : ℱE.card ≤ E.card := by
    have hinj : Set.InjOn (fun p : Finset ℕ × ℕ ↦ p.2) (ℱE : Set (Finset ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      by_contra hne
      have hdisj := hℱ.2 hp₁.1 hp₂.1 hne
      have h2eq : p₁.2 = p₂.2 := heq
      have hmem2 : p₁.2 ∈ insert p₂.2 p₂.1 := h2eq ▸ Finset.mem_insert_self p₂.2 p₂.1
      exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self p₁.2 p₁.1) hmem2
    have himg : ℱE.image Prod.snd ⊆ E := by
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      exact (Finset.mem_filter.mp hp).2
    calc ℱE.card = (ℱE.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ E.card := Finset.card_le_card himg
  have hℱΩ_le : ℱΩ.card ≤ 1 := atMostOne_omegaSet_of_ne hb hlac hB hnw hℱ
  have hbad_lt : ℱbad.card < ℱ.card := by
    have h1 : ℱbad.card ≤ (ℱE ∪ ℱΩ).card := Finset.card_le_card hsub_bad
    have h2 : (ℱE ∪ ℱΩ).card ≤ ℱE.card + ℱΩ.card := Finset.card_union_le ℱE ℱΩ
    have hℱcard_ge : E.card + 2 ≤ ℱ.card := hℱcard ▸ hrep
    omega
  have hdiff_ne : (ℱ \ ℱbad).Nonempty := Finset.card_pos.mp (by
    have hdiff_card : (ℱ \ ℱbad).card = ℱ.card - ℱbad.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    omega)
  obtain ⟨p, hp⟩ := hdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_filter] at hp
  obtain ⟨hpB, hpcard, hpC, hpsum⟩ := hℱ.1 p hp.1
  have hp_not_ED : p.2 ∉ E ∪ Δ := fun hmem ↦ hp.2 ⟨hp.1, hmem⟩
  refine ⟨p.2, ⟨hpC, ?_⟩, by omega, ?_⟩
  · simpa [Finset.coe_union] using hp_not_ED
  · have hsub_eq : n - p.2 = ∑ x ∈ p.1, x := by omega
    rw [hsub_eq]
    refine Set.mem_nsmul_iff_fin.mpr ⟨fun i ↦ p.1.orderEmbOfFin hpcard i, fun i ↦ ?_, ?_⟩
    · exact hpB (Finset.orderEmbOfFin_mem p.1 hpcard i)
    · refine Finset.sum_bij (fun (i : Fin (h - 1)) _ ↦ p.1.orderEmbOfFin hpcard i)
        (fun i _ ↦ Finset.orderEmbOfFin_mem p.1 hpcard i)
        (fun i _ j _ hij ↦ (p.1.orderEmbOfFin hpcard).injective hij)
        (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      have hmem : x ∈ Set.range (p.1.orderEmbOfFin hpcard) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, Finset.mem_univ i, rfl⟩

private lemma mem_nsmul_of_sub_mem {h : ℕ} {B F : Set ℕ} {n c : ℕ}
    (hh : 1 ≤ h) (hcF : c ∈ F) (hcn : c ≤ n) (hsub : n - c ∈ (h - 1) • B) :
    n ∈ h • (B ∪ F) := by
  obtain ⟨a, haB, hasum⟩ := Set.mem_nsmul_iff_fin.mp hsub
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0) with ⟨k, rfl⟩
  let a' : Fin k → ℕ := fun j ↦ a ⟨j.1, by omega⟩
  have ha'sum : ∑ j : Fin k, a' j = ∑ i : Fin ((k + 1) - 1), a i := by
    refine Finset.sum_bij (fun (j : Fin k) _ ↦ ⟨j.1, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ hj ↦ Fin.ext (Fin.mk.inj hj))
      (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  refine Set.mem_nsmul_iff_fin.mpr ⟨Fin.snoc a' c, fun i ↦ ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Fin.snoc_last] using Or.inr hcF
    · simpa [Fin.snoc_castSucc] using Or.inl (haB _)
  · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [ha'sum, hasum]
    omega

private abbrev mkNextPruningState {h : ℕ} {B C : Set ℕ} (s : PruningState h B C)
    (Δ : Finset ℕ) (hΔC : (Δ : Set ℕ) ⊆ C) (hΔ_gt_N : ∀ c' ∈ Δ, s.N < c')
    (F_extra : Finset ℕ) (hF_extra_C : (F_extra : Set ℕ) ⊆ C)
    (hE'_F_extra : Disjoint (s.E ∪ Δ) F_extra)
    (w' N' : ℕ) (hNN' : s.N < N') (hw'N' : w' < N')
    (hF_extra_N' : (F_extra : Set ℕ) ⊆ Set.Iic N')
    (hrep' : ∀ n ≥ N', (s.E ∪ Δ).card + 2 ≤ disjointRepCount h B C n) :
    PruningState h B C :=
  ⟨s.E ∪ Δ, Δ, s.F ∪ F_extra, w', N',
    by simpa [Finset.coe_union] using Set.union_subset s.hEC hΔC,
    hΔC,
    by simpa [Finset.coe_union] using Set.union_subset s.hFC hF_extra_C,
    by
      rw [Finset.disjoint_left] at hE'_F_extra ⊢
      intro x hxE' hxF'
      rcases Finset.mem_union.mp hxF' with hxF | hxext
      · rcases Finset.mem_union.mp hxE' with hxE | hxΔ
        · exact Finset.disjoint_left.mp s.hEF hxE hxF
        · have hgt := hΔ_gt_N x hxΔ
          have hle : x ≤ s.N := s.hFN hxF
          omega
      · exact hE'_F_extra hxE' hxext,
    fun x hx ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxF | hxext
      · have hle : x ≤ s.N := s.hFN hxF
        exact Set.mem_Iic.mpr (by omega)
      · exact hF_extra_N' hxext,
    hw'N', hrep'⟩

private lemma exists_init_pruningState {h : ℕ} {B C : Set ℕ} {b : ℕ → ℕ} {δ : ℝ}
    (hyp : ErdosNathansonHypotheses h B C b δ) :
    ∃ s₀ : PruningState h B C, s₀.E = ∅ ∧ s₀.Δ = ∅ ∧ s₀.F = ∅ ∧ s₀.w = 0 := by
  obtain ⟨Nr, hNr⟩ := Filter.eventually_atTop.mp
    (hyp.hr_tendsto.eventually (Filter.eventually_ge_atTop 2))
  refine ⟨⟨∅, ∅, ∅, 0, max 1 Nr, by simp, by simp, by simp,
    Finset.disjoint_empty_left _, by simp, by omega, fun n hn ↦ ?_⟩, rfl, rfl, rfl, rfl⟩
  simpa using hNr n ((le_max_right 1 Nr).trans hn)

private lemma exists_threshold_W₀ {h : ℕ} {B C : Set ℕ} {b : ℕ → ℕ} {δ : ℝ}
    (hyp : ErdosNathansonHypotheses h B C b δ) (s : PruningState h B C) :
    ∃ W₀ : ℕ, s.N < W₀ ∧ (s.N : ℝ) < δ * (W₀ : ℝ) ∧
      3 * prefixCount B (s.w : ℝ) + 3 ≤ prefixCount B (δ * (W₀ : ℝ)) := by
  have ht := tendsto_prefixCount_B_atTop hyp.hh hyp.hb_lacunary
  rw [hyp.hb_range] at ht
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (ht.eventually (Filter.eventually_ge_atTop (3 * prefixCount B (s.w : ℝ) + 3)))
  let M : ℝ := max (max ((s.N : ℝ) + 1) (((s.N : ℝ) + 1) / δ)) (max X₀ 0 / δ)
  let W₀ : ℕ := ⌈M⌉₊ + 1
  have hMW₀ : M < (W₀ : ℝ) := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : (⌈M⌉₊ : ℝ) < (W₀ : ℝ) := by exact_mod_cast Nat.lt_succ_self ⌈M⌉₊
    linarith
  have h1 : (s.N : ℝ) + 1 < (W₀ : ℝ) := lt_of_le_of_lt
    ((le_max_left _ _).trans (le_max_left _ _)) hMW₀
  have h2 : ((s.N : ℝ) + 1) / δ < (W₀ : ℝ) := lt_of_le_of_lt
    ((le_max_right _ _).trans (le_max_left _ _)) hMW₀
  have h3 : max X₀ 0 / δ < (W₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hMW₀
  have hδW₀ : (s.N : ℝ) < δ * (W₀ : ℝ) := by
    have hmul := (div_lt_iff₀ hyp.hδ_pos).mp h2
    linarith
  have hX₀W₀ : X₀ ≤ δ * (W₀ : ℝ) := by
    have hmul := (div_lt_iff₀ hyp.hδ_pos).mp h3
    linarith [le_max_left X₀ 0]
  exact ⟨W₀, by exact_mod_cast (by linarith : (s.N : ℝ) < (W₀ : ℝ)), hδW₀, hX₀ _ hX₀W₀⟩

private lemma exists_next_N {h : ℕ} {B C : Set ℕ} {b : ℕ → ℕ} {δ : ℝ}
    (hyp : ErdosNathansonHypotheses h B C b δ) (N w' : ℕ) (E' : Finset ℕ) :
    ∃ N' : ℕ, N < N' ∧ w' < N' ∧ ∀ n ≥ N', E'.card + 2 ≤ disjointRepCount h B C n := by
  obtain ⟨Nr, hNr⟩ := Filter.eventually_atTop.mp
    (hyp.hr_tendsto.eventually (Filter.eventually_ge_atTop (E'.card + 2)))
  refine ⟨max (max (N + 1) (w' + 1)) Nr, ?_, ?_, fun n hn ↦ ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self N)
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self w')
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact hNr n ((le_max_right _ _).trans hn)

private lemma exists_next_pruningState {h : ℕ} {B C : Set ℕ} {b : ℕ → ℕ} {δ : ℝ}
    (hyp : ErdosNathansonHypotheses h B C b δ)
    (hcond4_cofinal : ∀ b₁ ∈ B, ∀ E : Finset ℕ, ∀ W₀ : ℕ, ∃ w : ℕ, W₀ ≤ w ∧
      ((∃ (bTail : Fin (h - 2) → ℕ) (c : ℕ),
          (∀ i, bTail i ∈ B) ∧ c ∈ C ∧ (c : ℕ) ∉ E ∧ w = b₁ + (∑ i, bTail i) + c ∧
          w ∈ uniqueCSummandSet h (B ∪ C) C \ h • B ∧
          ∀ c' ∈ omegaSet h B C w \ {c}, δ * (w : ℝ) < (c' : ℝ)) ∨
       (∃ (bTail : Fin (h - 1) → ℕ),
          (∀ i, bTail i ∈ B) ∧ w = b₁ + (∑ i, bTail i) ∧
          w ∈ uniqueCSummandSet h (B ∪ C) C ∧
          ∀ c' ∈ omegaSet h B C w, δ * (w : ℝ) < (c' : ℝ))))
    (k : ℕ) (s : PruningState h B C) :
    ∃ s' : PruningState h B C,
      s'.E = s.E ∪ s'.Δ ∧
      (s'.Δ : Set ℕ) ⊆ omegaSet h B C s'.w ∧
      (∀ c' ∈ s'.Δ, δ * (s'.w : ℝ) < (c' : ℝ)) ∧
      s.F ⊆ s'.F ∧
      (s.N : ℝ) < δ * (s'.w : ℝ) ∧
      s.N < s'.N ∧
      3 * prefixCount B (s.w : ℝ) + 3 ≤ prefixCount B (δ * (s'.w : ℝ)) ∧
      (∀ n ∈ Set.Icc s.N s'.N, n ∈ h • (B ∪ (s'.F : Set ℕ))) ∧
      ((Nat.unpair k).1 ∈ (B ∪ C) \ (s.E : Set ℕ) →
        ∀ C' : Set ℕ, (s'.F : Set ℕ) ⊆ C' → C' ⊆ C \ (s'.E : Set ℕ) →
          s'.w ∉ h • ((B ∪ C') \ {(Nat.unpair k).1})) := by
  classical
  obtain ⟨W₀, hNW₀, hδW₀, hcntW₀⟩ := exists_threshold_W₀ hyp s
  let a := (Nat.unpair k).1
  by_cases haCE : a ∈ C \ (s.E : Set ℕ)
  · obtain ⟨bTuple, hbTupleB, hw'_ge, hw'W, hw'Ω⟩ := hyp.hcond3 a haCE.1 W₀
    set w' := (∑ i, bTuple i) + a
    have hδw' : (s.N : ℝ) < δ * (w' : ℝ) := lt_of_lt_of_le hδW₀
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hw'_ge) (le_of_lt hyp.hδ_pos))
    have hcntw' : 3 * prefixCount B (s.w : ℝ) + 3 ≤ prefixCount B (δ * (w' : ℝ)) :=
      hcntW₀.trans (prefixCount_mono_left B
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hw'_ge) (le_of_lt hyp.hδ_pos)))
    let Ωfin : Finset ℕ := (omegaSet_finite (h := h) (B := B) (C := C) w').1.toFinset
    let Δ : Finset ℕ := Ωfin.filter (fun c' ↦ c' ≠ a ∧ δ * (w' : ℝ) < (c' : ℝ))
    have hΔΩ : (Δ : Set ℕ) ⊆ omegaSet h B C w' := by
      intro c' hc'
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc')).1
      exact ((omegaSet_finite (h := h) (B := B) (C := C) w').1.mem_toFinset).mp h1
    have hΔC : (Δ : Set ℕ) ⊆ C := fun c' hc' ↦ (hΔΩ hc').1
    have ha_not_Δ : a ∉ Δ := fun haΔ ↦ (Finset.mem_filter.mp haΔ).2.1 rfl
    have hΔ_gt_N : ∀ c' ∈ Δ, s.N < c' := fun c' hc' ↦ by
      have hgt : δ * (w' : ℝ) < (c' : ℝ) := (Finset.mem_filter.mp hc').2.2
      exact_mod_cast (lt_trans hδw' hgt)
    let E' : Finset ℕ := s.E ∪ Δ
    obtain ⟨N', hNN', hw'N', hrep'⟩ := exists_next_N hyp s.N w' E'
    have hchoose_c : ∀ n ∈ Finset.Icc s.N N',
        ∃ c ∈ C \ (E' : Set ℕ), c ≤ n ∧ n - c ∈ (h - 1) • B := by
      intro n hn
      have hn_ge : s.N ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases hnw' : n = w'
      · subst hnw'
        refine ⟨a, ⟨haCE.1, ?_⟩, by omega, ?_⟩
        · simp only [E', Finset.coe_union, Set.mem_union, not_or]
          exact ⟨haCE.2, ha_not_Δ⟩
        · have hsub_eq : (∑ i, bTuple i) + a - a = ∑ i, bTuple i := Nat.add_sub_cancel _ _
          rw [hsub_eq]
          exact Set.sum_fin_mem_nsmul hbTupleB
      · exact exists_rep_avoiding hyp.hb_strictMono hyp.hb_lacunary hyp.hb_range
          hΔΩ hnw' (s.hrep n hn_ge)
    choose c_fn hc_fn_mem hc_fn_le hc_fn_sub using hchoose_c
    let F_new : Finset ℕ := (Finset.Icc s.N N').attach.image (fun p ↦ c_fn p.1 p.2)
    let F_extra : Finset ℕ := insert a F_new
    let s' := mkNextPruningState s Δ hΔC hΔ_gt_N F_extra
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxnew
        · exact haCE.1
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxnew
          exact (hc_fn_mem p.1 p.2).1)
      (by
        rw [Finset.disjoint_left]
        intro x hxE' hxext
        rcases Finset.mem_insert.mp hxext with rfl | hxnew
        · rcases Finset.mem_union.mp hxE' with hxE | hxΔ
          · exact haCE.2 hxE
          · exact ha_not_Δ hxΔ
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxnew
          exact (hc_fn_mem p.1 p.2).2 (Finset.mem_coe.mpr hxE'))
      w' N' hNN' hw'N'
      (fun x hx ↦ by
        rw [Set.mem_Iic]
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxnew
        · omega
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxnew
          exact (hc_fn_le p.1 p.2).trans (Finset.mem_Icc.mp p.2).2)
      hrep'
    refine ⟨s', rfl, hΔΩ, fun c' hc' ↦ (Finset.mem_filter.mp hc').2.2,
      fun x hx ↦ Finset.mem_union_left _ hx,
      hδw', hNN', hcntw', ?_, ?_⟩
    · intro n hn
      have hn' : n ∈ Finset.Icc s.N N' := Finset.mem_Icc.mpr hn
      have hcF' : c_fn n hn' ∈ (s'.F : Set ℕ) := by
        dsimp only [s']
        rw [Finset.mem_coe]
        refine Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)
        exact Finset.mem_image.mpr ⟨⟨n, hn'⟩, Finset.mem_attach _ _, rfl⟩
      exact mem_nsmul_of_sub_mem (by have := hyp.hh; omega) hcF'
        (hc_fn_le n hn') (hc_fn_sub n hn')
    · intro _ C' hF'C' hC'E'
      apply not_mem_nsmul_diff_singleton_of_uniqueCSummand_c hyp.hdisj hw'W
        (hC'E'.trans Set.sdiff_subset)
      rintro c' ⟨hc'Ω, hc'C'⟩
      rw [Set.mem_singleton_iff]
      by_contra hc'a
      have hc'Δ : c' ∈ Δ := by
        rw [Finset.mem_filter]
        refine ⟨((omegaSet_finite (h := h) (B := B) (C := C) w').1.mem_toFinset).mpr hc'Ω,
          hc'a, hw'Ω c' ⟨hc'Ω, hc'a⟩⟩
      exact (hC'E' hc'C').2 (Finset.mem_coe.mpr (Finset.mem_union_right _ hc'Δ))
  · by_cases haB : a ∈ B
    · obtain ⟨w', hw'_ge, hbranch⟩ := hcond4_cofinal a haB s.E W₀
      have hδw' : (s.N : ℝ) < δ * (w' : ℝ) := lt_of_lt_of_le hδW₀
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hw'_ge) (le_of_lt hyp.hδ_pos))
      have hcntw' : 3 * prefixCount B (s.w : ℝ) + 3 ≤ prefixCount B (δ * (w' : ℝ)) :=
        hcntW₀.trans (prefixCount_mono_left B
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hw'_ge) (le_of_lt hyp.hδ_pos)))
      let Ωfin : Finset ℕ := (omegaSet_finite (h := h) (B := B) (C := C) w').1.toFinset
      rcases hbranch with ⟨bTail, c, hbTailB, hcC, hcE, hw'_eq, hw'W, hw'Ω⟩ |
          ⟨bTail, hbTailB, hw'_eq, hw'W, hw'Ω⟩
      · let Δ : Finset ℕ := Ωfin.filter (fun c' ↦ c' ≠ c ∧ δ * (w' : ℝ) < (c' : ℝ))
        have hΔΩ : (Δ : Set ℕ) ⊆ omegaSet h B C w' := fun c' hc' ↦
          ((omegaSet_finite (h := h) (B := B) (C := C) w').1.mem_toFinset).mp
            (Finset.mem_filter.mp (Finset.mem_coe.mp hc')).1
        have hΔC : (Δ : Set ℕ) ⊆ C := fun c' hc' ↦ (hΔΩ hc').1
        have hc_not_Δ : c ∉ Δ := fun hcΔ ↦ (Finset.mem_filter.mp hcΔ).2.1 rfl
        have hΔ_gt_N : ∀ c' ∈ Δ, s.N < c' := fun c' hc' ↦ by
          exact_mod_cast (lt_trans hδw' (Finset.mem_filter.mp hc').2.2)
        let E' : Finset ℕ := s.E ∪ Δ
        obtain ⟨N', hNN', hw'N', hrep'⟩ := exists_next_N hyp s.N w' E'
        have hchoose_c : ∀ n ∈ Finset.Icc s.N N',
            ∃ c₀ ∈ C \ (E' : Set ℕ), c₀ ≤ n ∧ n - c₀ ∈ (h - 1) • B := by
          intro n hn
          have hn_ge : s.N ≤ n := (Finset.mem_Icc.mp hn).1
          by_cases hnw' : n = w'
          · refine ⟨c, ⟨hcC, ?_⟩, by omega, ?_⟩
            · simp only [E', Finset.coe_union, Set.mem_union, not_or]
              exact ⟨hcE, hc_not_Δ⟩
            · have hsub_eq : n - c = a + ∑ i, bTail i := by omega
              rw [hsub_eq]
              have hh1 : (h - 2) + 1 = h - 1 := by
                have := hyp.hh
                omega
              rw [← hh1]
              refine Set.mem_nsmul_iff_fin.mpr ⟨Fin.snoc bTail a, fun i ↦ ?_, ?_⟩
              · refine Fin.lastCases ?_ (fun j ↦ ?_) i
                · simpa [Fin.snoc_last] using haB
                · simpa [Fin.snoc_castSucc] using hbTailB j
              · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
                omega
          · exact exists_rep_avoiding hyp.hb_strictMono hyp.hb_lacunary hyp.hb_range
              hΔΩ hnw' (s.hrep n hn_ge)
        choose c_fn hc_fn_mem hc_fn_le hc_fn_sub using hchoose_c
        let F_new : Finset ℕ := (Finset.Icc s.N N').attach.image (fun p ↦ c_fn p.1 p.2)
        let F_extra : Finset ℕ := insert c F_new
        have hBk : IsBkSequence (h - 1) B := by
          rw [← hyp.hb_range]
          exact isBkSequence_sub_one_of_lacunary hyp.hh hyp.hb_strictMono hyp.hb_lacunary
        let s' := mkNextPruningState s Δ hΔC hΔ_gt_N F_extra
          (fun x hx ↦ by
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxnew
            · exact hcC
            · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxnew
              exact (hc_fn_mem p.1 p.2).1)
          (by
            rw [Finset.disjoint_left]
            intro x hxE' hxext
            rcases Finset.mem_insert.mp hxext with rfl | hxnew
            · rcases Finset.mem_union.mp hxE' with hxE | hxΔ
              · exact hcE hxE
              · exact hc_not_Δ hxΔ
            · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxnew
              exact (hc_fn_mem p.1 p.2).2 (Finset.mem_coe.mpr hxE'))
          w' N' hNN' hw'N'
          (fun x hx ↦ by
            rw [Set.mem_Iic]
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxnew
            · omega
            · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxnew
              exact (hc_fn_le p.1 p.2).trans (Finset.mem_Icc.mp p.2).2)
          hrep'
        refine ⟨s', rfl, hΔΩ, fun c' hc' ↦ (Finset.mem_filter.mp hc').2.2,
          fun x hx ↦ Finset.mem_union_left _ hx,
          hδw', hNN', hcntw', ?_, ?_⟩
        · intro n hn
          have hn' : n ∈ Finset.Icc s.N N' := Finset.mem_Icc.mpr hn
          have hcF' : c_fn n hn' ∈ (s'.F : Set ℕ) := by
            dsimp only [s']
            rw [Finset.mem_coe]
            refine Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)
            exact Finset.mem_image.mpr ⟨⟨n, hn'⟩, Finset.mem_attach _ _, rfl⟩
          exact mem_nsmul_of_sub_mem (by have := hyp.hh; omega) hcF'
            (hc_fn_le n hn') (hc_fn_sub n hn')
        · intro _ C' _ hC'E'
          apply not_mem_nsmul_diff_singleton_of_uniqueCSummand_b hyp.hh hyp.hdisj hBk hw'W
            haB hbTailB hw'_eq (hC'E'.trans Set.sdiff_subset)
          rintro c' ⟨hc'Ω, hc'C'⟩
          rw [Set.mem_singleton_iff]
          by_contra hc'c
          have hc'Δ : c' ∈ Δ := by
            rw [Finset.mem_filter]
            refine ⟨((omegaSet_finite (h := h) (B := B) (C := C) w').1.mem_toFinset).mpr hc'Ω,
              hc'c, hw'Ω c' ⟨hc'Ω, hc'c⟩⟩
          exact (hC'E' hc'C').2 (Finset.mem_coe.mpr (Finset.mem_union_right _ hc'Δ))
      · let Δ : Finset ℕ := Ωfin.filter (fun c' ↦ δ * (w' : ℝ) < (c' : ℝ))
        have hΔΩ : (Δ : Set ℕ) ⊆ omegaSet h B C w' := fun c' hc' ↦
          ((omegaSet_finite (h := h) (B := B) (C := C) w').1.mem_toFinset).mp
            (Finset.mem_filter.mp (Finset.mem_coe.mp hc')).1
        have hΔC : (Δ : Set ℕ) ⊆ C := fun c' hc' ↦ (hΔΩ hc').1
        have hΔ_gt_N : ∀ c' ∈ Δ, s.N < c' := fun c' hc' ↦ by
          exact_mod_cast (lt_trans hδw' (Finset.mem_filter.mp hc').2)
        let E' : Finset ℕ := s.E ∪ Δ
        obtain ⟨N', hNN', hw'N', hrep'⟩ := exists_next_N hyp s.N w' E'
        let I_ne := (Finset.Icc s.N N').filter (· ≠ w')
        have hchoose_c : ∀ n ∈ I_ne,
            ∃ c₀ ∈ C \ (E' : Set ℕ), c₀ ≤ n ∧ n - c₀ ∈ (h - 1) • B := by
          intro n hn
          have hn' := Finset.mem_filter.mp hn
          exact exists_rep_avoiding hyp.hb_strictMono hyp.hb_lacunary hyp.hb_range
            hΔΩ hn'.2 (s.hrep n (Finset.mem_Icc.mp hn'.1).1)
        choose c_fn hc_fn_mem hc_fn_le hc_fn_sub using hchoose_c
        let F_new : Finset ℕ := I_ne.attach.image (fun p ↦ c_fn p.1 p.2)
        have hBk : IsBkSequence h B := by
          have hh := hyp.hh
          rw [← hyp.hb_range]
          exact isBkSequence_of_lacunary_of_le (by omega) hyp.hb_strictMono hyp.hb_lacunary
        let s' := mkNextPruningState s Δ hΔC hΔ_gt_N F_new
          (fun x hx ↦ by
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
            exact (hc_fn_mem p.1 p.2).1)
          (by
            rw [Finset.disjoint_left]
            intro x hxE' hxnew
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxnew
            exact (hc_fn_mem p.1 p.2).2 (Finset.mem_coe.mpr hxE'))
          w' N' hNN' hw'N'
          (fun x hx ↦ by
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
            exact Set.mem_Iic.mpr
              ((hc_fn_le p.1 p.2).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp p.2).1).2))
          hrep'
        refine ⟨s', rfl, hΔΩ, fun c' hc' ↦ (Finset.mem_filter.mp hc').2,
          fun x hx ↦ Finset.mem_union_left _ hx,
          hδw', hNN', hcntw', ?_, ?_⟩
        · intro n hn
          by_cases hnw' : n = w'
          · rw [hnw', hw'_eq]
            have hh1 : (h - 1) + 1 = h := by
              have := hyp.hh
              omega
            have hmem1 : a + ∑ i, bTail i ∈ ((h - 1) + 1) • (B ∪ (s'.F : Set ℕ)) := by
              refine Set.mem_nsmul_iff_fin.mpr ⟨Fin.snoc bTail a, fun i ↦ ?_, ?_⟩
              · refine Fin.lastCases ?_ (fun j ↦ ?_) i
                · simpa [Fin.snoc_last] using Or.inl haB
                · simpa [Fin.snoc_castSucc] using Or.inl (hbTailB j)
              · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
                omega
            rwa [hh1] at hmem1
          · have hn' : n ∈ I_ne := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn, hnw'⟩
            have hcF' : c_fn n hn' ∈ (s'.F : Set ℕ) := by
              dsimp only [s']
              rw [Finset.mem_coe]
              refine Finset.mem_union_right _ ?_
              exact Finset.mem_image.mpr ⟨⟨n, hn'⟩, Finset.mem_attach _ _, rfl⟩
            exact mem_nsmul_of_sub_mem (by have := hyp.hh; omega) hcF'
              (hc_fn_le n hn') (hc_fn_sub n hn')
        · intro _ C' _ hC'E'
          apply not_mem_nsmul_diff_singleton_of_uniqueCSummand_b_pure hyp.hh hyp.hdisj hBk hw'W
            haB hbTailB hw'_eq (hC'E'.trans Set.sdiff_subset)
          rw [Set.disjoint_left]
          intro c' hc'Ω hc'C'
          have hc'Δ : c' ∈ Δ := by
            rw [Finset.mem_filter]
            exact ⟨((omegaSet_finite (h := h) (B := B) (C := C) w').1.mem_toFinset).mpr hc'Ω,
              hw'Ω c' hc'Ω⟩
          exact (hC'E' hc'C').2 (Finset.mem_coe.mpr (Finset.mem_union_right _ hc'Δ))
    · obtain ⟨N', hNN', _, hrep'⟩ := exists_next_N hyp s.N W₀ s.E
      let w' := N' + 1
      let N₂ := N' + 2
      have hδw' : (s.N : ℝ) < δ * (w' : ℝ) := lt_of_lt_of_le hδW₀
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : W₀ ≤ w'))
          (le_of_lt hyp.hδ_pos))
      have hcntw' : 3 * prefixCount B (s.w : ℝ) + 3 ≤ prefixCount B (δ * (w' : ℝ)) :=
        hcntW₀.trans (prefixCount_mono_left B
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : W₀ ≤ w'))
            (le_of_lt hyp.hδ_pos)))
      let I_all := Finset.Icc s.N N₂
      have hchoose_c : ∀ n ∈ I_all,
          ∃ c₀ ∈ C \ ((s.E ∪ ∅ : Finset ℕ) : Set ℕ), c₀ ≤ n ∧ n - c₀ ∈ (h - 1) • B := by
        intro n hn
        have hnN₂ : n ≤ N₂ := (Finset.mem_Icc.mp hn).2
        refine exists_rep_avoiding (w := N₂ + 1) hyp.hb_strictMono hyp.hb_lacunary
          hyp.hb_range (by simp) (by dsimp [N₂] at hnN₂ ⊢; omega)
          (s.hrep n (Finset.mem_Icc.mp hn).1)
      choose c_fn hc_fn_mem hc_fn_le hc_fn_sub using hchoose_c
      let F_new : Finset ℕ := I_all.attach.image (fun p ↦ c_fn p.1 p.2)
      let s' := mkNextPruningState s ∅ (by simp) (by simp) F_new
        (fun x hx ↦ by
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          exact (hc_fn_mem p.1 p.2).1)
        (by
          rw [Finset.disjoint_left]
          intro x hxE' hxnew
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxnew
          exact (hc_fn_mem p.1 p.2).2 (Finset.mem_coe.mpr hxE'))
        w' N₂ (by dsimp [N₂]; omega) (by dsimp [w', N₂]; omega)
        (fun x hx ↦ by
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          exact Set.mem_Iic.mpr ((hc_fn_le p.1 p.2).trans (Finset.mem_Icc.mp p.2).2))
        (fun n hn ↦ by simpa using hrep' n (by dsimp [N₂] at hn; omega))
      refine ⟨s', by simp [s'], by simp [s'],
        by simp [s'], fun x hx ↦ Finset.mem_union_left _ hx,
        hδw', by dsimp [s', N₂]; omega, hcntw', ?_, ?_⟩
      · intro n hn
        have hn' : n ∈ I_all := Finset.mem_Icc.mpr hn
        have hcF' : c_fn n hn' ∈ (s'.F : Set ℕ) := by
          dsimp only [s']
          rw [Finset.mem_coe]
          refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr ⟨⟨n, hn'⟩, Finset.mem_attach _ _, rfl⟩
        exact mem_nsmul_of_sub_mem (by have := hyp.hh; omega) hcF'
          (hc_fn_le n hn') (hc_fn_sub n hn')
      · intro haBC
        exfalso
        rcases haBC.1 with hB | hC
        · exact haB hB
        · exact haCE ⟨hC, haBC.2⟩

private def pruningStepProp {h : ℕ} {B C : Set ℕ} (δ : ℝ) (k : ℕ)
    (s s' : PruningState h B C) : Prop :=
  s'.E = s.E ∪ s'.Δ ∧
  (s'.Δ : Set ℕ) ⊆ omegaSet h B C s'.w ∧
  (∀ c' ∈ s'.Δ, δ * (s'.w : ℝ) < (c' : ℝ)) ∧
  s.F ⊆ s'.F ∧
  (s.N : ℝ) < δ * (s'.w : ℝ) ∧
  s.N < s'.N ∧
  3 * prefixCount B (s.w : ℝ) + 3 ≤ prefixCount B (δ * (s'.w : ℝ)) ∧
  (∀ n ∈ Set.Icc s.N s'.N, n ∈ h • (B ∪ (s'.F : Set ℕ))) ∧
  ((Nat.unpair k).1 ∈ (B ∪ C) \ (s.E : Set ℕ) →
    ∀ C' : Set ℕ, (s'.F : Set ℕ) ⊆ C' → C' ⊆ C \ (s'.E : Set ℕ) →
      s'.w ∉ h • ((B ∪ C') \ {(Nat.unpair k).1}))

private lemma pruningSeq_isMinBasis {h : ℕ} {B C : Set ℕ} {b : ℕ → ℕ} {δ : ℝ}
    (hyp : ErdosNathansonHypotheses h B C b δ)
    (seq : ℕ → PruningState h B C)
    (hstep : ∀ k : ℕ, pruningStepProp δ k (seq k) (seq (k + 1))) :
    let C' : Set ℕ := C \ ⋃ k : ℕ, ((seq k).E : Set ℕ)
    C' ⊆ C ∧ (B ∪ C').IsMinAsymptoticBasisOfOrder h := by
  intro C'
  have hE_mono : Monotone (fun k ↦ (seq k).E) := monotone_nat_of_le_succ fun k ↦ by
    rw [(hstep k).1]
    exact Finset.subset_union_left
  have hF_mono : Monotone (fun k ↦ (seq k).F) := monotone_nat_of_le_succ fun k ↦
    (hstep k).2.2.2.1
  have hN_strictMono : StrictMono (fun k ↦ (seq k).N) := strictMono_nat_of_lt_succ fun k ↦
    (hstep k).2.2.2.2.2.1
  have hF_sub_C' : ∀ k : ℕ, ((seq k).F : Set ℕ) ⊆ C' := by
    intro k x hx
    refine ⟨(seq k).hFC hx, ?_⟩
    rw [Set.mem_iUnion]
    rintro ⟨r, hxr⟩
    have hxF : x ∈ (seq (max k r)).F := hF_mono (le_max_left k r) (Finset.mem_coe.mp hx)
    have hxE : x ∈ (seq (max k r)).E := hE_mono (le_max_right k r) (Finset.mem_coe.mp hxr)
    exact Finset.disjoint_left.mp (seq (max k r)).hEF hxE hxF
  have hC'_sub_diffE : ∀ k : ℕ, C' ⊆ C \ ((seq k).E : Set ℕ) := fun k x hx ↦
    ⟨hx.1, fun hxE ↦ hx.2 (Set.mem_iUnion.mpr ⟨k, hxE⟩)⟩
  have hbasis' : (B ∪ C').IsAsymptoticBasisOfOrder h := by
    rw [Set.isAsymptoticBasisOfOrder_iff]
    refine ⟨(seq 0).N, fun n hn ↦ ?_⟩
    have hex_gt : ∃ k : ℕ, n < (seq (k + 1)).N := by
      refine ⟨n, ?_⟩
      have h1 : n + 1 ≤ (seq (n + 1)).N := hN_strictMono.id_le (n + 1)
      omega
    let k := Nat.find hex_gt
    have hk_lt : n < (seq (k + 1)).N := Nat.find_spec hex_gt
    have hk_ge : (seq k).N ≤ n := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rwa [hk0]
      · have hnot := Nat.find_min hex_gt (Nat.pred_lt (by omega))
        have hpred : (Nat.find hex_gt).pred + 1 = Nat.find hex_gt :=
          Nat.succ_pred_eq_of_pos hkpos
        rw [hpred] at hnot
        exact Nat.le_of_not_lt hnot
    have hmem_step := (hstep k).2.2.2.2.2.2.2.1 n ⟨hk_ge, le_of_lt hk_lt⟩
    exact Set.nsmul_subset_nsmul_left
      (Set.union_subset_union_right B (hF_sub_C' (k + 1))) hmem_step
  refine ⟨Set.sdiff_subset, hbasis', fun a ha ↦ ?_⟩
  rw [Set.isAsymptoticNonbasisOfOrder_iff]
  intro N₀
  let k := Nat.pair a N₀
  have hka : (Nat.unpair k).1 = a := congrArg Prod.fst (Nat.unpair_pair a N₀)
  have hkN₀ : N₀ ≤ k := Nat.right_le_pair a N₀
  have ha_not_E : a ∉ ((seq k).E : Set ℕ) := by
    rcases ha with haB | haC'
    · exact fun haE ↦ Set.disjoint_left.mp hyp.hdisj haB ((seq k).hEC haE)
    · exact fun haE ↦ haC'.2 (Set.mem_iUnion.mpr ⟨k, haE⟩)
  have haBC : a ∈ B ∪ C := by
    rcases ha with haB | haC'
    · exact Or.inl haB
    · exact Or.inr haC'.1
  have hw_not := (hstep k).2.2.2.2.2.2.2.2 (hka.symm ▸ ⟨haBC, ha_not_E⟩)
    C' (hF_sub_C' (k + 1)) (hC'_sub_diffE (k + 1))
  rw [hka] at hw_not
  have hk_le_N : k ≤ (seq k).N := hN_strictMono.id_le k
  have hN_lt_w : (seq k).N < (seq (k + 1)).w := by
    have h1 : ((seq k).N : ℝ) < δ * ((seq (k + 1)).w : ℝ) := (hstep k).2.2.2.2.1
    have h2 : δ * ((seq (k + 1)).w : ℝ) ≤ ((seq (k + 1)).w : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (le_of_lt hyp.hδ_lt_one)
    exact_mod_cast lt_of_lt_of_le h1 h2
  exact ⟨(seq (k + 1)).w, by omega, hw_not⟩

private lemma geom_three_inv_sum_le (j : ℕ) :
    ∑ i ∈ Finset.range j, (1 / 3 : ℝ) ^ (j - i) ≤ 1 / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hsub0 : j + 1 - j = 1 := by omega
    rw [hsub0, pow_one]
    have hshift : ∑ i ∈ Finset.range j, (1 / 3 : ℝ) ^ (j + 1 - i) =
        (1 / 3 : ℝ) * ∑ i ∈ Finset.range j, (1 / 3 : ℝ) ^ (j - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i < j := Finset.mem_range.mp hi
      have hsub : j + 1 - i = (j - i) + 1 := by omega
      rw [hsub, pow_succ']
    rw [hshift]
    linarith

private lemma pruningSeq_counting_bound {h : ℕ} {B C : Set ℕ} {b : ℕ → ℕ} {δ : ℝ}
    (hyp : ErdosNathansonHypotheses h B C b δ)
    (seq : ℕ → PruningState h B C)
    (hs₀E : (seq 0).E = ∅)
    (hstep : ∀ k : ℕ, pruningStepProp δ k (seq k) (seq (k + 1))) :
    let C' : Set ℕ := C \ ⋃ k : ℕ, ((seq k).E : Set ℕ)
    ∀ᶠ x : ℝ in Filter.atTop,
      (prefixCount (C \ C') x : ℝ) ≤ 2 * (prefixCount B x : ℝ) ^ (h - 1) := by
  intro C'
  have hN_strictMono : StrictMono (fun k ↦ (seq k).N) := strictMono_nat_of_lt_succ fun k ↦
    (hstep k).2.2.2.2.2.1
  have hE_eq_biUnion : ∀ m : ℕ,
      ((seq m).E : Set ℕ) = ⋃ i ∈ Finset.range m, ((seq (i + 1)).Δ : Set ℕ) := by
    intro m
    induction m with
    | zero => simp [hs₀E]
    | succ m ih =>
      rw [(hstep m).1, Finset.coe_union, ih, Finset.range_add_one]
      ext x
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert, Set.mem_iUnion, exists_prop]
      constructor
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, Or.inr hi, hx⟩
        · exact ⟨m, Or.inl rfl, hx⟩
      · rintro ⟨i, rfl | hi, hx⟩
        · exact Or.inr hx
        · exact Or.inl ⟨i, hi, hx⟩
  have hdiff_eq : C \ C' = ⋃ i : ℕ, ((seq (i + 1)).Δ : Set ℕ) := by
    have hsub : (⋃ k : ℕ, ((seq k).E : Set ℕ)) ⊆ C := Set.iUnion_subset fun k ↦ (seq k).hEC
    rw [Set.sdiff_sdiff_right_self, Set.inter_eq_right.mpr hsub]
    ext x
    simp only [Set.mem_iUnion, hE_eq_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, i, _, hxi⟩
      exact ⟨i, hxi⟩
    · rintro ⟨i, hxi⟩
      exact ⟨i + 1, i, Nat.lt_succ_self i, hxi⟩
  have hstep_cnt : ∀ m : ℕ,
      3 * (prefixCount B ((seq m).w : ℝ) + 1) ≤
        prefixCount B ((seq (m + 1)).w : ℝ) + 1 := by
    intro m
    have h1 := (hstep m).2.2.2.2.2.2.1
    have hδ_le : δ * ((seq (m + 1)).w : ℝ) ≤ ((seq (m + 1)).w : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (le_of_lt hyp.hδ_lt_one)
    have h2 := prefixCount_mono_left B hδ_le
    omega
  have hgeom_cnt : ∀ i j : ℕ, i ≤ j →
      3 ^ (j - i) * (prefixCount B ((seq (i + 1)).w : ℝ) + 1) ≤
        prefixCount B ((seq (j + 1)).w : ℝ) + 1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have hsub : j + 1 - i = (j - i) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc]
      exact (Nat.mul_le_mul_left 3 ih).trans (hstep_cnt (j + 1))
  obtain ⟨Kδ, hKδ⟩ := prefixCount_B_div_le_add_const hyp.hh hyp.hb_lacunary hyp.hδ_pos
  rw [hyp.hb_range] at hKδ
  have ht := tendsto_prefixCount_B_atTop hyp.hh hyp.hb_lacunary
  rw [hyp.hb_range] at ht
  have ht_real : Filter.Tendsto (fun x : ℝ ↦ (prefixCount B x : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have ht_ratio : Filter.Tendsto
      (fun x : ℝ ↦ (1 + (Kδ + 2 : ℝ) / (prefixCount B x : ℝ)) ^ (h - 1))
      Filter.atTop (𝓝 ((1 + 0) ^ (h - 1))) :=
    ((tendsto_const_nhds.div_atTop ht_real).const_add 1).pow (h - 1)
  rw [add_zero, one_pow] at ht_ratio
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    ht.eventually (Filter.eventually_ge_atTop 1),
    ht_ratio.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 4 / 3))]
    with x hx0 hBx1 hratio
  let Nx := ⌊x⌋₊
  let M := ⌊x / δ⌋₊ + 1
  let Ix := (Finset.range M).filter (fun i ↦ ((seq (i + 1)).Δ ∩ Finset.Icc 1 Nx).Nonempty)
  have hcov : (C \ C') ∩ Set.Icc 1 Nx ⊆
      (Ix.biUnion (fun i ↦ (seq (i + 1)).Δ) : Set ℕ) := by
    intro y hy
    rw [hdiff_eq, Set.mem_inter_iff, Set.mem_iUnion] at hy
    rcases hy with ⟨⟨i, hyi⟩, hy1, hyNx⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hyi, Finset.mem_Icc.mpr ⟨hy1, hyNx⟩⟩⟩⟩,
      Finset.mem_coe.mp hyi⟩
    have hgt : δ * ((seq (i + 1)).w : ℝ) < (y : ℝ) :=
      (hstep i).2.2.1 y (Finset.mem_coe.mp hyi)
    have hyx : (y : ℝ) ≤ x := (Nat.cast_le.mpr hyNx).trans (Nat.floor_le (le_of_lt hx0))
    have hw_le : ((seq (i + 1)).w : ℝ) ≤ x / δ :=
      (le_div_iff₀ hyp.hδ_pos).mpr (by linarith)
    have hw_fl : (seq (i + 1)).w ≤ ⌊x / δ⌋₊ := Nat.le_floor hw_le
    have hi_le_w : i ≤ (seq (i + 1)).w := by
      have h1 : ((seq i).N : ℝ) < δ * ((seq (i + 1)).w : ℝ) := (hstep i).2.2.2.2.1
      have h2 : δ * ((seq (i + 1)).w : ℝ) ≤ ((seq (i + 1)).w : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) (le_of_lt hyp.hδ_lt_one)
      have h3 : (seq i).N < (seq (i + 1)).w := by exact_mod_cast lt_of_lt_of_le h1 h2
      exact le_of_lt (lt_of_le_of_lt (hN_strictMono.id_le i) h3)
    omega
  have hcnt_le_sum : prefixCount (C \ C') x ≤ ∑ i ∈ Ix, ((seq (i + 1)).Δ).card := by
    rw [prefixCount_def, Dynamics.prefixCardIcc_def]
    calc ((C \ C') ∩ Set.Icc 1 Nx).ncard
        ≤ ((Ix.biUnion (fun i ↦ (seq (i + 1)).Δ) : Set ℕ)).ncard :=
          Set.ncard_le_ncard hcov (Finset.finite_toSet _)
      _ = (Ix.biUnion (fun i ↦ (seq (i + 1)).Δ)).card := Set.ncard_coe_finset _
      _ ≤ ∑ i ∈ Ix, ((seq (i + 1)).Δ).card := Finset.card_biUnion_le
  by_cases hIx : Ix.Nonempty
  · let j := Ix.max' hIx
    have hjIx : j ∈ Ix := Finset.max'_mem Ix hIx
    obtain ⟨y₀, hy₀⟩ := (Finset.mem_filter.mp hjIx).2
    have hy₀Δ : y₀ ∈ (seq (j + 1)).Δ := (Finset.mem_inter.mp hy₀).1
    have hy₀Nx : y₀ ≤ Nx := (Finset.mem_Icc.mp (Finset.mem_inter.mp hy₀).2).2
    have hwj_le : ((seq (j + 1)).w : ℝ) ≤ x / δ := by
      have hgt := (hstep j).2.2.1 y₀ hy₀Δ
      have hyx : (y₀ : ℝ) ≤ x := (Nat.cast_le.mpr hy₀Nx).trans (Nat.floor_le (le_of_lt hx0))
      exact (le_div_iff₀ hyp.hδ_pos).mpr (by linarith)
    have hBwj : prefixCount B ((seq (j + 1)).w : ℝ) + 1 ≤ prefixCount B x + Kδ + 2 := by
      have h1 := (prefixCount_mono_left B hwj_le).trans (hKδ x)
      omega
    let Wj : ℝ := (prefixCount B ((seq (j + 1)).w : ℝ) + 1 : ℝ) ^ (h - 1)
    have hΔ_le_W : ∀ i : ℕ, ((seq (i + 1)).Δ).card ≤
        (prefixCount B ((seq (i + 1)).w : ℝ) + 1) ^ (h - 1) := by
      intro i
      have hsub := (hstep i).2.1
      obtain ⟨hfin, hnc⟩ := omegaSet_finite (h := h) (B := B) (C := C) (seq (i + 1)).w
      calc ((seq (i + 1)).Δ).card = (((seq (i + 1)).Δ : Set ℕ)).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ (omegaSet h B C (seq (i + 1)).w).ncard := Set.ncard_le_ncard hsub hfin
        _ ≤ (prefixCount B ((seq (i + 1)).w : ℝ) + 1) ^ (h - 1) := hnc
    have hterm_le : ∀ i ∈ Ix, (((seq (i + 1)).Δ).card : ℝ) ≤
        Wj * (1 / 3 : ℝ) ^ (j - i) := by
      intro i hi
      have hij : i ≤ j := Finset.le_max' Ix i hi
      have hh := hyp.hh
      have hg_nat : 3 ^ (j - i) * ((prefixCount B ((seq (i + 1)).w : ℝ) + 1) ^ (h - 1)) ≤
          (prefixCount B ((seq (j + 1)).w : ℝ) + 1) ^ (h - 1) := by
        have hpow := Nat.pow_le_pow_left (hgeom_cnt i j hij) (h - 1)
        rw [mul_pow] at hpow
        have h3pow : 3 ^ (j - i) ≤ (3 ^ (j - i)) ^ (h - 1) :=
          Nat.le_self_pow (by omega) _
        exact (Nat.mul_le_mul_right _ h3pow).trans hpow
      have hg_real : (3 : ℝ) ^ (j - i) * (((seq (i + 1)).Δ).card : ℝ) ≤ Wj := by
        have h1 : (3 : ℝ) ^ (j - i) *
            (((prefixCount B ((seq (i + 1)).w : ℝ) + 1) ^ (h - 1) : ℕ) : ℝ) ≤ Wj := by
          dsimp [Wj]
          exact_mod_cast hg_nat
        have h2 : (((seq (i + 1)).Δ).card : ℝ) ≤
            (((prefixCount B ((seq (i + 1)).w : ℝ) + 1) ^ (h - 1) : ℕ) : ℝ) := by
          exact_mod_cast hΔ_le_W i
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (j - i)]
      have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (j - i) := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos3, mul_comm]
      exact hg_real
    have hIx_sub : Ix ⊆ insert j (Finset.range j) := by
      intro i hi
      have hij : i ≤ j := Finset.le_max' Ix i hi
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_range.mpr hlt)
    have hsum_real : (prefixCount (C \ C') x : ℝ) ≤ (3 / 2 : ℝ) * Wj := by
      calc (prefixCount (C \ C') x : ℝ)
          ≤ ∑ i ∈ Ix, (((seq (i + 1)).Δ).card : ℝ) := by exact_mod_cast hcnt_le_sum
        _ ≤ ∑ i ∈ Ix, Wj * (1 / 3 : ℝ) ^ (j - i) := Finset.sum_le_sum hterm_le
        _ ≤ ∑ i ∈ insert j (Finset.range j), Wj * (1 / 3 : ℝ) ^ (j - i) :=
            Finset.sum_le_sum_of_subset_of_nonneg hIx_sub fun _ _ _ ↦ by positivity
        _ = Wj * (1 + ∑ i ∈ Finset.range j, (1 / 3 : ℝ) ^ (j - i)) := by
            rw [Finset.sum_insert Finset.notMem_range_self, Nat.sub_self, pow_zero, mul_one,
              ← Finset.mul_sum]
            ring
        _ ≤ Wj * (1 + 1 / 2) := by
            have hWj_nn : 0 ≤ Wj := by positivity
            exact mul_le_mul_of_nonneg_left (by linarith [geom_three_inv_sum_le j]) hWj_nn
        _ = (3 / 2 : ℝ) * Wj := by ring
    have hWj_bound : Wj ≤ (4 / 3 : ℝ) * (prefixCount B x : ℝ) ^ (h - 1) := by
      have hBx_pos : (0 : ℝ) < (prefixCount B x : ℝ) := by exact_mod_cast hBx1
      have hBwj_real : (prefixCount B ((seq (j + 1)).w : ℝ) + 1 : ℝ) ≤
          (prefixCount B x + Kδ + 2 : ℝ) := by
        exact_mod_cast hBwj
      have hWj_le1 : Wj ≤ (prefixCount B x + Kδ + 2 : ℝ) ^ (h - 1) := by
        dsimp [Wj]
        exact pow_le_pow_left₀ (by positivity) hBwj_real (h - 1)
      have hfac : (prefixCount B x + Kδ + 2 : ℝ) =
          (prefixCount B x : ℝ) * (1 + (Kδ + 2 : ℝ) / (prefixCount B x : ℝ)) := by
        field_simp [ne_of_gt hBx_pos]
        ring
      calc Wj ≤ (prefixCount B x + Kδ + 2 : ℝ) ^ (h - 1) := hWj_le1
        _ = (prefixCount B x : ℝ) ^ (h - 1) *
              (1 + (Kδ + 2 : ℝ) / (prefixCount B x : ℝ)) ^ (h - 1) := by
            rw [hfac, mul_pow]
        _ ≤ (prefixCount B x : ℝ) ^ (h - 1) * (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = (4 / 3 : ℝ) * (prefixCount B x : ℝ) ^ (h - 1) := by ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hIx
    rw [hIx, Finset.sum_empty, Nat.le_zero] at hcnt_le_sum
    rw [hcnt_le_sum, Nat.cast_zero]
    positivity

/-- **Erdős–Nathanson Pruning Lemma (`\label{lem1}`, Erdős–Nathanson 1988, Theorem 1)**:
Given `ErdosNathansonHypotheses h B C b δ` together with cofinality of `c ∉ E` in branch `(4)(a)`,
there exists `C' ⊆ C` such that `B ∪ C'` is a minimal asymptotic basis of order `h`,
`(C \ C')(x) ≤ 2 B(x)^{h - 1}` for all sufficiently large `x`, and `d(C \ C') = 0` whenever
`B(x) = O(log x)`. -/
theorem erdos_nathanson_pruning {h : ℕ} {B C : Set ℕ} {b : ℕ → ℕ} {δ : ℝ}
    (hyp : ErdosNathansonHypotheses h B C b δ)
    (hcond4_cofinal : ∀ b₁ ∈ B, ∀ E : Finset ℕ, ∀ W₀ : ℕ, ∃ w : ℕ, W₀ ≤ w ∧
      ((∃ (bTail : Fin (h - 2) → ℕ) (c : ℕ),
          (∀ i, bTail i ∈ B) ∧ c ∈ C ∧ (c : ℕ) ∉ E ∧ w = b₁ + (∑ i, bTail i) + c ∧
          w ∈ uniqueCSummandSet h (B ∪ C) C \ h • B ∧
          ∀ c' ∈ omegaSet h B C w \ {c}, δ * (w : ℝ) < (c' : ℝ)) ∨
       (∃ (bTail : Fin (h - 1) → ℕ),
          (∀ i, bTail i ∈ B) ∧ w = b₁ + (∑ i, bTail i) ∧
          w ∈ uniqueCSummandSet h (B ∪ C) C ∧
          ∀ c' ∈ omegaSet h B C w, δ * (w : ℝ) < (c' : ℝ)))) :
    ∃ C' : Set ℕ, C' ⊆ C ∧ (B ∪ C').IsMinAsymptoticBasisOfOrder h ∧
      (∀ᶠ x : ℝ in Filter.atTop,
        (prefixCount (C \ C') x : ℝ) ≤ 2 * (prefixCount B x : ℝ) ^ (h - 1)) ∧
      ((∃ C₀ > 0, ∀ᶠ x : ℝ in Filter.atTop,
        (prefixCount B x : ℝ) ≤ C₀ * Real.log x) →
        ProbabilityTheory.HasAsymptoticDensity (C \ C') 0) := by
  classical
  have hinit := exists_init_pruningState hyp
  let s₀ := Classical.choose hinit
  have hs₀ := Classical.choose_spec hinit
  let step := fun k (s : PruningState h B C) ↦
    Classical.choose (exists_next_pruningState hyp hcond4_cofinal k s)
  let seq : ℕ → PruningState h B C := Nat.rec s₀ step
  have hstep : ∀ k : ℕ, pruningStepProp δ k (seq k) (seq (k + 1)) := fun k ↦
    Classical.choose_spec (exists_next_pruningState hyp hcond4_cofinal k (seq k))
  let C' : Set ℕ := C \ ⋃ k : ℕ, ((seq k).E : Set ℕ)
  obtain ⟨hC'C, hmin'⟩ := pruningSeq_isMinBasis hyp seq hstep
  have hbound_ev := pruningSeq_counting_bound hyp seq hs₀.1 hstep
  refine ⟨C', hC'C, hmin', hbound_ev, fun _ ↦ ?_⟩
  rw [hasAsymptoticDensity_iff_tendsto_prefixCount_div]
  have hpow_zero := tendsto_prefixCount_B_pow_div_zero hyp.hh hyp.hb_lacunary (h - 1)
  rw [hyp.hb_range] at hpow_zero
  have hpow2 : Filter.Tendsto (fun x : ℝ ↦ 2 * (((prefixCount B x + 1 : ℝ) ^ (h - 1)) / x))
      Filter.atTop (𝓝 0) := by
    simpa using hpow_zero.const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow2 ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hbound_ev] with x hx hbx
    refine (div_le_div_of_nonneg_right (hbx.trans ?_) (le_of_lt hx)).trans_eq (mul_div_assoc _ _ _)
    gcongr
    linarith

end PruningConstruction

end Papers.arxiv_2609_08706

end
