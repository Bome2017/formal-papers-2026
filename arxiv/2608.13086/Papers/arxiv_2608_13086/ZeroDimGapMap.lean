module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Papers.arxiv_2608_13086.RealSubspaces
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.OrdConnectedComponent
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gap-Interval Decomposition and $n$-Map for $0$-Dimensional Closed Subspaces of $(-1, 1)$

This module formalizes the interval decomposition of $(-1, 1) \setminus X$, Lemma `n-map`, and
Lemma `lem-0-dim-closed` from Section 8 of Yang and Wu ("Axioms of Continuous Separation", §8,
L1547–1569), used to establish $CT_3$ and $CT_4 \iff \text{compact}$ in
`ZeroDimRealSubspaces.lean`.

## Main declarations

- `Papers.arxiv_2608_13086.exists_gap_intervals_of_zeroDim_closed_Ioo`: countable pairwise
  disjoint non-increasing-length interval decomposition of $(-1, 1) \setminus X$.
- `Papers.arxiv_2608_13086.exists_gap_index_of_zeroDim_closed_Ioo`,
  `Papers.arxiv_2608_13086.isLocallyConstant_gapIndex`: Lemma `n-map`.
- `Papers.arxiv_2608_13086.exists_continuous_zeroDimClosedIoo_t2Split`,
  `Papers.arxiv_2608_13086.exists_continuous_zeroDimClosedIoo_ct2Map`: Lemma `lem-0-dim-closed`.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - §8 (L1547–1549): `exists_gap_intervals_of_zeroDim_closed_Ioo`.
  - Lemma `n-map` (L1551–1556): `exists_gap_index_of_zeroDim_closed_Ioo`,
    `isLocallyConstant_gapIndex`.
  - Lemma `lem-0-dim-closed` (L1560–1569):
    `exists_continuous_zeroDimClosedIoo_t2Split`, `exists_continuous_zeroDimClosedIoo_ct2Map`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology

/-! ### Open Complement in $(-1, 1)$ and $0$-Dimensional Interval Separation -/

section Helpers

private lemma isOpen_Ioo_sdiff {X : Set ℝ}
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X)) :
    IsOpen (Set.Ioo (-1 : ℝ) 1 \ X) := by
  have heq : Subtype.val '' ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X)ᶜ =
      Set.Ioo (-1 : ℝ) 1 \ X := by
    ext t
    constructor
    · rintro ⟨⟨t, ht⟩, hnt, rfl⟩
      exact ⟨ht, hnt⟩
    · rintro ⟨ht, hnt⟩
      exact ⟨⟨t, ht⟩, hnt, rfl⟩
  rw [← heq]
  exact isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap _ hXclosed.isOpen_compl

private lemma exists_not_mem_Ioo_of_zeroDim {X : Set ℝ} [ZeroDimensionalSpace X]
    {x y : X} (hxy : (x : ℝ) < y) :
    ∃ z ∈ Set.Ioo (x : ℝ) y, z ∉ X := by
  by_contra hsub
  push Not at hsub
  have hIcc : Set.Icc (x : ℝ) y ⊆ X := fun z ⟨hxz, hzy⟩ ↦ by
    rcases eq_or_lt_of_le hxz with rfl | hxz'
    · exact x.2
    rcases eq_or_lt_of_le hzy with rfl | hzy'
    · exact y.2
    exact hsub z ⟨hxz', hzy'⟩
  have hne : x ≠ y := fun h ↦ hxy.ne (congrArg Subtype.val h)
  obtain ⟨V, hVclopen, hxV, hVsub⟩ :=
    exists_isClopen_mem_of_isOpen isClosed_singleton.isOpen_compl
      (show x ∈ ({y} : Set X)ᶜ from hne)
  let f : Set.Icc (x : ℝ) y → X := fun t ↦ ⟨t.1, hIcc t.2⟩
  have hfcont : Continuous f := Continuous.subtype_mk continuous_subtype_val _
  have hpre : PreconnectedSpace (Set.Icc (x : ℝ) y) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  rcases (@isClopen_iff _ _ hpre (f ⁻¹' V)).mp (hVclopen.preimage hfcont) with h0 | h1
  · have hmem : (⟨x.1, left_mem_Icc.mpr hxy.le⟩ : Set.Icc (x : ℝ) y) ∈ f ⁻¹' V := hxV
    rw [h0] at hmem
    exact hmem
  · have hmem : (⟨y.1, right_mem_Icc.mpr hxy.le⟩ : Set.Icc (x : ℝ) y) ∈ f ⁻¹' V := by
      rw [h1]; exact trivial
    exact hVsub hmem rfl

end Helpers

/-! ### Disjoint Decreasing Interval Decomposition of $(-1, 1) \setminus X$ -/

section GapDecomposition

private lemma ordConnectedComponent_eq_Ioo {U : Set ℝ} (hU : IsOpen U)
    (hUsub : U ⊆ Set.Ioo (-1 : ℝ) 1) {z : ℝ} (hz : z ∈ U) :
    let C := Set.ordConnectedComponent U z;
    -1 ≤ sInf C ∧ sInf C < z ∧ z < sSup C ∧ sSup C ≤ 1 ∧ C = Set.Ioo (sInf C) (sSup C) := by
  intro C
  have hCne : C.Nonempty := ⟨z, Set.self_mem_ordConnectedComponent.mpr hz⟩
  have hCsub : C ⊆ Set.Ioo (-1 : ℝ) 1 := Set.ordConnectedComponent_subset.trans hUsub
  have hCbddB : BddBelow C := ⟨-1, fun _ hw ↦ (hCsub hw).1.le⟩
  have hCbddA : BddAbove C := ⟨1, fun _ hw ↦ (hCsub hw).2.le⟩
  have hInf_ge : -1 ≤ sInf C := le_csInf hCne fun _ hw ↦ (hCsub hw).1.le
  have hSup_le : sSup C ≤ 1 := csSup_le hCne fun _ hw ↦ (hCsub hw).2.le
  obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp hU z hz
  have hIcc_sub : Set.Icc (z - ε / 2) (z + ε / 2) ⊆ U := fun w ⟨h1, h2⟩ ↦
    hεball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
  have hz_mem : z ∈ Set.Icc (z - ε / 2) (z + ε / 2) := ⟨by linarith, by linarith⟩
  have hsubC : Set.Icc (z - ε / 2) (z + ε / 2) ⊆ C :=
    Set.subset_ordConnectedComponent hz_mem hIcc_sub
  have hInf_lt : sInf C < z :=
    (csInf_le hCbddB (hsubC ⟨le_rfl, by linarith⟩)).trans_lt (by linarith)
  have hz_lt_Sup : z < sSup C :=
    (by linarith : z < z + ε / 2).trans_le (le_csSup hCbddA (hsubC ⟨by linarith, le_rfl⟩))
  have hCeq : C = Set.Ioo (sInf C) (sSup C) := by
    ext w
    constructor
    · intro hw
      have hwU : w ∈ U := Set.ordConnectedComponent_subset hw
      obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hU w hwU
      have hIcc_w : Set.Icc (w - δ / 2) (w + δ / 2) ⊆ U := fun t ⟨h1, h2⟩ ↦
        hδball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
      have hw_mem : w ∈ Set.Icc (w - δ / 2) (w + δ / 2) := ⟨by linarith, by linarith⟩
      have hw_left : w - δ / 2 ∈ C := Set.mem_ordConnectedComponent_trans hw
        (Set.subset_ordConnectedComponent hw_mem hIcc_w ⟨le_rfl, by linarith⟩)
      have hw_right : w + δ / 2 ∈ C := Set.mem_ordConnectedComponent_trans hw
        (Set.subset_ordConnectedComponent hw_mem hIcc_w ⟨by linarith, le_rfl⟩)
      exact ⟨(csInf_le hCbddB hw_left).trans_lt (by linarith),
        (by linarith : w < w + δ / 2).trans_le (le_csSup hCbddA hw_right)⟩
    · rintro ⟨hw1, hw2⟩
      obtain ⟨u, huC, huw⟩ := (csInf_lt_iff hCbddB hCne).mp hw1
      obtain ⟨v, hvC, hwv⟩ := (lt_csSup_iff hCbddA hCne).mp hw2
      exact (inferInstance : Set.OrdConnected C).out huC hvC ⟨huw.le, hwv.le⟩
  exact ⟨hInf_ge, hInf_lt, hz_lt_Sup, hSup_le, hCeq⟩

private lemma finite_disjoint_interval_sum_le :
    ∀ n : ℕ, ∀ (S : Finset (ℝ × ℝ)), S.card = n → ∀ L R : ℝ, L ≤ R →
      (∀ p ∈ S, L ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ R) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1) →
      ∑ p ∈ S, (p.2 - p.1) ≤ R - L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard L R hLR hbounds hdisj
    by_cases hSne : S.Nonempty
    · obtain ⟨m, hmS, hmMin⟩ := S.exists_min_image Prod.fst hSne
      obtain ⟨hLm, hmm, hmR⟩ := hbounds m hmS
      have hm_le_erase : ∀ p ∈ S.erase m, m.2 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ R := by
        intro p hp
        have hpS := Finset.mem_of_mem_erase hp
        have hne : p ≠ m := Finset.ne_of_mem_erase hp
        obtain ⟨_, hpp, hpR⟩ := hbounds p hpS
        have hmp : m.1 ≤ p.1 := hmMin p hpS
        have hm2p : m.2 ≤ p.1 := by
          rcases hdisj m hmS p hpS hne.symm with h | h
          · exact h
          · exfalso; linarith
        exact ⟨hm2p, hpp, hpR⟩
      have hcard_lt : (S.erase m).card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hmS
      have hsub_sum := ih (S.erase m).card hcard_lt (S.erase m) rfl m.2 R hmR hm_le_erase
        fun p hp q hq hpq ↦ hdisj p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hpq
      rw [← Finset.add_sum_erase S (fun p ↦ p.2 - p.1) hmS]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
      linarith

private lemma disjoint_Ioo_endpoints {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (hdisj : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)) : b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra h
  push Not at h
  let m := (max a₁ a₂ + min b₁ b₂) / 2
  have hmax_lt_min : max a₁ a₂ < min b₁ b₂ := max_lt (lt_min h1 h.2) (lt_min h.1 h2)
  have hm_lo : max a₁ a₂ < m := by dsimp [m]; linarith
  have hm_hi : m < min b₁ b₂ := by dsimp [m]; linarith
  have hm1 : m ∈ Set.Ioo a₁ b₁ :=
    ⟨(le_max_left a₁ a₂).trans_lt hm_lo, hm_hi.trans_le (min_le_left b₁ b₂)⟩
  have hm2 : m ∈ Set.Ioo a₂ b₂ :=
    ⟨(le_max_right a₁ a₂).trans_lt hm_lo, hm_hi.trans_le (min_le_right b₁ b₂)⟩
  exact Set.disjoint_left.mp hdisj hm1 hm2

private noncomputable def compLen (C : Set ℝ) : ℝ := sSup C - sInf C

private lemma comp_sum_le_two {U : Set ℝ} (hU : IsOpen U) (hUsub : U ⊆ Set.Ioo (-1 : ℝ) 1)
    (F : Finset {C : Set ℝ // ∃ z ∈ U, C = Set.ordConnectedComponent U z}) :
    ∑ C ∈ F, compLen C.1 ≤ 2 := by
  classical
  let toPair : {C : Set ℝ // ∃ z ∈ U, C = Set.ordConnectedComponent U z} → ℝ × ℝ :=
    fun C ↦ (sInf C.1, sSup C.1)
  have hinj : Function.Injective toPair := by
    rintro ⟨C₁, z₁, hz₁, hC₁⟩ ⟨C₂, z₂, hz₂, hC₂⟩ hEq
    have h1 := ordConnectedComponent_eq_Ioo hU hUsub hz₁
    have h2 := ordConnectedComponent_eq_Ioo hU hUsub hz₂
    have heq1 : sInf C₁ = sInf C₂ := congrArg Prod.fst hEq
    have heq2 : sSup C₁ = sSup C₂ := congrArg Prod.snd hEq
    refine Subtype.ext ?_
    dsimp only
    rw [hC₁, hC₂, h1.2.2.2.2, h2.2.2.2.2, ← hC₁, ← hC₂, heq1, heq2]
  have hsum_eq : ∑ C ∈ F, compLen C.1 = ∑ p ∈ F.image toPair, (p.2 - p.1) := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]; rfl
  rw [hsum_eq]
  have hle : ∑ p ∈ F.image toPair, (p.2 - p.1) ≤ 1 - (-1 : ℝ) := by
    refine finite_disjoint_interval_sum_le (F.image toPair).card (F.image toPair) rfl (-1) 1
      (by norm_num) ?_ ?_
    · intro p hp
      obtain ⟨⟨C, z, hz, hC⟩, _, rfl⟩ := Finset.mem_image.mp hp
      have h := ordConnectedComponent_eq_Ioo hU hUsub hz
      dsimp only [toPair]
      rw [hC]
      exact ⟨h.1, h.2.1.trans h.2.2.1, h.2.2.2.1⟩
    · intro p hp q hq hpq
      obtain ⟨⟨C₁, z₁, hz₁, hC₁⟩, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨C₂, z₂, hz₂, hC₂⟩, _, rfl⟩ := Finset.mem_image.mp hq
      have h1 := ordConnectedComponent_eq_Ioo hU hUsub hz₁
      have h2 := ordConnectedComponent_eq_Ioo hU hUsub hz₂
      have hneC : Set.ordConnectedComponent U z₁ ≠ Set.ordConnectedComponent U z₂ :=
        fun h ↦ hpq (by dsimp only [toPair]; rw [hC₁, hC₂, h])
      have hdisjC : Disjoint (Set.ordConnectedComponent U z₁) (Set.ordConnectedComponent U z₂) :=
        Set.disjoint_left.mpr fun w hw1 hw2 ↦ hneC (by
          rw [Set.ordConnectedComponent_eq (Set.mem_ordConnectedComponent.mp hw1),
            ← Set.ordConnectedComponent_eq (Set.mem_ordConnectedComponent.mp hw2)])
      rw [h1.2.2.2.2, h2.2.2.2.2] at hdisjC
      dsimp only [toPair]
      rw [hC₁, hC₂]
      exact disjoint_Ioo_endpoints (h1.2.1.trans h1.2.2.1) (h2.2.1.trans h2.2.2.1) hdisjC
  linarith

private lemma finite_comp_len_ge {U : Set ℝ} (hU : IsOpen U) (hUsub : U ⊆ Set.Ioo (-1 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    {C : {C : Set ℝ // ∃ z ∈ U, C = Set.ordConnectedComponent U z} | δ ≤ compLen C.1}.Finite := by
  by_contra hinf
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf k
  have h1 : (k : ℝ) * δ ≤ ∑ C ∈ F, compLen C.1 := by
    calc (k : ℝ) * δ = ∑ _ ∈ F, δ := by rw [Finset.sum_const, nsmul_eq_mul, hFcard]
      _ ≤ ∑ C ∈ F, compLen C.1 := Finset.sum_le_sum fun C hC ↦ hFsub hC
  have h2 : ∑ C ∈ F, compLen C.1 ≤ 2 := comp_sum_le_two hU hUsub F
  have h3 : 2 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
  linarith

private lemma exists_max_compLen {U : Set ℝ} (hU : IsOpen U) (hUsub : U ⊆ Set.Ioo (-1 : ℝ) 1)
    {A : Set {C : Set ℝ // ∃ z ∈ U, C = Set.ordConnectedComponent U z}} (hAne : A.Nonempty) :
    ∃ Cmax ∈ A, ∀ C ∈ A, compLen C.1 ≤ compLen Cmax.1 := by
  classical
  obtain ⟨C₀, hC₀A⟩ := hAne
  obtain ⟨z₀, hz₀, hC₀eq⟩ := C₀.2
  have hlen₀ : 0 < compLen C₀.1 := by
    have h := ordConnectedComponent_eq_Ioo hU hUsub hz₀
    rw [hC₀eq]; exact sub_pos.mpr (h.2.1.trans h.2.2.1)
  let B : Set {C : Set ℝ // ∃ z ∈ U, C = Set.ordConnectedComponent U z} :=
    {C ∈ A | compLen C₀.1 ≤ compLen C.1}
  have hBfin : B.Finite := (finite_comp_len_ge hU hUsub hlen₀).subset fun _ h ↦ h.2
  have hBne : hBfin.toFinset.Nonempty := ⟨C₀, hBfin.mem_toFinset.mpr ⟨hC₀A, le_rfl⟩⟩
  obtain ⟨Cmax, hCmaxB, hCmax⟩ := hBfin.toFinset.exists_max_image (fun C ↦ compLen C.1) hBne
  have hCmax' := hBfin.mem_toFinset.mp hCmaxB
  refine ⟨Cmax, hCmax'.1, fun C hCA ↦ ?_⟩
  by_cases hle : compLen C₀.1 ≤ compLen C.1
  · exact hCmax C (hBfin.mem_toFinset.mpr ⟨hCA, hle⟩)
  · exact (not_le.mp hle).le.trans hCmax'.2

/-- Existence of a countable pairwise disjoint decreasing-length open-interval decomposition
$(-1, 1) \setminus X = \bigcup_{n \in \mathbb{N}} (a_n, b_n)$ (with empty intervals $(0, 0)$ when
only finitely many components occur) for any closed subspace $X$ of $(-1, 1)$. -/
theorem exists_gap_intervals_of_zeroDim_closed_Ioo (X : Set ℝ)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X)) :
    ∃ a b : ℕ → ℝ,
      Set.Ioo (-1 : ℝ) 1 \ X = (⋃ n : ℕ, Set.Ioo (a n) (b n)) ∧
        Pairwise (fun m n ↦ Disjoint (Set.Ioo (a m) (b m)) (Set.Ioo (a n) (b n))) ∧
        (∀ m n : ℕ, m < n → b n - a n ≤ b m - a m) := by
  classical
  let U : Set ℝ := Set.Ioo (-1 : ℝ) 1 \ X
  have hUopen : IsOpen U := isOpen_Ioo_sdiff hXclosed
  have hUsub : U ⊆ Set.Ioo (-1 : ℝ) 1 := Set.sdiff_subset
  let Comp := {C : Set ℝ // ∃ z ∈ U, C = Set.ordConnectedComponent U z}
  let nextComp : Finset Comp → Option Comp := fun seen ↦
    if h : ({C : Comp | C ∉ seen}).Nonempty then
      some (exists_max_compLen hUopen hUsub h).choose
    else none
  let prefixFinset : ℕ → Finset Comp :=
    Nat.rec ∅ fun _ prev ↦
      match nextComp prev with
      | none => prev
      | some C => insert C prev
  have hprefix_succ : ∀ k : ℕ, prefixFinset (k + 1) =
      match nextComp (prefixFinset k) with
      | none => prefixFinset k
      | some C => insert C (prefixFinset k) := fun _ ↦ rfl
  let seq : ℕ → Option Comp := fun n ↦ nextComp (prefixFinset n)
  have hprefix_mono : ∀ m n : ℕ, m ≤ n → prefixFinset m ⊆ prefixFinset n := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | @step k _ ih =>
      refine ih.trans ?_
      rw [hprefix_succ k]
      cases h : nextComp (prefixFinset k) with
      | none => exact Finset.Subset.rfl
      | some C => exact Finset.subset_insert C _
  have hseq_mem_succ : ∀ n C, seq n = some C → C ∈ prefixFinset (n + 1) := fun n C h ↦ by
    have h' : nextComp (prefixFinset n) = some C := h
    rw [hprefix_succ n, h']
    exact Finset.mem_insert_self C _
  have hseq_notMem : ∀ n C, seq n = some C → C ∉ prefixFinset n := fun n C h ↦ by
    dsimp only [seq, nextComp] at h
    split_ifs at h with hne
    cases h
    exact (exists_max_compLen hUopen hUsub hne).choose_spec.1
  have hseq_max : ∀ n C, seq n = some C → ∀ D, D ∉ prefixFinset n → compLen D.1 ≤ compLen C.1 :=
    fun n C h D hD ↦ by
      dsimp only [seq, nextComp] at h
      split_ifs at h with hne
      cases h
      exact (exists_max_compLen hUopen hUsub hne).choose_spec.2 D hD
  have hseq_prev : ∀ m n C, m < n → seq n = some C →
      ∃ D, seq m = some D ∧ compLen C.1 ≤ compLen D.1 := by
    intro m n C hmn hn
    have hCnot : C ∉ prefixFinset m := fun hmem ↦
      hseq_notMem n C hn (hprefix_mono m n hmn.le hmem)
    have hne : ({D : Comp | D ∉ prefixFinset m}).Nonempty := ⟨C, hCnot⟩
    have hm : ∃ D, seq m = some D := by
      dsimp only [seq, nextComp]
      split_ifs
      exact ⟨_, rfl⟩
    obtain ⟨D, hD⟩ := hm
    exact ⟨D, hD, hseq_max m D hD C hCnot⟩
  have hseq_inj : ∀ m n C D, m < n → seq m = some C → seq n = some D → C ≠ D := by
    intro m n C D hmn hm hn hCD
    subst hCD
    exact hseq_notMem n C hn (hprefix_mono (m + 1) n hmn (hseq_mem_succ m C hm))
  have hseq_surj : ∀ C : Comp, ∃ n, seq n = some C := by
    intro C
    by_contra hmiss
    push Not at hmiss
    obtain ⟨z, hz, hCeq⟩ := C.2
    have hlenC : 0 < compLen C.1 := by
      have h := ordConnectedComponent_eq_Ioo hUopen hUsub hz
      rw [hCeq]; exact sub_pos.mpr (h.2.1.trans h.2.2.1)
    have hnotMem : ∀ k : ℕ, C ∉ prefixFinset k := by
      intro k
      induction k with
      | zero => exact Finset.notMem_empty C
      | succ k ih =>
        rw [hprefix_succ k]
        cases h : nextComp (prefixFinset k) with
        | none => exact ih
        | some D =>
          rw [Finset.mem_insert]
          rintro (rfl | hmem)
          · exact hmiss k h
          · exact ih hmem
    have hfn : ∀ k : ℕ, ∃ D : Comp, seq k = some D ∧ compLen C.1 ≤ compLen D.1 := fun k ↦ by
      have hne : ({D : Comp | D ∉ prefixFinset k}).Nonempty := ⟨C, hnotMem k⟩
      have hk : ∃ D, seq k = some D := by
        dsimp only [seq, nextComp]
        split_ifs
        exact ⟨_, rfl⟩
      obtain ⟨D, hD⟩ := hk
      exact ⟨D, hD, hseq_max k D hD C (hnotMem k)⟩
    let D_of : ℕ → Comp := fun k ↦ (hfn k).choose
    have hD_spec : ∀ k : ℕ, seq k = some (D_of k) ∧ compLen C.1 ≤ compLen (D_of k).1 :=
      fun k ↦ (hfn k).choose_spec
    have hBfin : ({D : Comp | compLen C.1 ≤ compLen D.1}).Finite :=
      finite_comp_len_ge hUopen hUsub hlenC
    let Bfin := hBfin.toFinset
    have hD_inj : Function.Injective D_of := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij (hseq_inj i j _ _ hlt (hD_spec i).1 (hD_spec j).1)
      · rfl
      · exact absurd hij.symm (hseq_inj j i _ _ hgt (hD_spec j).1 (hD_spec i).1)
    have hsub : (Finset.range (Bfin.card + 1)).image D_of ⊆ Bfin := by
      intro D hD
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hD
      exact hBfin.mem_toFinset.mpr (hD_spec k).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hD_inj, Finset.card_range] at hcard
    omega
  let a : ℕ → ℝ := fun n ↦ match seq n with | some C => sInf C.1 | none => 0
  let b : ℕ → ℝ := fun n ↦ match seq n with | some C => sSup C.1 | none => 0
  have ha_eq : ∀ n C, seq n = some C → Set.Ioo (a n) (b n) = C.1 := fun n C h ↦ by
    dsimp only [a, b]; rw [h]; dsimp only
    obtain ⟨z, hz, hCeq⟩ := C.2
    have hIoo := ordConnectedComponent_eq_Ioo hUopen hUsub hz
    rw [hCeq]; exact hIoo.2.2.2.2.symm
  have ha_len : ∀ n C, seq n = some C → b n - a n = compLen C.1 := fun n C h ↦ by
    dsimp only [a, b]; rw [h]; rfl
  have ha_le : ∀ n, a n ≤ b n := fun n ↦ by
    cases h : seq n with
    | none => dsimp only [a, b]; rw [h]
    | some C =>
      dsimp only [a, b]; rw [h]; dsimp only
      obtain ⟨z, hz, hCeq⟩ := C.2
      have hIoo := ordConnectedComponent_eq_Ioo hUopen hUsub hz
      rw [hCeq]; exact (hIoo.2.1.trans hIoo.2.2.1).le
  refine ⟨a, b, ?_, ?_, ?_⟩
  · ext z
    simp only [mem_iUnion, mem_Ioo]
    constructor
    · intro hzU
      let C : Comp := ⟨Set.ordConnectedComponent U z, z, hzU, rfl⟩
      obtain ⟨n, hn⟩ := hseq_surj C
      refine ⟨n, ?_⟩
      rw [← mem_Ioo, ha_eq n C hn]
      exact Set.self_mem_ordConnectedComponent.mpr hzU
    · rintro ⟨n, hza, hzb⟩
      cases h : seq n with
      | none => dsimp only [a, b] at hza hzb; rw [h] at hza hzb; linarith
      | some C =>
        have hzC : z ∈ C.1 := by rw [← ha_eq n C h]; exact ⟨hza, hzb⟩
        obtain ⟨w, _, hCeq⟩ := C.2
        rw [hCeq] at hzC
        exact Set.ordConnectedComponent_subset hzC
  · have hdisj_lt : ∀ m n, m < n → Disjoint (Set.Ioo (a m) (b m)) (Set.Ioo (a n) (b n)) := by
      intro m n hlt
      cases hn : seq n with
      | none =>
        have hIoo : Set.Ioo (a n) (b n) = ∅ := by dsimp only [a, b]; rw [hn]; simp
        rw [hIoo]; exact disjoint_bot_right
      | some C =>
        obtain ⟨D, hm, _⟩ := hseq_prev m n C hlt hn
        have hCD : D ≠ C := hseq_inj m n D C hlt hm hn
        rw [ha_eq m D hm, ha_eq n C hn]
        obtain ⟨z₁, _, hDeq⟩ := D.2
        obtain ⟨z₂, _, hCeq⟩ := C.2
        exact Set.disjoint_left.mpr fun w hw1 hw2 ↦ hCD (Subtype.ext (by
          rw [hDeq] at hw1 ⊢
          rw [hCeq] at hw2 ⊢
          rw [Set.ordConnectedComponent_eq (Set.mem_ordConnectedComponent.mp hw1),
            ← Set.ordConnectedComponent_eq (Set.mem_ordConnectedComponent.mp hw2)]))
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hdisj_lt m n hlt
    · exact (hdisj_lt n m hgt).symm
  · intro m n hmn
    cases hn : seq n with
    | none =>
      have h0 : b n - a n = 0 := by dsimp only [a, b]; rw [hn]; ring
      rw [h0]; exact sub_nonneg.mpr (ha_le m)
    | some C =>
      obtain ⟨D, hm, hlen⟩ := hseq_prev m n C hmn hn
      rw [ha_len m D hm, ha_len n C hn]
      exact hlen

end GapDecomposition

/-! ### Lemma `n-map` and Lemma `lem-0-dim-closed` -/

section GapMapAndT2

/-- Existence part of Lemma `n-map`: for every $(x, y) \in \mathcal{T}_2^d(X)$, there is some
interval $(a_n, b_n)$ in the decomposition with $x \le a_n < b_n \le y$. -/
theorem exists_gap_index_of_zeroDim_closed_Ioo {X : Set ℝ} [ZeroDimensionalSpace X]
    {a b : ℕ → ℝ} (huniv : Set.Ioo (-1 : ℝ) 1 \ X = ⋃ n : ℕ, Set.Ioo (a n) (b n))
    (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1) (p : OrdT2dReal X) :
    ∃ n : ℕ, (p.1.1 : ℝ) ≤ a n ∧ a n < b n ∧ b n ≤ p.1.2 := by
  obtain ⟨z, ⟨hx, hy⟩, hzX⟩ := exists_not_mem_Ioo_of_zeroDim (mem_ordT2dReal_iff.mp p.2)
  have hzU : z ∈ Set.Ioo (-1 : ℝ) 1 \ X :=
    ⟨⟨(hXsub p.1.1.2).1.trans hx, hy.trans (hXsub p.1.2.2).2⟩, hzX⟩
  rw [huniv] at hzU
  obtain ⟨n, hzIoo⟩ := Set.mem_iUnion.mp hzU
  have han : (p.1.1 : ℝ) ≤ a n := by
    by_contra hlt
    have hmem : (p.1.1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 \ X := by
      rw [huniv]; exact Set.mem_iUnion.mpr ⟨n, not_le.mp hlt, hx.trans hzIoo.2⟩
    exact hmem.2 p.1.1.2
  have hbn : b n ≤ p.1.2 := by
    by_contra hlt
    have hmem : (p.1.2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 \ X := by
      rw [huniv]; exact Set.mem_iUnion.mpr ⟨n, hzIoo.1.trans hy, not_le.mp hlt⟩
    exact hmem.2 p.1.2.2
  exact ⟨n, han, hzIoo.1.trans hzIoo.2, hbn⟩

/-- Lemma `n-map`: the minimal gap-interval index $n(x, y)$ on $\mathcal{T}_2^d(X)$ is
locally constant (and in particular continuous). -/
theorem isLocallyConstant_gapIndex {X : Set ℝ} [ZeroDimensionalSpace X]
    {a b : ℕ → ℝ} (huniv : Set.Ioo (-1 : ℝ) 1 \ X = ⋃ n : ℕ, Set.Ioo (a n) (b n))
    (hmono : ∀ m n : ℕ, m < n → b n - a n ≤ b m - a m)
    (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1) :
    let hex := exists_gap_index_of_zeroDim_closed_Ioo huniv hXsub
    IsLocallyConstant (fun p : OrdT2dReal X ↦ Nat.find (hex p)) := by
  classical
  intro hex
  rw [IsLocallyConstant.iff_exists_open]
  intro p₀
  let idx : OrdT2dReal X → ℕ := fun p ↦ Nat.find (hex p)
  let n₀ : ℕ := idx p₀
  obtain ⟨ha₀, hlt₀, hb₀⟩ := Nat.find_spec (hex p₀)
  let δ : ℝ := b n₀ - a n₀
  have hδ : 0 < δ := sub_pos.mpr hlt₀
  let f1 : OrdT2dReal X → ℝ := fun p ↦ (p.1.1 : ℝ)
  let f2 : OrdT2dReal X → ℝ := fun p ↦ (p.1.2 : ℝ)
  have hf1 : Continuous f1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hf2 : Continuous f2 :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  let W : Set (OrdT2dReal X) :=
    {p | (p.1.1 : ℝ) ∈ Set.Ioo ((p₀.1.1 : ℝ) - δ) ((p₀.1.1 : ℝ) + δ) ∧
      (p.1.2 : ℝ) ∈ Set.Ioo ((p₀.1.2 : ℝ) - δ) ((p₀.1.2 : ℝ) + δ)}
  have hWopen : IsOpen W := (isOpen_Ioo.preimage hf1).inter (isOpen_Ioo.preimage hf2)
  have hp₀W : p₀ ∈ W := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨W, hWopen, hp₀W, fun p ⟨⟨hp1_lo, hp1_hi⟩, ⟨hp2_lo, hp2_hi⟩⟩ ↦ ?_⟩
  have hdisjX : ∀ m (x : X), (x : ℝ) ∉ Set.Ioo (a m) (b m) := fun m x hx ↦ by
    have hmem : (x : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 \ X := by
      rw [huniv]; exact Set.mem_iUnion.mpr ⟨m, hx⟩
    exact hmem.2 x.2
  have hn₀_sat : (p.1.1 : ℝ) ≤ a n₀ ∧ a n₀ < b n₀ ∧ b n₀ ≤ p.1.2 := by
    have hp1_lt : (p.1.1 : ℝ) < b n₀ := by linarith
    have hp2_gt : a n₀ < (p.1.2 : ℝ) := by linarith
    have h1 : (p.1.1 : ℝ) ≤ a n₀ := by
      by_contra hgt
      exact hdisjX n₀ p.1.1 ⟨not_le.mp hgt, hp1_lt⟩
    have h2 : b n₀ ≤ p.1.2 := by
      by_contra hlt
      exact hdisjX n₀ p.1.2 ⟨hp2_gt, not_le.mp hlt⟩
    exact ⟨h1, hlt₀, h2⟩
  have hle : idx p ≤ n₀ := Nat.find_min' (hex p) hn₀_sat
  refine le_antisymm hle ?_
  by_contra hlt
  have hm_lt : idx p < n₀ := not_le.mp hlt
  obtain ⟨ham, hm_lt', hbm⟩ := Nat.find_spec (hex p)
  have hlen : δ ≤ b (idx p) - a (idx p) := hmono (idx p) n₀ hm_lt
  have hnot₀ : ¬((p₀.1.1 : ℝ) ≤ a (idx p) ∧ b (idx p) ≤ p₀.1.2) := fun h ↦
    Nat.find_min (hex p₀) hm_lt ⟨h.1, hm_lt', h.2⟩
  rcases not_and_or.mp hnot₀ with h1 | h2
  · have ha_lt : a (idx p) < p₀.1.1 := not_le.mp h1
    have hb_le : b (idx p) ≤ p₀.1.1 := by
      by_contra hgt
      exact hdisjX (idx p) p₀.1.1 ⟨ha_lt, not_le.mp hgt⟩
    linarith
  · have hb_gt : (p₀.1.2 : ℝ) < b (idx p) := not_le.mp h2
    have ha_ge : (p₀.1.2 : ℝ) ≤ a (idx p) := by
      by_contra hlt'
      exact hdisjX (idx p) p₀.1.2 ⟨not_le.mp hlt', hb_gt⟩
    linarith

private lemma gapEndpoints_mem_X {X : Set ℝ} {a b : ℕ → ℝ}
    (huniv : Set.Ioo (-1 : ℝ) 1 \ X = ⋃ n : ℕ, Set.Ioo (a n) (b n))
    (hdisj : Pairwise (fun m n ↦ Disjoint (Set.Ioo (a m) (b m)) (Set.Ioo (a n) (b n))))
    (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1) {x y : X} {n : ℕ}
    (ha : (x : ℝ) ≤ a n) (hlt : a n < b n) (hb : b n ≤ y) :
    a n ∈ X ∧ b n ∈ X := by
  have haIoo : a n ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨(hXsub x.2).1.trans_le ha, lt_trans (hlt.trans_le hb) (hXsub y.2).2⟩
  have hbIoo : b n ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨(hXsub x.2).1.trans_le (ha.trans hlt.le), lt_of_le_of_lt hb (hXsub y.2).2⟩
  refine ⟨by_contra fun haX ↦ ?_, by_contra fun hbX ↦ ?_⟩
  · have hmem : a n ∈ Set.Ioo (-1 : ℝ) 1 \ X := ⟨haIoo, haX⟩
    rw [huniv] at hmem
    obtain ⟨m, hm1, hm2⟩ := Set.mem_iUnion.mp hmem
    have hne : m ≠ n := by rintro rfl; linarith
    let w := (a n + min (b m) (b n)) / 2
    have hlt_min : a n < min (b m) (b n) := lt_min hm2 hlt
    have hw_lo : a n < w := by dsimp [w]; linarith
    have hw_hi : w < min (b m) (b n) := by dsimp [w]; linarith
    have hw1 : w ∈ Set.Ioo (a m) (b m) :=
      ⟨hm1.trans hw_lo, hw_hi.trans_le (min_le_left _ _)⟩
    have hw2 : w ∈ Set.Ioo (a n) (b n) :=
      ⟨hw_lo, hw_hi.trans_le (min_le_right _ _)⟩
    exact Set.disjoint_left.mp (hdisj hne) hw1 hw2
  · have hmem : b n ∈ Set.Ioo (-1 : ℝ) 1 \ X := ⟨hbIoo, hbX⟩
    rw [huniv] at hmem
    obtain ⟨m, hm1, hm2⟩ := Set.mem_iUnion.mp hmem
    have hne : m ≠ n := by rintro rfl; linarith
    let w := (max (a m) (a n) + b n) / 2
    have hmax_lt : max (a m) (a n) < b n := max_lt hm1 hlt
    have hw_lo : max (a m) (a n) < w := by dsimp [w]; linarith
    have hw_hi : w < b n := by dsimp [w]; linarith
    have hw1 : w ∈ Set.Ioo (a m) (b m) :=
      ⟨(le_max_left _ _).trans_lt hw_lo, hw_hi.trans hm2⟩
    have hw2 : w ∈ Set.Ioo (a n) (b n) :=
      ⟨(le_max_right _ _).trans_lt hw_lo, hw_hi⟩
    exact Set.disjoint_left.mp (hdisj hne) hw1 hw2

/-- Lemma `lem-0-dim-closed` (first part): for every $0$-dimensional closed subspace $X$ of
$(-1, 1)$, there is a continuous map $f : \mathcal{T}_2^d(X) \to X^2$ with $x < f_1(x, y)$,
$f_2(x, y) < y$, and $([f_1(x, y), 1) \cap X) \cup ((-1, f_2(x, y)] \cap X) = X$. -/
theorem exists_continuous_zeroDimClosedIoo_t2Split (X : Set ℝ) (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X))
    [ZeroDimensionalSpace X] :
    ∃ f : OrdT2dReal X → X × X, Continuous f ∧ ∀ p : OrdT2dReal X,
      p.1.1 < (f p).1 ∧ (f p).2 < p.1.2 ∧
        ((Set.Ici (f p).1 : Set X) ∪ Set.Iic (f p).2 = Set.univ) := by
  classical
  obtain ⟨a, b, huniv, hdisj, hmono⟩ := exists_gap_intervals_of_zeroDim_closed_Ioo X hXclosed
  let hex := exists_gap_index_of_zeroDim_closed_Ioo huniv hXsub
  let idx : OrdT2dReal X → ℕ := fun p ↦ Nat.find (hex p)
  have hlc : IsLocallyConstant idx := isLocallyConstant_gapIndex huniv hmono hXsub
  have hab_mem : ∀ p : OrdT2dReal X, a (idx p) ∈ X ∧ b (idx p) ∈ X := fun p ↦
    let ⟨ha, hlt, hb⟩ := Nat.find_spec (hex p)
    gapEndpoints_mem_X huniv hdisj hXsub ha hlt hb
  let f : OrdT2dReal X → X × X := fun p ↦
    (⟨b (idx p), (hab_mem p).2⟩, ⟨a (idx p), (hab_mem p).1⟩)
  refine ⟨f, continuous_def.mpr fun U _ ↦ ?_, fun p ↦ ?_⟩
  · refine isOpen_iff_forall_mem_open.mpr fun p₀ hp₀ ↦ ?_
    obtain ⟨W, hWopen, hp₀W, hWconst⟩ := hlc.exists_open p₀
    refine ⟨W, fun p hp ↦ ?_, hWopen, hp₀W⟩
    have heq : f p = f p₀ := by ext <;> simp [f, hWconst p hp]
    change f p ∈ U
    rw [heq]; exact hp₀
  · obtain ⟨ha, hlt, hb⟩ := Nat.find_spec (hex p)
    refine ⟨ha.trans_lt hlt, hlt.trans_le hb, eq_univ_iff_forall.mpr fun z ↦ ?_⟩
    have hz_not : (z : ℝ) ∉ Set.Ioo (a (idx p)) (b (idx p)) := fun hmem ↦ by
      have hm : (z : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 \ X := by
        rw [huniv]; exact Set.mem_iUnion.mpr ⟨idx p, hmem⟩
      exact hm.2 z.2
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hz_not
    rcases hz_not with hza | hbz
    · exact Or.inr (show (z : ℝ) ≤ a (idx p) from hza)
    · exact Or.inl (show b (idx p) ≤ (z : ℝ) from hbz)

/-- Lemma `lem-0-dim-closed` (second part): for every $0$-dimensional closed subspace $X$ of
$(-1, 1)$, there exists a continuous $CT_2$-map on $\mathcal{T}_2^d(X)$ taking values in closed
upper and lower subsets of $X$. -/
theorem exists_continuous_zeroDimClosedIoo_ct2Map (X : Set ℝ) (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X))
    [ZeroDimensionalSpace X] :
    ∃ φ : OrdT2dReal X → VietorisCloseds X × VietorisCloseds X,
      Continuous φ ∧ ∀ p : OrdT2dReal X,
        ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧
          p.1.2 ∉ (φ p).2 ∧ IsUpperSet ((φ p).1 : Set X) ∧ IsLowerSet ((φ p).2 : Set X) := by
  obtain ⟨f, hfc, hfs⟩ := exists_continuous_zeroDimClosedIoo_t2Split X hXsub hXclosed
  refine ⟨fun p ↦ (realIci X (f p).1, realIic X (f p).2),
    ((continuous_realIci X).comp (continuous_fst.comp hfc)).prodMk
      ((continuous_realIic X).comp (continuous_snd.comp hfc)), fun p ↦ ?_⟩
  obtain ⟨h1, h2, hcov⟩ := hfs p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext z
    have hz := Set.eq_univ_iff_forall.mp hcov z
    simpa [mem_realIci_iff, mem_realIic_iff] using hz
  · simpa [SetLike.mem_coe, mem_realIci_iff] using not_le_of_gt h1
  · simpa [SetLike.mem_coe, mem_realIic_iff] using not_le_of_gt h2
  · intro _ _ hxy hx
    simp only [SetLike.mem_coe, mem_realIci_iff] at hx ⊢
    exact hx.trans hxy
  · intro _ _ hxy hx
    simp only [SetLike.mem_coe, mem_realIic_iff] at hx ⊢
    exact hxy.trans hx

end GapMapAndT2

end Papers.arxiv_2608_13086
