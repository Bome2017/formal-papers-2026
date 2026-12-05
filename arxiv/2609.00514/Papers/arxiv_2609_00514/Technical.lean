/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. Miller, "$n$-Scrambled Cantor Sets", arXiv:2609.00514 (2026-09-24),
https://arxiv.org/abs/2609.00514. Original paper copyright (c) 2026 B. Miller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.SetTheory.Descriptive.CantorEngelking
public import Papers.arxiv_2609_00514.Coding

import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
import PaperLib.SetTheory.Descriptive.GalvinPartition
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Perfect

/-!
# Technical Homomorphism Theorems and Perfect Clique Dichotomy (`arXiv:2609.00514` §1)

This module completes Section 1 and the technical Introduction theorem of B. Miller,
*"$n$-Scrambled Cantor Sets"* (`arXiv:2609.00514`, 2026-09-24):

1. **Orbit closure, Cantor property, and co-countability (`CodingScheme`)**:
   `Papers.arxiv_2609_00514.CodingScheme.closure_orbitSat_pi_isCantorSet`,
   `CodingScheme.sdiff_orbitSat_pi_countable`, and distributional proximality
   `Papers.arxiv_2609_00514.CodingScheme.pi_distProximal`.
2. **Shift-invariant Cantor set realization (`theorem_technical`)**:
   `Papers.arxiv_2609_00514.theorem_technical` and compatible-metric version
   `Papers.arxiv_2609_00514.theorem_technical_forall_metric`.
3. **Cantor-space technical theorem (`introtheorem_technical`)**:
   `Papers.arxiv_2609_00514.introtheorem_technical` and compatible-metric version
   `Papers.arxiv_2609_00514.introtheorem_technical_forall_metric` via Brouwer's characterization.
4. **Perfect clique dichotomy (`proposition_perfect`)**:
   `Papers.arxiv_2609_00514.proposition_perfect` via Lusin–Souslin and Galvin's theorem.

## Main declarations

- `Papers.arxiv_2609_00514.CodingScheme.closure_orbitSat_pi_isCantorSet`
- `Papers.arxiv_2609_00514.CodingScheme.sdiff_orbitSat_pi_countable`
- `Papers.arxiv_2609_00514.CodingScheme.pi_distProximal`
- `Papers.arxiv_2609_00514.theorem_technical`
- `Papers.arxiv_2609_00514.theorem_technical_forall_metric`
- `Papers.arxiv_2609_00514.introtheorem_technical`
- `Papers.arxiv_2609_00514.introtheorem_technical_forall_metric`
- `Papers.arxiv_2609_00514.proposition_perfect`

## Source correspondence

- `threescrambled.tex` (§1 and Introduction, `arXiv:2609.00514`):
  - Line 385: `CodingScheme.closure_orbitSat_pi_isCantorSet`.
  - `\label{lemma:atmostcountable}`: `CodingScheme.sdiff_orbitSat_pi_countable`.
  - Lines 417–430: `CodingScheme.pi_distProximal`.
  - `\label{theorem:technical}`: `theorem_technical`, `theorem_technical_forall_metric`.
  - `\label{introtheorem:technical}`: `introtheorem_technical`,
    `introtheorem_technical_forall_metric`.
  - `\label{proposition:perfect}`: `proposition_perfect`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_00514

open Descriptive Dynamics Filter Function Set Topology
open scoped Topology

section CodingCompletion

namespace CodingScheme

variable {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ} (cs : CodingScheme G_seq n)

/-- Orbit closure `F = closure [π(2^ℕ)]_S` is a Cantor set (hence nonempty, compact, perfect,
and totally disconnected) and is `S`-invariant. -/
theorem closure_orbitSat_pi_isCantorSet :
    let S := twoSidedShift Bool
    let F := closure (orbitSat S.toEquiv (Set.range cs.pi))
    S '' F = F ∧ Descriptive.IsCantorSet F := by
  intro S F
  have hinv_O : S '' orbitSat S.toEquiv (Set.range cs.pi) =
      orbitSat S.toEquiv (Set.range cs.pi) :=
    image_orbitSat S.toEquiv (Set.range cs.pi)
  have hinv_F : S '' F = F := by
    change S '' closure _ = _
    rw [Homeomorph.image_closure, hinv_O]
  have hne : F.Nonempty :=
    ⟨cs.pi (fun _ ↦ false), subset_closure (subset_orbitSat S.toEquiv _ ⟨_, rfl⟩)⟩
  have hcomp : IsCompact F := isClosed_closure.isCompact
  have htd : IsTotallyDisconnected F := isTotallyDisconnected_of_totallyDisconnectedSpace F
  have hpre : Preperfect (orbitSat S.toEquiv (Set.range cs.pi)) := by
    rw [preperfect_iff_nhds]
    rintro y hy U hU
    rw [mem_orbitSat_iff] at hy
    obtain ⟨i, c, hc, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := hc
    have hcont : Continuous (fun z : ℕ → Bool ↦ (S.toEquiv ^ i) (cs.pi z)) :=
      (continuous_zpow_homeomorph S i).comp cs.continuous_pi
    have hpre_open : ((fun z : ℕ → Bool ↦ (S.toEquiv ^ i) (cs.pi z)) ⁻¹' U) ∈ 𝓝 x :=
      hcont.continuousAt.preimage_mem_nhds hU
    obtain ⟨x', hx'U, hx'ne⟩ := preperfect_iff_nhds.mp
      (PerfectSpace.univ_preperfect (α := ℕ → Bool)) x trivial _ hpre_open
    refine ⟨(S.toEquiv ^ i) (cs.pi x'),
      ⟨hx'U.1, mem_orbitSat_iff.mpr ⟨i, cs.pi x', ⟨x', rfl⟩, rfl⟩⟩,
      fun h ↦ hx'ne (cs.pi_injective ((S.toEquiv ^ i).injective h))⟩
  have hperf : Perfect F := preperfect_iff_perfect_closure.mp hpre
  exact ⟨hinv_F, hne, hcomp, hperf, htd⟩

private def periodicOrCut (p : ℕ × ℤ × Option (Bool × ℤ)) (z : ℤ) : Bool :=
  let (Q, r, cut) := p
  let base := decide (z % (Q : ℤ) = r)
  match cut with
  | none => base
  | some (true, L₀) => base && decide (L₀ ≤ z)
  | some (false, U₀) => base && decide (z < U₀)

private lemma countable_special_limit_set :
    ({x : ℤ → Bool | {z : ℤ | x z = true}.Subsingleton} ∪ Set.range periodicOrCut).Countable := by
  refine Set.Countable.union ?_ (Set.countable_range periodicOrCut)
  have hsub : {x : ℤ → Bool | {z : ℤ | x z = true}.Subsingleton} ⊆
      ({fun _ ↦ false} ∪ Set.range (fun z₀ z ↦ decide (z = z₀))) := by
    intro x hx
    by_cases hex : ∃ z₀ : ℤ, x z₀ = true
    · obtain ⟨z₀, hz₀⟩ := hex
      refine Or.inr ⟨z₀, funext fun z ↦ ?_⟩
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun h ↦ by rw [h]; exact hz₀, fun hz ↦ hx hz hz₀⟩
    · refine Or.inl ?_
      ext z
      exact Bool.eq_false_iff.mpr fun h ↦ hex ⟨z, h⟩
  exact ((Set.finite_singleton _).countable.union (Set.countable_range _)).mono hsub

private lemma infinite_frequently_atTop {T : Set ℕ} (hT : T.Infinite) :
    ∃ᶠ k in Filter.atTop, k ∈ T :=
  Filter.frequently_atTop.mpr fun N ↦ by
    obtain ⟨k, hkT, hkN⟩ := hT.exists_gt N
    exact ⟨k, hkN.le, hkT⟩

/-- Lemma 1.3 (`\label{lemma:atmostcountable}`, lines 388–415):
$F \setminus [\pi(2^\mathbb{N})]_S$ is countable. -/
theorem sdiff_orbitSat_pi_countable :
    let S := twoSidedShift Bool
    let F := closure (orbitSat S.toEquiv (Set.range cs.pi))
    (F \ orbitSat S.toEquiv (Set.range cs.pi)).Countable := by
  classical
  intro S F
  refine countable_special_limit_set.mono fun x ⟨hxF, hxO⟩ ↦ ?_
  obtain ⟨y, hyO, hy_tend⟩ := mem_closure_iff_seq_limit.mp hxF
  have hy_rep : ∀ k : ℕ, ∃ p : ℤ × (ℕ → Bool), y k = (S.toEquiv ^ p.1) (cs.pi p.2) := fun k ↦ by
    obtain ⟨ik, u, ⟨ck, rfl⟩, hyk⟩ := mem_orbitSat_iff.mp (hyO k)
    exact ⟨(ik, ck), hyk.symm⟩
  choose ic hy_eq using hy_rep
  let i : ℕ → ℤ := fun k ↦ (ic k).1
  let c : ℕ → (ℕ → Bool) := fun k ↦ (ic k).2
  have hcoe_zpow : ∀ (q : ℤ) (u : ℤ → Bool), (S.toEquiv ^ q) u = (S ^ q) u := fun q u ↦ by
    cases q with
    | ofNat m =>
      have h1 : (Int.ofNat m : ℤ) = (m : ℤ) := rfl
      rw [h1, zpow_natCast, zpow_natCast, Equiv.Perm.coe_pow]
      have : ∀ (k : ℕ) (v : ℤ → Bool), (⇑S)^[k] v = (⇑(S ^ k)) v := fun k v ↦
        (homeomorph_pow_eq_iterate S k v).symm
      rw [← this]
      rfl
    | negSucc m =>
      have h1 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
      rw [h1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      have hinv : S⁻¹ = S.symm := rfl
      have hinv2 : S.toEquiv⁻¹ = S.symm.toEquiv := rfl
      rw [hinv, hinv2, Equiv.Perm.coe_pow]
      exact (homeomorph_pow_eq_iterate S.symm (m + 1) u).symm
  have hx_ev : ∀ z : ℤ, ∀ᶠ k in Filter.atTop, cs.pi (c k) (z + i k) = x z := fun z ↦ by
    have htz : Filter.Tendsto (fun k ↦ y k z) Filter.atTop (𝓝 (x z)) :=
      (tendsto_pi_nhds.mp hy_tend) z
    have hev : ∀ᶠ k in Filter.atTop, y k z = x z :=
      htz.eventually ((isOpen_discrete {x z}).mem_nhds rfl)
    refine hev.mono fun k hk ↦ ?_
    rwa [hy_eq k, hcoe_zpow, twoSidedShift_zpow_apply] at hk
  have hi_ne : ∀ i₀ : ℤ, ∀ᶠ k in Filter.atTop, i k ≠ i₀ := fun i₀ ↦ by
    by_contra hnot
    have hfreq : ∃ᶠ k in Filter.atTop, i k = i₀ := by
      simpa only [not_ne_iff] using Filter.not_eventually.mp hnot
    obtain ⟨sub, hsub_mono, hsub_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hcomp : IsCompact (Set.range ((S.toEquiv ^ i₀) ∘ cs.pi)) :=
      isCompact_range ((continuous_zpow_homeomorph S i₀).comp cs.continuous_pi)
    have hmem : ∀ k : ℕ, (y ∘ sub) k ∈ Set.range ((S.toEquiv ^ i₀) ∘ cs.pi) := fun k ↦
      ⟨c (sub k), by
        change (S.toEquiv ^ i₀) (cs.pi (ic (sub k)).2) = y (sub k)
        rw [hy_eq (sub k)]
        change (S.toEquiv ^ i₀) _ = (S.toEquiv ^ i (sub k)) _
        rw [hsub_eq k]⟩
    obtain ⟨c₀, hc₀⟩ := hcomp.isClosed.mem_of_tendsto (hy_tend.comp hsub_mono.tendsto_atTop)
      (Filter.Eventually.of_forall hmem)
    exact hxO (mem_orbitSat_iff.mpr ⟨i₀, cs.pi c₀, ⟨c₀, rfl⟩, hc₀⟩)
  have hi_abs_tend : ∀ M : ℕ, ∀ᶠ k in Filter.atTop, (M : ℤ) < |i k| := fun M ↦ by
    have hbound : ∀ j : Finset.Icc (-(M : ℤ)) (M : ℤ), ∃ N : ℕ, ∀ k ≥ N, i k ≠ j.1 := fun j ↦
      Filter.eventually_atTop.mp (hi_ne j.1)
    choose Nf hNf using hbound
    refine Filter.eventually_atTop.mpr ⟨Finset.univ.sup (fun j : Finset.Icc (-(M : ℤ)) (M : ℤ) ↦
      Nf j), fun k hk ↦ ?_⟩
    by_contra! hle
    have hk_mem : i k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hle)
    have hNle : Nf ⟨i k, hk_mem⟩ ≤ k :=
      (Finset.le_sup (f := fun j : Finset.Icc (-(M : ℤ)) (M : ℤ) ↦ Nf j)
        (Finset.mem_univ ⟨i k, hk_mem⟩)).trans hk
    exact hNf ⟨i k, hk_mem⟩ k hNle rfl
  by_cases hneg_freq : ∃ᶠ k in Filter.atTop, i k < 0
  · refine Or.inl (fun z₁ hz₁ _ _ ↦ ?_)
    have hzero : ∀ z : ℤ, x z = false := fun z ↦ by
      have hev1 := (hi_abs_tend (z.natAbs + 1)).and (hx_ev z)
      obtain ⟨k, hneg, habs, hxk⟩ := (hneg_freq.and_eventually hev1).exists
      have habs_eq : |i k| = -i k := abs_of_neg hneg
      have hz_abs : -(z.natAbs : ℤ) ≤ z := by omega
      have hi_big : i k < -(z.natAbs : ℤ) := by omega
      have hneg_sum : z + i k < 0 := by omega
      rw [cs.pi_of_neg _ hneg_sum] at hxk
      exact hxk.symm
    exact False.elim (Bool.false_ne_true ((hzero z₁).symm.trans hz₁))
  · rw [Filter.not_frequently] at hneg_freq
    have hi_pos_tend : ∀ M : ℕ, ∀ᶠ k in Filter.atTop, (M : ℤ) < i k := fun M ↦
      (hneg_freq.and (hi_abs_tend M)).mono fun k ⟨hn, ha⟩ ↦ by
        have hnonneg : 0 ≤ i k := by omega
        have habs : |i k| = i k := abs_of_nonneg hnonneg
        omega
    by_cases hnear : ∃ r₀ : ℕ, ∃ᶠ k in Filter.atTop,
        ∃ b : ℕ, (cs.blockUnion b ∩ Set.Icc (i k - r₀) (i k + r₀)).Nonempty
    · obtain ⟨r₀, hr₀⟩ := hnear
      let S₁ : Set ℕ := {k : ℕ | 0 < i k ∧
        ∃ b : ℕ, (cs.blockUnion b ∩ Set.Icc (i k - r₀) (i k + r₀)).Nonempty}
      have hS₁_inf : S₁.Infinite :=
        Set.infinite_of_forall_exists_gt fun M ↦ by
          obtain ⟨k, hk_ex, hkM, hkpos⟩ :=
            (hr₀.and_eventually ((Filter.eventually_ge_atTop (M + 1)).and (hi_pos_tend 0))).exists
          exact ⟨k, ⟨hkpos, hk_ex⟩, by omega⟩
      have hex_b : ∀ k : S₁, ∃ b : ℕ,
          (cs.blockUnion b ∩ Set.Icc (i k.1 - r₀) (i k.1 + r₀)).Nonempty := fun k ↦ k.2.2
      choose b_sub hb_sub using hex_b
      let b_of : ℕ → ℕ := fun k ↦ if hk : k ∈ S₁ then b_sub ⟨k, hk⟩ else 0
      have hb_of_mem : ∀ {k : ℕ}, k ∈ S₁ →
          (cs.blockUnion (b_of k) ∩ Set.Icc (i k - r₀) (i k + r₀)).Nonempty := fun {k} hk ↦ by
        simpa [b_of, hk] using hb_sub ⟨k, hk⟩
      have hb_tend : ∀ B : ℕ, ∀ᶠ k : ℕ in Filter.atTop, k ∈ S₁ → B ≤ b_of k := fun B ↦ by
        refine (hi_pos_tend (cs.blockStart B + r₀ + 1)).mono fun k hk_i hkS ↦ ?_
        by_contra! hlt_B
        obtain ⟨z, hzu, hzw⟩ := hb_of_mem hkS
        have hlt_s := (cs.blockUnion_subset_Ico_succ (b_of k) hzu).2
        have hmono : cs.blockStart (b_of k + 1) ≤ cs.blockStart B :=
          cs.blockStart_strictMono.monotone hlt_B
        have hk_i' : (cs.blockStart B : ℤ) + (r₀ : ℤ) + 1 < i k := by exact_mod_cast hk_i
        have hle1 := hzw.1
        omega
      by_cases hW_unbdd : ∀ W : ℕ, ∃ᶠ k in Filter.atTop, k ∈ S₁ ∧ W ≤ cs.blockWidth (b_of k)
      · refine Or.inl ?_
        intro z₁ hz₁ z₂ hz₂
        by_contra hne
        let R := max z₁.natAbs z₂.natAbs
        let W := 2 * R + 1
        have hev_k : ∀ᶠ k in Filter.atTop,
            ((cs.blockStart (2 * (R + r₀) + 2) : ℤ) + ((R + r₀ : ℕ) : ℤ) + 1 ≤ i k) ∧
            cs.pi (c k) (z₁ + i k) = x z₁ ∧ cs.pi (c k) (z₂ + i k) = x z₂ :=
          ((hi_pos_tend (cs.blockStart (2 * (R + r₀) + 2) + (R + r₀) + 1)).mono fun k hk ↦ by
            exact_mod_cast hk.le).and ((hx_ev z₁).and (hx_ev z₂))
        obtain ⟨k, ⟨hkS, hWk⟩, hk_i, hk_z1, hk_z2⟩ := ((hW_unbdd W).and_eventually hev_k).exists
        have hpos1 : 0 < z₁ + i k := by
          have := cs.blockStart_pos (2 * (R + r₀) + 2)
          have hz1_abs : -(R : ℤ) ≤ z₁ := by dsimp [R]; omega
          omega
        have hpos2 : 0 < z₂ + i k := by
          have := cs.blockStart_pos (2 * (R + r₀) + 2)
          have hz2_abs : -(R : ℤ) ≤ z₂ := by dsimp [R]; omega
          omega
        rw [hz₁, cs.pi_eq_true_iff] at hk_z1
        rw [hz₂, cs.pi_eq_true_iff] at hk_z2
        rcases hk_z1 with hz1_0 | ⟨_, b₁, hb₁⟩
        · exact False.elim (hpos1.ne' hz1_0)
        rcases hk_z2 with hz2_0 | ⟨_, b₂, hb₂⟩
        · exact False.elim (hpos2.ne' hz2_0)
        have hcoe1 : ((z₁ + i k).toNat : ℤ) = z₁ + i k := Int.toNat_of_nonneg hpos1.le
        have hcoe2 : ((z₂ + i k).toNat : ℤ) = z₂ + i k := Int.toNat_of_nonneg hpos2.le
        have hu₁ : z₁ + i k ∈ cs.blockUnion b₁ := hcoe1 ▸ cs.blockMatches_mem_blockUnion hb₁
        have hu₂ : z₂ + i k ∈ cs.blockUnion b₂ := hcoe2 ▸ cs.blockMatches_mem_blockUnion hb₂
        obtain ⟨zb, hzb_u, hzb_w⟩ := hb_of_mem hkS
        have hwin1 : z₁ + i k ∈ Set.Icc (i k - (R + r₀)) (i k + (R + r₀)) := by
          have : -(R : ℤ) ≤ z₁ ∧ z₁ ≤ (R : ℤ) := by dsimp [R]; omega
          simp only [Set.mem_Icc]; omega
        have hwin2 : z₂ + i k ∈ Set.Icc (i k - (R + r₀)) (i k + (R + r₀)) := by
          have : -(R : ℤ) ≤ z₂ ∧ z₂ ≤ (R : ℤ) := by dsimp [R]; omega
          simp only [Set.mem_Icc]; omega
        have hwinb : zb ∈ Set.Icc (i k - (R + r₀)) (i k + (R + r₀)) := by
          have := hzb_w.1; have := hzb_w.2; simp only [Set.mem_Icc]; omega
        have hb1_eq : b₁ = b_of k :=
          cs.blockUnion_window_unique (r := R + r₀) hk_i hu₁ hzb_u hwin1 hwinb
        have hb2_eq : b₂ = b_of k :=
          cs.blockUnion_window_unique (r := R + r₀) hk_i hu₂ hzb_u hwin2 hwinb
        rw [hb1_eq, mem_blockUnion_iff] at hu₁
        rw [hb2_eq, mem_blockUnion_iff] at hu₂
        obtain ⟨t₁, ht₁, hc₁⟩ := hu₁
        obtain ⟨t₂, ht₂, hc₂⟩ := hu₂
        have hper_eq : cs.blockPeriod (b_of k) = 2 * cs.blockWidth (b_of k) := by
          rw [blockPeriod_def, tagPeriod_def, ← blockWidth_def]
          dsimp only [W] at hWk
          omega
        have ht_eq : t₁ = t₂ := by
          have hz1_abs : -(R : ℤ) ≤ z₁ ∧ z₁ ≤ (R : ℤ) := by dsimp [R]; omega
          have hz2_abs : -(R : ℤ) ≤ z₂ ∧ z₂ ≤ (R : ℤ) := by dsimp [R]; omega
          have hWk_z : ((2 * R + 1 : ℕ) : ℤ) ≤ (cs.blockWidth (b_of k) : ℤ) := by
            exact_mod_cast hWk
          rcases lt_trichotomy t₁ t₂ with hlt | rfl | hlt
          · have hgap := cs.blockCopy_gap_ge_blockWidth hlt hc₁ hc₂
            rw [hper_eq] at hgap
            omega
          · rfl
          · have hgap := cs.blockCopy_gap_ge_blockWidth hlt hc₂ hc₁
            rw [hper_eq] at hgap
            omega
        subst ht_eq
        have hp_eq := cs.pi_block_single_true_in_copy ht₁ (c k)
          (p₁ := (z₁ + i k).toNat) (p₂ := (z₂ + i k).toNat)
          (by rwa [hcoe1]) (by rwa [hcoe2])
          (cs.pi_eq_true_of_blockMatches (hb1_eq ▸ hb₁))
          (cs.pi_eq_true_of_blockMatches (hb2_eq ▸ hb₂))
        have hz_eq : z₁ + i k = z₂ + i k := by omega
        exact hne (by omega)
      · push Not at hW_unbdd
        obtain ⟨W₀, hW₀⟩ := hW_unbdd
        obtain ⟨N_w, hN_w⟩ := Filter.eventually_atTop.mp hW₀
        let S₁_W : Set ℕ := {k : ℕ | k ∈ S₁ ∧ N_w ≤ k}
        have hsub_S₁_W : S₁ \ Set.Iio N_w ⊆ S₁_W := fun _ ⟨hk, hge⟩ ↦ ⟨hk, not_lt.mp hge⟩
        have hS₁_W_inf : S₁_W.Infinite :=
          (hS₁_inf.sdiff (Set.finite_Iio N_w)).mono hsub_S₁_W
        have hW_le : ∀ k : S₁_W, cs.blockWidth (b_of k.1) < W₀ + 1 := fun k ↦ by
          by_contra! hle
          have hlt_W : cs.blockWidth (b_of k.1) < W₀ := hN_w k.1 k.2.2 k.2.1
          omega
        let f_W : S₁_W → Fin (W₀ + 1) := fun k ↦ ⟨cs.blockWidth (b_of k.1), hW_le k⟩
        have : Infinite S₁_W := hS₁_W_inf.to_subtype
        obtain ⟨W_fin, hW_fib_inf⟩ := Finite.exists_infinite_fiber f_W
        let W : ℕ := W_fin.1
        let Q : ℕ := max 1 (2 * W)
        have hQ : 0 < Q := by omega
        let S₂ : Set ℕ := Subtype.val '' (f_W ⁻¹' {W_fin})
        have hS₂_inf : S₂.Infinite :=
          (Set.infinite_coe_iff.mp hW_fib_inf).image Subtype.val_injective.injOn
        have hS₂_prop : ∀ k ∈ S₂, k ∈ S₁ ∧ cs.blockWidth (b_of k) = W ∧
            cs.blockPeriod (b_of k) = Q := by
          rintro k ⟨k', hk', rfl⟩
          have hW_eq : cs.blockWidth (b_of k'.1) = W := congrArg Fin.val hk'
          have hper_eq : cs.blockPeriod (b_of k'.1) = Q := by
            rw [blockPeriod_def, tagPeriod_def, ← blockWidth_def, hW_eq]
          exact ⟨k'.2.1, hW_eq, hper_eq⟩
        let S₂_false : Set ℕ :=
          {k ∈ S₂ | ∀ p : ℕ, (p : ℤ) ∈ cs.blockUnion (b_of k) → cs.pi (c k) p = false}
        by_cases hfalse_inf : S₂_false.Infinite
        · refine Or.inl (fun z₁ hz₁ _ _ ↦ ?_)
          have hzero : ∀ z : ℤ, x z = false := fun z ↦ by
            have hev_z : ∀ᶠ k in Filter.atTop,
                ((cs.blockStart (2 * (z.natAbs + r₀) + 2) : ℤ) +
                  ((z.natAbs + r₀ : ℕ) : ℤ) + 1 ≤ i k) ∧
                cs.pi (c k) (z + i k) = x z :=
              ((hi_pos_tend (cs.blockStart (2 * (z.natAbs + r₀) + 2) +
                (z.natAbs + r₀) + 1)).mono fun k hk ↦ by exact_mod_cast hk.le).and (hx_ev z)
            obtain ⟨k, ⟨hkS₂, hk_false⟩, hk_i, hxk⟩ :=
              ((infinite_frequently_atTop hfalse_inf).and_eventually hev_z).exists
            have hkS₁ : k ∈ S₁ := (hS₂_prop k hkS₂).1
            have hpos : 0 < z + i k := by
              have := cs.blockStart_pos (2 * (z.natAbs + r₀) + 2)
              have hz_abs : -(z.natAbs : ℤ) ≤ z := by omega
              omega
            have hz0 : z + i k ≠ 0 := hpos.ne'
            have hcoe : ((z + i k).toNat : ℤ) = z + i k := Int.toNat_of_nonneg hpos.le
            by_cases hmem_u : z + i k ∈ cs.blockUnion (b_of k)
            · have hpi_f := hk_false (z + i k).toNat (hcoe.symm ▸ hmem_u)
              rw [hcoe] at hpi_f
              exact hxk.symm.trans hpi_f
            · have hnot_u : ∀ b' : ℕ, z + i k ∉ cs.blockUnion b' := fun b' hzb' ↦ by
                obtain ⟨zb, hzb_u, hzb_w⟩ := hb_of_mem hkS₁
                have hwinz : z + i k ∈ Set.Icc (i k - (z.natAbs + r₀)) (i k + (z.natAbs + r₀)) :=
                  by simp only [Set.mem_Icc]; omega
                have hwinb : zb ∈ Set.Icc (i k - (z.natAbs + r₀)) (i k + (z.natAbs + r₀)) := by
                  have := hzb_w.1; have := hzb_w.2; simp only [Set.mem_Icc]; omega
                have hb'_eq := cs.blockUnion_window_unique (r := z.natAbs + r₀) hk_i
                  hzb' hzb_u hwinz hwinb
                exact hmem_u (hb'_eq ▸ hzb')
              exact hxk.symm.trans (cs.pi_eq_false_of_not_mem_union hz0 hnot_u)
          exact False.elim (Bool.false_ne_true ((hzero z₁).symm.trans hz₁))
        · let S₃ : Set ℕ := S₂ \ S₂_false
          have hS₃_inf : S₃.Infinite := hS₂_inf.sdiff (Set.not_infinite.mp hfalse_inf)
          have hper_eval : ∀ k : S₃, ∃ s ≤ W, ∀ p : ℕ, (p : ℤ) ∈ cs.blockUnion (b_of k.1) →
              (cs.pi (c k.1) p = true ↔
                ∃ t < cs.blockRep (b_of k.1), p = cs.blockStart (b_of k.1) + t * Q + s) :=
            fun k ↦ by
              have hkW := (hS₂_prop k.1 k.2.1).2.1
              have hkQ := (hS₂_prop k.1 k.2.1).2.2
              rcases cs.pi_block_period_eval hkW (c k.1) with hfalse | ⟨s, hsW, hs⟩
              · exact False.elim (k.2.2 ⟨k.2.1, hfalse⟩)
              · refine ⟨s, hsW, fun p hp ↦ ?_⟩
                rw [hs p hp, hkQ]
          choose s_fn hs_le hs_eval using hper_eval
          let g_mod : S₃ → Fin (W + 1) × Fin Q := fun k ↦
            (⟨s_fn k, Nat.lt_succ_of_le (hs_le k)⟩,
              ⟨(((cs.blockStart (b_of k.1) + s_fn k : ℤ) - i k.1) % (Q : ℤ)).toNat, by
                have hposQ : (0 : ℤ) < Q := Nat.cast_pos.mpr hQ
                have hmod_nonneg := Int.emod_nonneg
                  ((cs.blockStart (b_of k.1) + s_fn k : ℤ) - i k.1) hposQ.ne'
                have hmod_lt := Int.emod_lt_of_pos
                  ((cs.blockStart (b_of k.1) + s_fn k : ℤ) - i k.1) hposQ
                omega⟩)
          have : Infinite S₃ := hS₃_inf.to_subtype
          obtain ⟨⟨s₀_fin, r₀_fin⟩, hS₄_fib_inf⟩ := Finite.exists_infinite_fiber g_mod
          let s₀ := s₀_fin.1
          let r_z : ℤ := r₀_fin.1
          have hs₀W : s₀ ≤ W := Nat.lt_succ_iff.mp s₀_fin.2
          have hr_z_lt : 0 ≤ r_z ∧ r_z < Q := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₀_fin.2⟩
          let S₄ : Set ℕ := Subtype.val '' (g_mod ⁻¹' {(s₀_fin, r₀_fin)})
          have hS₄_inf : S₄.Infinite :=
            (Set.infinite_coe_iff.mp hS₄_fib_inf).image Subtype.val_injective.injOn
          have hS₄_prop : ∀ k ∈ S₄, k ∈ S₁ ∧ cs.blockWidth (b_of k) = W ∧
              cs.blockPeriod (b_of k) = Q ∧
              ((cs.blockStart (b_of k) + s₀ : ℤ) - i k) % (Q : ℤ) = r_z ∧
              ∀ p : ℕ, (p : ℤ) ∈ cs.blockUnion (b_of k) →
                (cs.pi (c k) p = true ↔
                  ∃ t < cs.blockRep (b_of k), p = cs.blockStart (b_of k) + t * Q + s₀) := by
            rintro k ⟨k', hk', rfl⟩
            obtain ⟨hk1, hkW, hkQ⟩ := hS₂_prop k'.1 k'.2.1
            have hs_eq : s_fn k' = s₀ := congrArg (fun x ↦ x.1.1) hk'
            have hr_eq : (((cs.blockStart (b_of k'.1) + s_fn k' : ℤ) - i k'.1) % (Q : ℤ)).toNat =
                r₀_fin.1 := congrArg (fun x ↦ x.2.1) hk'
            have hposQ : (0 : ℤ) < Q := Nat.cast_pos.mpr hQ
            have hmod_nonneg := Int.emod_nonneg
              ((cs.blockStart (b_of k'.1) + s_fn k' : ℤ) - i k'.1) hposQ.ne'
            have hr_z_eq : ((cs.blockStart (b_of k'.1) + s₀ : ℤ) - i k'.1) % (Q : ℤ) = r_z := by
              rw [← hs_eq]
              dsimp [r_z]
              rw [← hr_eq, Int.toNat_of_nonneg hmod_nonneg]
            exact ⟨hk1, hkW, hkQ, hr_z_eq, fun p hp ↦ by rw [← hs_eq]; exact hs_eval k' p hp⟩
          let L : ℕ → ℤ := fun k ↦ (cs.blockStart (b_of k) : ℤ) - i k
          let U : ℕ → ℤ := fun k ↦ (cs.blockStart (b_of k) + cs.blockRep (b_of k) * Q : ℤ) - i k
          have hwindow_equiv : ∀ (z : ℤ) {k : ℕ}, k ∈ S₄ →
              ((cs.blockStart (2 * (z.natAbs + r₀) + 2) : ℤ) +
                ((z.natAbs + r₀ : ℕ) : ℤ) + 1 ≤ i k) →
              (cs.pi (c k) (z + i k) = true ↔
                z % (Q : ℤ) = r_z ∧ L k ≤ z ∧ z < U k) := by
            intro z k hkS₄ hk_i
            obtain ⟨hk1, hkW, hkQ, hmod_eq, hs_ev⟩ := hS₄_prop k hkS₄
            have hpos : 0 < z + i k := by
              have := cs.blockStart_pos (2 * (z.natAbs + r₀) + 2)
              have hz_abs : -(z.natAbs : ℤ) ≤ z := by omega
              omega
            have hcoe : ((z + i k).toNat : ℤ) = z + i k := Int.toNat_of_nonneg hpos.le
            let p := (z + i k).toNat
            constructor
            · intro hpi
              rw [cs.pi_eq_true_iff] at hpi
              rcases hpi with hz0 | ⟨_, b', hb'⟩
              · exact False.elim (hpos.ne' hz0)
              · have hzb' : z + i k ∈ cs.blockUnion b' :=
                  hcoe ▸ cs.blockMatches_mem_blockUnion hb'
                obtain ⟨zb, hzb_u, hzb_w⟩ := hb_of_mem hk1
                have hwinz : z + i k ∈ Set.Icc (i k - (z.natAbs + r₀)) (i k + (z.natAbs + r₀)) :=
                  by simp only [Set.mem_Icc]; omega
                have hwinb : zb ∈ Set.Icc (i k - (z.natAbs + r₀)) (i k + (z.natAbs + r₀)) := by
                  have := hzb_w.1; have := hzb_w.2; simp only [Set.mem_Icc]; omega
                have hb'_eq := cs.blockUnion_window_unique (r := z.natAbs + r₀) hk_i
                  hzb' hzb_u hwinz hwinb
                have hzb : z + i k ∈ cs.blockUnion (b_of k) := hb'_eq ▸ hzb'
                have hpi' : cs.pi (c k) p = true := cs.pi_eq_true_of_blockMatches (hb'_eq ▸ hb')
                obtain ⟨t, ht, hp_eq⟩ := (hs_ev p (hcoe.symm ▸ hzb)).mp hpi'
                have hlt_sQ : s₀ < Q := by dsimp [Q]; omega
                have hLU : L k ≤ z ∧ z < U k := by
                  dsimp [L, U]
                  have h1 : cs.blockStart (b_of k) ≤ p := by omega
                  have h2 : p < cs.blockStart (b_of k) + cs.blockRep (b_of k) * Q := by
                    calc p = cs.blockStart (b_of k) + t * Q + s₀ := hp_eq
                      _ < cs.blockStart (b_of k) + t * Q + Q := by omega
                      _ = cs.blockStart (b_of k) + (t + 1) * Q := by ring
                      _ ≤ cs.blockStart (b_of k) + cs.blockRep (b_of k) * Q :=
                          Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
                  omega
                have hmod_z : z % (Q : ℤ) = r_z := by
                  have hz_eq : z = ((cs.blockStart (b_of k) + s₀ : ℤ) - i k) + (t : ℤ) * (Q : ℤ) :=
                    by omega
                  rw [hz_eq, Int.add_mul_emod_self_right, hmod_eq]
                exact ⟨hmod_z, hLU⟩
            · rintro ⟨hmod_z, hLz, hzU⟩
              have hp_lo : cs.blockStart (b_of k) ≤ p := by dsimp [L] at hLz; omega
              have hp_hi : p < cs.blockStart (b_of k) + cs.blockRep (b_of k) * Q := by
                dsimp [U] at hzU; omega
              let t := (p - cs.blockStart (b_of k)) / Q
              let u := (p - cs.blockStart (b_of k)) % Q
              have ht : t < cs.blockRep (b_of k) := by
                have hlt : p - cs.blockStart (b_of k) < cs.blockRep (b_of k) * Q := by omega
                exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              have hu_lt : u < Q := Nat.mod_lt _ hQ
              have hp_div : p = cs.blockStart (b_of k) + t * Q + u := by
                have := Nat.div_add_mod (p - cs.blockStart (b_of k)) Q
                rw [Nat.mul_comm Q t] at this
                omega
              have hsub_mod : ((u : ℤ) - (s₀ : ℤ)) % (Q : ℤ) = 0 := by
                have hdiff : ((u : ℤ) - (s₀ : ℤ)) =
                    (z - ((cs.blockStart (b_of k) + s₀ : ℤ) - i k)) - (t : ℤ) * (Q : ℤ) := by
                  omega
                rw [hdiff, Int.sub_mul_emod_self_right, Int.sub_emod, hmod_z, hmod_eq, sub_self]
                simp
              have hu_eq : u = s₀ := by
                have hlt_sQ : s₀ < Q := by dsimp [Q]; omega
                have hdvd : (Q : ℤ) ∣ (u : ℤ) - (s₀ : ℤ) := Int.dvd_of_emod_eq_zero hsub_mod
                rcases hdvd with ⟨q, hq⟩
                have hq0 : q = 0 := by
                  rcases lt_trichotomy q 0 with hqn | rfl | hqp
                  · have : (q : ℤ) ≤ -1 := by omega
                    nlinarith
                  · rfl
                  · have : (1 : ℤ) ≤ q := by omega
                    nlinarith
                rw [hq0, mul_zero] at hq
                omega
              have hp_eq : p = cs.blockStart (b_of k) + t * Q + s₀ := by rw [hp_div, hu_eq]
              have hcopy : (p : ℤ) ∈ cs.blockCopy (b_of k) t := by
                rw [mem_blockCopy_iff, hkW, hkQ, hp_eq]
                omega
              have hu_mem : (p : ℤ) ∈ cs.blockUnion (b_of k) :=
                cs.blockCopy_subset_blockUnion ht hcopy
              rw [← hcoe]
              exact (hs_ev p hu_mem).mpr ⟨t, ht, hp_eq⟩
          by_cases hL_inf : ∃ L₀ : ℤ, {k ∈ S₄ | L k = L₀}.Infinite
          · obtain ⟨L₀, hL₀_inf⟩ := hL_inf
            refine Or.inr ⟨(Q, r_z, some (true, L₀)), funext fun z ↦ ?_⟩
            have hB : ∃ B : ℕ, ∀ b' : ℕ, B ≤ b' →
                z < L₀ + (cs.blockRep b' * Q : ℤ) := by
              refine ⟨z.natAbs + L₀.natAbs + 1, fun b' hb' ↦ ?_⟩
              have hb_start : b' < cs.blockStart b' := cs.lt_blockStart b'
              have h1 : 1 ≤ cs.blockStart b' := cs.blockStart_pos b'
              have hrep_ge : cs.blockStart b' ≤ cs.blockRep b' := by
                rw [cs.blockRep_def b']
                exact Nat.le_self_pow (by omega) _
              have hmul : cs.blockRep b' ≤ cs.blockRep b' * Q := Nat.le_mul_of_pos_right _ hQ
              omega
            obtain ⟨B, hB⟩ := hB
            have hev_k : ∀ᶠ k in Filter.atTop,
                ((cs.blockStart (2 * (z.natAbs + r₀) + 2) : ℤ) +
                  ((z.natAbs + r₀ : ℕ) : ℤ) + 1 ≤ i k) ∧
                (k ∈ S₁ → B ≤ b_of k) ∧ cs.pi (c k) (z + i k) = x z :=
              ((hi_pos_tend (cs.blockStart (2 * (z.natAbs + r₀) + 2) +
                (z.natAbs + r₀) + 1)).mono fun k hk ↦ by exact_mod_cast hk.le).and
                ((hb_tend B).and (hx_ev z))
            obtain ⟨k, ⟨hkS₄, hkL⟩, hk_i, hkB, hxk⟩ :=
              ((infinite_frequently_atTop hL₀_inf).and_eventually hev_k).exists
            have hk1 := (hS₄_prop k hkS₄).1
            have hzU : z < U k := by
              have hU_eq : U k = L k + (cs.blockRep (b_of k) * Q : ℤ) := by
                dsimp [U, L]; ring
              rw [hU_eq, hkL]
              exact hB (b_of k) (hkB hk1)
            rw [← hxk, Bool.eq_iff_iff, hwindow_equiv z hkS₄ hk_i, hkL]
            simp only [periodicOrCut, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hzU⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
          · push Not at hL_inf
            by_cases hU_inf : ∃ U₀ : ℤ, {k ∈ S₄ | U k = U₀}.Infinite
            · obtain ⟨U₀, hU₀_inf⟩ := hU_inf
              refine Or.inr ⟨(Q, r_z, some (false, U₀)), funext fun z ↦ ?_⟩
              have hB : ∃ B : ℕ, ∀ b' : ℕ, B ≤ b' →
                  U₀ - (cs.blockRep b' * Q : ℤ) ≤ z := by
                refine ⟨z.natAbs + U₀.natAbs + 1, fun b' hb' ↦ ?_⟩
                have hb_start : b' < cs.blockStart b' := cs.lt_blockStart b'
                have hrep_ge : cs.blockStart b' ≤ cs.blockRep b' := by
                  rw [cs.blockRep_def b']
                  exact Nat.le_self_pow (by omega) _
                have hmul : cs.blockRep b' ≤ cs.blockRep b' * Q := Nat.le_mul_of_pos_right _ hQ
                omega
              obtain ⟨B, hB⟩ := hB
              have hev_k : ∀ᶠ k in Filter.atTop,
                  ((cs.blockStart (2 * (z.natAbs + r₀) + 2) : ℤ) +
                    ((z.natAbs + r₀ : ℕ) : ℤ) + 1 ≤ i k) ∧
                  (k ∈ S₁ → B ≤ b_of k) ∧ cs.pi (c k) (z + i k) = x z :=
                ((hi_pos_tend (cs.blockStart (2 * (z.natAbs + r₀) + 2) +
                  (z.natAbs + r₀) + 1)).mono fun k hk ↦ by exact_mod_cast hk.le).and
                  ((hb_tend B).and (hx_ev z))
              obtain ⟨k, ⟨hkS₄, hkU⟩, hk_i, hkB, hxk⟩ :=
                ((infinite_frequently_atTop hU₀_inf).and_eventually hev_k).exists
              have hk1 := (hS₄_prop k hkS₄).1
              have hLz : L k ≤ z := by
                have hL_eq : L k = U k - (cs.blockRep (b_of k) * Q : ℤ) := by
                  dsimp [U, L]; ring
                rw [hL_eq, hkU]
                exact hB (b_of k) (hkB hk1)
              rw [← hxk, Bool.eq_iff_iff, hwindow_equiv z hkS₄ hk_i, hkU]
              simp only [periodicOrCut, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨fun ⟨h1, h3⟩ ↦ ⟨h1, hLz, h3⟩, fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩⟩
            · push Not at hU_inf
              refine Or.inr ⟨(Q, r_z, none), funext fun z ↦ ?_⟩
              have hL_upper : ∀ k ∈ S₄, L k ≤ (r₀ : ℤ) := fun k hkS₄ ↦ by
                obtain ⟨zb, hzb_u, hzb_w⟩ := hb_of_mem (hS₄_prop k hkS₄).1
                have hlo := (cs.blockUnion_subset_Ico (b_of k) hzb_u).1
                have hhi := hzb_w.2
                dsimp [L]
                omega
              have hU_lower : ∀ k ∈ S₄, -(r₀ : ℤ) < U k := fun k hkS₄ ↦ by
                obtain ⟨hk1, _, hkQ, _, _⟩ := hS₄_prop k hkS₄
                obtain ⟨zb, hzb_u, hzb_w⟩ := hb_of_mem hk1
                have hhi := (cs.blockUnion_subset_Ico (b_of k) hzb_u).2
                have hlo := hzb_w.1
                dsimp [U]
                rw [← hkQ]
                omega
              let BadL : Set ℕ := {k ∈ S₄ | -(z.natAbs : ℤ) ≤ L k}
              let BadU : Set ℕ := {k ∈ S₄ | U k ≤ (z.natAbs : ℤ)}
              have hBadL_fin : BadL.Finite := by
                have hsub : BadL ⊆ ⋃ L₀ ∈ Finset.Icc (-(z.natAbs : ℤ)) (r₀ : ℤ),
                    {k ∈ S₄ | L k = L₀} := by
                  intro k ⟨hkS₄, hk_ge⟩
                  exact Set.mem_iUnion₂.mpr ⟨L k, Finset.mem_Icc.mpr ⟨hk_ge, hL_upper k hkS₄⟩,
                    hkS₄, rfl⟩
                exact ((Finset.finite_toSet _).biUnion fun L₀ _ ↦ hL_inf L₀).subset hsub
              have hBadU_fin : BadU.Finite := by
                have hsub : BadU ⊆ ⋃ U₀ ∈ Finset.Icc (-(r₀ : ℤ)) (z.natAbs : ℤ),
                    {k ∈ S₄ | U k = U₀} := by
                  intro k ⟨hkS₄, hk_le⟩
                  exact Set.mem_iUnion₂.mpr
                    ⟨U k, Finset.mem_Icc.mpr ⟨(hU_lower k hkS₄).le, hk_le⟩, hkS₄, rfl⟩
                exact ((Finset.finite_toSet _).biUnion fun U₀ _ ↦ hU_inf U₀).subset hsub
              have hS₅_inf : (S₄ \ (BadL ∪ BadU)).Infinite :=
                hS₄_inf.sdiff (hBadL_fin.union hBadU_fin)
              have hev_k : ∀ᶠ k in Filter.atTop,
                  ((cs.blockStart (2 * (z.natAbs + r₀) + 2) : ℤ) +
                    ((z.natAbs + r₀ : ℕ) : ℤ) + 1 ≤ i k) ∧
                  cs.pi (c k) (z + i k) = x z :=
                ((hi_pos_tend (cs.blockStart (2 * (z.natAbs + r₀) + 2) +
                  (z.natAbs + r₀) + 1)).mono fun k hk ↦ by exact_mod_cast hk.le).and (hx_ev z)
              obtain ⟨k, ⟨hkS₄, hk_not⟩, hk_i, hxk⟩ :=
                ((infinite_frequently_atTop hS₅_inf).and_eventually hev_k).exists
              have hLz : L k ≤ z := by
                have h1 : ¬ -(z.natAbs : ℤ) ≤ L k := fun h ↦ hk_not (Or.inl ⟨hkS₄, h⟩)
                omega
              have hzU : z < U k := by
                have h2 : ¬ U k ≤ (z.natAbs : ℤ) := fun h ↦ hk_not (Or.inr ⟨hkS₄, h⟩)
                omega
              rw [← hxk, Bool.eq_iff_iff, hwindow_equiv z hkS₄ hk_i]
              simp only [periodicOrCut, decide_eq_true_eq]
              exact ⟨fun h1 ↦ ⟨h1, hLz, hzU⟩, fun ⟨h1, _⟩ ↦ h1⟩
    · push Not at hnear
      refine Or.inl fun z₁ hz₁ _ _ ↦ ?_
      have hz₁_false : x z₁ = false := by
        obtain ⟨k, hnot_u, hk_pos, hxk⟩ :=
          ((hnear z₁.natAbs).and ((hi_pos_tend (z₁.natAbs + 1)).and (hx_ev z₁))).exists
        have hz0 : z₁ + i k ≠ 0 := by omega
        have hnot_b : ∀ b : ℕ, z₁ + i k ∉ cs.blockUnion b := fun b hzb ↦
          Set.eq_empty_iff_forall_notMem.mp (hnot_u b) (z₁ + i k)
            ⟨hzb, by simp only [Set.mem_Icc]; omega⟩
        rw [cs.pi_eq_false_of_not_mem_union hz0 hnot_b] at hxk
        exact hxk.symm
      exact False.elim (Bool.false_ne_true (hz₁_false.symm.trans hz₁))

/-- Distributional proximality on $2^\mathbb{Z}$ (lines 417–430): every finite tuple
$c \in (2^\mathbb{N})^k$ (`k ≥ 2`) maps under $\pi$ to a distributionally proximal tuple for $S$. -/
theorem pi_distProximal {k : ℕ} (hk : 2 ≤ k) (c : Fin k → (ℕ → Bool)) :
    @Dynamics.IsDistProximalTuple (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace
      (twoSidedShift Bool) k (cs.pi ∘ c) := by
  let : PseudoMetricSpace (ℤ → Bool) := bilateralProductMetric.toPseudoMetricSpace
  rw [isDistProximalTuple_iff_upperDist hk]
  intro ε hε
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (half_pos hε) one_half_lt_one
  have ha_tail : 2 / (2 : ℝ) ^ a < ε := by
    calc 2 / (2 : ℝ) ^ a = 2 * (1 / 2 : ℝ) ^ a := by rw [one_div, inv_pow, div_eq_mul_inv]
      _ < 2 * (ε / 2) := by linarith
      _ = ε := by ring
  let A : Set ℕ :=
    {i'' : ℕ | upperDist hk ((⇑(twoSidedShift Bool))^[i''] ∘ (cs.pi ∘ c)) < ε}
  refine le_antisymm (upperNaturalDensity_le_one A) ?_
  let seq : ℕ → ℕ := fun j ↦ cs.blockStart (j + 1)
  have hstart_tend : Filter.Tendsto (fun j : ℕ ↦ cs.blockStart j) Filter.atTop Filter.atTop :=
    cs.blockStart_strictMono.tendsto_atTop
  have hsucc_mono : StrictMono (fun j : ℕ ↦ j + 1) :=
    strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _
  have hseq_tend : Filter.Tendsto seq Filter.atTop Filter.atTop :=
    (cs.blockStart_strictMono.comp hsucc_mono).tendsto_atTop
  refine (le_upperNaturalDensity_of_tendsto_subseq_eventually
    (B := Set.univ) (seq := seq) (c := 1) (d := 1)
    (err := fun j ↦ (1 : ℝ) / (cs.blockStart j : ℝ) + (2 * a : ℝ) / (seq j : ℝ))
    hseq_tend ?_ ?_ ?_).trans' (by norm_num)
  · refine tendsto_const_nhds.congr' ?_
    refine Filter.Eventually.of_forall fun j ↦ ?_
    have hpos : (0 : ℝ) < seq j := Nat.cast_pos.mpr (cs.blockStart_pos (j + 1))
    dsimp only
    rw [prefixCard_univ, div_self hpos.ne']
  · simpa only [Function.comp_apply, add_zero] using
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hstart_tend).add
        ((tendsto_const_div_atTop_nhds_zero_nat (2 * a : ℝ)).comp hseq_tend)
  · refine Filter.Eventually.of_forall fun j ↦ ?_
    let i := cs.blockStart j
    let q := cs.blockPeriod j
    let r := cs.blockRep j
    let i' := seq j
    have hi'pos : (0 : ℝ) < i' := Nat.cast_pos.mpr (cs.blockStart_pos (j + 1))
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr (cs.blockStart_pos j)
    have hsub : Set.Ico (i + r * q + a) (i' - a) ⊆ A ∩ Set.Iio i' := by
      intro i'' ⟨hi''1, hi''2⟩
      refine ⟨?_, hi''2.trans_le (Nat.sub_le i' a)⟩
      refine upperDist_lt_iff.mpr fun m₁ m₂ _ ↦ ?_
      change rhoDist _ _ < ε
      refine (rhoDist_le_of_eqOn_Icc (a := a) fun z hz ↦ ?_).trans_lt ha_tail
      simp only [comp_apply, twoSidedShift_iterate_apply]
      have hmem_range : i + r * q ≤ z + (i'' : ℤ) ∧ z + (i'' : ℤ) < i' := by
        simp only [Set.mem_Icc] at hz
        omega
      have hz0 : z + (i'' : ℤ) ≠ 0 := by
        have := cs.blockStart_pos j
        omega
      have hnot_u : ∀ b : ℕ, z + (i'' : ℤ) ∉ cs.blockUnion b := fun b hzb ↦ by
        rcases le_or_gt b j with hbj | hjb
        · rcases eq_or_lt_of_le hbj with rfl | hlt
          · have hhi := (cs.blockUnion_subset_Ico b hzb).2
            exact not_le_of_gt hhi hmem_range.1
          · have hhi := (cs.blockUnion_subset_Ico_succ b hzb).2
            have hmono : cs.blockStart (b + 1) ≤ cs.blockStart j :=
              cs.blockStart_strictMono.monotone hlt
            have hle : (cs.blockStart (b + 1) : ℤ) ≤ i + r * q := by
              have : cs.blockStart (b + 1) ≤ i := hmono
              omega
            exact not_le_of_gt hhi (hle.trans hmem_range.1)
        · have hlo := (cs.blockUnion_subset_Ico_succ b hzb).1
          have hmono : i' ≤ cs.blockStart b :=
            cs.blockStart_strictMono.monotone hjb
          have hle : (i' : ℤ) ≤ z + (i'' : ℤ) := (Nat.cast_le.mpr hmono).trans hlo
          exact not_lt_of_ge hle hmem_range.2
      rw [cs.pi_eq_false_of_not_mem_union hz0 hnot_u,
        cs.pi_eq_false_of_not_mem_union hz0 hnot_u]
    have hcard_le : (i' - a) - (i + r * q + a) ≤ prefixCard A i' := by
      calc (i' - a) - (i + r * q + a)
          = (Set.Ico (i + r * q + a) (i' - a)).ncard := by
            rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
        _ ≤ (A ∩ Set.Iio i').ncard :=
            Set.ncard_le_ncard hsub ((Set.finite_Iio i').subset Set.inter_subset_right)
        _ = prefixCard A i' := rfl
    rw [prefixCard_univ, div_self hi'pos.ne', one_mul]
    have hle_real :
        (i' : ℝ) - ((i + r * q + 2 * a : ℕ) : ℝ) ≤ (prefixCard A i' : ℝ) := by
      rcases le_or_gt (i + r * q + 2 * a) i' with hle | hgt
      · have hnat : i' - (i + r * q + 2 * a) ≤ prefixCard A i' := by omega
        have hcast : ((i' - (i + r * q + 2 * a) : ℕ) : ℝ) ≤ (prefixCard A i' : ℝ) := by
          exact_mod_cast hnat
        rwa [Nat.cast_sub hle] at hcast
      · have hneg : (i' : ℝ) - ((i + r * q + 2 * a : ℕ) : ℝ) < 0 := by
          have hcast : (i' : ℝ) < ((i + r * q + 2 * a : ℕ) : ℝ) := by exact_mod_cast hgt
          linarith
        exact hneg.le.trans (Nat.cast_nonneg _)
    have hgap_bound : ((i + r * q : ℕ) : ℝ) / (i' : ℝ) ≤ (1 : ℝ) / (i : ℝ) := by
      rw [div_le_div_iff₀ hi'pos hipos, one_mul]
      have hsucc : i * (i + r * q) < i' := by
        dsimp only [i, r, q, i', seq]
        simpa only [blockRep_def, blockPeriod_def] using cs.blockStart_succ_gt j
      have hcast : ((i + r * q : ℕ) : ℝ) * (i : ℝ) ≤ (i' : ℝ) := by
        exact_mod_cast (by rw [Nat.mul_comm]; exact hsucc.le)
      exact hcast
    have hdiv_le : ((i' : ℝ) - ((i + r * q + 2 * a : ℕ) : ℝ)) / (i' : ℝ) ≤
        (prefixCard A i' : ℝ) / (i' : ℝ) :=
      div_le_div_of_nonneg_right hle_real hi'pos.le
    have hrew : ((i' : ℝ) - ((i + r * q + 2 * a : ℕ) : ℝ)) / (i' : ℝ) =
        1 - (((i + r * q : ℕ) : ℝ) / (i' : ℝ) + (2 * a : ℝ) / (i' : ℝ)) := by
      push_cast
      rw [sub_div, div_self hi'pos.ne', add_div]
    linarith

end CodingScheme

end CodingCompletion

section MainSection1Theorems

private lemma isSeparatedTuple_iff_of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [CompactSpace X] (e : X ≃ₜ Y)
    {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) {n : ℕ} (x : Fin n → X) :
    IsSeparatedTuple g (e ∘ x) ↔ IsSeparatedTuple f x :=
  have : CompactSpace Y := e.compactSpace
  isSeparatedTuple_iff_of_uniformContinuous e.toEquiv
    (CompactSpace.uniformContinuous_of_continuous e.continuous)
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) hconj x

/-- Section 1 technical theorem: for every $F_\sigma$ graph $G$ on
$2^\mathbb{N}$ and $n \ge 2$, there exist an $S$-invariant Cantor (nonempty compact perfect totally
disconnected) set $F \subseteq 2^\mathbb{Z}$ and a continuous injective homomorphism
$\pi \colon 2^\mathbb{N} \to F$ from
$(\mathrm{INJ}^n_{2^\mathbb{N}} \cup \mathrm{CLQ}^{\ge n+1}_G, \mathrm{IND}^{n+1}_G)$ to
$(\mathrm{DSCR}_S, \mathord{\sim}\mathrm{SEP}_S)$ with $F \setminus [\pi(2^\mathbb{N})]_S$
countable (with respect to the product metric $\rho = \mathrm{bilateralProductMetric}$). -/
theorem theorem_technical {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (ℕ → Bool)}
    (hG : G.IsFSigmaGraph) :
    let S := twoSidedShift Bool
    ∃ (F : Set (ℤ → Bool)) (π : (ℕ → Bool) → (ℤ → Bool)),
      S '' F = F ∧
      Descriptive.IsCantorSet F ∧
      Set.range π ⊆ F ∧
      Continuous π ∧
      Injective π ∧
      IsPairSeqHom
        (unionSeqRel (injSeqRel (ℕ → Bool) n) (clqGeSeqRel G (n + 1)))
        (indSeqRel G (n + 1))
        (@distScrambledSeqRel (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace S)
        (@notSeparatedSeqRel (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace S)
        π ∧
      (F \ orbitSat S.toEquiv (Set.range π)).Countable := by
  intro S
  obtain ⟨G_seq, hG_mono, hG_closed, hG_iff⟩ := hG.exists_monotone_isClosed_adjSet
  have hG_eq : unionGraph G_seq = G := by
    ext x y
    rw [unionGraph_adj_iff, ← hG_iff x y]
  let cs := mkCodingScheme hn hG_mono hG_closed
  let F := closure (orbitSat S.toEquiv (Set.range cs.pi))
  obtain ⟨hF_inv, hF_cantor⟩ := cs.closure_orbitSat_pi_isCantorSet
  have hsub : Set.range cs.pi ⊆ F :=
    (subset_orbitSat S.toEquiv (Set.range cs.pi)).trans subset_closure
  refine ⟨F, cs.pi, hF_inv, hF_cantor, hsub, cs.continuous_pi, cs.pi_injective, ?_,
    cs.sdiff_orbitSat_pi_countable⟩
  refine ⟨fun k c hc ↦ ?_, fun k c hc ↦ ?_⟩
  · rw [@mem_distScrambledSeqRel_iff (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace]
    rw [mem_unionSeqRel_iff, mem_injSeqRel_iff, mem_clqGeSeqRel_iff] at hc
    have hk : 2 ≤ k := by
      rcases hc with ⟨rfl, _⟩ | ⟨hle, _⟩ <;> omega
    have hprox := cs.pi_distProximal hk c
    have hhc : c ∈ unionSeqRel (clqGeSeqRel (unionGraph G_seq) (n + 1))
        (injSeqRel (ℕ → Bool) n) k := by
      rcases hc with h | h
      · exact Or.inr h
      · exact Or.inl (hG_eq ▸ h)
    have hsep := cs.pi_hom_distSeparated c hhc
    exact ⟨hprox, hsep⟩
  · rw [← hG_eq] at hc
    exact cs.pi_hom_not_separated c hc

/-- Compatible-metric form of Theorem 1.1: holds simultaneously for
every metric on `ℤ → Bool` inducing `Pi.topologicalSpace`. -/
theorem theorem_technical_forall_metric {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (ℕ → Bool)}
    (hG : G.IsFSigmaGraph) :
    let S := twoSidedShift Bool
    ∃ (F : Set (ℤ → Bool)) (π : (ℕ → Bool) → (ℤ → Bool)),
      S '' F = F ∧
      Descriptive.IsCantorSet F ∧
      Set.range π ⊆ F ∧
      Continuous π ∧
      Injective π ∧
      (F \ orbitSat S.toEquiv (Set.range π)).Countable ∧
      ∀ (m : MetricSpace (ℤ → Bool)),
        m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace →
        IsPairSeqHom
          (unionSeqRel (injSeqRel (ℕ → Bool) n) (clqGeSeqRel G (n + 1)))
          (indSeqRel G (n + 1))
          (@distScrambledSeqRel (ℤ → Bool) m.toPseudoMetricSpace S)
          (@notSeparatedSeqRel (ℤ → Bool) m.toPseudoMetricSpace S)
          π := by
  intro S
  obtain ⟨F, π, hF_inv, hF_cantor, hsub, hπ_cont, hπ_inj, hhom, hcnt⟩ := theorem_technical hn hG
  refine ⟨F, π, hF_inv, hF_cantor, hsub, hπ_cont, hπ_inj, hcnt, fun m hm_top ↦ ?_⟩
  have hm_compact : @CompactSpace (ℤ → Bool) m.toUniformSpace.toTopologicalSpace :=
    hm_top ▸ (inferInstance : CompactSpace (ℤ → Bool))
  have htop_eq : m.toUniformSpace.toTopologicalSpace =
      bilateralProductMetric.toUniformSpace.toTopologicalSpace :=
    hm_top.trans bilateralProductMetric_topology_eq.symm
  refine ⟨fun k c hc ↦ ?_, fun k c hc ↦ ?_⟩
  · rw [mem_distScrambledSeqRel_iff]
    rw [isDistScrambledTuple_iff_of_compact_metric_eq m.toPseudoMetricSpace
      bilateralProductMetric.toPseudoMetricSpace htop_eq hm_compact S (π ∘ c)]
    exact hhom.1 c hc
  · rw [mem_notSeparatedSeqRel_iff]
    rw [isSeparatedTuple_iff_of_compact_metric_eq m.toPseudoMetricSpace
      bilateralProductMetric.toPseudoMetricSpace htop_eq hm_compact S (π ∘ c)]
    exact hhom.2 c hc

private lemma homeomorph_toEquiv_zpow_apply {Z : Type*} [TopologicalSpace Z] (U : Z ≃ₜ Z)
    (q : ℤ) (z : Z) : (U.toEquiv ^ q) z = (U ^ q) z := by
  cases q with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow,
      homeomorph_zpow_natCast_eq_iterate]
    rfl
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    have hinv : U.toEquiv⁻¹ = U.symm.toEquiv := rfl
    rw [hneg, zpow_neg, zpow_natCast, ← inv_pow, hinv, Equiv.Perm.coe_pow,
      ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate]
    rfl

/-- Introduction Theorem 2: for every $F_\sigma$ graph $G$ on
$2^\mathbb{N}$ and $n \ge 2$, there exist a homeomorphism $T \colon 2^\mathbb{N} \to 2^\mathbb{N}$
and a continuous injective homomorphism $\pi \colon 2^\mathbb{N} \to 2^\mathbb{N}$ from
$(\mathrm{INJ}^n_{2^\mathbb{N}} \cup \mathrm{CLQ}^{\ge n+1}_G, \mathrm{IND}^{n+1}_G)$ to
$(\mathrm{DSCR}_T, \mathord{\sim}\mathrm{SCR}_T)$ with $[\pi(2^\mathbb{N})]_T$ co-countable (with
respect to `oneSidedShiftMetricSpace Bool`). -/
theorem introtheorem_technical {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (ℕ → Bool)}
    (hG : G.IsFSigmaGraph) :
    ∃ (T : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (π : (ℕ → Bool) → (ℕ → Bool)),
      Continuous π ∧ Injective π ∧
      IsPairSeqHom
        (unionSeqRel (injSeqRel (ℕ → Bool) n) (clqGeSeqRel G (n + 1)))
        (indSeqRel G (n + 1))
        (@distScrambledSeqRel (ℕ → Bool) (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T)
        (@notScrambledSeqRel (ℕ → Bool) (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T)
        π ∧
      (orbitSat T.toEquiv (Set.range π))ᶜ.Countable := by
  obtain ⟨F, π₀, hF_inv, hF_cantor, hsub, hπ₀_cont, hπ₀_inj, hcnt, hhom_all⟩ :=
    theorem_technical_forall_metric hn hG
  obtain ⟨e⟩ := hF_cantor.nonempty_homeomorph_cantorSpace
  let S := twoSidedShift Bool
  have hS_symm_inv : S.symm '' F = F := by
    conv_lhs => rw [← hF_inv]
    rw [Set.image_image]
    ext y
    simp only [Set.mem_image]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, S.symm_apply_apply],
      fun hy ↦ ⟨y, hy, S.symm_apply_apply y⟩⟩
  let S_F : F ≃ₜ F :=
    { toFun := fun x ↦ ⟨S x.1, by
        have h : S x.1 ∈ S '' F := ⟨x.1, x.2, rfl⟩
        rwa [hF_inv] at h⟩
      invFun := fun x ↦ ⟨S.symm x.1, by
        have h : S.symm x.1 ∈ S.symm '' F := ⟨x.1, x.2, rfl⟩
        rwa [hS_symm_inv] at h⟩
      left_inv := fun x ↦ Subtype.ext (S.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (S.apply_symm_apply x.1)
      continuous_toFun := (S.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ by
        have h : S x.1 ∈ S '' F := ⟨x.1, x.2, rfl⟩
        rwa [hF_inv] at h
      continuous_invFun := (S.symm.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ by
        have h : S.symm x.1 ∈ S.symm '' F := ⟨x.1, x.2, rfl⟩
        rwa [hS_symm_inv] at h }
  let T : (ℕ → Bool) ≃ₜ (ℕ → Bool) := e.symm.trans (S_F.trans e)
  let π : (ℕ → Bool) → (ℕ → Bool) := fun c ↦ e ⟨π₀ c, hsub ⟨c, rfl⟩⟩
  have hconj_e : Semiconj e S_F T := fun x ↦ by
    simp [T]
  have hconj_val : Semiconj (Subtype.val : F → (ℤ → Bool)) S_F S := fun x ↦ rfl
  have hconj_val_symm : Semiconj (Subtype.val : F → (ℤ → Bool)) S_F.symm S.symm := fun x ↦ rfl
  have hconj_val_zpow : ∀ (q : ℤ) (x : F), ((S_F ^ q) x).1 = (S ^ q) x.1 := fun q x ↦ by
    cases q with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
        homeomorph_zpow_natCast_eq_iterate]
      exact hconj_val.iterate_right m x
    | negSucc m =>
      have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
      rw [hneg, ← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
        homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
      exact hconj_val_symm.iterate_right (m + 1) x
  have hπ_cont : Continuous π :=
    e.continuous.comp (hπ₀_cont.subtype_mk fun c ↦ hsub ⟨c, rfl⟩)
  have hπ_inj : Injective π := fun c₁ c₂ h ↦
    hπ₀_inj (congrArg Subtype.val (e.injective h))
  have hsat_cnt : (orbitSat T.toEquiv (Set.range π))ᶜ.Countable := by
    let B_sub : Set F := Subtype.val ⁻¹' (F \ orbitSat S.toEquiv (Set.range π₀))
    have hB_cnt : B_sub.Countable := hcnt.preimage Subtype.val_injective
    have himg_cnt : (e '' B_sub).Countable := hB_cnt.image e
    refine himg_cnt.mono fun w hw ↦ ?_
    refine ⟨e.symm w, ⟨(e.symm w).2, fun hmem ↦ hw ?_⟩, e.apply_symm_apply w⟩
    rw [mem_orbitSat_iff] at hmem ⊢
    obtain ⟨i, y₀, ⟨c, rfl⟩, hy₀⟩ := hmem
    refine ⟨i, π c, ⟨c, rfl⟩, ?_⟩
    have h1 : (S_F.toEquiv ^ i) ⟨π₀ c, hsub ⟨c, rfl⟩⟩ = e.symm w := by
      apply Subtype.ext
      rw [homeomorph_toEquiv_zpow_apply S_F i _, hconj_val_zpow i _,
        ← homeomorph_toEquiv_zpow_apply S i (π₀ c)]
      exact hy₀
    have hz_e := semiconj_homeomorph_zpow (e := e.toEquiv) hconj_e i ⟨π₀ c, hsub ⟨c, rfl⟩⟩
    change (T.toEquiv ^ i) (e ⟨π₀ c, hsub ⟨c, rfl⟩⟩) = w
    calc (T.toEquiv ^ i) (e ⟨π₀ c, hsub ⟨c, rfl⟩⟩)
        = (T ^ i) (e ⟨π₀ c, hsub ⟨c, rfl⟩⟩) := homeomorph_toEquiv_zpow_apply T i _
      _ = e ((S_F ^ i) ⟨π₀ c, hsub ⟨c, rfl⟩⟩) := hz_e.symm
      _ = e ((S_F.toEquiv ^ i) ⟨π₀ c, hsub ⟨c, rfl⟩⟩) :=
          congrArg e (homeomorph_toEquiv_zpow_apply S_F i _).symm
      _ = e (e.symm w) := congrArg e h1
      _ = w := e.apply_symm_apply w
  let pmF : PseudoMetricSpace F :=
    @Subtype.pseudoMetricSpace (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace
      (fun x ↦ x ∈ F)
  have hF_compact : @CompactSpace F pmF.toUniformSpace.toTopologicalSpace :=
    isCompact_iff_compactSpace.mp hF_cantor.isCompact
  have hhom_rho := hhom_all bilateralProductMetric bilateralProductMetric_topology_eq
  refine ⟨T, π, hπ_cont, hπ_inj, ⟨fun k c hc ↦ ?_, fun k c hc ↦ ?_⟩, hsat_cnt⟩
  · rw [@mem_distScrambledSeqRel_iff (ℕ → Bool) (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace]
    let xF : Fin k → F := fun j ↦ ⟨π₀ (c j), hsub ⟨c j, rfl⟩⟩
    have hcomp_e : (π ∘ c) = (fun x : F ↦ e x) ∘ xF := rfl
    have h_on_F : @IsDistScrambledTuple F pmF S_F k xF := by
      have h_on_Z : @IsDistScrambledTuple (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace
          S k (Subtype.val ∘ xF) :=
        hhom_rho.1 c hc
      have hiter : ∀ (m : ℕ) (a b : Fin k),
          @dist F pmF.toDist ((⇑S_F)^[m] (xF a)) ((⇑S_F)^[m] (xF b)) =
            @dist (ℤ → Bool) bilateralProductMetric.toDist
              ((⇑S)^[m] ((Subtype.val ∘ xF) a)) ((⇑S)^[m] ((Subtype.val ∘ xF) b)) :=
        fun m a b ↦ by
          change @dist (ℤ → Bool) bilateralProductMetric.toDist
            ((⇑S_F)^[m] (xF a)).1 ((⇑S_F)^[m] (xF b)).1 = _
          rw [hconj_val.iterate_right m (xF a), hconj_val.iterate_right m (xF b)]
          rfl
      simpa only [@isDistScrambledTuple_def F pmF,
        @isDistScrambledTuple_def (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace,
        @isDistProximalTuple_def F pmF,
        @isDistProximalTuple_def (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace,
        @isDistSeparatedTuple_def F pmF,
        @isDistSeparatedTuple_def (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace,
        hiter] using h_on_Z
    rw [hcomp_e]
    exact (@isDistScrambledTuple_iff_of_homeomorph_compactSpace F (ℕ → Bool) pmF
      (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace hF_compact e S_F T hconj_e k xF).mpr
      h_on_F
  · rw [@mem_notScrambledSeqRel_iff (ℕ → Bool) (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace]
    intro hscr
    have hsepT : @IsSeparatedTuple (ℕ → Bool) (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace
        T k (π ∘ c) := hscr.2
    let xF : Fin k → F := fun j ↦ ⟨π₀ (c j), hsub ⟨c j, rfl⟩⟩
    have hcomp_e : (π ∘ c) = (fun x : F ↦ e x) ∘ xF := rfl
    rw [hcomp_e] at hsepT
    have hsepF : @IsSeparatedTuple F pmF S_F k xF :=
      (@isSeparatedTuple_iff_of_homeomorph_compactSpace F (ℕ → Bool) pmF
        (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace hF_compact e S_F T hconj_e k xF).mp
        hsepT
    have hiter : ∀ (m : ℕ) (a b : Fin k),
        @dist F pmF.toDist ((⇑S_F)^[m] (xF a)) ((⇑S_F)^[m] (xF b)) =
          @dist (ℤ → Bool) bilateralProductMetric.toDist
            ((⇑S)^[m] ((Subtype.val ∘ xF) a)) ((⇑S)^[m] ((Subtype.val ∘ xF) b)) :=
      fun m a b ↦ by
        change @dist (ℤ → Bool) bilateralProductMetric.toDist
          ((⇑S_F)^[m] (xF a)).1 ((⇑S_F)^[m] (xF b)).1 = _
        rw [hconj_val.iterate_right m (xF a), hconj_val.iterate_right m (xF b)]
        rfl
    have hsepZ : @IsSeparatedTuple (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace
        S k (Subtype.val ∘ xF) := by
      simpa only [@isSeparatedTuple_def F pmF,
        @isSeparatedTuple_def (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace,
        hiter] using hsepF
    exact hhom_rho.2 c hc hsepZ

/-- Compatible-metric form of Introduction Theorem 2:
holds simultaneously for every metric on `ℕ → Bool` inducing `Pi.topologicalSpace`. -/
theorem introtheorem_technical_forall_metric {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (ℕ → Bool)}
    (hG : G.IsFSigmaGraph) :
    ∃ (T : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (π : (ℕ → Bool) → (ℕ → Bool)),
      Continuous π ∧ Injective π ∧
      (orbitSat T.toEquiv (Set.range π))ᶜ.Countable ∧
      ∀ (m : MetricSpace (ℕ → Bool)),
        m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace →
        IsPairSeqHom
          (unionSeqRel (injSeqRel (ℕ → Bool) n) (clqGeSeqRel G (n + 1)))
          (indSeqRel G (n + 1))
          (@distScrambledSeqRel (ℕ → Bool) m.toPseudoMetricSpace T)
          (@notScrambledSeqRel (ℕ → Bool) m.toPseudoMetricSpace T)
          π := by
  obtain ⟨T, π, hπ_cont, hπ_inj, hhom, hsat⟩ := introtheorem_technical hn hG
  refine ⟨T, π, hπ_cont, hπ_inj, hsat, fun m hm_top ↦ ⟨fun k c hc ↦ ?_, fun k c hc ↦ ?_⟩⟩
  · have hm_compact : @CompactSpace (ℕ → Bool) m.toUniformSpace.toTopologicalSpace :=
      hm_top ▸ (inferInstance : CompactSpace (ℕ → Bool))
    rw [mem_distScrambledSeqRel_iff]
    rw [@isDistScrambledTuple_iff_of_compact_metric_eq (ℕ → Bool)
      m.toPseudoMetricSpace (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace
      hm_top hm_compact T k (π ∘ c)]
    exact hhom.1 c hc
  · have hm_compact : @CompactSpace (ℕ → Bool) m.toUniformSpace.toTopologicalSpace :=
      hm_top ▸ (inferInstance : CompactSpace (ℕ → Bool))
    rw [mem_notScrambledSeqRel_iff]
    rw [@isScrambledTuple_iff_of_compact_metric_eq (ℕ → Bool)
      m.toPseudoMetricSpace (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace
      hm_top hm_compact T k (π ∘ c)]
    exact hhom.2 c hc

/-- Proposition 1.4:
if $X$ is a Polish Borel space, $Y$ is a metric measurable space (strictly generalizing Polish
Borel spaces $Y$ and $n \ge 3$ from the source), $G$ is a Borel graph on $X$, $T : Y \to Y$ is a
Borel automorphism, $B \subseteq Y$ is an $n$-scrambled uncountable Borel set, $\pi : X \to Y$ is
an injective Borel homomorphism from $\mathrm{IND}^n_G$ to $\mathord{\sim}\mathrm{SCR}_T$, and
$[\pi(X)]_T$ is co-countable, then $G$ has a perfect clique. -/
theorem proposition_perfect {n : ℕ}
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y]
    {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {T : Equiv.Perm Y} (hT : Measurable T) (hT_symm : Measurable T.symm)
    {B : Set Y} (hB_meas : MeasurableSet B) (hB_unc : ¬ B.Countable)
    (hB_scr : Dynamics.IsNScrambledSet T n B)
    {π : X → Y} (hπ_meas : Measurable π) (hπ_inj : Injective π)
    (hπ_hom : IsSeqHom (indSeqRel G n) (notScrambledSeqRel T) π)
    (hsat : (orbitSat T (Set.range π))ᶜ.Countable) :
    ∃ P : Set X, P.Nonempty ∧ Perfect P ∧ G.IsClique P := by
  have hB_inter_unc : ¬ (B ∩ orbitSat T (Set.range π)).Countable := by
    intro hcnt
    apply hB_unc
    have hsub : B ⊆ (B ∩ orbitSat T (Set.range π)) ∪ (orbitSat T (Set.range π))ᶜ := fun y hy ↦ by
      by_cases ho : y ∈ orbitSat T (Set.range π)
      · exact Or.inl ⟨hy, ho⟩
      · exact Or.inr ho
    exact (hcnt.union hsat).mono hsub
  have hunion_eq : B ∩ orbitSat T (Set.range π) = ⋃ i : ℤ, B ∩ ((T ^ i) '' Set.range π) := by
    rw [orbitSat_def, Set.inter_iUnion]
  rw [hunion_eq] at hB_inter_unc
  obtain ⟨i, hi_unc⟩ : ∃ i : ℤ, ¬ (B ∩ ((T ^ i) '' Set.range π)).Countable := by
    by_contra! hall
    exact hB_inter_unc (Set.countable_iUnion hall)
  have hTi_meas : Measurable (⇑(T ^ i)) := by
    cases i with
    | ofNat m =>
      have h : (⇑(T ^ Int.ofNat m)) = (⇑T)^[m] := by
        ext y; simp [zpow_natCast, Equiv.Perm.coe_pow]
      rw [h]
      exact hT.iterate m
    | negSucc m =>
      have h : (⇑(T ^ Int.negSucc m)) = (⇑T.symm)^[m + 1] := by
        ext y
        have h1 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
        have heq : T ^ Int.negSucc m = T.symm ^ (m + 1) := by
          rw [h1, zpow_neg, zpow_natCast, ← inv_pow]
          rfl
        rw [heq, Equiv.Perm.coe_pow]
      rw [h]
      exact hT_symm.iterate (m + 1)
  let f : X → Y := ⇑(T ^ i) ∘ π
  have hf_meas : Measurable f := hTi_meas.comp hπ_meas
  have hf_inj : Injective f := (T ^ i).injective.comp hπ_inj
  let A : Set X := f ⁻¹' B
  have hA_meas : MeasurableSet A := hB_meas.preimage hf_meas
  have hA_unc : ¬ A.Countable := by
    intro hcnt
    apply hi_unc
    refine (hcnt.image f).mono ?_
    rintro y ⟨hyB, x, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, hyB, rfl⟩
  obtain ⟨C, hCA, hC_cantor, hC_hom⟩ :=
    hG.exists_isCantorSet_subset_isClique_or_isIndepSet_of_measurableSet hA_meas hA_unc
  rcases hC_hom with hclq | hind
  · exact ⟨C, hC_cantor.nonempty, hC_cantor.perfect, hclq⟩
  · exfalso
    have hC_inf : C.Infinite := by
      rw [← Set.not_finite]
      intro hfin
      exact hC_cantor.not_countable hfin.countable
    obtain ⟨S, hSC, hS_card⟩ := hC_inf.exists_subset_card_eq n
    let x : Fin n → X := fun j ↦ (S.equivFinOfCardEq hS_card).symm j
    have hx_inj : Injective x := fun j₁ j₂ h ↦
      (S.equivFinOfCardEq hS_card).symm.injective (Subtype.ext h)
    have hx_range : Set.range x ⊆ C := by
      rintro _ ⟨j, rfl⟩
      exact hSC ((S.equivFinOfCardEq hS_card).symm j).2
    have hx_ind : x ∈ indSeqRel G n n :=
      ⟨rfl, hx_inj, hind.mono hx_range⟩
    have hnot_scr := hπ_hom x hx_ind
    rw [mem_notScrambledSeqRel_iff] at hnot_scr
    have hfx_range : Set.range (f ∘ x) ⊆ B := by
      rintro _ ⟨j, rfl⟩
      exact hCA (hx_range ⟨j, rfl⟩)
    have hfx_scr := hB_scr.2 (f ∘ x) (hf_inj.comp hx_inj) hfx_range
    have hcomp_zpow : f ∘ x = (T ^ i) ∘ (π ∘ x) := rfl
    rw [hcomp_zpow, isScrambledTuple_comp_zpow_iff] at hfx_scr
    exact hnot_scr hfx_scr

end MainSection1Theorems

end Papers.arxiv_2609_00514
