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
public import Papers.arxiv_2609_00514.Defs

import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic

/-!
# Hypergraph Homomorphisms of the Coding Map (`arXiv:2609.00514` §1)

This module proves injectivity and the forward and backward hypergraph-homomorphism properties of
the coding map $\pi \colon 2^\mathbb{N} \to 2^\mathbb{Z}$ from Section 1 of B. Miller,
*"$n$-Scrambled Cantor Sets"* (`arXiv:2609.00514`, 2026-09-24):

1. **Injectivity of $\pi$ (`Papers.arxiv_2609_00514.CodingScheme.pi_injective`)**:
   projection blocks separate distinct points of Cantor space.
2. **Clique/tuple separation homomorphism (`CodingScheme.pi_hom_distSeparated`)**:
   $\pi$ sends $\mathrm{CLQ}^{\ge n+1}_G \cup \mathrm{INJ}^n_{2^\mathbb{N}}$ into
   $\mathrm{DSEP}_S$ on $(2^\mathbb{Z}, \rho)$.
3. **Independent-set non-separation homomorphism (`CodingScheme.pi_hom_not_separated`)**:
   $\pi$ sends $\mathrm{IND}^{n+1}_G$ into $\mathord{\sim}\mathrm{SEP}_S$ on $(2^\mathbb{Z}, \rho)$.
4. **Block-isolation and periodicity helpers**:
   `CodingScheme.blockUnion_window_unique`, `CodingScheme.blockCopy_gap_ge_blockWidth`,
   `CodingScheme.pi_block_period_eval`, `CodingScheme.pi_block_single_true_in_copy`, and
   `Papers.arxiv_2609_00514.continuous_zpow_homeomorph`.

## Main declarations

- `Papers.arxiv_2609_00514.unionGraph`
- `Papers.arxiv_2609_00514.continuous_zpow_homeomorph`
- `Papers.arxiv_2609_00514.CodingScheme.pi_injective`
- `Papers.arxiv_2609_00514.CodingScheme.pi_hom_distSeparated`
- `Papers.arxiv_2609_00514.CodingScheme.pi_hom_not_separated`
- `Papers.arxiv_2609_00514.CodingScheme.blockUnion_window_unique`
- `Papers.arxiv_2609_00514.CodingScheme.blockCopy_gap_ge_blockWidth`
- `Papers.arxiv_2609_00514.CodingScheme.pi_block_period_eval`
- `Papers.arxiv_2609_00514.CodingScheme.pi_block_single_true_in_copy`

## Source correspondence

- `threescrambled.tex` (§1, `arXiv:2609.00514`):
  - `\label{lemma:injective}`: `Papers.arxiv_2609_00514.CodingScheme.pi_injective`.
  - Unlabelled §1 homomorphism lemmas (lines 315–383): `pi_hom_distSeparated`,
    `pi_hom_not_separated`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_00514

open Dynamics Filter Function Set Topology
open scoped Topology

section CodingSchemeProofs

/-- Exhausted simple graph `⨆ m, G_seq m` on Cantor space `ℕ → Bool`. -/
def unionGraph (G_seq : ℕ → SimpleGraph (ℕ → Bool)) : SimpleGraph (ℕ → Bool) where
  Adj x y := ∃ m : ℕ, (G_seq m).Adj x y
  symm := ⟨fun _ _ ⟨m, h⟩ ↦ ⟨m, h.symm⟩⟩
  loopless := ⟨fun x ⟨m, h⟩ ↦ (G_seq m).loopless.irrefl x h⟩

@[simp]
lemma unionGraph_adj_iff {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {x y : ℕ → Bool} :
    (unionGraph G_seq).Adj x y ↔ ∃ m : ℕ, (G_seq m).Adj x y := Iff.rfl

/-- Continuity of every integer power `S.toEquiv ^ i` of a self-homeomorphism `S : X ≃ₜ X`. -/
lemma continuous_zpow_homeomorph {X : Type*} [TopologicalSpace X] (S : X ≃ₜ X) (i : ℤ) :
    Continuous (⇑(S.toEquiv ^ i)) := by
  cases i with
  | ofNat m =>
    have h : (⇑(S.toEquiv ^ Int.ofNat m)) = (⇑S)^[m] := by
      ext z
      change (S.toEquiv ^ (m : ℤ)) z = _
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      rfl
    rw [h]
    exact S.continuous.iterate m
  | negSucc m =>
    have h : (⇑(S.toEquiv ^ Int.negSucc m)) = (⇑S.symm)^[m + 1] := by
      ext z
      have h1 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
      have heq : S.toEquiv ^ Int.negSucc m = S.symm.toEquiv ^ (m + 1) := by
        rw [h1, zpow_neg, zpow_natCast, ← inv_pow]
        rfl
      rw [heq, Equiv.Perm.coe_pow]
      rfl
    rw [h]
    exact S.symm.continuous.iterate (m + 1)

namespace CodingScheme

variable {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ} (cs : CodingScheme G_seq n)

private lemma pi_proj_eval {j m t p : ℕ} (htag : cs.tagEquiv j = .proj m) (ht : t < cs.blockRep j)
    (hp : p = cs.blockStart j + t * cs.blockPeriod j) (c : ℕ → Bool) :
    cs.pi c p = c m := by
  have hcopy : (p : ℤ) ∈ cs.blockCopy j t := by
    rw [mem_blockCopy_iff, hp]
    omega
  have hunion : (p : ℤ) ∈ cs.blockUnion j := cs.blockCopy_subset_blockUnion ht hcopy
  rcases hcm : c m with _ | _
  · rw [Bool.eq_false_iff]
    intro htrue
    rw [cs.pi_eq_true_iff_of_mem_blockUnion hunion, Int.toNat_natCast,
      cs.blockMatches_proj_iff htag] at htrue
    exact Bool.false_ne_true (hcm ▸ htrue.2)
  · exact cs.pi_eq_true_of_blockMatches
      ((cs.blockMatches_proj_iff htag c p).mpr ⟨⟨t, ht, hp⟩, hcm⟩)

private lemma pi_pairBlock_ne_of_label_ne {j ℓ t : ℕ} {q : (Fin ℓ → Bool) → Fin n}
    {hq : IsNearBijection q} (htag : cs.tagEquiv j = .pairBlock ℓ q hq) (ht : t < cs.blockRep j)
    {c₁ c₂ : ℕ → Bool} (hneq : q (restrictPrefix c₁ ℓ) ≠ q (restrictPrefix c₂ ℓ)) :
    ∃ u : ℕ, (u : ℤ) ∈ cs.blockCopy j t ∧ cs.pi c₁ u ≠ cs.pi c₂ u := by
  have hswap : ∀ {a b : ℕ → Bool}, 0 < (q (restrictPrefix a ℓ)).val →
      q (restrictPrefix a ℓ) ≠ q (restrictPrefix b ℓ) →
      ∃ u : ℕ, (u : ℤ) ∈ cs.blockCopy j t ∧ cs.pi a u = true ∧ cs.pi b u = false := by
    intro a b ha hne
    let u := cs.blockStart j + t * cs.blockPeriod j + ((q (restrictPrefix a ℓ)).val - 1)
    have hlt_n : (q (restrictPrefix a ℓ)).val < n := (q (restrictPrefix a ℓ)).isLt
    have hn2 : 2 ≤ n := cs.hn
    have hw : cs.blockWidth j = n - 2 := by
      rw [blockWidth_def, htag, tagWidth_pairBlock]
    have hcopy : (u : ℤ) ∈ cs.blockCopy j t := by
      rw [mem_blockCopy_iff, hw]
      omega
    have hunion : (u : ℤ) ∈ cs.blockUnion j := cs.blockCopy_subset_blockUnion ht hcopy
    refine ⟨u, hcopy, cs.pi_eq_true_of_blockMatches
      ((cs.blockMatches_pairBlock_iff htag a u).mpr ⟨ha, t, ht, rfl⟩), ?_⟩
    rw [Bool.eq_false_iff]
    intro htrue
    rw [cs.pi_eq_true_iff_of_mem_blockUnion hunion, Int.toNat_natCast,
      cs.blockMatches_pairBlock_iff htag] at htrue
    obtain ⟨_, t', ht', hu_eq⟩ := htrue
    have hlt_b : (q (restrictPrefix b ℓ)).val < n := (q (restrictPrefix b ℓ)).isLt
    have hcopy' : (u : ℤ) ∈ cs.blockCopy j t' := by
      rw [mem_blockCopy_iff, hw]
      omega
    have ht_eq : t' = t := by
      by_contra htdiff
      exact Set.disjoint_left.mp (cs.blockCopy_disjoint htdiff) hcopy' hcopy
    subst ht_eq
    have hval_eq : (q (restrictPrefix a ℓ)).val = (q (restrictPrefix b ℓ)).val := by omega
    exact hne (Fin.ext hval_eq)
  rcases Nat.eq_zero_or_pos (q (restrictPrefix c₁ ℓ)).val with h1 | h1
  · have h2 : 0 < (q (restrictPrefix c₂ ℓ)).val := by
      by_contra h0
      have h0' : (q (restrictPrefix c₂ ℓ)).val = 0 := by omega
      exact hneq (Fin.ext (h1.trans h0'.symm))
    obtain ⟨u, hu, htrue, hfalse⟩ := hswap h2 hneq.symm
    exact ⟨u, hu, by rw [hfalse, htrue]; decide⟩
  · obtain ⟨u, hu, htrue, hfalse⟩ := hswap h1 hneq
    exact ⟨u, hu, by rw [htrue, hfalse]; decide⟩

private lemma pi_cliqueBlock_ne_of_label_ne {j ℓ m n' t : ℕ} {hn' : n < n'}
    {q : (Fin ℓ → Bool) → Fin n'} {hq : IsNearBijection q}
    {hclq : ∀ (a b : Fin n') (ha : a.val ≠ 0) (hb : b.val ≠ 0), a < b →
      ∀ d d' : ℕ → Bool,
        d ∈ prefixCylinder (nearBijectionInv hq ha) →
        d' ∈ prefixCylinder (nearBijectionInv hq hb) →
        approxRel G_seq ℓ m d d'}
    (htag : cs.tagEquiv j = .cliqueBlock ℓ m n' hn' q hq hclq) (ht : t < cs.blockRep j)
    {c₁ c₂ : ℕ → Bool} (hneq : q (restrictPrefix c₁ ℓ) ≠ q (restrictPrefix c₂ ℓ)) :
    ∃ u : ℕ, (u : ℤ) ∈ cs.blockCopy j t ∧ cs.pi c₁ u ≠ cs.pi c₂ u := by
  have hswap : ∀ {a b : ℕ → Bool}, 0 < (q (restrictPrefix a ℓ)).val →
      q (restrictPrefix a ℓ) ≠ q (restrictPrefix b ℓ) →
      ∃ u : ℕ, (u : ℤ) ∈ cs.blockCopy j t ∧ cs.pi a u = true ∧ cs.pi b u = false := by
    intro a b ha hne
    let u :=
      cs.blockStart j + t * cs.blockPeriod j + ((q (restrictPrefix a ℓ)).val - 1) * (m + 1)
    have hlt_n' : (q (restrictPrefix a ℓ)).val < n' := (q (restrictPrefix a ℓ)).isLt
    have hn2 : 2 ≤ n := cs.hn
    have hw : cs.blockWidth j = (m + 1) * (n' - 2) := by
      rw [blockWidth_def, htag, tagWidth_cliqueBlock]
    have hmul : ((q (restrictPrefix a ℓ)).val - 1) * (m + 1) ≤ (m + 1) * (n' - 2) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left (m + 1) (by omega)
    have hcopy : (u : ℤ) ∈ cs.blockCopy j t := by
      rw [mem_blockCopy_iff, hw]
      omega
    have hunion : (u : ℤ) ∈ cs.blockUnion j := cs.blockCopy_subset_blockUnion ht hcopy
    refine ⟨u, hcopy, cs.pi_eq_true_of_blockMatches
      ((cs.blockMatches_cliqueBlock_iff htag a u).mpr ⟨ha, t, ht, rfl⟩), ?_⟩
    rw [Bool.eq_false_iff]
    intro htrue
    rw [cs.pi_eq_true_iff_of_mem_blockUnion hunion, Int.toNat_natCast,
      cs.blockMatches_cliqueBlock_iff htag] at htrue
    obtain ⟨_, t', ht', hu_eq⟩ := htrue
    have hlt_b : (q (restrictPrefix b ℓ)).val < n' := (q (restrictPrefix b ℓ)).isLt
    have hmul_b : ((q (restrictPrefix b ℓ)).val - 1) * (m + 1) ≤ (m + 1) * (n' - 2) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left (m + 1) (by omega)
    have hcopy' : (u : ℤ) ∈ cs.blockCopy j t' := by
      rw [mem_blockCopy_iff, hw]
      omega
    have ht_eq : t' = t := by
      by_contra htdiff
      exact Set.disjoint_left.mp (cs.blockCopy_disjoint htdiff) hcopy' hcopy
    subst ht_eq
    have hmul_eq : ((q (restrictPrefix a ℓ)).val - 1) * (m + 1) =
        ((q (restrictPrefix b ℓ)).val - 1) * (m + 1) := by omega
    have hpred_eq := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) hmul_eq
    have hval_eq : (q (restrictPrefix a ℓ)).val = (q (restrictPrefix b ℓ)).val := by omega
    exact hne (Fin.ext hval_eq)
  rcases Nat.eq_zero_or_pos (q (restrictPrefix c₁ ℓ)).val with h1 | h1
  · have h2 : 0 < (q (restrictPrefix c₂ ℓ)).val := by
      by_contra h0
      have h0' : (q (restrictPrefix c₂ ℓ)).val = 0 := by omega
      exact hneq (Fin.ext (h1.trans h0'.symm))
    obtain ⟨u, hu, htrue, hfalse⟩ := hswap h2 hneq.symm
    exact ⟨u, hu, by rw [hfalse, htrue]; decide⟩
  · obtain ⟨u, hu, htrue, hfalse⟩ := hswap h1 hneq
    exact ⟨u, hu, by rw [htrue, hfalse]; decide⟩

/-- Lemma 1.2: the coding map $\pi \colon 2^\mathbb{N} \to
2^\mathbb{Z}$ is injective. -/
theorem pi_injective : Injective cs.pi := by
  intro c d hcd
  funext k
  let j := cs.tagEquiv.symm (.proj k)
  have htag : cs.tagEquiv j = .proj k := cs.tagEquiv.apply_symm_apply (.proj k)
  have ht : 0 < cs.blockRep j := cs.blockRep_pos j
  have hc := cs.pi_proj_eval htag ht (p := cs.blockStart j) (by simp) c
  have hd := cs.pi_proj_eval htag ht (p := cs.blockStart j) (by simp) d
  rw [← hc, ← hd, hcd]

private lemma exists_prefix_length_inj_and_ne_zero {n' : ℕ} (c : Fin n' → (ℕ → Bool))
    (hinj : Injective c) (h0 : ∀ k : Fin n', k.val ≠ 0 → c k ≠ fun _ ↦ false) :
    ∃ L₀ : ℕ, n' < 2 ^ L₀ ∧
      (∀ ℓ : ℕ, L₀ ≤ ℓ →
        Injective (fun k : Fin n' ↦ restrictPrefix (c k) ℓ) ∧
        (∀ k : Fin n', k.val ≠ 0 → restrictPrefix (c k) ℓ ≠ fun _ ↦ false)) := by
  classical
  have hpair : ∀ p : Fin n' × Fin n', ∃ i : ℕ, p.1 ≠ p.2 → c p.1 i ≠ c p.2 i := fun p ↦ by
    by_cases h : p.1 = p.2
    · exact ⟨0, fun hp ↦ False.elim (hp h)⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun heq ↦ h (hinj heq))
      exact ⟨i, fun _ ↦ hi⟩
  choose ip hip using hpair
  have hzero : ∀ k : Fin n', ∃ i : ℕ, k.val ≠ 0 → c k i ≠ false := fun k ↦ by
    by_cases hk : k.val = 0
    · exact ⟨0, fun hne ↦ False.elim (hne hk)⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp (h0 k hk)
      exact ⟨i, fun _ ↦ hi⟩
  choose iz hiz using hzero
  let m₁ := (Finset.univ : Finset (Fin n' × Fin n')).sup ip
  let m₂ := (Finset.univ : Finset (Fin n')).sup iz
  let L₀ := max (n' + 1) (max m₁ m₂ + 1)
  refine ⟨L₀, (by omega : n' < L₀).trans Nat.lt_two_pow_self,
    fun ℓ hℓ ↦ ⟨fun a b hab ↦ ?_, fun k hk heq ↦ ?_⟩⟩
  · by_contra hne
    have hle : ip (a, b) < ℓ :=
      (Finset.le_sup (f := ip) (Finset.mem_univ (a, b))).trans_lt (by omega)
    have hval := congrFun hab ⟨ip (a, b), hle⟩
    exact hip (a, b) hne hval
  · have hle : iz k < ℓ := (Finset.le_sup (f := iz) (Finset.mem_univ k)).trans_lt (by omega)
    have hval := congrFun heq ⟨iz k, hle⟩
    exact hiz k hk hval

include cs in
private lemma exists_stage_of_isClique_fin {n' : ℕ} {c : Fin n' → (ℕ → Bool)} (hinj : Injective c)
    (hclq : (unionGraph G_seq).IsClique (Set.range c)) :
    ∃ m : ℕ, ∀ j k : Fin n', j ≠ k → (G_seq m).Adj (c j) (c k) := by
  classical
  have hpair : ∀ p : Fin n' × Fin n', ∃ m : ℕ, p.1 ≠ p.2 → (G_seq m).Adj (c p.1) (c p.2) :=
    fun p ↦ by
      by_cases h : p.1 = p.2
      · exact ⟨0, fun hp ↦ False.elim (hp h)⟩
      · have hadj : (unionGraph G_seq).Adj (c p.1) (c p.2) :=
          hclq ⟨p.1, rfl⟩ ⟨p.2, rfl⟩ (fun heq ↦ h (hinj heq))
        obtain ⟨m, hm⟩ := unionGraph_adj_iff.mp hadj
        exact ⟨m, fun _ ↦ hm⟩
  choose mp hmp using hpair
  refine ⟨Finset.univ.sup mp, fun j k hjk ↦ ?_⟩
  exact cs.graph_mono (Finset.le_sup (f := mp) (Finset.mem_univ (j, k))) (hmp (j, k) hjk)

private lemma exists_strictMono_of_injective_nat {f : ℕ → ℕ} (hf : Injective f) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ StrictMono (f ∘ sub) := by
  have hfreq : ∀ M : ℕ, ∃ k ≥ M, M ≤ f k := fun M ↦ by
    by_contra! hle
    have hinj : InjOn f (Set.Ici M) := hf.injOn
    have himg : f '' Set.Ici M ⊆ (Finset.range M : Set ℕ) := by
      rintro _ ⟨k, hk, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hle k hk))
    have hinf : (Set.Ici M : Set ℕ).Infinite := Set.Ici_infinite M
    exact (hinf.image hinj).not_finite ((Finset.finite_toSet _).subset himg)
  have hex : ∀ k m : ℕ, ∃ k' > k, m < f k' := fun k m ↦ by
    obtain ⟨k', hk1, hk2⟩ := hfreq (max (k + 1) (m + 1))
    exact ⟨k', by omega, by omega⟩
  choose next hnext1 hnext2 using hex
  let seq : ℕ → ℕ := Nat.rec 0 fun _ cur ↦ next cur (f cur)
  have hstep : ∀ s : ℕ, seq s < seq (s + 1) ∧ f (seq s) < f (seq (s + 1)) := fun s ↦
    ⟨hnext1 _ _, hnext2 _ _⟩
  exact ⟨seq, strictMono_nat_of_lt_succ fun s ↦ (hstep s).1,
    strictMono_nat_of_lt_succ fun s ↦ (hstep s).2⟩

private lemma isDistSeparatedTuple_of_block_witness {k : ℕ} (hk : 2 ≤ k)
    (x : Fin k → (ℕ → Bool)) (Q : ℕ) (hQ : 0 < Q) (idx : ℕ → ℕ) (hidx : StrictMono idx)
    (hper : ∀ s : ℕ, cs.blockPeriod (idx s) = Q)
    (hsep : ∀ s (t : ℕ), t < cs.blockRep (idx s) → ∀ a b : Fin k, a < b →
      ∃ u : ℕ, (u : ℤ) ∈ cs.blockCopy (idx s) t ∧ cs.pi (x a) u ≠ cs.pi (x b) u) :
    @Dynamics.IsDistSeparatedTuple (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace
      (twoSidedShift Bool) k (cs.pi ∘ x) := by
  let : PseudoMetricSpace (ℤ → Bool) := bilateralProductMetric.toPseudoMetricSpace
  rw [isDistSeparatedTuple_iff_upperNaturalDensity hk]
  refine ⟨(1 / 2 : ℝ) ^ Q, by positivity, ?_⟩
  let A : Set ℕ :=
    {i' : ℕ | (1 / 2 : ℝ) ^ Q ≤
      lowerDist hk ((⇑(twoSidedShift Bool))^[i'] ∘ (cs.pi ∘ x))}
  refine le_antisymm (upperNaturalDensity_le_one A) ?_
  let seq : ℕ → ℕ := fun s ↦ cs.blockStart (idx s) + cs.blockRep (idx s) * Q
  have hstart_tend : Filter.Tendsto (fun s : ℕ ↦ cs.blockStart (idx s))
      Filter.atTop Filter.atTop :=
    (cs.blockStart_strictMono.comp hidx).tendsto_atTop
  have hseq_tend : Filter.Tendsto seq Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
    obtain ⟨S, hS⟩ := Filter.tendsto_atTop_atTop.mp hstart_tend M
    refine ⟨S, fun s hs ↦ ?_⟩
    exact (hS s hs).trans (Nat.le_add_right _ _)
  refine (le_upperNaturalDensity_of_tendsto_subseq_eventually
    (B := Set.univ) (seq := seq) (c := 1) (d := 1)
    (err := fun s ↦ (1 : ℝ) / (cs.blockStart (idx s) : ℝ)) hseq_tend ?_ ?_ ?_).trans'
    (by norm_num)
  · refine tendsto_const_nhds.congr' ?_
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hpos : (0 : ℝ) < seq s :=
      Nat.cast_pos.mpr (Nat.add_pos_left (cs.blockStart_pos (idx s)) _)
    dsimp only
    rw [prefixCard_univ, div_self hpos.ne']
  · exact (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hstart_tend
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    let j := idx s
    let i₀ := cs.blockStart j
    let r₀ := cs.blockRep j
    have hseq_eq : seq s = i₀ + r₀ * Q := rfl
    have hsub : Set.Ico i₀ (seq s) ⊆ A ∩ Set.Iio (seq s) := by
      intro i' ⟨hi1, hi2⟩
      refine ⟨?_, hi2⟩
      refine le_lowerDist_iff.mpr fun a b hab ↦ ?_
      let t := (i' - i₀) / Q
      let rem := (i' - i₀) % Q
      have ht : t < r₀ := by
        have hlt : i' - i₀ < r₀ * Q := by omega
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hrem : rem < Q := Nat.mod_lt _ hQ
      have hi'_eq : i' = i₀ + t * Q + rem := by
        have hdiv := Nat.div_add_mod (i' - i₀) Q
        rw [Nat.mul_comm Q t] at hdiv
        omega
      obtain ⟨u, hu_copy, hu_ne⟩ := hsep s t ht a b hab
      rw [mem_blockCopy_iff, hper s] at hu_copy
      have hw : cs.blockWidth j < Q := by
        rw [← hper s]
        exact cs.blockWidth_lt_blockPeriod j
      let z : ℤ := (u : ℤ) - (i' : ℤ)
      have hz_abs : z.natAbs ≤ Q := by
        have h1 : (i₀ : ℤ) + (t * Q : ℕ) ≤ (u : ℤ) := by exact_mod_cast hu_copy.1
        have h2 : (u : ℤ) ≤ (i₀ : ℤ) + (t * Q : ℕ) + (cs.blockWidth j : ℤ) := by
          exact_mod_cast hu_copy.2
        have h3 : (i' : ℤ) = (i₀ : ℤ) + (t * Q : ℕ) + (rem : ℤ) := by exact_mod_cast hi'_eq
        change Int.natAbs ((u : ℤ) - (i' : ℤ)) ≤ Q
        omega
      have hshift_ne :
          ((⇑(twoSidedShift Bool))^[i'] (cs.pi (x a))) z ≠
            ((⇑(twoSidedShift Bool))^[i'] (cs.pi (x b))) z := by
        rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
        have hzu : z + (i' : ℤ) = (u : ℤ) := by dsimp [z]; omega
        rwa [hzu]
      have hpow_le : (1 / 2 : ℝ) ^ Q ≤ (1 / 2 : ℝ) ^ z.natAbs :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hz_abs
      have hdist_ge : (1 / 2 : ℝ) ^ z.natAbs ≤
          dist ((⇑(twoSidedShift Bool))^[i'] (cs.pi (x a)))
            ((⇑(twoSidedShift Bool))^[i'] (cs.pi (x b))) := by
        change (1 / 2 : ℝ) ^ z.natAbs ≤ rhoDist _ _
        exact le_rhoDist_of_ne hshift_ne
      exact hpow_le.trans hdist_ge
    have hcard_le : seq s - i₀ ≤ prefixCard A (seq s) := by
      calc seq s - i₀ = (Set.Ico i₀ (seq s)).ncard := by
            rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
        _ ≤ (A ∩ Set.Iio (seq s)).ncard :=
            Set.ncard_le_ncard hsub ((Set.finite_Iio (seq s)).subset Set.inter_subset_right)
        _ = prefixCard A (seq s) := rfl
    have hpos_i : (0 : ℝ) < i₀ := Nat.cast_pos.mpr (cs.blockStart_pos j)
    have hpos_seq : (0 : ℝ) < seq s :=
      Nat.cast_pos.mpr (Nat.add_pos_left (cs.blockStart_pos j) _)
    rw [prefixCard_univ, div_self hpos_seq.ne', one_mul]
    have h1 : (1 : ℝ) - (1 : ℝ) / (i₀ : ℝ) ≤ ((seq s - i₀ : ℕ) : ℝ) / (seq s : ℝ) := by
      have hsub_eq : seq s - i₀ = r₀ * Q := by omega
      rw [hsub_eq, le_div_iff₀ hpos_seq, sub_mul, one_mul, div_mul_eq_mul_div,
        sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add, one_mul, le_div_iff₀ hpos_i]
      have hseq_r : (seq s : ℝ) = (i₀ : ℝ) + (r₀ : ℝ) * (Q : ℝ) := by
        dsimp [seq]; push_cast; rfl
      have hr_r : (r₀ : ℝ) = (i₀ : ℝ) ^ 2 := by
        dsimp only [r₀, i₀]
        rw [cs.blockRep_def j]
        push_cast
        rfl
      have hrQ : ((r₀ * Q : ℕ) : ℝ) = (i₀ : ℝ) ^ 2 * (Q : ℝ) := by
        rw [Nat.cast_mul, hr_r]
      have hQ_r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      have hi_r : (1 : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast cs.blockStart_pos j
      rw [hseq_r, hr_r, hrQ]
      nlinarith [sq_nonneg (i₀ : ℝ)]
    have h2 : ((seq s - i₀ : ℕ) : ℝ) / (seq s : ℝ) ≤
        (prefixCard A (seq s) : ℝ) / (seq s : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hpos_seq.le
    exact h1.trans h2

/-- Section 1 homomorphism lemma (`\label{section:coding}`, lines 315–347):
$\pi$ is a homomorphism from $\mathrm{CLQ}^{\ge n+1}_G \cup \mathrm{INJ}^n_{2^\mathbb{N}}$ to
$\mathrm{DSEP}_S$. -/
theorem pi_hom_distSeparated :
    IsSeqHom
      (unionSeqRel (clqGeSeqRel (unionGraph G_seq) (n + 1)) (injSeqRel (ℕ → Bool) n))
      (@distSeparatedSeqRel (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace
        (twoSidedShift Bool))
      cs.pi := by
  classical
  let : PseudoMetricSpace (ℤ → Bool) := bilateralProductMetric.toPseudoMetricSpace
  intro k c hc
  rw [mem_distSeparatedSeqRel_iff]
  have hk_ge : n ≤ k ∧ Injective c ∧ (n < k → (unionGraph G_seq).IsClique (Set.range c)) := by
    rw [mem_unionSeqRel_iff, mem_clqGeSeqRel_iff, mem_injSeqRel_iff] at hc
    rcases hc with ⟨hle, hinj, hclq⟩ | ⟨hk_eq, hinj⟩
    · exact ⟨by omega, hinj, fun _ ↦ hclq⟩
    · subst hk_eq
      exact ⟨le_rfl, hinj, fun hlt ↦ False.elim (lt_irrefl k hlt)⟩
  obtain ⟨hnk, hc_inj, hc_clq⟩ := hk_ge
  have hk2 : 2 ≤ k := cs.hn.trans hnk
  let σ : Equiv.Perm (Fin k) :=
    if h : ∃ i₀ : Fin k, c i₀ = fun _ ↦ false then Equiv.swap ⟨0, by omega⟩ h.choose
    else Equiv.refl (Fin k)
  let c' : Fin k → (ℕ → Bool) := c ∘ σ
  have hc'_inj : Injective c' := hc_inj.comp σ.injective
  have hc'_0 : ∀ a : Fin k, a.val ≠ 0 → c' a ≠ fun _ ↦ false := fun a ha heq ↦ by
    dsimp [c', σ] at heq
    split_ifs at heq with h_ex
    · have h0_eq : c h_ex.choose = fun _ ↦ false := h_ex.choose_spec
      have hswap_eq : Equiv.swap ⟨0, by omega⟩ h_ex.choose a = h_ex.choose :=
        hc_inj (heq.trans h0_eq.symm)
      have ha0 : a = ⟨0, by omega⟩ := by
        apply (Equiv.swap ⟨0, by omega⟩ h_ex.choose).injective
        rw [hswap_eq, Equiv.swap_apply_left]
      exact ha (congrArg Fin.val ha0)
    · refine h_ex ⟨σ a, ?_⟩
      dsimp [σ]
      rwa [dite_eq_right h_ex]
  have hc'_clq : n < k → (unionGraph G_seq).IsClique (Set.range c') := fun hlt ↦ by
    have hrange : Set.range c' = Set.range c := σ.surjective.range_comp c
    rw [hrange]
    exact hc_clq hlt
  have hcomp_perm : (cs.pi ∘ c') ∘ σ.symm = cs.pi ∘ c := by
    ext a
    simp [c']
  suffices h : IsDistSeparatedTuple (⇑(twoSidedShift Bool)) (cs.pi ∘ c') by
    simpa [hcomp_perm] using (isDistSeparatedTuple_comp_perm_iff (cs.pi ∘ c') σ.symm).mpr h
  obtain ⟨L₀, hpow0, hpref⟩ := exists_prefix_length_inj_and_ne_zero c' hc'_inj hc'_0
  rcases eq_or_lt_of_le hnk with hkn | hkn
  · subst hkn
    let Q := max 1 (2 * (n - 2))
    have hQ : 0 < Q := by omega
    have hex_tag : ∀ ℓ : ℕ, L₀ ≤ ℓ →
        ∃ p : (Fin ℓ → Bool) → Fin n,
          IsNearBijection p ∧
          (∀ a : Fin n, a.val ≠ 0 → p (restrictPrefix (c' a) ℓ) = a) ∧
          (p (restrictPrefix (c' ⟨0, by omega⟩) ℓ)).val = 0 := fun ℓ hℓ ↦
      exists_isNearBijection_of_injective hk2
        (hpow0.trans_le (Nat.pow_le_pow_right (by norm_num) hℓ))
        (hpref ℓ hℓ).1 (hpref ℓ hℓ).2
    choose p hp_spec using hex_tag
    let hp := fun (ℓ : ℕ) (hℓ : L₀ ≤ ℓ) ↦ (hp_spec ℓ hℓ).1
    let hp_pos := fun (ℓ : ℕ) (hℓ : L₀ ≤ ℓ) ↦ (hp_spec ℓ hℓ).2.1
    let hp_c0 := fun (ℓ : ℕ) (hℓ : L₀ ≤ ℓ) ↦ (hp_spec ℓ hℓ).2.2
    let blockIdx : ℕ → ℕ := fun ℓ ↦
      cs.tagEquiv.symm (.pairBlock (ℓ + L₀) (p (ℓ + L₀) (Nat.le_add_left L₀ ℓ))
        (hp (ℓ + L₀) (Nat.le_add_left L₀ ℓ)))
    have hblockIdx_inj : Injective blockIdx := fun ℓ₁ ℓ₂ h ↦ by
      have htag := cs.tagEquiv.symm.injective h
      injection htag with hℓ
      omega
    obtain ⟨sub, _, hidx_mono⟩ := exists_strictMono_of_injective_nat hblockIdx_inj
    refine cs.isDistSeparatedTuple_of_block_witness hk2 c' Q hQ (blockIdx ∘ sub) hidx_mono
      (fun s ↦ ?_) (fun s t ht a b hab ↦ ?_)
    · rw [comp_apply, blockPeriod_def, cs.tagEquiv.apply_symm_apply, tagPeriod_def,
        tagWidth_pairBlock]
    · have htag : cs.tagEquiv (blockIdx (sub s)) =
          .pairBlock (sub s + L₀) (p (sub s + L₀) (Nat.le_add_left L₀ (sub s)))
            (hp (sub s + L₀) (Nat.le_add_left L₀ (sub s))) :=
        cs.tagEquiv.apply_symm_apply _
      refine cs.pi_pairBlock_ne_of_label_ne htag ht ?_
      intro heq
      have hb_ne : b.val ≠ 0 := by
        have hlt : a.val < b.val := hab
        omega
      rcases Nat.eq_zero_or_pos a.val with ha0 | ha_pos
      · have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha'] at heq
        have hv0 := hp_c0 (sub s + L₀) (Nat.le_add_left L₀ (sub s))
        have hvb := congrArg Fin.val (hp_pos (sub s + L₀) (Nat.le_add_left L₀ (sub s)) b hb_ne)
        have hval := congrArg Fin.val heq
        omega
      · have hva := hp_pos (sub s + L₀) (Nat.le_add_left L₀ (sub s)) a ha_pos.ne'
        have hvb := hp_pos (sub s + L₀) (Nat.le_add_left L₀ (sub s)) b hb_ne
        rw [hva, hvb] at heq
        exact hab.ne heq
  · obtain ⟨m, hm⟩ := cs.exists_stage_of_isClique_fin hc'_inj (hc'_clq hkn)
    let Q := max 1 (2 * ((m + 1) * (k - 2)))
    have hQ : 0 < Q := by omega
    have hex_tag : ∀ ℓ : ℕ, L₀ ≤ ℓ →
        ∃ p : (Fin ℓ → Bool) → Fin k,
          IsNearBijection p ∧
          (∀ a : Fin k, a.val ≠ 0 → p (restrictPrefix (c' a) ℓ) = a) ∧
          (p (restrictPrefix (c' ⟨0, by omega⟩) ℓ)).val = 0 := fun ℓ hℓ ↦
      exists_isNearBijection_of_injective hk2
        (hpow0.trans_le (Nat.pow_le_pow_right (by norm_num) hℓ))
        (hpref ℓ hℓ).1 (hpref ℓ hℓ).2
    choose p hp_spec using hex_tag
    let hp := fun (ℓ : ℕ) (hℓ : L₀ ≤ ℓ) ↦ (hp_spec ℓ hℓ).1
    let hp_pos := fun (ℓ : ℕ) (hℓ : L₀ ≤ ℓ) ↦ (hp_spec ℓ hℓ).2.1
    let hp_c0 := fun (ℓ : ℕ) (hℓ : L₀ ≤ ℓ) ↦ (hp_spec ℓ hℓ).2.2
    have hclq_cond : ∀ (ℓ : ℕ) (hℓ : L₀ ≤ ℓ) (a b : Fin k) (ha : a.val ≠ 0) (hb : b.val ≠ 0),
        a < b → ∀ d d' : ℕ → Bool,
          d ∈ prefixCylinder (nearBijectionInv (hp ℓ hℓ) ha) →
          d' ∈ prefixCylinder (nearBijectionInv (hp ℓ hℓ) hb) →
          approxRel G_seq ℓ m d d' := by
      intro ℓ hℓ a b ha hb hab d d' hd hd'
      rw [mem_prefixCylinder_iff] at hd hd'
      have hinv_a : nearBijectionInv (hp ℓ hℓ) ha = restrictPrefix (c' a) ℓ :=
        (eq_nearBijectionInv_of_apply_eq (hp ℓ hℓ) ha (hp_pos ℓ hℓ a ha)).symm
      have hinv_b : nearBijectionInv (hp ℓ hℓ) hb = restrictPrefix (c' b) ℓ :=
        (eq_nearBijectionInv_of_apply_eq (hp ℓ hℓ) hb (hp_pos ℓ hℓ b hb)).symm
      exact ⟨c' a, c' b, hm a b hab.ne, (hd.trans hinv_a).symm, (hd'.trans hinv_b).symm⟩
    let blockIdx : ℕ → ℕ := fun ℓ ↦
      cs.tagEquiv.symm (.cliqueBlock (ℓ + L₀) m k hkn (p (ℓ + L₀) (Nat.le_add_left L₀ ℓ))
        (hp (ℓ + L₀) (Nat.le_add_left L₀ ℓ)) (hclq_cond (ℓ + L₀) (Nat.le_add_left L₀ ℓ)))
    have hblockIdx_inj : Injective blockIdx := fun ℓ₁ ℓ₂ h ↦ by
      have htag := cs.tagEquiv.symm.injective h
      injection htag with hℓ
      omega
    obtain ⟨sub, _, hidx_mono⟩ := exists_strictMono_of_injective_nat hblockIdx_inj
    refine cs.isDistSeparatedTuple_of_block_witness hk2 c' Q hQ (blockIdx ∘ sub) hidx_mono
      (fun s ↦ ?_) (fun s t ht a b hab ↦ ?_)
    · rw [comp_apply, blockPeriod_def, cs.tagEquiv.apply_symm_apply, tagPeriod_def,
        tagWidth_cliqueBlock]
    · have htag : cs.tagEquiv (blockIdx (sub s)) =
          .cliqueBlock (sub s + L₀) m k hkn
            (p (sub s + L₀) (Nat.le_add_left L₀ (sub s)))
            (hp (sub s + L₀) (Nat.le_add_left L₀ (sub s)))
            (hclq_cond (sub s + L₀) (Nat.le_add_left L₀ (sub s))) :=
        cs.tagEquiv.apply_symm_apply _
      refine cs.pi_cliqueBlock_ne_of_label_ne htag ht ?_
      intro heq
      have hb_ne : b.val ≠ 0 := by
        have hlt : a.val < b.val := hab
        omega
      rcases Nat.eq_zero_or_pos a.val with ha0 | ha_pos
      · have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha'] at heq
        have hv0 := hp_c0 (sub s + L₀) (Nat.le_add_left L₀ (sub s))
        have hvb := congrArg Fin.val (hp_pos (sub s + L₀) (Nat.le_add_left L₀ (sub s)) b hb_ne)
        have hval := congrArg Fin.val heq
        omega
      · have hva := hp_pos (sub s + L₀) (Nat.le_add_left L₀ (sub s)) a ha_pos.ne'
        have hvb := hp_pos (sub s + L₀) (Nat.le_add_left L₀ (sub s)) b hb_ne
        rw [hva, hvb] at heq
        exact hab.ne heq

private lemma blockUnion_gap_gt {b₁ b₂ : ℕ} (hb : b₁ < b₂) {z₁ z₂ : ℤ}
    (hz₁ : z₁ ∈ cs.blockUnion b₁) (hz₂ : z₂ ∈ cs.blockUnion b₂) (hb1 : 1 ≤ b₁) :
    (cs.blockStart b₁ : ℤ) < z₂ - z₁ := by
  have h1 := (cs.blockUnion_subset_Ico b₁ hz₁).2
  have h2 := (cs.blockUnion_subset_Ico b₂ hz₂).1
  have hmono : cs.blockStart (b₁ + 1) ≤ cs.blockStart b₂ := cs.blockStart_strictMono.monotone hb
  have hsucc : cs.blockStart b₁ * (cs.blockStart b₁ + cs.blockRep b₁ * cs.blockPeriod b₁) <
      cs.blockStart (b₁ + 1) := by
    simpa only [blockRep_def, blockPeriod_def] using cs.blockStart_succ_gt b₁
  have hle_b1 : 2 ≤ cs.blockStart b₁ := by
    have h0 : 1 ≤ cs.blockStart 0 := cs.blockStart_pos 0
    have hlt : cs.blockStart 0 < cs.blockStart b₁ := cs.blockStart_strictMono hb1
    omega
  have hmul : 2 * (cs.blockStart b₁ + cs.blockRep b₁ * cs.blockPeriod b₁) ≤
      cs.blockStart b₁ * (cs.blockStart b₁ + cs.blockRep b₁ * cs.blockPeriod b₁) :=
    Nat.mul_le_mul_right _ hle_b1
  have h2gt : 2 * cs.blockStart b₁ + 2 * (cs.blockRep b₁ * cs.blockPeriod b₁) <
      cs.blockStart (b₁ + 1) := by
    linarith [hmul.trans_lt hsucc]
  omega

/-- Window-uniqueness of active coding blocks for large coordinates. -/
lemma blockUnion_window_unique {r : ℕ} {i' : ℤ}
    (hi' : (cs.blockStart (2 * r + 2) : ℤ) + (r : ℤ) + 1 ≤ i')
    {b₁ b₂ : ℕ} {z₁ z₂ : ℤ} (hz₁ : z₁ ∈ cs.blockUnion b₁) (hz₂ : z₂ ∈ cs.blockUnion b₂)
    (hw₁ : z₁ ∈ Set.Icc (i' - r) (i' + r)) (hw₂ : z₂ ∈ Set.Icc (i' - r) (i' + r)) :
    b₁ = b₂ := by
  wlog hlt : b₁ < b₂ generalizing b₁ b₂ z₁ z₂
  · by_contra hne
    exact False.elim (hne (this hz₂ hz₁ hw₂ hw₁
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))).symm)
  have hb1 : 2 * r + 2 ≤ b₁ := by
    by_contra! hlt_b
    have h1 := (cs.blockUnion_subset_Ico_succ b₁ hz₁).2
    have hmono : cs.blockStart (b₁ + 1) ≤ cs.blockStart (2 * r + 2) :=
      cs.blockStart_strictMono.monotone (by omega)
    have hle := hw₁.1
    omega
  have hle_start : 2 * r + 2 ≤ cs.blockStart b₁ := by
    have hlt_s := cs.lt_blockStart b₁
    omega
  have hgap := cs.blockUnion_gap_gt hlt hz₁ hz₂ (by omega)
  have hle1 := hw₁.1
  have hle2 := hw₂.2
  omega

/-- Minimum gap between distinct shifted copies `blockCopy j t₁` and `blockCopy j t₂`. -/
lemma blockCopy_gap_ge_blockWidth {j t₁ t₂ : ℕ} (ht : t₁ < t₂) {z₁ z₂ : ℤ}
    (hz₁ : z₁ ∈ cs.blockCopy j t₁) (hz₂ : z₂ ∈ cs.blockCopy j t₂) :
    (cs.blockPeriod j : ℤ) - (cs.blockWidth j : ℤ) ≤ z₂ - z₁ := by
  rw [mem_blockCopy_iff] at hz₁ hz₂
  have hle1 : t₁ + 1 ≤ t₂ := ht
  have hmul : (t₁ + 1) * cs.blockPeriod j ≤ t₂ * cs.blockPeriod j :=
    Nat.mul_le_mul_right _ hle1
  have hadd : (t₁ + 1) * cs.blockPeriod j = t₁ * cs.blockPeriod j + cs.blockPeriod j := by ring
  omega

private lemma nearBijection_card_bound {ℓ n' : ℕ} {p : (Fin ℓ → Bool) → Fin n'}
    (hp : IsNearBijection p) : n' ≤ 2 ^ ℓ + 1 := by
  have hsurj : {k : Fin n' | k.val ≠ 0} ⊆ p '' {w : Fin ℓ → Bool | (p w).val ≠ 0} :=
    hp.2.2.surjOn
  let S : Finset (Fin n') := Finset.univ.filter fun k : Fin n' ↦ k.val ≠ 0
  let W : Finset (Fin ℓ → Bool) := Finset.univ.filter fun w : Fin ℓ → Bool ↦ (p w).val ≠ 0
  have hsub : S ⊆ W.image p := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨w, hw, rfl⟩ := hsurj hk.2
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  have hcard1 : S.card ≤ W.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcardW : W.card ≤ 2 ^ ℓ := by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin ℓ → Bool))
      fun w ↦ (p w).val ≠ 0
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle
  have hn'_pos : 0 < n' := by
    by_contra h0
    have hn0 : n' = 0 := by omega
    subst hn0
    exact Fin.elim0 (p (fun _ ↦ false))
  have hcardS : n' - 1 ≤ S.card := by
    have heq : insert (⟨0, hn'_pos⟩ : Fin n') S = Finset.univ := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S]
      by_cases h0 : k.val = 0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr h0
    have hle_univ := Finset.card_insert_le (⟨0, hn'_pos⟩ : Fin n') S
    rw [heq, Finset.card_univ, Fintype.card_fin] at hle_univ
    omega
  omega

/-- Section 1 homomorphism lemma (`\label{section:coding}`, lines 349–383):
$\pi$ is a homomorphism from $\mathrm{IND}^{n+1}_G$ to $\mathord{\sim}\mathrm{SEP}_S$. -/
theorem pi_hom_not_separated :
    IsSeqHom (indSeqRel (unionGraph G_seq) (n + 1))
      (@notSeparatedSeqRel (ℤ → Bool) bilateralProductMetric.toPseudoMetricSpace
        (twoSidedShift Bool))
      cs.pi := by
  classical
  let : PseudoMetricSpace (ℤ → Bool) := bilateralProductMetric.toPseudoMetricSpace
  intro k c hc
  rw [mem_indSeqRel_iff] at hc
  obtain ⟨rfl, hc_inj, hc_ind⟩ := hc
  rw [mem_notSeparatedSeqRel_iff]
  intro hsep
  have hn2 : 2 ≤ n := cs.hn
  have hk2 : 2 ≤ n + 1 := by omega
  obtain ⟨ε, hε, hfreq⟩ := (isSeparatedTuple_iff_lowerDist hk2).mp hsep
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (half_pos hε) one_half_lt_one
  have ha_tail : 2 / (2 : ℝ) ^ a < ε := by
    calc 2 / (2 : ℝ) ^ a = 2 * (1 / 2 : ℝ) ^ a := by rw [one_div, inv_pow, div_eq_mul_inv]
      _ < 2 * (ε / 2) := by linarith
      _ = ε := by ring
  let I' : Set ℕ := {i' : ℕ | ε ≤ lowerDist hk2 ((⇑(twoSidedShift Bool))^[i'] ∘ (cs.pi ∘ c))}
  have hI'_inf : ∀ N : ℕ, ∃ i' ∈ I', N ≤ i' := fun N ↦ by
    obtain ⟨i', hi'N, hi'⟩ := hfreq N
    exact ⟨i', hi', hi'N⟩
  have hdistinct_win : ∀ i' ∈ I', ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ →
      ∃ z ∈ Set.Icc ((i' : ℤ) - a) ((i' : ℤ) + a), cs.pi (c j₁) z ≠ cs.pi (c j₂) z := by
    intro i' hi' j₁ j₂ hne
    by_contra! hagree
    have hlow : ε ≤ dist ((⇑(twoSidedShift Bool))^[i'] (cs.pi (c j₁)))
        ((⇑(twoSidedShift Bool))^[i'] (cs.pi (c j₂))) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact le_lowerDist_iff.mp hi' j₁ j₂ hlt
      · rw [dist_comm]
        exact le_lowerDist_iff.mp hi' j₂ j₁ hlt
    have hle : rhoDist ((⇑(twoSidedShift Bool))^[i'] (cs.pi (c j₁)))
        ((⇑(twoSidedShift Bool))^[i'] (cs.pi (c j₂))) ≤ 2 / (2 : ℝ) ^ a := by
      refine rhoDist_le_of_eqOn_Icc fun u hu ↦ ?_
      rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
      refine hagree (u + i') ⟨by simp only [Set.mem_Icc] at hu ⊢; omega,
        by simp only [Set.mem_Icc] at hu ⊢; omega⟩
    have hdist_eq : dist ((⇑(twoSidedShift Bool))^[i'] (cs.pi (c j₁)))
        ((⇑(twoSidedShift Bool))^[i'] (cs.pi (c j₂))) = rhoDist _ _ := rfl
    linarith
  let N₀ : ℕ := cs.blockStart (2 * a + 2) + a + 1
  have hstep : ∀ i' ∈ I', N₀ ≤ i' →
      ∃ (j₀ k₀ : Fin (n + 1)) (m ℓ n' : ℕ) (hn' : n < n') (q : (Fin ℓ → Bool) → Fin n')
        (hq : IsNearBijection q)
        (hclq : ∀ (u v : Fin n') (hu : u.val ≠ 0) (hv : v.val ≠ 0), u < v →
          ∀ d d' : ℕ → Bool,
            d ∈ prefixCylinder (nearBijectionInv hq hu) →
            d' ∈ prefixCylinder (nearBijectionInv hq hv) →
            approxRel G_seq ℓ m d d')
        (b : ℕ),
        j₀ ≠ k₀ ∧ m ≤ 2 * a ∧
        cs.tagEquiv b = .cliqueBlock ℓ m n' hn' q hq hclq ∧
        (cs.blockUnion b ∩ Set.Icc ((i' : ℤ) - a) ((i' : ℤ) + a)).Nonempty ∧
        approxRel G_seq ℓ m (c j₀) (c k₀) := by
    intro i' hi' hi'N
    have h0_not_mem : (0 : ℤ) ∉ Set.Icc ((i' : ℤ) - a) ((i' : ℤ) + a) := by
      simp only [Set.mem_Icc]
      dsimp [N₀] at hi'N
      have hpos := cs.blockStart_pos (2 * a + 2)
      omega
    have hex_b : ∃ b : ℕ, (cs.blockUnion b ∩ Set.Icc ((i' : ℤ) - a) ((i' : ℤ) + a)).Nonempty := by
      by_contra hno
      push Not at hno
      obtain ⟨z, hz_mem, hz_ne⟩ := hdistinct_win i' hi' ⟨0, by omega⟩ ⟨1, by omega⟩
        (by simp [Fin.ext_iff])
      have hnot_u : ∀ b : ℕ, z ∉ cs.blockUnion b := fun b hzb ↦
        Set.eq_empty_iff_forall_notMem.mp (hno b) z ⟨hzb, hz_mem⟩
      have hz0 : z ≠ 0 := fun h ↦ h0_not_mem (h ▸ hz_mem)
      rw [cs.pi_eq_false_of_not_mem_union hz0 hnot_u,
        cs.pi_eq_false_of_not_mem_union hz0 hnot_u] at hz_ne
      exact hz_ne rfl
    obtain ⟨b, zb, hzb_u, hzb_w⟩ := hex_b
    have hb_only : ∀ b' : ℕ, ∀ z ∈ Set.Icc ((i' : ℤ) - a) ((i' : ℤ) + a),
        z ∈ cs.blockUnion b' → b' = b := fun b' z hzw hzu ↦
      cs.blockUnion_window_unique (r := a) (by dsimp [N₀] at hi'N; omega)
        hzu hzb_u hzw hzb_w
    have hwin_eq_of_blockMatches : ∀ j₁ j₂ : Fin (n + 1),
        (∀ z ∈ Set.Icc ((i' : ℤ) - a) ((i' : ℤ) + a),
          z ∈ cs.blockUnion b →
          cs.blockMatches b (c j₁) z.toNat = cs.blockMatches b (c j₂) z.toNat) →
        j₁ = j₂ := by
      intro j₁ j₂ heq
      by_contra hne
      obtain ⟨z, hzw, hzne⟩ := hdistinct_win i' hi' j₁ j₂ hne
      have hz0 : z ≠ 0 := fun h ↦ h0_not_mem (h ▸ hzw)
      by_cases hzb : z ∈ cs.blockUnion b
      · have htrue_iff : cs.pi (c j₁) z = cs.pi (c j₂) z := by
          rw [Bool.eq_iff_iff, cs.pi_eq_true_iff_of_mem_blockUnion hzb,
            cs.pi_eq_true_iff_of_mem_blockUnion hzb, heq z hzw hzb]
        exact hzne htrue_iff
      · have hnot_u : ∀ b' : ℕ, z ∉ cs.blockUnion b' := fun b' hzb' ↦
          hzb (hb_only b' z hzw hzb' ▸ hzb')
        rw [cs.pi_eq_false_of_not_mem_union hz0 hnot_u,
          cs.pi_eq_false_of_not_mem_union hz0 hnot_u] at hzne
        exact hzne rfl
    cases htag : cs.tagEquiv b with
    | proj m =>
      have hinj_bool : Injective (fun s : Fin (n + 1) ↦ c s m) := fun j₁ j₂ heq ↦
        hwin_eq_of_blockMatches j₁ j₂ fun z _ _ ↦ by
          have heq' : c j₁ m = c j₂ m := heq
          rw [Bool.eq_iff_iff, cs.blockMatches_proj_iff htag, cs.blockMatches_proj_iff htag, heq']
      have hcard := Fintype.card_le_of_injective _ hinj_bool
      simp only [Fintype.card_fin, Fintype.card_bool] at hcard
      omega
    | pairBlock ℓ q hq =>
      have hinj_fin : Injective (fun s : Fin (n + 1) ↦ q (restrictPrefix (c s) ℓ)) :=
        fun j₁ j₂ heq ↦ hwin_eq_of_blockMatches j₁ j₂ fun z _ _ ↦ by
          have heq' : q (restrictPrefix (c j₁) ℓ) = q (restrictPrefix (c j₂) ℓ) := heq
          rw [Bool.eq_iff_iff, cs.blockMatches_pairBlock_iff htag,
            cs.blockMatches_pairBlock_iff htag, heq']
      have hcard := Fintype.card_le_of_injective _ hinj_fin
      simp only [Fintype.card_fin] at hcard
      omega
    | cliqueBlock ℓ m n' hn' q hq hclq =>
      have hinj_fin : Injective (fun s : Fin (n + 1) ↦ q (restrictPrefix (c s) ℓ)) :=
        fun j₁ j₂ heq ↦ hwin_eq_of_blockMatches j₁ j₂ fun z _ _ ↦ by
          have heq' : q (restrictPrefix (c j₁) ℓ) = q (restrictPrefix (c j₂) ℓ) := heq
          rw [Bool.eq_iff_iff, cs.blockMatches_cliqueBlock_iff htag,
            cs.blockMatches_cliqueBlock_iff htag, heq']
      let K : Finset (Fin (n + 1)) := Finset.univ.filter fun s : Fin (n + 1) ↦
        ∃ z ∈ Set.Icc ((i' : ℤ) - a) ((i' : ℤ) + a), cs.pi (c s) z = true
      have hK_card : n ≤ K.card := by
        have hcomp_card : (Finset.univ \ K).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro s₁ hs₁ s₂ hs₂
          simp only [K, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and, not_exists] at hs₁ hs₂
          refine hwin_eq_of_blockMatches s₁ s₂ fun z hzw hzb ↦ ?_
          have h1 : cs.pi (c s₁) z = false := Bool.eq_false_iff.mpr fun ht ↦ hs₁ z hzw ht
          have h2 : cs.pi (c s₂) z = false := Bool.eq_false_iff.mpr fun ht ↦ hs₂ z hzw ht
          have hm1 : cs.blockMatches b (c s₁) z.toNat = false :=
            Bool.eq_false_iff.mpr fun ht ↦
              Bool.false_ne_true (h1 ▸ (cs.pi_eq_true_iff_of_mem_blockUnion hzb).mpr ht)
          have hm2 : cs.blockMatches b (c s₂) z.toNat = false :=
            Bool.eq_false_iff.mpr fun ht ↦
              Bool.false_ne_true (h2 ▸ (cs.pi_eq_true_iff_of_mem_blockUnion hzb).mpr ht)
          rw [hm1, hm2]
        have hsum := Finset.card_sdiff_add_card_inter Finset.univ K
        have hinter : Finset.univ ∩ K = K := Finset.univ_inter K
        rw [hinter, Finset.card_univ, Fintype.card_fin] at hsum
        omega
      have hex_pt : ∀ s : Fin (n + 1), ∃ z : ℤ,
          s ∈ K → z ∈ Set.Icc ((i' : ℤ) - a) ((i' : ℤ) + a) ∧ cs.pi (c s) z = true := fun s ↦ by
        by_cases hs : s ∈ K
        · dsimp only [K] at hs
          obtain ⟨z, hzw, hzt⟩ := (Finset.mem_filter.mp hs).2
          exact ⟨z, fun _ ↦ ⟨hzw, hzt⟩⟩
        · exact ⟨0, fun h ↦ False.elim (hs h)⟩
      choose zs hzs using hex_pt
      have hzs_block : ∀ s ∈ K, ∃ t < cs.blockRep b,
          0 < (q (restrictPrefix (c s) ℓ)).val ∧
          zs s ∈ cs.blockCopy b t ∧
          zs s = ((cs.blockStart b + t * cs.blockPeriod b +
            ((q (restrictPrefix (c s) ℓ)).val - 1) * (m + 1) : ℕ) : ℤ) := by
        intro s hs
        obtain ⟨hzw, hzt⟩ := hzs s hs
        have hnz : zs s ≠ 0 := fun h ↦ h0_not_mem (h ▸ hzw)
        have hpos : 0 < zs s := by
          have hz_ge : (i' : ℤ) - a ≤ zs s := hzw.1
          dsimp [N₀] at hi'N
          have := cs.blockStart_pos (2 * a + 2)
          omega
        rw [cs.pi_eq_true_iff] at hzt
        rcases hzt with hz0 | ⟨_, b', hb'⟩
        · exact False.elim (hnz hz0)
        · have hcoe : ((zs s).toNat : ℤ) = zs s := Int.toNat_of_nonneg hpos.le
          have hzb' : zs s ∈ cs.blockUnion b' :=
            hcoe ▸ cs.blockMatches_mem_blockUnion hb'
          have hbb' : b' = b := hb_only b' (zs s) hzw hzb'
          rw [hbb'] at hb'
          rw [cs.blockMatches_cliqueBlock_iff htag] at hb'
          obtain ⟨hl_pos, t, ht, hzeq⟩ := hb'
          have hlt_n' : (q (restrictPrefix (c s) ℓ)).val < n' := (q (restrictPrefix (c s) ℓ)).isLt
          have hmul : ((q (restrictPrefix (c s) ℓ)).val - 1) * (m + 1) ≤ (m + 1) * (n' - 2) := by
            rw [Nat.mul_comm]
            exact Nat.mul_le_mul_left (m + 1) (by omega)
          have hw : cs.blockWidth b = (m + 1) * (n' - 2) := by
            rw [blockWidth_def, htag, tagWidth_cliqueBlock]
          have hcopy : zs s ∈ cs.blockCopy b t := by
            rw [mem_blockCopy_iff, hw]
            omega
          exact ⟨t, ht, hl_pos, hcopy, by omega⟩
      have hzs_sep : ∀ s₁ ∈ K, ∀ s₂ ∈ K, s₁ ≠ s₂ →
          zs s₁ ≠ zs s₂ ∧ (m + 1 : ℤ) ≤ Int.natAbs (zs s₁ - zs s₂) := by
        intro s₁ hs₁ s₂ hs₂ hne
        obtain ⟨t₁, _, _, hcopy₁, hz₁⟩ := hzs_block s₁ hs₁
        obtain ⟨t₂, _, _, hcopy₂, hz₂⟩ := hzs_block s₂ hs₂
        have hlbl_ne : (q (restrictPrefix (c s₁) ℓ)).val ≠
            (q (restrictPrefix (c s₂) ℓ)).val :=
          fun h ↦ hne (hinj_fin (Fin.ext h))
        have hw : cs.blockWidth b = (m + 1) * (n' - 2) := by
          rw [blockWidth_def, htag, tagWidth_cliqueBlock]
        have hper : cs.blockPeriod b = max 1 (2 * cs.blockWidth b) := by
          rw [blockPeriod_def, tagPeriod_def, blockWidth_def]
        have hw_ge : m + 1 ≤ cs.blockWidth b := by
          rw [hw]
          exact Nat.le_mul_of_pos_right _ (by omega)
        have hdiff_ge : (m + 1 : ℤ) ≤ (cs.blockPeriod b : ℤ) - (cs.blockWidth b : ℤ) := by
          rw [hper]
          omega
        have hgap : (m + 1 : ℤ) ≤ Int.natAbs (zs s₁ - zs s₂) := by
          rcases lt_trichotomy t₁ t₂ with ht | rfl | ht
          · have hz_diff : (m + 1 : ℤ) ≤ zs s₂ - zs s₁ :=
              hdiff_ge.trans (cs.blockCopy_gap_ge_blockWidth ht hcopy₁ hcopy₂)
            omega
          · let l₁ := (q (restrictPrefix (c s₁) ℓ)).val - 1
            let l₂ := (q (restrictPrefix (c s₂) ℓ)).val - 1
            have hbase : zs s₁ - zs s₂ = ((l₁ : ℤ) - (l₂ : ℤ)) * (m + 1 : ℤ) := by
              rw [hz₁, hz₂]
              push_cast
              ring
            rcases lt_or_gt_of_ne hlbl_ne with hlt | hlt
            · have hl : (l₁ : ℤ) + 1 ≤ (l₂ : ℤ) := by dsimp [l₁, l₂]; omega
              have hle : (m + 1 : ℤ) ≤ ((l₂ : ℤ) - (l₁ : ℤ)) * (m + 1 : ℤ) := by nlinarith
              have : (m + 1 : ℤ) ≤ zs s₂ - zs s₁ := by linarith
              omega
            · have hl : (l₂ : ℤ) + 1 ≤ (l₁ : ℤ) := by dsimp [l₁, l₂]; omega
              have hle : (m + 1 : ℤ) ≤ ((l₁ : ℤ) - (l₂ : ℤ)) * (m + 1 : ℤ) := by nlinarith
              have : (m + 1 : ℤ) ≤ zs s₁ - zs s₂ := by linarith
              omega
          · have hz_diff : (m + 1 : ℤ) ≤ zs s₁ - zs s₂ :=
              hdiff_ge.trans (cs.blockCopy_gap_ge_blockWidth ht hcopy₂ hcopy₁)
            omega
        exact ⟨fun heq ↦ by rw [heq, sub_self] at hgap; omega, hgap⟩
      let S : Finset ℤ := K.image zs
      have hS_card : n ≤ S.card := by
        have hinj_on : Set.InjOn zs K := fun s₁ hs₁ s₂ hs₂ heq ↦ by
          by_contra hne
          exact (hzs_sep s₁ hs₁ s₂ hs₂ hne).1 heq
        rw [Finset.card_image_of_injOn hinj_on]
        exact hK_card
      let e := S.orderEmbOfFin rfl
      have he_mem : ∀ r : Fin S.card, e r ∈ S := fun r ↦ Finset.orderEmbOfFin_mem S rfl r
      have he_step : ∀ r : ℕ, (hr : r + 1 < S.card) →
          e ⟨r, by omega⟩ + (m + 1 : ℤ) ≤ e ⟨r + 1, hr⟩ := by
        intro r hr
        have hm1 : e ⟨r, by omega⟩ ∈ S := he_mem ⟨r, by omega⟩
        have hm2 : e ⟨r + 1, hr⟩ ∈ S := he_mem ⟨r + 1, hr⟩
        rw [Finset.mem_image] at hm1 hm2
        obtain ⟨s₁, hs₁, hzs₁⟩ := hm1
        obtain ⟨s₂, hs₂, hzs₂⟩ := hm2
        have hlt_e : e ⟨r, by omega⟩ < e ⟨r + 1, hr⟩ := e.strictMono (by simp [Fin.lt_def])
        have hs_ne : s₁ ≠ s₂ := fun h ↦ hlt_e.ne (hzs₁.symm.trans (h ▸ hzs₂))
        have hgap := (hzs_sep s₁ hs₁ s₂ hs₂ hs_ne).2
        rw [hzs₁, hzs₂] at hgap
        omega
      have he_ind : ∀ r : ℕ, (hr : r < S.card) →
          e ⟨0, by omega⟩ + (r : ℤ) * (m + 1) ≤ e ⟨r, hr⟩ := by
        intro r
        induction r with
        | zero => intro hr; simp
        | succ r ih =>
          intro hr
          have h1 := ih (by omega)
          have h2 := he_step r hr
          push_cast
          linarith
      have hn_lt : n - 1 < S.card := by omega
      have hbound := he_ind (n - 1) hn_lt
      have he0_mem := he_mem ⟨0, by omega⟩
      have heN_mem := he_mem ⟨n - 1, hn_lt⟩
      rw [Finset.mem_image] at he0_mem heN_mem
      obtain ⟨s₀, hs₀, hzs₀⟩ := he0_mem
      obtain ⟨sN, hsN, hzsN⟩ := heN_mem
      have hlow0 : (i' : ℤ) - a ≤ e ⟨0, by omega⟩ := by
        rw [← hzs₀]
        exact (hzs s₀ hs₀).1.1
      have hhiN : e ⟨n - 1, hn_lt⟩ ≤ (i' : ℤ) + a := by
        rw [← hzsN]
        exact (hzs sN hsN).1.2
      have hm_bound : m ≤ 2 * a := by
        have hprod : ((n - 1 : ℕ) : ℤ) * (m + 1) ≤ 2 * (a : ℤ) := by linarith
        have hprod_nat : (n - 1) * (m + 1) ≤ 2 * a := by exact_mod_cast hprod
        have hle1 : m + 1 ≤ (n - 1) * (m + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have h2_mem : 2 ≤ K.card := hn2.trans hK_card
      obtain ⟨j₀, hj₀, k₀, hk₀, hjk_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
      have hj₀_pos : (q (restrictPrefix (c j₀) ℓ)).val ≠ 0 :=
        (hzs_block j₀ hj₀).choose_spec.2.1.ne'
      have hk₀_pos : (q (restrictPrefix (c k₀) ℓ)).val ≠ 0 :=
        (hzs_block k₀ hk₀).choose_spec.2.1.ne'
      have hlbl_ne : q (restrictPrefix (c j₀) ℓ) ≠ q (restrictPrefix (c k₀) ℓ) :=
        fun h ↦ hjk_ne (hinj_fin h)
      have happrox : approxRel G_seq ℓ m (c j₀) (c k₀) := by
        have hj₀_cyl : c j₀ ∈ prefixCylinder (nearBijectionInv hq hj₀_pos) := by
          rw [mem_prefixCylinder_iff]
          exact eq_nearBijectionInv_of_apply_eq hq hj₀_pos rfl
        have hk₀_cyl : c k₀ ∈ prefixCylinder (nearBijectionInv hq hk₀_pos) := by
          rw [mem_prefixCylinder_iff]
          exact eq_nearBijectionInv_of_apply_eq hq hk₀_pos rfl
        rcases lt_or_gt_of_ne hlbl_ne with hlt | hlt
        · exact hclq _ _ hj₀_pos hk₀_pos hlt (c j₀) (c k₀) hj₀_cyl hk₀_cyl
        · exact (hclq _ _ hk₀_pos hj₀_pos hlt (c k₀) (c j₀) hk₀_cyl hj₀_cyl).symm
      exact ⟨j₀, k₀, m, ℓ, n', hn', q, hq, hclq, b, hjk_ne, hm_bound, htag,
        ⟨zb, hzb_u, hzb_w⟩, happrox⟩
  let I'_big := {i' : ℕ | i' ∈ I' ∧ N₀ ≤ i'}
  have hI'_big_inf : I'_big.Infinite :=
    Set.infinite_of_forall_exists_gt fun M ↦ by
      obtain ⟨i', hi', hi'M⟩ := hI'_inf (max (M + 1) N₀)
      exact ⟨i', ⟨hi', by omega⟩, by omega⟩
  have hpick : ∀ i' : I'_big,
      ∃ (p : Fin (n + 1) × Fin (n + 1) × Fin (2 * a + 1)),
        p.1 ≠ p.2.1 ∧
        ∃ (ℓ n' : ℕ) (hn' : n < n') (q : (Fin ℓ → Bool) → Fin n')
          (hq : IsNearBijection q)
          (hclq : ∀ (u v : Fin n') (hu : u.val ≠ 0) (hv : v.val ≠ 0), u < v →
            ∀ d d' : ℕ → Bool,
              d ∈ prefixCylinder (nearBijectionInv hq hu) →
              d' ∈ prefixCylinder (nearBijectionInv hq hv) →
              approxRel G_seq ℓ p.2.2.1 d d')
          (b : ℕ),
          cs.tagEquiv b = .cliqueBlock ℓ p.2.2.1 n' hn' q hq hclq ∧
          (cs.blockUnion b ∩ Set.Icc ((i'.1 : ℤ) - a) ((i'.1 : ℤ) + a)).Nonempty ∧
          approxRel G_seq ℓ p.2.2.1 (c p.1) (c p.2.1) := fun i' ↦ by
    obtain ⟨j₀, k₀, m, ℓ, n', hn', q, hq, hclq, b, hne, hm, htag, hwin, happrox⟩ :=
      hstep i'.1 i'.2.1 i'.2.2
    exact ⟨(j₀, k₀, ⟨m, by omega⟩), hne, ℓ, n', hn', q, hq, hclq, b, htag, hwin, happrox⟩
  choose f hf using hpick
  have : Infinite I'_big := hI'_big_inf.to_subtype
  obtain ⟨⟨j₀, k₀, mfin⟩, hfib_inf⟩ := Finite.exists_infinite_fiber f
  let m := mfin.1
  have hjk_ne : j₀ ≠ k₀ := by
    obtain ⟨i', hi'⟩ := hfib_inf.nonempty
    have := (hf i').1
    rwa [hi'] at this
  have happrox_all : ∀ L : ℕ, approxRel G_seq L m (c j₀) (c k₀) := fun L ↦ by
    by_contra hno
    let Dom := Σ (ℓ : Fin L) (n' : Fin (2 ^ L + 2)), (Fin ℓ.1 → Bool) → Fin n'.1
    let tagOfDom : Dom → Option (CodeTag G_seq n) := fun ⟨ℓ, n', q⟩ ↦
      if h : ∃ (hn' : n < n'.1) (hq : IsNearBijection q),
          ∀ (u v : Fin n'.1) (hu : u.val ≠ 0) (hv : v.val ≠ 0), u < v →
            ∀ d d' : ℕ → Bool,
              d ∈ prefixCylinder (nearBijectionInv hq hu) →
              d' ∈ prefixCylinder (nearBijectionInv hq hv) →
              approxRel G_seq ℓ.1 m d d'
      then some (.cliqueBlock ℓ.1 m n'.1 h.choose q h.choose_spec.choose h.choose_spec.choose_spec)
      else none
    let T_fin : Set (CodeTag G_seq n) := Option.some ⁻¹' Set.range tagOfDom
    have hT_fin : T_fin.Finite :=
      (Set.finite_range tagOfDom).preimage fun _ _ _ _ h ↦ Option.some.inj h
    let B_fin : Set ℕ := cs.tagEquiv.symm '' T_fin
    have hB_fin : B_fin.Finite := hT_fin.image _
    have hfib_sub : f ⁻¹' {(j₀, k₀, mfin)} ⊆
        ⋃ b ∈ B_fin, {x : I'_big |
          (cs.blockUnion b ∩ Set.Icc ((x.1 : ℤ) - a) ((x.1 : ℤ) + a)).Nonempty} := by
      intro x hx
      obtain ⟨_, ℓ, n', hn', q, hq, hclq, b, htag, hwin, happrox⟩ := hf x
      have hx' : f x = (j₀, k₀, mfin) := hx
      have happrox_m : approxRel G_seq ℓ m (c j₀) (c k₀) := by
        simpa only [hx', m] using happrox
      have hℓ_lt : ℓ < L := by
        by_contra! hge
        exact hno (approxRel_of_le hge happrox_m)
      have hn'_lt : n' < 2 ^ L + 2 := by
        have hb1 := nearBijection_card_bound hq
        have hpow : 2 ^ ℓ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hℓ_lt.le
        omega
      have hm_eq : (f x).2.2.1 = m := by simp [hx', m]
      have htag_m : cs.tagEquiv b =
          .cliqueBlock ℓ m n' hn' q hq (hm_eq ▸ hclq) := by
        simpa [hm_eq] using htag
      have hdom_eq : tagOfDom ⟨⟨ℓ, hℓ_lt⟩, ⟨n', hn'_lt⟩, q⟩ =
          some (.cliqueBlock ℓ m n' hn' q hq (hm_eq ▸ hclq)) := by
        dsimp [tagOfDom]
        exact dite_eq_left ⟨hn', hq, hm_eq ▸ hclq⟩
      have hb_mem : b ∈ B_fin := by
        refine ⟨cs.tagEquiv b, ⟨⟨⟨ℓ, hℓ_lt⟩, ⟨n', hn'_lt⟩, q⟩, ?_⟩, cs.tagEquiv.symm_apply_apply b⟩
        rw [hdom_eq, htag_m]
      exact Set.mem_iUnion₂.mpr ⟨b, hb_mem, hwin⟩
    have hcov_fin : (⋃ b ∈ B_fin, {x : I'_big |
        (cs.blockUnion b ∩ Set.Icc ((x.1 : ℤ) - a) ((x.1 : ℤ) + a)).Nonempty}).Finite := by
      refine Set.Finite.biUnion hB_fin fun b _ ↦ ?_
      refine Set.Finite.of_finite_image (f := fun x : I'_big ↦ x.1) ?_
        (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
      refine (Finset.finite_toSet (Finset.range (cs.blockStart (b + 1) + a + 1))).subset ?_
      rintro m_val ⟨x, ⟨z, hzu, hzw⟩, hxm⟩
      have hlt_B := (cs.blockUnion_subset_Ico_succ b hzu).2
      have hle_z := hzw.1
      have hm_eq : m_val = x.1 := hxm.symm
      rw [hm_eq]
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    exact (Set.infinite_coe_iff.mp hfib_inf) (hcov_fin.subset hfib_sub)
  have hadj_m : (G_seq m).Adj (c j₀) (c k₀) :=
    adj_of_forall_approxRel (cs.isClosed_adjSet m) happrox_all
  exact hc_ind ⟨j₀, rfl⟩ ⟨k₀, rfl⟩ (fun h ↦ hjk_ne (hc_inj h))
    (unionGraph_adj_iff.mpr ⟨m, hadj_m⟩)

/-- Uniform block-wise period/offset characterization of `cs.pi c` inside `cs.blockUnion j`. -/
lemma pi_block_period_eval {j W : ℕ} (hW : cs.blockWidth j = W) (c : ℕ → Bool) :
    (∀ p : ℕ, (p : ℤ) ∈ cs.blockUnion j → cs.pi c p = false) ∨
    ∃ s ≤ W, ∀ p : ℕ, (p : ℤ) ∈ cs.blockUnion j →
      (cs.pi c p = true ↔
        ∃ t < cs.blockRep j, p = cs.blockStart j + t * cs.blockPeriod j + s) := by
  classical
  cases htag : cs.tagEquiv j with
  | proj m =>
    cases hcm : c m with
    | false =>
      refine Or.inl fun p hp ↦ ?_
      rw [Bool.eq_false_iff]
      intro htrue
      rw [cs.pi_eq_true_iff_of_mem_blockUnion hp, Int.toNat_natCast,
        cs.blockMatches_proj_iff htag] at htrue
      exact Bool.false_ne_true (hcm.symm.trans htrue.2)
    | true =>
      refine Or.inr ⟨0, Nat.zero_le W, fun p hp ↦ ?_⟩
      rw [cs.pi_eq_true_iff_of_mem_blockUnion hp, Int.toNat_natCast,
        cs.blockMatches_proj_iff htag]
      simp [hcm]
  | pairBlock ℓ q hq =>
    let lbl := (q (restrictPrefix c ℓ)).val
    rcases Nat.eq_zero_or_pos lbl with h0 | hpos
    · refine Or.inl fun p hp ↦ ?_
      rw [Bool.eq_false_iff]
      intro htrue
      rw [cs.pi_eq_true_iff_of_mem_blockUnion hp, Int.toNat_natCast,
        cs.blockMatches_pairBlock_iff htag] at htrue
      exact False.elim (lt_irrefl 0 (by omega : 0 < 0))
    · have hlt_n : lbl < n := (q (restrictPrefix c ℓ)).isLt
      have hw : cs.blockWidth j = n - 2 := by
        rw [blockWidth_def, htag, tagWidth_pairBlock]
      have hn2 := cs.hn
      refine Or.inr ⟨lbl - 1, by omega, fun p hp ↦ ?_⟩
      rw [cs.pi_eq_true_iff_of_mem_blockUnion hp, Int.toNat_natCast,
        cs.blockMatches_pairBlock_iff htag]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hpos, h⟩⟩
  | cliqueBlock ℓ m n' hn' q hq hclq =>
    let lbl := (q (restrictPrefix c ℓ)).val
    rcases Nat.eq_zero_or_pos lbl with h0 | hpos
    · refine Or.inl fun p hp ↦ ?_
      rw [Bool.eq_false_iff]
      intro htrue
      rw [cs.pi_eq_true_iff_of_mem_blockUnion hp, Int.toNat_natCast,
        cs.blockMatches_cliqueBlock_iff htag] at htrue
      exact False.elim (lt_irrefl 0 (by omega : 0 < 0))
    · have hlt_n' : lbl < n' := (q (restrictPrefix c ℓ)).isLt
      have hw : cs.blockWidth j = (m + 1) * (n' - 2) := by
        rw [blockWidth_def, htag, tagWidth_cliqueBlock]
      have hmul : (lbl - 1) * (m + 1) ≤ W := by
        rw [← hW, hw, Nat.mul_comm]
        exact Nat.mul_le_mul_left (m + 1) (by omega)
      refine Or.inr ⟨(lbl - 1) * (m + 1), hmul, fun p hp ↦ ?_⟩
      rw [cs.pi_eq_true_iff_of_mem_blockUnion hp, Int.toNat_natCast,
        cs.blockMatches_cliqueBlock_iff htag]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hpos, h⟩⟩

/-- Inside any single shifted copy `cs.blockCopy j t` (`t < cs.blockRep j`), `cs.pi c` takes the
value `true` at most once. -/
lemma pi_block_single_true_in_copy {j t : ℕ} (ht : t < cs.blockRep j) (c : ℕ → Bool)
    {p₁ p₂ : ℕ} (hp₁ : (p₁ : ℤ) ∈ cs.blockCopy j t) (hp₂ : (p₂ : ℤ) ∈ cs.blockCopy j t)
    (ht₁ : cs.pi c p₁ = true) (ht₂ : cs.pi c p₂ = true) : p₁ = p₂ := by
  have hu₁ : (p₁ : ℤ) ∈ cs.blockUnion j := cs.blockCopy_subset_blockUnion ht hp₁
  have hu₂ : (p₂ : ℤ) ∈ cs.blockUnion j := cs.blockCopy_subset_blockUnion ht hp₂
  rcases cs.pi_block_period_eval (W := cs.blockWidth j) rfl c with hfalse | ⟨s, hsW, hs⟩
  · exact False.elim (Bool.false_ne_true ((hfalse p₁ hu₁).symm.trans ht₁))
  · obtain ⟨t₁, _, hp₁_eq⟩ := (hs p₁ hu₁).mp ht₁
    obtain ⟨t₂, _, hp₂_eq⟩ := (hs p₂ hu₂).mp ht₂
    have hc₁ : (p₁ : ℤ) ∈ cs.blockCopy j t₁ := by rw [mem_blockCopy_iff, hp₁_eq]; omega
    have hc₂ : (p₂ : ℤ) ∈ cs.blockCopy j t₂ := by rw [mem_blockCopy_iff, hp₂_eq]; omega
    have ht1 : t₁ = t := by
      by_contra hne
      exact Set.disjoint_left.mp (cs.blockCopy_disjoint hne) hc₁ hp₁
    have ht2 : t₂ = t := by
      by_contra hne
      exact Set.disjoint_left.mp (cs.blockCopy_disjoint hne) hc₂ hp₂
    subst ht1 ht2
    omega

end CodingScheme

end CodingSchemeProofs

end Papers.arxiv_2609_00514
