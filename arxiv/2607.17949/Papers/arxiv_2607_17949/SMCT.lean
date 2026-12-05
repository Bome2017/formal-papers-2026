module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Fernandez Abad, Sophie Klumper,
   Guido Schäfer, "Beyond Stability: Improved Efficiency Guarantees for $α$-Stable Matchings",
   arXiv:2607.17949, https://arxiv.org/abs/2607.17949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2607_17949.Defs
public import Papers.arxiv_2607_17949.SMT
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_17949.Boosting

/-!
# Cardinal $\alpha$-SMCT Decision Problems and `NP` Membership

Combinatorial equivalence between `SMT` and $\alpha$-SMCT (`main.tex:590-618`), formal encoding of
`Max-Weight-α-SMCT` (`main.tex:574-578`), and `NP` membership (`main.tex:586`) for Section 5 of
*Beyond Stability: Improved Efficiency Guarantees for $\alpha$-Stable Matchings*
(`arXiv:2607.17949`).

## Main definitions

* `SMTData.toPreferenceGraph`: cardinal $\alpha$-SMCT preference graph $v_{ij} = n + 1 - c_{ij}$,
  $w_{ji} = n + 1 - c_{ji}$ (`main.tex:591`).
* `SMCTData`, `encSMCTData`: finite complete positive rational cardinal matching instance.
* `MaxWeightAlphaSMCTInstance`, `encMaxWeightAlphaSMCTInstance`, `MaxWeightSMCTScheduleInstance`,
  `encMaxWeightSMCTScheduleInstance`: decision problem instances and encodings.
* `MaxWeightAlphaSMCTNearOne`, `MaxWeightAlphaSMCTSchedule`, `MaxWeightAlphaSMCT`: formal decision
  languages for `Max-Weight-α-SMCT`.

## Main results

* `SMTData.isAlphaStable_toPreferenceGraph_iff`: exact $\alpha$-stability equivalence for all real
  $\alpha \in ((n-1)/n, 1)$ (`main.tex:593-599`).
* `SMTData.socialWelfare_toPreferenceGraph_eq`: $SW(\sigma) = 2n(n+1) - w(\sigma)$
  (`main.tex:605-617`).
* `SMTData.exists_alphaStable_ge_iff_exists_stable_le`: exact threshold equivalence
  (`main.tex:601-618`).
* `maxWeightAlphaSMCTNearOne_mem_NP`, `maxWeightAlphaSMCT_mem_NP`,
  `maxWeightAlphaSMCTSchedule_mem_NP`: membership in `NP` (`main.tex:586`).
-/

public section

namespace Papers.arxiv_2607_17949

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Real-Valued Combinatorial Reduction (`SMT` to $\alpha$-SMCT) -/

/-- Reconstruct a permutation `σ : Equiv.Perm (Fin n)` from a perfect matching on
`Fin n ≃. Fin n`. -/
theorem exists_perm_of_isPerfect {n : ℕ} {G : PreferenceGraph (Fin n) (Fin n)}
    {M : Fin n ≃. Fin n} (hperf : G.IsPerfect M) :
    ∃ σ : Equiv.Perm (Fin n), M = σ.toPEquiv := by
  obtain ⟨_, hL, hR⟩ := (G.isPerfect_iff).mp hperf
  let f : Fin n → Fin n := fun i => (M i).get (hL i)
  let g : Fin n → Fin n := fun j => (M.symm j).get (hR j)
  have hgf : ∀ i, g (f i) = i := fun i => by
    have hmi : M i = some (f i) := (Option.some_get (hL i)).symm
    have hsym : M.symm (f i) = some i := M.eq_some_iff.mpr hmi
    have hget : some (g (f i)) = some i := (Option.some_get (hR (f i))).trans hsym
    exact Option.some.inj hget
  have hfg : ∀ j, f (g j) = j := fun j => by
    have hmj : M.symm j = some (g j) := (Option.some_get (hR j)).symm
    have hdir : M (g j) = some j := M.eq_some_iff.mp hmj
    have hget : some (f (g j)) = some j := (Option.some_get (hL (g j))).trans hdir
    exact Option.some.inj hget
  refine ⟨⟨f, g, hgf, hfg⟩, PEquiv.ext fun i => (Option.some_get (hL i)).symm⟩

namespace SMTData

/-- The cardinal preference graph $\mathrm{PG}$ constructed from a well-formed SMT instance `I` via
$v_{ij} = n + 1 - c_{ij}$ and $w_{ji} = n + 1 - c_{ji}$ (`main.tex:590-591`). -/
def toPreferenceGraph (I : SMTData) (_hI : I.IsWellFormed) :
    PreferenceGraph (Fin I.leftTier.length) (Fin I.leftTier.length) where
  v i j := ((I.leftTier.length + 1 - I.leftCost i.val j.val : ℕ) : ℝ)
  w j i := ((I.leftTier.length + 1 - I.rightCost j.val i.val : ℕ) : ℝ)
  v_nonneg _ _ := Nat.cast_nonneg _
  w_nonneg _ _ := Nat.cast_nonneg _

theorem toPreferenceGraph_v (I : SMTData) (hI : I.IsWellFormed)
    (i j : Fin I.leftTier.length) :
    (I.toPreferenceGraph hI).v i j =
      (I.leftTier.length : ℝ) + 1 - (I.leftCost i.val j.val : ℝ) := by
  have hle : I.leftCost i.val j.val ≤ I.leftTier.length + 1 :=
    (I.leftCost_bounds hI i.isLt j.isLt).2.trans (Nat.le_succ _)
  change ((I.leftTier.length + 1 - I.leftCost i.val j.val : ℕ) : ℝ) = _
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]

theorem toPreferenceGraph_w (I : SMTData) (hI : I.IsWellFormed)
    (j i : Fin I.leftTier.length) :
    (I.toPreferenceGraph hI).w j i =
      (I.leftTier.length : ℝ) + 1 - (I.rightCost j.val i.val : ℝ) := by
  have hle : I.rightCost j.val i.val ≤ I.leftTier.length + 1 :=
    (I.rightCost_bounds hI j.isLt i.isLt).2.trans (Nat.le_succ _)
  change ((I.leftTier.length + 1 - I.rightCost j.val i.val : ℕ) : ℝ) = _
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]

/-- Every cardinal valuation of `I.toPreferenceGraph hI` lies in $[1, n]$ (`main.tex:591`). -/
theorem toPreferenceGraph_val_bounds (I : SMTData) (hI : I.IsWellFormed)
    (i j : Fin I.leftTier.length) :
    (1 ≤ (I.toPreferenceGraph hI).v i j ∧
      (I.toPreferenceGraph hI).v i j ≤ I.leftTier.length) ∧
    (1 ≤ (I.toPreferenceGraph hI).w j i ∧
      (I.toPreferenceGraph hI).w j i ≤ I.leftTier.length) := by
  rw [toPreferenceGraph_v, toPreferenceGraph_w]
  have ⟨hl1, hl2⟩ := I.leftCost_bounds hI i.isLt j.isLt
  have ⟨hr1, hr2⟩ := I.rightCost_bounds hI j.isLt i.isLt
  have hl1' : (1 : ℝ) ≤ (I.leftCost i.val j.val : ℝ) := by exact_mod_cast hl1
  have hl2' : (I.leftCost i.val j.val : ℝ) ≤ (I.leftTier.length : ℝ) := by exact_mod_cast hl2
  have hr1' : (1 : ℝ) ≤ (I.rightCost j.val i.val : ℝ) := by exact_mod_cast hr1
  have hr2' : (I.rightCost j.val i.val : ℝ) ≤ (I.leftTier.length : ℝ) := by exact_mod_cast hr2
  constructor <;> constructor <;> linarith

/-- The cardinal preference graph `I.toPreferenceGraph hI` has complete compatibility
(`main.tex:591`). -/
theorem toPreferenceGraph_isComplete (I : SMTData) (hI : I.IsWellFormed) :
    (I.toPreferenceGraph hI).IsComplete := by
  rw [PreferenceGraph.isComplete_iff]
  intro i j
  rw [PreferenceGraph.isCompatible_iff_pos]
  have ⟨⟨hv1, _⟩, ⟨hw1, _⟩⟩ := I.toPreferenceGraph_val_bounds hI i j
  exact ⟨by linarith, by linarith⟩

/-- Key real-valued ratio lemma (`main.tex:598`): for integer costs `c₁ < c₂` in `[1, n]` and
$\alpha > (n - 1) / n$, we have $n + 1 - c_2 < \alpha (n + 1 - c_1)$. -/
private theorem val_lt_alpha_mul_val {n c₁ c₂ : ℕ} {α : ℝ}
    (hn : 0 < n) (hc₁ : 1 ≤ c₁) (hc₂ : c₂ ≤ n) (hlt : c₁ < c₂)
    (hα : ((n : ℝ) - 1) / (n : ℝ) < α) :
    ((n : ℝ) + 1 - (c₂ : ℝ)) < α * ((n : ℝ) + 1 - (c₁ : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (1 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁
  have h2 : (c₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hc₂
  have hstep : (c₁ : ℝ) + 1 ≤ (c₂ : ℝ) := by exact_mod_cast hlt
  have hv₁_pos : 0 < (n : ℝ) + 1 - (c₁ : ℝ) := by linarith
  have hv₁_le : (n : ℝ) + 1 - (c₁ : ℝ) ≤ (n : ℝ) := by linarith
  have hmul_lt : ((n : ℝ) - 1) / (n : ℝ) * ((n : ℝ) + 1 - (c₁ : ℝ)) <
      α * ((n : ℝ) + 1 - (c₁ : ℝ)) := mul_lt_mul_of_pos_right hα hv₁_pos
  have hratio : (n : ℝ) + 1 - (c₂ : ℝ) ≤
      ((n : ℝ) - 1) / (n : ℝ) * ((n : ℝ) + 1 - (c₁ : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
    nlinarith
  linarith

/-- **Stability equivalence (`main.tex:593-599`)**: for any $\alpha \in ((n-1)/n, 1)$, a matching
`M` is $\alpha$-stable in `I.toPreferenceGraph hI` iff `M = σ.toPEquiv` for a weakly stable
permutation `σ` of `I`. -/
theorem isAlphaStable_toPreferenceGraph_iff (I : SMTData) (hI : I.IsWellFormed)
    {α : ℝ} (hα_lo : ((I.leftTier.length : ℝ) - 1) / (I.leftTier.length : ℝ) < α)
    (hα_hi : α < 1) (M : Fin I.leftTier.length ≃. Fin I.leftTier.length) :
    (I.toPreferenceGraph hI).IsAlphaStable α M ↔
      ∃ σ : Equiv.Perm (Fin I.leftTier.length), M = σ.toPEquiv ∧ I.IsStablePerm σ := by
  have hn : 0 < I.leftTier.length := (SMTData.isWellFormed_iff.mp hI).1
  have hn_pos : (0 : ℝ) < (I.leftTier.length : ℝ) := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := by
    have hnonneg : (0 : ℝ) ≤ ((I.leftTier.length : ℝ) - 1) / (I.leftTier.length : ℝ) := by
      refine div_nonneg ?_ hn_pos.le
      have : (1 : ℝ) ≤ (I.leftTier.length : ℝ) := by exact_mod_cast hn
      linarith
    linarith
  have hcomp := I.toPreferenceGraph_isComplete hI
  let G := I.toPreferenceGraph hI
  constructor
  · intro hstab
    have hperf := hstab.isPerfect_of_isComplete rfl hcomp hα_pos
    obtain ⟨σ, rfl⟩ := exists_perm_of_isPerfect hperf
    refine ⟨σ, rfl, ?_⟩
    rw [SMTData.isStablePerm_iff]
    intro i j ⟨hlc, hrc⟩
    refine (G.isAlphaStable_iff.mp hstab).2 i j ?_
    rw [G.isAlphaBlocking_iff]
    refine ⟨G.isComplete_iff.mp hcomp i j, ?_, ?_⟩
    · have hMi : σ.toPEquiv i = some (σ i) := rfl
      rw [G.leftVal_of_eq_some hMi, I.toPreferenceGraph_v hI i (σ i), I.toPreferenceGraph_v hI i j]
      exact val_lt_alpha_mul_val hn (I.leftCost_bounds hI i.isLt j.isLt).1
        (I.leftCost_bounds hI i.isLt (σ i).isLt).2 hlc hα_lo
    · have hMj : σ.toPEquiv.symm j = some (σ.symm j) := by
        rw [← PEquiv.eq_some_iff]; change σ.toPEquiv (σ.symm j) = some j
        simp [Equiv.toPEquiv_apply]
      rw [G.rightVal_of_eq_some hMj, I.toPreferenceGraph_w hI j (σ.symm j),
        I.toPreferenceGraph_w hI j i]
      exact val_lt_alpha_mul_val hn (I.rightCost_bounds hI j.isLt i.isLt).1
        (I.rightCost_bounds hI j.isLt (σ.symm j).isLt).2 hrc hα_lo
  · rintro ⟨σ, rfl, hstab⟩
    rw [G.isAlphaStable_iff]
    refine ⟨G.isMatching_iff.mpr fun i j _ => G.isComplete_iff.mp hcomp i j, fun i j hblk => ?_⟩
    obtain ⟨_, hlv, hrv⟩ := G.isAlphaBlocking_iff.mp hblk
    have hMi : σ.toPEquiv i = some (σ i) := rfl
    have hMj : σ.toPEquiv.symm j = some (σ.symm j) := by
      rw [← PEquiv.eq_some_iff]; change σ.toPEquiv (σ.symm j) = some j
      simp [Equiv.toPEquiv_apply]
    rw [G.leftVal_of_eq_some hMi, I.toPreferenceGraph_v hI i (σ i),
      I.toPreferenceGraph_v hI i j] at hlv
    rw [G.rightVal_of_eq_some hMj, I.toPreferenceGraph_w hI j (σ.symm j),
      I.toPreferenceGraph_w hI j i] at hrv
    have hv_pos : 0 < (I.leftTier.length : ℝ) + 1 - (I.leftCost i.val j.val : ℝ) := by
      have := (I.leftCost_bounds hI i.isLt j.isLt).2
      have : (I.leftCost i.val j.val : ℝ) ≤ (I.leftTier.length : ℝ) := by exact_mod_cast this
      linarith
    have hw_pos : 0 < (I.leftTier.length : ℝ) + 1 - (I.rightCost j.val i.val : ℝ) := by
      have := (I.rightCost_bounds hI j.isLt i.isLt).2
      have : (I.rightCost j.val i.val : ℝ) ≤ (I.leftTier.length : ℝ) := by exact_mod_cast this
      linarith
    have hl_lt : (I.leftCost i.val j.val : ℝ) < (I.leftCost i.val (σ i).val : ℝ) := by
      have : α * ((I.leftTier.length : ℝ) + 1 - (I.leftCost i.val j.val : ℝ)) <
          1 * ((I.leftTier.length : ℝ) + 1 - (I.leftCost i.val j.val : ℝ)) :=
        mul_lt_mul_of_pos_right hα_hi hv_pos
      linarith
    have hr_lt : (I.rightCost j.val i.val : ℝ) < (I.rightCost j.val (σ.symm j).val : ℝ) := by
      have : α * ((I.leftTier.length : ℝ) + 1 - (I.rightCost j.val i.val : ℝ)) <
          1 * ((I.leftTier.length : ℝ) + 1 - (I.rightCost j.val i.val : ℝ)) :=
        mul_lt_mul_of_pos_right hα_hi hw_pos
      linarith
    exact (SMTData.isStablePerm_iff.mp hstab) i j ⟨by exact_mod_cast hl_lt, by exact_mod_cast hr_lt⟩

/-- **Social welfare identity (`main.tex:605-617`)**:
$SW(\sigma) = 2n(n + 1) - w(\sigma)$ for every permutation `σ`. -/
theorem socialWelfare_toPreferenceGraph_eq (I : SMTData) (hI : I.IsWellFormed)
    (σ : Equiv.Perm (Fin I.leftTier.length)) :
    (I.toPreferenceGraph hI).socialWelfare σ.toPEquiv =
      2 * (I.leftTier.length : ℝ) * ((I.leftTier.length : ℝ) + 1) - (I.matchingWeight σ : ℝ) := by
  rw [(I.toPreferenceGraph hI).socialWelfare_eq_sum_left, SMTData.matchingWeight_eq_sum,
    Nat.cast_sum]
  trans ∑ i : Fin I.leftTier.length,
      ((2 * ((I.leftTier.length : ℝ) + 1)) -
        ((I.leftCost i.val (σ i).val + I.rightCost (σ i).val i.val : ℕ) : ℝ))
  · refine Finset.sum_congr rfl fun i _ => ?_
    change (I.toPreferenceGraph hI).v i (σ i) + (I.toPreferenceGraph hI).w (σ i) i = _
    rw [I.toPreferenceGraph_v hI i (σ i), I.toPreferenceGraph_w hI (σ i) i, Nat.cast_add]
    ring
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- **Threshold equivalence (`main.tex:601-618`)**: for any $\alpha \in ((n-1)/n, 1)$ and
$K \in \mathbb{R}$, `I.toPreferenceGraph hI` has an $\alpha$-stable matching with social welfare
$\ge 2n(n + 1) - K$ iff `I` has a weakly stable matching with weight $\le K$. -/
theorem exists_alphaStable_ge_iff_exists_stable_le (I : SMTData) (hI : I.IsWellFormed)
    {α : ℝ} (hα_lo : ((I.leftTier.length : ℝ) - 1) / (I.leftTier.length : ℝ) < α)
    (hα_hi : α < 1) (K : ℝ) :
    (∃ M : Fin I.leftTier.length ≃. Fin I.leftTier.length,
        (I.toPreferenceGraph hI).IsAlphaStable α M ∧
        2 * (I.leftTier.length : ℝ) * ((I.leftTier.length : ℝ) + 1) - K ≤
          (I.toPreferenceGraph hI).socialWelfare M) ↔
      (∃ σ : Equiv.Perm (Fin I.leftTier.length),
        I.IsStablePerm σ ∧ (I.matchingWeight σ : ℝ) ≤ K) := by
  constructor
  · rintro ⟨M, hstab, hsw⟩
    obtain ⟨σ, rfl, hσ⟩ := (I.isAlphaStable_toPreferenceGraph_iff hI hα_lo hα_hi M).mp hstab
    rw [I.socialWelfare_toPreferenceGraph_eq hI σ] at hsw
    exact ⟨σ, hσ, by linarith⟩
  · rintro ⟨σ, hσ, hwt⟩
    refine ⟨σ.toPEquiv,
      (I.isAlphaStable_toPreferenceGraph_iff hI hα_lo hα_hi σ.toPEquiv).mpr ⟨σ, rfl, hσ⟩, ?_⟩
    rw [I.socialWelfare_toPreferenceGraph_eq hI σ]
    linarith

/-- Every well-formed SMT instance admits at least one weakly stable perfect matching
(via deferred acceptance in `Boosting.lean`). -/
theorem exists_isStablePerm (I : SMTData) (hI : I.IsWellFormed) :
    ∃ σ : Equiv.Perm (Fin I.leftTier.length), I.IsStablePerm σ := by
  let G := I.toPreferenceGraph hI
  obtain ⟨M, hstab⟩ := G.exists_isStable
  have h1 : G.IsAlphaStable 1 M := (G.isStable_iff_isAlphaStable_one M).mp hstab
  have hcomp := I.toPreferenceGraph_isComplete hI
  have hperf := h1.isPerfect_of_isComplete rfl hcomp zero_lt_one
  obtain ⟨σ, rfl⟩ := exists_perm_of_isPerfect hperf
  refine ⟨σ, ?_⟩
  rw [SMTData.isStablePerm_iff]
  intro i j ⟨hlc, hrc⟩
  refine (G.isAlphaStable_iff.mp h1).2 i j ?_
  rw [G.isAlphaBlocking_iff]
  refine ⟨G.isComplete_iff.mp hcomp i j, ?_, ?_⟩
  · have hMi : σ.toPEquiv i = some (σ i) := rfl
    rw [G.leftVal_of_eq_some hMi, one_mul, I.toPreferenceGraph_v hI i (σ i),
      I.toPreferenceGraph_v hI i j]
    have : (I.leftCost i.val j.val : ℝ) < (I.leftCost i.val (σ i).val : ℝ) := by exact_mod_cast hlc
    linarith
  · have hMj : σ.toPEquiv.symm j = some (σ.symm j) := by
      rw [← PEquiv.eq_some_iff]; change σ.toPEquiv (σ.symm j) = some j
      simp [Equiv.toPEquiv_apply]
    rw [G.rightVal_of_eq_some hMj, one_mul, I.toPreferenceGraph_w hI j (σ.symm j),
      I.toPreferenceGraph_w hI j i]
    have : (I.rightCost j.val i.val : ℝ) < (I.rightCost j.val (σ.symm j).val : ℝ) := by
      exact_mod_cast hrc
    linarith

/-- Every permutation matching of a well-formed SMT instance has weight in $[2n, 2n^2]$. -/
theorem matchingWeight_bounds (I : SMTData) (hI : I.IsWellFormed)
    (σ : Equiv.Perm (Fin I.leftTier.length)) :
    2 * I.leftTier.length ≤ I.matchingWeight σ ∧
      I.matchingWeight σ ≤ 2 * I.leftTier.length * I.leftTier.length := by
  rw [SMTData.matchingWeight_eq_sum]
  constructor
  · calc
      2 * I.leftTier.length = ∑ _i : Fin I.leftTier.length, 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin I.leftTier.length,
            (I.leftCost i.val (σ i).val + I.rightCost (σ i).val i.val) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := (I.leftCost_bounds hI i.isLt (σ i).isLt).1
        have h2 := (I.rightCost_bounds hI (σ i).isLt i.isLt).1
        omega
  · calc
      ∑ i : Fin I.leftTier.length,
          (I.leftCost i.val (σ i).val + I.rightCost (σ i).val i.val)
        ≤ ∑ _i : Fin I.leftTier.length, (2 * I.leftTier.length) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := (I.leftCost_bounds hI i.isLt (σ i).isLt).2
        have h2 := (I.rightCost_bounds hI (σ i).isLt i.isLt).2
        omega
      _ = 2 * I.leftTier.length * I.leftTier.length := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

end SMTData

/-! ### Part 2: Formal Complexity-Theoretic `Max-Weight-α-SMCT` -/

/-- A complete cardinal matching market (`SMCT`, `main.tex:574-578`) encoded by square $n \times n$
matrices of positive rational left and right valuations. -/
@[ext]
structure SMCTData where
  /-- Left agents' valuation matrix `v[i][j]`. -/
  leftVal : List (List ℚ)
  /-- Right agents' valuation matrix `w[j][i]`. -/
  rightVal : List (List ℚ)
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `SMCTData` as a framed pair of rational matrices. -/
def encSMCTData : SMCTData ↪ List Bool where
  toFun d := encPair (encList (encList encRat)) (encList (encList encRat)) (d.leftVal, d.rightVal)
  inj' a b h := by
    have hp := (encPair (encList (encList encRat)) (encList (encList encRat))).injective h
    exact SMCTData.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

private theorem computableInPolyTime_smctData_pair :
    ComputableInPolyTime (fun d : SMCTData => (d.leftVal, d.rightVal)) encSMCTData
      (encPair (encList (encList encRat)) (encList (encList encRat))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_smctData_leftVal :
    ComputableInPolyTime SMCTData.leftVal encSMCTData (encList (encList encRat)) :=
  computableInPolyTime_smctData_pair.fst'

@[fun_prop]
theorem computableInPolyTime_smctData_rightVal :
    ComputableInPolyTime SMCTData.rightVal encSMCTData (encList (encList encRat)) :=
  computableInPolyTime_smctData_pair.snd'

@[fun_prop]
theorem computableInPolyTime_smctData_mk {α : Type} {enc : α ↪ List Bool}
    {f g : α → List (List ℚ)}
    (hf : ComputableInPolyTime f enc (encList (encList encRat)))
    (hg : ComputableInPolyTime g enc (encList (encList encRat))) :
    ComputableInPolyTime (fun a => SMCTData.mk (f a) (g a)) enc encSMCTData :=
  (hf.prod hg).of_enc_eq fun _ => rfl

namespace SMCTData

/-- Well-formedness of an `SMCTData` instance: $n \ge 1$ agents per side, square $n \times n$
matrices, and strictly positive rational valuations on all pairs (complete preference lists). -/
def IsWellFormed (d : SMCTData) : Prop :=
  0 < d.leftVal.length ∧
  d.rightVal.length = d.leftVal.length ∧
  (∀ row ∈ d.leftVal, row.length = d.leftVal.length ∧ ∀ q ∈ row, (0 : ℚ) < q) ∧
  (∀ row ∈ d.rightVal, row.length = d.leftVal.length ∧ ∀ q ∈ row, (0 : ℚ) < q)

theorem isWellFormed_iff {d : SMCTData} :
    d.IsWellFormed ↔
      0 < d.leftVal.length ∧
      d.rightVal.length = d.leftVal.length ∧
      (∀ row ∈ d.leftVal, row.length = d.leftVal.length ∧ ∀ q ∈ row, (0 : ℚ) < q) ∧
      (∀ row ∈ d.rightVal, row.length = d.leftVal.length ∧ ∀ q ∈ row, (0 : ℚ) < q) := by
  rfl

/-- Lookup `v_{ij}` in `d.leftVal`. -/
def vAt (d : SMCTData) (i j : ℕ) : ℚ :=
  (d.leftVal.getD i []).getD j 0

/-- Lookup `w_{ji}` in `d.rightVal`. -/
def wAt (d : SMCTData) (j i : ℕ) : ℚ :=
  (d.rightVal.getD j []).getD i 0

theorem vAt_eq (d : SMCTData) (i j : ℕ) : d.vAt i j = (d.leftVal.getD i []).getD j 0 := by rfl

theorem wAt_eq (d : SMCTData) (j i : ℕ) : d.wAt j i = (d.rightVal.getD j []).getD i 0 := by rfl

theorem vAt_pos {d : SMCTData} (hd : d.IsWellFormed) {i j : ℕ}
    (hi : i < d.leftVal.length) (hj : j < d.leftVal.length) :
    0 < d.vAt i j := by
  obtain ⟨_, _, hL, _⟩ := isWellFormed_iff.mp hd
  have hrow_mem : d.leftVal[i] ∈ d.leftVal := List.getElem_mem hi
  have ⟨hrow_len, hrow_pos⟩ := hL _ hrow_mem
  unfold vAt
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hrow_len.symm ▸ hj)]
  exact hrow_pos _ (List.getElem_mem _)

theorem wAt_pos {d : SMCTData} (hd : d.IsWellFormed) {j i : ℕ}
    (hj : j < d.leftVal.length) (hi : i < d.leftVal.length) :
    0 < d.wAt j i := by
  obtain ⟨_, hRlen, _, hR⟩ := isWellFormed_iff.mp hd
  have hj' : j < d.rightVal.length := hRlen.symm ▸ hj
  have hrow_mem : d.rightVal[j] ∈ d.rightVal := List.getElem_mem hj'
  have ⟨hrow_len, hrow_pos⟩ := hR _ hrow_mem
  unfold wAt
  rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ (hrow_len.symm ▸ hi)]
  exact hrow_pos _ (List.getElem_mem _)

/-- Lift a well-formed rational `SMCTData` to a real-valued `PreferenceGraph`. -/
def toPreferenceGraph (d : SMCTData) (hd : d.IsWellFormed) :
    PreferenceGraph (Fin d.leftVal.length) (Fin d.leftVal.length) where
  v i j := (d.vAt i.val j.val : ℝ)
  w j i := (d.wAt j.val i.val : ℝ)
  v_nonneg i j := by exact_mod_cast (d.vAt_pos hd i.isLt j.isLt).le
  w_nonneg j i := by exact_mod_cast (d.wAt_pos hd j.isLt i.isLt).le

theorem toPreferenceGraph_v (d : SMCTData) (hd : d.IsWellFormed)
    (i j : Fin d.leftVal.length) :
    (d.toPreferenceGraph hd).v i j = (d.vAt i.val j.val : ℝ) := by rfl

theorem toPreferenceGraph_w (d : SMCTData) (hd : d.IsWellFormed)
    (j i : Fin d.leftVal.length) :
    (d.toPreferenceGraph hd).w j i = (d.wAt j.val i.val : ℝ) := by rfl

theorem toPreferenceGraph_isComplete (d : SMCTData) (hd : d.IsWellFormed) :
    (d.toPreferenceGraph hd).IsComplete := by
  rw [PreferenceGraph.isComplete_iff]
  intro i j
  rw [PreferenceGraph.isCompatible_iff_pos, d.toPreferenceGraph_v hd, d.toPreferenceGraph_w hd]
  exact ⟨by exact_mod_cast d.vAt_pos hd i.isLt j.isLt,
    by exact_mod_cast d.wAt_pos hd j.isLt i.isLt⟩

/-- Computable well-formedness check for `SMCTData`. -/
private def wellFormedBool (d : SMCTData) : Bool :=
  decide (0 < d.leftVal.length) &&
  (d.rightVal.length == d.leftVal.length) &&
  d.leftVal.all (fun row =>
    (row.length == d.leftVal.length) && row.all (fun q => decide (0 < q))) &&
  d.rightVal.all (fun row =>
    (row.length == d.leftVal.length) && row.all (fun q => decide (0 < q)))

private theorem wellFormedBool_eq_true_iff (d : SMCTData) :
    d.wellFormedBool = true ↔ d.IsWellFormed := by
  rw [isWellFormed_iff]
  simp only [wellFormedBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  tauto

@[fun_prop]
private theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime SMCTData.wellFormedBool encSMCTData encBool := by
  unfold wellFormedBool
  fun_prop

end SMCTData

/-- An instance `(data, alpha, omega)` of `Max-Weight-α-SMCT` (`main.tex:574-578`). -/
@[ext]
structure MaxWeightAlphaSMCTInstance where
  /-- The underlying complete cardinal matching instance. -/
  data : SMCTData
  /-- Stability relaxation parameter $\alpha \in \mathbb{Q}$. -/
  alpha : ℚ
  /-- Social-welfare threshold $\omega \in \mathbb{Q}^+$. -/
  omega : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `MaxWeightAlphaSMCTInstance` as a nested framed pair. -/
def encMaxWeightAlphaSMCTInstance : MaxWeightAlphaSMCTInstance ↪ List Bool where
  toFun x := encPair encSMCTData (encPair encRat encRat) (x.data, (x.alpha, x.omega))
  inj' a b h := by
    have hp := (encPair encSMCTData (encPair encRat encRat)).injective h
    exact MaxWeightAlphaSMCTInstance.ext (congrArg Prod.fst hp)
      (congrArg (fun p => p.2.1) hp) (congrArg (fun p => p.2.2) hp)

/-- An instance `(data, omega)` of `Max-Weight-α-SMCT` for a fixed size-dependent schedule
$\alpha : \mathbb{N} \to \mathbb{Q}$ (`main.tex:582`). -/
@[ext]
structure MaxWeightSMCTScheduleInstance where
  /-- The underlying complete cardinal matching instance. -/
  data : SMCTData
  /-- Social-welfare threshold $\omega \in \mathbb{Q}^+$. -/
  omega : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `MaxWeightSMCTScheduleInstance` as a framed pair `(data, omega)`. -/
def encMaxWeightSMCTScheduleInstance : MaxWeightSMCTScheduleInstance ↪ List Bool where
  toFun x := encPair encSMCTData encRat (x.data, x.omega)
  inj' a b h := by
    have hp := (encPair encSMCTData encRat).injective h
    exact MaxWeightSMCTScheduleInstance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- **`Max-Weight-α-SMCT`** restricted to the near-one regime $\alpha \in ((n-1)/n, 1)$
(`main.tex:574-583`). -/
def MaxWeightAlphaSMCTNearOne : Set MaxWeightAlphaSMCTInstance :=
  {x | ∃ hd : x.data.IsWellFormed,
    ((x.data.leftVal.length : ℚ) - 1) / (x.data.leftVal.length : ℚ) < x.alpha ∧
    x.alpha < 1 ∧ 0 < x.omega ∧
    ∃ M : Fin x.data.leftVal.length ≃. Fin x.data.leftVal.length,
      (x.data.toPreferenceGraph hd).IsAlphaStable (x.alpha : ℝ) M ∧
      (x.omega : ℝ) ≤ (x.data.toPreferenceGraph hd).socialWelfare M}

theorem mem_MaxWeightAlphaSMCTNearOne_iff {x : MaxWeightAlphaSMCTInstance} :
    x ∈ MaxWeightAlphaSMCTNearOne ↔
      ∃ hd : x.data.IsWellFormed,
        ((x.data.leftVal.length : ℚ) - 1) / (x.data.leftVal.length : ℚ) < x.alpha ∧
        x.alpha < 1 ∧ 0 < x.omega ∧
        ∃ M : Fin x.data.leftVal.length ≃. Fin x.data.leftVal.length,
          (x.data.toPreferenceGraph hd).IsAlphaStable (x.alpha : ℝ) M ∧
          (x.omega : ℝ) ≤ (x.data.toPreferenceGraph hd).socialWelfare M := by
  rfl

/-- **`Max-Weight-α-SMCT`** for a fixed size-dependent schedule $\alpha : \mathbb{N} \to \mathbb{Q}$
(`main.tex:581-583`). -/
def MaxWeightAlphaSMCTSchedule (α : ℕ → ℚ) : Set MaxWeightSMCTScheduleInstance :=
  {x | ∃ hd : x.data.IsWellFormed,
    0 < x.omega ∧
    ∃ M : Fin x.data.leftVal.length ≃. Fin x.data.leftVal.length,
      (x.data.toPreferenceGraph hd).IsAlphaStable (α x.data.leftVal.length : ℝ) M ∧
      (x.omega : ℝ) ≤ (x.data.toPreferenceGraph hd).socialWelfare M}

theorem mem_MaxWeightAlphaSMCTSchedule_iff {α : ℕ → ℚ} {x : MaxWeightSMCTScheduleInstance} :
    x ∈ MaxWeightAlphaSMCTSchedule α ↔
      ∃ hd : x.data.IsWellFormed,
        0 < x.omega ∧
        ∃ M : Fin x.data.leftVal.length ≃. Fin x.data.leftVal.length,
          (x.data.toPreferenceGraph hd).IsAlphaStable (α x.data.leftVal.length : ℝ) M ∧
          (x.omega : ℝ) ≤ (x.data.toPreferenceGraph hd).socialWelfare M := by
  rfl

/-- General **`Max-Weight-α-SMCT`** over all $\alpha \in (0, 1]$ (`main.tex:574-578`). -/
def MaxWeightAlphaSMCT : Set MaxWeightAlphaSMCTInstance :=
  {x | ∃ hd : x.data.IsWellFormed,
    0 < x.alpha ∧ x.alpha ≤ 1 ∧ 0 < x.omega ∧
    ∃ M : Fin x.data.leftVal.length ≃. Fin x.data.leftVal.length,
      (x.data.toPreferenceGraph hd).IsAlphaStable (x.alpha : ℝ) M ∧
      (x.omega : ℝ) ≤ (x.data.toPreferenceGraph hd).socialWelfare M}

theorem mem_MaxWeightAlphaSMCT_iff {x : MaxWeightAlphaSMCTInstance} :
    x ∈ MaxWeightAlphaSMCT ↔
      ∃ hd : x.data.IsWellFormed,
        0 < x.alpha ∧ x.alpha ≤ 1 ∧ 0 < x.omega ∧
        ∃ M : Fin x.data.leftVal.length ≃. Fin x.data.leftVal.length,
          (x.data.toPreferenceGraph hd).IsAlphaStable (x.alpha : ℝ) M ∧
          (x.omega : ℝ) ≤ (x.data.toPreferenceGraph hd).socialWelfare M := by
  rfl

/-! ### Part 3: `NP` Membership via Denominator-Cleared Rational Welfare Verification -/

namespace MaxWeightAlphaSMCTNP

private theorem computableInPolyTime_inst_pair :
    ComputableInPolyTime
      (fun x : MaxWeightAlphaSMCTInstance => (x.data, (x.alpha, x.omega)))
      encMaxWeightAlphaSMCTInstance (encPair encSMCTData (encPair encRat encRat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_inst_data :
    ComputableInPolyTime MaxWeightAlphaSMCTInstance.data
      encMaxWeightAlphaSMCTInstance encSMCTData :=
  computableInPolyTime_inst_pair.fst'

@[fun_prop]
theorem computableInPolyTime_inst_alpha :
    ComputableInPolyTime MaxWeightAlphaSMCTInstance.alpha
      encMaxWeightAlphaSMCTInstance encRat :=
  computableInPolyTime_inst_pair.snd'.fst'

@[fun_prop]
theorem computableInPolyTime_inst_omega :
    ComputableInPolyTime MaxWeightAlphaSMCTInstance.omega
      encMaxWeightAlphaSMCTInstance encRat :=
  computableInPolyTime_inst_pair.snd'.snd'

@[fun_prop]
theorem computableInPolyTime_inst_mk {α : Type} {enc : α ↪ List Bool}
    {fd : α → SMCTData} {fa fw : α → ℚ}
    (hd : ComputableInPolyTime fd enc encSMCTData)
    (ha : ComputableInPolyTime fa enc encRat)
    (hw : ComputableInPolyTime fw enc encRat) :
    ComputableInPolyTime (fun a => MaxWeightAlphaSMCTInstance.mk (fd a) (fa a) (fw a))
      enc encMaxWeightAlphaSMCTInstance :=
  (hd.prod (ha.prod hw)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_sched_pair :
    ComputableInPolyTime (fun x : MaxWeightSMCTScheduleInstance => (x.data, x.omega))
      encMaxWeightSMCTScheduleInstance (encPair encSMCTData encRat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_sched_data :
    ComputableInPolyTime MaxWeightSMCTScheduleInstance.data
      encMaxWeightSMCTScheduleInstance encSMCTData :=
  computableInPolyTime_sched_pair.fst'

@[fun_prop]
theorem computableInPolyTime_sched_omega :
    ComputableInPolyTime MaxWeightSMCTScheduleInstance.omega
      encMaxWeightSMCTScheduleInstance encRat :=
  computableInPolyTime_sched_pair.snd'

@[fun_prop]
theorem computableInPolyTime_sched_mk {α : Type} {enc : α ↪ List Bool}
    {fd : α → SMCTData} {fw : α → ℚ}
    (hd : ComputableInPolyTime fd enc encSMCTData)
    (hw : ComputableInPolyTime fw enc encRat) :
    ComputableInPolyTime (fun a => MaxWeightSMCTScheduleInstance.mk (fd a) (fw a))
      enc encMaxWeightSMCTScheduleInstance :=
  (hd.prod hw).of_enc_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_vAt {α : Type} {enc : α ↪ List Bool}
    {fd : α → SMCTData} {fi fj : α → ℕ}
    (hd : ComputableInPolyTime fd enc encSMCTData)
    (hi : ComputableInPolyTime fi enc encUnary)
    (hj : ComputableInPolyTime fj enc encUnary) :
    ComputableInPolyTime (fun a => (fd a).vAt (fi a) (fj a)) enc encRat := by
  unfold SMCTData.vAt
  have hrow : ComputableInPolyTime (fun a => (fd a).leftVal.getD (fi a) []) enc (encList encRat) :=
    listGetDWithInput (computableInPolyTime_smctData_leftVal.comp hd) hi []
  exact listGetDWithInput hrow hj 0

@[fun_prop]
private theorem computableInPolyTime_wAt {α : Type} {enc : α ↪ List Bool}
    {fd : α → SMCTData} {fj fi : α → ℕ}
    (hd : ComputableInPolyTime fd enc encSMCTData)
    (hj : ComputableInPolyTime fj enc encUnary)
    (hi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun a => (fd a).wAt (fj a) (fi a)) enc encRat := by
  unfold SMCTData.wAt
  have hrow : ComputableInPolyTime (fun a => (fd a).rightVal.getD (fj a) []) enc (encList encRat) :=
    listGetDWithInput (computableInPolyTime_smctData_rightVal.comp hd) hj []
  exact listGetDWithInput hrow hi 0

/-- Denominator-cleared exact check of `ω ≤ terms.sum` for a list of rationals `terms`. -/
private def ratSumGeBool (terms : List ℚ) (ω : ℚ) : Bool :=
  let D : ℕ := ω.den * (terms.map Rat.den).prod
  decide (ω.num * ((D / ω.den : ℕ) : ℤ) ≤
    (terms.map fun q => q.num * ((D / q.den : ℕ) : ℤ)).sum)

private theorem ratSumGeBool_eq_true_iff (terms : List ℚ) (ω : ℚ) :
    ratSumGeBool terms ω = true ↔ ω ≤ terms.sum := by
  unfold ratSumGeBool
  set D : ℕ := ω.den * (terms.map Rat.den).prod
  have hDpos : 0 < D := Nat.mul_pos ω.pos (List.prod_pos (by simp [Rat.pos]))
  have hDposQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hDpos
  have hdvd_ω : ω.den ∣ D := dvd_mul_right _ _
  have hdvd_mem : ∀ q ∈ terms, q.den ∣ D := fun q hq =>
    dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)) _
  have hsum_cast :
      (((terms.map fun q => q.num * ((D / q.den : ℕ) : ℤ)).sum : ℤ) : ℚ) =
        (D : ℚ) * terms.sum := by
    have haux : ∀ l : List ℚ, (∀ q ∈ l, q.den ∣ D) →
        (((l.map fun q => q.num * ((D / q.den : ℕ) : ℤ)).sum : ℤ) : ℚ) =
          (D : ℚ) * l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons q qs ih =>
        have hq := hl q (List.mem_cons_self ..)
        have hqs := ih fun r hr => hl r (List.mem_cons_of_mem q hr)
        simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add]
        rw [← Rat.clearDenom_entry hq, hqs]
    exact haux terms hdvd_mem
  rw [decide_eq_true_eq]
  have hcast : (ω.num * ((D / ω.den : ℕ) : ℤ) ≤
      (terms.map fun q => q.num * ((D / q.den : ℕ) : ℤ)).sum) ↔
      ((ω.num * ((D / ω.den : ℕ) : ℤ) : ℤ) : ℚ) ≤
        (((terms.map fun q => q.num * ((D / q.den : ℕ) : ℤ)).sum : ℤ) : ℚ) := by
    exact_mod_cast Iff.rfl
  rw [hcast, ← Rat.clearDenom_entry hdvd_ω, hsum_cast, mul_le_mul_iff_right₀ hDposQ]

@[fun_prop]
private theorem computableInPolyTime_ratSumGeBool {α : Type} {enc : α ↪ List Bool}
    {fterms : α → List ℚ} {fω : α → ℚ}
    (hterms : ComputableInPolyTime fterms enc (encList encRat))
    (hω : ComputableInPolyTime fω enc encRat) :
    ComputableInPolyTime (fun a => ratSumGeBool (fterms a) (fω a)) enc encBool := by
  unfold ratSumGeBool
  have hdens : ComputableInPolyTime (fun a => (fterms a).map Rat.den) enc (encList encNat) :=
    mapWithInput hterms (rat_den.comp (snd enc encRat))
  have hD : ComputableInPolyTime (fun a => (fω a).den * ((fterms a).map Rat.den).prod)
      enc encNat :=
    binary_mul' (rat_den.comp hω) (binary_prod.comp hdens)
  have hlhs : ComputableInPolyTime
      (fun a => (fω a).num * (((fω a).den * ((fterms a).map Rat.den).prod / (fω a).den : ℕ) : ℤ))
      enc encIntBin :=
    intBin_mul' (rat_num.comp hω) (intBin_natCast.comp (binary_div' hD (rat_den.comp hω)))
  have hcleared : ComputableInPolyTime
      (fun a => (fterms a).map fun q =>
        q.num * (((fω a).den * ((fterms a).map Rat.den).prod / q.den : ℕ) : ℤ))
      enc (encList encIntBin) := by
    refine mapWithInput hterms ?_
    exact intBin_mul' (rat_num.comp (snd enc encRat))
      (intBin_natCast.comp (binary_div' (hD.comp (fst enc encRat)) (rat_den.comp (snd enc encRat))))
  exact intBin_le' hlhs (intBin_sum.comp hcleared)

/-- Core polynomial-time certificate checker for `(data, α, ω)` and permutation list `perm`. -/
private def checkCore (d : SMCTData) (α ω : ℚ) (perm : List ℕ) : Bool :=
  let n := d.leftVal.length
  d.wellFormedBool &&
  decide ((0 : ℚ) < ω) &&
  isPermListBool n perm &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      !(decide (d.vAt i (perm.getD i 0) < α * d.vAt i j) &&
        decide (d.wAt j (perm.idxOf j) < α * d.wAt j i)))) &&
  ratSumGeBool
    ((List.range n).map (fun i => d.vAt i (perm.getD i 0)) ++
      (List.range n).map (fun i => d.wAt (perm.getD i 0) i)) ω

private theorem list_sum_range_eq_fin_sum_rat (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private theorem checkCore_eq_true_iff (d : SMCTData) (α ω : ℚ) (perm : List ℕ) :
    checkCore d α ω perm = true ↔
      ∃ (hd : d.IsWellFormed),
        0 < ω ∧
        ∃ (hlen : perm.length = d.leftVal.length)
          (hlt : ∀ y ∈ perm, y < d.leftVal.length)
          (hsurj : ∀ j < d.leftVal.length, j ∈ perm),
          (d.toPreferenceGraph hd).IsAlphaStable (α : ℝ)
            (permOfList perm hlen hlt hsurj).toPEquiv ∧
          (ω : ℝ) ≤ (d.toPreferenceGraph hd).socialWelfare
            (permOfList perm hlen hlt hsurj).toPEquiv := by
  unfold checkCore
  simp only [Bool.and_eq_true, SMCTData.wellFormedBool_eq_true_iff, decide_eq_true_eq,
    isPermListBool_eq_true_iff, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, ratSumGeBool_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨hd, hω⟩, hlen, hlt, hsurj⟩, hstab⟩, hsw⟩
    let G := d.toPreferenceGraph hd
    let σ := permOfList perm hlen hlt hsurj
    refine ⟨hd, hω, hlen, hlt, hsurj, ?_, ?_⟩
    · rw [G.isAlphaStable_iff]
      refine ⟨G.isMatching_iff.mpr fun i j _ =>
        G.isComplete_iff.mp (d.toPreferenceGraph_isComplete hd) i j, fun i j hblk => ?_⟩
      obtain ⟨_, hlv, hrv⟩ := G.isAlphaBlocking_iff.mp hblk
      have hMi : σ.toPEquiv i = some (σ i) := rfl
      have hMj : σ.toPEquiv.symm j = some (σ.symm j) := by
        rw [← PEquiv.eq_some_iff]; change σ.toPEquiv (σ.symm j) = some j
        simp [Equiv.toPEquiv_apply]
      rw [G.leftVal_of_eq_some hMi, d.toPreferenceGraph_v hd, d.toPreferenceGraph_v hd,
        permOfList_apply] at hlv
      rw [G.rightVal_of_eq_some hMj, d.toPreferenceGraph_w hd, d.toPreferenceGraph_w hd,
        permOfList_symm_val] at hrv
      have hlvQ : d.vAt i.val (perm.getD i.val 0) < α * d.vAt i.val j.val := by exact_mod_cast hlv
      have hrvQ : d.wAt j.val (perm.idxOf j.val) < α * d.wAt j.val i.val := by exact_mod_cast hrv
      rcases hstab i.val i.isLt j.val j.isLt with h1 | h2
      · exact h1 hlvQ
      · exact h2 hrvQ
    · rw [G.socialWelfare_eq_sum_left]
      have hsumQ : ω ≤ ∑ i : Fin d.leftVal.length,
          (d.vAt i.val (σ i).val + d.wAt (σ i).val i.val) := by
        rw [List.sum_append, list_sum_range_eq_fin_sum_rat, list_sum_range_eq_fin_sum_rat,
          ← Finset.sum_add_distrib] at hsw
        refine hsw.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [permOfList_apply]
      have hsumR : (ω : ℝ) ≤ ∑ i : Fin d.leftVal.length,
          ((d.vAt i.val (σ i).val : ℝ) + (d.wAt (σ i).val i.val : ℝ)) := by
        exact_mod_cast hsumQ
      refine hsumR.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      change (d.vAt i.val (σ i).val : ℝ) + (d.wAt (σ i).val i.val : ℝ) =
        G.v i (σ i) + G.w (σ i) i
      rfl
  · rintro ⟨hd, hω, hlen, hlt, hsurj, hstab, hsw⟩
    let G := d.toPreferenceGraph hd
    let σ := permOfList perm hlen hlt hsurj
    refine ⟨⟨⟨⟨hd, hω⟩, hlen, hlt, hsurj⟩, ?_⟩, ?_⟩
    · intro i hi j hj
      by_contra hboth
      push Not at hboth
      refine (G.isAlphaStable_iff.mp hstab).2 ⟨i, hi⟩ ⟨j, hj⟩ ?_
      rw [G.isAlphaBlocking_iff]
      refine ⟨G.isComplete_iff.mp (d.toPreferenceGraph_isComplete hd) ⟨i, hi⟩ ⟨j, hj⟩, ?_, ?_⟩
      · have hMi : σ.toPEquiv ⟨i, hi⟩ = some (σ ⟨i, hi⟩) := rfl
        rw [G.leftVal_of_eq_some hMi, d.toPreferenceGraph_v hd, d.toPreferenceGraph_v hd,
          permOfList_apply]
        exact_mod_cast hboth.1
      · have hMj : σ.toPEquiv.symm ⟨j, hj⟩ = some (σ.symm ⟨j, hj⟩) := by
          rw [← PEquiv.eq_some_iff]; change σ.toPEquiv (σ.symm ⟨j, hj⟩) = some ⟨j, hj⟩
          simp [Equiv.toPEquiv_apply]
        rw [G.rightVal_of_eq_some hMj, d.toPreferenceGraph_w hd, d.toPreferenceGraph_w hd,
          permOfList_symm_val]
        exact_mod_cast hboth.2
    · rw [List.sum_append, list_sum_range_eq_fin_sum_rat, list_sum_range_eq_fin_sum_rat,
        ← Finset.sum_add_distrib]
      rw [G.socialWelfare_eq_sum_left] at hsw
      have hsumR : (ω : ℝ) ≤ ∑ i : Fin d.leftVal.length,
          ((d.vAt i.val (perm.getD i.val 0) : ℝ) + (d.wAt (perm.getD i.val 0) i.val : ℝ)) := by
        refine hsw.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        change G.v i (σ i) + G.w (σ i) i = _
        rw [d.toPreferenceGraph_v hd, d.toPreferenceGraph_w hd, permOfList_apply]
      exact_mod_cast hsumR

private theorem computableInPolyTime_checkCore {β : Type} {enc : β ↪ List Bool}
    {fd : β → SMCTData} {fα fω : β → ℚ} {fperm : β → List ℕ}
    (hd : ComputableInPolyTime fd enc encSMCTData)
    (hα : ComputableInPolyTime fα enc encRat)
    (hω : ComputableInPolyTime fω enc encRat)
    (hperm : ComputableInPolyTime fperm enc (encList encUnary)) :
    ComputableInPolyTime (fun b => checkCore (fd b) (fα b) (fω b) (fperm b)) enc encBool := by
  unfold checkCore
  have hn : ComputableInPolyTime (fun b => (fd b).leftVal.length) enc encUnary :=
    (length (enc := encList encRat)).comp (computableInPolyTime_smctData_leftVal.comp hd)
  have hwf : ComputableInPolyTime (fun b => (fd b).wellFormedBool) enc encBool :=
    SMCTData.computableInPolyTime_wellFormedBool.comp hd
  have hωpos : ComputableInPolyTime (fun b => decide ((0 : ℚ) < fω b)) enc encBool :=
    rat_lt' (const 0) hω
  have hisPerm : ComputableInPolyTime (fun b => isPermListBool (fd b).leftVal.length (fperm b))
      enc encBool :=
    computableInPolyTime_isPermListBool.comp (hn.prod hperm)
  have hstab : ComputableInPolyTime
      (fun b => (List.range (fd b).leftVal.length).all fun i =>
        (List.range (fd b).leftVal.length).all fun j =>
          !(decide ((fd b).vAt i ((fperm b).getD i 0) < fα b * (fd b).vAt i j) &&
            decide ((fd b).wAt j ((fperm b).idxOf j) < fα b * (fd b).wAt j i)))
      enc encBool := by
    refine allWithInput (range.comp hn) ?_
    refine allWithInput (range.comp (hn.comp (fst enc encUnary))) ?_
    let encQ := encPair (encPair enc encUnary) encUnary
    have hd' : ComputableInPolyTime (fun q : (β × ℕ) × ℕ => fd q.1.1) encQ encSMCTData :=
      hd.comp (fst (encPair enc encUnary) encUnary).fst'
    have hα' : ComputableInPolyTime (fun q : (β × ℕ) × ℕ => fα q.1.1) encQ encRat :=
      hα.comp (fst (encPair enc encUnary) encUnary).fst'
    have hp' : ComputableInPolyTime (fun q : (β × ℕ) × ℕ => fperm q.1.1) encQ (encList encUnary) :=
      hperm.comp (fst (encPair enc encUnary) encUnary).fst'
    have hi' : ComputableInPolyTime (fun q : (β × ℕ) × ℕ => q.1.2) encQ encUnary :=
      (fst (encPair enc encUnary) encUnary).snd'
    have hj' : ComputableInPolyTime (fun q : (β × ℕ) × ℕ => q.2) encQ encUnary :=
      snd (encPair enc encUnary) encUnary
    have hpi : ComputableInPolyTime (fun q : (β × ℕ) × ℕ => (fperm q.1.1).getD q.1.2 0)
        encQ encUnary :=
      listGetDWithInput hp' hi' 0
    have hidx : ComputableInPolyTime (fun q : (β × ℕ) × ℕ => (fperm q.1.1).idxOf q.2)
        encQ encUnary :=
      idxOfWithInput hp' hj'
    have hl : ComputableInPolyTime
        (fun q : (β × ℕ) × ℕ =>
          decide ((fd q.1.1).vAt q.1.2 ((fperm q.1.1).getD q.1.2 0) <
            fα q.1.1 * (fd q.1.1).vAt q.1.2 q.2))
        encQ encBool :=
      rat_lt' (computableInPolyTime_vAt hd' hi' hpi)
        (rat_mul' hα' (computableInPolyTime_vAt hd' hi' hj'))
    have hr : ComputableInPolyTime
        (fun q : (β × ℕ) × ℕ =>
          decide ((fd q.1.1).wAt q.2 ((fperm q.1.1).idxOf q.2) <
            fα q.1.1 * (fd q.1.1).wAt q.2 q.1.2))
        encQ encBool :=
      rat_lt' (computableInPolyTime_wAt hd' hj' hidx)
        (rat_mul' hα' (computableInPolyTime_wAt hd' hj' hi'))
    exact bool_not.comp (bool_and' hl hr)
  have hterms : ComputableInPolyTime
      (fun b =>
        (List.range (fd b).leftVal.length).map (fun i => (fd b).vAt i ((fperm b).getD i 0)) ++
        (List.range (fd b).leftVal.length).map (fun i => (fd b).wAt ((fperm b).getD i 0) i))
      enc (encList encRat) := by
    have h1 : ComputableInPolyTime
        (fun b => (List.range (fd b).leftVal.length).map
          fun i => (fd b).vAt i ((fperm b).getD i 0))
        enc (encList encRat) := by
      refine mapWithInput (range.comp hn) ?_
      have hd' := hd.comp (fst enc encUnary)
      have hp' := hperm.comp (fst enc encUnary)
      have hi' := snd enc encUnary
      exact computableInPolyTime_vAt hd' hi' (listGetDWithInput hp' hi' 0)
    have h2 : ComputableInPolyTime
        (fun b => (List.range (fd b).leftVal.length).map
          fun i => (fd b).wAt ((fperm b).getD i 0) i)
        enc (encList encRat) := by
      refine mapWithInput (range.comp hn) ?_
      have hd' := hd.comp (fst enc encUnary)
      have hp' := hperm.comp (fst enc encUnary)
      have hi' := snd enc encUnary
      exact computableInPolyTime_wAt hd' (listGetDWithInput hp' hi' 0) hi'
    exact listAppend' h1 h2
  have hsw : ComputableInPolyTime
      (fun b => ratSumGeBool
        ((List.range (fd b).leftVal.length).map (fun i => (fd b).vAt i ((fperm b).getD i 0)) ++
          (List.range (fd b).leftVal.length).map (fun i => (fd b).wAt ((fperm b).getD i 0) i))
        (fω b))
      enc encBool :=
    computableInPolyTime_ratSumGeBool hterms hω
  exact bool_and' (bool_and' (bool_and' (bool_and' hwf hωpos) hisPerm) hstab) hsw

private theorem length_leftVal_le_encSMCTData (d : SMCTData) :
    d.leftVal.length ≤ (encSMCTData d).length := by
  have h1 : d.leftVal.length ≤ (encList (encList encRat) d.leftVal).length := by
    rw [length_encList]
    have hle : ∀ l : List (List ℚ),
        l.length ≤ (l.map fun a => 2 * (encList encRat a).length + 1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact hle _
  have h2 : (encList (encList encRat) d.leftVal).length ≤ (encSMCTData d).length :=
    length_le_encPair_left (encList (encList encRat)) (encList (encList encRat))
      (d.leftVal, d.rightVal)
  omega

private theorem encList_unary_bound {n : ℕ} {perm : List ℕ}
    (hlen : perm.length = n) (hlt : ∀ y ∈ perm, y < n) :
    (encList encUnary perm).length ≤ 2 * n ^ 2 + n := by
  rw [length_encList]
  have hbound : ∀ l : List ℕ, (∀ y ∈ l, y < n) →
      (l.map fun a => 2 * (encUnary a).length + 1).sum ≤ l.length * (2 * n + 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha : a < n := hl a (List.mem_cons_self ..)
      have has := ih fun y hy => hl y (List.mem_cons_of_mem a hy)
      have hlen_a : (encUnary a).length = a := by simp [encUnary_apply]
      simp only [List.map_cons, List.sum_cons, List.length_cons, hlen_a]
      nlinarith
  have h1 := hbound perm hlt
  rw [hlen] at h1
  nlinarith

private theorem exists_permList_of_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ (perm : List ℕ) (hlen : perm.length = n) (hlt : ∀ y ∈ perm, y < n)
      (hsurj : ∀ j < n, j ∈ perm), permOfList perm hlen hlt hsurj = σ := by
  let perm : List ℕ := (List.range n).map fun i => if h : i < n then (σ ⟨i, h⟩).val else 0
  have hlen : perm.length = n := by simp [perm]
  have hlt : ∀ y ∈ perm, y < n := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have hi' : i < n := List.mem_range.mp hi
    simp only [hi', ↓reduceDIte]
    exact (σ ⟨i, hi'⟩).isLt
  have hsurj : ∀ j < n, j ∈ perm := by
    intro j hj
    refine List.mem_map.mpr ⟨(σ.symm ⟨j, hj⟩).val,
      List.mem_range.mpr (σ.symm ⟨j, hj⟩).isLt, ?_⟩
    have hlt' : (σ.symm ⟨j, hj⟩).val < n := (σ.symm ⟨j, hj⟩).isLt
    simp only [hlt', ↓reduceDIte]
    exact congrArg Fin.val (Equiv.apply_symm_apply σ ⟨j, hj⟩)
  refine ⟨perm, hlen, hlt, hsurj, ?_⟩
  ext i
  rw [permOfList_apply, List.getD_eq_getElem _ _ (hlen.symm ▸ i.isLt)]
  dsimp only [perm]
  simp

private def checkNearOne (p : MaxWeightAlphaSMCTInstance × List ℕ) : Bool :=
  let n := p.1.data.leftVal.length
  decide ((((n : ℚ) - 1) / (n : ℚ)) < p.1.alpha) &&
  decide (p.1.alpha < 1) &&
  checkCore p.1.data p.1.alpha p.1.omega p.2

private def checkGeneral (p : MaxWeightAlphaSMCTInstance × List ℕ) : Bool :=
  decide ((0 : ℚ) < p.1.alpha) &&
  decide (p.1.alpha ≤ 1) &&
  checkCore p.1.data p.1.alpha p.1.omega p.2

private def checkSchedule (α : ℕ → ℚ) (p : MaxWeightSMCTScheduleInstance × List ℕ) : Bool :=
  checkCore p.1.data (α p.1.data.leftVal.length) p.1.omega p.2

end MaxWeightAlphaSMCTNP

/-- `Max-Weight-α-SMCT` in the near-one regime belongs to `NP` (`main.tex:586`). -/
theorem maxWeightAlphaSMCTNearOne_mem_NP :
    MaxWeightAlphaSMCTNearOne ∈ NP encMaxWeightAlphaSMCTInstance := by
  have hcomp : ComputableInPolyTime MaxWeightAlphaSMCTNP.checkNearOne
      (encPair encMaxWeightAlphaSMCTInstance (encList encUnary)) encBool := by
    unfold MaxWeightAlphaSMCTNP.checkNearOne
    have hdata := MaxWeightAlphaSMCTNP.computableInPolyTime_inst_data.comp
      (fst encMaxWeightAlphaSMCTInstance (encList encUnary))
    have hα := MaxWeightAlphaSMCTNP.computableInPolyTime_inst_alpha.comp
      (fst encMaxWeightAlphaSMCTInstance (encList encUnary))
    have hω := MaxWeightAlphaSMCTNP.computableInPolyTime_inst_omega.comp
      (fst encMaxWeightAlphaSMCTInstance (encList encUnary))
    have hperm := snd encMaxWeightAlphaSMCTInstance (encList encUnary)
    have hn : ComputableInPolyTime
        (fun p : MaxWeightAlphaSMCTInstance × List ℕ => p.1.data.leftVal.length)
        (encPair encMaxWeightAlphaSMCTInstance (encList encUnary)) encUnary :=
      (length (enc := encList encRat)).comp (computableInPolyTime_smctData_leftVal.comp hdata)
    have hnQ : ComputableInPolyTime
        (fun p : MaxWeightAlphaSMCTInstance × List ℕ => (p.1.data.leftVal.length : ℚ))
        (encPair encMaxWeightAlphaSMCTInstance (encList encUnary)) encRat :=
      rat_natCast.comp (unary_to_binary.comp hn)
    have hlo := rat_lt' (rat_div' (rat_sub' hnQ (const 1)) hnQ) hα
    have hhi := rat_lt' hα (const 1)
    exact bool_and' (bool_and' hlo hhi)
      (MaxWeightAlphaSMCTNP.computableInPolyTime_checkCore hdata hα hω hperm)
  have hiff : ∀ x, x ∈ MaxWeightAlphaSMCTNearOne ↔
      ∃ perm : List ℕ, MaxWeightAlphaSMCTNP.checkNearOne (x, perm) = true := by
    intro x
    rw [mem_MaxWeightAlphaSMCTNearOne_iff]
    constructor
    · rintro ⟨hd, hlo, hhi, hω, M, hstab, hsw⟩
      have hα_pos : (0 : ℝ) < (x.alpha : ℝ) := by
        have hn : (1 : ℚ) ≤ (x.data.leftVal.length : ℚ) := by
          exact_mod_cast (SMCTData.isWellFormed_iff.mp hd).1
        have hnonneg : (0 : ℚ) ≤ ((x.data.leftVal.length : ℚ) - 1) / (x.data.leftVal.length : ℚ) :=
          div_nonneg (by linarith) (by linarith)
        exact_mod_cast lt_of_le_of_lt hnonneg hlo
      have hperf := hstab.isPerfect_of_isComplete rfl
        (x.data.toPreferenceGraph_isComplete hd) hα_pos
      obtain ⟨σ, rfl⟩ := exists_perm_of_isPerfect hperf
      obtain ⟨perm, hlen, hlt, hsurj, hperm_eq⟩ := MaxWeightAlphaSMCTNP.exists_permList_of_perm σ
      refine ⟨perm, ?_⟩
      unfold MaxWeightAlphaSMCTNP.checkNearOne
      simp only [Bool.and_eq_true, decide_eq_true_eq, MaxWeightAlphaSMCTNP.checkCore_eq_true_iff]
      refine ⟨⟨hlo, hhi⟩, hd, hω, hlen, hlt, hsurj, ?_, ?_⟩
      · rwa [hperm_eq]
      · rwa [hperm_eq]
    · rintro ⟨perm, hcheck⟩
      unfold MaxWeightAlphaSMCTNP.checkNearOne at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq,
        MaxWeightAlphaSMCTNP.checkCore_eq_true_iff] at hcheck
      obtain ⟨⟨hlo, hhi⟩, hd, hω, hlen, hlt, hsurj, hstab, hsw⟩ := hcheck
      exact ⟨hd, hlo, hhi, hω, (permOfList perm hlen hlt hsurj).toPEquiv, hstab, hsw⟩
  rw [show MaxWeightAlphaSMCTNearOne =
      {x | ∃ perm : List ℕ, MaxWeightAlphaSMCTNP.checkNearOne (x, perm) = true} from Set.ext hiff]
  refine mem_NP_of_witness (Decoder.list Decoder.unary) hcomp (fun _ _ => Iff.rfl)
    (p := 2 * Polynomial.X ^ 2 + Polynomial.X) fun x perm hcheck => ?_
  refine ⟨perm, hcheck, ?_⟩
  unfold MaxWeightAlphaSMCTNP.checkNearOne at hcheck
  simp only [Bool.and_eq_true, MaxWeightAlphaSMCTNP.checkCore_eq_true_iff] at hcheck
  obtain ⟨_, _, _, hlen, hlt, _, _, _⟩ := hcheck
  have h1 := MaxWeightAlphaSMCTNP.encList_unary_bound hlen hlt
  have h2 : x.data.leftVal.length ≤ (encMaxWeightAlphaSMCTInstance x).length := by
    have ha := MaxWeightAlphaSMCTNP.length_leftVal_le_encSMCTData x.data
    have hb := length_le_encPair_left encSMCTData (encPair encRat encRat)
      (x.data, (x.alpha, x.omega))
    exact ha.trans hb
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_X]
  nlinarith

/-- General `Max-Weight-α-SMCT` ($\alpha \in (0, 1]$) belongs to `NP` (`main.tex:586`). -/
theorem maxWeightAlphaSMCT_mem_NP :
    MaxWeightAlphaSMCT ∈ NP encMaxWeightAlphaSMCTInstance := by
  have hcomp : ComputableInPolyTime MaxWeightAlphaSMCTNP.checkGeneral
      (encPair encMaxWeightAlphaSMCTInstance (encList encUnary)) encBool := by
    unfold MaxWeightAlphaSMCTNP.checkGeneral
    have hdata := MaxWeightAlphaSMCTNP.computableInPolyTime_inst_data.comp
      (fst encMaxWeightAlphaSMCTInstance (encList encUnary))
    have hα := MaxWeightAlphaSMCTNP.computableInPolyTime_inst_alpha.comp
      (fst encMaxWeightAlphaSMCTInstance (encList encUnary))
    have hω := MaxWeightAlphaSMCTNP.computableInPolyTime_inst_omega.comp
      (fst encMaxWeightAlphaSMCTInstance (encList encUnary))
    have hperm := snd encMaxWeightAlphaSMCTInstance (encList encUnary)
    exact bool_and' (bool_and' (rat_lt' (const 0) hα) (rat_le' hα (const 1)))
      (MaxWeightAlphaSMCTNP.computableInPolyTime_checkCore hdata hα hω hperm)
  have hiff : ∀ x, x ∈ MaxWeightAlphaSMCT ↔
      ∃ perm : List ℕ, MaxWeightAlphaSMCTNP.checkGeneral (x, perm) = true := by
    intro x
    rw [mem_MaxWeightAlphaSMCT_iff]
    constructor
    · rintro ⟨hd, hα0, hα1, hω, M, hstab, hsw⟩
      have hα_pos : (0 : ℝ) < (x.alpha : ℝ) := by exact_mod_cast hα0
      have hperf := hstab.isPerfect_of_isComplete rfl
        (x.data.toPreferenceGraph_isComplete hd) hα_pos
      obtain ⟨σ, rfl⟩ := exists_perm_of_isPerfect hperf
      obtain ⟨perm, hlen, hlt, hsurj, hperm_eq⟩ := MaxWeightAlphaSMCTNP.exists_permList_of_perm σ
      refine ⟨perm, ?_⟩
      unfold MaxWeightAlphaSMCTNP.checkGeneral
      simp only [Bool.and_eq_true, decide_eq_true_eq, MaxWeightAlphaSMCTNP.checkCore_eq_true_iff]
      refine ⟨⟨hα0, hα1⟩, hd, hω, hlen, hlt, hsurj, ?_, ?_⟩
      · rwa [hperm_eq]
      · rwa [hperm_eq]
    · rintro ⟨perm, hcheck⟩
      unfold MaxWeightAlphaSMCTNP.checkGeneral at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq,
        MaxWeightAlphaSMCTNP.checkCore_eq_true_iff] at hcheck
      obtain ⟨⟨hα0, hα1⟩, hd, hω, hlen, hlt, hsurj, hstab, hsw⟩ := hcheck
      exact ⟨hd, hα0, hα1, hω, (permOfList perm hlen hlt hsurj).toPEquiv, hstab, hsw⟩
  rw [show MaxWeightAlphaSMCT =
      {x | ∃ perm : List ℕ, MaxWeightAlphaSMCTNP.checkGeneral (x, perm) = true} from Set.ext hiff]
  refine mem_NP_of_witness (Decoder.list Decoder.unary) hcomp (fun _ _ => Iff.rfl)
    (p := 2 * Polynomial.X ^ 2 + Polynomial.X) fun x perm hcheck => ?_
  refine ⟨perm, hcheck, ?_⟩
  unfold MaxWeightAlphaSMCTNP.checkGeneral at hcheck
  simp only [Bool.and_eq_true, MaxWeightAlphaSMCTNP.checkCore_eq_true_iff] at hcheck
  obtain ⟨_, _, _, hlen, hlt, _, _, _⟩ := hcheck
  have h1 := MaxWeightAlphaSMCTNP.encList_unary_bound hlen hlt
  have h2 : x.data.leftVal.length ≤ (encMaxWeightAlphaSMCTInstance x).length := by
    have ha := MaxWeightAlphaSMCTNP.length_leftVal_le_encSMCTData x.data
    have hb := length_le_encPair_left encSMCTData (encPair encRat encRat)
      (x.data, (x.alpha, x.omega))
    exact ha.trans hb
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_X]
  nlinarith

/-- Schedule-parameterized `Max-Weight-α-SMCT` belongs to `NP` for any polynomial-time computable
positive schedule $\alpha : \mathbb{N} \to \mathbb{Q}$ (`main.tex:586`). -/
theorem maxWeightAlphaSMCTSchedule_mem_NP {α : ℕ → ℚ}
    (hα_comp : ComputableInPolyTime α encUnary encRat)
    (hα_pos : ∀ n : ℕ, 1 ≤ n → 0 < α n) :
    MaxWeightAlphaSMCTSchedule α ∈ NP encMaxWeightSMCTScheduleInstance := by
  have hcomp : ComputableInPolyTime (MaxWeightAlphaSMCTNP.checkSchedule α)
      (encPair encMaxWeightSMCTScheduleInstance (encList encUnary)) encBool := by
    unfold MaxWeightAlphaSMCTNP.checkSchedule
    have hdata := MaxWeightAlphaSMCTNP.computableInPolyTime_sched_data.comp
      (fst encMaxWeightSMCTScheduleInstance (encList encUnary))
    have hω := MaxWeightAlphaSMCTNP.computableInPolyTime_sched_omega.comp
      (fst encMaxWeightSMCTScheduleInstance (encList encUnary))
    have hperm := snd encMaxWeightSMCTScheduleInstance (encList encUnary)
    have hn : ComputableInPolyTime
        (fun p : MaxWeightSMCTScheduleInstance × List ℕ => p.1.data.leftVal.length)
        (encPair encMaxWeightSMCTScheduleInstance (encList encUnary)) encUnary :=
      (length (enc := encList encRat)).comp (computableInPolyTime_smctData_leftVal.comp hdata)
    exact MaxWeightAlphaSMCTNP.computableInPolyTime_checkCore hdata (hα_comp.comp hn) hω hperm
  have hiff : ∀ x, x ∈ MaxWeightAlphaSMCTSchedule α ↔
      ∃ perm : List ℕ, MaxWeightAlphaSMCTNP.checkSchedule α (x, perm) = true := by
    intro x
    rw [mem_MaxWeightAlphaSMCTSchedule_iff]
    constructor
    · rintro ⟨hd, hω, M, hstab, hsw⟩
      have hpos : (0 : ℝ) < (α x.data.leftVal.length : ℝ) := by
        exact_mod_cast hα_pos x.data.leftVal.length (SMCTData.isWellFormed_iff.mp hd).1
      have hperf := hstab.isPerfect_of_isComplete rfl (x.data.toPreferenceGraph_isComplete hd) hpos
      obtain ⟨σ, rfl⟩ := exists_perm_of_isPerfect hperf
      obtain ⟨perm, hlen, hlt, hsurj, hperm_eq⟩ := MaxWeightAlphaSMCTNP.exists_permList_of_perm σ
      refine ⟨perm, ?_⟩
      unfold MaxWeightAlphaSMCTNP.checkSchedule
      rw [MaxWeightAlphaSMCTNP.checkCore_eq_true_iff]
      refine ⟨hd, hω, hlen, hlt, hsurj, ?_, ?_⟩
      · rwa [hperm_eq]
      · rwa [hperm_eq]
    · rintro ⟨perm, hcheck⟩
      unfold MaxWeightAlphaSMCTNP.checkSchedule at hcheck
      obtain ⟨hd, hω, hlen, hlt, hsurj, hstab, hsw⟩ :=
        (MaxWeightAlphaSMCTNP.checkCore_eq_true_iff ..).mp hcheck
      exact ⟨hd, hω, (permOfList perm hlen hlt hsurj).toPEquiv, hstab, hsw⟩
  rw [show MaxWeightAlphaSMCTSchedule α =
      {x | ∃ perm : List ℕ, MaxWeightAlphaSMCTNP.checkSchedule α (x, perm) = true} from
    Set.ext hiff]
  refine mem_NP_of_witness (Decoder.list Decoder.unary) hcomp (fun _ _ => Iff.rfl)
    (p := 2 * Polynomial.X ^ 2 + Polynomial.X) fun x perm hcheck => ?_
  refine ⟨perm, hcheck, ?_⟩
  unfold MaxWeightAlphaSMCTNP.checkSchedule at hcheck
  obtain ⟨_, _, hlen, hlt, _, _, _⟩ := (MaxWeightAlphaSMCTNP.checkCore_eq_true_iff ..).mp hcheck
  have h1 := MaxWeightAlphaSMCTNP.encList_unary_bound hlen hlt
  have h2 : x.data.leftVal.length ≤ (encMaxWeightSMCTScheduleInstance x).length := by
    have ha := MaxWeightAlphaSMCTNP.length_leftVal_le_encSMCTData x.data
    have hb := length_le_encPair_left encSMCTData encRat (x.data, x.omega)
    exact ha.trans hb
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_X]
  nlinarith

end Papers.arxiv_2607_17949
