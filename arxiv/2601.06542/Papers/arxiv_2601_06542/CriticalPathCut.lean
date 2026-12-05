module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.LBBDModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 5.2 Critical-Path Benders Optimality Cut (`arXiv:2601.06542v2`)

Lean 4 formalization, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), of the critical-path Logic-Based Benders Decomposition (LBBD) optimality cut in
Section 5.2 of `arXiv:2601.06542v2` (`main_arxiv.tex`,
lines 866–911, `\eqref{eq:optimality_cuts}` and Proposition 2):

1. **Critical-path anchor (`criticalAnchor`, $\varphi$) and cut (`criticalPathOptCut`)**:
   `criticalAnchor`, `SatisfiesCriticalPathOptCut`, exactness `criticalPathOptCut_self`,
   logic-cut bridges `isLogicOptCut_of_satisfiesCriticalPathOptCut` and
   `isLogicOptCut_oneIndexed_of_satisfiesCriticalPathOptCut`, and dominance over Big-$M$
   `lbbdOptCut_le_criticalPathOptCut`.
2. **Artigues resource-flow DAG & Proposition 2 refutation (`refuted_prop_criticalPathOptCut`)**:
   Defines the Artigues (2003) resource-flow DAG (`RFEdge`, `RFChain`, `IsTightRFChain`) and
   disproves Proposition 2 (`\eqref{eq:optimality_cuts}`) on a concrete `Fin 5` / `Fin 2` instance
   satisfying all standing assumptions (`refuted_prop_criticalPathOptCut`), together with
   `erratum_criticalPathOptCut_indexing` for the 0/1-indexing mismatch at `main_arxiv.tex:875,881`.
3. **All-energy fallback & finite convergence**:
   Unconditional validity of the conservative all-energy fallback (`main_arxiv.tex:885`)
   `isBendersCut_criticalPathOptCut_rcpsp_allEnergy`, conditional convergence theorem
   `rcpsp_lbbd_alpha_lt_one_criticalPath_finite_optimal`, strict-tightening witness
   `exists_criticalPathOptCut_witness`, and joint-hypothesis convergence witness
   `exists_rcpsp_lbbd_criticalPath_convergence_witness`.
-/

public section

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary IsBendersCut)

/-! ### 1. Critical-path anchor function φ -/

section CriticalAnchor

variable {J : Type*}

/-- Critical-path anchor completion time `φ(j_k, t_k)` (`main_arxiv.tex:875`): largest
completion time `s (π.get l) + p (π.get l)` over earlier critical tasks `l.1 < k.1` satisfying
`s (π.get l) + p (π.get l) ≤ s (π.get k)`, defaulting to `0` when empty. -/
def criticalAnchor (π : List J) (s p : J → ℕ) (k : Fin π.length) : ℕ :=
  (Finset.univ.filter fun l : Fin π.length ↦
      l.1 < k.1 ∧ s (π.get l) + p (π.get l) ≤ s (π.get k)).sup
    fun l ↦ s (π.get l) + p (π.get l)

lemma criticalAnchor_def (π : List J) (s p : J → ℕ) (k : Fin π.length) :
    criticalAnchor π s p k =
      (Finset.univ.filter fun l : Fin π.length ↦
          l.1 < k.1 ∧ s (π.get l) + p (π.get l) ≤ s (π.get k)).sup
        fun l ↦ s (π.get l) + p (π.get l) := by rfl

@[simp, grind =]
lemma criticalAnchor_apply (π : List J) (s p : J → ℕ) (k : Fin π.length) :
    criticalAnchor π s p k =
      (Finset.univ.filter fun l : Fin π.length ↦
          l.1 < k.1 ∧ s (π.get l) + p (π.get l) ≤ s (π.get k)).sup
        fun l ↦ s (π.get l) + p (π.get l) := by rfl

/-- At index `k.1 = 0`, no earlier critical task exists, so `criticalAnchor π s p k = 0`. -/
theorem criticalAnchor_zero (π : List J) (s p : J → ℕ) {k : Fin π.length} (hk : k.1 = 0) :
    criticalAnchor π s p k = 0 := by
  rw [criticalAnchor_def, Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ by omega, Finset.sup_empty,
    Nat.bot_eq_zero]

/-- By construction, `criticalAnchor π s p k ≤ s (π.get k)`. -/
theorem criticalAnchor_le_start (π : List J) (s p : J → ℕ) (k : Fin π.length) :
    criticalAnchor π s p k ≤ s (π.get k) :=
  criticalAnchor_def _ _ _ _ ▸ Finset.sup_le fun _ hl ↦ (Finset.mem_filter.mp hl).2.2

/-- Either `criticalAnchor π s p k = 0` or some earlier task `l.1 < k.1` attains it. -/
theorem criticalAnchor_eq_zero_or_exists (π : List J) (s p : J → ℕ) (k : Fin π.length) :
    criticalAnchor π s p k = 0 ∨
      ∃ l : Fin π.length, l.1 < k.1 ∧ s (π.get l) + p (π.get l) = criticalAnchor π s p k := by
  rw [criticalAnchor_def]
  set S := Finset.univ.filter fun l : Fin π.length ↦
    l.1 < k.1 ∧ s (π.get l) + p (π.get l) ≤ s (π.get k)
  rcases S.eq_empty_or_nonempty with hEmp | hNe
  · exact Or.inl (by rw [hEmp, Finset.sup_empty, Nat.bot_eq_zero])
  · obtain ⟨l, hlMem, hlEq⟩ := Finset.exists_mem_eq_sup S hNe (fun l ↦ s (π.get l) + p (π.get l))
    exact Or.inr ⟨l, (Finset.mem_filter.mp hlMem).2.1, hlEq.symm⟩

/-- Every earlier critical task `l.1 < k.1` completing by `s (π.get k)` bounds
`criticalAnchor π s p k` from below. -/
theorem le_criticalAnchor_of_lt {π : List J} {s p : J → ℕ} {l k : Fin π.length}
    (hlk : l.1 < k.1) (hle : s (π.get l) + p (π.get l) ≤ s (π.get k)) :
    s (π.get l) + p (π.get l) ≤ criticalAnchor π s p k :=
  criticalAnchor_def _ _ _ _ ▸ Finset.le_sup (f := fun l ↦ s (π.get l) + p (π.get l))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlk, hle⟩)

end CriticalAnchor

/-! ### 2. Critical-path optimality cut (`\eqref{eq:optimality_cuts}`) -/

section CriticalPathCutDef

variable {J : Type*}

/-- Critical-path Benders optimality cut functional (`\eqref{eq:optimality_cuts}`,
`main_arxiv.tex:881`). -/
def criticalPathOptCut (π : List J) (s p : J → ℕ) (cmaxSub : ℝ) (x : J → ℕ → ℝ) : ℝ :=
  cmaxSub - ∑ k : Fin π.length,
    (cmaxSub - (criticalAnchor π s p k : ℝ)) * (1 - x (π.get k) (s (π.get k) + 1))

lemma criticalPathOptCut_def (π : List J) (s p : J → ℕ) (cmaxSub : ℝ) (x : J → ℕ → ℝ) :
    criticalPathOptCut π s p cmaxSub x = cmaxSub - ∑ k : Fin π.length,
      (cmaxSub - (criticalAnchor π s p k : ℝ)) * (1 - x (π.get k) (s (π.get k) + 1)) := by rfl

@[simp, grind =]
lemma criticalPathOptCut_apply (π : List J) (s p : J → ℕ) (cmaxSub : ℝ) (x : J → ℕ → ℝ) :
    criticalPathOptCut π s p cmaxSub x = cmaxSub - ∑ k : Fin π.length,
      (cmaxSub - (criticalAnchor π s p k : ℝ)) * (1 - x (π.get k) (s (π.get k) + 1)) := by rfl

/-- Epigraph predicate `criticalPathOptCut π s p cmaxSub x ≤ q` for
`\eqref{eq:optimality_cuts}`. -/
def SatisfiesCriticalPathOptCut (π : List J) (s p : J → ℕ) (cmaxSub : ℝ)
    (x : J → ℕ → ℝ) (q : ℝ) : Prop :=
  criticalPathOptCut π s p cmaxSub x ≤ q

lemma satisfiesCriticalPathOptCut_def (π : List J) (s p : J → ℕ) (cmaxSub : ℝ)
    (x : J → ℕ → ℝ) (q : ℝ) :
    SatisfiesCriticalPathOptCut π s p cmaxSub x q = (criticalPathOptCut π s p cmaxSub x ≤ q) := by
  rfl

@[simp, grind =]
lemma satisfiesCriticalPathOptCut_iff {π : List J} {s p : J → ℕ} {cmaxSub : ℝ}
    {x : J → ℕ → ℝ} {q : ℝ} :
    SatisfiesCriticalPathOptCut π s p cmaxSub x q ↔ criticalPathOptCut π s p cmaxSub x ≤ q := by
  rfl

/-- Whenever `x` places every `j ∈ π` at `s j + 1`, `criticalPathOptCut π s p cmaxSub x` equals
`cmaxSub`. -/
theorem criticalPathOptCut_eq_of_agree {π : List J} {s p : J → ℕ} {cmaxSub : ℝ}
    {x : J → ℕ → ℝ} (hAgree : ∀ j ∈ π, x j (s j + 1) = 1) :
    criticalPathOptCut π s p cmaxSub x = cmaxSub := by
  rw [criticalPathOptCut_apply, Finset.sum_eq_zero fun k _ ↦ by
    rw [hAgree (π.get k) (List.get_mem π k), sub_self, mul_zero], sub_zero]

/-- Exactness at the reference schedule (`main_arxiv.tex:891`): at
`oneHotOfStart (fun j ↦ s j + 1)`, `criticalPathOptCut` equals `cmaxSub`, cutting off every
`(x, q)` with `q < cmaxSub`. -/
theorem criticalPathOptCut_self (π : List J) (s p : J → ℕ) (cmaxSub : ℝ) :
    criticalPathOptCut π s p cmaxSub (oneHotOfStart fun j ↦ s j + 1) = cmaxSub :=
  criticalPathOptCut_eq_of_agree fun j _ ↦ oneHotOfStart_self (fun j ↦ s j + 1) j

/- Private helper: `criticalPathOptCut π s p cmaxSub` is a valid `Optimization.IsBendersCut`
whenever the Case-1 criticality hypothesis `hCrit` holds (not valid for critical-path subsets
in general; see `refuted_prop_criticalPathOptCut`). -/
private theorem isBendersCut_criticalPathOptCut {h : ℕ} {P : Set (J → ℕ → ℝ)}
    {v : (J → ℕ → ℝ) → ℝ} {π : List J} {s p : J → ℕ} {cmaxSub : ℝ}
    (hP : P ⊆ {x | IsOneHotAssignment h x}) (hsMem : ∀ j ∈ π, s j + 1 ∈ Finset.Icc 1 h)
    (hsLe : ∀ j ∈ π, (s j : ℝ) ≤ cmaxSub) (hVNonneg : ∀ x ∈ P, 0 ≤ v x)
    (hCrit : ∀ x ∈ P, (∀ j ∈ π, x j (s j + 1) = 1) → cmaxSub ≤ v x)
    (hComp : ∀ x ∈ P, ∀ j ∈ π, x j (s j + 1) = 1 → ((s j + p j : ℕ) : ℝ) ≤ v x) :
    IsBendersCut P v (criticalPathOptCut π s p cmaxSub) := by
  classical
  rw [Optimization.isBendersCut_iff]; intro x hxP
  have hxOneHot : IsOneHotAssignment h x := hP hxP
  let S := Finset.univ.filter fun k : Fin π.length ↦ x (π.get k) (s (π.get k) + 1) ≠ 1
  by_cases hS : S.Nonempty
  · let kStar : Fin π.length := S.min' hS
    have hxBin : ∀ k : Fin π.length, IsBinary (x (π.get k) (s (π.get k) + 1)) := fun k ↦
      hxOneHot.1 (π.get k) (s (π.get k) + 1) (hsMem (π.get k) (List.get_mem π k))
    have hkStarZero : x (π.get kStar) (s (π.get kStar) + 1) = 0 :=
      (hxBin kStar).eq_zero_of_ne_one (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hSingle : cmaxSub - (criticalAnchor π s p kStar : ℝ) ≤
        ∑ k : Fin π.length,
          (cmaxSub - (criticalAnchor π s p k : ℝ)) * (1 - x (π.get k) (s (π.get k) + 1)) := by
      have hle := Finset.single_le_sum (fun k _ ↦ mul_nonneg (sub_nonneg.mpr
        ((Nat.cast_le.mpr (criticalAnchor_le_start π s p k)).trans
          (hsLe (π.get k) (List.get_mem π k))))
        (sub_nonneg.mpr (hxBin k).le_one)) (Finset.mem_univ kStar)
      rwa [hkStarZero, sub_zero, mul_one] at hle
    have hCutLeAnchor : criticalPathOptCut π s p cmaxSub x ≤ (criticalAnchor π s p kStar : ℝ) := by
      rw [criticalPathOptCut_apply]; linarith
    have hAnchorLeV : (criticalAnchor π s p kStar : ℝ) ≤ v x := by
      rcases criticalAnchor_eq_zero_or_exists π s p kStar with h0 | ⟨l, hlLt, hlEq⟩
      · rw [h0, Nat.cast_zero]; exact hVNonneg x hxP
      · have hlOne : x (π.get l) (s (π.get l) + 1) = 1 := by
          by_contra hne
          exact Nat.not_lt_of_ge (Fin.le_iff_val_le_val.mp
            (S.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩))) hlLt
        have hCompL := hComp x hxP (π.get l) (List.get_mem π l) hlOne; rwa [hlEq] at hCompL
    exact hCutLeAnchor.trans hAnchorLeV
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hAgree : ∀ j ∈ π, x j (s j + 1) = 1 := fun j hj ↦ by
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hj; by_contra hne
      exact Finset.notMem_empty k (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
    rw [criticalPathOptCut_eq_of_agree hAgree]; exact hCrit x hxP hAgree

/-- Direct bridge to `Optimization.IsLogicOptCut` for 0-indexed reference starts `s`. -/
theorem isLogicOptCut_of_satisfiesCriticalPathOptCut {π : List J} {s p : J → ℕ} {cmaxSub : ℝ}
    {s' : J → ℕ} {q : ℝ}
    (hCut : SatisfiesCriticalPathOptCut π s p cmaxSub (oneHotOfStart s') q) :
    Optimization.IsLogicOptCut (fun j ↦ s j + 1) cmaxSub s' q := by
  rw [Optimization.isLogicOptCut_iff]; rintro rfl
  rwa [satisfiesCriticalPathOptCut_iff, criticalPathOptCut_self] at hCut

/-- Bridge to `Optimization.IsLogicOptCut` for 1-indexed start maps `s₁` satisfying
`∀ j ∈ π, 1 ≤ s₁ j`. -/
theorem isLogicOptCut_oneIndexed_of_satisfiesCriticalPathOptCut {π : List J} {s₁ p : J → ℕ}
    {cmaxSub : ℝ} {s' : J → ℕ} {q : ℝ} (hs₁ : ∀ j ∈ π, 1 ≤ s₁ j)
    (hCut : SatisfiesCriticalPathOptCut π (fun j ↦ s₁ j - 1) p cmaxSub (oneHotOfStart s') q) :
    Optimization.IsLogicOptCut s₁ cmaxSub s' q := by
  rw [Optimization.isLogicOptCut_iff]; intro hEq; rw [hEq, satisfiesCriticalPathOptCut_iff] at hCut
  rwa [criticalPathOptCut_eq_of_agree fun j hj ↦ by
    rw [show (s₁ j - 1) + 1 = s₁ j by have := hs₁ j hj; omega, oneHotOfStart_self]] at hCut

/-- **Cut dominance over Big-$M$ (`lbbdOptCut`)**: whenever `π.Nodup`, every `s j + 1` lies in
`Finset.Icc 1 h`, `∀ j ∈ π, (s j : ℝ) ≤ cmaxSub`, `0 ≤ M`, `cmaxSub ≤ M`, and
`IsOneHotAssignment h x`, the critical-path optimality cut dominates the Big-$M$ cut pointwise. -/
theorem lbbdOptCut_le_criticalPathOptCut [Fintype J] {h : ℕ} {π : List J} (hNodup : π.Nodup)
    {s p : J → ℕ} {cmaxSub M : ℝ} {x : J → ℕ → ℝ}
    (hsMem : ∀ j : J, s j + 1 ∈ Finset.Icc 1 h) (hsLe : ∀ j ∈ π, (s j : ℝ) ≤ cmaxSub)
    (hcLeM : cmaxSub ≤ M) (hMNonneg : 0 ≤ M) (hx : IsOneHotAssignment h x) :
    lbbdOptCut h (oneHotOfStart fun j ↦ s j + 1) cmaxSub M x ≤
      criticalPathOptCut π s p cmaxSub x := by
  classical
  have hInner : ∑ j : J, ∑ i ∈ Finset.Icc 1 h, oneHotOfStart (fun j ↦ s j + 1) j i * x j i =
      ∑ j : J, x j (s j + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (s j + 1)]
    · rw [oneHotOfStart_self, one_mul]
    · intro i _ hne; rw [oneHotOfStart_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
    · intro hnot; exact absurd (hsMem j) hnot
  have hBigMEq : lbbdOptCut h (oneHotOfStart fun j ↦ s j + 1) cmaxSub M x =
      cmaxSub - ∑ j : J, M * (1 - x j (s j + 1)) := by
    rw [lbbdOptCut_apply, hInner, show (Fintype.card J : ℝ) = ∑ _j : J, (1 : ℝ) by simp,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hBigMEq, criticalPathOptCut_apply]
  suffices hSum :
      ∑ k : Fin π.length,
          (cmaxSub - (criticalAnchor π s p k : ℝ)) * (1 - x (π.get k) (s (π.get k) + 1)) ≤
        ∑ j : J, M * (1 - x j (s j + 1)) by linarith
  have hStep1 :
      ∑ k : Fin π.length,
          (cmaxSub - (criticalAnchor π s p k : ℝ)) * (1 - x (π.get k) (s (π.get k) + 1)) ≤
        ∑ k : Fin π.length, M * (1 - x (π.get k) (s (π.get k) + 1)) := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr (hx.1 (π.get k) (s (π.get k) + 1) (hsMem (π.get k))).le_one)
    have : (0 : ℝ) ≤ (criticalAnchor π s p k : ℝ) := Nat.cast_nonneg _
    have : (criticalAnchor π s p k : ℝ) ≤ (s (π.get k) : ℝ) :=
      Nat.cast_le.mpr (criticalAnchor_le_start π s p k)
    have : (s (π.get k) : ℝ) ≤ cmaxSub := hsLe (π.get k) (List.get_mem π k); linarith
  have hImg : ∑ k : Fin π.length, M * (1 - x (π.get k) (s (π.get k) + 1)) =
      ∑ j ∈ Finset.univ.image π.get, M * (1 - x j (s j + 1)) :=
    (Finset.sum_image (f := fun j ↦ M * (1 - x j (s j + 1)))
      fun k₁ _ k₂ _ heq ↦ (List.Nodup.get_inj_iff hNodup).mp heq).symm
  exact hStep1.trans (hImg ▸ Finset.sum_le_univ_sum_of_nonneg
    fun j ↦ mul_nonneg hMNonneg (sub_nonneg.mpr (hx.1 j (s j + 1) (hsMem j)).le_one))

end CriticalPathCutDef

/-! ### 3. RCPSP-TOU instantiation and α < 1 finite convergence -/

section RCPSPInstantiation

variable {Task Res : Type*} [Fintype Task]

private lemma lbbdSubRecourse_eq (I : RCPSPTOUInstance Task Res)
    {x : {j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ}
    {s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ} (hs₁ : s₁ ∈ lbbdSubFeasStartSet I)
    (hx : ∀ e : {j : Task // j ∈ energyTasksFinset I}, ∀ i ∈ Finset.Icc 1 I.horizon,
      x e i = oneHotOfStart s₁ e i) :
    ((by
      classical
      exact fun y ↦
        if hy : ∃ s₂ ∈ lbbdSubFeasStartSet I,
            ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, y e i = oneHotOfStart s₂ e i then
          (lbbdSubOptCmax I hy.choose : ℝ)
        else 0 : ({j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ) → ℝ) x) =
      (lbbdSubOptCmax I s₁ : ℝ) := by
  classical
  have hex : ∃ s₂ ∈ lbbdSubFeasStartSet I,
      ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₂ e i := ⟨s₁, hs₁, hx⟩
  have hs_eq : hex.choose = s₁ := funext fun e ↦ by
    have h1 : oneHotOfStart hex.choose e (s₁ e) = 1 := by
      rw [← hex.choose_spec.2 e (s₁ e) (hs₁.1.1 e), hx e (s₁ e) (hs₁.1.1 e), oneHotOfStart_self]
    rw [oneHotOfStart_apply] at h1; split_ifs at h1 with h <;> [exact h.symm; norm_num at h1]
  split_ifs; rw [← hs_eq]

private lemma completion_le_lbbdSubOptCmax {I : RCPSPTOUInstance Task Res}
    {s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ} (hs₁ : s₁ ∈ lbbdSubFeasStartSet I)
    (e : {j : Task // j ∈ energyTasksFinset I}) :
    (s₁ e - 1) + I.procTime e.1 ≤ lbbdSubOptCmax I s₁ := by
  obtain ⟨σ, hsub, hmk⟩ := exists_subproblem_makespan_eq_optCmax hs₁.2
  rw [← lbbdSubOptCmax_def] at hmk
  have hfix := hsub.2.2.2 e.1 e.2 (s₁ e) (hs₁.1.1 e)
    (by rw [masterLiftOneHot_apply I s₁ e.2 (s₁ e)]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  have hs₁_ge : 1 ≤ s₁ e := (Finset.mem_Icc.mp (hs₁.1.1 e)).1
  have hcomp := completionTime_le_makespan I σ e.1
  rw [completionTime_def, hmk] at hcomp; omega

/- Private RCPSP-TOU specialization of `isBendersCut_criticalPathOptCut` under an explicit
Case-1 `hCrit` assumption (satisfied automatically by the all-energy list in
`isBendersCut_criticalPathOptCut_rcpsp_allEnergy`, though false in general for critical-path
subsets; see `refuted_prop_criticalPathOptCut`). -/
private theorem isBendersCut_criticalPathOptCut_rcpsp (I : RCPSPTOUInstance Task Res)
    {sHat : {j : Task // j ∈ energyTasksFinset I} → ℕ} (hsHat : sHat ∈ lbbdSubFeasStartSet I)
    (π : List {j : Task // j ∈ energyTasksFinset I})
    (hCrit : ∀ s₁ ∈ lbbdSubFeasStartSet I,
      (∀ e ∈ π, s₁ e = sHat e) → lbbdSubOptCmax I sHat ≤ lbbdSubOptCmax I s₁) :
    let P : Set ({j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ) :=
      {x | ∃ s₁ ∈ lbbdSubFeasStartSet I,
        ∀ e : {j : Task // j ∈ energyTasksFinset I}, ∀ i ∈ Finset.Icc 1 I.horizon,
          x e i = oneHotOfStart s₁ e i}
    let v : ({j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ) → ℝ := by
      classical
      exact fun x ↦
        if hx : ∃ s₁ ∈ lbbdSubFeasStartSet I,
            ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i then
          (lbbdSubOptCmax I hx.choose : ℝ)
        else 0
    IsBendersCut P v
      (criticalPathOptCut π (fun e ↦ sHat e - 1) (fun e ↦ I.procTime e.1)
        (lbbdSubOptCmax I sHat : ℝ)) := by
  classical
  intro P v
  have hP : P ⊆ {x | IsOneHotAssignment I.horizon x} := by
    rintro x ⟨s₁, hs₁, hEq⟩; rw [Set.mem_ofPred_eq, isOneHotAssignment_iff]
    refine ⟨fun e i hi ↦ hEq e i hi ▸ isBinary_oneHotOfStart s₁ e i, fun e ↦ ?_⟩
    rw [Finset.sum_congr rfl fun i hi ↦ hEq e i hi]
    exact (isOneHotAssignment_oneHotOfStart.mpr hs₁.1.1).2 e
  have hsEq : ∀ e, (sHat e - 1) + 1 = sHat e := fun e ↦
    Nat.sub_add_cancel (Finset.mem_Icc.mp (hsHat.1.1 e)).1
  have hAgreeAt : ∀ {x : {j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ} {s₁},
      (∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i) →
      ∀ e, x e ((sHat e - 1) + 1) = 1 → s₁ e = sHat e := fun hx e he1 ↦ by
    rw [hsEq e, hx e (sHat e) (hsHat.1.1 e), oneHotOfStart_apply] at he1
    split_ifs at he1 with h <;> [exact h.symm; norm_num at he1]
  exact isBendersCut_criticalPathOptCut hP (fun e _ ↦ hsEq e ▸ hsHat.1.1 e)
    (fun e _ ↦ by
      exact_mod_cast (Nat.le_add_right _ _).trans (completion_le_lbbdSubOptCmax hsHat e))
    (by rintro x ⟨s₁, hs₁, hx⟩; dsimp only [v]
        rw [lbbdSubRecourse_eq I hs₁ hx]; exact Nat.cast_nonneg _)
    (by rintro x ⟨s₁, hs₁, hx⟩ hA; dsimp only [v]; rw [lbbdSubRecourse_eq I hs₁ hx]
        exact Nat.cast_le.mpr (hCrit s₁ hs₁ fun e he ↦ hAgreeAt hx e (hA e he)))
    (by rintro x ⟨s₁, hs₁, hx⟩ e _ he1; dsimp only [v]; rw [lbbdSubRecourse_eq I hs₁ hx]
        have hcomp := completion_le_lbbdSubOptCmax hs₁ e
        rw [hAgreeAt hx e he1] at hcomp; exact_mod_cast hcomp)

/-- **Unconditional all-energy critical-path optimality cut validity (`main_arxiv.tex:885`)**:
whenever `π` covers all elements of `{j : Task // j ∈ energyTasksFinset I}` (in any order, without
requiring sorting or `Nodup`), Case-1 criticality holds automatically. -/
theorem isBendersCut_criticalPathOptCut_rcpsp_allEnergy (I : RCPSPTOUInstance Task Res)
    {sHat : {j : Task // j ∈ energyTasksFinset I} → ℕ} (hsHat : sHat ∈ lbbdSubFeasStartSet I)
    (π : List {j : Task // j ∈ energyTasksFinset I})
    (hAll : ∀ e : {j : Task // j ∈ energyTasksFinset I}, e ∈ π) :
    let P : Set ({j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ) :=
      {x | ∃ s₁ ∈ lbbdSubFeasStartSet I,
        ∀ e : {j : Task // j ∈ energyTasksFinset I}, ∀ i ∈ Finset.Icc 1 I.horizon,
          x e i = oneHotOfStart s₁ e i}
    let v : ({j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ) → ℝ := by
      classical
      exact fun x ↦
        if hx : ∃ s₁ ∈ lbbdSubFeasStartSet I,
            ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i then
          (lbbdSubOptCmax I hx.choose : ℝ)
        else 0
    IsBendersCut P v
      (criticalPathOptCut π (fun e ↦ sHat e - 1) (fun e ↦ I.procTime e.1)
        (lbbdSubOptCmax I sHat : ℝ)) :=
  isBendersCut_criticalPathOptCut_rcpsp I hsHat π fun s₁ _ hEq ↦ by
    rw [show s₁ = sHat from funext fun e ↦ hEq e (hAll e)]

private lemma lbbd_logicOptCut_finite_convergence_optimal {J : Type*} [Fintype J] {h : ℕ}
    {W_master W_feas : Set (J → ℕ)} {f_master objSub : (J → ℕ) → ℝ} {w_sub : ℝ}
    {s : ℕ → J → ℕ} {q : ℕ → ℝ}
    (hMasterValid : W_master ⊆ {s' : J → ℕ | ∀ j : J, s' j ∈ Finset.Icc 1 h})
    (hwSub : 0 ≤ w_sub) (hIterMem : ∀ t, s t ∈ W_master)
    (hMasterMin : ∀ t, ∀ s' ∈ W_feas,
      f_master (s t) + w_sub * q t ≤ f_master s' + w_sub * objSub s')
    (hFeasCut : ∀ t, s t ∉ W_feas → ∀ u, t < u →
      (∃ Inf : Finset J, Inf.Nonempty ∧ SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut h (oneHotOfStart (s t)) (oneHotOfStart (s u)))
    (hLogicOptCut : ∀ t, s t ∈ W_feas → q t < objSub (s t) → ∀ u, t < u →
      Optimization.IsLogicOptCut (s t) (objSub (s t)) (s u) (q u)) :
    W_master.ncard ≤ h ^ Fintype.card J ∧
      ∃ T ≤ W_master.ncard, s T ∈ W_feas ∧ objSub (s T) ≤ q T ∧
        IsMinOn (fun s' ↦ f_master s' + w_sub * objSub s') W_feas (s T) := by
  let nonterm : Set ℕ := {t | ¬ (s t ∈ W_feas ∧ objSub (s t) ≤ q t)}
  have hStepExclude : ∀ t u, t < u → t ∈ nonterm → u ∈ nonterm → s u ≠ s t := by
    intro t u htu ht hu hEq
    by_cases htFeas : s t ∈ W_feas
    · have htGap : q t < objSub (s t) := lt_of_not_ge fun hGe ↦ ht ⟨htFeas, hGe⟩
      have hSat := (Optimization.isLogicOptCut_iff.mp (hLogicOptCut t htFeas htGap u htu)) hEq
      exact hu ⟨hEq ▸ htFeas, hEq ▸ hSat⟩
    · rcases hFeasCut t htFeas u htu with ⟨Inf, hInfNe, hFC⟩ | hNGC
      · exact not_satisfiesFeasCut_self hInfNe (hEq ▸ hFC)
      · exact (satisfiesNoGoodCut_oneHotOfStart_iff (hMasterValid (hIterMem t))
          (hMasterValid (hIterMem u))).mp hNGC hEq
  have hInj : Set.InjOn s nonterm := fun t ht u hu hEq ↦ by
    rcases lt_trichotomy t u with htu | rfl | hut
    · exact (hStepExclude t u htu ht hu hEq.symm).elim
    · rfl
    · exact (hStepExclude u t hut hu ht hEq).elim
  have hMasterFin : W_master.Finite := (finite_validStart J h).subset hMasterValid
  have hNontermFin : nonterm.Finite := hMasterFin.of_injOn (fun t _ ↦ hIterMem t) hInj
  have hOpt : ∀ T, s T ∈ W_feas → objSub (s T) ≤ q T →
      IsMinOn (fun s' ↦ f_master s' + w_sub * objSub s') W_feas (s T) := fun T _ hLe s' hs' ↦ by
    change f_master (s T) + w_sub * objSub (s T) ≤ f_master s' + w_sub * objSub s'
    linarith [mul_le_mul_of_nonneg_left hLe hwSub, hMasterMin T s' hs']
  refine ⟨(Set.ncard_le_ncard hMasterValid (finite_validStart J h)).trans (ncard_validStart_le h),
    ?_⟩
  by_contra hNo; push Not at hNo
  have hSubRange : (Finset.range (W_master.ncard + 1) : Set ℕ) ⊆ nonterm :=
    fun t ht ⟨hFeasT, hLeT⟩ ↦ hNo t (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_coe.mp ht))) hFeasT hLeT (hOpt t hFeasT hLeT)
  have hRangeLe := Set.ncard_le_ncard hSubRange hNontermFin
  have hNontermCard : nonterm.ncard ≤ W_master.ncard :=
    Set.ncard_le_ncard_of_injOn s (fun t _ ↦ hIterMem t) hInj hMasterFin
  rw [Set.ncard_coe_finset, Finset.card_range] at hRangeLe; omega

private lemma fullFeasible_to_lbbdSubFeas {I : RCPSPTOUInstance Task Res}
    (hacy : IsAcyclicPrec (precRel I)) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ' : Task → ℕ} {p' : StatePath I.diagram .off 0 .off I.horizon}
    (hfull' : IsFullFeasible I σ' p') :
    let s' : {j : Task // j ∈ energyTasksFinset I} → ℕ := fun e ↦ σ' e.1 + 1
    s' ∈ lbbdSubFeasStartSet I ∧ lbbdMinMasterTEC I s' ≤ p'.energyCost I.energyCost ∧
      lbbdSubOptCmax I s' ≤ makespan I σ' := by
  intro s'
  have hs'_mem : ∀ e : {j : Task // j ∈ energyTasksFinset I}, s' e ∈ Finset.Icc 1 I.horizon := by
    intro e; have := I.procTime_pos e.1; have := hfull'.1.within_horizon e.1
    exact Finset.mem_Icc.mpr ⟨by dsimp [s']; omega, by dsimp [s']; omega⟩
  obtain ⟨x', z', hm', hagree', htec'⟩ :=
    isLBBDMasterFeasible_of_isFullFeasible I hacy hproc h_out h_in hfull'
  have hxEq : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
      x' j i = masterLiftOneHot I s' j i := fun j hj i hi ↦ by
    rw [masterLiftOneHot_apply I s' hj i]; dsimp only [s']; split_ifs with heq
    · exact (hagree' j hj i hi).mpr heq
    · exact (hm'.1 j hj i hi).eq_zero_of_ne_one fun h1 ↦ heq ((hagree' j hj i hi).mp h1)
  have hmLift : IsLBBDMasterFeasible I (masterLiftOneHot I s') z' :=
    (isLBBDMasterFeasible_congr_on_energy hxEq).mp hm'
  have hsubLift : IsLBBDSubproblemFeasible I (masterLiftOneHot I s') σ' :=
    isLBBDSubproblemFeasible_of_isRCPSPFeasible hfull'.1 fun j hj i _ ↦ by
      rw [masterLiftOneHot_apply I s' hj i]; dsimp only [s']; split_ifs with heq <;> simp [heq]
  have hmin_le : lbbdMinMasterTEC I s' ≤ p'.energyCost I.energyCost := by
    let x'₁ := masterLiftOneHot I s'
    have hbdd : BddBelow {c : ℝ | ∃ z, IsLBBDMasterFeasible I x'₁ z ∧
        lbbdMasterTEC I x'₁ z = c} := by
      refine ⟨(∑ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon,
          jobEnergyCost I j (i - 1) * x'₁ j i) +
        ∑ l ∈ Finset.Icc 1 I.horizon, ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          -|spacesSegCostReal I (l - 1) (m - 1)|, ?_⟩
      rintro c ⟨z, hm, rfl⟩; rw [lbbdMasterTEC_def, spacesTilingTEC_def]
      refine add_le_add le_rfl (Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun m hm' ↦ ?_)
      rcases hm.2.1 l hl m hm' with h0 | h1
      · rw [h0, mul_zero]; exact neg_nonpos.mpr (abs_nonneg _)
      · rw [h1, mul_one]; exact neg_abs_le _
    have hinf : lbbdMinMasterTEC I s' ≤ lbbdMasterTEC I x'₁ z' := by
      rw [lbbdMinMasterTEC_def]; exact csInf_le hbdd ⟨z', hmLift, rfl⟩
    rw [← lbbdMasterTEC_congr_on_energy hxEq] at hinf; exact hinf.trans htec'
  exact ⟨⟨⟨hs'_mem, ⟨z', hmLift⟩⟩, ⟨σ', hsubLift⟩⟩, hmin_le,
    (lbbdSubOptCmax_def I s').symm ▸ lbbdSubproblemOptCmax_le_makespan hsubLift⟩

/-- **Finite convergence & global optimality of RCPSP-TOU LBBD with critical-path cuts (`α < 1`)**:
replacing Big-$M$ optimality cuts in `rcpsp_lbbd_alpha_lt_one_finite_optimal` with
`SatisfiesCriticalPathOptCut` yields finite non-repeating convergence in at most
`(lbbdMasterStartSet I).ncard ≤ I.horizon ^ |J|` iterations and exact `combinedObj`-optimality
whenever the generated cuts are globally valid so `hMasterMin` holds (e.g., via the conservative
all-energy fallback `isBendersCut_criticalPathOptCut_rcpsp_allEnergy` at `main_arxiv.tex:885`).
By contrast, Proposition 2's critical-path subset cut (`\eqref{eq:optimality_cuts}`) is not
globally valid and can cut off optimal solutions, violating `hMasterMin` in general (see
`refuted_prop_criticalPathOptCut`). -/
theorem rcpsp_lbbd_alpha_lt_one_criticalPath_finite_optimal (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel I))
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {α lbTEC lbRCPSP : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP)
    {s : ℕ → {j : Task // j ∈ energyTasksFinset I} → ℕ} {q : ℕ → ℝ}
    {π : ℕ → List {j : Task // j ∈ energyTasksFinset I}}
    (hIterMem : ∀ t, s t ∈ lbbdMasterStartSet I)
    (hMasterMin : ∀ t, ∀ s' ∈ lbbdSubFeasStartSet I,
      α * (1 / lbTEC) * lbbdMinMasterTEC I (s t) + (1 - α) * (1 / lbRCPSP) * q t ≤
        α * (1 / lbTEC) * lbbdMinMasterTEC I s' +
          (1 - α) * (1 / lbRCPSP) * (lbbdSubOptCmax I s' : ℝ))
    (hFeasCut : ∀ t, s t ∉ lbbdSubFeasStartSet I → ∀ u, t < u →
      (∃ Inf : Finset {j : Task // j ∈ energyTasksFinset I}, Inf.Nonempty ∧
        SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut I.horizon (oneHotOfStart (s t)) (oneHotOfStart (s u)))
    (hCritCut : ∀ t, s t ∈ lbbdSubFeasStartSet I → q t < (lbbdSubOptCmax I (s t) : ℝ) →
      ∀ u, t < u →
      SatisfiesCriticalPathOptCut (π t) (fun e ↦ s t e - 1) (fun e ↦ I.procTime e.1)
        (lbbdSubOptCmax I (s t) : ℝ) (oneHotOfStart (s u)) (q u)) :
    (lbbdMasterStartSet I).ncard ≤ I.horizon ^ (energyTasksFinset I).card ∧
      ∃ T ≤ (lbbdMasterStartSet I).ncard,
        s T ∈ lbbdSubFeasStartSet I ∧ (lbbdSubOptCmax I (s T) : ℝ) ≤ q T ∧
        ∃ (σStar : Task → ℕ) (pStar : StatePath I.diagram .off 0 .off I.horizon),
          IsFullFeasible I σStar pStar ∧
          ∀ (σ' : Task → ℕ) (p' : StatePath I.diagram .off 0 .off I.horizon),
            IsFullFeasible I σ' p' →
              combinedObj α lbTEC lbRCPSP (pStar.energyCost I.energyCost) (makespan I σStar) ≤
                combinedObj α lbTEC lbRCPSP
                  (p'.energyCost I.energyCost) (makespan I σ') := by
  have hwSub : 0 ≤ (1 - α) * (1 / lbRCPSP) :=
    mul_nonneg (sub_nonneg.mpr hα1) (one_div_nonneg.mpr hrcpsp_pos.le)
  have hconv := lbbd_logicOptCut_finite_convergence_optimal
    (hMasterValid := lbbdMasterStartSet_subset I) (w_sub := (1 - α) * (1 / lbRCPSP))
    (f_master := fun s' ↦ α * (1 / lbTEC) * lbbdMinMasterTEC I s')
    (objSub := fun s' ↦ (lbbdSubOptCmax I s' : ℝ)) hwSub hIterMem hMasterMin hFeasCut
    fun t htFeas htGap u htu ↦ isLogicOptCut_oneIndexed_of_satisfiesCriticalPathOptCut
      (fun e _ ↦ (Finset.mem_Icc.mp ((hIterMem t).1 e)).1) (hCritCut t htFeas htGap u htu)
  obtain ⟨T, hTle, hTfeas, hTq, hTmin⟩ := hconv.2
  obtain ⟨zStar, hmStar, htecStar⟩ := exists_master_tec_eq_min hTfeas.1
  obtain ⟨σStar, hsubStar, hmkStar⟩ := exists_subproblem_makespan_eq_optCmax hTfeas.2
  rw [← lbbdSubOptCmax_def] at hmkStar
  obtain ⟨pStar, hfullStar, hpStar_cost⟩ :=
    isFullFeasible_of_master_and_subproblem hpos hproc hmStar hsubStar
  refine ⟨Fintype.card_coe (energyTasksFinset I) ▸ hconv.1,
    T, hTle, hTfeas, hTq, σStar, pStar, hfullStar, fun σ' p' hfull' ↦ ?_⟩
  obtain ⟨hs'_in, hmin_le, hsub_le⟩ := fullFeasible_to_lbbdSubFeas hacy hproc h_out h_in hfull'
  have hopt := hTmin hs'_in
  change α * (1 / lbTEC) * lbbdMinMasterTEC I (s T) +
      (1 - α) * (1 / lbRCPSP) * (lbbdSubOptCmax I (s T) : ℝ) ≤
    α * (1 / lbTEC) * lbbdMinMasterTEC I _ +
      (1 - α) * (1 / lbRCPSP) * (lbbdSubOptCmax I _ : ℝ) at hopt
  have hLHS : combinedObj α lbTEC lbRCPSP (pStar.energyCost I.energyCost) (makespan I σStar) =
      α * (1 / lbTEC) * lbbdMinMasterTEC I (s T) +
        (1 - α) * (1 / lbRCPSP) * (lbbdSubOptCmax I (s T) : ℝ) := by
    rw [combinedObj_def, hpStar_cost, htecStar, hmkStar]
  have hRHS : α * (1 / lbTEC) * lbbdMinMasterTEC I (fun e ↦ σ' e.1 + 1) +
      (1 - α) * (1 / lbRCPSP) * (lbbdSubOptCmax I (fun e ↦ σ' e.1 + 1) : ℝ) ≤
      combinedObj α lbTEC lbRCPSP (p'.energyCost I.energyCost) (makespan I σ') := by
    rw [combinedObj_def]
    exact add_le_add (mul_le_mul_of_nonneg_left hmin_le
      (mul_nonneg hα0 (one_div_nonneg.mpr htec_pos.le)))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub_le) hwSub)
  exact hLHS ▸ hopt.trans hRHS

end RCPSPInstantiation

private lemma sum_ite_le_one {P Q : Prop} [Decidable P] [Decidable Q] (h : P → ¬ Q) :
    (if P then 1 else 0) + (if Q then 1 else 0) ≤ 1 := by
  by_cases hp : P <;> by_cases hq : Q
  · exact absurd hq (h hp)
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]

/-! ### 4. Concrete non-vacuity and strict-tightening witness -/

section Witness

private def critWitnessInstance : RCPSPTOUInstance (Fin 2) (Fin 1) where
  horizon := 8; energyCost := exampleCosts; energyRes := 0; cap := fun _ ↦ 1
  energyRes_cap := rfl; procTime := ![1, 1]; procTime_pos j := by fin_cases j <;> decide
  req := fun _ _ ↦ 1; prec := {(0, 1)}; diagram := exampleDiagram

private def critWitnessSHat : {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance} → ℕ :=
  fun e ↦ (![3, 4] : Fin 2 → ℕ) e.1 + 1

private def critWitnessSAlt : {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance} → ℕ :=
  fun e ↦ (![3, 5] : Fin 2 → ℕ) e.1 + 1

private def critWitnessPi : List {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance} :=
  [⟨0, by decide⟩, ⟨1, by decide⟩]

private lemma isAcyclicPrec_critWitness : IsAcyclicPrec (precRel critWitnessInstance) := by
  have hlt : ∀ {a b : Fin 2}, PrecPath (precRel critWitnessInstance) a b → a < b := fun path ↦ by
    induction path with
    | @single u v h => rcases Prod.mk.inj (show (u, v) = (0, 1) from h) with ⟨rfl, rfl⟩; decide
    | @cons u v _ h _ ih =>
      rcases Prod.mk.inj (show (u, v) = (0, 1) from h) with ⟨rfl, rfl⟩
      exact lt_trans (by decide) ih
  exact fun u ⟨path⟩ ↦ lt_irrefl u (hlt path)

private lemma critWitnessDiagram_out (s' : MachineState)
    (hne : critWitnessInstance.diagram.transTime .off s' ≠ ⊤) : s' = .off ∨ s' = .proc := by
  cases s' <;> first | exact Or.inl rfl | exact Or.inr rfl |
    exact absurd (rfl : exampleDiagram.transTime .off .idle = ⊤) hne

private lemma critWitnessDiagram_in (s : MachineState)
    (hne : critWitnessInstance.diagram.transTime s .off ≠ ⊤) : s = .off ∨ s = .proc := by
  cases s <;> first | exact Or.inl rfl | exact Or.inr rfl |
    exact absurd (rfl : exampleDiagram.transTime .idle .off = ⊤) hne

private lemma critWitness_isFSWS {t₁ : ℕ} (ht₁_lo : 4 ≤ t₁) (ht₁_hi : t₁ ≤ 5) :
    IsFSWSFeasible critWitnessInstance ![3, t₁] := by
  rw [isFSWSFeasible_iff]
  refine ⟨⟨fun j ↦ by (fin_cases j <;> simp [critWitnessInstance]); omega,
    fun u v huv ↦ ?_, fun k i _ ↦ ?_⟩, fun j _ ↦ ?_⟩
  · rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩
    simp [critWitnessInstance]; omega
  · rw [activeTasksAt_def, Finset.sum_filter]; fin_cases k; rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Nat.reduceAdd, critWitnessInstance, Fin.zero_eta,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Order.add_one_le_iff]
    exact sum_ite_le_one fun ⟨_, _⟩ ⟨_, _⟩ ↦ by omega
  · change (match (2 : WithTop ℕ) with | ⊤ => False | (t : ℕ) => 1 + t ≤ ![3, t₁] j) ∧
      (match (1 : WithTop ℕ) with
        | ⊤ => False | (t : ℕ) => ![3, t₁] j + critWitnessInstance.procTime j + t + 1 ≤ 8)
    (fin_cases j <;> simp [critWitnessInstance]); omega

private lemma critWitness_subFeas_cmax :
    critWitnessSHat ∈ lbbdSubFeasStartSet critWitnessInstance ∧
      lbbdSubOptCmax critWitnessInstance critWitnessSHat = 5 := by
  obtain ⟨_, hfullHat⟩ := isFullFeasible_of_isFSWSFeasible ⟨(0 : Fin 2), by decide⟩ rfl rfl
    (T_up := 2) (T_down := 1) rfl rfl (critWitness_isFSWS (t₁ := 4) le_rfl (by decide))
  have hto := fullFeasible_to_lbbdSubFeas isAcyclicPrec_critWitness rfl
    critWitnessDiagram_out critWitnessDiagram_in hfullHat
  refine ⟨hto.1, le_antisymm
    ((show makespan critWitnessInstance ![3, 4] = 5 by decide) ▸ hto.2.2) ?_⟩
  exact (show (critWitnessSHat ⟨1, by decide⟩ - 1) + critWitnessInstance.procTime 1 = 5 from rfl) ▸
    completion_le_lbbdSubOptCmax hto.1 ⟨1, by decide⟩

/-- **Concrete non-vacuity and strict-tightening witness (`arXiv:2601.06542v2`, Section 5.2)**:
on `Task = Fin 2`, `Res = Fin 1`, `horizon = 8`, `procTime = ![1, 1]`, `prec = {(0, 1)}`, and
`diagram = exampleDiagram`, scheduling tasks `0, 1` sequentially at `σHat = ![3, 4]`
(`sHat = ![4, 5]`, `C^{sub}_{\max} = 5`) with critical path `π = [0, 1]` yields
`criticalAnchor = 4 > 0`, `Optimization.IsBendersCut` validity, and strict tightening over
Big-$M$ (`M = 9`) at `sAlt = ![4, 6]` (`lbbdOptCut = -4 < 4 = criticalPathOptCut`). -/
theorem exists_criticalPathOptCut_witness :
    ∃ (I : RCPSPTOUInstance (Fin 2) (Fin 1))
      (sHat sAlt : {j : Fin 2 // j ∈ energyTasksFinset I} → ℕ)
      (π : List {j : Fin 2 // j ∈ energyTasksFinset I}) (hLen : 1 < π.length),
      2 ≤ (energyTasksFinset I).card ∧ π.Nodup ∧
      (∀ e : {j : Fin 2 // j ∈ energyTasksFinset I}, e ∈ π) ∧
      sHat ∈ lbbdSubFeasStartSet I ∧ sAlt ∈ lbbdSubFeasStartSet I ∧
      0 < criticalAnchor π (fun e ↦ sHat e - 1) (fun e ↦ I.procTime e.1) ⟨1, hLen⟩ ∧
      criticalAnchor π (fun e ↦ sHat e - 1) (fun e ↦ I.procTime e.1) ⟨1, hLen⟩ =
        (sHat (π.get ⟨0, Nat.zero_lt_of_lt hLen⟩) - 1) +
          I.procTime (π.get ⟨0, Nat.zero_lt_of_lt hLen⟩).1 ∧
      IsBendersCut
        {x | ∃ s₁ ∈ lbbdSubFeasStartSet I,
          ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i}
        (by
          classical
          exact fun x ↦
            if hx : ∃ s₁ ∈ lbbdSubFeasStartSet I,
                ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i then
              (lbbdSubOptCmax I hx.choose : ℝ)
            else 0)
        (criticalPathOptCut π (fun e ↦ sHat e - 1) (fun e ↦ I.procTime e.1)
          (lbbdSubOptCmax I sHat : ℝ)) ∧
      ∃ x' ∈ ({x | ∃ s₁ ∈ lbbdSubFeasStartSet I,
          ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i} :
          Set ({j : Fin 2 // j ∈ energyTasksFinset I} → ℕ → ℝ)),
        lbbdOptCut I.horizon (oneHotOfStart sHat) (lbbdSubOptCmax I sHat : ℝ)
            ((I.horizon : ℝ) + 1) x' <
          criticalPathOptCut π (fun e ↦ sHat e - 1) (fun e ↦ I.procTime e.1)
            (lbbdSubOptCmax I sHat : ℝ) x' := by
  obtain ⟨_, hfullAlt⟩ := isFullFeasible_of_isFSWSFeasible ⟨(0 : Fin 2), by decide⟩ rfl rfl
    (T_up := 2) (T_down := 1) rfl rfl (critWitness_isFSWS (t₁ := 5) (by decide) le_rfl)
  have hsHat := critWitness_subFeas_cmax.1; have hcmax := critWitness_subFeas_cmax.2
  have hsAlt := (fullFeasible_to_lbbdSubFeas isAcyclicPrec_critWitness rfl critWitnessDiagram_out
    critWitnessDiagram_in hfullAlt).1
  have hLen : 1 < critWitnessPi.length := by decide
  have hAll : ∀ e : {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance},
      e ∈ critWitnessPi := by intro ⟨j, hj⟩; fin_cases j <;> simp [critWitnessPi]
  have hAnchorEq : criticalAnchor critWitnessPi (fun e ↦ critWitnessSHat e - 1)
      (fun e ↦ critWitnessInstance.procTime e.1) ⟨1, hLen⟩ = 4 := by
    refine le_antisymm ?_ (le_criticalAnchor_of_lt (s := fun e ↦ critWitnessSHat e - 1)
      (p := fun e ↦ critWitnessInstance.procTime e.1)
      (l := ⟨0, Nat.zero_lt_of_lt hLen⟩) (k := ⟨1, hLen⟩) (by simp) (le_of_eq rfl))
    rw [criticalAnchor_def]; refine Finset.sup_le fun l hl ↦ ?_
    rw [show l = ⟨0, Nat.zero_lt_of_lt hLen⟩ from
      Fin.ext (Nat.lt_one_iff.mp (Finset.mem_filter.mp hl).2.1)]; exact le_of_eq rfl
  have hBigMEval : lbbdOptCut critWitnessInstance.horizon (oneHotOfStart critWitnessSHat)
      (lbbdSubOptCmax critWitnessInstance critWitnessSHat : ℝ)
      ((critWitnessInstance.horizon : ℝ) + 1) (oneHotOfStart critWitnessSAlt) = -4 := by
    rw [lbbdOptCut_apply, hcmax,
      oneHot_inner_eq_card_agree (sHat := critWitnessSHat) (s := critWitnessSAlt)
        hsHat.1.1 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl),
      show Fintype.card {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance} = 2 from
        Fintype.card_coe _ ▸ rfl,
      show (Finset.univ.filter fun j : {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance} ↦
        critWitnessSAlt j = critWitnessSHat j).card = 1 from by decide]
    norm_num [critWitnessInstance]
  have hCritEval : criticalPathOptCut critWitnessPi (fun e ↦ critWitnessSHat e - 1)
      (fun e ↦ critWitnessInstance.procTime e.1)
      (lbbdSubOptCmax critWitnessInstance critWitnessSHat : ℝ)
      (oneHotOfStart critWitnessSAlt) = 4 := by
    rw [criticalPathOptCut_apply, hcmax,
      show ∀ f : Fin critWitnessPi.length → ℝ,
        ∑ k : Fin critWitnessPi.length, f k = f ⟨0, Nat.zero_lt_of_lt hLen⟩ + f ⟨1, hLen⟩ from
        fun f ↦ Fin.sum_univ_two fun i : Fin 2 ↦ f ⟨i.1, i.2⟩]
    push_cast
    rw [criticalAnchor_zero critWitnessPi _ _ (k := ⟨0, Nat.zero_lt_of_lt hLen⟩) rfl, hAnchorEq]
    simp [critWitnessPi, critWitnessSHat, critWitnessSAlt]
  refine ⟨critWitnessInstance, critWitnessSHat, critWitnessSAlt, critWitnessPi, hLen, by decide,
    by decide, hAll, hsHat, hsAlt, by omega, hAnchorEq.trans rfl,
    isBendersCut_criticalPathOptCut_rcpsp_allEnergy critWitnessInstance hsHat critWitnessPi hAll,
    oneHotOfStart critWitnessSAlt, ⟨critWitnessSAlt, hsAlt, fun _ _ _ ↦ rfl⟩, ?_⟩
  rw [hBigMEval, hCritEval]; norm_num

end Witness

/-! ### 5. Artigues resource-flow DAG and Proposition 2 refutation -/

section ResourceFlowDAG

universe u_rf

/-- Directed arc `(u, v)` in the Artigues (2003) resource-flow DAG induced by schedule `σ`:
either a direct precedence `(u, v) ∈ I.prec`, or sequential resource sharing
`σ u + I.procTime u ≤ σ v` on some resource `k` required by both `u` and `v`. -/
def RFEdge {Task : Type u_rf} {Res : Type*} (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ)
    (u v : Task) : Prop :=
  (u, v) ∈ I.prec ∨ ∃ k : Res, 0 < I.req u k ∧ 0 < I.req v k ∧ σ u + I.procTime u ≤ σ v

lemma rfEdge_def {Task : Type u_rf} {Res : Type*} (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ)
    (u v : Task) :
    RFEdge I σ u v =
      ((u, v) ∈ I.prec ∨
        ∃ k : Res, 0 < I.req u k ∧ 0 < I.req v k ∧ σ u + I.procTime u ≤ σ v) := by rfl

@[simp, grind =]
lemma rfEdge_iff {Task : Type u_rf} {Res : Type*} {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    {u v : Task} :
    RFEdge I σ u v ↔
      (u, v) ∈ I.prec ∨ ∃ k : Res, 0 < I.req u k ∧ 0 < I.req v k ∧ σ u + I.procTime u ≤ σ v :=
  Iff.rfl

/-- Directed chain `a = u₀ → u₁ → ⋯ → uₘ = b` in the Artigues resource-flow DAG `RFEdge I σ`. -/
inductive RFChain {Task : Type u_rf} {Res : Type*} (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) : Task → Task → Type u_rf
  /-- Trivial single-task chain at `a`. -/
  | nil (a : Task) : RFChain I σ a a
  /-- Prepend a resource-flow edge `a → b` onto a chain `b →* c`. -/
  | cons {a b c : Task} (hedge : RFEdge I σ a b) (rest : RFChain I σ b c) : RFChain I σ a c

namespace RFChain

variable {Task : Type u_rf} {Res : Type*} {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}

/-- Total processing duration along an `RFChain` (summing `I.procTime` across visited tasks). -/
def duration : ∀ {a b : Task}, RFChain I σ a b → ℕ
  | _, _, .nil a => I.procTime a
  | _, _, @RFChain.cons _ _ _ _ a _ _ _ rest => I.procTime a + rest.duration

@[simp, grind =]
lemma duration_nil (a : Task) :
    (RFChain.nil a : RFChain I σ a a).duration = I.procTime a := by rfl

@[simp, grind =]
lemma duration_cons {a b c : Task} (hedge : RFEdge I σ a b) (rest : RFChain I σ b c) :
    (RFChain.cons hedge rest).duration = I.procTime a + rest.duration := by rfl

/-- Tightness predicate on an `RFChain`: zero slack `σ u + I.procTime u = σ v` at every step. -/
def isTight : ∀ {a b : Task}, RFChain I σ a b → Prop
  | _, _, .nil _ => True
  | _, _, @RFChain.cons _ _ _ _ a b _ _ rest => σ a + I.procTime a = σ b ∧ rest.isTight

@[simp, grind =]
lemma isTight_nil (a : Task) : (RFChain.nil a : RFChain I σ a a).isTight ↔ True := Iff.rfl

@[simp, grind =]
lemma isTight_cons {a b c : Task} (hedge : RFEdge I σ a b) (rest : RFChain I σ b c) :
    (RFChain.cons hedge rest).isTight ↔ σ a + I.procTime a = σ b ∧ rest.isTight := Iff.rfl

/-- Under precedence feasibility, `σ a + ch.duration ≤ σ b + I.procTime b`. -/
theorem start_add_duration_le (hprec : ∀ u v, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) :
    ∀ {a b : Task} (ch : RFChain I σ a b), σ a + ch.duration ≤ σ b + I.procTime b
  | _, _, .nil _ => le_rfl
  | _, _, @RFChain.cons _ _ _ _ a b _ hedge rest => by
    have hed : σ a + I.procTime a ≤ σ b := by
      rcases hedge with hp | ⟨_, _, _, hle⟩
      · exact hprec a b hp
      · exact hle
    have ih := start_add_duration_le hprec rest
    simp only [duration_cons]; omega

/-- Along any tight chain `ch : RFChain I σ a b`, `σ a + ch.duration = σ b + I.procTime b`. -/
theorem start_add_duration_eq_of_isTight :
    ∀ {a b : Task} {ch : RFChain I σ a b}, ch.isTight → σ a + ch.duration = σ b + I.procTime b
  | _, _, .nil _, _ => rfl
  | _, _, @RFChain.cons _ _ _ _ a b _ _ rest, htight => by
    rw [isTight_cons] at htight
    have ih := start_add_duration_eq_of_isTight htight.2
    simp only [duration_cons]; omega

end RFChain

/-- Under precedence feasibility, `RFEdge I σ` is acyclic (`IsAcyclicPrec (RFEdge I σ)`). -/
theorem isAcyclicPrec_rfEdge {Task : Type u_rf} {Res : Type*} {I : RCPSPTOUInstance Task Res}
    {σ : Task → ℕ} (hprec : ∀ u v, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) :
    IsAcyclicPrec (RFEdge I σ) := by
  have hed : ∀ {a b : Task}, RFEdge I σ a b → σ a < σ b := fun {a b} h ↦ by
    have := I.procTime_pos a
    rcases h with hab | ⟨_, _, _, hle⟩
    · exact lt_of_lt_of_le (by omega) (hprec a b hab)
    · omega
  have hlt : ∀ {u v : Task}, PrecPath (RFEdge I σ) u v → σ u < σ v := fun path ↦ by
    induction path with
    | single h => exact hed h
    | cons h _ ih => exact (hed h).trans ih
  exact fun u ⟨path⟩ ↦ lt_irrefl (σ u) (hlt path)

/-- Task `a` lies on a tight critical chain in `RFEdge I σ` reaching `makespan I σ`. -/
def IsTightRFChain {Task : Type u_rf} {Res : Type*} [Fintype Task]
    (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) (a : Task) : Prop :=
  ∃ (b : Task) (ch : RFChain I σ a b), ch.isTight ∧ σ b + I.procTime b = makespan I σ

lemma isTightRFChain_def {Task : Type u_rf} {Res : Type*} [Fintype Task]
    (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) (a : Task) :
    IsTightRFChain I σ a =
      ∃ (b : Task) (ch : RFChain I σ a b), ch.isTight ∧ σ b + I.procTime b = makespan I σ := by rfl

@[simp, grind =]
lemma isTightRFChain_iff {Task : Type u_rf} {Res : Type*} [Fintype Task]
    {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ} {a : Task} :
    IsTightRFChain I σ a ↔
      ∃ (b : Task) (ch : RFChain I σ a b), ch.isTight ∧ σ b + I.procTime b = makespan I σ :=
  Iff.rfl

/-- **Critical-chain sensitivity (`main_arxiv.tex:869`)**: delaying `a` along a tight critical
chain strictly increases `makespan` for any schedule `σ'` preserving `RFEdge I σ` orderings. -/
theorem makespan_lt_of_isTightRFChain_of_lt {Task : Type u_rf} {Res : Type*} [Fintype Task]
    {I : RCPSPTOUInstance Task Res} {σ σ' : Task → ℕ} {a : Task}
    (hcrit : IsTightRFChain I σ a)
    (horder : ∀ u v, RFEdge I σ u v → σ' u + I.procTime u ≤ σ' v) (hshift : σ a < σ' a) :
    makespan I σ < makespan I σ' := by
  obtain ⟨b, ch, htight, hmk⟩ := hcrit
  have hprop : ∀ {u v : Task} (c : RFChain I σ u v), c.isTight → σ u < σ' u → σ v < σ' v := by
    intro u v c; induction c with
    | nil _ => intro _ hlt; exact hlt
    | @cons x y _ hedge _ ih =>
      intro htc hlt; rw [RFChain.isTight_cons] at htc
      exact ih htc.2 (by have := horder x y hedge; omega)
  have hb := hprop ch htight hshift
  have hcomp := completionTime_le_makespan I σ' b
  rw [completionTime_def] at hcomp; omega

private def refuteInstance : RCPSPTOUInstance (Fin 5) (Fin 2) where
  horizon := 20; energyCost := exampleCosts; energyRes := 0; cap := ![1, 1]
  energyRes_cap := rfl; procTime := ![1, 1, 2, 6, 4]; procTime_pos j := by fin_cases j <;> decide
  req := fun j ↦ match j with
    | 0 => ![1, 0] | 1 => ![1, 0] | 2 => ![0, 1] | 3 => ![0, 1] | 4 => ![0, 0]
  prec := {(0, 3), (1, 2), (2, 4)}; diagram := exampleDiagram

private def refuteRank : Fin 5 → ℕ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2

private lemma isAcyclicPrec_refute : IsAcyclicPrec (precRel refuteInstance) := by
  have he : ∀ {u v : Fin 5}, precRel refuteInstance u v → refuteRank u < refuteRank v :=
    fun h ↦ by rcases h with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> decide
  have hlt : ∀ {a b : Fin 5}, PrecPath (precRel refuteInstance) a b →
      refuteRank a < refuteRank b := fun path ↦ by
    induction path with | single h => exact he h | cons h _ ih => exact (he h).trans ih
  exact fun u ⟨path⟩ ↦ lt_irrefl (refuteRank u) (hlt path)

private lemma refute_energyTasks_req_zero :
    ∀ j ∈ energyTasks refuteInstance,
      ∀ k ≠ refuteInstance.energyRes, refuteInstance.req j k = 0 := by
  intro j hj k hk; fin_cases j <;> fin_cases k <;> simp_all [refuteInstance]

private def refuteSchedFwd (σ₀ σ₁ : ℕ) : Fin 5 → ℕ := ![σ₀, σ₁, σ₁ + 1, σ₁ + 3, σ₁ + 3]

private lemma refute_cap_ok {σ : Fin 5 → ℕ}
    (h01 : ∀ i, (σ 0 < i ∧ i ≤ σ 0 + 1) → ¬ (σ 1 < i ∧ i ≤ σ 1 + 1))
    (h23 : ∀ i, (σ 2 < i ∧ i ≤ σ 2 + 2) → ¬ (σ 3 < i ∧ i ≤ σ 3 + 6)) :
    ∀ (k : Fin 2), ∀ i ∈ horizonSet refuteInstance.horizon,
      ∑ j ∈ activeTasksAt refuteInstance σ i, refuteInstance.req j k ≤ refuteInstance.cap k := by
  intro k i _; rw [activeTasksAt_def, Finset.sum_filter, Fin.sum_univ_five]
  fin_cases k
  · simp only [Fin.isValue, Fin.zero_eta, show refuteInstance.req 0 0 = 1 from rfl,
      show refuteInstance.req 1 0 = 1 from rfl, show refuteInstance.req 2 0 = 0 from rfl,
      show refuteInstance.req 3 0 = 0 from rfl, show refuteInstance.req 4 0 = 0 from rfl,
      show refuteInstance.procTime 0 = 1 from rfl, show refuteInstance.procTime 1 = 1 from rfl,
      show refuteInstance.cap 0 = 1 from rfl, ite_self, add_zero]
    exact sum_ite_le_one (h01 i)
  · simp only [Fin.isValue, Fin.mk_one, show refuteInstance.req 0 1 = 0 from rfl,
      show refuteInstance.req 1 1 = 0 from rfl, show refuteInstance.req 2 1 = 1 from rfl,
      show refuteInstance.req 3 1 = 1 from rfl, show refuteInstance.req 4 1 = 0 from rfl,
      show refuteInstance.procTime 2 = 2 from rfl, show refuteInstance.procTime 3 = 6 from rfl,
      show refuteInstance.cap 1 = 1 from rfl, ite_self, zero_add, add_zero]
    exact sum_ite_le_one (h23 i)

private lemma refuteSchedFwd_isFSWS {σ₀ σ₁ : ℕ} (h0 : 3 ≤ σ₀) (h1 : 3 ≤ σ₁)
    (h01 : σ₀ + 1 ≤ σ₁) (hhi : σ₁ + 9 ≤ 20) :
    IsFSWSFeasible refuteInstance (refuteSchedFwd σ₀ σ₁) := by
  rw [isFSWSFeasible_iff]
  refine ⟨⟨fun j ↦ by fin_cases j <;> simp [refuteInstance, refuteSchedFwd] <;> omega,
    fun u v huv ↦ ?_, refute_cap_ok (fun i h a ↦ by simp [refuteSchedFwd] at h a; omega)
      (fun i h a ↦ by simp [refuteSchedFwd] at h a; omega)⟩, fun j hj ↦ ?_⟩
  · (rcases huv with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
      simp [refuteInstance, refuteSchedFwd]); omega
  · rw [mem_energyTasksFinset] at hj
    change (match (2 : WithTop ℕ) with | ⊤ => False | (t : ℕ) => 1 + t ≤ refuteSchedFwd σ₀ σ₁ j) ∧
      (match (1 : WithTop ℕ) with
        | ⊤ => False | (t : ℕ) => refuteSchedFwd σ₀ σ₁ j + refuteInstance.procTime j + t + 1 ≤ 20)
    fin_cases j <;> simp [refuteInstance, refuteSchedFwd] at hj ⊢ <;> omega

private def refuteSchedAlt : Fin 5 → ℕ := ![3, 9, 10, 4, 12]

private lemma refuteSchedAlt_isFSWS : IsFSWSFeasible refuteInstance refuteSchedAlt := by
  rw [isFSWSFeasible_iff]
  refine ⟨⟨fun j ↦ by fin_cases j <;> decide, fun u v huv ↦ ?_,
    refute_cap_ok (fun i h a ↦ by simp [refuteSchedAlt] at h a; omega)
      (fun i h a ↦ by simp [refuteSchedAlt] at h a; omega)⟩, fun j hj ↦ ?_⟩
  · rcases huv with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> decide
  · rw [mem_energyTasksFinset] at hj
    change (match (2 : WithTop ℕ) with | ⊤ => False | (t : ℕ) => 1 + t ≤ refuteSchedAlt j) ∧
      (match (1 : WithTop ℕ) with
        | ⊤ => False | (t : ℕ) => refuteSchedAlt j + refuteInstance.procTime j + t + 1 ≤ 20)
    fin_cases j <;> simp [refuteInstance, refuteSchedAlt] at hj ⊢

private lemma refute_optCmax_ge {s₁ : {j : Fin 5 // j ∈ energyTasksFinset refuteInstance} → ℕ}
    (hs₁ : s₁ ∈ lbbdSubFeasStartSet refuteInstance) :
    min (s₁ ⟨1, by decide⟩ + 8) (s₁ ⟨0, by decide⟩ + 12) ≤ lbbdSubOptCmax refuteInstance s₁ := by
  obtain ⟨σ, hsub, hmk⟩ := exists_subproblem_makespan_eq_optCmax hs₁.2
  rw [← lbbdSubOptCmax_def] at hmk
  have h0 : (0 : Fin 5) ∈ energyTasksFinset refuteInstance := by decide
  have h1 : (1 : Fin 5) ∈ energyTasksFinset refuteInstance := by decide
  have hfix0 := hsub.2.2.2 0 h0 (s₁ ⟨0, h0⟩) (hs₁.1.1 ⟨0, h0⟩)
    (by rw [masterLiftOneHot_apply refuteInstance s₁ h0]; simp)
  have hfix1 := hsub.2.2.2 1 h1 (s₁ ⟨1, h1⟩) (hs₁.1.1 ⟨1, h1⟩)
    (by rw [masterLiftOneHot_apply refuteInstance s₁ h1]; simp)
  have hp2 : refuteInstance.procTime 2 = 2 := rfl
  have hp3 : refuteInstance.procTime 3 = 6 := rfl
  have hhor : refuteInstance.horizon = 20 := rfl
  have h03 := hsub.2.1 0 3 (Or.inl rfl); rw [show refuteInstance.procTime 0 = 1 from rfl] at h03
  have h12 := hsub.2.1 1 2 (Or.inr (Or.inl rfl))
  rw [show refuteInstance.procTime 1 = 1 from rfl] at h12
  have h24 := hsub.2.1 2 4 (Or.inr (Or.inr rfl)); rw [hp2] at h24
  have hhor2 := hsub.2.2.1 2 (by rw [mem_nonEnergyTasks_iff]; decide); rw [hp2, hhor] at hhor2
  have hhor3 := hsub.2.2.1 3 (by rw [mem_nonEnergyTasks_iff]; decide); rw [hp3, hhor] at hhor3
  have hdisj : σ 2 + 2 ≤ σ 3 ∨ σ 3 + 6 ≤ σ 2 := by
    by_contra hnot; push Not at hnot; let i : ℕ := max (σ 2 + 1) (σ 3 + 1)
    have hcap := hsub.1 1 i (mem_horizonSet.mpr ⟨by dsimp [i]; omega,
      by rw [hhor]; dsimp [i]; omega⟩)
    have hpair : ({2, 3} : Finset (Fin 5)) ⊆ activeTasksAt refuteInstance σ i := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact (mem_activeTasksAt refuteInstance σ).mpr
        ⟨by dsimp [i]; omega, by (first | rw [hp2] | rw [hp3]); dsimp [i]; omega⟩
    have hsum := Finset.sum_le_sum_of_subset hpair (f := fun j ↦ refuteInstance.req j 1)
    rw [Finset.sum_pair (by decide)] at hsum
    have : refuteInstance.req 2 1 + refuteInstance.req 3 1 = 2 := by decide
    have : refuteInstance.cap 1 = 1 := rfl; omega
  have hc3 := completionTime_le_makespan refuteInstance σ 3
  have hc4 := completionTime_le_makespan refuteInstance σ 4
  rw [completionTime_def, hp3] at hc3
  rw [completionTime_def, show refuteInstance.procTime 4 = 4 from rfl] at hc4
  rw [← hmk]; rcases hdisj with h23 | h32
  · exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans (by omega)

private lemma refute_subFeas_and_cmax {σ : Fin 5 → ℕ}
    {s₁ : {j : Fin 5 // j ∈ energyTasksFinset refuteInstance} → ℕ}
    (hfsws : IsFSWSFeasible refuteInstance σ) (hs0 : s₁ ⟨0, by decide⟩ = σ 0 + 1)
    (hs1 : s₁ ⟨1, by decide⟩ = σ 1 + 1)
    (hmin : makespan refuteInstance σ = min (s₁ ⟨1, by decide⟩ + 8) (s₁ ⟨0, by decide⟩ + 12)) :
    s₁ ∈ lbbdSubFeasStartSet refuteInstance ∧
      IsLBBDSubproblemFeasible refuteInstance (masterLiftOneHot refuteInstance s₁) σ ∧
      (∃ p : StatePath refuteInstance.diagram .off 0 .off refuteInstance.horizon,
        IsFullFeasible refuteInstance σ p) ∧
      lbbdSubOptCmax refuteInstance s₁ = makespan refuteInstance σ := by
  obtain ⟨p, hfull⟩ := isFullFeasible_of_isFSWSFeasible ⟨(0 : Fin 5), by decide⟩ rfl rfl
    (T_up := 2) (T_down := 1) rfl rfl hfsws
  have hseq : (fun e : {j : Fin 5 // j ∈ energyTasksFinset refuteInstance} ↦ σ e.1 + 1) = s₁ := by
    funext ⟨j, hj⟩
    fin_cases j <;> first | exact hs0.symm | exact hs1.symm | exact absurd hj (by decide)
  have hto := fullFeasible_to_lbbdSubFeas isAcyclicPrec_refute rfl
    critWitnessDiagram_out critWitnessDiagram_in hfull
  rw [hseq] at hto
  have hsub : IsLBBDSubproblemFeasible refuteInstance (masterLiftOneHot refuteInstance s₁) σ := by
    refine isLBBDSubproblemFeasible_of_isRCPSPFeasible hfull.1 fun j hj i _ ↦ ?_
    rw [masterLiftOneHot_apply refuteInstance s₁ hj i,
      show s₁ ⟨j, hj⟩ = σ j + 1 from by rw [← hseq]]
    split_ifs with heq <;> simp [heq]
  exact ⟨hto.1, hsub, ⟨p, hfull⟩, le_antisymm hto.2.2 (hmin ▸ refute_optCmax_ge hto.1)⟩

private lemma refute_fwd_eq {σ₀ σ₁ : ℕ}
    {s₁ : {j : Fin 5 // j ∈ energyTasksFinset refuteInstance} → ℕ}
    (hs0 : s₁ ⟨0, by decide⟩ = σ₀ + 1) (hs1 : s₁ ⟨1, by decide⟩ = σ₁ + 1)
    (h0 : 3 ≤ σ₀) (h1 : 3 ≤ σ₁) (h01 : σ₀ + 1 ≤ σ₁) (hhi : σ₁ + 9 ≤ 20) (hmin : σ₁ + 9 ≤ σ₀ + 13) :
    s₁ ∈ lbbdSubFeasStartSet refuteInstance ∧
      IsLBBDSubproblemFeasible refuteInstance (masterLiftOneHot refuteInstance s₁)
        (refuteSchedFwd σ₀ σ₁) ∧
      (∃ p : StatePath refuteInstance.diagram .off 0 .off refuteInstance.horizon,
        IsFullFeasible refuteInstance (refuteSchedFwd σ₀ σ₁) p) ∧
      makespan refuteInstance (refuteSchedFwd σ₀ σ₁) = σ₁ + 9 ∧
      lbbdSubOptCmax refuteInstance s₁ = σ₁ + 9 := by
  have hmk : makespan refuteInstance (refuteSchedFwd σ₀ σ₁) = σ₁ + 9 := by
    rw [makespan_def]
    refine le_antisymm (Finset.sup_le fun j _ ↦ by
      (fin_cases j <;> simp [refuteInstance, refuteSchedFwd]); omega) ?_
    simpa [refuteInstance, refuteSchedFwd] using
      Finset.le_sup (f := fun j ↦ refuteSchedFwd σ₀ σ₁ j + refuteInstance.procTime j)
        (Finset.mem_univ (3 : Fin 5))
  have hc := refute_subFeas_and_cmax (refuteSchedFwd_isFSWS h0 h1 h01 hhi)
    (by simpa [refuteSchedFwd] using hs0) (by simpa [refuteSchedFwd] using hs1)
    (by rw [hmk, hs0, hs1]; omega)
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hmk, hmk ▸ hc.2.2.2⟩

private def refuteDurBound : Fin 5 → ℕ | 0 => 10 | 1 => 9 | 2 => 8 | 3 => 6 | 4 => 4

private lemma refute_rfChain_duration_le :
    ∀ {a b : Fin 5} (ch : RFChain refuteInstance (refuteSchedFwd 6 9) a b),
      ch.duration ≤ refuteDurBound a
  | a, _, .nil _ => by fin_cases a <;> decide
  | _, _, @RFChain.cons _ _ _ _ a b _ hedge rest => by
    have hed : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
        (a = 2 ∧ b = 4) := by
      rcases hedge with hp | ⟨k, hk1, hk2, hle⟩
      · rcases hp with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> simp
      · fin_cases k <;> fin_cases a <;> fin_cases b <;> simp_all [refuteInstance, refuteSchedFwd]
    have ih := refute_rfChain_duration_le rest; rw [RFChain.duration_cons]
    rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [refuteInstance, refuteDurBound] at ih ⊢ <;> omega

/-- **Refutation of Proposition 2 (`main_arxiv.tex:866–911`, `\eqref{eq:optimality_cuts}`)**:
on a concrete 5-task, 2-resource instance `I` satisfying all standing assumptions, `sHat`
(`0 ↦ 7, 1 ↦ 10`) yields `σTheta = ![6, 9, 10, 12, 12]` with `lbbdSubOptCmax I sHat = 18`. In
`RFEdge I σTheta`, task `1` lies on tight chain `1 → 2 → 3`, every path from `0` has completion
`≤ 16 < 18` (slack `≥ 2`, not tight), and `±1` shifts of `sHat 0` keep `18` invariant (while
shifts of `sHat 1` yield `17, 19`). Thus `πCrit = [1]` is nonempty (`:885` fallback unused) and
captures all critical energy tasks; yet `sAlt` (`0 ↦ 4, 1 ↦ 10`) agrees with `sHat` on `πCrit` and
achieves `16 < 18`, violating both `SatisfiesCriticalPathOptCut` and `IsBendersCut`. -/
theorem refuted_prop_criticalPathOptCut :
    ∃ (I : RCPSPTOUInstance (Fin 5) (Fin 2))
      (sHat sAlt : {j : Fin 5 // j ∈ energyTasksFinset I} → ℕ)
      (σTheta σAltFull : Fin 5 → ℕ) (πCrit : List {j : Fin 5 // j ∈ energyTasksFinset I}),
      0 < I.horizon ∧ IsAcyclicPrec (precRel I) ∧ (energyTasksFinset I).Nonempty ∧
      (∀ j ∈ energyTasks I, ∀ k ≠ I.energyRes, I.req j k = 0) ∧
      I.diagram.transTime .proc .proc = (1 : ℕ) ∧
      (∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc) ∧
      (∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc) ∧
      sHat ∈ lbbdSubFeasStartSet I ∧ lbbdSubOptCmax I sHat = 18 ∧
      IsLBBDSubproblemFeasible I (masterLiftOneHot I sHat) σTheta ∧ makespan I σTheta = 18 ∧
      (∃ pTheta : StatePath I.diagram .off 0 .off I.horizon, IsFullFeasible I σTheta pTheta) ∧
      πCrit ≠ [] ∧ πCrit.Nodup ∧
      (∀ e : {j : Fin 5 // j ∈ energyTasksFinset I}, IsTightRFChain I σTheta e.1 ↔ e ∈ πCrit) ∧
      ¬ IsTightRFChain I σTheta 0 ∧
      (∀ (b : Fin 5) (ch : RFChain I σTheta 0 b), σTheta 0 + ch.duration + 2 ≤ makespan I σTheta) ∧
      (∀ (s' : {j : Fin 5 // j ∈ energyTasksFinset I} → ℕ)
        (h0 : (0 : Fin 5) ∈ energyTasksFinset I) (h1 : (1 : Fin 5) ∈ energyTasksFinset I),
        ((s' ⟨0, h0⟩ = sHat ⟨0, h0⟩ - 1 ∨ s' ⟨0, h0⟩ = sHat ⟨0, h0⟩ + 1) →
          s' ⟨1, h1⟩ = sHat ⟨1, h1⟩ → s' ∈ lbbdSubFeasStartSet I ∧ lbbdSubOptCmax I s' = 18) ∧
        (s' ⟨0, h0⟩ = sHat ⟨0, h0⟩ → s' ⟨1, h1⟩ = sHat ⟨1, h1⟩ - 1 →
          s' ∈ lbbdSubFeasStartSet I ∧ lbbdSubOptCmax I s' = 17) ∧
        (s' ⟨0, h0⟩ = sHat ⟨0, h0⟩ → s' ⟨1, h1⟩ = sHat ⟨1, h1⟩ + 1 →
          s' ∈ lbbdSubFeasStartSet I ∧ lbbdSubOptCmax I s' = 19)) ∧
      sAlt ∈ lbbdSubFeasStartSet I ∧ (∀ e ∈ πCrit, sAlt e = sHat e) ∧
      IsLBBDSubproblemFeasible I (masterLiftOneHot I sAlt) σAltFull ∧ makespan I σAltFull = 16 ∧
      (∃ pAlt : StatePath I.diagram .off 0 .off I.horizon, IsFullFeasible I σAltFull pAlt) ∧
      lbbdSubOptCmax I sAlt = 16 ∧ lbbdSubOptCmax I sAlt < lbbdSubOptCmax I sHat ∧
      ¬ SatisfiesCriticalPathOptCut πCrit (fun e ↦ sHat e - 1) (fun e ↦ I.procTime e.1)
          (lbbdSubOptCmax I sHat : ℝ) (oneHotOfStart sAlt) (lbbdSubOptCmax I sAlt : ℝ) ∧
      (let P : Set ({j : Fin 5 // j ∈ energyTasksFinset I} → ℕ → ℝ) :=
        {x | ∃ s₁ ∈ lbbdSubFeasStartSet I,
          ∀ e : {j : Fin 5 // j ∈ energyTasksFinset I}, ∀ i ∈ Finset.Icc 1 I.horizon,
            x e i = oneHotOfStart s₁ e i}
      let v : ({j : Fin 5 // j ∈ energyTasksFinset I} → ℕ → ℝ) → ℝ := by
        classical
        exact fun x ↦
          if hx : ∃ s₁ ∈ lbbdSubFeasStartSet I,
              ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i then
            (lbbdSubOptCmax I hx.choose : ℝ)
          else 0
      ¬ IsBendersCut P v
        (criticalPathOptCut πCrit (fun e ↦ sHat e - 1) (fun e ↦ I.procTime e.1)
          (lbbdSubOptCmax I sHat : ℝ))) := by
  let sHat : {j : Fin 5 // j ∈ energyTasksFinset refuteInstance} → ℕ :=
    fun e ↦ (![7, 10, 1, 1, 1] : Fin 5 → ℕ) e.1
  let sAlt : {j : Fin 5 // j ∈ energyTasksFinset refuteInstance} → ℕ :=
    fun e ↦ (![4, 10, 1, 1, 1] : Fin 5 → ℕ) e.1
  let σTheta : Fin 5 → ℕ := refuteSchedFwd 6 9
  let πCrit : List {j : Fin 5 // j ∈ energyTasksFinset refuteInstance} := [⟨1, by decide⟩]
  have hHat := refute_fwd_eq (σ₀ := 6) (σ₁ := 9) (s₁ := sHat) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hmkAlt : makespan refuteInstance refuteSchedAlt = 16 := by decide
  have hAlt := refute_subFeas_and_cmax refuteSchedAlt_isFSWS (s₁ := sAlt) rfl rfl
    (by rw [hmkAlt]; dsimp [sAlt]; decide)
  have hcAlt : lbbdSubOptCmax refuteInstance sAlt = 16 := hAlt.2.2.2.trans hmkAlt
  have hTight1 : IsTightRFChain refuteInstance σTheta 1 :=
    ⟨3, RFChain.cons (Or.inl (Or.inr (Or.inl rfl)))
      (RFChain.cons (Or.inr ⟨1, by decide, by decide, by decide⟩) (RFChain.nil 3)),
      by simp only [RFChain.isTight, Fin.isValue, and_true]; decide, by rw [hHat.2.2.2.1]; decide⟩
  have hNotTight0 : ¬ IsTightRFChain refuteInstance σTheta 0 := by
    rintro ⟨b, ch, htight, hmk⟩; have := refute_rfChain_duration_le ch
    have heq := RFChain.start_add_duration_eq_of_isTight htight
    change 6 + ch.duration = σTheta b + refuteInstance.procTime b at heq
    rw [hmk, hHat.2.2.2.1] at heq; have : refuteDurBound 0 = 10 := rfl; omega
  have hBound0 : ∀ (b : Fin 5) (ch : RFChain refuteInstance σTheta 0 b),
      σTheta 0 + ch.duration + 2 ≤ makespan refuteInstance σTheta := fun b ch ↦ by
    have := refute_rfChain_duration_le ch; rw [hHat.2.2.2.1]
    have : refuteDurBound 0 = 10 := rfl; change 6 + ch.duration + 2 ≤ 18; omega
  have hCutEval : criticalPathOptCut πCrit (fun e ↦ sHat e - 1)
      (fun e ↦ refuteInstance.procTime e.1) (lbbdSubOptCmax refuteInstance sHat : ℝ)
      (oneHotOfStart sAlt) = 18 := by
    rw [criticalPathOptCut_eq_of_agree (fun e he ↦ by
      rw [List.mem_singleton.mp he]; simp [sHat, sAlt, oneHotOfStart_apply]),
      hHat.2.2.2.2]; norm_num
  refine ⟨refuteInstance, sHat, sAlt, σTheta, refuteSchedAlt, πCrit, by decide,
    isAcyclicPrec_refute, ⟨0, by decide⟩, refute_energyTasks_req_zero, rfl,
    critWitnessDiagram_out, critWitnessDiagram_in, hHat.1, hHat.2.2.2.2, hHat.2.1,
    hHat.2.2.2.1, hHat.2.2.1, by decide, by decide, ?_, hNotTight0, hBound0, ?_,
    hAlt.1, fun e he ↦ by rw [List.mem_singleton.mp he]; rfl, hAlt.2.1, hmkAlt, hAlt.2.2.1,
    hcAlt, by rw [hHat.2.2.2.2, hcAlt]; decide, ?_, ?_⟩
  · intro ⟨j, hj⟩; fin_cases j <;> first
      | exact absurd hj (by decide)
      | exact ⟨fun h ↦ absurd h hNotTight0, fun h ↦ by simp [πCrit] at h⟩
      | exact ⟨fun _ ↦ by simp [πCrit], fun _ ↦ hTight1⟩
  · intro s' h0 h1
    let chk : ∀ (σ₀ σ₁ : ℕ), 3 ≤ σ₀ → 3 ≤ σ₁ → σ₀ + 1 ≤ σ₁ → σ₁ + 9 ≤ 20 → σ₁ + 9 ≤ σ₀ + 13 →
        s' ⟨0, h0⟩ = σ₀ + 1 → s' ⟨1, h1⟩ = σ₁ + 1 →
        s' ∈ lbbdSubFeasStartSet refuteInstance ∧ lbbdSubOptCmax refuteInstance s' = σ₁ + 9 :=
      fun σ₀ σ₁ a b c d e f g ↦ let r := refute_fwd_eq f g a b c d e; ⟨r.1, r.2.2.2.2⟩
    refine ⟨fun hs0 hs1 ↦ ?_, fun hs0 hs1 ↦ ?_, fun hs0 hs1 ↦ ?_⟩
    · rcases hs0 with hs0 | hs0
      · exact chk 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simpa [sHat] using hs0) (by simpa [sHat] using hs1)
      · exact chk 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simpa [sHat] using hs0) (by simpa [sHat] using hs1)
    · exact chk 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simpa [sHat] using hs0) (by simpa [sHat] using hs1)
    · exact chk 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simpa [sHat] using hs0) (by simpa [sHat] using hs1)
  · rw [satisfiesCriticalPathOptCut_iff, hCutEval, hcAlt]; norm_num
  · dsimp only; intro hcut
    have hle := (Optimization.isBendersCut_iff.mp hcut) (oneHotOfStart sAlt)
      ⟨sAlt, hAlt.1, fun _ _ _ ↦ rfl⟩
    rw [lbbdSubRecourse_eq refuteInstance hAlt.1 (fun _ _ _ ↦ rfl), hCutEval, hcAlt] at hle
    norm_num at hle

end ResourceFlowDAG

/-! ### 6. Critical-path optimality cut indexing erratum (`main_arxiv.tex:875, 881`) -/

section IndexingErratum

private def idxErrInstance : RCPSPTOUInstance (Fin 2) (Fin 1) where
  horizon := 10; energyCost := exampleCosts; energyRes := 0; cap := fun _ ↦ 1
  energyRes_cap := rfl; procTime := ![2, 1]; procTime_pos j := by fin_cases j <;> decide
  req := fun _ _ ↦ 1; prec := ∅; diagram := exampleDiagram

private lemma isAcyclicPrec_idxErr : IsAcyclicPrec (precRel idxErrInstance) := by
  intro u ⟨path⟩; cases path with | single h => exact h | cons h _ => exact h

private lemma idxErr_subFeas {σ₀ σ₁ : ℕ}
    {s₁ : {j : Fin 2 // j ∈ energyTasksFinset idxErrInstance} → ℕ}
    (hs0 : s₁ ⟨0, by decide⟩ = σ₀ + 1) (hs1 : s₁ ⟨1, by decide⟩ = σ₁ + 1)
    (h0 : 3 ≤ σ₀) (h1 : 3 ≤ σ₁) (h0hi : σ₀ + 4 ≤ 10) (h1hi : σ₁ + 3 ≤ 10)
    (hdisj : σ₀ + 2 ≤ σ₁ ∨ σ₁ + 1 ≤ σ₀) :
    s₁ ∈ lbbdSubFeasStartSet idxErrInstance ∧
      lbbdSubOptCmax idxErrInstance s₁ ≤ makespan idxErrInstance ![σ₀, σ₁] := by
  have hfsws : IsFSWSFeasible idxErrInstance ![σ₀, σ₁] := by
    rw [isFSWSFeasible_iff]
    refine ⟨⟨fun j ↦ by fin_cases j <;> simp [idxErrInstance] <;> omega,
      fun _ _ h ↦ False.elim h, fun k i _ ↦ ?_⟩, fun j _ ↦ ?_⟩
    · rw [activeTasksAt_def, Finset.sum_filter]; fin_cases k; rw [Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Order.add_one_le_iff, idxErrInstance,
        Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact sum_ite_le_one fun ⟨_, _⟩ ⟨_, _⟩ ↦ by omega
    · change (match (2 : WithTop ℕ) with | ⊤ => False | (t : ℕ) => 1 + t ≤ ![σ₀, σ₁] j) ∧
        (match (1 : WithTop ℕ) with
          | ⊤ => False | (t : ℕ) => ![σ₀, σ₁] j + idxErrInstance.procTime j + t + 1 ≤ 10)
      fin_cases j <;> simp [idxErrInstance] <;> omega
  obtain ⟨_, hfull⟩ := isFullFeasible_of_isFSWSFeasible ⟨(0 : Fin 2), by decide⟩ rfl rfl
    (T_up := 2) (T_down := 1) rfl rfl hfsws
  have hseq : (fun e : {j : Fin 2 // j ∈ energyTasksFinset idxErrInstance} ↦
      ![σ₀, σ₁] e.1 + 1) = s₁ := by funext ⟨j, _⟩; fin_cases j <;> [exact hs0.symm; exact hs1.symm]
  have hto := fullFeasible_to_lbbdSubFeas isAcyclicPrec_idxErr rfl
    critWitnessDiagram_out critWitnessDiagram_in hfull
  rw [hseq] at hto; exact ⟨hto.1, hto.2.2⟩

/-- **Indexing erratum on `\eqref{eq:optimality_cuts}` (`main_arxiv.tex:875, 881`)**:
(1) plugging unshifted 0-indexed `s₀ e = sHat e - 1` into 1-indexed `x_{j_k, \hat{t}}` breaks
exactness at `oneHotOfStart sHat` itself (`0 < 5` and `-1 < 5`), and (2) using 1-indexed `s₁` in
`criticalAnchor` (`s₁ + p` vs. `(s₁ - 1) + p`) cuts off valid `s₁Alt = ![5, 4]` from
`s₁Hat = ![5, 7]` (`7 > 6 = lbbdSubOptCmax`, whereas repaired `criticalPathOptCut` gives `≤ 6`). -/
theorem erratum_criticalPathOptCut_indexing :
    (∃ (I₀ : RCPSPTOUInstance (Fin 2) (Fin 1))
      (sHat₀ : {j : Fin 2 // j ∈ energyTasksFinset I₀} → ℕ)
      (π₁ π₂ : List {j : Fin 2 // j ∈ energyTasksFinset I₀}),
      0 < I₀.horizon ∧ IsAcyclicPrec (precRel I₀) ∧ sHat₀ ∈ lbbdSubFeasStartSet I₀ ∧
      lbbdSubOptCmax I₀ sHat₀ = 5 ∧ π₁ ≠ [] ∧ (∀ e, e ∈ π₂) ∧
      (let s₀ := fun e ↦ sHat₀ e - 1
       let cmax : ℝ := (lbbdSubOptCmax I₀ sHat₀ : ℝ)
       cmax - ∑ k : Fin π₁.length,
           (cmax - (criticalAnchor π₁ s₀ (fun e ↦ I₀.procTime e.1) k : ℝ)) *
             (1 - oneHotOfStart sHat₀ (π₁.get k) (s₀ (π₁.get k))) < cmax ∧
       cmax - ∑ k : Fin π₂.length,
           (cmax - (criticalAnchor π₂ s₀ (fun e ↦ I₀.procTime e.1) k : ℝ)) *
             (1 - oneHotOfStart sHat₀ (π₂.get k) (s₀ (π₂.get k))) < cmax)) ∧
    ∃ (I : RCPSPTOUInstance (Fin 2) (Fin 1))
      (s₁Hat s₁Alt : {j : Fin 2 // j ∈ energyTasksFinset I} → ℕ)
      (π : List {j : Fin 2 // j ∈ energyTasksFinset I}) (hLen : 1 < π.length),
      0 < I.horizon ∧ IsAcyclicPrec (precRel I) ∧ (energyTasksFinset I).Nonempty ∧
      s₁Hat ∈ lbbdSubFeasStartSet I ∧ s₁Alt ∈ lbbdSubFeasStartSet I ∧
      lbbdSubOptCmax I s₁Hat = 7 ∧ lbbdSubOptCmax I s₁Alt = 6 ∧
      criticalAnchor π s₁Hat (fun e ↦ I.procTime e.1) ⟨1, hLen⟩ = 7 ∧
      (lbbdSubOptCmax I s₁Alt : ℝ) <
        (lbbdSubOptCmax I s₁Hat : ℝ) - ∑ k : Fin π.length,
          ((lbbdSubOptCmax I s₁Hat : ℝ) -
            (criticalAnchor π s₁Hat (fun e ↦ I.procTime e.1) k : ℝ)) *
            (1 - oneHotOfStart s₁Alt (π.get k) (s₁Hat (π.get k))) ∧
      SatisfiesCriticalPathOptCut π (fun e ↦ s₁Hat e - 1) (fun e ↦ I.procTime e.1)
        (lbbdSubOptCmax I s₁Hat : ℝ) (oneHotOfStart s₁Alt) (lbbdSubOptCmax I s₁Alt : ℝ) := by
  refine ⟨?_, ?_⟩
  · let π₁ : List {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance} := [⟨0, by decide⟩]
    have hAll : ∀ e : {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance},
        e ∈ critWitnessPi := fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp [critWitnessPi]
    have h01 : critWitnessSHat ⟨0, by decide⟩ - 1 ≠ critWitnessSHat ⟨0, by decide⟩ := by decide
    have h11 : critWitnessSHat ⟨1, by decide⟩ - 1 ≠ critWitnessSHat ⟨1, by decide⟩ := by decide
    have hLenW : 1 < critWitnessPi.length := by decide
    have hB1 : criticalAnchor critWitnessPi (fun e ↦ critWitnessSHat e - 1)
        (fun e ↦ critWitnessInstance.procTime e.1) ⟨1, hLenW⟩ = 4 := by
      refine le_antisymm ?_ (le_criticalAnchor_of_lt (π := critWitnessPi)
        (s := fun e ↦ critWitnessSHat e - 1) (p := fun e ↦ critWitnessInstance.procTime e.1)
        (l := ⟨0, Nat.zero_lt_of_lt hLenW⟩) (k := ⟨1, hLenW⟩) Nat.zero_lt_one
        (by simp [critWitnessPi, critWitnessSHat, critWitnessInstance]))
      rw [criticalAnchor_def]; refine Finset.sup_le fun l hl ↦ ?_
      rw [show l = ⟨0, Nat.zero_lt_of_lt hLenW⟩ from
        Fin.ext (Nat.lt_one_iff.mp (Finset.mem_filter.mp hl).2.1)]; exact le_of_eq rfl
    have hSum1 : ∀ f : Fin π₁.length → ℝ, ∑ k : Fin π₁.length, f k = f ⟨0, by decide⟩ :=
      fun f ↦ Fin.sum_univ_one fun i : Fin 1 ↦ f ⟨i.1, i.2⟩
    have hSum2 : ∀ f : Fin critWitnessPi.length → ℝ,
        ∑ k : Fin critWitnessPi.length, f k = f ⟨0, Nat.zero_lt_of_lt hLenW⟩ + f ⟨1, hLenW⟩ :=
      fun f ↦ Fin.sum_univ_two fun i : Fin 2 ↦ f ⟨i.1, i.2⟩
    refine ⟨critWitnessInstance, critWitnessSHat, π₁, critWitnessPi, by decide,
      isAcyclicPrec_critWitness, critWitness_subFeas_cmax.1, critWitness_subFeas_cmax.2,
      by decide, hAll, ?_, ?_⟩
    · rw [critWitness_subFeas_cmax.2, hSum1, criticalAnchor_zero π₁ _ _ (k := ⟨0, by decide⟩) rfl]
      simp [π₁, oneHotOfStart_apply, h01]
    · rw [critWitness_subFeas_cmax.2, hSum2,
        criticalAnchor_zero critWitnessPi _ _ (k := ⟨0, Nat.zero_lt_of_lt hLenW⟩) rfl, hB1]
      simp [critWitnessPi, oneHotOfStart_apply, h01, h11]; norm_num
  · let s₁Hat : {j : Fin 2 // j ∈ energyTasksFinset idxErrInstance} → ℕ :=
      fun e ↦ (![5, 7] : Fin 2 → ℕ) e.1
    let s₁Alt : {j : Fin 2 // j ∈ energyTasksFinset idxErrInstance} → ℕ :=
      fun e ↦ (![5, 4] : Fin 2 → ℕ) e.1
    let π : List {j : Fin 2 // j ∈ energyTasksFinset idxErrInstance} :=
      [⟨0, by decide⟩, ⟨1, by decide⟩]
    have hHat := idxErr_subFeas (σ₀ := 4) (σ₁ := 6) (s₁ := s₁Hat) rfl rfl
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
    have hAlt := idxErr_subFeas (σ₀ := 4) (σ₁ := 3) (s₁ := s₁Alt) rfl rfl
      (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
    have hcHat : lbbdSubOptCmax idxErrInstance s₁Hat = 7 :=
      le_antisymm ((show makespan idxErrInstance ![4, 6] = 7 by decide) ▸ hHat.2)
        ((show (s₁Hat ⟨1, by decide⟩ - 1) + idxErrInstance.procTime 1 = 7 from rfl) ▸
          completion_le_lbbdSubOptCmax hHat.1 ⟨1, by decide⟩)
    have hcAlt : lbbdSubOptCmax idxErrInstance s₁Alt = 6 :=
      le_antisymm ((show makespan idxErrInstance ![4, 3] = 6 by decide) ▸ hAlt.2)
        ((show (s₁Alt ⟨0, by decide⟩ - 1) + idxErrInstance.procTime 0 = 6 from rfl) ▸
          completion_le_lbbdSubOptCmax hAlt.1 ⟨0, by decide⟩)
    have hLen : 1 < π.length := by decide
    have hAnc1 : criticalAnchor π s₁Hat (fun e ↦ idxErrInstance.procTime e.1) ⟨1, hLen⟩ = 7 :=
      le_antisymm (criticalAnchor_le_start π s₁Hat _ ⟨1, hLen⟩)
        (le_criticalAnchor_of_lt (π := π) (s := s₁Hat) (p := fun e ↦ idxErrInstance.procTime e.1)
          (l := ⟨0, Nat.zero_lt_of_lt hLen⟩) (k := ⟨1, hLen⟩) Nat.zero_lt_one
          (by simp [s₁Hat, π, idxErrInstance]))
    have hAnc1Rep : criticalAnchor π (fun e ↦ s₁Hat e - 1)
        (fun e ↦ idxErrInstance.procTime e.1) ⟨1, hLen⟩ = 6 := by
      refine le_antisymm ?_ (le_criticalAnchor_of_lt (π := π) (s := fun e ↦ s₁Hat e - 1)
        (p := fun e ↦ idxErrInstance.procTime e.1) (l := ⟨0, Nat.zero_lt_of_lt hLen⟩)
        (k := ⟨1, hLen⟩) Nat.zero_lt_one (by simp [s₁Hat, π, idxErrInstance]))
      rw [criticalAnchor_def]; refine Finset.sup_le fun l hl ↦ ?_
      rw [show l = ⟨0, Nat.zero_lt_of_lt hLen⟩ from
        Fin.ext (Nat.lt_one_iff.mp (Finset.mem_filter.mp hl).2.1)]; exact le_of_eq rfl
    have hSum : ∀ f : Fin π.length → ℝ,
        ∑ k : Fin π.length, f k = f ⟨0, Nat.zero_lt_of_lt hLen⟩ + f ⟨1, hLen⟩ :=
      fun f ↦ Fin.sum_univ_two fun i : Fin 2 ↦ f ⟨i.1, i.2⟩
    refine ⟨idxErrInstance, s₁Hat, s₁Alt, π, hLen, by decide, isAcyclicPrec_idxErr,
      ⟨0, by decide⟩, hHat.1, hAlt.1, hcHat, hcAlt, hAnc1, ?_, ?_⟩
    · rw [hcHat, hcAlt, hSum, criticalAnchor_zero π s₁Hat _ rfl, hAnc1]
      simp [π, s₁Hat, s₁Alt, oneHotOfStart_apply]; norm_num
    · rw [satisfiesCriticalPathOptCut_iff, criticalPathOptCut_apply, hcHat, hcAlt, hSum,
        criticalAnchor_zero π _ _ rfl, hAnc1Rep]
      simp [π, s₁Hat, s₁Alt, oneHotOfStart_apply]

end IndexingErratum

/-! ### 7. Joint-hypothesis critical-path LBBD convergence witness -/

section ConvergenceWitness

private def critWitnessPath59 :
    StatePath critWitnessInstance.diagram .off 0 .off critWitnessInstance.horizon :=
  (((((((StatePath.nil (D := exampleDiagram) .off 0).cons 1 exampleDiagram_transTime.1).cons
    2 exampleDiagram_transTime.2.1).cons 1 exampleDiagram_transTime.2.2.1).cons
    1 exampleDiagram_transTime.2.2.1).cons 1 exampleDiagram_transTime.2.2.2.2.2).cons
    1 exampleDiagram_transTime.1).cons 1 exampleDiagram_transTime.1

private lemma critWitnessPath59_props :
    IsFullFeasible critWitnessInstance ![3, 4] critWitnessPath59 ∧
      critWitnessPath59.energyCost critWitnessInstance.energyCost = 59 := by
  refine ⟨⟨(critWitness_isFSWS (t₁ := 4) le_rfl (by decide)).1,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun j _ i hi ↦ ?_⟩, ?_⟩
  · rw [Finset.mem_Icc] at hi; fin_cases j
    · have : i = 4 := by change 3 + 1 ≤ i ∧ i ≤ 3 + 1 at hi; omega
      subst this; rw [StatePath.isProcInterval_iff]; exact ⟨by decide, by decide, by decide⟩
    · have : i = 5 := by change 4 + 1 ≤ i ∧ i ≤ 4 + 1 at hi; omega
      subst this; rw [StatePath.isProcInterval_iff]; exact ⟨by decide, by decide, by decide⟩
  · dsimp only [critWitnessInstance, critWitnessPath59]; repeat rw [StatePath.energyCost_cons]
    rw [StatePath.energyCost_nil,
      show Finset.Icc (1 + 1) (1 + 2) = ({2, 3} : Finset ℕ) from by decide,
      Finset.sum_pair (by decide)]
    simp only [Nat.zero_add, Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton]
    let tc := fun {s s'} {p : ℕ} (h : exampleDiagram.transPower s s' = p) ↦
      TransitionDiagram.transPowerNat_coe exampleDiagram h
    rw [tc (p := 0) rfl, tc (p := 5) rfl, tc (p := 4) rfl, tc (p := 1) rfl,
      show exampleCosts 2 = 1 from rfl, show exampleCosts 3 = 2 from rfl,
      show exampleCosts 4 = 1 from rfl, show exampleCosts 5 = 6 from rfl,
      show exampleCosts 6 = 16 from rfl]; norm_num

private lemma critWitness_minDist_01 :
    minDist (precRel critWitnessInstance) critWitnessInstance.procTime 0 1 = (1 : WithTop ℕ) := by
  refine minDist_eq_coe_iff.mpr ⟨IsAncestor.of_prec rfl, ?_⟩
  have hmax0 : maxIntermediateTime (precRel critWitnessInstance)
      critWitnessInstance.procTime 0 1 = 0 := by
    rw [maxIntermediateTime_def]
    refine le_antisymm (csSup_le ⟨_, ⟨PrecPath.single rfl, rfl⟩⟩ ?_) (Nat.zero_le _)
    rintro _ ⟨pt, rfl⟩; cases pt with
    | single _ => simp
    | @cons _ w _ h rest =>
      have hw := (Prod.mk.inj (Set.mem_singleton_iff.mp h)).2
      subst hw; exact False.elim (isAcyclicPrec_critWitness 1 ⟨rest⟩)
  rw [hmax0, add_zero]; rfl

private lemma exampleCosts_nonneg {i : ℕ} (hi : i ∈ Finset.Icc 1 8) : 0 ≤ exampleCosts i := by
  rw [Finset.mem_Icc] at hi
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · first | exact (by norm_num : (0 : ℝ) ≤ 1) | exact (by norm_num : (0 : ℝ) ≤ 2) |
      exact (by norm_num : (0 : ℝ) ≤ 3) | exact (by norm_num : (0 : ℝ) ≤ 6) |
      exact (by norm_num : (0 : ℝ) ≤ 14) | exact (by norm_num : (0 : ℝ) ≤ 16)

private lemma critWitness_master_bounds
    {s' : {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance} → ℕ}
    (hs' : s' ∈ lbbdSubFeasStartSet critWitnessInstance) :
    lbbdMinMasterTEC critWitnessInstance critWitnessSHat ≤
        lbbdMinMasterTEC critWitnessInstance s' ∧
      5 ≤ lbbdSubOptCmax critWitnessInstance s' := by
  have h0 : (0 : Fin 2) ∈ energyTasksFinset critWitnessInstance := by decide
  have h1 : (1 : Fin 2) ∈ energyTasksFinset critWitnessInstance := by decide
  obtain ⟨z, hm⟩ := hs'.1.2
  have hnotWin : ∀ (j : Fin 2) (hj : j ∈ energyTasksFinset critWitnessInstance), s' ⟨j, hj⟩ ∉
      ilpStartTimeFinset critWitnessInstance ∪ ilpEndTimeFinset critWitnessInstance j := by
    intro j hj hmem
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      rw [masterLiftOneHot_apply critWitnessInstance s' hj i]; split_ifs <;> norm_num).mp
      (hm.2.2.2.2.2.2.1 j hj) (s' ⟨j, hj⟩) hmem
    rw [masterLiftOneHot_apply critWitnessInstance s' hj (s' ⟨j, hj⟩)] at hz; simp at hz
  have hs0_ge : 4 ≤ s' ⟨0, h0⟩ :=
    (not_mem_ilpStartTimeFinset_iff_of_coe (I := critWitnessInstance) (T_up := 2) rfl
      (hs'.1.1 ⟨0, h0⟩)).mp (not_or.mp (Finset.mem_union.not.mp (hnotWin 0 h0))).1
  have hs1_le : s' ⟨1, h1⟩ ≤ 6 := by
    have hle := (not_mem_ilpEndTimeFinset_iff_of_coe (I := critWitnessInstance) (T_down := 1) rfl
      (hs'.1.1 ⟨1, h1⟩)).mp (not_or.mp (Finset.mem_union.not.mp (hnotWin 1 h1))).2
    change s' ⟨1, h1⟩ + 1 + 1 ≤ 8 at hle; omega
  have hprec : s' ⟨0, h0⟩ + 1 ≤ s' ⟨1, h1⟩ := by
    have hp := hm.2.2.2.2.1 0 h0 1 h1 1 critWitness_minDist_01
    have heval : ∀ (j : Fin 2) (hj : j ∈ energyTasksFinset critWitnessInstance),
        ∑ t ∈ Finset.Icc 1 critWitnessInstance.horizon,
          (t : ℝ) * masterLiftOneHot critWitnessInstance s' j t = (s' ⟨j, hj⟩ : ℝ) := fun j hj ↦ by
      rw [Finset.sum_eq_single (s' ⟨j, hj⟩)]
      · rw [masterLiftOneHot_apply critWitnessInstance s' hj]; simp
      · intro i _ hne; rw [masterLiftOneHot_apply critWitnessInstance s' hj]; simp [hne]
      · intro hnot; exact absurd (hs'.1.1 ⟨j, hj⟩) hnot
    rw [heval 0 h0, heval 1 h1] at hp
    exact_mod_cast (by push_cast at hp; linarith : (s' ⟨0, h0⟩ : ℝ) + 1 ≤ (s' ⟨1, h1⟩ : ℝ))
  have hmk5 : 5 ≤ lbbdSubOptCmax critWitnessInstance s' := by
    have hc := completion_le_lbbdSubOptCmax hs' ⟨1, h1⟩
    change (s' ⟨1, h1⟩ - 1) + 1 ≤ lbbdSubOptCmax critWitnessInstance s' at hc; omega
  refine ⟨?_, hmk5⟩
  have htoHat := fullFeasible_to_lbbdSubFeas isAcyclicPrec_critWitness rfl
    critWitnessDiagram_out critWitnessDiagram_in critWitnessPath59_props.1
  have hseqHat : (fun e : {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance} ↦
      ![3, 4] e.1 + 1) = critWitnessSHat := by funext ⟨j, _⟩; fin_cases j <;> rfl
  rw [hseqHat, critWitnessPath59_props.2] at htoHat
  rcases (by omega : s' ⟨1, h1⟩ = 5 ∨ s' ⟨1, h1⟩ = 6) with hs1_5 | hs1_6
  · rw [show s' = critWitnessSHat from
      funext fun ⟨j, _⟩ ↦ by fin_cases j <;> [exact (by change s' ⟨0, h0⟩ = 4; omega); exact hs1_5]]
  · obtain ⟨z', hm', htec'⟩ := exists_master_tec_eq_min hs'.1; obtain ⟨σ', hsub'⟩ := hs'.2
    obtain ⟨p', hfull', hp'_cost⟩ :=
      isFullFeasible_of_master_and_subproblem (by decide) rfl hm' hsub'
    have hσ1 : σ' 1 + 1 = 6 := hs1_6 ▸ hsub'.2.2.2 1 h1 (s' ⟨1, h1⟩) (hs'.1.1 ⟨1, h1⟩)
      (by rw [masterLiftOneHot_apply critWitnessInstance s' h1]; simp)
    have hproc6 := hfull'.2.2.2 1 (by rw [mem_energyTasks_iff]; decide) 6
      (Finset.mem_Icc.mpr ⟨by omega, by change 6 ≤ σ' 1 + 1; omega⟩)
    rw [StatePath.isProcInterval_iff] at hproc6
    have h6_term : critWitnessInstance.energyCost 6 * (critWitnessInstance.diagram.transPowerNat
        (p'.transAt 6).1 (p'.transAt 6).2 : ℝ) = 64 := by
      rw [hproc6.2.2, TransitionDiagram.transPowerNat_coe _ rfl,
        show critWitnessInstance.energyCost 6 = 16 from rfl]; norm_num
    have h64 : 64 ≤ p'.energyCost critWitnessInstance.energyCost := by
      rw [StatePath.energyCost_eq_sum_intervals]; change 64 ≤ ∑ i ∈ Finset.Icc (0 + 1) 8, _
      rw [zero_add, ← h6_term]
      have hnonneg : ∀ i ∈ Finset.Icc 1 8, 0 ≤ critWitnessInstance.energyCost i *
          (critWitnessInstance.diagram.transPowerNat (p'.transAt i).1 (p'.transAt i).2 : ℝ) :=
        fun i hi ↦ mul_nonneg (exampleCosts_nonneg hi) (Nat.cast_nonneg _)
      exact Finset.single_le_sum hnonneg (by decide)
    linarith [htoHat.2.1, hp'_cost, htec']

/-- **Joint-hypothesis non-vacuity witness for critical-path LBBD convergence (`α < 1`)**:
instantiates all hypotheses of `rcpsp_lbbd_alpha_lt_one_criticalPath_finite_optimal` on
`critWitnessInstance` (`Fin 2`, `Fin 1`, `horizon = 8`, `α = 3 / 4`, `lbTEC = 1`, `lbRCPSP = 5`)
using the all-energy fallback `π t = critWitnessPi` (`main_arxiv.tex:885`), with `q 0 = 0 < 5`
triggering `hCritCut` non-vacuously via `isBendersCut_criticalPathOptCut_rcpsp_allEnergy`. -/
theorem exists_rcpsp_lbbd_criticalPath_convergence_witness :
    ∃ (I : RCPSPTOUInstance (Fin 2) (Fin 1))
      (s : ℕ → {j : Fin 2 // j ∈ energyTasksFinset I} → ℕ) (q : ℕ → ℝ)
      (π : ℕ → List {j : Fin 2 // j ∈ energyTasksFinset I}),
      0 < I.horizon ∧ IsAcyclicPrec (precRel I) ∧ I.diagram.transTime .proc .proc = (1 : ℕ) ∧
      (∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc) ∧
      (∀ s', I.diagram.transTime s' .off ≠ ⊤ → s' = .off ∨ s' = .proc) ∧
      (energyTasksFinset I).Nonempty ∧
      (∀ t, ∀ e : {j : Fin 2 // j ∈ energyTasksFinset I}, e ∈ π t) ∧
      q 0 < (lbbdSubOptCmax I (s 0) : ℝ) ∧ (∀ t, s t ∈ lbbdMasterStartSet I) ∧
      (∀ t, ∀ s' ∈ lbbdSubFeasStartSet I,
        (3 / 4 : ℝ) * (1 / 1) * lbbdMinMasterTEC I (s t) + (1 - (3 / 4 : ℝ)) * (1 / 5) * q t ≤
          (3 / 4 : ℝ) * (1 / 1) * lbbdMinMasterTEC I s' +
            (1 - (3 / 4 : ℝ)) * (1 / 5) * (lbbdSubOptCmax I s' : ℝ)) ∧
      (∀ t, s t ∉ lbbdSubFeasStartSet I → ∀ u, t < u →
        (∃ Inf : Finset {j : Fin 2 // j ∈ energyTasksFinset I}, Inf.Nonempty ∧
          SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
        SatisfiesNoGoodCut I.horizon (oneHotOfStart (s t)) (oneHotOfStart (s u))) ∧
      (∀ t, s t ∈ lbbdSubFeasStartSet I → q t < (lbbdSubOptCmax I (s t) : ℝ) → ∀ u, t < u →
        SatisfiesCriticalPathOptCut (π t) (fun e ↦ s t e - 1) (fun e ↦ I.procTime e.1)
          (lbbdSubOptCmax I (s t) : ℝ) (oneHotOfStart (s u)) (q u)) ∧
      ((lbbdMasterStartSet I).ncard ≤ I.horizon ^ (energyTasksFinset I).card ∧
        ∃ T ≤ (lbbdMasterStartSet I).ncard,
          s T ∈ lbbdSubFeasStartSet I ∧ (lbbdSubOptCmax I (s T) : ℝ) ≤ q T ∧
          ∃ (σStar : Fin 2 → ℕ) (pStar : StatePath I.diagram .off 0 .off I.horizon),
            IsFullFeasible I σStar pStar ∧
            ∀ (σ' : Fin 2 → ℕ) (p' : StatePath I.diagram .off 0 .off I.horizon),
              IsFullFeasible I σ' p' →
                combinedObj (3 / 4 : ℝ) 1 5 (pStar.energyCost I.energyCost) (makespan I σStar) ≤
                  combinedObj (3 / 4 : ℝ) 1 5 (p'.energyCost I.energyCost) (makespan I σ')) := by
  have hsHat := critWitness_subFeas_cmax.1; have hcmax := critWitness_subFeas_cmax.2
  let s := fun _ : ℕ ↦ critWitnessSHat
  let q : ℕ → ℝ := fun t ↦ if t = 0 then 0 else 5
  let π := fun _ : ℕ ↦ critWitnessPi
  have hAll : ∀ t, ∀ e : {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance}, e ∈ π t :=
    fun _ ⟨j, hj⟩ ↦ by fin_cases j <;> simp [π, critWitnessPi]
  have hIterMem : ∀ t, s t ∈ lbbdMasterStartSet critWitnessInstance := fun _ ↦ hsHat.1
  have hMasterMin : ∀ t, ∀ s' ∈ lbbdSubFeasStartSet critWitnessInstance,
      (3 / 4 : ℝ) * (1 / 1) * lbbdMinMasterTEC critWitnessInstance (s t) +
        (1 - (3 / 4 : ℝ)) * (1 / 5) * q t ≤
        (3 / 4 : ℝ) * (1 / 1) * lbbdMinMasterTEC critWitnessInstance s' +
          (1 - (3 / 4 : ℝ)) * (1 / 5) * (lbbdSubOptCmax critWitnessInstance s' : ℝ) := by
    intro t s' hs'; obtain ⟨htec_le, hmk_ge⟩ := critWitness_master_bounds hs'
    have : (5 : ℝ) ≤ (lbbdSubOptCmax critWitnessInstance s' : ℝ) := by exact_mod_cast hmk_ge
    have hq_le : q t ≤ (lbbdSubOptCmax critWitnessInstance s' : ℝ) := by
      dsimp only [q]; split_ifs <;> linarith
    dsimp only [s]; nlinarith
  have hFeasCut : ∀ t, s t ∉ lbbdSubFeasStartSet critWitnessInstance → ∀ u, t < u →
      (∃ Inf : Finset {j : Fin 2 // j ∈ energyTasksFinset critWitnessInstance}, Inf.Nonempty ∧
        SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut critWitnessInstance.horizon
        (oneHotOfStart (s t)) (oneHotOfStart (s u)) := fun _ hnot ↦ absurd hsHat hnot
  have hCritCut : ∀ t, s t ∈ lbbdSubFeasStartSet critWitnessInstance →
      q t < (lbbdSubOptCmax critWitnessInstance (s t) : ℝ) → ∀ u, t < u →
      SatisfiesCriticalPathOptCut (π t) (fun e ↦ s t e - 1)
        (fun e ↦ critWitnessInstance.procTime e.1)
        (lbbdSubOptCmax critWitnessInstance (s t) : ℝ) (oneHotOfStart (s u)) (q u) := by
    intro t _ _ u htu
    have hb := isBendersCut_criticalPathOptCut_rcpsp_allEnergy critWitnessInstance hsHat
      (π t) (hAll t)
    have hle := (Optimization.isBendersCut_iff.mp hb) (oneHotOfStart (s u))
      ⟨s u, hsHat, fun _ _ _ ↦ rfl⟩
    rw [lbbdSubRecourse_eq critWitnessInstance hsHat (fun _ _ _ ↦ rfl), hcmax] at hle
    have hqu : q u = 5 := by dsimp only [q]; rw [ite_eq_right_iff]; intro h; omega
    rw [satisfiesCriticalPathOptCut_iff, hqu]; simpa [s, hcmax] using hle
  have hConv := rcpsp_lbbd_alpha_lt_one_criticalPath_finite_optimal critWitnessInstance (by decide)
    isAcyclicPrec_critWitness rfl critWitnessDiagram_out critWitnessDiagram_in
    (α := (3 / 4 : ℝ)) (lbTEC := 1) (lbRCPSP := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hIterMem hMasterMin hFeasCut hCritCut
  refine ⟨critWitnessInstance, s, q, π, by decide, isAcyclicPrec_critWitness, rfl,
    critWitnessDiagram_out, critWitnessDiagram_in, ⟨0, by decide⟩, hAll,
    by dsimp only [q]; rw [hcmax]; norm_num, hIterMem, hMasterMin, hFeasCut, hCritCut, hConv⟩

end ConvergenceWitness

end Papers.arxiv_2601_06542
