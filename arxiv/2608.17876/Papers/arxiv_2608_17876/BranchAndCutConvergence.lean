module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, "Exact and Heuristic Methods
   for $\Gamma$-Robust Min-Max Problems", arXiv:2608.17876, https://arxiv.org/abs/2608.17876.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17876.BranchAndCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch-and-Cut Solver and Finite Global Convergence (Section 2, Algorithm 1 & Theorem 1)

Formalization of Algorithm 1 and Theorem 1 of Yasmine Beck,
*Exact and Heuristic Methods for $\Gamma$-Robust Min-Max Problems* (`arXiv:2608.17876`),
establishing termination, tree-size and cut-count bounds, and exact global optimality on
`\eqref{eq:rob-min-max-epi}` under standard Lean axioms.

## Main declarations

- `GammaRobustMinMaxProblem.bncRun`: top-level branch-and-cut solver starting from
  `P.rootOmega ηMinus` inside an enclosing integer box `nodeBox nC nD ℓ₀ u₀`.
- `GammaRobustMinMaxProblem.theorem_1_bnc_finite_optimal`: finite node-count and cut-count bounds
  together with exact global optimality on `P.epiFeasibleSet Γ`.
- `GammaRobustMinMaxProblem.theorem_1_bnc_pure_branch_default_eta`: pure-branching specialization
  (`mipBudget = 0`, identity `mipCut`) using `defaultEtaLowerBound P.f P.Δf`.

## Source correspondence

Corresponds to Section 2, Algorithm 1, and
Theorem 1 of `exact-heuristic-gamma-robust-min-max.tex`.

## Formalization Notes

Theorem 1 is formalized with explicit hypotheses for rational upper-level constraints `(A, a)`,
branch-return control flow at Algorithm 1 Line 8, branching linking coordinates to box boundaries
prior to `bilevelBoundaryCut`, and a bounded per-node MIP cut budget `mipBudget`.
-/

namespace Papers.arxiv_2608_17876

public section

open Optimization
open scoped Matrix

namespace GammaRobustMinMaxProblem

variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)

private abbrev BncPt (nC nD : ℕ) := ((Fin nC ⊕ Fin nD) → ℝ) × ℝ
private abbrev MipCutOp (nC nD : ℕ) :=
  (Fin nD → ℤ) → (Fin nD → ℤ) → Set (BncPt nC nD) → Set (BncPt nC nD)

private noncomputable def bncOptNode (hcomp : IsCompact P.contFeasUpper) {ηMinus : ℝ}
    {Ω : Set (BncPt nC nD)} (h : IsClosed Ω ∧ Ω ⊆ P.rootOmega ηMinus ∧ Ω.Nonempty) :
    BncPt nC nD :=
  Classical.choose (P.exists_isMinOn_masterObj_of_closed_subset hcomp h.2.2 h.1 h.2.1)

private lemma bncOptNode_spec (hcomp : IsCompact P.contFeasUpper) {ηMinus : ℝ}
    {Ω : Set (BncPt nC nD)} (h : IsClosed Ω ∧ Ω ⊆ P.rootOmega ηMinus ∧ Ω.Nonempty) :
    P.bncOptNode hcomp h ∈ Ω ∧ IsMinOn P.masterObj Ω (P.bncOptNode hcomp h) :=
  Classical.choose_spec (P.exists_isMinOn_masterObj_of_closed_subset hcomp h.2.2 h.1 h.2.1)

private def isBncDom (p : BncPt nC nD) : Option (BncPt nC nD) → Prop
  | none => False
  | some q => P.masterObj q ≤ P.masterObj p

private lemma isBncDom_trans_le {p q : BncPt nC nD} {inc : Option (BncPt nC nD)}
    (hdom : P.isBncDom q inc) (hle : P.masterObj q ≤ P.masterObj p) : P.isBncDom p inc := by
  cases inc with | none => exact False.elim hdom | some _ => exact hdom.trans hle

private noncomputable def updateBncInc (inc : Option (BncPt nC nD)) (q : BncPt nC nD) :
    Option (BncPt nC nD) :=
  match inc with
  | none => some q
  | some q₀ => @ite _ (P.masterObj q < P.masterObj q₀) (Classical.propDecidable _) (some q)
    (some q₀)

private lemma updateBncInc_le_right (inc : Option (BncPt nC nD)) (q : BncPt nC nD) :
    P.isBncDom q (P.updateBncInc inc q) := by
  cases inc with
  | none => exact le_rfl
  | some q₀ =>
    dsimp only [updateBncInc]
    split_ifs with hlt <;> [exact le_rfl; exact le_of_not_gt hlt]

private def incMonoBnc : Option (BncPt nC nD) → Option (BncPt nC nD) → Prop
  | none, _ => True | some _, none => False | some a, some b => P.masterObj b ≤ P.masterObj a

private lemma incMonoBnc_refl (inc : Option (BncPt nC nD)) : P.incMonoBnc inc inc := by
  cases inc <;> simp [incMonoBnc]

private lemma incMonoBnc_trans {a b c : Option (BncPt nC nD)}
    (hab : P.incMonoBnc a b) (hbc : P.incMonoBnc b c) : P.incMonoBnc a c :=
  match a, b, c with
  | none, _, _ => trivial | some _, none, _ => False.elim hab
  | some _, some _, none => False.elim hbc | some _, some _, some _ => hbc.trans hab

private lemma isBncDom_of_incMonoBnc {a b : Option (BncPt nC nD)} {p : BncPt nC nD}
    (hdom : P.isBncDom p a) (hab : P.incMonoBnc a b) : P.isBncDom p b :=
  match a, b with
  | none, _ => False.elim hdom | some _, none => False.elim hab | some _, some _ => hab.trans hdom

private lemma updateBncInc_mono (inc : Option (BncPt nC nD)) (q : BncPt nC nD) :
    P.incMonoBnc inc (P.updateBncInc inc q) := by
  cases inc with
  | none => trivial
  | some q₀ => dsimp only [updateBncInc]; split_ifs with hlt <;> [exact hlt.le; exact le_rfl]

private def incValidBnc (Γ : ℕ) : Option (BncPt nC nD) → Prop
  | none => True | some q => q ∈ P.epiFeasibleSet Γ

private lemma incValidBnc_update {Γ : ℕ} {inc : Option (BncPt nC nD)} {q : BncPt nC nD}
    (hinc : P.incValidBnc Γ inc) (hq : q ∈ P.epiFeasibleSet Γ) :
    P.incValidBnc Γ (P.updateBncInc inc q) := by
  cases inc with | none => exact hq | some q₀ => dsimp only [updateBncInc]; split_ifs <;> assumption

private lemma bncMeas_lt_of_sum_lt {b c₁ c₂ k₁ k₂ r₁ r₂ : ℕ} (hsum : c₁ + k₁ < c₂ + k₂) :
    (b + 1) * (c₁ + k₁) + min r₁ b < (b + 1) * (c₂ + k₂) + min r₂ b := by
  have hmul : (b + 1) * (c₁ + k₁ + 1) ≤ (b + 1) * (c₂ + k₂) := Nat.mul_le_mul_left _ hsum
  calc (b + 1) * (c₁ + k₁) + min r₁ b < (b + 1) * (c₁ + k₁) + (b + 1) := by omega
    _ = (b + 1) * (c₁ + k₁ + 1) := by ring
    _ ≤ (b + 1) * (c₂ + k₂) + min r₂ b := hmul.trans (Nat.le_add_right _ _)

private lemma bncMeas_lt_of_rem_lt {b s r₁ r₂ : ℕ} (hr : r₁ < r₂) (hr₂ : r₂ ≤ b) :
    (b + 1) * s + min r₁ b < (b + 1) * s + min r₂ b := by
  rw [min_eq_left (by omega : r₁ ≤ b), min_eq_left hr₂]; omega

private lemma sdiff_insert_card_lt {α : Type*} [DecidableEq α] {pool vis : Finset α} {z : α}
    (hzP : z ∈ pool) (hzV : z ∉ vis) : (pool \ insert z vis).card < (pool \ vis).card :=
  Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (fun _ hx ↦ let ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
      Finset.mem_sdiff.mpr ⟨h1, fun h ↦ h2 (Finset.mem_insert_of_mem h)⟩) |>.mpr
    ⟨z, Finset.mem_sdiff.mpr ⟨hzP, hzV⟩,
      fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)⟩)

private lemma bncMeas_upper_lt {nC nD : ℕ} {α : Type*} [DecidableEq α]
    {linkingPool visited : Finset α} {mipBudget mipRem : ℕ} {ℓ u : Fin nD → ℤ}
    {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : x ∈ nodeBox nC nD ℓ u) {j : Fin nD}
    (h1 : (ℓ j : ℝ) < x (Sum.inr j)) (h2 : x (Sum.inr j) < (u j : ℝ)) :
    (mipBudget + 1) * ((Finset.Icc ℓ (Function.update u j ⌊x (Sum.inr j)⌋)).card +
        (linkingPool \ visited).card) + min mipBudget mipBudget <
      (mipBudget + 1) * ((Finset.Icc ℓ u).card + (linkingPool \ visited).card) +
        min mipRem mipBudget :=
  bncMeas_lt_of_sum_lt (Nat.add_lt_add_right (card_Icc_update_upper_lt_of_lt
    (fun k ↦ Int.cast_le.mp ((hx k).1.trans (hx k).2)) h1 h2) _)

private lemma bncMeas_lower_succ_lt {nC nD : ℕ} {α : Type*} [DecidableEq α]
    {linkingPool visited : Finset α} {mipBudget mipRem : ℕ} {ℓ u : Fin nD → ℤ}
    {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : x ∈ nodeBox nC nD ℓ u) {j : Fin nD}
    (h1 : (ℓ j : ℝ) < x (Sum.inr j)) :
    (mipBudget + 1) * ((Finset.Icc (Function.update ℓ j (⌊x (Sum.inr j)⌋ + 1)) u).card +
        (linkingPool \ visited).card) + min mipBudget mipBudget <
      (mipBudget + 1) * ((Finset.Icc ℓ u).card + (linkingPool \ visited).card) +
        min mipRem mipBudget :=
  bncMeas_lt_of_sum_lt (Nat.add_lt_add_right (card_Icc_update_lower_succ_lt_of_lt
    (fun k ↦ Int.cast_le.mp ((hx k).1.trans (hx k).2)) h1) _)

private noncomputable def bncStepAux (hcomp : IsCompact P.contFeasUpper)
    (I : Set (Fin nC ⊕ Fin nD)) [DecidableEq (I → ℝ)] (linkingPool : Finset (I → ℝ))
    (mipCut : MipCutOp nC nD) (mipBudget Γ : ℕ) (ηMinus : ℝ) (ℓ u : Fin nD → ℤ)
    (Ω : Set (BncPt nC nD)) (visited : Finset (I → ℝ)) (mipRem : ℕ) (inc : Option (BncPt nC nD)) :
    BncTree nC nD × Option (BncPt nC nD) :=
  let Ωbox := Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ)
  @dite _ (IsClosed Ωbox ∧ Ωbox ⊆ P.rootOmega ηMinus ∧ Ωbox.Nonempty) (Classical.propDecidable _)
    (fun hΩ ↦
      let pk := P.bncOptNode hcomp hΩ; let xk := pk.1; let ηk := pk.2
      @ite _ (P.isBncDom pk inc) (Classical.propDecidable _) (.prunedByBound, inc)
        (@dite _ (xk ∈ P.feasUpper) (Classical.propDecidable _)
          (fun _ ↦
            let robk := (leeKwonIndexSet nY Γ).sup' (leeKwonIndexSet_nonempty nY Γ)
              fun ℓ' ↦ P.subprobValFun Γ ℓ' xk
            let inc' := P.updateBncInc inc (xk, robk)
            @ite _ (robk ≤ ηk) (Classical.propDecidable _) (.bilevelOptimal xk ηk, inc')
              (@dite _ (∃ j ∈ linkingIntCoords nC nD I,
                  (ℓ j : ℝ) < xk (Sum.inr j) ∧ xk (Sum.inr j) < (u j : ℝ))
                (Classical.propDecidable _)
                (fun hInt ↦
                  let j := Classical.choose hInt; let zj : ℤ := ⌊xk (Sum.inr j)⌋
                  let resL := bncStepAux hcomp I linkingPool mipCut mipBudget Γ ηMinus
                    ℓ (Function.update u j zj) Ωbox visited mipBudget inc'
                  let resR := bncStepAux hcomp I linkingPool mipCut mipBudget Γ ηMinus
                    (Function.update ℓ j (zj + 1)) u Ωbox visited mipBudget resL.2
                  (.branch j resL.1 resR.1, resR.2))
                (fun _ ↦
                  let zI : I → ℝ := fun i ↦ xk i.1
                  @dite _ (zI ∈ linkingPool ∧ zI ∉ visited ∧ mipRem ≤ mipBudget)
                    (Classical.propDecidable _)
                    (fun _ ↦
                      let Ω' := Ωbox ∩ bilevelBoundaryCut I ℓ u xk robk ηMinus
                      let res := bncStepAux hcomp I linkingPool mipCut mipBudget Γ ηMinus
                        ℓ u Ω' (insert zI visited) mipBudget inc'
                      (.bilevelCutStep res.1, res.2))
                    (fun _ ↦ (.bilevelOptimal xk ηk, inc')))))
          (fun _ ↦
            @dite _ (0 < mipRem ∧ mipRem ≤ mipBudget) (Classical.propDecidable _)
              (fun _ ↦
                let res := bncStepAux hcomp I linkingPool mipCut mipBudget Γ ηMinus
                  ℓ u (mipCut ℓ u Ωbox) visited (mipRem - 1) inc
                (.mipCutStep res.1, res.2))
              (fun _ ↦
                @dite _ (∃ j : Fin nD, ¬ ∃ z : ℤ, (z : ℝ) = xk (Sum.inr j))
                  (Classical.propDecidable _)
                  (fun hfrac ↦
                    let j := Classical.choose hfrac
                    let resL := bncStepAux hcomp I linkingPool mipCut mipBudget Γ ηMinus
                      ℓ (Function.update u j ⌊xk (Sum.inr j)⌋) Ωbox visited mipBudget inc
                    let resR := bncStepAux hcomp I linkingPool mipCut mipBudget Γ ηMinus
                      (Function.update ℓ j ⌈xk (Sum.inr j)⌉) u Ωbox visited mipBudget resL.2
                    (.branch j resL.1 resR.1, resR.2))
                  (fun _ ↦ (.infeasible, inc))))))
    (fun _ ↦ (.infeasible, inc))
termination_by
  (mipBudget + 1) * ((Finset.Icc ℓ u).card + (linkingPool \ visited).card) + min mipRem mipBudget
decreasing_by
  · exact bncMeas_upper_lt (P.bncOptNode_spec hcomp hΩ).1.2.1
      (Classical.choose_spec hInt).2.1 (Classical.choose_spec hInt).2.2
  · exact bncMeas_lower_succ_lt (P.bncOptNode_spec hcomp hΩ).1.2.1 (Classical.choose_spec hInt).2.1
  · rename_i hcut
    exact bncMeas_lt_of_sum_lt (Nat.add_lt_add_left (sdiff_insert_card_lt hcut.1 hcut.2.1) _)
  · rename_i hmip; exact bncMeas_lt_of_rem_lt (by omega) hmip.2
  · exact bncMeas_lt_of_sum_lt (Nat.add_lt_add_right (card_Icc_update_floor_lt
      (nodeBox_Icc_mem (P.bncOptNode_spec hcomp hΩ).1.2.1) (Classical.choose_spec hfrac)) _)
  · exact bncMeas_lt_of_sum_lt (Nat.add_lt_add_right (card_Icc_update_ceil_lt
      (nodeBox_Icc_mem (P.bncOptNode_spec hcomp hΩ).1.2.1) (Classical.choose_spec hfrac)) _)

private lemma epi_nodeBox_update_left {Γ : ℕ} {ℓ u : Fin nD → ℤ} {r : ℝ} {j : Fin nD}
    {Ωbox : Set (BncPt nC nD)}
    (hΩ : P.epiFeasibleSet Γ ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ) ⊆ Ωbox) (hr : r ≤ (u j : ℝ)) :
    P.epiFeasibleSet Γ ∩ (nodeBox nC nD ℓ (Function.update u j ⌊r⌋) ×ˢ Set.univ) ⊆ Ωbox := by
  intro q hq; refine hΩ ⟨hq.1, ⟨fun k ↦ ?_, trivial⟩⟩
  by_cases hkj : k = j
  · subst hkj; exact ⟨(hq.2.1 k).1, (by simpa using (hq.2.1 k).2 : q.1 (Sum.inr k) ≤ ⌊r⌋).trans
      ((Int.floor_le r).trans hr)⟩
  · simpa [hkj] using hq.2.1 k

private lemma epi_nodeBox_update_right {Γ : ℕ} {ℓ u : Fin nD → ℤ} {b : ℤ} {j : Fin nD}
    {Ωbox : Set (BncPt nC nD)}
    (hΩ : P.epiFeasibleSet Γ ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ) ⊆ Ωbox) (hb : ℓ j ≤ b) :
    P.epiFeasibleSet Γ ∩ (nodeBox nC nD (Function.update ℓ j b) u ×ˢ Set.univ) ⊆ Ωbox := by
  intro q hq; refine hΩ ⟨hq.1, ⟨fun k ↦ ?_, trivial⟩⟩
  by_cases hkj : k = j
  · subst hkj; exact ⟨(Int.cast_le.mpr hb).trans (by simpa using (hq.2.1 k).1), (hq.2.1 k).2⟩
  · simpa [hkj] using hq.2.1 k

private noncomputable def bncMeas {nD : ℕ} {α : Type*} [DecidableEq α]
    (linkingPool : Finset α) (mipBudget : ℕ) (ℓ u : Fin nD → ℤ)
    (visited : Finset α) (mipRem : ℕ) : ℕ :=
  (mipBudget + 1) * ((Finset.Icc ℓ u).card + (linkingPool \ visited).card) + min mipRem mipBudget

private lemma cutCount_le_nodeCount_mul {nC nD P B K r : ℕ} {t : BncTree nC nD}
    (hK : K ≤ P) (hr : r ≤ B)
    (ht : t.cutCount ≤ (t.nodeCount - 1) * (P * (B + 1) + B) + K * (B + 1) + r) :
    t.cutCount ≤ t.nodeCount * (P * (B + 1) + B) := by
  have hKR : K * (B + 1) + r ≤ P * (B + 1) + B := Nat.add_le_add (Nat.mul_le_mul_right _ hK) hr
  have hsub : (t.nodeCount - 1 + 1) * (P * (B + 1) + B) = t.nodeCount * (P * (B + 1) + B) := by
    rw [Nat.sub_add_cancel t.one_le_nodeCount]
  nlinarith

private lemma bncTree_branch_cutCount_le {nC nD P B K1 K2 r1 r2 : ℕ} {j : Fin nD}
    {tL tR : BncTree nC nD} (hK1 : K1 ≤ P) (hK2 : K2 ≤ P) (hr1 : r1 ≤ B) (hr2 : r2 ≤ B)
    (hL : tL.cutCount ≤ (tL.nodeCount - 1) * (P * (B + 1) + B) + K1 * (B + 1) + r1)
    (hR : tR.cutCount ≤ (tR.nodeCount - 1) * (P * (B + 1) + B) + K2 * (B + 1) + r2)
    (K rem : ℕ) :
    (BncTree.branch j tL tR).cutCount ≤
      ((BncTree.branch j tL tR).nodeCount - 1) * (P * (B + 1) + B) + K * (B + 1) + rem := by
  rw [BncTree.cutCount_branch, BncTree.nodeCount_branch]
  have hnode : 1 + tL.nodeCount + tR.nodeCount - 1 = tL.nodeCount + tR.nodeCount := by omega
  have hL' := cutCount_le_nodeCount_mul hK1 hr1 hL
  have hR' := cutCount_le_nodeCount_mul hK2 hr2 hR
  rw [hnode]; nlinarith

private lemma card_sdiff_insert_add_one {α : Type*} [DecidableEq α] {pool vis : Finset α}
    {z : α} (hzP : z ∈ pool) (hzV : z ∉ vis) :
    (pool \ insert z vis).card + 1 = (pool \ vis).card := by
  have hsub : pool \ vis = insert z (pool \ insert z vis) := by
    ext w; simp only [Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨hP, hV⟩ ↦ by_cases (fun h : w = z ↦ Or.inl h)
      (fun h ↦ Or.inr ⟨hP, fun h1 ↦ h1.elim h hV⟩),
      fun h ↦ h.elim (fun h ↦ h ▸ ⟨hzP, hzV⟩) fun ⟨hP, hI⟩ ↦ ⟨hP, fun h1 ↦ hI (Or.inr h1)⟩⟩
  rw [hsub, Finset.card_insert_of_notMem]; simp

private lemma card_Icc_update_split_le {nD : ℕ} {ℓ u : Fin nD → ℤ} {j : Fin nD} {b : ℤ}
    (hle : ℓ ≤ u) (hℓ : ℓ j ≤ b) (hu : b + 1 ≤ u j) :
    1 ≤ (Finset.Icc ℓ (Function.update u j b)).card ∧
      1 ≤ (Finset.Icc (Function.update ℓ j (b + 1)) u).card ∧
      (Finset.Icc ℓ (Function.update u j b)).card +
        (Finset.Icc (Function.update ℓ j (b + 1)) u).card ≤ (Finset.Icc ℓ u).card := by
  have hL : ℓ ≤ Function.update u j b := fun k ↦ by by_cases h : k = j <;> simp [h, hℓ, hle k]
  have hR : Function.update ℓ j (b + 1) ≤ u := fun k ↦ by by_cases h : k = j <;> simp [h, hu, hle k]
  have hdisj : Disjoint (Finset.Icc ℓ (Function.update u j b))
      (Finset.Icc (Function.update ℓ j (b + 1)) u) := Finset.disjoint_left.mpr fun z hzL hzR ↦ by
    have h1 : z j ≤ b := by simpa using (Finset.mem_Icc.mp hzL).2 j
    have h2 : b + 1 ≤ z j := by simpa using (Finset.mem_Icc.mp hzR).1 j
    omega
  have hunion : Finset.Icc ℓ (Function.update u j b) ∪
      Finset.Icc (Function.update ℓ j (b + 1)) u ⊆ Finset.Icc ℓ u := by
    intro z hz; rcases Finset.mem_union.mp hz with hzL | hzR
    · obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hzL; refine Finset.mem_Icc.mpr ⟨hz1, fun k ↦ ?_⟩
      by_cases h : k = j
      · subst h; exact (by simpa using hz2 k : z k ≤ b).trans (by omega)
      · simpa [h] using hz2 k
    · obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hzR; refine Finset.mem_Icc.mpr ⟨fun k ↦ ?_, hz2⟩
      by_cases h : k = j
      · subst h; exact (by omega : ℓ k ≤ b + 1).trans (by simpa using hz1 k)
      · simpa [h] using hz1 k
  refine ⟨Finset.one_le_card.mpr (Finset.nonempty_Icc.mpr hL),
    Finset.one_le_card.mpr (Finset.nonempty_Icc.mpr hR), ?_⟩
  rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hunion

private lemma nat_branch_nodeCount_le {cL cR C nL nR : ℕ} (h1L : 1 ≤ cL) (h1R : 1 ≤ cR)
    (hsum : cL + cR ≤ C) (hnL : nL ≤ max 1 (2 * cL - 1)) (hnR : nR ≤ max 1 (2 * cR - 1)) :
    1 + nL + nR ≤ max 1 (2 * C - 1) := by omega

private lemma bncStepAux_counts_le (hcomp : IsCompact P.contFeasUpper)
    (I : Set (Fin nC ⊕ Fin nD)) [DecidableEq (I → ℝ)] (linkingPool : Finset (I → ℝ))
    (mipCut : MipCutOp nC nD) (mipBudget Γ : ℕ) (ηMinus : ℝ) (ℓ u : Fin nD → ℤ)
    (Ω : Set (BncPt nC nD)) (visited : Finset (I → ℝ)) (mipRem : ℕ) (inc : Option (BncPt nC nD)) :
    let t := (bncStepAux P hcomp I linkingPool mipCut mipBudget Γ ηMinus ℓ u Ω visited mipRem inc).1
    t.nodeCount ≤ max 1 (2 * (Finset.Icc ℓ u).card - 1) ∧
      t.cutCount ≤ (t.nodeCount - 1) * (linkingPool.card * (mipBudget + 1) + mipBudget) +
        (linkingPool \ visited).card * (mipBudget + 1) + mipRem := by
  classical
  revert ℓ u Ω visited mipRem inc; intro ℓ u Ω visited mipRem inc
  induction hM : bncMeas linkingPool mipBudget ℓ u visited mipRem using Nat.strong_induction_on
    generalizing ℓ u Ω visited mipRem inc with
  | ind N ih =>
    let Ωbox := Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ); rw [bncStepAux.eq_1]; dsimp only
    by_cases hΩ : IsClosed Ωbox ∧ Ωbox ⊆ P.rootOmega ηMinus ∧ Ωbox.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hΩ)]
      let pk := P.bncOptNode hcomp hΩ; let xk := pk.1; let ηk := pk.2
      have hpk_mem : pk ∈ Ωbox := (P.bncOptNode_spec hcomp hΩ).1
      by_cases hdom : P.isBncDom pk inc
      · rw [ite_eq_left hdom]; simp
      · rw [ite_eq_right hdom]
        by_cases hxk : xk ∈ P.feasUpper
        · rw [dite_eq_left_of_eq_true (eq_true hxk)]
          let robk := (leeKwonIndexSet nY Γ).sup' (leeKwonIndexSet_nonempty nY Γ)
            fun ℓ' ↦ P.subprobValFun Γ ℓ' xk
          let inc' := P.updateBncInc inc (xk, robk)
          by_cases hrob_le : robk ≤ ηk
          · rw [ite_eq_left hrob_le]; simp
          · rw [ite_eq_right hrob_le]
            by_cases hInt : ∃ j ∈ linkingIntCoords nC nD I,
                (ℓ j : ℝ) < xk (Sum.inr j) ∧ xk (Sum.inr j) < (u j : ℝ)
            · rw [dite_eq_left_of_eq_true (eq_true hInt)]; dsimp only
              let j := Classical.choose hInt; let zj : ℤ := ⌊xk (Sum.inr j)⌋
              have hsp := Classical.choose_spec hInt
              have hL := ih _ (hM ▸ bncMeas_upper_lt (linkingPool := linkingPool)
                (visited := visited) (mipBudget := mipBudget) (mipRem := mipRem)
                hpk_mem.2.1 hsp.2.1 hsp.2.2) ℓ (Function.update u j zj)
                Ωbox visited mipBudget inc' rfl
              have hR := ih _ (hM ▸ bncMeas_lower_succ_lt (linkingPool := linkingPool)
                (visited := visited) (mipBudget := mipBudget) (mipRem := mipRem)
                hpk_mem.2.1 hsp.2.1) (Function.update ℓ j (zj + 1)) u Ωbox visited mipBudget
                (P.bncStepAux hcomp I linkingPool mipCut mipBudget Γ ηMinus ℓ
                  (Function.update u j zj) Ωbox visited mipBudget inc').2 rfl
              have hle : ℓ ≤ u := fun k ↦ Int.cast_le.mp ((hpk_mem.2.1 k).1.trans (hpk_mem.2.1 k).2)
              obtain ⟨h1L, h1R, hsum⟩ := card_Icc_update_split_le hle (Int.le_floor.mpr hsp.2.1.le)
                (Int.add_one_le_iff.mpr (Int.cast_lt.mp ((Int.floor_le _).trans_lt hsp.2.2)))
              have hK : (linkingPool \ visited).card ≤ linkingPool.card :=
                Finset.card_le_card Finset.sdiff_subset
              refine ⟨?_, bncTree_branch_cutCount_le hK hK le_rfl le_rfl hL.2 hR.2 _ _⟩
              rw [BncTree.nodeCount_branch]; exact nat_branch_nodeCount_le h1L h1R hsum hL.1 hR.1
            · rw [dite_eq_right_of_eq_false (eq_false hInt)]; let zI : I → ℝ := fun i ↦ xk i.1
              by_cases hcut : zI ∈ linkingPool ∧ zI ∉ visited ∧ mipRem ≤ mipBudget
              · rw [dite_eq_left_of_eq_true (eq_true hcut)]; dsimp only
                let Ω' := Ωbox ∩ bilevelBoundaryCut I ℓ u xk robk ηMinus
                have hC := ih _ (hM ▸ bncMeas_lt_of_sum_lt (b := mipBudget) (r₁ := mipBudget)
                  (r₂ := mipRem) (Nat.add_lt_add_left (sdiff_insert_card_lt hcut.1 hcut.2.1) _))
                  ℓ u Ω' (insert zI visited) mipBudget inc' rfl
                have hcard := card_sdiff_insert_add_one hcut.1 hcut.2.1
                simp only [BncTree.nodeCount_bilevelCutStep, BncTree.cutCount_bilevelCutStep]
                refine ⟨hC.1, ?_⟩
                calc 1 + _ ≤ 1 + ((_ - 1) * (linkingPool.card * (mipBudget + 1) + mipBudget) +
                      (linkingPool \ insert zI visited).card * (mipBudget + 1) + mipBudget) :=
                      Nat.add_le_add_left hC.2 1
                  _ = (_ - 1) * (linkingPool.card * (mipBudget + 1) + mipBudget) +
                      (linkingPool \ visited).card * (mipBudget + 1) := by rw [← hcard]; ring
                  _ ≤ _ := Nat.le_add_right _ _
              · rw [dite_eq_right_of_eq_false (eq_false hcut)]; simp
        · rw [dite_eq_right_of_eq_false (eq_false hxk)]
          by_cases hmipRun : 0 < mipRem ∧ mipRem ≤ mipBudget
          · rw [dite_eq_left_of_eq_true (eq_true hmipRun)]; dsimp only
            have hC := ih _ (hM ▸ bncMeas_lt_of_rem_lt (by omega) hmipRun.2)
              ℓ u (mipCut ℓ u Ωbox) visited (mipRem - 1) inc rfl
            dsimp only [Ωbox] at hC; simp only [BncTree.nodeCount_mipCutStep,
              BncTree.cutCount_mipCutStep]; exact ⟨hC.1, by omega⟩
          · rw [dite_eq_right_of_eq_false (eq_false hmipRun)]
            by_cases hfrac : ∃ j : Fin nD, ¬ ∃ z : ℤ, (z : ℝ) = xk (Sum.inr j)
            · rw [dite_eq_left_of_eq_true (eq_true hfrac)]; dsimp only
              let j := Classical.choose hfrac; have hfj := Classical.choose_spec hfrac
              have hbox_icc := nodeBox_Icc_mem hpk_mem.2.1
              have hL := ih _ (hM ▸ bncMeas_lt_of_sum_lt (b := mipBudget) (r₁ := mipBudget)
                (r₂ := mipRem) (Nat.add_lt_add_right (card_Icc_update_floor_lt hbox_icc hfj) _))
                ℓ (Function.update u j ⌊xk (Sum.inr j)⌋) Ωbox visited mipBudget inc rfl
              have hR := ih _ (hM ▸ bncMeas_lt_of_sum_lt (b := mipBudget) (r₁ := mipBudget)
                (r₂ := mipRem) (Nat.add_lt_add_right (card_Icc_update_ceil_lt hbox_icc hfj) _))
                (Function.update ℓ j ⌈xk (Sum.inr j)⌉) u Ωbox visited mipBudget
                (P.bncStepAux hcomp I linkingPool mipCut mipBudget Γ ηMinus ℓ
                  (Function.update u j ⌊xk (Sum.inr j)⌋) Ωbox visited mipBudget inc).2 rfl
              have hK : (linkingPool \ visited).card ≤ linkingPool.card :=
                Finset.card_le_card Finset.sdiff_subset
              refine ⟨?_, bncTree_branch_cutCount_le hK hK le_rfl le_rfl hL.2 hR.2 _ _⟩
              rw [BncTree.nodeCount_branch]
              exact nat_branch_nodeCount_le (one_le_card_Icc_update_floor hbox_icc j)
                (one_le_card_Icc_update_ceil hbox_icc j)
                (card_Icc_update_floor_add_ceil hbox_icc hfj).le hL.1 hR.1
            · rw [dite_eq_right_of_eq_false (eq_false hfrac)]; simp
    · rw [dite_eq_right_of_eq_false (eq_false hΩ)]; simp

private lemma bncStepAux_nodeCount_le (hcomp : IsCompact P.contFeasUpper)
    (I : Set (Fin nC ⊕ Fin nD)) [DecidableEq (I → ℝ)] (linkingPool : Finset (I → ℝ))
    (mipCut : MipCutOp nC nD) (mipBudget Γ : ℕ) (ηMinus : ℝ) (ℓ u : Fin nD → ℤ)
    (Ω : Set (BncPt nC nD)) (visited : Finset (I → ℝ)) (mipRem : ℕ) (inc : Option (BncPt nC nD)) :
    (bncStepAux P hcomp I linkingPool mipCut mipBudget Γ ηMinus ℓ u Ω visited mipRem
      inc).1.nodeCount ≤ max 1 (2 * (Finset.Icc ℓ u).card - 1) :=
  (P.bncStepAux_counts_le hcomp I linkingPool mipCut mipBudget Γ ηMinus ℓ u Ω visited mipRem inc).1

private lemma bncStepAux_cutCount_le (hcomp : IsCompact P.contFeasUpper)
    (I : Set (Fin nC ⊕ Fin nD)) [DecidableEq (I → ℝ)] (linkingPool : Finset (I → ℝ))
    (mipCut : MipCutOp nC nD) (mipBudget Γ : ℕ) (ηMinus : ℝ) (ℓ u : Fin nD → ℤ)
    (Ω : Set (BncPt nC nD)) (visited : Finset (I → ℝ)) (mipRem : ℕ) (inc : Option (BncPt nC nD)) :
    let t := (bncStepAux P hcomp I linkingPool mipCut mipBudget Γ ηMinus ℓ u Ω visited mipRem inc).1
    t.cutCount ≤ (t.nodeCount - 1) * (linkingPool.card * (mipBudget + 1) + mipBudget) +
      (linkingPool \ visited).card * (mipBudget + 1) + mipRem :=
  (P.bncStepAux_counts_le hcomp I linkingPool mipCut mipBudget Γ ηMinus ℓ u Ω visited mipRem inc).2

private lemma bncStepAux_bilevelCut_hvis {I : Set (Fin nC ⊕ Fin nD)} [DecidableEq (I → ℝ)]
    {Γ : ℕ} {ℓ u : Fin nD → ℤ} {Ωbox Ω' : Set (BncPt nC nD)} {visited : Finset (I → ℝ)}
    {xk : (Fin nC ⊕ Fin nD) → ℝ} {robk ηMinus : ℝ} (hxk : xk ∈ P.feasUpper)
    (hrob_eq : robk = P.robustLowerVal Γ xk)
    (hbd : ∀ j ∈ linkingIntCoords nC nD I, xk (Sum.inr j) = (ℓ j : ℝ) ∨ xk (Sum.inr j) = (u j : ℝ))
    (hΩ'_sub : Ω' ⊆ Ωbox ∩ bilevelBoundaryCut I ℓ u xk robk ηMinus)
    (hvis_box : ∀ z ∈ visited, ∃ xHat ∈ P.feasUpper, (fun i : I ↦ xHat i.1) = z ∧
      ∀ p ∈ Ωbox, (fun i : I ↦ p.1 i.1) = z → P.robustLowerVal Γ xHat ≤ p.2) :
    ∀ z ∈ insert (fun i : I ↦ xk i.1) visited, ∃ xHat ∈ P.feasUpper,
      (fun i : I ↦ xHat i.1) = z ∧ ∀ p ∈ Ω', (fun i : I ↦ p.1 i.1) = z →
        P.robustLowerVal Γ xHat ≤ p.2 := by
  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzO
  · refine ⟨xk, hxk, rfl, fun p hp ha ↦ ?_⟩; have hp_c := (hΩ'_sub hp).2
    rw [mem_bilevelBoundaryCut_iff, boundarySlack_eq_zero_of_eq_on hbd
      (fun i hi ↦ congrFun ha ⟨i, hi⟩), mul_zero, sub_zero, hrob_eq] at hp_c; exact hp_c
  · obtain ⟨xH, hxH, heq, hp⟩ := hvis_box z hzO
    exact ⟨xH, hxH, heq, fun p hp' ha ↦ hp p (hΩ'_sub hp').1 ha⟩

private def bncPreInv {I : Set (Fin nC ⊕ Fin nD)} (Γ : ℕ) (ηMinus : ℝ) (mipBudget : ℕ)
    (ℓ u : Fin nD → ℤ) (Ω : Set (BncPt nC nD)) (visited : Finset (I → ℝ)) (mipRem : ℕ)
    (inc : Option (BncPt nC nD)) : Prop :=
  IsClosed Ω ∧ Ω ⊆ P.rootOmega ηMinus ∧
    P.epiFeasibleSet Γ ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ) ⊆ Ω ∧ mipRem ≤ mipBudget ∧
    (∀ z ∈ visited, ∃ xHat ∈ P.feasUpper, (fun i : I ↦ xHat i.1) = z ∧
      ∀ p ∈ Ω, (fun i : I ↦ p.1 i.1) = z → P.robustLowerVal Γ xHat ≤ p.2) ∧
    P.incValidBnc Γ inc

private def bncPostInv (Γ : ℕ) (ℓ u : Fin nD → ℤ) (inc out : Option (BncPt nC nD)) : Prop :=
  P.incValidBnc Γ out ∧ P.incMonoBnc inc out ∧
    ∀ q ∈ P.epiFeasibleSet Γ ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ), P.isBncDom q out

private lemma bncPreInv_box {I : Set (Fin nC ⊕ Fin nD)} {Γ : ℕ} {ηMinus : ℝ} {mipBudget : ℕ}
    {ℓ u : Fin nD → ℤ} {Ω : Set (BncPt nC nD)} {visited : Finset (I → ℝ)} {mipRem : ℕ}
    {inc : Option (BncPt nC nD)} (hinv : P.bncPreInv Γ ηMinus mipBudget ℓ u Ω visited mipRem inc) :
    P.bncPreInv Γ ηMinus mipBudget ℓ u (Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ)) visited mipRem inc :=
  ⟨hinv.1.inter ((isClosed_nodeBox nC nD ℓ u).prod isClosed_univ),
    Set.inter_subset_left.trans hinv.2.1, fun _ hq ↦ ⟨hinv.2.2.1 hq, hq.2⟩, hinv.2.2.2.1,
    fun z hz ↦ let ⟨xH, hxH, heq, hp⟩ := hinv.2.2.2.2.1 z hz
      ⟨xH, hxH, heq, fun p hB ha ↦ hp p hB.1 ha⟩, hinv.2.2.2.2.2⟩

private abbrev BncStepIH (P : GammaRobustMinMaxProblem nC nD nY m)
    (hcomp : IsCompact P.contFeasUpper) (I : Set (Fin nC ⊕ Fin nD)) [DecidableEq (I → ℝ)]
    (linkingPool : Finset (I → ℝ)) (mipCut : MipCutOp nC nD) (mipBudget Γ : ℕ) (ηMinus : ℝ)
    (ℓ u : Fin nD → ℤ) (visited : Finset (I → ℝ)) (mipRem : ℕ) : Prop :=
  ∀ ℓ' u' Ω' visited' mipRem' inc',
    bncMeas linkingPool mipBudget ℓ' u' visited' mipRem' <
      bncMeas linkingPool mipBudget ℓ u visited mipRem →
    P.bncPreInv Γ ηMinus mipBudget ℓ' u' Ω' visited' mipRem' inc' →
    P.bncPostInv Γ ℓ' u' inc' (bncStepAux P hcomp I linkingPool mipCut mipBudget Γ ηMinus
      ℓ' u' Ω' visited' mipRem' inc').2

private lemma bncStepAux_feasible_step (hcomp : IsCompact P.contFeasUpper)
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hord : IsNonincreasingDev P.Δf) {Γ : ℕ}
    {I : Set (Fin nC ⊕ Fin nD)} (hlink : P.HasBoundedIntLowerLinking I) [DecidableEq (I → ℝ)]
    {linkingPool : Finset (I → ℝ)} (hpool : ∀ x ∈ P.feasUpper, (fun i : I ↦ x i.1) ∈ linkingPool)
    {ηMinus : ℝ} (hη : ∀ x ∈ P.feasUpper, ηMinus ≤ P.robustLowerVal Γ x)
    (mipCut : MipCutOp nC nD) (mipBudget : ℕ) (ℓ u : Fin nD → ℤ) (Ω : Set (BncPt nC nD))
    (visited : Finset (I → ℝ)) (mipRem : ℕ) (inc : Option (BncPt nC nD))
    (hinv : P.bncPreInv Γ ηMinus mipBudget ℓ u Ω visited mipRem inc)
    (hΩ : IsClosed (Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ)) ∧
      Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ) ⊆ P.rootOmega ηMinus ∧
      (Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ)).Nonempty)
    (hdom : ¬ P.isBncDom (P.bncOptNode hcomp hΩ) inc)
    (hxk : (P.bncOptNode hcomp hΩ).1 ∈ P.feasUpper)
    (ih : P.BncStepIH hcomp I linkingPool mipCut mipBudget Γ ηMinus ℓ u visited mipRem) :
    P.bncPostInv Γ ℓ u inc (bncStepAux P hcomp I linkingPool mipCut mipBudget Γ ηMinus
      ℓ u Ω visited mipRem inc).2 := by
  let Ωbox := Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ); have hinv_box := P.bncPreInv_box hinv
  let pk := P.bncOptNode hcomp hΩ; let xk := pk.1; let ηk := pk.2
  have hpk_mem : pk ∈ Ωbox := (P.bncOptNode_spec hcomp hΩ).1
  have hpk_min : IsMinOn P.masterObj Ωbox pk := (P.bncOptNode_spec hcomp hΩ).2
  rw [bncStepAux.eq_1]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hΩ), ite_eq_right hdom,
    dite_eq_left_of_eq_true (eq_true hxk)]
  let robk := (leeKwonIndexSet nY Γ).sup' (leeKwonIndexSet_nonempty nY Γ)
    fun ℓ' ↦ P.subprobValFun Γ ℓ' xk
  have hrob_eq : robk = P.robustLowerVal Γ xk := (P.lemma_1 hbin hne hord hxk).symm
  let inc' := P.updateBncInc inc (xk, robk)
  have hxk_epi : (xk, robk) ∈ P.epiFeasibleSet Γ :=
    (P.mem_epiFeasibleSet_iff).mpr ⟨hxk, hrob_eq.symm.le⟩
  have hinc'_val := P.incValidBnc_update hinv.2.2.2.2.2 hxk_epi
  have hinc'_mono := P.updateBncInc_mono inc (xk, robk)
  by_cases hrob_le : robk ≤ ηk
  · rw [ite_eq_left hrob_le]; refine ⟨hinc'_val, hinc'_mono, fun q hq ↦ ?_⟩
    have hle1 : P.masterObj (xk, robk) ≤ P.masterObj pk := by
      change P.c ⬝ᵥ xk + robk ≤ P.c ⬝ᵥ xk + ηk; linarith
    exact P.isBncDom_trans_le (P.updateBncInc_le_right inc (xk, robk))
      (hle1.trans (hpk_min (hinv_box.2.2.1 hq)))
  · rw [ite_eq_right hrob_le]
    by_cases hInt : ∃ j ∈ linkingIntCoords nC nD I,
        (ℓ j : ℝ) < xk (Sum.inr j) ∧ xk (Sum.inr j) < (u j : ℝ)
    · rw [dite_eq_left_of_eq_true (eq_true hInt)]; dsimp only
      let j := Classical.choose hInt; let zj : ℤ := ⌊xk (Sum.inr j)⌋
      have hsp := Classical.choose_spec hInt
      have hL_epi := P.epi_nodeBox_update_left hinv_box.2.2.1 hsp.2.2.le (j := j)
      have hR_epi := P.epi_nodeBox_update_right hinv_box.2.2.1 (b := zj + 1) (j := j)
        (Int.le_add_one (Int.le_floor.mpr hsp.2.1.le))
      obtain ⟨hLv, hLm, hLd⟩ := ih ℓ (Function.update u j zj) Ωbox visited mipBudget inc'
        (bncMeas_upper_lt hpk_mem.2.1 hsp.2.1 hsp.2.2)
        ⟨hinv_box.1, hinv_box.2.1, hL_epi, le_rfl, hinv_box.2.2.2.2.1, hinc'_val⟩
      obtain ⟨hRv, hRm, hRd⟩ := ih (Function.update ℓ j (zj + 1)) u Ωbox visited mipBudget _
        (bncMeas_lower_succ_lt hpk_mem.2.1 hsp.2.1)
        ⟨hinv_box.1, hinv_box.2.1, hR_epi, le_rfl, hinv_box.2.2.2.2.1, hLv⟩
      refine ⟨hRv, P.incMonoBnc_trans hinc'_mono (P.incMonoBnc_trans hLm hRm), fun q hq ↦ ?_⟩
      rcases nodeBox_update_cover ((P.mem_feasUpper_iff).mp ((P.mem_epiFeasibleSet_iff).mp
          hq.1).1).2 hq.2.1 j zj with hqL | hqR
      · exact P.isBncDom_of_incMonoBnc (hLd q ⟨hq.1, ⟨hqL, trivial⟩⟩) hRm
      · exact hRd q ⟨hq.1, ⟨hqR, trivial⟩⟩
    · rw [dite_eq_right_of_eq_false (eq_false hInt)]
      obtain ⟨hI, hdep, _⟩ := (P.hasBoundedIntLowerLinking_iff I).mp hlink
      have hbd : ∀ j ∈ linkingIntCoords nC nD I,
          xk (Sum.inr j) = (ℓ j : ℝ) ∨ xk (Sum.inr j) = (u j : ℝ) := fun j hj ↦ by
        have hbj := hpk_mem.2.1 j; by_contra hno; push Not at hno
        exact hInt ⟨j, hj, lt_of_le_of_ne hbj.1 hno.1.symm, lt_of_le_of_ne hbj.2 hno.2⟩
      let zI : I → ℝ := fun i ↦ xk i.1
      have hzI_not : zI ∉ visited := fun hzV ↦ by
        obtain ⟨xHat, _, hxHat_eq, hxHat_rob⟩ := hinv_box.2.2.2.2.1 zI hzV
        exact hrob_le (hrob_eq ▸ ((P.robustLowerVal_dependsOnlyOn Γ hdep).eq_of_agree_on
          (fun i hi ↦ (congrFun hxHat_eq ⟨i, hi⟩).symm)) ▸ hxHat_rob pk hpk_mem rfl)
      have hcut : zI ∈ linkingPool ∧ zI ∉ visited ∧ mipRem ≤ mipBudget :=
        ⟨hpool xk hxk, hzI_not, hinv.2.2.2.1⟩
      rw [dite_eq_left_of_eq_true (eq_true hcut)]; dsimp only
      let Ω' := Ωbox ∩ bilevelBoundaryCut I ℓ u xk robk ηMinus
      have hΩ'_epi : P.epiFeasibleSet Γ ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ) ⊆ Ω' :=
        fun q hq ↦ ⟨hinv_box.2.2.1 hq, P.mem_bilevelBoundaryCut_of_epiFeasible hI hdep
          hη hxk hbd hrob_eq.le hq.1 hq.2.1⟩
      have hvis' := P.bncStepAux_bilevelCut_hvis hxk hrob_eq hbd
        (Set.Subset.rfl : Ω' ⊆ Ωbox ∩ bilevelBoundaryCut I ℓ u xk robk ηMinus) hinv_box.2.2.2.2.1
      obtain ⟨hCv, hCm, hCd⟩ := ih ℓ u Ω' (insert zI visited) mipBudget inc'
        (bncMeas_lt_of_sum_lt (b := mipBudget) (r₁ := mipBudget) (r₂ := mipRem)
          (Nat.add_lt_add_left (sdiff_insert_card_lt hcut.1 hzI_not) (Finset.Icc ℓ u).card))
        ⟨hinv_box.1.inter (isClosed_bilevelBoundaryCut I ℓ u xk robk ηMinus),
          Set.inter_subset_left.trans hinv_box.2.1, hΩ'_epi, le_rfl, hvis', hinc'_val⟩
      exact ⟨hCv, P.incMonoBnc_trans hinc'_mono hCm, hCd⟩

private lemma bncStepAux_infeasible_step (hcomp : IsCompact P.contFeasUpper) {Γ : ℕ}
    {I : Set (Fin nC ⊕ Fin nD)} [DecidableEq (I → ℝ)] (linkingPool : Finset (I → ℝ))
    {ηMinus : ℝ} {mipCut : MipCutOp nC nD}
    (hmip : ∀ ℓ u Ω, IsClosed Ω → Ω ⊆ P.rootOmega ηMinus →
      IsClosed (mipCut ℓ u Ω) ∧ mipCut ℓ u Ω ⊆ Ω ∧ Ω ∩ (P.feasUpper ×ˢ Set.univ) ⊆ mipCut ℓ u Ω)
    (mipBudget : ℕ) (ℓ u : Fin nD → ℤ) (Ω : Set (BncPt nC nD)) (visited : Finset (I → ℝ))
    (mipRem : ℕ) (inc : Option (BncPt nC nD))
    (hinv : P.bncPreInv Γ ηMinus mipBudget ℓ u Ω visited mipRem inc)
    (hΩ : IsClosed (Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ)) ∧
      Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ) ⊆ P.rootOmega ηMinus ∧
      (Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ)).Nonempty)
    (hdom : ¬ P.isBncDom (P.bncOptNode hcomp hΩ) inc)
    (hxk : (P.bncOptNode hcomp hΩ).1 ∉ P.feasUpper)
    (ih : P.BncStepIH hcomp I linkingPool mipCut mipBudget Γ ηMinus ℓ u visited mipRem) :
    P.bncPostInv Γ ℓ u inc (bncStepAux P hcomp I linkingPool mipCut mipBudget Γ ηMinus
      ℓ u Ω visited mipRem inc).2 := by
  let Ωbox := Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ); have hinv_box := P.bncPreInv_box hinv
  let pk := P.bncOptNode hcomp hΩ; let xk := pk.1
  have hpk_mem : pk ∈ Ωbox := (P.bncOptNode_spec hcomp hΩ).1
  rw [bncStepAux.eq_1]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hΩ), ite_eq_right hdom,
    dite_eq_right_of_eq_false (eq_false hxk)]
  by_cases hmipRun : 0 < mipRem ∧ mipRem ≤ mipBudget
  · rw [dite_eq_left_of_eq_true (eq_true hmipRun)]; dsimp only
    obtain ⟨hmCl, hmSub, hmInt⟩ := hmip ℓ u Ωbox hinv_box.1 hinv_box.2.1
    exact ih ℓ u (mipCut ℓ u Ωbox) visited (mipRem - 1) inc
      (bncMeas_lt_of_rem_lt (by omega) hmipRun.2)
      ⟨hmCl, hmSub.trans hinv_box.2.1, fun q hq ↦ hmInt ⟨hinv_box.2.2.1 hq,
        ⟨((P.mem_epiFeasibleSet_iff).mp hq.1).1, trivial⟩⟩, by omega,
        fun z hz ↦ let ⟨xH, hxH, heq, hp⟩ := hinv_box.2.2.2.2.1 z hz
          ⟨xH, hxH, heq, fun p hC ha ↦ hp p (hmSub hC) ha⟩, hinv.2.2.2.2.2⟩
  · rw [dite_eq_right_of_eq_false (eq_false hmipRun)]
    have hfrac : ∃ j : Fin nD, ¬ ∃ z : ℤ, (z : ℝ) = xk (Sum.inr j) := by
      by_contra hno; push Not at hno
      exact hxk ((P.mem_feasUpper_iff).mpr ⟨(P.mem_contFeasUpper_iff).mp
        ((P.mem_rootOmega_iff).mp (hinv_box.2.1 hpk_mem)).1, hno⟩)
    rw [dite_eq_left_of_eq_true (eq_true hfrac)]; dsimp only
    let j := Classical.choose hfrac; have hfj := Classical.choose_spec hfrac
    have hbox_icc := nodeBox_Icc_mem hpk_mem.2.1
    obtain ⟨hLv, hLm, hLd⟩ := ih ℓ (Function.update u j ⌊xk (Sum.inr j)⌋) Ωbox visited mipBudget inc
      (bncMeas_lt_of_sum_lt (b := mipBudget) (r₁ := mipBudget) (r₂ := mipRem)
        (Nat.add_lt_add_right (card_Icc_update_floor_lt hbox_icc hfj) _))
      ⟨hinv_box.1, hinv_box.2.1, P.epi_nodeBox_update_left hinv_box.2.2.1 (hbox_icc.2 j) (j := j),
        le_rfl, hinv_box.2.2.2.2.1, hinv.2.2.2.2.2⟩
    obtain ⟨hRv, hRm, hRd⟩ := ih (Function.update ℓ j ⌈xk (Sum.inr j)⌉) u Ωbox visited mipBudget _
      (bncMeas_lt_of_sum_lt (b := mipBudget) (r₁ := mipBudget) (r₂ := mipRem)
        (Nat.add_lt_add_right (card_Icc_update_ceil_lt hbox_icc hfj) _))
      ⟨hinv_box.1, hinv_box.2.1, P.epi_nodeBox_update_right hinv_box.2.2.1
        (Int.cast_le.mp ((hbox_icc.1 j).trans (Int.le_ceil _))) (j := j),
        le_rfl, hinv_box.2.2.2.2.1, hLv⟩
    refine ⟨hRv, P.incMonoBnc_trans hLm hRm, fun q hq ↦ ?_⟩
    rcases nodeBox_floor_ceil_cover ((P.mem_feasUpper_iff).mp
        ((P.mem_epiFeasibleSet_iff).mp hq.1).1).2 hq.2.1 j hfj with hqL | hqR
    · exact P.isBncDom_of_incMonoBnc (hLd q ⟨hq.1, ⟨hqL, trivial⟩⟩) hRm
    · exact hRd q ⟨hq.1, ⟨hqR, trivial⟩⟩

private lemma bncStepAux_correct (hcomp : IsCompact P.contFeasUpper)
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hord : IsNonincreasingDev P.Δf) {Γ : ℕ}
    {I : Set (Fin nC ⊕ Fin nD)} (hlink : P.HasBoundedIntLowerLinking I) [DecidableEq (I → ℝ)]
    {linkingPool : Finset (I → ℝ)} (hpool : ∀ x ∈ P.feasUpper, (fun i : I ↦ x i.1) ∈ linkingPool)
    {ηMinus : ℝ} (hη : ∀ x ∈ P.feasUpper, ηMinus ≤ P.robustLowerVal Γ x) {mipCut : MipCutOp nC nD}
    (hmip : ∀ ℓ u Ω, IsClosed Ω → Ω ⊆ P.rootOmega ηMinus →
      IsClosed (mipCut ℓ u Ω) ∧ mipCut ℓ u Ω ⊆ Ω ∧ Ω ∩ (P.feasUpper ×ˢ Set.univ) ⊆ mipCut ℓ u Ω)
    (mipBudget : ℕ) (ℓ u : Fin nD → ℤ) (Ω : Set (BncPt nC nD)) (visited : Finset (I → ℝ))
    (mipRem : ℕ) (inc : Option (BncPt nC nD))
    (hinv : P.bncPreInv Γ ηMinus mipBudget ℓ u Ω visited mipRem inc) :
    P.bncPostInv Γ ℓ u inc (bncStepAux P hcomp I linkingPool mipCut mipBudget Γ ηMinus
      ℓ u Ω visited mipRem inc).2 := by
  classical
  revert ℓ u Ω visited mipRem inc; intro ℓ u Ω visited mipRem inc
  induction hM : bncMeas linkingPool mipBudget ℓ u visited mipRem using Nat.strong_induction_on
    generalizing ℓ u Ω visited mipRem inc with
  | ind M ih =>
    intro hinv; let Ωbox := Ω ∩ (nodeBox nC nD ℓ u ×ˢ Set.univ)
    have hinv_box := P.bncPreInv_box hinv
    by_cases hΩ : IsClosed Ωbox ∧ Ωbox ⊆ P.rootOmega ηMinus ∧ Ωbox.Nonempty
    · let pk := P.bncOptNode hcomp hΩ
      by_cases hdom : P.isBncDom pk inc
      · rw [bncStepAux.eq_1]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hΩ), ite_eq_left hdom]
        exact ⟨hinv.2.2.2.2.2, P.incMonoBnc_refl inc, fun q hq ↦
          P.isBncDom_trans_le hdom ((P.bncOptNode_spec hcomp hΩ).2 (hinv_box.2.2.1 hq))⟩
      · have ih' : P.BncStepIH hcomp I linkingPool mipCut mipBudget Γ ηMinus ℓ u visited mipRem :=
          fun ℓ' u' Ω' vis' rem' inc' hlt hinv' ↦ ih _ (hM ▸ hlt) ℓ' u' Ω' vis' rem' inc' rfl hinv'
        by_cases hxk : pk.1 ∈ P.feasUpper
        · exact P.bncStepAux_feasible_step hcomp hbin hne hord hlink hpool hη mipCut mipBudget
            ℓ u Ω visited mipRem inc hinv hΩ hdom hxk ih'
        · exact P.bncStepAux_infeasible_step hcomp linkingPool hmip mipBudget ℓ u Ω visited mipRem
            inc hinv hΩ hdom hxk ih'
    · rw [bncStepAux.eq_1]; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hΩ)]
      exact ⟨hinv.2.2.2.2.2, P.incMonoBnc_refl inc, fun q hq ↦
        False.elim (hΩ ⟨hinv_box.1, hinv_box.2.1, ⟨q, hinv_box.2.2.1 hq⟩⟩)⟩

/-- Top-level branch-and-cut solver running from the root relaxation `P.rootOmega ηMinus`,
returning the finite search tree and an optimal epigraph pair `some (x*, \eta*)` (or `none` when
infeasible). -/
noncomputable def bncRun (hcomp : IsCompact P.contFeasUpper) {I : Set (Fin nC ⊕ Fin nD)}
    (hlink : P.HasBoundedIntLowerLinking I)
    (mipCut : (Fin nD → ℤ) → (Fin nD → ℤ) → Set (((Fin nC ⊕ Fin nD) → ℝ) × ℝ) →
      Set (((Fin nC ⊕ Fin nD) → ℝ) × ℝ))
    (mipBudget : ℕ) (Γ : ℕ) (ηMinus : ℝ) :
    BncTree nC nD × Option (((Fin nC ⊕ Fin nD) → ℝ) × ℝ) :=
  let _ : DecidableEq (I → ℝ) := Classical.decEq (I → ℝ)
  let ℓ₀ := Classical.choose (P.exists_intBox_contFeasUpper hcomp)
  let u₀ := Classical.choose (Classical.choose_spec (P.exists_intBox_contFeasUpper hcomp))
  let hfin := P.finite_restrict_feasUpper_of_hasBoundedIntLowerLinking hlink
  bncStepAux P hcomp I hfin.toFinset mipCut mipBudget Γ ηMinus ℓ₀ u₀ (P.rootOmega ηMinus) ∅
    mipBudget none

/-- Under `HasBinaryLowerDomain`, `HasNonemptyLowerLevel`, `HasCompactJointFeasible`,
`HasBoundedIntLowerLinking I`, `IsNonincreasingDev P.Δf`, rational constraints `(A_rat, a_rat)`,
valid lower bound `ηMinus`, and any closed integer-preserving MIP cut operator `mipCut` with
per-node cut budget `mipBudget`, `P.bncRun` visits finitely many nodes bounded by
`max 1 (2 * (Finset.Icc ℓ₀ u₀).card - 1)`, adds at most
`res.1.nodeCount * (poolCard * (mipBudget + 1) + mipBudget)` cuts, and returns a globally optimal
epigraph solution `(xStar, ηStar)`. -/
theorem theorem_1_bnc_finite_optimal
    {A_rat : Matrix (Fin m) (Fin nC ⊕ Fin nD) ℚ} {a_rat : Fin m → ℚ}
    (hA : P.A = A_rat.map (Rat.cast : ℚ → ℝ)) (ha : P.a = fun i ↦ (a_rat i : ℝ))
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcompJoint : P.HasCompactJointFeasible) {I : Set (Fin nC ⊕ Fin nD)}
    (hlink : P.HasBoundedIntLowerLinking I) (hord : IsNonincreasingDev P.Δf)
    {Γ : ℕ} {ηMinus : ℝ}
    (hη : ∀ x ∈ P.feasUpper, ηMinus ≤ P.robustLowerVal Γ x)
    {mipCut : (Fin nD → ℤ) → (Fin nD → ℤ) → Set (((Fin nC ⊕ Fin nD) → ℝ) × ℝ) →
      Set (((Fin nC ⊕ Fin nD) → ℝ) × ℝ)}
    (hmip : ∀ ℓ u Ω, IsClosed Ω → Ω ⊆ P.rootOmega ηMinus →
      IsClosed (mipCut ℓ u Ω) ∧ mipCut ℓ u Ω ⊆ Ω ∧
        Ω ∩ (P.feasUpper ×ˢ Set.univ) ⊆ mipCut ℓ u Ω)
    (mipBudget : ℕ) :
    let hcompX := P.isCompact_contFeasUpper_of_rat hA ha hne hcompJoint
    let res := P.bncRun hcompX hlink mipCut mipBudget Γ ηMinus
    let poolCard := (P.finite_restrict_feasUpper_of_hasBoundedIntLowerLinking hlink).toFinset.card
    1 ≤ res.1.nodeCount ∧
      res.1.toBranchCutTree.nodeCount = res.1.nodeCount ∧
      res.1.nodeCount ≤ max 1 (2 * (Finset.Icc
        (Classical.choose (P.exists_intBox_contFeasUpper hcompX))
        (Classical.choose (Classical.choose_spec
          (P.exists_intBox_contFeasUpper hcompX)))).card - 1) ∧
      res.1.cutCount ≤ res.1.nodeCount * (poolCard * (mipBudget + 1) + mipBudget) ∧
      ∃ xStar ηStar,
        res.2 = some (xStar, ηStar) ∧
        (xStar, ηStar) ∈ P.epiFeasibleSet Γ ∧
        IsMinOn P.masterObj (P.epiFeasibleSet Γ) (xStar, ηStar) ∧
        P.c ⬝ᵥ xStar + ηStar = P.robOptVal Γ := by
  intro hcompX res poolCard
  let _ : DecidableEq (I → ℝ) := Classical.decEq (I → ℝ)
  let ℓ₀ := Classical.choose (P.exists_intBox_contFeasUpper hcompX)
  let u₀ := Classical.choose (Classical.choose_spec (P.exists_intBox_contFeasUpper hcompX))
  have hbox₀ : P.contFeasUpper ⊆ nodeBox nC nD ℓ₀ u₀ :=
    Classical.choose_spec (Classical.choose_spec (P.exists_intBox_contFeasUpper hcompX))
  let hfin := P.finite_restrict_feasUpper_of_hasBoundedIntLowerLinking hlink
  have hΩ_epi : P.epiFeasibleSet Γ ∩ (nodeBox nC nD ℓ₀ u₀ ×ˢ Set.univ) ⊆ P.rootOmega ηMinus :=
    Set.inter_subset_left.trans (P.epiFeasibleSet_subset_rootOmega hη)
  obtain ⟨hval, _, hdom⟩ := bncStepAux_correct P hcompX hbin hne hord hlink
    (fun x hx ↦ hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩) hη hmip
    mipBudget ℓ₀ u₀ (P.rootOmega ηMinus) ∅ mipBudget none
    ⟨P.isClosed_rootOmega ηMinus, Set.Subset.rfl, hΩ_epi, le_rfl,
      fun _ hz ↦ False.elim (Finset.notMem_empty _ hz), trivial⟩
  change P.incValidBnc Γ res.2 at hval
  change ∀ q ∈ P.epiFeasibleSet Γ ∩ (nodeBox nC nD ℓ₀ u₀ ×ˢ Set.univ), P.isBncDom q res.2 at hdom
  obtain ⟨xE, hxE, hmemE, _, _, _⟩ := P.exists_isMinOn_epiFeasibleSet Γ hbin hne hcompJoint hlink
  refine ⟨res.1.one_le_nodeCount, res.1.toBranchCutTree_nodeCount,
    P.bncStepAux_nodeCount_le hcompX I hfin.toFinset mipCut mipBudget Γ ηMinus
      ℓ₀ u₀ (P.rootOmega ηMinus) ∅ mipBudget none,
    cutCount_le_nodeCount_mul
      (Finset.card_le_card (Finset.sdiff_subset (t := (∅ : Finset (I → ℝ))))) le_rfl
      (P.bncStepAux_cutCount_le hcompX I hfin.toFinset mipCut mipBudget Γ ηMinus
        ℓ₀ u₀ (P.rootOmega ηMinus) ∅ mipBudget none), ?_⟩
  cases hres2 : res.2 with
  | none =>
    have hd := hdom _ ⟨hmemE, ⟨hbox₀ (P.feasUpper_subset_contFeasUpper hxE), trivial⟩⟩
    rw [hres2] at hd; exact False.elim hd
  | some pStar =>
    rcases pStar with ⟨xStar, ηStar⟩; rw [hres2] at hval hdom
    have hminStar : IsMinOn P.masterObj (P.epiFeasibleSet Γ) (xStar, ηStar) := fun q hq ↦
      hdom q ⟨hq, ⟨hbox₀ (P.feasUpper_subset_contFeasUpper ((P.mem_epiFeasibleSet_iff).mp hq).1),
        trivial⟩⟩
    refine ⟨xStar, ηStar, rfl, hval, hminStar, ?_⟩
    rw [P.robOptVal_def]
    exact le_antisymm
      (le_csInf ⟨_, (xStar, ηStar), hval, rfl⟩ fun _ ⟨q, hq, hrfl⟩ ↦ hrfl ▸ hminStar hq)
      (csInf_le ⟨P.masterObj (xStar, ηStar), fun _ ⟨q, hq, hrfl⟩ ↦ hrfl ▸ hminStar hq⟩
        ⟨(xStar, ηStar), hval, rfl⟩)

/-- Specialization of finite exact branch-and-cut convergence using pure branching (`mipBudget = 0`,
identity `mipCut`) and the closed-form lower bound `defaultEtaLowerBound P.f P.Δf`. -/
theorem theorem_1_bnc_pure_branch_default_eta
    {A_rat : Matrix (Fin m) (Fin nC ⊕ Fin nD) ℚ} {a_rat : Fin m → ℚ}
    (hA : P.A = A_rat.map (Rat.cast : ℚ → ℝ)) (ha : P.a = fun i ↦ (a_rat i : ℝ))
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcompJoint : P.HasCompactJointFeasible) {I : Set (Fin nC ⊕ Fin nD)}
    (hlink : P.HasBoundedIntLowerLinking I) (hord : IsNonincreasingDev P.Δf) {Γ : ℕ} :
    let hcompX := P.isCompact_contFeasUpper_of_rat hA ha hne hcompJoint
    let res := P.bncRun hcompX hlink (fun _ _ Ω ↦ Ω) 0 Γ (defaultEtaLowerBound P.f P.Δf)
    1 ≤ res.1.nodeCount ∧
      ∃ xStar ηStar,
        res.2 = some (xStar, ηStar) ∧
        (xStar, ηStar) ∈ P.epiFeasibleSet Γ ∧
        P.c ⬝ᵥ xStar + ηStar = P.robOptVal Γ := by
  obtain ⟨h1, _, _, _, xStar, ηStar, hres, hmem, _, hEq⟩ := P.theorem_1_bnc_finite_optimal hA ha
    hbin hne hcompJoint hlink hord
    (P.defaultEtaLowerBound_le_robustLowerVal hbin
      ((P.hasNonnegDev_iff).mpr ((isNonincreasingDev_iff).mp hord).2) hne Γ)
    (fun _ _ _ hcl _ ↦ ⟨hcl, Set.Subset.rfl, Set.inter_subset_left⟩) 0
  exact ⟨h1, xStar, ηStar, hres, hmem, hEq⟩

end GammaRobustMinMaxProblem

end

end Papers.arxiv_2608_17876
