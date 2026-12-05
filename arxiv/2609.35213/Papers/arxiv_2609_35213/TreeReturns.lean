module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

import Mathlib.Data.Nat.Choose.Central

/-!
# Regular Tree Walk Enumeration, Return Probabilities, and Catalan Coefficients

This module formalizes the exact combinatorial enumeration of walks, return walks, first-return
walks, and parent-hitting walks on the canonical $D$-regular tree $\mathbb{T}_D$
(`SimpleGraph.regularTreeGraph D`) rooted at `SimpleGraph.regularTreeRoot D`, together with the
normalized Catalan coefficients $c_j = \binom{2j}{j} / (4^j (2j - 1))$ (`treeCatalanCoeff`).

## Main declarations

* **Walks and return probabilities on $\mathbb{T}_D$**:
  `TreeWalk`, `walkFromEquiv`, `card_treeWalk`, `treeReturnWalks`, `treeFirstReturnWalks`,
  `treeReturnCount`, `treeFirstReturnCount`, `treeReturnProb`, `treeFirstReturnProb`,
  `treeHitParentWalks`, `treeHitParentCount`, `treeHitParentProb`, together with parity vanishing
  (`treeReturnProb_odd`, `treeFirstReturnProb_odd`) and zero-step evaluations
  (`treeReturnProb_zero`, `treeFirstReturnProb_zero`).
* **Normalized Catalan coefficients**:
  `treeCatalanCoeff`, `treeCatalanCoeff_pos`, `treeCatalanCoeff_eq_centralBinom_div`,
  `treeCatalanCoeff_succ_lt`, `treeCatalanCoeff_le_of_le`.

## Source correspondence

Corresponds to the walk, return, first-return, parent-hitting, and Catalan-coefficient setup of
Section 3 (`\label{lem:tree}`) of `R-bridges.tex`
(`arXiv:2609.35213`), proved in Lean under standard Lean axioms.

-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_35213

/-! ### 1. Walks on `regularTreeGraph D` and Basic Return Properties -/

section TreeWalks

/-- Walks of length `r` in the $D$-regular tree `regularTreeGraph D` starting at
`regularTreeRoot D`. -/
structure TreeWalk (D r : ℕ) : Type where
  /-- Terminal vertex of the walk. -/
  endpoint : RegularTreeVertex D
  /-- Underlying walk from `regularTreeRoot D` to `endpoint`. -/
  walk : (regularTreeGraph D).Walk (regularTreeRoot D) endpoint
  /-- Proof that the walk has length `r`. -/
  length_eq : walk.length = r

/-- Length of `w.walk` for `w : TreeWalk D r`. -/
@[simp, grind =]
theorem TreeWalk.length_walk {D r : ℕ} (w : TreeWalk D r) : w.walk.length = r := w.length_eq

/-- Extensionality for `TreeWalk D r` via endpoint and walk support. -/
theorem TreeWalk.ext_support {D r : ℕ} {w₁ w₂ : TreeWalk D r}
    (h₁ : w₁.endpoint = w₂.endpoint) (h₂ : w₁.walk.support = w₂.walk.support) :
    w₁ = w₂ := by
  obtain ⟨v₁, p₁, hp₁⟩ := w₁
  obtain ⟨v₂, p₂, hp₂⟩ := w₂
  dsimp only at h₁ h₂
  subst h₁
  obtain rfl := Walk.ext_support h₂
  rfl

/-- Canonical equivalence between `TreeWalk D r` and its dependent sigma representation. -/
def treeWalkEquivSigma (D r : ℕ) :
    TreeWalk D r ≃
      (Σ v : RegularTreeVertex D,
        {p : (regularTreeGraph D).Walk (regularTreeRoot D) v // p.length = r}) where
  toFun w := ⟨w.endpoint, ⟨w.walk, w.length_eq⟩⟩
  invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def branchNeighborEquiv (k : ℕ) :
    (u : RegularTreeBranch k) → Fin (k + 1) ≃ (regularTreeBranchGraph k).neighborSet u
  | .base =>
    { toFun := fun j ↦ ⟨.branch j [], by simp⟩
      invFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | .base, hv => by simp at hv
        | .branch j [], _ => j
        | .branch _ (_ :: _), hv => by simp at hv
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ match v, hv with
        | .base, hv => by simp at hv
        | .branch _ [], _ => rfl
        | .branch _ (_ :: _), hv => by simp at hv }
  | .branch j [] =>
    { toFun := Fin.cases ⟨.base, by simp⟩ fun c ↦ ⟨.branch j [c], by simp⟩
      invFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | .base, _ => 0
        | .branch _ [], hv => by simp at hv
        | .branch _ [c], _ => c.succ
        | .branch _ (_ :: _ :: _), hv => by simp at hv
      left_inv := fun i ↦ by
        refine Fin.cases rfl (fun c ↦ ?_) i
        rfl
      right_inv := fun ⟨v, hv⟩ ↦ match v, hv with
        | .base, _ => rfl
        | .branch _ [], hv => by simp at hv
        | .branch j' [c], hv => by
          have hj : j' = j := by
            simp only [mem_neighborSet, regularTreeBranchGraph_adj,
              RegularTreeBranch.parent_branch_cons, Option.some.injEq,
              RegularTreeBranch.branch.injEq, and_true, RegularTreeBranch.parent_branch_nil,
              reduceCtorEq, or_false] at hv
            exact hv
          subst hj
          rfl
        | .branch _ (_ :: _ :: _), hv => by simp at hv }
  | .branch j (c₀ :: l) =>
    { toFun := Fin.cases ⟨.branch j l, by simp⟩ fun c ↦ ⟨.branch j (c :: c₀ :: l), by simp⟩
      invFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | .base, hv => by simp at hv
        | .branch _ [], _ => 0
        | .branch _ (c' :: l'), _ =>
          if l'.length < l.length then 0 else c'.succ
      left_inv := fun i ↦ by
        refine Fin.cases ?_ (fun c ↦ ?_) i
        · cases l with
          | nil => rfl
          | cons c₁ l₁ => simp
        · simp
      right_inv := fun ⟨v, hv⟩ ↦ match v, hv with
        | .base, hv => by simp at hv
        | .branch j' [], hv => by
          have hv' : j = j' ∧ l = [] := by
            simp only [mem_neighborSet, regularTreeBranchGraph_adj,
              RegularTreeBranch.parent_branch_nil, RegularTreeBranch.parent_branch_cons,
              Option.some.injEq, reduceCtorEq, RegularTreeBranch.branch.injEq, false_or] at hv
            exact hv
          rcases hv' with ⟨rfl, rfl⟩
          rfl
        | .branch j' (c' :: l'), hv => by
          simp only [mem_neighborSet, regularTreeBranchGraph_adj,
            RegularTreeBranch.parent_branch_cons, Option.some.injEq,
            RegularTreeBranch.branch.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp
          · simp }

private def regularTreeNeighborEquiv :
    (D : ℕ) → (u : RegularTreeVertex D) → Fin D ≃ (regularTreeGraph D).neighborSet u
  | 0, () =>
    { toFun := Fin.elim0
      invFun := fun ⟨_, hv⟩ ↦ False.elim (by
        rw [regularTreeGraph_zero] at hv; exact hv)
      left_inv := fun i ↦ Fin.elim0 i
      right_inv := fun ⟨_, hv⟩ ↦ False.elim (by
        rw [regularTreeGraph_zero] at hv; exact hv) }
  | k + 1, u => branchNeighborEquiv k u

private def stepSeqOfWalk (D : ℕ) :
    ∀ {u v : RegularTreeVertex D}, (regularTreeGraph D).Walk u v → List (Fin D)
  | _, _, .nil => []
  | u, _, @Walk.cons _ _ _ w _ hadj q =>
    (regularTreeNeighborEquiv D u).symm ⟨w, hadj⟩ :: stepSeqOfWalk D q

private lemma length_stepSeqOfWalk (D : ℕ) :
    ∀ {u v : RegularTreeVertex D} (p : (regularTreeGraph D).Walk u v),
      (stepSeqOfWalk D p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ q => congrArg Nat.succ (length_stepSeqOfWalk D q)

private def walkOfStepSeq (D : ℕ) :
    (u : RegularTreeVertex D) → List (Fin D) →
      Σ v : RegularTreeVertex D, (regularTreeGraph D).Walk u v
  | u, [] => ⟨u, .nil⟩
  | u, i :: rest =>
    let nb := regularTreeNeighborEquiv D u i
    let tail := walkOfStepSeq D nb.1 rest
    ⟨tail.1, Walk.cons nb.2 tail.2⟩

private lemma walkOfStepSeq_cons_nb {D : ℕ} (u : RegularTreeVertex D)
    (nb : (regularTreeGraph D).neighborSet u) (l : List (Fin D)) :
    walkOfStepSeq D u ((regularTreeNeighborEquiv D u).symm nb :: l) =
      ⟨(walkOfStepSeq D nb.1 l).1, Walk.cons nb.2 (walkOfStepSeq D nb.1 l).2⟩ :=
  congrArg
    (fun x : (regularTreeGraph D).neighborSet u ↦
      (⟨(walkOfStepSeq D x.1 l).1, Walk.cons x.2 (walkOfStepSeq D x.1 l).2⟩ :
        Σ v : RegularTreeVertex D, (regularTreeGraph D).Walk u v))
    ((regularTreeNeighborEquiv D u).apply_symm_apply nb)

private lemma walkOfStepSeq_stepSeqOfWalk (D : ℕ) :
    ∀ {u v : RegularTreeVertex D} (p : (regularTreeGraph D).Walk u v),
      walkOfStepSeq D u (stepSeqOfWalk D p) = ⟨v, p⟩
  | _, _, .nil => rfl
  | u, _, @Walk.cons _ _ _ w _ hadj q => by
    dsimp only [stepSeqOfWalk]
    rw [walkOfStepSeq_cons_nb u ⟨w, hadj⟩, walkOfStepSeq_stepSeqOfWalk D q]

private lemma stepSeqOfWalk_walkOfStepSeq (D : ℕ) (u : RegularTreeVertex D) :
    ∀ (l : List (Fin D)), stepSeqOfWalk D (walkOfStepSeq D u l).2 = l
  | [] => rfl
  | i :: rest => by
    dsimp only [walkOfStepSeq, stepSeqOfWalk]
    rw [(regularTreeNeighborEquiv D u).symm_apply_apply i, stepSeqOfWalk_walkOfStepSeq]

private lemma walkOfStepSeq_mk_eq {D r : ℕ} {u v : RegularTreeVertex D}
    {p : (regularTreeGraph D).Walk u v} {l₁ l₂ : List (Fin D)}
    (hl : l₁ = l₂) (hvp : walkOfStepSeq D u l₂ = ⟨v, p⟩)
    (h1 : (walkOfStepSeq D u l₁).2.length = r) (hp : p.length = r) :
    (⟨(walkOfStepSeq D u l₁).1, ⟨(walkOfStepSeq D u l₁).2, h1⟩⟩ :
      Σ v : RegularTreeVertex D, {p : (regularTreeGraph D).Walk u v // p.length = r}) =
    ⟨v, ⟨p, hp⟩⟩ := by
  subst hl
  generalize walkOfStepSeq D u l₁ = vp at hvp h1 ⊢
  subst hvp; rfl

/-- Canonical bijection between walks of length `r` starting at `u` in `regularTreeGraph D` and
step sequences `Fin r → Fin D`. -/
noncomputable def walkFromEquiv (D r : ℕ) (u : RegularTreeVertex D) :
    (Σ v : RegularTreeVertex D, {p : (regularTreeGraph D).Walk u v // p.length = r}) ≃
      (Fin r → Fin D) where
  toFun wp := fun i ↦
    (stepSeqOfWalk D wp.2.1)[i.1]'(by rw [length_stepSeqOfWalk, wp.2.2]; exact i.2)
  invFun f :=
    let l := List.ofFn f
    let vp := walkOfStepSeq D u l
    ⟨vp.1, ⟨vp.2, by
      have hl := congrArg List.length (stepSeqOfWalk_walkOfStepSeq D u l)
      rw [length_stepSeqOfWalk, List.length_ofFn] at hl
      exact hl⟩⟩
  left_inv wp := by
    obtain ⟨v, ⟨p, hp⟩⟩ := wp
    refine walkOfStepSeq_mk_eq ?_ (walkOfStepSeq_stepSeqOfWalk D p) _ hp
    apply List.ext_getElem (by rw [List.length_ofFn, length_stepSeqOfWalk, hp])
    intro i h1 h2
    simp
  right_inv f := by
    ext i
    dsimp only
    have hstep := stepSeqOfWalk_walkOfStepSeq D u (List.ofFn f)
    simp only [hstep, List.getElem_ofFn]

/-- `Fintype` instance on `TreeWalk D r` via explicit step encoding into `Fin r → Fin D`. -/
noncomputable instance instFintypeTreeWalk (D r : ℕ) : Fintype (TreeWalk D r) :=
  Fintype.ofEquiv (Fin r → Fin D)
    ((treeWalkEquivSigma D r).trans (walkFromEquiv D r (regularTreeRoot D))).symm

/-- The total number of walks of length `r` in `regularTreeGraph D` starting at
`regularTreeRoot D` is `D ^ r`. -/
@[simp]
theorem card_treeWalk (D r : ℕ) : Fintype.card (TreeWalk D r) = D ^ r := by
  have h := Fintype.card_congr
    ((treeWalkEquivSigma D r).trans (walkFromEquiv D r (regularTreeRoot D)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

/-- The `Finset` of closed walks of length `r` at `regularTreeRoot D` in `regularTreeGraph D`. -/
@[expose] def treeReturnWalks (D r : ℕ) :
    Finset ((regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D)) :=
  (regularTreeGraph D).finsetWalkLength r (regularTreeRoot D) (regularTreeRoot D)

/-- Definitional expansion of `treeReturnWalks`. -/
theorem treeReturnWalks_def (D r : ℕ) :
    treeReturnWalks D r =
      (regularTreeGraph D).finsetWalkLength r (regularTreeRoot D) (regularTreeRoot D) := rfl

/-- Membership in `treeReturnWalks D r` characterizes walks of length `r`. -/
@[simp, grind =]
theorem mem_treeReturnWalks {D r : ℕ}
    {p : (regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D)} :
    p ∈ treeReturnWalks D r ↔ p.length = r :=
  mem_finsetWalkLength_iff

/-- The `Finset` of first-return closed walks of length `r ≥ 1` at `regularTreeRoot D` in
`regularTreeGraph D` (avoiding `regularTreeRoot D` at all intermediate times `0 < j < r`). -/
@[expose] def treeFirstReturnWalks (D r : ℕ) :
    Finset ((regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D)) :=
  (treeReturnWalks D r).filter fun p ↦
    0 < r ∧ ∀ j : Fin r, 0 < j.1 → p.getVert j.1 ≠ regularTreeRoot D

/-- Definitional expansion of `treeFirstReturnWalks`. -/
theorem treeFirstReturnWalks_def (D r : ℕ) :
    treeFirstReturnWalks D r =
      (treeReturnWalks D r).filter fun p ↦
        0 < r ∧ ∀ j : Fin r, 0 < j.1 → p.getVert j.1 ≠ regularTreeRoot D := rfl

/-- Membership characterization for `treeFirstReturnWalks D r`. -/
@[simp, grind =]
theorem mem_treeFirstReturnWalks {D r : ℕ}
    {p : (regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D)} :
    p ∈ treeFirstReturnWalks D r ↔
      p.length = r ∧ 0 < r ∧ ∀ j : ℕ, 0 < j → j < r → p.getVert j ≠ regularTreeRoot D := by
  simp only [treeFirstReturnWalks, Finset.mem_filter, mem_treeReturnWalks]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun j hj0 hjr ↦ h3 ⟨j, hjr⟩ hj0⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun j hj0 ↦ h3 j.1 hj0 j.2⟩⟩

/-- Number of closed walks of length `r` at `regularTreeRoot D` in `regularTreeGraph D`. -/
@[expose] def treeReturnCount (D r : ℕ) : ℕ := (treeReturnWalks D r).card

/-- Definitional expansion of `treeReturnCount`. -/
theorem treeReturnCount_def (D r : ℕ) :
    treeReturnCount D r = (treeReturnWalks D r).card := rfl

/-- Number of first-return walks of length `r` at `regularTreeRoot D` in `regularTreeGraph D`. -/
@[expose] def treeFirstReturnCount (D r : ℕ) : ℕ := (treeFirstReturnWalks D r).card

/-- Definitional expansion of `treeFirstReturnCount`. -/
theorem treeFirstReturnCount_def (D r : ℕ) :
    treeFirstReturnCount D r = (treeFirstReturnWalks D r).card := rfl

/-- Closed-walk count equals the cardinality of the closed-endpoint subtype of `TreeWalk D r`. -/
theorem treeReturnCount_eq_card_closed_treeWalk (D r : ℕ) :
    treeReturnCount D r =
      Fintype.card {w : TreeWalk D r // w.endpoint = regularTreeRoot D} := by
  rw [treeReturnCount_def, treeReturnWalks_def, ← card_set_walk_length_eq]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨p, hp⟩ ↦ ⟨⟨regularTreeRoot D, p, hp⟩, rfl⟩
      invFun := fun ⟨⟨_, p, hp⟩, hv⟩ ↦ ⟨p.copy rfl hv, by simpa using hp⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨v, p, hp⟩, hv⟩ ↦ by
        dsimp only at hv
        cases hv
        rfl }

/-- Every first-return walk is a closed walk, so
`treeFirstReturnCount D r ≤ treeReturnCount D r`. -/
theorem treeFirstReturnCount_le_treeReturnCount (D r : ℕ) :
    treeFirstReturnCount D r ≤ treeReturnCount D r := by
  rw [treeFirstReturnCount_def, treeFirstReturnWalks_def, treeReturnCount_def]
  exact Finset.card_filter_le _ _

/-- The number of closed walks of length `r` at the root is at most `D ^ r`. -/
theorem treeReturnCount_le_pow (D r : ℕ) : treeReturnCount D r ≤ D ^ r := by
  rw [treeReturnCount_eq_card_closed_treeWalk, ← card_treeWalk D r]
  exact Fintype.card_subtype_le _

/-- Probability $t_r = P_{\mathbb{T}_D}^r(o, o)$ that simple random walk on $\mathbb{T}_D$
returns to the root at step `r`. -/
@[expose] noncomputable def treeReturnProb (D r : ℕ) : ℝ :=
  (treeReturnCount D r : ℝ) / (D : ℝ) ^ r

/-- Definitional expansion of `treeReturnProb`. -/
theorem treeReturnProb_def (D r : ℕ) :
    treeReturnProb D r = (treeReturnCount D r : ℝ) / (D : ℝ) ^ r := rfl

/-- Probability $f_{\mathbb{T}}(r) = \mathbb{P}_o^{\mathbb{T}_D}(\tau_o^+ = r)$ that simple
random walk on $\mathbb{T}_D$ first returns to the root at step `r`. -/
@[expose] noncomputable def treeFirstReturnProb (D r : ℕ) : ℝ :=
  (treeFirstReturnCount D r : ℝ) / (D : ℝ) ^ r

/-- Definitional expansion of `treeFirstReturnProb`. -/
theorem treeFirstReturnProb_def (D r : ℕ) :
    treeFirstReturnProb D r = (treeFirstReturnCount D r : ℝ) / (D : ℝ) ^ r := rfl

/-- Nonnegativity of `treeReturnProb D r`. -/
theorem treeReturnProb_nonneg (D r : ℕ) : 0 ≤ treeReturnProb D r := by
  rw [treeReturnProb_def]; positivity

/-- Upper bound `treeReturnProb D r ≤ 1` for all `D, r`. -/
theorem treeReturnProb_le_one (D r : ℕ) : treeReturnProb D r ≤ 1 := by
  rw [treeReturnProb_def]
  rcases eq_or_ne ((D : ℝ) ^ r) 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (by positivity) hpos.symm)]
    exact_mod_cast treeReturnCount_le_pow D r

/-- Nonnegativity of `treeFirstReturnProb D r`. -/
theorem treeFirstReturnProb_nonneg (D r : ℕ) : 0 ≤ treeFirstReturnProb D r := by
  rw [treeFirstReturnProb_def]; positivity

/-- Pointwise domination `treeFirstReturnProb D r ≤ treeReturnProb D r`. -/
theorem treeFirstReturnProb_le_treeReturnProb (D r : ℕ) :
    treeFirstReturnProb D r ≤ treeReturnProb D r := by
  rw [treeFirstReturnProb_def, treeReturnProb_def]
  gcongr
  exact treeFirstReturnCount_le_treeReturnCount D r

/-- Upper bound `treeFirstReturnProb D r ≤ 1`. -/
theorem treeFirstReturnProb_le_one (D r : ℕ) : treeFirstReturnProb D r ≤ 1 :=
  (treeFirstReturnProb_le_treeReturnProb D r).trans (treeReturnProb_le_one D r)

/-- For `r = 0`, the unique closed walk at the root is the empty walk. -/
@[simp, grind =]
theorem treeReturnCount_zero (D : ℕ) : treeReturnCount D 0 = 1 := by
  rw [treeReturnCount_def, treeReturnWalks_def, finsetWalkLength]
  simp

/-- At time `r = 0`, `treeReturnProb D 0 = 1` for all `D`. -/
@[simp, grind =]
theorem treeReturnProb_zero (D : ℕ) : treeReturnProb D 0 = 1 := by
  simp [treeReturnProb_def]

/-- No first-return walk has length `0`. -/
@[simp, grind =]
theorem treeFirstReturnCount_zero (D : ℕ) : treeFirstReturnCount D 0 = 0 := by
  simp [treeFirstReturnCount_def, treeFirstReturnWalks_def]

/-- At time `r = 0`, `treeFirstReturnProb D 0 = 0` for all `D`. -/
@[simp, grind =]
theorem treeFirstReturnProb_zero (D : ℕ) : treeFirstReturnProb D 0 = 0 := by
  simp [treeFirstReturnProb_def]

private lemma branchWalk_length_parity {k : ℕ} {u v : RegularTreeBranch k}
    (p : (regularTreeBranchGraph k).Walk u v) :
    (p.length + u.depth) % 2 = v.depth % 2 := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hstep : (b.depth + 1) % 2 = a.depth % 2 := by
      rcases regularTreeBranchGraph_adj.mp hadj with hba | hab
      · rw [RegularTreeBranch.depth_of_parent_eq_some hba]
        omega
      · rw [RegularTreeBranch.depth_of_parent_eq_some hab]
    rw [Walk.length_cons]
    omega

private lemma closed_regularTree_even_length {D : ℕ}
    (p : (regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D)) :
    Even p.length := by
  cases D with
  | zero =>
    cases p with
    | nil => exact Even.zero
    | cons hadj _ =>
      simp only [regularTreeGraph_zero, bot_adj] at hadj
  | succ k =>
    change (regularTreeBranchGraph k).Walk .base .base at p
    have hpar := branchWalk_length_parity p
    simp only [RegularTreeBranch.depth_base, add_zero] at hpar
    exact Nat.even_iff.mpr hpar

/-- There are no closed walks of odd length in `regularTreeGraph D`. -/
theorem treeReturnCount_odd {D r : ℕ} (hr : Odd r) : treeReturnCount D r = 0 := by
  rw [treeReturnCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_treeReturnWalks] at hp
  have hev := closed_regularTree_even_length p
  rw [hp] at hev
  exact Nat.not_even_iff_odd.mpr hr hev

/-- For odd `r`, `treeReturnProb D r = 0`. -/
theorem treeReturnProb_odd {D r : ℕ} (hr : Odd r) : treeReturnProb D r = 0 := by
  simp [treeReturnProb_def, treeReturnCount_odd hr]

/-- For odd `r`, `treeFirstReturnCount D r = 0`. -/
theorem treeFirstReturnCount_odd {D r : ℕ} (hr : Odd r) : treeFirstReturnCount D r = 0 :=
  Nat.eq_zero_of_le_zero ((treeFirstReturnCount_le_treeReturnCount D r).trans_eq
    (treeReturnCount_odd hr))

/-- For odd `r`, `treeFirstReturnProb D r = 0`. -/
theorem treeFirstReturnProb_odd {D r : ℕ} (hr : Odd r) : treeFirstReturnProb D r = 0 := by
  simp [treeFirstReturnProb_def, treeFirstReturnCount_odd hr]

/-- The `Finset` of walks of length `r` starting at the canonical depth-1 child
`RegularTreeBranch.branch 0 []` in `regularTreeBranchGraph k` that first hit the root `.base` at
step `r`. -/
@[expose] def treeHitParentWalks (k r : ℕ) :
    Finset ((regularTreeBranchGraph k).Walk
      (RegularTreeBranch.branch ⟨0, Nat.succ_pos k⟩ []) RegularTreeBranch.base) :=
  ((regularTreeBranchGraph k).finsetWalkLength r
      (RegularTreeBranch.branch ⟨0, Nat.succ_pos k⟩ []) RegularTreeBranch.base).filter
    fun p ↦ ∀ j : Fin r, p.getVert j.1 ≠ RegularTreeBranch.base

/-- Definitional expansion of `treeHitParentWalks`. -/
theorem treeHitParentWalks_def (k r : ℕ) :
    treeHitParentWalks k r =
      ((regularTreeBranchGraph k).finsetWalkLength r
          (RegularTreeBranch.branch ⟨0, Nat.succ_pos k⟩ []) RegularTreeBranch.base).filter
        fun p ↦ ∀ j : Fin r, p.getVert j.1 ≠ RegularTreeBranch.base := rfl

/-- Membership characterization for `treeHitParentWalks k r`. -/
@[simp, grind =]
theorem mem_treeHitParentWalks {k r : ℕ}
    {p : (regularTreeBranchGraph k).Walk
      (RegularTreeBranch.branch ⟨0, Nat.succ_pos k⟩ []) RegularTreeBranch.base} :
    p ∈ treeHitParentWalks k r ↔
      p.length = r ∧ ∀ j : ℕ, j < r → p.getVert j ≠ RegularTreeBranch.base := by
  simp only [treeHitParentWalks, Finset.mem_filter, mem_finsetWalkLength_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, hj⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j.1 j.2⟩⟩

/-- Number of walks of length `r` from a fixed child of `regularTreeRoot D` to
`regularTreeRoot D` that first hit `regularTreeRoot D` at time `r`. -/
@[expose] def treeHitParentCount (D r : ℕ) : ℕ :=
  match D with
  | 0 => 0
  | k + 1 => (treeHitParentWalks k r).card

/-- Definitional expansion of `treeHitParentCount`. -/
theorem treeHitParentCount_def (D r : ℕ) :
    treeHitParentCount D r =
      match D with
      | 0 => 0
      | k + 1 => (treeHitParentWalks k r).card := rfl

/-- Probability $h_{\mathbb{T}}(r)$ that simple random walk on $\mathbb{T}_D$ started at a child
of the root first hits the root at step `r`. -/
@[expose] noncomputable def treeHitParentProb (D r : ℕ) : ℝ :=
  (treeHitParentCount D r : ℝ) / (D : ℝ) ^ r

/-- Definitional expansion of `treeHitParentProb`. -/
theorem treeHitParentProb_def (D r : ℕ) :
    treeHitParentProb D r = (treeHitParentCount D r : ℝ) / (D : ℝ) ^ r := rfl

end TreeWalks

/-! ### 2. Catalan Coefficients, Dyck Bijection, and Renewal Equation -/

section CatalanAndRenewal

/-- Normalized Catalan coefficient $c_0 = 0$ and
$c_j = \binom{2j}{j} / (4^j (2j - 1)) = C_{j - 1} / (2 \cdot 4^{j - 1})$ for $j \ge 1$. -/
@[expose] noncomputable def treeCatalanCoeff (j : ℕ) : ℝ :=
  match j with
  | 0 => 0
  | k + 1 => (catalan k : ℝ) / (2 * (4 : ℝ) ^ k)

/-- Definitional expansion of `treeCatalanCoeff`. -/
theorem treeCatalanCoeff_def (j : ℕ) :
    treeCatalanCoeff j =
      match j with
      | 0 => 0
      | k + 1 => (catalan k : ℝ) / (2 * (4 : ℝ) ^ k) := rfl

@[simp, grind =]
theorem treeCatalanCoeff_zero : treeCatalanCoeff 0 = 0 := rfl

@[simp, grind =]
theorem treeCatalanCoeff_succ (k : ℕ) :
    treeCatalanCoeff (k + 1) = (catalan k : ℝ) / (2 * (4 : ℝ) ^ k) := rfl

/-- Nonnegativity of `treeCatalanCoeff j` for all `j : ℕ`. -/
theorem treeCatalanCoeff_nonneg (j : ℕ) : 0 ≤ treeCatalanCoeff j := by
  cases j with
  | zero => simp
  | succ k => rw [treeCatalanCoeff_succ]; positivity

/-- Strict positivity of `treeCatalanCoeff j` for all `j ≥ 1`. -/
theorem treeCatalanCoeff_pos {j : ℕ} (hj : 1 ≤ j) : 0 < treeCatalanCoeff j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [treeCatalanCoeff_succ]
  have hcat_pos : 0 < catalan k := by
    have hmul := succ_mul_catalan_eq_centralBinom k
    have hcb := Nat.centralBinom_pos k
    nlinarith
  positivity

private lemma choose_two_mul_succ_eq_catalan (k : ℕ) :
    (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have ha : (2 * k + 2) * (2 * k + 1).choose k = (k + 1) * (2 * k + 2).choose (k + 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * k + 1) k
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h
    linarith
  have hb : (2 * k + 1) * (2 * k).choose k = (k + 1) * (2 * k + 1).choose k := by
    have h := Nat.add_one_mul_choose_eq (2 * k) k
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]; congr 1; omega
    rw [hsym] at h
    linarith
  have h1 : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    nlinarith
  have hcat := succ_mul_catalan_eq_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at hcat
  have h5 : (k + 1) * (2 * (k + 1)).choose (k + 1) =
      (k + 1) * (2 * (2 * k + 1) * catalan k) := by
    calc (k + 1) * (2 * (k + 1)).choose (k + 1)
        = 2 * (2 * k + 1) * (2 * k).choose k := h1
      _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [← hcat]
      _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h5

/-- Binomial expression for `treeCatalanCoeff j` when `1 ≤ j`:
$c_j = \binom{2j}{j} / (4^j (2j - 1))$. -/
theorem treeCatalanCoeff_eq_centralBinom_div {j : ℕ} (hj : 1 ≤ j) :
    treeCatalanCoeff j = ((2 * j).choose j : ℝ) / ((4 : ℝ) ^ j * (2 * (j : ℝ) - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [treeCatalanCoeff_succ]
  have hcb : (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (catalan k : ℝ) := by
    exact_mod_cast choose_two_mul_succ_eq_catalan k
  rw [hcb]
  push_cast
  have hodd : (2 * ((k : ℝ) + 1) - 1) = 2 * (k : ℝ) + 1 := by ring
  have hodd_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [hodd, pow_succ]
  field_simp [hodd_ne, h4_ne]
  ring

/-- Strict monotonicity (decreasing) of `treeCatalanCoeff` for `j ≥ 1`. -/
theorem treeCatalanCoeff_succ_lt {j : ℕ} (hj : 1 ≤ j) :
    treeCatalanCoeff (j + 1) < treeCatalanCoeff j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [treeCatalanCoeff_succ, treeCatalanCoeff_succ]
  have hcat_nat : (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
    have h1 : (k + 2) * catalan (k + 1) = (2 * (k + 1)).choose (k + 1) := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using succ_mul_catalan_eq_centralBinom (k + 1)
    rw [h1, choose_two_mul_succ_eq_catalan k]
  have hcat_rel : (((k : ℝ) + 2) * (catalan (k + 1) : ℝ)) =
      2 * (2 * (k : ℝ) + 1) * (catalan k : ℝ) := by
    exact_mod_cast hcat_nat
  have hcat_pos : (0 : ℝ) < (catalan k : ℝ) := by
    have := treeCatalanCoeff_pos (Nat.succ_pos k)
    rw [treeCatalanCoeff_succ] at this
    exact (div_pos_iff_of_pos_right (by positivity)).mp this
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hcat_val : (catalan (k + 1) : ℝ) =
      (2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 2)) * (catalan k : ℝ) := by
    field_simp [hk2_pos.ne']
    linarith
  rw [hcat_val, pow_succ]
  have hlhs : (2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 2) * (catalan k : ℝ)) /
      (2 * ((4 : ℝ) ^ k * 4)) =
      ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 2))) * ((catalan k : ℝ) / (2 * (4 : ℝ) ^ k)) := by
    field_simp [hk2_pos.ne', h4_pos.ne']
    ring
  rw [hlhs]
  have hrhs_pos : (0 : ℝ) < (catalan k : ℝ) / (2 * (4 : ℝ) ^ k) := by positivity
  refine mul_lt_of_lt_one_left hrhs_pos ?_
  rw [div_lt_one (by positivity)]
  linarith

/-- Non-strict antitone inequality `treeCatalanCoeff m ≤ treeCatalanCoeff n` for `1 ≤ n ≤ m`. -/
theorem treeCatalanCoeff_le_of_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    treeCatalanCoeff m ≤ treeCatalanCoeff n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt := treeCatalanCoeff_succ_lt (by omega : 1 ≤ n + d)
    exact hlt.le.trans (ih (by omega))

end CatalanAndRenewal

end Papers.arxiv_2609_35213
