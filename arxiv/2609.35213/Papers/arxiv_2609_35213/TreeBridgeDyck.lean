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

public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Radial Dyck Projection and Radon--Nikodym Identity on Regular Trees

This file formalizes $2n$-step closed walks on the $D$-regular tree $\mathbb{T}_D$, their radial
projection onto `DyckWord`s of semilength $n$, exact fiber cardinalities
$D^k (D - 1)^{n - k}$ by excursion count $k$, and the Radon--Nikodym identity relating the tree
bridge law to the uniform Dyck law (`\label{eq:dyckdensity}`).

## Main declarations

* `Papers.«arxiv-2609.35213».TreeBridgeWalk`, `Papers.«arxiv-2609.35213».treeBridgeMaxDist`,
  `Papers.«arxiv-2609.35213».treeBridgeProb`,
  `Papers.«arxiv-2609.35213».treeBridgeProb_eq_srw_ratio`:
  canonical $2n$-step closed walks from `regularTreeRoot D` in `regularTreeGraph D`, maximum
  graph distance from the root, and uniform bridge probability (equal to the simple random walk
  bridge law).
* `Papers.«arxiv-2609.35213».walkToDyckSteps`, `Papers.«arxiv-2609.35213».walkToDyckWord`,
  `Papers.«arxiv-2609.35213».dyckHeight`, `Papers.«arxiv-2609.35213».dyckMaxHeight`,
  `Papers.«arxiv-2609.35213».dyckExcursionCount`, `Papers.«arxiv-2609.35213».dyckProb`,
  `Papers.«arxiv-2609.35213».card_treeBridgeWalk_preimage_eq`,
  `Papers.«arxiv-2609.35213».treeBridgeProb_preimage_eq_dyckRatio`: radial projection onto
  `DyckWord`, exact fiber cardinality $D^k (D - 1)^{n - k}$, and Radon--Nikodym identity.

## Source correspondence

Corresponds to `R-bridges.tex` (`arXiv:2609.35213`), Section 4,
`\label{eq:dyckdensity}` (`card_treeBridgeWalk_preimage_eq`,
`treeBridgeProb_preimage_eq_dyckRatio`), proved under standard Lean axioms.

-/

public section

open SimpleGraph

namespace Papers.arxiv_2609_35213

/-! ### 1. Tree Bridge Walks, Depth, and Maximum Distance -/

section TreeBridgeWalks

/-- Closed walks of length `2 * n` in `regularTreeGraph D` starting and ending at
`regularTreeRoot D`. -/
@[ext]
structure TreeBridgeWalk (D n : ℕ) : Type where
  /-- Underlying closed walk at `regularTreeRoot D`. -/
  val : (regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D)
  /-- Proof that the walk has length `2 * n`. -/
  length_eq : val.length = 2 * n

/-- Length of `w.val` for `w : TreeBridgeWalk D n`. -/
@[simp, grind =]
theorem TreeBridgeWalk.length_val {D n : ℕ} (w : TreeBridgeWalk D n) :
    w.val.length = 2 * n := w.length_eq

/-- Underlying walk of `TreeBridgeWalk.mk w hw` is `w`. -/
theorem TreeBridgeWalk.val_mk {D n : ℕ}
    (w : (regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D))
    (hw : w.length = 2 * n) : (TreeBridgeWalk.mk w hw).val = w := rfl

/-- Canonical equivalence between `TreeBridgeWalk D n` and its subtype representation. -/
def treeBridgeWalkEquivSubtype (D n : ℕ) :
    TreeBridgeWalk D n ≃
      {w : (regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D) //
        w.length = 2 * n} where
  toFun w := ⟨w.val, w.length_eq⟩
  invFun w := ⟨w.1, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit `Fintype` instance on `TreeBridgeWalk D n`. -/
instance instFintypeTreeBridgeWalk (D n : ℕ) : Fintype (TreeBridgeWalk D n) :=
  let _ : Fintype
      {w : (regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D) //
        w.length = 2 * n} :=
    SimpleGraph.fintypeSubtypeWalkLength (regularTreeGraph D)
      (regularTreeRoot D) (regularTreeRoot D) (2 * n)
  Fintype.ofEquiv _ (treeBridgeWalkEquivSubtype D n).symm

private noncomputable def bounceBranchWalk (k : ℕ) :
    (n : ℕ) → {w : (regularTreeBranchGraph k).Walk .base .base // w.length = 2 * n}
  | 0 => ⟨.nil, rfl⟩
  | n + 1 =>
    let v₁ : RegularTreeBranch k := .branch ⟨0, Nat.succ_pos k⟩ []
    let h₁ : (regularTreeBranchGraph k).Adj .base v₁ :=
      regularTreeBranchGraph_adj.mpr (Or.inl rfl)
    let ih := bounceBranchWalk k n
    ⟨.cons h₁ (.cons h₁.symm ih.1), by simp [ih.2]; ring⟩

/-- For every `D ≥ 1` and `n : ℕ`, there exists a `2 * n`-step closed walk at the root of
`regularTreeGraph D`. -/
theorem nonempty_treeBridgeWalk {D : ℕ} (hD : 1 ≤ D) (n : ℕ) :
    Nonempty (TreeBridgeWalk D n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hD
  exact ⟨⟨(bounceBranchWalk k n).1, (bounceBranchWalk k n).2⟩⟩

/-- The type `TreeBridgeWalk D n` is nonempty at `n = 0` for all `D`. -/
theorem nonempty_treeBridgeWalk_zero (D : ℕ) : Nonempty (TreeBridgeWalk D 0) :=
  ⟨⟨.nil, rfl⟩⟩

/-- Depth of a vertex in `RegularTreeVertex D` from `regularTreeRoot D`. -/
@[expose] def vertexDepth : {D : ℕ} → RegularTreeVertex D → ℕ
  | 0, _ => 0
  | _ + 1, v => v.depth

/-- Definitional expansion of `vertexDepth`. -/
theorem vertexDepth_def {D : ℕ} (v : RegularTreeVertex D) :
    vertexDepth v = match D, v with | 0, _ => 0 | _ + 1, v => v.depth := by
  cases D <;> rfl

/-- On `regularTreeBranchGraph k`, `vertexDepth` coincides with `RegularTreeBranch.depth`. -/
@[simp, grind =]
theorem vertexDepth_succ {k : ℕ} (v : RegularTreeBranch k) :
    vertexDepth (D := k + 1) v = v.depth := rfl

/-- Adjacent vertices in `regularTreeBranchGraph k` differ in depth by exactly `1`. -/
theorem RegularTreeBranch.depth_adj_cases {k : ℕ} {u v : RegularTreeBranch k}
    (h : (regularTreeBranchGraph k).Adj u v) :
    (v.parent = some u ∧ v.depth = u.depth + 1) ∨
      (u.parent = some v ∧ u.depth = v.depth + 1) := by
  rcases regularTreeBranchGraph_adj.mp h with hvu | huv
  · exact Or.inl ⟨hvu, RegularTreeBranch.depth_of_parent_eq_some hvu⟩
  · exact Or.inr ⟨huv, RegularTreeBranch.depth_of_parent_eq_some huv⟩

private lemma walk_depth_diff_le_length {k : ℕ} {u v : RegularTreeBranch k}
    (w : (regularTreeBranchGraph k).Walk u v) : v.depth ≤ u.depth + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    rcases RegularTreeBranch.depth_adj_cases hab with ⟨_, h⟩ | ⟨_, h⟩ <;> simp <;> omega

private lemma exists_walk_base_length_eq_depth {k : ℕ} (v : RegularTreeBranch k) :
    ∃ w : (regularTreeBranchGraph k).Walk .base v, w.length = v.depth := by
  cases v with
  | base => exact ⟨.nil, rfl⟩
  | branch j l =>
    induction l with
    | nil => exact ⟨.cons (regularTreeBranchGraph_adj.mpr (Or.inl rfl)) .nil, rfl⟩
    | cons c l ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w.concat (regularTreeBranchGraph_adj.mpr (Or.inl rfl)), by simp [hw]⟩

/-- Graph distance from the root `.base` in `regularTreeBranchGraph k` equals
`RegularTreeBranch.depth`. -/
theorem dist_regularTreeBranchGraph_base {k : ℕ} (v : RegularTreeBranch k) :
    (regularTreeBranchGraph k).dist RegularTreeBranch.base v = v.depth := by
  have hreach := (connected_regularTreeGraph (k + 1)) RegularTreeBranch.base v
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_base_length_eq_depth v; exact hw ▸ SimpleGraph.dist_le w
  · obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
    have hle := walk_depth_diff_le_length (k := k) w
    simp only [RegularTreeBranch.depth_base, zero_add] at hle
    exact hw ▸ hle

/-- Graph distance from `regularTreeRoot D` in `regularTreeGraph D` equals `vertexDepth`. -/
theorem dist_regularTreeGraph_root {D : ℕ} (v : RegularTreeVertex D) :
    (regularTreeGraph D).dist (regularTreeRoot D) v = vertexDepth v := by
  cases D with
  | zero =>
    have hv : v = regularTreeRoot 0 := Subsingleton.elim (α := Unit) v ()
    rw [hv, SimpleGraph.dist_self]; rfl
  | succ k => exact dist_regularTreeBranchGraph_base v

/-- Maximum distance from the root `regularTreeRoot D` reached along a `2 * n`-step closed walk
in `regularTreeGraph D`. -/
@[expose] noncomputable def treeBridgeMaxDist {D n : ℕ} (w : TreeBridgeWalk D n) : ℕ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    fun j : Fin (2 * n + 1) ↦ (regularTreeGraph D).dist (regularTreeRoot D) (w.val.getVert j.1)

/-- Definitional expansion of `treeBridgeMaxDist`. -/
theorem treeBridgeMaxDist_def {D n : ℕ} (w : TreeBridgeWalk D n) :
    treeBridgeMaxDist w =
      Finset.sup' Finset.univ Finset.univ_nonempty
        fun j : Fin (2 * n + 1) ↦
          (regularTreeGraph D).dist (regularTreeRoot D) (w.val.getVert j.1) := rfl

/-- Characterization of `treeBridgeMaxDist w ≤ M`. -/
theorem treeBridgeMaxDist_le_iff {D n M : ℕ} {w : TreeBridgeWalk D n} :
    treeBridgeMaxDist w ≤ M ↔ ∀ j : Fin (2 * n + 1),
      (regularTreeGraph D).dist (regularTreeRoot D) (w.val.getVert j.1) ≤ M := by
  rw [treeBridgeMaxDist_def, Finset.sup'_le_iff]
  simp

/-- Characterization of `M ≤ treeBridgeMaxDist w`. -/
theorem le_treeBridgeMaxDist_iff {D n M : ℕ} {w : TreeBridgeWalk D n} :
    M ≤ treeBridgeMaxDist w ↔ ∃ j : Fin (2 * n + 1),
      M ≤ (regularTreeGraph D).dist (regularTreeRoot D) (w.val.getVert j.1) := by
  rw [treeBridgeMaxDist_def, Finset.le_sup'_iff]
  simp

/-- Uniform probability of an event under the `2 * n`-step simple random walk bridge law on
`regularTreeGraph D`. -/
@[expose] noncomputable def treeBridgeProb (D n : ℕ) (P : TreeBridgeWalk D n → Prop) : ℝ :=
  let _ := Classical.propDecidable
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card (TreeBridgeWalk D n) : ℝ)

/-- Definitional expansion of `treeBridgeProb`. -/
theorem treeBridgeProb_def (D n : ℕ) (P : TreeBridgeWalk D n → Prop) :
    treeBridgeProb D n P = let _ := Classical.propDecidable
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (TreeBridgeWalk D n) : ℝ) := rfl

/-- Conditional expansion of `treeBridgeProb` under any `DecidablePred P` instance. -/
theorem treeBridgeProb_eq_card_filter_div (D n : ℕ) (P : TreeBridgeWalk D n → Prop)
    [DecidablePred P] :
    treeBridgeProb D n P =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (TreeBridgeWalk D n) : ℝ) := by
  rw [treeBridgeProb_def]; dsimp only
  congr 3; ext w; simp

/-- `treeBridgeProb` is always nonnegative. -/
theorem treeBridgeProb_nonneg (D n : ℕ) (P : TreeBridgeWalk D n → Prop) :
    0 ≤ treeBridgeProb D n P := by rw [treeBridgeProb_def]; positivity

/-- `treeBridgeProb` is always at most `1`. -/
theorem treeBridgeProb_le_one (D n : ℕ) (P : TreeBridgeWalk D n → Prop) :
    treeBridgeProb D n P ≤ 1 := by
  classical
  rw [treeBridgeProb_def]
  rcases Nat.eq_zero_or_pos (Fintype.card (TreeBridgeWalk D n)) with h0 | hpos
  · simp [h0]
  · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_filter_le Finset.univ P).trans_eq Finset.card_univ

/-- Monotonicity of `treeBridgeProb` with respect to predicate implication. -/
theorem treeBridgeProb_mono {D n : ℕ} {P Q : TreeBridgeWalk D n → Prop}
    (hPQ : ∀ w : TreeBridgeWalk D n, P w → Q w) :
    treeBridgeProb D n P ≤ treeBridgeProb D n Q := by
  classical
  rw [treeBridgeProb_def, treeBridgeProb_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg _)
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, hPQ w hw.2⟩

/-- Because `regularTreeGraph D` is `D`-regular, every walk of length `2 * n` has simple random
walk probability `D ^ (-(2 * n : ℤ))`, so `treeBridgeProb D n P` equals the exact conditional
simple random walk probability given `X_{2n} = o`. -/
theorem treeBridgeProb_eq_srw_ratio {D : ℕ} (hD : 1 ≤ D) (n : ℕ)
    (P : TreeBridgeWalk D n → Prop) :
    treeBridgeProb D n P =
      (let _ := Classical.propDecidable
        ∑ _w ∈ Finset.univ.filter P, ((D : ℝ) ^ (-(2 * n : ℤ)))) /
        ∑ _w : TreeBridgeWalk D n, ((D : ℝ) ^ (-(2 * n : ℤ))) := by
  classical
  have hz : ((D : ℝ) ^ (-(2 * n : ℤ))) ≠ 0 :=
    (zpow_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < D) _).ne'
  rw [treeBridgeProb_def, Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    nsmul_eq_mul, mul_div_mul_right _ _ hz]

end TreeBridgeWalks

/-! ### 2. Radial Dyck Projection, Excursion Counts, and Radon--Nikodym Identity -/

section DyckProjection

private def branchWalkToDyckSteps {k : ℕ} :
    {u v : RegularTreeBranch k} → (regularTreeBranchGraph k).Walk u v → List DyckStep
  | _, _, .nil => []
  | u, _, @Walk.cons _ _ _ w _ _ p =>
    (if w.depth = u.depth + 1 then DyckStep.U else DyckStep.D) :: branchWalkToDyckSteps p

@[simp] private lemma branchWalkToDyckSteps_nil {k : ℕ} (u : RegularTreeBranch k) :
    branchWalkToDyckSteps (SimpleGraph.Walk.nil (G := regularTreeBranchGraph k) (u := u)) = [] :=
  rfl

@[simp] private lemma branchWalkToDyckSteps_cons {k : ℕ} {u w v : RegularTreeBranch k}
    (h : (regularTreeBranchGraph k).Adj u w) (p : (regularTreeBranchGraph k).Walk w v) :
    branchWalkToDyckSteps (SimpleGraph.Walk.cons h p) =
      (if w.depth = u.depth + 1 then DyckStep.U else DyckStep.D) :: branchWalkToDyckSteps p :=
  rfl

@[simp] private lemma branchWalkToDyckSteps_copy {k : ℕ} {u v u' v' : RegularTreeBranch k}
    (p : (regularTreeBranchGraph k).Walk u v) (hu : u = u') (hv : v = v') :
    branchWalkToDyckSteps (p.copy hu hv) = branchWalkToDyckSteps p := by subst hu hv; rfl

@[simp] private lemma branchWalkToDyckSteps_append {k : ℕ} {u v w : RegularTreeBranch k}
    (p : (regularTreeBranchGraph k).Walk u v) (q : (regularTreeBranchGraph k).Walk v w) :
    branchWalkToDyckSteps (p.append q) =
      branchWalkToDyckSteps p ++ branchWalkToDyckSteps q := by
  induction p with | nil => rfl | cons h p ih => simp [ih]

@[simp] private lemma length_branchWalkToDyckSteps {k : ℕ} {u v : RegularTreeBranch k}
    (p : (regularTreeBranchGraph k).Walk u v) :
    (branchWalkToDyckSteps p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

private lemma branchWalkToDyckSteps_take {k : ℕ} {u v : RegularTreeBranch k}
    (p : (regularTreeBranchGraph k).Walk u v) (m : ℕ) :
    branchWalkToDyckSteps (p.take m) = (branchWalkToDyckSteps p).take m := by
  have h1 : branchWalkToDyckSteps p =
      branchWalkToDyckSteps (p.take m) ++ branchWalkToDyckSteps (p.drop m) := by
    rw [← branchWalkToDyckSteps_append, Walk.append_take_drop_eq]
  by_cases hm : m ≤ p.length
  · have hmin : (branchWalkToDyckSteps (p.take m)).length = m := by
      rw [length_branchWalkToDyckSteps, Walk.take_length, min_eq_left hm]
    rw [h1, List.take_append_of_le_length hmin.ge, List.take_of_length_le hmin.le]
  · have hdrop_len : (p.drop m).length = 0 := by rw [Walk.drop_length]; omega
    have hdrop : branchWalkToDyckSteps (p.drop m) = [] :=
      List.length_eq_zero_iff.mp ((length_branchWalkToDyckSteps _).trans hdrop_len)
    rw [h1, hdrop, List.append_nil, List.take_of_length_le (by
      rw [length_branchWalkToDyckSteps, Walk.take_length]; exact min_le_left _ _)]

private lemma branchWalkToDyckSteps_drop {k : ℕ} {u v : RegularTreeBranch k}
    (p : (regularTreeBranchGraph k).Walk u v) (m : ℕ) :
    branchWalkToDyckSteps (p.drop m) = (branchWalkToDyckSteps p).drop m := by
  have h1 : branchWalkToDyckSteps p =
      branchWalkToDyckSteps (p.take m) ++ branchWalkToDyckSteps (p.drop m) := by
    rw [← branchWalkToDyckSteps_append, Walk.append_take_drop_eq]
  by_cases hm : m ≤ p.length
  · have hmin : (branchWalkToDyckSteps (p.take m)).length = m := by
      rw [length_branchWalkToDyckSteps, Walk.take_length, min_eq_left hm]
    rw [h1, List.drop_append_of_le_length hmin.ge, List.drop_of_length_le hmin.le, List.nil_append]
  · have h1_len : (p.drop m).length = 0 := by rw [Walk.drop_length]; omega
    have h2_len : ((branchWalkToDyckSteps p).drop m).length = 0 := by
      rw [List.length_drop, length_branchWalkToDyckSteps]; omega
    rw [List.length_eq_zero_iff.mp ((length_branchWalkToDyckSteps _).trans h1_len),
      List.length_eq_zero_iff.mp h2_len]

private lemma branchWalkToDyckSteps_count_balance {k : ℕ} {u v : RegularTreeBranch k}
    (p : (regularTreeBranchGraph k).Walk u v) :
    ((branchWalkToDyckSteps p).count DyckStep.U : ℤ) -
        ((branchWalkToDyckSteps p).count DyckStep.D : ℤ) =
      (v.depth : ℤ) - (u.depth : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    simp only [branchWalkToDyckSteps_cons]
    rcases RegularTreeBranch.depth_adj_cases hab with ⟨_, hba⟩ | ⟨_, hba⟩
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hba hnot, List.count_cons_self,
        List.count_cons_of_ne (by decide)]
      omega
    · have hne : b.depth ≠ a.depth + 1 := by omega
      rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hne, List.count_cons_of_ne (by decide),
        List.count_cons_self]
      omega

/-- The list of `DyckStep`s obtained from the radial depth increments along a walk in
`regularTreeGraph D`. -/
def walkToDyckSteps :
    {D : ℕ} → {u v : RegularTreeVertex D} → (regularTreeGraph D).Walk u v → List DyckStep
  | 0, _, _, _ => []
  | _ + 1, _, _, p => branchWalkToDyckSteps p

private lemma walkToDyckSteps_count_balance {D : ℕ} {u v : RegularTreeVertex D}
    (p : (regularTreeGraph D).Walk u v) :
    ((walkToDyckSteps p).count DyckStep.U : ℤ) -
        ((walkToDyckSteps p).count DyckStep.D : ℤ) =
      (vertexDepth v : ℤ) - (vertexDepth u : ℤ) := by
  cases D with
  | zero =>
    have huv : u = v := Subsingleton.elim (α := Unit) u v
    subst huv; simp [walkToDyckSteps]
  | succ k => exact branchWalkToDyckSteps_count_balance p

private lemma walkToDyckSteps_take {D : ℕ} {u v : RegularTreeVertex D}
    (p : (regularTreeGraph D).Walk u v) (m : ℕ) :
    walkToDyckSteps (p.take m) = (walkToDyckSteps p).take m := by
  cases D with
  | zero => simp [walkToDyckSteps]
  | succ k => exact branchWalkToDyckSteps_take p m

private lemma walkToDyckSteps_take_balance {D : ℕ} {u v : RegularTreeVertex D}
    (p : (regularTreeGraph D).Walk u v) (i : ℕ) :
    (((walkToDyckSteps p).take i).count DyckStep.U : ℤ) -
        (((walkToDyckSteps p).take i).count DyckStep.D : ℤ) =
      (vertexDepth (p.getVert i) : ℤ) - (vertexDepth u : ℤ) := by
  rw [← walkToDyckSteps_take]; exact walkToDyckSteps_count_balance (p.take i)

private lemma walkToDyckSteps_bridge_eq {D n : ℕ} (w : TreeBridgeWalk D n) :
    (walkToDyckSteps w.val).count DyckStep.U = (walkToDyckSteps w.val).count DyckStep.D := by
  have hbal := walkToDyckSteps_count_balance w.val; omega

private lemma walkToDyckSteps_bridge_prefix {D n : ℕ} (w : TreeBridgeWalk D n) (i : ℕ) :
    ((walkToDyckSteps w.val).take i).count DyckStep.D ≤
      ((walkToDyckSteps w.val).take i).count DyckStep.U := by
  have hbi := walkToDyckSteps_take_balance w.val i
  have h0 : vertexDepth (regularTreeRoot D) = 0 := by cases D <;> simp [vertexDepth]
  rw [h0] at hbi; omega

private lemma walkToDyckSteps_bridge_semilength {D n : ℕ} (w : TreeBridgeWalk D n) :
    ({ toList := walkToDyckSteps w.val
       count_U_eq_count_D := walkToDyckSteps_bridge_eq w
       count_D_le_count_U := walkToDyckSteps_bridge_prefix w } : DyckWord).semilength = n := by
  have h2 := DyckWord.two_mul_semilength_eq_length (p :=
    { toList := walkToDyckSteps w.val
      count_U_eq_count_D := walkToDyckSteps_bridge_eq w
      count_D_le_count_U := walkToDyckSteps_bridge_prefix w })
  obtain ⟨w_raw, hw_len⟩ := w
  have hl : (walkToDyckSteps w_raw).length = 2 * n := by
    cases D with
    | zero =>
      cases w_raw with
      | nil => rw [Walk.length_nil] at hw_len; simp [walkToDyckSteps, ← hw_len]
      | cons hadj _ =>
        exact False.elim (by rw [regularTreeGraph_zero, bot_adj] at hadj; exact hadj)
    | succ k =>
      let w_b : (regularTreeBranchGraph k).Walk .base .base := w_raw
      change (branchWalkToDyckSteps w_b).length = 2 * n
      rw [length_branchWalkToDyckSteps]; exact hw_len
  change 2 * _ = (walkToDyckSteps w_raw).length at h2; omega

/-- Radial projection of a `2 * n`-step root-to-root walk in `regularTreeGraph D` onto a
`DyckWord` of semilength `n`. -/
def walkToDyckWord {D n : ℕ} (w : TreeBridgeWalk D n) :
    {p : DyckWord // p.semilength = n} :=
  ⟨⟨walkToDyckSteps w.val, walkToDyckSteps_bridge_eq w, walkToDyckSteps_bridge_prefix w⟩,
    walkToDyckSteps_bridge_semilength w⟩

/-- The underlying step list of `walkToDyckWord w` is `walkToDyckSteps w.val`. -/
@[simp]
theorem walkToDyckWord_toList {D n : ℕ} (w : TreeBridgeWalk D n) :
    (walkToDyckWord w).1.toList = walkToDyckSteps w.val := by
  unfold walkToDyckWord; rfl

/-- Height (up-steps minus down-steps) of a `DyckWord` after `i` steps. -/
@[expose] def dyckHeight (p : DyckWord) (i : ℕ) : ℕ :=
  (p.toList.take i).count DyckStep.U - (p.toList.take i).count DyckStep.D

/-- Definitional expansion of `dyckHeight`. -/
theorem dyckHeight_def (p : DyckWord) (i : ℕ) :
    dyckHeight p i = (p.toList.take i).count DyckStep.U - (p.toList.take i).count DyckStep.D :=
  rfl

/-- Maximum height attained by a `DyckWord`. -/
@[expose] def dyckMaxHeight (p : DyckWord) : ℕ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    fun i : Fin (2 * p.semilength + 1) ↦ dyckHeight p i.1

/-- Definitional expansion of `dyckMaxHeight`. -/
theorem dyckMaxHeight_def (p : DyckWord) :
    dyckMaxHeight p =
      Finset.sup' Finset.univ Finset.univ_nonempty
        fun i : Fin (2 * p.semilength + 1) ↦ dyckHeight p i.1 := rfl

/-- Characterization of `dyckMaxHeight p ≤ M`. -/
theorem dyckMaxHeight_le_iff {p : DyckWord} {M : ℕ} :
    dyckMaxHeight p ≤ M ↔ ∀ i : Fin (2 * p.semilength + 1), dyckHeight p i.1 ≤ M := by
  rw [dyckMaxHeight_def, Finset.sup'_le_iff]
  simp

/-- Characterization of `M ≤ dyckMaxHeight p`. -/
theorem le_dyckMaxHeight_iff {p : DyckWord} {M : ℕ} :
    M ≤ dyckMaxHeight p ↔ ∃ i : Fin (2 * p.semilength + 1), M ≤ dyckHeight p i.1 := by
  rw [dyckMaxHeight_def, Finset.le_sup'_iff]
  simp

/-- Along a `TreeBridgeWalk D n`, the vertex distance from the root at time `j` equals the height
of its radial Dyck projection at time `j`. -/
theorem dist_getVert_eq_dyckHeight {D n : ℕ} (w : TreeBridgeWalk D n) (j : ℕ) :
    (regularTreeGraph D).dist (regularTreeRoot D) (w.val.getVert j) =
      dyckHeight (walkToDyckWord w).1 j := by
  rw [dist_regularTreeGraph_root, dyckHeight_def]
  have hbi := walkToDyckSteps_take_balance w.val j
  have h0 : vertexDepth (regularTreeRoot D) = 0 := by cases D <;> simp [vertexDepth]
  have hpre := (walkToDyckWord w).1.count_D_le_count_U j
  rw [h0] at hbi
  rw [walkToDyckWord_toList]; omega

/-- The maximum root-distance of a tree bridge walk equals the maximum height of its radial Dyck
projection. -/
theorem treeBridgeMaxDist_eq_dyckMaxHeight {D n : ℕ} (w : TreeBridgeWalk D n) :
    treeBridgeMaxDist w = dyckMaxHeight (walkToDyckWord w).1 := by
  apply le_antisymm
  · rw [treeBridgeMaxDist_le_iff]; intro j; rw [dist_getVert_eq_dyckHeight]
    exact dyckMaxHeight_le_iff.mp le_rfl ⟨j.1, by rw [(walkToDyckWord w).2]; exact j.isLt⟩
  · rw [dyckMaxHeight_le_iff]; intro i
    have hi : i.1 < 2 * n + 1 := by
      have h : i.1 < 2 * (walkToDyckWord w).1.semilength + 1 := i.2
      have h2 := (walkToDyckWord w).2
      omega
    rw [← dist_getVert_eq_dyckHeight w i.1]
    exact treeBridgeMaxDist_le_iff.mp le_rfl ⟨i.1, hi⟩

/-- Number of positive excursions (top-level irreducible Dyck summands) of a `DyckWord`. -/
@[expose] def dyckExcursionCount (p : DyckWord) : ℕ :=
  if p = 0 then 0 else 1 + dyckExcursionCount p.outsidePart
termination_by p.semilength
decreasing_by exact DyckWord.semilength_outsidePart_lt ‹_›

/-- `dyckExcursionCount 0 = 0`. -/
@[simp, grind =]
theorem dyckExcursionCount_zero : dyckExcursionCount 0 = 0 := by
  rw [dyckExcursionCount, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Definitional recursion of `dyckExcursionCount`. -/
theorem dyckExcursionCount_def (p : DyckWord) :
    dyckExcursionCount p = if p = 0 then 0 else 1 + dyckExcursionCount p.outsidePart := by
  rw [dyckExcursionCount]

/-- Step expansion `dyckExcursionCount p = 1 + dyckExcursionCount p.outsidePart` for `p ≠ 0`. -/
theorem dyckExcursionCount_of_ne_zero {p : DyckWord} (hp : p ≠ 0) :
    dyckExcursionCount p = 1 + dyckExcursionCount p.outsidePart := by
  rw [dyckExcursionCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]

/-- Excursion count satisfies `dyckExcursionCount (x.nest + y) = 1 + dyckExcursionCount y`. -/
@[simp, grind =]
theorem dyckExcursionCount_nest_add (x y : DyckWord) :
    dyckExcursionCount (x.nest + y) = 1 + dyckExcursionCount y := by
  have hne : x.nest + y ≠ 0 := fun h ↦ by
    have hs := congrArg DyckWord.semilength h; simp at hs
  rw [dyckExcursionCount, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]

/-- A nonempty `DyckWord` has at least one positive excursion. -/
theorem dyckExcursionCount_pos {p : DyckWord} (hp : p ≠ 0) : 0 < dyckExcursionCount p := by
  rw [dyckExcursionCount, ite_eq_right_iff.mpr fun h ↦ absurd h hp]; omega

/-- Every `DyckWord` has at most `p.semilength` excursions. -/
theorem dyckExcursionCount_le_semilength (p : DyckWord) :
    dyckExcursionCount p ≤ p.semilength := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [dyckExcursionCount, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    have ih := dyckExcursionCount_le_semilength p.outsidePart
    have hs := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
    omega
termination_by p.semilength
decreasing_by exact DyckWord.semilength_outsidePart_lt hp

/-- Every `DyckWord` of semilength `n ≥ 1` has `1 ≤ dyckExcursionCount p`. -/
theorem one_le_dyckExcursionCount {p : DyckWord} (hp : 1 ≤ p.semilength) :
    1 ≤ dyckExcursionCount p :=
  dyckExcursionCount_pos fun h0 ↦ by rw [h0, DyckWord.semilength_zero] at hp; omega

private lemma catalan_pos' (n : ℕ) : 0 < catalan n := by
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  nlinarith

/-- Uniform probability of an event `E` on `DyckWord`s of semilength `n`. -/
@[expose] noncomputable def dyckProb (n : ℕ) (E : {p : DyckWord // p.semilength = n} → Prop) : ℝ :=
  let _ := Classical.propDecidable
  ((Finset.univ.filter E).card : ℝ) / (catalan n : ℝ)

/-- Definitional expansion of `dyckProb`. -/
theorem dyckProb_def (n : ℕ) (E : {p : DyckWord // p.semilength = n} → Prop) :
    dyckProb n E = let _ := Classical.propDecidable
      ((Finset.univ.filter E).card : ℝ) / (catalan n : ℝ) := rfl

/-- Conditional expansion of `dyckProb` under any `DecidablePred E` instance. -/
theorem dyckProb_eq_card_filter_div (n : ℕ) (E : {p : DyckWord // p.semilength = n} → Prop)
    [DecidablePred E] :
    dyckProb n E = ((Finset.univ.filter E).card : ℝ) / (catalan n : ℝ) := by
  rw [dyckProb_def]; dsimp only
  congr 3; ext p; simp

/-- `dyckProb` is nonnegative. -/
theorem dyckProb_nonneg (n : ℕ) (E : {p : DyckWord // p.semilength = n} → Prop) :
    0 ≤ dyckProb n E := by
  rw [dyckProb_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `dyckProb` is at most `1`. -/
theorem dyckProb_le_one (n : ℕ) (E : {p : DyckWord // p.semilength = n} → Prop) :
    dyckProb n E ≤ 1 := by
  classical
  rw [dyckProb_def, ← DyckWord.card_dyckWord_semilength_eq_catalan n]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_filter_le Finset.univ E).trans_eq Finset.card_univ

/-- Monotonicity of `dyckProb`. -/
theorem dyckProb_mono {n : ℕ} {E F : {p : DyckWord // p.semilength = n} → Prop}
    (hEF : ∀ p, E p → F p) : dyckProb n E ≤ dyckProb n F := by
  classical
  rw [dyckProb_def, dyckProb_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg _)
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hEF p hp.2⟩

/-- Complement rule for `dyckProb`. -/
theorem dyckProb_add_compl (n : ℕ) (E : {p : DyckWord // p.semilength = n} → Prop) :
    dyckProb n E + dyckProb n (fun p ↦ ¬ E p) = 1 := by
  classical
  rw [dyckProb_def, dyckProb_def, ← add_div, ← Nat.cast_add,
    Finset.card_filter_add_card_filter_not, Finset.card_univ,
    DyckWord.card_dyckWord_semilength_eq_catalan]
  exact div_self (Nat.cast_ne_zero.mpr (catalan_pos' n).ne')

private def branchChildrenCount (k : ℕ) : RegularTreeBranch k → ℕ
  | .base => k + 1
  | .branch _ _ => k

private def branchChild {k : ℕ} :
    (v : RegularTreeBranch k) → Fin (branchChildrenCount k v) → RegularTreeBranch k
  | .base, j => RegularTreeBranch.branch j []
  | .branch j l, c => RegularTreeBranch.branch j (c :: l)

private lemma branchChild_parent {k : ℕ} (v : RegularTreeBranch k)
    (c : Fin (branchChildrenCount k v)) : (branchChild v c).parent = some v := by
  cases v <;> rfl

private lemma branchChild_ne_base {k : ℕ} (v : RegularTreeBranch k)
    (c : Fin (branchChildrenCount k v)) : branchChild v c ≠ .base := by
  cases v <;> simp [branchChild]

private lemma branchChild_injective {k : ℕ} (v : RegularTreeBranch k) :
    Function.Injective (branchChild v) := by
  intro c₁ c₂ h; cases v with
  | base => exact (RegularTreeBranch.branch.inj h).1
  | branch j l => exact (List.cons.inj (RegularTreeBranch.branch.inj h).2).1

private lemma exists_branchChild_of_parent_eq_some {k : ℕ} {v u : RegularTreeBranch k}
    (h : u.parent = some v) : ∃ c : Fin (branchChildrenCount k v), branchChild v c = u := by
  cases u with
  | base => simp at h
  | branch j l =>
    cases l with
    | nil =>
      simp only [RegularTreeBranch.parent_branch_nil, Option.some.injEq] at h
      subst h; exact ⟨j, rfl⟩
    | cons c₀ l =>
      simp only [RegularTreeBranch.parent_branch_cons, Option.some.injEq] at h
      subst h; exact ⟨c₀, rfl⟩

private lemma dyckWord_toList_decomp {p : DyckWord} (hp : p ≠ 0) :
    p.toList = DyckStep.U :: (p.insidePart.toList ++ [DyckStep.D] ++ p.outsidePart.toList) := by
  have h := congrArg DyckWord.toList (DyckWord.nest_insidePart_add_outsidePart hp)
  have h1 : (p.insidePart.nest + p.outsidePart).toList =
      p.insidePart.nest.toList ++ p.outsidePart.toList := rfl
  have h2 : p.insidePart.nest.toList = [DyckStep.U] ++ p.insidePart.toList ++ [DyckStep.D] := rfl
  rw [h1, h2] at h; simpa [List.append_assoc] using h.symm

private lemma branchWalk_cons_of_steps_cons {k : ℕ} {u v : RegularTreeBranch k}
    (w : (regularTreeBranchGraph k).Walk u v) {s : DyckStep} {rest : List DyckStep}
    (hw : branchWalkToDyckSteps w = s :: rest) :
    ∃ (mid : RegularTreeBranch k) (h : (regularTreeBranchGraph k).Adj u mid)
      (w' : (regularTreeBranchGraph k).Walk mid v), w = Walk.cons h w' := by
  cases w with
  | nil => simp [branchWalkToDyckSteps_nil] at hw
  | @cons _ mid _ h w' => exact ⟨mid, h, w', rfl⟩

private lemma branchWalk_head_step {k : ℕ} {a b u : RegularTreeBranch k}
    (h : (regularTreeBranchGraph k).Adj a b) (w : (regularTreeBranchGraph k).Walk b u) :
    (∀ {s}, branchWalkToDyckSteps (.cons h w) = DyckStep.U :: s → b.parent = some a) ∧
    (∀ {s}, branchWalkToDyckSteps (.cons h w) = DyckStep.D :: s → a.parent = some b) := by
  simp only [branchWalkToDyckSteps_cons, List.cons.injEq]
  constructor
  · intro s hs
    have hbd : b.depth = a.depth + 1 := by
      by_contra hne
      have hf : (if b.depth = a.depth + 1 then DyckStep.U else DyckStep.D) = DyckStep.D :=
        ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hne
      rw [hf] at hs; cases hs.1
    rcases RegularTreeBranch.depth_adj_cases h with ⟨hp, _⟩ | ⟨_, hd⟩
    · exact hp
    · omega
  · intro s hs
    have hbd : b.depth ≠ a.depth + 1 := by
      intro htrue
      have heq : (if b.depth = a.depth + 1 then DyckStep.U else DyckStep.D) = DyckStep.U :=
        ite_eq_left_iff.mpr fun hnot ↦ absurd htrue hnot
      rw [heq] at hs; cases hs.1
    rcases RegularTreeBranch.depth_adj_cases h with ⟨_, hd⟩ | ⟨hp, _⟩
    · exact absurd hd hbd
    · exact hp

private lemma walk_eq_start_of_branchWalkToDyckSteps_eq (k m : ℕ) :
    ∀ (p : DyckWord), p.semilength = m →
      ∀ (v u : RegularTreeBranch k) (w : (regularTreeBranchGraph k).Walk v u),
        branchWalkToDyckSteps w = p.toList → u = v := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hpm v u w hw
    by_cases hp : p = 0
    · subst hp
      have hl := congrArg List.length hw
      rw [length_branchWalkToDyckSteps] at hl
      exact (Walk.eq_of_length_eq_zero hl).symm
    · rw [dyckWord_toList_decomp hp] at hw
      cases w with
      | nil => simp [branchWalkToDyckSteps_nil] at hw
      | @cons _ v₁ _ h₁ w' =>
        have hv₁_par := (branchWalk_head_step h₁ w').1 hw
        simp only [branchWalkToDyckSteps_cons, List.cons.injEq] at hw
        let lenIn := 2 * p.insidePart.semilength
        have hlenIn : p.insidePart.toList.length = lenIn :=
          p.insidePart.two_mul_semilength_eq_length.symm
        have hw_in : branchWalkToDyckSteps (w'.take lenIn) = p.insidePart.toList := by
          rw [branchWalkToDyckSteps_take, hw.2, List.append_assoc,
            List.take_append_of_le_length hlenIn.ge, List.take_of_length_le hlenIn.le]
        have hmid_eq : w'.getVert lenIn = v₁ :=
          ih _ (hpm ▸ DyckWord.semilength_insidePart_lt hp) p.insidePart rfl _ _
            (w'.take lenIn) hw_in
        have hw_rest : branchWalkToDyckSteps (w'.drop lenIn) =
            DyckStep.D :: p.outsidePart.toList := by
          rw [branchWalkToDyckSteps_drop, hw.2, List.append_assoc,
            List.drop_append_of_le_length hlenIn.ge, List.drop_of_length_le hlenIn.le,
            List.nil_append]; rfl
        obtain ⟨mid, h₂, w_out, hd⟩ := branchWalk_cons_of_steps_cons (w'.drop lenIn) hw_rest
        rw [hd] at hw_rest
        have hmid_par := (branchWalk_head_step h₂ w_out).2 hw_rest
        simp only [branchWalkToDyckSteps_cons, List.cons.injEq] at hw_rest
        have h1 : (w'.getVert lenIn).parent = some v :=
          (congrArg RegularTreeBranch.parent hmid_eq).trans hv₁_par
        have hv₂_v : mid = v := Option.some.inj (hmid_par.symm.trans h1)
        exact (ih _ (hpm ▸ DyckWord.semilength_outsidePart_lt hp) p.outsidePart rfl mid u w_out
          hw_rest.2).trans hv₂_v

private abbrev ClosedBranchWalk (k : ℕ) (v : RegularTreeBranch k) (p : DyckWord) : Type :=
  {w : (regularTreeBranchGraph k).Walk v v // branchWalkToDyckSteps w = p.toList}

private instance instFintypeClosedBranchWalk (k : ℕ) (v : RegularTreeBranch k) (p : DyckWord) :
    Fintype (ClosedBranchWalk k v p) :=
  let e : ClosedBranchWalk k v p ≃
      {w : {w : (regularTreeBranchGraph k).Walk v v // w.length = p.toList.length} //
        branchWalkToDyckSteps w.1 = p.toList} :=
    { toFun := fun w ↦ ⟨⟨w.1, by
        simpa only [length_branchWalkToDyckSteps] using congrArg List.length w.2⟩, w.2⟩
      invFun := fun w ↦ ⟨w.1.1, w.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  Fintype.ofEquiv _ e.symm

private noncomputable def closedBranchWalkDecompEquiv {k : ℕ} (v : RegularTreeBranch k)
    {p : DyckWord} (hp : p ≠ 0) :
    (Σ c : Fin (branchChildrenCount k v),
        ClosedBranchWalk k (branchChild v c) p.insidePart ×
        ClosedBranchWalk k v p.outsidePart) ≃
      ClosedBranchWalk k v p :=
  let lenIn := 2 * p.insidePart.semilength
  let toFun : (Σ c : Fin (branchChildrenCount k v),
      ClosedBranchWalk k (branchChild v c) p.insidePart ×
      ClosedBranchWalk k v p.outsidePart) → ClosedBranchWalk k v p := fun ⟨c, wIn, wOut⟩ ↦
    let v₁ := branchChild v c
    let hpar : v₁.parent = some v := branchChild_parent v c
    ⟨Walk.cons (regularTreeBranchGraph_adj.mpr (Or.inl hpar))
      (wIn.1.append (Walk.cons (regularTreeBranchGraph_adj.mpr (Or.inr hpar)) wOut.1)), by
      have hv₁_depth : v₁.depth = v.depth + 1 := RegularTreeBranch.depth_of_parent_eq_some hpar
      have hv_ne : v.depth ≠ v₁.depth + 1 := by omega
      simp only [branchWalkToDyckSteps_cons, branchWalkToDyckSteps_append]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv₁_depth h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hv_ne), wIn.2, wOut.2,
        dyckWord_toList_decomp hp, List.append_assoc]; rfl⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · rintro ⟨c₁, wIn₁, wOut₁⟩ ⟨c₂, wIn₂, wOut₂⟩ heq
      have hval := congrArg Subtype.val heq
      have hsnd : branchChild v c₁ = branchChild v c₂ := by
        simpa [toFun] using congrArg (fun x : (regularTreeBranchGraph k).Walk v v ↦ x.getVert 1)
          hval
      obtain rfl := branchChild_injective v hsnd
      have hsupp := congrArg Walk.support hval
      simp only [toFun, Walk.support_cons, List.cons.injEq, true_and] at hsupp
      have hlenIn : wIn₁.1.length = lenIn := by
        have hl := congrArg List.length wIn₁.2
        rw [length_branchWalkToDyckSteps] at hl
        exact hl.trans p.insidePart.two_mul_semilength_eq_length.symm
      have hlenIn₂ : wIn₂.1.length = lenIn := by
        have hl := congrArg List.length wIn₂.2
        rw [length_branchWalkToDyckSteps] at hl
        exact hl.trans p.insidePart.two_mul_semilength_eq_length.symm
      have hwIn : wIn₁ = wIn₂ := Subtype.ext <| Walk.ext_support <| by
        have htake := congrArg (List.take (lenIn + 1)) hsupp
        rw [Walk.support_append,
          List.take_append_of_le_length (by rw [Walk.length_support, hlenIn]),
          Walk.support_append,
          List.take_append_of_le_length (by rw [Walk.length_support, hlenIn₂]),
          List.take_of_length_le (by rw [Walk.length_support, hlenIn]),
          List.take_of_length_le (by rw [Walk.length_support, hlenIn₂])] at htake
        exact htake
      have hwOut : wOut₁ = wOut₂ := Subtype.ext <| Walk.ext_support <| by
        have hdrop := congrArg (List.drop (lenIn + 1)) hsupp
        rw [Walk.support_append,
          List.drop_append_of_le_length (by rw [Walk.length_support, hlenIn]),
          Walk.support_append,
          List.drop_append_of_le_length (by rw [Walk.length_support, hlenIn₂]),
          List.drop_of_length_le (by rw [Walk.length_support, hlenIn]),
          List.drop_of_length_le (by rw [Walk.length_support, hlenIn₂]),
          List.nil_append, List.nil_append, Walk.support_cons, Walk.support_cons,
          List.tail_cons, List.tail_cons] at hdrop
        exact hdrop
      subst hwIn hwOut; rfl
    · intro w
      obtain ⟨w_raw, hw_steps⟩ := w
      rw [dyckWord_toList_decomp hp] at hw_steps
      cases w_raw with
      | nil => simp [branchWalkToDyckSteps_nil] at hw_steps
      | @cons _ v₁ _ h₁ w' =>
        have hv₁_par := (branchWalk_head_step h₁ w').1 hw_steps
        simp only [branchWalkToDyckSteps_cons, List.cons.injEq] at hw_steps
        obtain ⟨c, rfl⟩ := exists_branchChild_of_parent_eq_some hv₁_par
        have hlenIn : p.insidePart.toList.length = lenIn :=
          p.insidePart.two_mul_semilength_eq_length.symm
        have hw_in : branchWalkToDyckSteps (w'.take lenIn) = p.insidePart.toList := by
          rw [branchWalkToDyckSteps_take, hw_steps.2, List.append_assoc,
            List.take_append_of_le_length hlenIn.ge, List.take_of_length_le hlenIn.le]
        have hmid_eq : w'.getVert lenIn = branchChild v c :=
          walk_eq_start_of_branchWalkToDyckSteps_eq k _ p.insidePart rfl _ _ (w'.take lenIn) hw_in
        have hw_rest : branchWalkToDyckSteps (w'.drop lenIn) =
            DyckStep.D :: p.outsidePart.toList := by
          rw [branchWalkToDyckSteps_drop, hw_steps.2, List.append_assoc,
            List.drop_append_of_le_length hlenIn.ge, List.drop_of_length_le hlenIn.le,
            List.nil_append]; rfl
        obtain ⟨mid, h₂, w_out, hd⟩ := branchWalk_cons_of_steps_cons (w'.drop lenIn) hw_rest
        rw [hd] at hw_rest
        have hmid_par := (branchWalk_head_step h₂ w_out).2 hw_rest
        simp only [branchWalkToDyckSteps_cons, List.cons.injEq] at hw_rest
        have h1 : (w'.getVert lenIn).parent = some v :=
          (congrArg RegularTreeBranch.parent hmid_eq).trans hv₁_par
        have hv₂_v : mid = v := Option.some.inj (hmid_par.symm.trans h1)
        let wIn : ClosedBranchWalk k (branchChild v c) p.insidePart :=
          ⟨(w'.take lenIn).copy rfl hmid_eq, by simpa using hw_in⟩
        let wOut : ClosedBranchWalk k v p.outsidePart :=
          ⟨w_out.copy hv₂_v rfl, by simpa using hw_rest.2⟩
        refine ⟨⟨c, wIn, wOut⟩, Subtype.ext ?_⟩
        apply Walk.ext_support
        have hsupp_app := congrArg Walk.support (Walk.append_take_drop_eq w' lenIn)
        rw [hd] at hsupp_app
        simp only [toFun, Walk.support_cons, Walk.support_append, Walk.support_copy,
          List.tail_cons, wIn, wOut]
        rw [← hsupp_app, Walk.support_append, Walk.support_cons, List.tail_cons]
  Equiv.ofBijective toFun hbij

private lemma card_closedBranchWalk_nonbase (k m : ℕ) :
    ∀ (p : DyckWord), p.semilength = m →
      ∀ (v : RegularTreeBranch k), v ≠ .base →
        Fintype.card (ClosedBranchWalk k v p) = k ^ p.semilength := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hpm v hv
    by_cases hp : p = 0
    · subst hp
      have : Unique (ClosedBranchWalk k v 0) := ⟨⟨⟨.nil, rfl⟩⟩, fun ⟨w, hw⟩ ↦ Subtype.ext <| by
        cases w with
        | nil => rfl
        | cons _ _ => simp [branchWalkToDyckSteps_cons] at hw⟩
      simp
    · rw [← Fintype.card_congr (closedBranchWalkDecompEquiv v hp)]
      have hcnt : branchChildrenCount k v = k := by cases v <;> simp_all [branchChildrenCount]
      have hcard_fn : ∀ c : Fin (branchChildrenCount k v),
          Fintype.card (ClosedBranchWalk k (branchChild v c) p.insidePart ×
            ClosedBranchWalk k v p.outsidePart) =
            k ^ p.insidePart.semilength * k ^ p.outsidePart.semilength := fun c ↦ by
        rw [Fintype.card_prod, ih _ (hpm ▸ DyckWord.semilength_insidePart_lt hp) p.insidePart rfl _
          (branchChild_ne_base v c),
          ih _ (hpm ▸ DyckWord.semilength_outsidePart_lt hp) p.outsidePart rfl v hv]
      rw [Fintype.card_sigma, Finset.sum_congr rfl fun c _ ↦ hcard_fn c, Finset.sum_const,
        Finset.card_fin, hcnt, smul_eq_mul,
        ← DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp]
      ring

private lemma card_closedBranchWalk_base (k m : ℕ) :
    ∀ (p : DyckWord), p.semilength = m →
      Fintype.card (ClosedBranchWalk k .base p) =
        (k + 1) ^ dyckExcursionCount p * k ^ (p.semilength - dyckExcursionCount p) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hpm
    by_cases hp : p = 0
    · subst hp
      have : Unique (ClosedBranchWalk k .base 0) := ⟨⟨⟨.nil, rfl⟩⟩, fun ⟨w, hw⟩ ↦ Subtype.ext <| by
        cases w with
        | nil => rfl
        | cons _ _ => simp [branchWalkToDyckSteps_cons] at hw⟩
      simp
    · rw [← Fintype.card_congr (closedBranchWalkDecompEquiv .base hp)]
      have hcard_fn : ∀ c : Fin (branchChildrenCount k .base),
          Fintype.card (ClosedBranchWalk k (branchChild .base c) p.insidePart ×
            ClosedBranchWalk k .base p.outsidePart) =
            k ^ p.insidePart.semilength *
              ((k + 1) ^ dyckExcursionCount p.outsidePart *
                k ^ (p.outsidePart.semilength - dyckExcursionCount p.outsidePart)) := fun c ↦ by
        rw [Fintype.card_prod,
          card_closedBranchWalk_nonbase k _ p.insidePart rfl _ (branchChild_ne_base .base c),
          ih _ (hpm ▸ DyckWord.semilength_outsidePart_lt hp) p.outsidePart rfl]
      rw [Fintype.card_sigma, Finset.sum_congr rfl fun c _ ↦ hcard_fn c, Finset.sum_const,
        Finset.card_fin, show branchChildrenCount k .base = k + 1 from rfl, smul_eq_mul]
      have hexc : dyckExcursionCount p = 1 + dyckExcursionCount p.outsidePart := by
        rw [dyckExcursionCount, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      have hle_out := dyckExcursionCount_le_semilength p.outsidePart
      have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
      have hexp : p.insidePart.semilength +
          (p.outsidePart.semilength - dyckExcursionCount p.outsidePart) =
          p.semilength - dyckExcursionCount p := by omega
      rw [← hexp, hexc, pow_add, pow_add, pow_one]; ring

/-- Exact fiber cardinality of the radial Dyck projection: for every `D ≥ 1`, `n : ℕ`, and
`DyckWord` `p` of semilength `n`, the number of `2 * n`-step closed walks on `regularTreeGraph D`
projecting to `p` is `D ^ dyckExcursionCount p * (D - 1) ^ (n - dyckExcursionCount p)`. -/
theorem card_treeBridgeWalk_preimage_eq {D : ℕ} (hD : 1 ≤ D) (n : ℕ)
    (p : {p : DyckWord // p.semilength = n}) :
    (Finset.univ.filter fun w : TreeBridgeWalk D n ↦ walkToDyckWord w = p).card =
      D ^ dyckExcursionCount p.1 * (D - 1) ^ (n - dyckExcursionCount p.1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hbij :
      (Finset.univ.filter fun w : TreeBridgeWalk (k + 1) n ↦ walkToDyckWord w = p).card =
        Fintype.card (ClosedBranchWalk k .base p.1) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w.val, by
          simpa [walkToDyckWord, walkToDyckSteps] using
            congrArg (fun q : {q : DyckWord // q.semilength = n} ↦ q.1.toList)
              (Finset.mem_filter.mp hw).2⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨⟨w, by
          have hlen := congrArg List.length hw
          rw [length_branchWalkToDyckSteps, DyckWord.two_mul_semilength_eq_length.symm, p.2]
            at hlen
          exact hlen⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (DyckWord.ext (by
            simpa [walkToDyckWord, walkToDyckSteps] using hw))⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hbij, card_closedBranchWalk_base k n p.1 p.2, p.2, Nat.add_sub_cancel]

/-- Exact Radon--Nikodym identity between the radial projection of the tree-bridge law and the
uniform Dyck law: for `D ≥ 2` and `v = D / (D - 1)`, the pushforward weight of `p` is
proportional to `v ^ dyckExcursionCount p`. -/
theorem treeBridgeProb_preimage_eq_dyckRatio {D : ℕ} (hD : 2 ≤ D) (n : ℕ)
    (E : {p : DyckWord // p.semilength = n} → Prop) :
    let v : ℝ := (D : ℝ) / ((D : ℝ) - 1)
    treeBridgeProb D n (fun w ↦ E (walkToDyckWord w)) =
      (let _ := Classical.propDecidable
        ∑ p ∈ Finset.univ.filter E, v ^ dyckExcursionCount p.1) /
        ∑ p : {p : DyckWord // p.semilength = n}, v ^ dyckExcursionCount p.1 := by
  classical
  intro v
  have hD1 : 1 ≤ D := by omega
  have hDm1_pos : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hpow_ne : ((D : ℝ) - 1) ^ n ≠ 0 := (pow_pos hDm1_pos n).ne'
  have hfiber_real : ∀ p : {p : DyckWord // p.semilength = n},
      ((Finset.univ.filter fun w : TreeBridgeWalk D n ↦ walkToDyckWord w = p).card : ℝ) =
        ((D : ℝ) - 1) ^ n * v ^ dyckExcursionCount p.1 := by
    intro p
    rw [card_treeBridgeWalk_preimage_eq hD1 n p]
    have hle : dyckExcursionCount p.1 ≤ n :=
      (dyckExcursionCount_le_semilength p.1).trans_eq p.2
    have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by rw [Nat.cast_sub hD1, Nat.cast_one]
    push_cast; rw [hcast]
    have hsplit : ((D : ℝ) - 1) ^ n =
        ((D : ℝ) - 1) ^ dyckExcursionCount p.1 *
          ((D : ℝ) - 1) ^ (n - dyckExcursionCount p.1) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    calc
      (D : ℝ) ^ dyckExcursionCount p.1 * ((D : ℝ) - 1) ^ (n - dyckExcursionCount p.1)
        = (((D : ℝ) - 1) ^ dyckExcursionCount p.1 * v ^ dyckExcursionCount p.1) *
            ((D : ℝ) - 1) ^ (n - dyckExcursionCount p.1) := by
          rw [← mul_pow]; simp [v, mul_div_cancel₀ _ hDm1_pos.ne']
      _ = ((D : ℝ) - 1) ^ n * v ^ dyckExcursionCount p.1 := by rw [hsplit]; ring
  have hcard_event : ∀ F : {p : DyckWord // p.semilength = n} → Prop,
      ((Finset.univ.filter fun w : TreeBridgeWalk D n ↦ F (walkToDyckWord w)).card : ℝ) =
        ((D : ℝ) - 1) ^ n * ∑ p ∈ Finset.univ.filter F, v ^ dyckExcursionCount p.1 := by
    intro F
    have hpart : (Finset.univ.filter fun w : TreeBridgeWalk D n ↦ F (walkToDyckWord w)).card =
        ∑ p ∈ Finset.univ.filter F,
          (Finset.univ.filter fun w : TreeBridgeWalk D n ↦ walkToDyckWord w = p).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, exists_eq_right']
      · intro p _ q _ hpq
        rw [Function.onFun, Finset.disjoint_left]
        intro w hw1 hw2
        exact hpq ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
    rw [hpart, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ hfiber_real p
  have hcard_total : (Fintype.card (TreeBridgeWalk D n) : ℝ) =
      ((D : ℝ) - 1) ^ n *
        ∑ p : {p : DyckWord // p.semilength = n}, v ^ dyckExcursionCount p.1 := by
    simpa [Finset.card_univ] using hcard_event (fun _ ↦ True)
  rw [treeBridgeProb_def]
  dsimp only
  rw [hcard_event E, hcard_total, mul_div_mul_left _ _ hpow_ne]

end DyckProjection

end Papers.arxiv_2609_35213
