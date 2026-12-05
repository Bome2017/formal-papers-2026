module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sota Miyazawa, Taichiro Takagi, "Novel
   energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and
   integer partitions", arXiv:2605.30806 (v1), https://arxiv.org/abs/2605.30806. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Crystal.WordTensor

/-!
# Kyoto Path Model and Energy Functions for $U_q(\widehat{\mathfrak{sl}}_2)$ Crystals

Formalizes the rank-1 crystal calculus on bit words, the Kyoto path realization $B(\Lambda_a)$
($a \in \{0, 1\}$), $\tilde{e}_0, \tilde{f}_0$, the right and left energy functions $E_\to$,
$E_\gets^{\Lambda_a}$ with invariance/comparison identities, and $\mathcal{P}_{\Lambda_a}(n,
\mathrm{dim})$, $\mathcal{P}_{\Lambda_a}$, $\mathcal{C}_{\Lambda_a}(n, \mathrm{dim})$
(§1, §2.1, §4, §5.2 of arXiv:2605.30806v1).
-/

public section

namespace Papers.arxiv_2605_30806

open TauCeti NormalCrystal Finset SimpleGraph

/-! ### 1. Canonical $\mathfrak{sl}_2$ crystal on `Bool` words -/

/-- The unique simple-root node in the pinned `A₁` root datum base. -/
def sl2SimpleNode : (DynkinType.typeASimplyConnectedBase 1).support :=
  ⟨DynkinType.typeASimpleIndex 1 0,
    DynkinType.mem_typeASimplyConnectedBase_support.mpr (by simp)⟩
theorem sl2SimpleNode_def : sl2SimpleNode = ⟨DynkinType.typeASimpleIndex 1 0,
    DynkinType.mem_typeASimplyConnectedBase_support.mpr (by simp)⟩ := (rfl)
theorem sl2SimpleNode_eq (i : (DynkinType.typeASimplyConnectedBase 1).support) :
    i = sl2SimpleNode := by
  have hi := DynkinType.mem_typeASimplyConnectedBase_support.mp i.2
  ext; simp only [sl2SimpleNode_def, DynkinType.typeASimpleIndex_val]; omega
/-- Raising string length `ε₁` on bit words (`false` = `0`, `true` = `1`). -/
def wordEps1 (w : List Bool) : ℕ := typeAOneStdCrystal.wordCrystal.ε sl2SimpleNode w
/-- Lowering string length `φ₁` on bit words (`false` = `0`, `true` = `1`). -/
def wordPhi1 (w : List Bool) : ℕ := typeAOneStdCrystal.wordCrystal.φ sl2SimpleNode w
/-- Raising operator `ẽ₁` on bit words. -/
def wordE1 (w : List Bool) : Option (List Bool) :=
  typeAOneStdCrystal.wordCrystal.e sl2SimpleNode w
/-- Lowering operator `f̃₁` on bit words. -/
def wordF1 (w : List Bool) : Option (List Bool) :=
  typeAOneStdCrystal.wordCrystal.f sl2SimpleNode w
/-- Highest-weight predicate with respect to `ẽ₁` on bit words. -/
def wordIsF1Highest (w : List Bool) : Prop := typeAOneStdCrystal.wordCrystal.IsHighestWeight w
theorem wordEps1_def (w : List Bool) :
    wordEps1 w = typeAOneStdCrystal.wordCrystal.ε sl2SimpleNode w := (rfl)
theorem wordPhi1_def (w : List Bool) :
    wordPhi1 w = typeAOneStdCrystal.wordCrystal.φ sl2SimpleNode w := (rfl)
theorem wordE1_def (w : List Bool) :
    wordE1 w = typeAOneStdCrystal.wordCrystal.e sl2SimpleNode w := (rfl)
theorem wordF1_def (w : List Bool) :
    wordF1 w = typeAOneStdCrystal.wordCrystal.f sl2SimpleNode w := (rfl)
theorem wordIsF1Highest_def (w : List Bool) :
    wordIsF1Highest w ↔ typeAOneStdCrystal.wordCrystal.IsHighestWeight w := Iff.rfl
@[simp] theorem wordEps1_nil : wordEps1 [] = 0 := by simp [wordEps1_def]
@[simp] theorem wordPhi1_nil : wordPhi1 [] = 0 := by simp [wordPhi1_def]
@[simp] theorem wordE1_nil : wordE1 [] = none := by simp [wordE1_def]
@[simp] theorem wordF1_nil : wordF1 [] = none := by simp [wordF1_def]
@[simp] theorem wordEps1_cons_false (u : List Bool) :
    wordEps1 (false :: u) = wordEps1 u - 1 := by simp [wordEps1_def]
@[simp] theorem wordEps1_cons_true (u : List Bool) :
    wordEps1 (true :: u) = 1 + wordEps1 u := by simp [wordEps1_def]
@[simp] theorem wordPhi1_cons_false (u : List Bool) :
    wordPhi1 (false :: u) = wordPhi1 u + (1 - wordEps1 u) := by simp [wordPhi1_def, wordEps1_def]
@[simp] theorem wordPhi1_cons_true (u : List Bool) :
    wordPhi1 (true :: u) = wordPhi1 u := by simp [wordPhi1_def]
@[simp] theorem wordEps1_append (u v : List Bool) :
    wordEps1 (u ++ v) = wordEps1 u + (wordEps1 v - wordPhi1 u) := by
  simp [wordEps1_def, wordPhi1_def]
@[simp] theorem wordPhi1_append (u v : List Bool) :
    wordPhi1 (u ++ v) = wordPhi1 v + (wordPhi1 u - wordEps1 v) := by
  simp [wordEps1_def, wordPhi1_def]
@[simp] theorem wordIsF1Highest_iff_wordEps1_eq_zero (w : List Bool) :
    wordIsF1Highest w ↔ wordEps1 w = 0 := by
  rw [wordIsF1Highest_def, wordEps1_def, isHighestWeight_iff_forall_ε_eq_zero]
  exact ⟨fun h ↦ h sl2SimpleNode, fun h i ↦ by rw [sl2SimpleNode_eq i]; exact h⟩
@[simp] theorem wordE1_eq_none_iff (w : List Bool) : wordE1 w = none ↔ wordEps1 w = 0 := by
  rw [wordE1_def, wordEps1_def, ← ε_eq_zero_iff]
@[simp] theorem wordF1_eq_none_iff (w : List Bool) : wordF1 w = none ↔ wordPhi1 w = 0 := by
  rw [wordF1_def, wordPhi1_def, ← φ_eq_zero_iff]
theorem wordF1_eq_some_iff {w w' : List Bool} : wordF1 w = some w' ↔ wordE1 w' = some w :=
  f_eq_some_iff _
theorem length_of_wordE1_eq_some {w w' : List Bool} (h : wordE1 w = some w') :
    w'.length = w.length := length_of_wordCrystal_e_eq_some _ h
theorem length_of_wordF1_eq_some {w w' : List Bool} (h : wordF1 w = some w') :
    w'.length = w.length := length_of_wordCrystal_f_eq_some _ h
theorem wordEps1_of_wordE1_eq_some {w w' : List Bool} (h : wordE1 w = some w') :
    wordEps1 w' + 1 = wordEps1 w := ε_of_e_eq_some _ h
theorem wordPhi1_of_wordE1_eq_some {w w' : List Bool} (h : wordE1 w = some w') :
    wordPhi1 w' = wordPhi1 w + 1 := φ_of_e_eq_some _ h
theorem wordEps1_of_wordF1_eq_some {w w' : List Bool} (h : wordF1 w = some w') :
    wordEps1 w' = wordEps1 w + 1 := ε_of_f_eq_some _ h
theorem wordPhi1_of_wordF1_eq_some {w w' : List Bool} (h : wordF1 w = some w') :
    wordPhi1 w' + 1 = wordPhi1 w := φ_of_f_eq_some _ h
theorem wordE1_cons_false (u : List Bool) :
    wordE1 (false :: u) = if wordEps1 u ≤ 1 then none else (wordE1 u).map (false :: ·) := by
  rw [wordE1_def, wordE1_def, wordCrystal_e_cons, wordEps1_def]; simp
theorem wordE1_cons_true (u : List Bool) : wordE1 (true :: u) =
    if wordEps1 u = 0 then some (false :: u) else (wordE1 u).map (true :: ·) := by
  rw [wordE1_def, wordE1_def, wordCrystal_e_cons, wordEps1_def]; simp
theorem wordF1_cons_false (u : List Bool) : wordF1 (false :: u) =
    if wordEps1 u = 0 then some (true :: u) else (wordF1 u).map (false :: ·) := by
  rw [wordF1_def, wordF1_def, wordCrystal_f_cons, wordEps1_def]; simp
theorem wordF1_cons_true (u : List Bool) : wordF1 (true :: u) = (wordF1 u).map (true :: ·) := by
  rw [wordF1_def, wordF1_def, wordCrystal_f_cons]; simp
theorem wordE1_append (u v : List Bool) : wordE1 (u ++ v) =
    if wordEps1 v ≤ wordPhi1 u then (wordE1 u).map (· ++ v) else (wordE1 v).map (u ++ ·) :=
  wordCrystal_e_append _ _ _ _
theorem wordF1_append (u v : List Bool) : wordF1 (u ++ v) =
    if wordEps1 v < wordPhi1 u then (wordF1 u).map (· ++ v) else (wordF1 v).map (u ++ ·) :=
  wordCrystal_f_append _ _ _ _

/-- Recursively cancels adjacent `[false, true]` (`01`) pairs in a bit word. -/
def reduceZeroOne : List Bool → List Bool
  | [] => []
  | true :: u => true :: reduceZeroOne u
  | false :: u => match reduceZeroOne u with | true :: rest => rest | acc => false :: acc
@[simp] theorem reduceZeroOne_nil : reduceZeroOne [] = [] := (rfl)
@[simp] theorem reduceZeroOne_cons_true (u : List Bool) :
    reduceZeroOne (true :: u) = true :: reduceZeroOne u := (rfl)
theorem reduceZeroOne_cons_false (u : List Bool) : reduceZeroOne (false :: u) =
    match reduceZeroOne u with | true :: rest => rest | acc => false :: acc := (rfl)
/-- `reduceZeroOne w` equals `replicate (wordEps1 w) true ++ replicate (wordPhi1 w) false`. -/
theorem reduceZeroOne_eq_replicate (w : List Bool) :
    reduceZeroOne w = List.replicate (wordEps1 w) true ++ List.replicate (wordPhi1 w) false := by
  induction w with
  | nil => simp
  | cons x u ih => cases x with
    | true => simp [ih, Nat.add_comm 1, List.replicate_succ]
    | false =>
      rw [reduceZeroOne_cons_false, ih, wordEps1_cons_false, wordPhi1_cons_false]
      cases wordEps1 u with
      | zero => cases wordPhi1 u <;> simp [List.replicate_succ]
      | succ k => simp [List.replicate_succ]
theorem wordIsF1Highest_iff_reduceZeroOne (w : List Bool) :
    wordIsF1Highest w ↔ reduceZeroOne w = List.replicate (wordPhi1 w) false := by
  rw [wordIsF1Highest_iff_wordEps1_eq_zero, reduceZeroOne_eq_replicate]
  exact ⟨fun h ↦ by simp [h], fun h ↦ by have := congrArg List.length h; simp at this; omega⟩
theorem wordIsF1Highest_iff_forall_false (w : List Bool) :
    wordIsF1Highest w ↔ ∀ b ∈ reduceZeroOne w, b = false := by
  rw [wordIsF1Highest_iff_wordEps1_eq_zero, reduceZeroOne_eq_replicate]
  refine ⟨fun h b hb ↦ by simp_all, fun h ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  exact absurd (h true (by simp [hk, List.replicate_succ])) (by decide)
theorem wordEps1_false_true_append (w : List Bool) :
    wordEps1 ([false, true] ++ w) = wordEps1 w := by simp
theorem wordPhi1_false_true_append (w : List Bool) :
    wordPhi1 ([false, true] ++ w) = wordPhi1 w := by simp
theorem wordIsF1Highest_false_true_append_iff (w : List Bool) :
    wordIsF1Highest ([false, true] ++ w) ↔ wordIsF1Highest w := by simp
theorem reduceZeroOne_middle_zero_one (u v : List Bool) :
    reduceZeroOne (u ++ [false, true] ++ v) = reduceZeroOne (u ++ v) := by
  simp [reduceZeroOne_eq_replicate, List.append_assoc]
theorem wordE1_false_true_append (w : List Bool) :
    wordE1 ([false, true] ++ w) = (wordE1 w).map ([false, true] ++ ·) := by
  rw [wordE1_append, show wordPhi1 [false, true] = 0 by simp]; split_ifs with h
  · rw [(wordE1_eq_none_iff [false, true]).mpr (by simp),
      (wordE1_eq_none_iff w).mpr (Nat.le_zero.mp h)]; rfl
  · rfl
theorem wordF1_false_true_append (w : List Bool) :
    wordF1 ([false, true] ++ w) = (wordF1 w).map ([false, true] ++ ·) := by
  rw [wordF1_append, show wordPhi1 [false, true] = 0 by simp]; split_ifs <;> [omega; rfl]
theorem not_prefix_false_true_of_wordE1_eq_some {w w' : List Bool}
    (h : wordE1 w = some w') (hno : ¬ ([false, true] <+: w)) : ¬ ([false, true] <+: w') := by
  intro ⟨t, ht⟩; have hf := wordF1_eq_some_iff.mpr h
  rw [← ht, wordF1_false_true_append, Option.map_eq_some_iff] at hf; obtain ⟨u, _, rfl⟩ := hf
  exact hno ⟨u, rfl⟩
theorem not_prefix_false_true_of_wordF1_eq_some {w w' : List Bool}
    (h : wordF1 w = some w') (hno : ¬ ([false, true] <+: w)) : ¬ ([false, true] <+: w') := by
  intro ⟨t, ht⟩; have he := wordF1_eq_some_iff.mp h
  rw [← ht, wordE1_false_true_append, Option.map_eq_some_iff] at he; obtain ⟨u, _, rfl⟩ := he
  exact hno ⟨u, rfl⟩

/-! ### 2. Kyoto paths $B(\Lambda_a)$ and crystal structure -/

/-- Ground-state bit at 1-based position `j` (`a = 0`: `...0101`, `a = 1`: `...1010`). -/
def groundBit (a : Fin 2) (j : ℕ) : Bool :=
  if j = 0 then false else decide ((j + a.val) % 2 = 1)
theorem groundBit_def (a : Fin 2) (j : ℕ) :
    groundBit a j = if j = 0 then false else decide ((j + a.val) % 2 = 1) := (rfl)
@[simp] theorem groundBit_zero (a : Fin 2) : groundBit a 0 = false := by simp [groundBit_def]
theorem groundBit_pos (a : Fin 2) {j : ℕ} (hj : 0 < j) :
    groundBit a j = decide ((j + a.val) % 2 = 1) := by rw [groundBit_def, ite_eq_right (by omega)]
theorem groundBit_one_succ (j : ℕ) : groundBit 1 (j + 1) = groundBit 0 j := by
  cases j <;> simp [groundBit_def]; omega
theorem groundBit_succ_flip (a : Fin 2) {j : ℕ} (hj : 0 < j) :
    groundBit (a + 1) j = !(groundBit a j) := by
  fin_cases a <;> rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
    simp [groundBit_pos _ hj, Nat.add_mod, h]
/-- A Kyoto path in $B(\Lambda_a)$ (`bit j` for `j ≥ 1`, formal `bit 0 = false`). -/
@[ext] structure KyotoPath (a : Fin 2) where
  /-- Bit at position `j` (`j ≥ 1`; `0 ↦ false`). -/
  bit : ℕ → Bool
  bit_zero : bit 0 = false
  eventually_ground : ∃ N : ℕ, ∀ j : ℕ, N < j → bit j = groundBit a j
/-- Ground state $\bar{p}^{\Lambda_a}$ of $B(\Lambda_a)$. -/
def groundState (a : Fin 2) : KyotoPath a where
  bit := groundBit a; bit_zero := groundBit_zero a; eventually_ground := ⟨0, fun _ _ ↦ rfl⟩
@[simp] theorem groundState_bit (a : Fin 2) (j : ℕ) :
    (groundState a).bit j = groundBit a j := (rfl)
/-- Canonical finite-word representation: parity `w.length % 2 = a` and no leading `01`. -/
def IsCanonWord (a : Fin 2) (w : List Bool) : Prop :=
  w.length % 2 = a.val ∧ ¬ ([false, true] <+: w)
@[simp] theorem isCanonWord_iff (a : Fin 2) (w : List Bool) :
    IsCanonWord a w ↔ w.length % 2 = a.val ∧ ¬ ([false, true] <+: w) := Iff.rfl
theorem isCanonWord_of_wordE1_eq_some {a : Fin 2} {w w' : List Bool}
    (h : wordE1 w = some w') (hw : IsCanonWord a w) : IsCanonWord a w' :=
  ⟨(length_of_wordE1_eq_some h).symm ▸ ((isCanonWord_iff a w).mp hw).1,
    not_prefix_false_true_of_wordE1_eq_some h ((isCanonWord_iff a w).mp hw).2⟩
theorem isCanonWord_of_wordF1_eq_some {a : Fin 2} {w w' : List Bool}
    (h : wordF1 w = some w') (hw : IsCanonWord a w) : IsCanonWord a w' :=
  ⟨(length_of_wordF1_eq_some h).symm ▸ ((isCanonWord_iff a w).mp hw).1,
    not_prefix_false_true_of_wordF1_eq_some h ((isCanonWord_iff a w).mp hw).2⟩
/-- Strips all leading `[false, true]` (`01`) ground-state pairs from a bit word. -/
def stripGroundPrefix : List Bool → List Bool
  | false :: true :: rest => stripGroundPrefix rest
  | w => w
@[simp] theorem stripGroundPrefix_nil : stripGroundPrefix [] = [] := (rfl)
@[simp] theorem stripGroundPrefix_cons_false_true (rest : List Bool) :
    stripGroundPrefix (false :: true :: rest) = stripGroundPrefix rest := (rfl)
theorem stripGroundPrefix_of_not_prefix {w : List Bool} (hno : ¬ ([false, true] <+: w)) :
    stripGroundPrefix w = w := by
  match w with
  | false :: true :: rest => exact absurd ⟨rest, rfl⟩ hno
  | [] | true :: _ | false :: false :: _ => rfl
  | [x] => cases x <;> rfl
private lemma stripGroundPrefix_ind {P : List Bool → Prop}
    (h0 : ∀ w, ¬ ([false, true] <+: w) → P w)
    (hstep : ∀ u, P u → P (false :: true :: u)) : ∀ w, P w
  | false :: true :: rest => hstep rest (stripGroundPrefix_ind h0 hstep rest)
  | [] | [_] | true :: _ | false :: false :: _ => h0 _ (fun ⟨_, h⟩ ↦ by simp at h)
private lemma stripGroundPrefix_props (w : List Bool) :
    (stripGroundPrefix w).length % 2 = w.length % 2 ∧
      ¬ ([false, true] <+: stripGroundPrefix w) ∧
      wordEps1 (stripGroundPrefix w) = wordEps1 w ∧
      wordPhi1 (stripGroundPrefix w) = wordPhi1 w := by
  induction w using stripGroundPrefix_ind with
  | h0 w hno => rw [stripGroundPrefix_of_not_prefix hno]; exact ⟨rfl, hno, rfl, rfl⟩
  | hstep u ih =>
    rw [stripGroundPrefix_cons_false_true]
    exact ⟨by simp at ih ⊢; omega, ih.2.1, ih.2.2.1.trans (wordEps1_false_true_append u).symm,
      ih.2.2.2.trans (wordPhi1_false_true_append u).symm⟩
theorem stripGroundPrefix_length_mod_two (w : List Bool) :
    (stripGroundPrefix w).length % 2 = w.length % 2 := (stripGroundPrefix_props w).1
theorem not_prefix_false_true_stripGroundPrefix (w : List Bool) :
    ¬ ([false, true] <+: stripGroundPrefix w) := (stripGroundPrefix_props w).2.1
theorem stripGroundPrefix_isCanonWord {a : Fin 2} {w : List Bool} (hw : w.length % 2 = a.val) :
    IsCanonWord a (stripGroundPrefix w) :=
  ⟨(stripGroundPrefix_length_mod_two w).trans hw, not_prefix_false_true_stripGroundPrefix w⟩
@[simp] theorem wordEps1_stripGroundPrefix (w : List Bool) :
    wordEps1 (stripGroundPrefix w) = wordEps1 w := (stripGroundPrefix_props w).2.2.1
@[simp] theorem wordPhi1_stripGroundPrefix (w : List Bool) :
    wordPhi1 (stripGroundPrefix w) = wordPhi1 w := (stripGroundPrefix_props w).2.2.2
/-- Embeds a finite bit string `w = [b_N, ..., b_1]` (`w.length % 2 = a`) into `KyotoPath a`. -/
def ofWord (a : Fin 2) (w : List Bool) (hw : w.length % 2 = a.val) : KyotoPath a where
  bit j := if hj : 1 ≤ j ∧ j ≤ w.length then w[w.length - j]'(by omega) else groundBit a j
  bit_zero := by simp
  eventually_ground := ⟨w.length, fun j hj ↦ by rw [dite_eq_right (by omega)]⟩
@[simp] theorem ofWord_bit {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) (j : ℕ) :
    (ofWord a w hw).bit j =
      if hj : 1 ≤ j ∧ j ≤ w.length then w[w.length - j]'(by omega) else groundBit a j := (rfl)
theorem ofWord_false_true_append {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    ofWord a ([false, true] ++ w) (by simp; omega) = ofWord a w hw := by
  ext j; simp only [ofWord_bit, List.cons_append, List.nil_append, List.length_cons]
  split_ifs with h1 h2
  · simp only [show w.length + 1 + 1 - j = (w.length - j) + 2 by omega, List.getElem_cons_succ]
  · rcases (by omega : j = w.length + 1 ∨ j = w.length + 2) with rfl | rfl <;>
      [simp only [show w.length + 1 + 1 - (w.length + 1) = 1 by omega, List.getElem_cons_succ,
        List.getElem_cons_zero]; simp only [Nat.sub_self, List.getElem_cons_zero]] <;>
      rw [groundBit_pos a (by omega)] <;> simp <;> omega
  · omega
  · rfl
theorem ofWord_stripGroundPrefix {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    ofWord a (stripGroundPrefix w) ((stripGroundPrefix_length_mod_two w).trans hw) =
      ofWord a w hw := by
  induction w using stripGroundPrefix_ind with
  | h0 w hno => simp only [stripGroundPrefix_of_not_prefix hno]
  | hstep u ih =>
    have hrest : u.length % 2 = a.val := by simp at hw; omega
    exact (ih hrest).trans (ofWord_false_true_append u hrest).symm
private lemma exists_cutoff {a : Fin 2} (p : KyotoPath a) :
    ∃ N : ℕ, N % 2 = a.val ∧ ∀ j : ℕ, N < j → p.bit j = groundBit a j :=
  let ⟨M, hM⟩ := p.eventually_ground
  if hm : M % 2 = a.val then ⟨M, hm, hM⟩
  else ⟨M + 1, by have := a.2; omega, fun j hj ↦ hM j (by omega)⟩
private noncomputable def cutoff {a : Fin 2} (p : KyotoPath a) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_cutoff p)
/-- Minimal canonical finite bit word `[p_N, ..., p_1]` representing a Kyoto path `p`. -/
noncomputable def toWord {a : Fin 2} (p : KyotoPath a) : List Bool :=
  List.ofFn fun k : Fin (cutoff p) ↦ p.bit (cutoff p - k.1)
private lemma toWord_length_eq_cutoff {a : Fin 2} (p : KyotoPath a) :
    (toWord p).length = cutoff p := List.length_ofFn
private lemma toWord_getElem {a : Fin 2} (p : KyotoPath a) {k : ℕ}
    (hk : k < (toWord p).length) : (toWord p)[k] = p.bit ((toWord p).length - k) := by
  rw [toWord_length_eq_cutoff]; simp only [toWord, List.getElem_ofFn]
theorem toWord_length_mod_two {a : Fin 2} (p : KyotoPath a) : (toWord p).length % 2 = a.val := by
  rw [toWord_length_eq_cutoff]; exact (@Nat.find_spec _ (Classical.decPred _) (exists_cutoff p)).1
theorem bit_eq_groundBit_of_gt_toWord_length {a : Fin 2} (p : KyotoPath a) {j : ℕ}
    (hj : (toWord p).length < j) : p.bit j = groundBit a j := by
  rw [toWord_length_eq_cutoff] at hj
  exact (@Nat.find_spec _ (Classical.decPred _) (exists_cutoff p)).2 j hj
theorem toWord_isCanonWord {a : Fin 2} (p : KyotoPath a) : IsCanonWord a (toWord p) := by
  refine ⟨toWord_length_mod_two p, fun ⟨t, ht⟩ ↦ ?_⟩
  have hspec := @Nat.find_spec _ (Classical.decPred _) (exists_cutoff p)
  have hmod : cutoff p % 2 = a.val := hspec.1
  have hlen : (toWord p).length = cutoff p := toWord_length_eq_cutoff p
  have hN2 : 2 ≤ cutoff p := by have := congrArg List.length ht; simp [hlen] at this; omega
  have hbit (k : ℕ) (hk : k < 2) (b : Bool) (hb : ([false, true] ++ t)[k]? = some b) :
      p.bit (cutoff p - k) = b := by
    rw [ht, List.getElem?_eq_getElem (by rw [hlen]; omega), Option.some.injEq] at hb
    simpa [hlen] using (toWord_getElem p (by rw [hlen]; omega)).symm.trans hb
  have hb0 : p.bit (cutoff p) = false := by simpa using hbit 0 (by omega) false rfl
  have hb1 := hbit 1 (by omega) true rfl
  refine absurd ⟨by omega, fun j hj ↦ ?_⟩ (@Nat.find_min _ (Classical.decPred _)
    (exists_cutoff p) (cutoff p - 2) (by change cutoff p - 2 < cutoff p; omega))
  by_cases hjN : cutoff p < j
  · exact hspec.2 j hjN
  · rcases (by omega : j = cutoff p - 1 ∨ j = cutoff p) with rfl | rfl <;>
      [rw [hb1]; rw [hb0]] <;> rw [groundBit_pos a (by omega)] <;> simp <;> omega
theorem ofWord_toWord {a : Fin 2} (p : KyotoPath a) :
    ofWord a (toWord p) (toWord_length_mod_two p) = p := by
  ext j; rw [ofWord_bit]; split_ifs with hj
  · rw [toWord_getElem p (by omega)]; congr 1; omega
  · by_cases hj0 : j = 0
    · subst hj0; simp [p.bit_zero]
    · exact (bit_eq_groundBit_of_gt_toWord_length p (by omega)).symm
theorem ofWord_injective_on_canon (a : Fin 2) {w₁ w₂ : List Bool}
    (h₁ : IsCanonWord a w₁) (h₂ : IsCanonWord a w₂)
    (heq : ofWord a w₁ ((isCanonWord_iff a w₁).mp h₁).1 =
      ofWord a w₂ ((isCanonWord_iff a w₂).mp h₂).1) : w₁ = w₂ := by
  suffices hlen : w₁.length = w₂.length from List.ext_getElem hlen fun i hi₁ _ ↦ by
    have hb := congrArg (fun p ↦ p.bit (w₁.length - i)) heq
    simp only [ofWord_bit] at hb; rw [dite_eq_left (by omega), dite_eq_left (by omega)] at hb
    simpa [show w₁.length - (w₁.length - i) = i by omega,
      show w₂.length - (w₁.length - i) = i by omega] using hb
  by_contra hne; wlog hlt : w₁.length < w₂.length generalizing w₁ w₂
  · exact this h₂ h₁ heq.symm (Ne.symm hne) (by omega)
  have hp₁ := (isCanonWord_iff a w₁).mp h₁; have hp₂ := (isCanonWord_iff a w₂).mp h₂
  have hdiff : w₁.length + 2 ≤ w₂.length := by omega
  rcases w₂ with _ | ⟨x, _ | ⟨y, v⟩⟩ <;> simp at hdiff
  have hb0 := congrArg (fun p ↦ p.bit (v.length + 2)) heq
  have hb1 := congrArg (fun p ↦ p.bit (v.length + 1)) heq
  simp only [ofWord_bit, List.length_cons] at hb0 hb1
  rw [dite_eq_right (by omega), dite_eq_left (by omega), groundBit_pos a (by omega)] at hb0 hb1
  simp only [show v.length + 1 + 1 - (v.length + 2) = 0 by omega,
    show v.length + 1 + 1 - (v.length + 1) = 1 by omega,
    List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hx : x = false := hb0.symm.trans (decide_eq_false (by simp at hp₂; omega))
  have hy : y = true := hb1.symm.trans (decide_eq_true (by simp at hp₂; omega))
  subst hx hy; exact hp₂.2 ⟨v, rfl⟩
theorem toWord_ofWord {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    toWord (ofWord a w hw) = stripGroundPrefix w := by
  refine ofWord_injective_on_canon a (toWord_isCanonWord _) (stripGroundPrefix_isCanonWord hw) ?_
  rw [ofWord_toWord, ofWord_stripGroundPrefix]
theorem toWord_ofWord_canon {a : Fin 2} (w : List Bool) (hw : IsCanonWord a w) :
    toWord (ofWord a w ((isCanonWord_iff a w).mp hw).1) = w := by
  rw [toWord_ofWord, stripGroundPrefix_of_not_prefix ((isCanonWord_iff a w).mp hw).2]
@[simp] theorem toWord_groundState_zero : toWord (groundState 0) = [] := by
  rw [show groundState 0 = ofWord 0 [] rfl from by ext j; by_cases hj : j = 0 <;> simp [hj],
    toWord_ofWord_canon _ ⟨rfl, by simp⟩]
@[simp] theorem toWord_groundState_one : toWord (groundState 1) = [false] := by
  rw [show groundState 1 = ofWord 1 [false] rfl from by
        ext j; rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp
        · by_cases h1 : j = 1
          · subst h1; simp [groundBit_pos]
          · simp; omega,
    toWord_ofWord_canon _ ⟨rfl, fun ⟨t, ht⟩ ↦ by simp at ht⟩]
/-- Equivalence between Kyoto paths in $B(\Lambda_a)$ and canonical finite bit strings. -/
noncomputable def kyotoPathEquivCanonWord (a : Fin 2) :
    KyotoPath a ≃ {w : List Bool // IsCanonWord a w} where
  toFun p := ⟨toWord p, toWord_isCanonWord p⟩
  invFun w := ofWord a w.1 ((isCanonWord_iff a w.1).mp w.2).1
  left_inv p := ofWord_toWord p
  right_inv w := Subtype.ext (toWord_ofWord_canon w.1 w.2)
@[simp] theorem kyotoPathEquivCanonWord_apply_val (a : Fin 2) (p : KyotoPath a) :
    (kyotoPathEquivCanonWord a p).1 = toWord p := (rfl)
@[simp] theorem kyotoPathEquivCanonWord_symm_apply (a : Fin 2)
    (w : {w : List Bool // IsCanonWord a w}) :
    (kyotoPathEquivCanonWord a).symm w =
      ofWord a w.1 ((isCanonWord_iff a w.1).mp w.2).1 := (rfl)
theorem toWord_injective (a : Fin 2) : Function.Injective (toWord (a := a)) :=
  fun _ _ h ↦ (kyotoPathEquivCanonWord a).injective (Subtype.ext h)
/-- The $\mathfrak{sl}_2$-crystal structure on $B(\Lambda_a)$ (`KyotoPath a`). -/
noncomputable def kyotoCrystal (a : Fin 2) :
    NormalCrystal (DynkinType.typeASimplyConnectedRootDatum 1)
      (DynkinType.typeASimplyConnectedBase 1) (KyotoPath a) :=
  (typeAOneStdCrystal.wordCrystal.restrict {w : List Bool | IsCanonWord a w}
    fun _ _ hadj hw ↦ by
      obtain ⟨i, h | h⟩ := (graph_adj_iff _).mp hadj <;> rw [sl2SimpleNode_eq i] at h
      · exact isCanonWord_of_wordE1_eq_some h hw
      · exact isCanonWord_of_wordF1_eq_some (wordF1_eq_some_iff.mpr h) hw).transport
    (kyotoPathEquivCanonWord a).symm
private lemma toWord_comp_symm (a : Fin 2) :
    toWord ∘ ⇑(kyotoPathEquivCanonWord a).symm = Subtype.val :=
  funext fun w ↦ toWord_ofWord_canon w.1 w.2
@[simp] theorem kyotoCrystal_ε {a : Fin 2} (p : KyotoPath a) :
    (kyotoCrystal a).ε sl2SimpleNode p = wordEps1 (toWord p) := by
  dsimp only [kyotoCrystal]; rw [transport_ε, restrict_ε]; rfl
@[simp] theorem kyotoCrystal_φ {a : Fin 2} (p : KyotoPath a) :
    (kyotoCrystal a).φ sl2SimpleNode p = wordPhi1 (toWord p) := by
  dsimp only [kyotoCrystal]; rw [transport_φ, restrict_φ]; rfl
@[simp] theorem kyotoCrystal_wt {a : Fin 2} (p : KyotoPath a) :
    (kyotoCrystal a).wt p = typeAOneStdCrystal.wordCrystal.wt (toWord p) := by
  dsimp only [kyotoCrystal]; rw [transport_wt, restrict_wt]; rfl
@[simp] theorem kyotoCrystal_e_map_toWord {a : Fin 2} (p : KyotoPath a) :
    ((kyotoCrystal a).e sl2SimpleNode p).map toWord = wordE1 (toWord p) := by
  dsimp only [kyotoCrystal]; rw [transport_e, Option.map_map, toWord_comp_symm]
  exact unattach_restrict_e _
@[simp] theorem kyotoCrystal_f_map_toWord {a : Fin 2} (p : KyotoPath a) :
    ((kyotoCrystal a).f sl2SimpleNode p).map toWord = wordF1 (toWord p) := by
  dsimp only [kyotoCrystal]; rw [transport_f, Option.map_map, toWord_comp_symm]
  exact unattach_restrict_f _
theorem kyotoCrystal_ε_ofWord {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    (kyotoCrystal a).ε sl2SimpleNode (ofWord a w hw) = wordEps1 w := by
  rw [kyotoCrystal_ε, toWord_ofWord, wordEps1_stripGroundPrefix]
theorem kyotoCrystal_φ_ofWord {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    (kyotoCrystal a).φ sl2SimpleNode (ofWord a w hw) = wordPhi1 w := by
  rw [kyotoCrystal_φ, toWord_ofWord, wordPhi1_stripGroundPrefix]
/-- Highest-weight predicate on $B(\Lambda_a)$ with respect to $\tilde{f}_1$. -/
def IsF1Highest {a : Fin 2} (p : KyotoPath a) : Prop := (kyotoCrystal a).IsHighestWeight p
theorem isF1Highest_def {a : Fin 2} (p : KyotoPath a) :
    IsF1Highest p ↔ (kyotoCrystal a).IsHighestWeight p := Iff.rfl
@[simp] theorem isF1Highest_iff {a : Fin 2} (p : KyotoPath a) :
    IsF1Highest p ↔ wordIsF1Highest (toWord p) := by
  rw [isF1Highest_def, isHighestWeight_iff_forall_ε_eq_zero, wordIsF1Highest_iff_wordEps1_eq_zero]
  exact ⟨fun h ↦ by simpa using h sl2SimpleNode,
    fun h i ↦ by rw [sl2SimpleNode_eq i]; simpa using h⟩
theorem isF1Highest_ofWord_iff {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    IsF1Highest (ofWord a w hw) ↔ wordIsF1Highest w := by
  rw [isF1Highest_iff, toWord_ofWord, wordIsF1Highest_iff_wordEps1_eq_zero,
    wordEps1_stripGroundPrefix, ← wordIsF1Highest_iff_wordEps1_eq_zero]
/-- Dimension $\varepsilon_1(p) + \varphi_1(p) + 1$ of the irreducible $\mathfrak{sl}_2$-module
containing `p`. -/
noncomputable def repDim {a : Fin 2} (p : KyotoPath a) : ℕ :=
  (kyotoCrystal a).ε sl2SimpleNode p + (kyotoCrystal a).φ sl2SimpleNode p + 1
theorem repDim_def {a : Fin 2} (p : KyotoPath a) :
    repDim p = (kyotoCrystal a).ε sl2SimpleNode p + (kyotoCrystal a).φ sl2SimpleNode p + 1 :=
  (rfl)
@[simp] theorem repDim_ofWord {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    repDim (ofWord a w hw) = wordEps1 w + wordPhi1 w + 1 := by
  rw [repDim_def, kyotoCrystal_ε_ofWord, kyotoCrystal_φ_ofWord]
theorem repDim_eq_φ_add_one {a : Fin 2} {p : KyotoPath a} (hp : IsF1Highest p) :
    repDim p = (kyotoCrystal a).φ sl2SimpleNode p + 1 := by
  have hε : (kyotoCrystal a).ε sl2SimpleNode p = 0 :=
    ((kyotoCrystal a).isHighestWeight_iff_forall_ε_eq_zero.mp hp) sl2SimpleNode
  rw [repDim_def, hε, zero_add]
theorem repDim_of_f_eq_some {a : Fin 2} {p q : KyotoPath a}
    (h : (kyotoCrystal a).f sl2SimpleNode p = some q) : repDim q = repDim p := by
  have hε := (kyotoCrystal a).ε_of_f_eq_some h
  have hφ := (kyotoCrystal a).φ_of_f_eq_some h
  rw [repDim_def, repDim_def]; omega
theorem repDim_of_e_eq_some {a : Fin 2} {p q : KyotoPath a}
    (h : (kyotoCrystal a).e sl2SimpleNode p = some q) : repDim q = repDim p :=
  (repDim_of_f_eq_some ((kyotoCrystal a).e_eq_some_iff.mp h)).symm
/-- Involution exchanging `0 ↔ 1` at positions `j ≥ 1`, identifying $B(\Lambda_a)$ with
$B(\Lambda_{a+1})$. -/
def flipPath (a : Fin 2) : KyotoPath a ≃ KyotoPath (a + 1) :=
  let flip {b c : Fin 2} (h : b + 1 = c) (p : KyotoPath b) : KyotoPath c :=
    { bit j := if j = 0 then false else !(p.bit j), bit_zero := rfl
      eventually_ground := let ⟨N, hN⟩ := p.eventually_ground
        ⟨N, fun j hj ↦ by
          rw [ite_eq_right (by omega), hN j hj, ← h, groundBit_succ_flip b (by omega)]⟩ }
  ⟨flip rfl, flip (by fin_cases a <;> rfl),
    fun p ↦ by ext j; by_cases hj : j = 0 <;> simp [flip, hj, p.bit_zero],
    fun q ↦ by ext j; by_cases hj : j = 0 <;> simp [flip, hj, q.bit_zero]⟩
@[simp] theorem flipPath_bit {a : Fin 2} (p : KyotoPath a) (j : ℕ) :
    (flipPath a p).bit j = if j = 0 then false else !(p.bit j) := (rfl)
/-- Affine Kashiwara lowering operator $\tilde{f}_0$ on $B(\Lambda_a)$. -/
noncomputable def f0 {a : Fin 2} (p : KyotoPath a) : Option (KyotoPath a) :=
  ((kyotoCrystal (a + 1)).f sl2SimpleNode (flipPath a p)).map (flipPath a).symm
/-- Affine Kashiwara raising operator $\tilde{e}_0$ on $B(\Lambda_a)$. -/
noncomputable def e0 {a : Fin 2} (p : KyotoPath a) : Option (KyotoPath a) :=
  ((kyotoCrystal (a + 1)).e sl2SimpleNode (flipPath a p)).map (flipPath a).symm
theorem f0_def {a : Fin 2} (p : KyotoPath a) :
    f0 p = ((kyotoCrystal (a + 1)).f sl2SimpleNode (flipPath a p)).map (flipPath a).symm := (rfl)
theorem e0_def {a : Fin 2} (p : KyotoPath a) :
    e0 p = ((kyotoCrystal (a + 1)).e sl2SimpleNode (flipPath a p)).map (flipPath a).symm := (rfl)
theorem f0_eq_some_iff {a : Fin 2} {p q : KyotoPath a} : f0 p = some q ↔ e0 q = some p := by
  simp only [f0_def, e0_def, Option.map_eq_some_iff, (flipPath a).symm_apply_eq]
  exact ⟨fun ⟨_, hy, h⟩ ↦ ⟨_, (kyotoCrystal (a + 1)).f_eq_some_iff.mp (h ▸ hy), rfl⟩,
    fun ⟨_, hx, h⟩ ↦ ⟨_, (kyotoCrystal (a + 1)).f_eq_some_iff.mpr (h ▸ hx), rfl⟩⟩
theorem e0_eq_some_iff {a : Fin 2} {p q : KyotoPath a} : e0 p = some q ↔ f0 q = some p :=
  f0_eq_some_iff.symm

/-! ### 3. Energy functions, crystal invariance, and crystal sets -/

/-- Right energy function $H_\to(x, y)$: `1` if `(x, y) = (0, 1)`, else `0`. -/
def hRight (x y : Bool) : ℕ := if !x && y then 1 else 0
/-- Left energy function $H_\gets(x, y)$: `0` if `(x, y) = (0, 1)`, else `1`. -/
def hLeft (x y : Bool) : ℕ := if !x && y then 0 else 1
theorem hRight_def (x y : Bool) : hRight x y = if !x && y then 1 else 0 := (rfl)
theorem hLeft_def (x y : Bool) : hLeft x y = if !x && y then 0 else 1 := (rfl)
@[simp] theorem hRight_false_true : hRight false true = 1 := (rfl)
@[simp] theorem hRight_false_false : hRight false false = 0 := (rfl)
@[simp] theorem hRight_true (y : Bool) : hRight true y = 0 := (rfl)
@[simp] theorem hLeft_false_true : hLeft false true = 0 := (rfl)
@[simp] theorem hLeft_false_false : hLeft false false = 1 := (rfl)
@[simp] theorem hLeft_true (y : Bool) : hLeft true y = 1 := (rfl)
theorem hRight_add_hLeft (x y : Bool) : hRight x y + hLeft x y = 1 := by
  cases x <;> cases y <;> rfl

/-- Number of adjacent `[false, true]` (`01`) pairs in a bit word. -/
def numZeroOne (w : List Bool) : ℕ := ∑ i ∈ range (w.length - 1), hRight w[i]! w[i + 1]!
/-- Right energy $E_\to(w) = \sum_{j=1}^{N-1} (N-j) H_\to(b_{j+1}, b_j)$ of `[b_N,...,b_1]`. -/
def rightEnergy (w : List Bool) : ℕ :=
  ∑ i ∈ range (w.length - 1), (i + 1) * hRight w[i]! w[i + 1]!
theorem numZeroOne_def (w : List Bool) :
    numZeroOne w = ∑ i ∈ range (w.length - 1), hRight w[i]! w[i + 1]! := (rfl)
theorem rightEnergy_def (w : List Bool) :
    rightEnergy w = ∑ i ∈ range (w.length - 1), (i + 1) * hRight w[i]! w[i + 1]! := (rfl)
@[simp] theorem numZeroOne_nil : numZeroOne [] = 0 := by simp [numZeroOne_def]
@[simp] theorem numZeroOne_singleton (x : Bool) : numZeroOne [x] = 0 := by simp [numZeroOne_def]
@[simp] theorem rightEnergy_nil : rightEnergy [] = 0 := by simp [rightEnergy_def]
@[simp] theorem rightEnergy_singleton (x : Bool) :
    rightEnergy [x] = 0 := by simp [rightEnergy_def]
theorem numZeroOne_cons_cons (x y : Bool) (u : List Bool) :
    numZeroOne (x :: y :: u) = hRight x y + numZeroOne (y :: u) := by
  simp only [numZeroOne_def, List.length_cons, Nat.add_sub_cancel, sum_range_succ']
  rw [add_comm]; rfl
theorem rightEnergy_cons_cons (x y : Bool) (u : List Bool) :
    rightEnergy (x :: y :: u) = hRight x y + rightEnergy (y :: u) + numZeroOne (y :: u) := by
  simp only [rightEnergy_def, numZeroOne_def, List.length_cons, Nat.add_sub_cancel,
    sum_range_succ']
  change (∑ i ∈ range u.length, (i + 1 + 1) * hRight (y :: u)[i]! (y :: u)[i + 1]!) +
      1 * hRight x y = _
  rw [add_assoc, add_comm _ (1 * hRight x y), one_mul]; congr 1
  rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by ring
@[simp] theorem numZeroOne_cons_true (u : List Bool) : numZeroOne (true :: u) = numZeroOne u := by
  cases u with | nil => simp | cons y v => rw [numZeroOne_cons_cons, hRight_true, zero_add]
theorem rightEnergy_cons_true (u : List Bool) :
    rightEnergy (true :: u) = rightEnergy u + numZeroOne u := by
  cases u with | nil => simp | cons y v => rw [rightEnergy_cons_cons, hRight_true, zero_add]
theorem numZeroOne_false_true_append (u : List Bool) :
    numZeroOne ([false, true] ++ u) = 1 + numZeroOne u := by
  rw [List.cons_append, List.singleton_append, numZeroOne_cons_cons, hRight_false_true,
    numZeroOne_cons_true]
theorem rightEnergy_false_true_append (u : List Bool) :
    rightEnergy ([false, true] ++ u) = 1 + rightEnergy u + 2 * numZeroOne u := by
  rw [List.cons_append, List.singleton_append, rightEnergy_cons_cons, hRight_false_true,
    rightEnergy_cons_true, numZeroOne_cons_true]; omega

private lemma head?_eq_of_wordF1_eq_some {u u' : List Bool}
    (h : wordF1 u = some u') (hε : wordEps1 u ≠ 0) : u.head? = u'.head? := by
  rcases u with _ | ⟨_ | _, v⟩
  · simp at h
  · rw [wordEps1_cons_false] at hε
    rw [wordF1_cons_false, ite_eq_right (by omega), Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; rfl
  · rw [wordF1_cons_true, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
private lemma numZeroOne_and_rightEnergy_of_wordF1_eq_some {w w' : List Bool}
    (h : wordF1 w = some w') : numZeroOne w' = numZeroOne w ∧ rightEnergy w' = rightEnergy w := by
  induction w generalizing w' with
  | nil => simp at h
  | cons x u ih => cases x with
    | true =>
      rw [wordF1_cons_true, Option.map_eq_some_iff] at h
      obtain ⟨_, hu', rfl⟩ := h; obtain ⟨hn, hr⟩ := ih hu'; simp [hn, hr, rightEnergy_cons_true]
    | false =>
      rw [wordF1_cons_false] at h; split_ifs at h with hε
      · obtain rfl := Option.some.inj h
        rcases u with _ | ⟨_ | _, v⟩ <;> simp [numZeroOne_cons_cons, rightEnergy_cons_cons] at *
      · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h; obtain ⟨hn, hr⟩ := ih hu'
        have hhd := head?_eq_of_wordF1_eq_some hu' hε
        rcases u with _ | ⟨y, v⟩ <;> rcases u' with _ | ⟨y', v'⟩ <;>
          simp_all [numZeroOne_cons_cons, rightEnergy_cons_cons]
theorem numZeroOne_of_wordF1_eq_some {w w' : List Bool} (h : wordF1 w = some w') :
    numZeroOne w' = numZeroOne w := (numZeroOne_and_rightEnergy_of_wordF1_eq_some h).1
theorem rightEnergy_of_wordF1_eq_some {w w' : List Bool} (h : wordF1 w = some w') :
    rightEnergy w' = rightEnergy w := (numZeroOne_and_rightEnergy_of_wordF1_eq_some h).2
theorem numZeroOne_of_wordE1_eq_some {w w' : List Bool} (h : wordE1 w = some w') :
    numZeroOne w' = numZeroOne w := (numZeroOne_of_wordF1_eq_some (wordF1_eq_some_iff.mpr h)).symm
theorem rightEnergy_of_wordE1_eq_some {w w' : List Bool} (h : wordE1 w = some w') :
    rightEnergy w' = rightEnergy w :=
  (rightEnergy_of_wordF1_eq_some (wordF1_eq_some_iff.mpr h)).symm

/-- Left energy $E_\gets^{\Lambda_a}(w)$ of a finite bit string `w = [b_N, ..., b_1]` relative to
$\bar{p}^{\Lambda_a}$. -/
def leftEnergyWord (a : Fin 2) (w : List Bool) : ℤ :=
  ∑ j ∈ Ico 1 w.length, (j : ℤ) *
    ((hLeft (w[w.length - 1 - j]!) (w[w.length - j]!) : ℤ) -
      (hLeft (groundBit a (j + 1)) (groundBit a j) : ℤ))
theorem leftEnergyWord_def (a : Fin 2) (w : List Bool) :
    leftEnergyWord a w = ∑ j ∈ Ico 1 w.length, (j : ℤ) *
      ((hLeft (w[w.length - 1 - j]!) (w[w.length - j]!) : ℤ) -
        (hLeft (groundBit a (j + 1)) (groundBit a j) : ℤ)) := (rfl)
@[simp] theorem leftEnergyWord_nil (a : Fin 2) :
    leftEnergyWord a [] = 0 := by simp [leftEnergyWord_def]
@[simp] theorem leftEnergyWord_singleton (a : Fin 2) (x : Bool) :
    leftEnergyWord a [x] = 0 := by simp [leftEnergyWord_def]
theorem leftEnergyWord_pair_zero (x y : Bool) : leftEnergyWord 0 [x, y] = (hLeft x y : ℤ) := by
  simp [leftEnergyWord_def, Nat.Ico_succ_singleton, groundBit_pos]
theorem leftEnergyWord_step {a : Fin 2} (x y z : Bool) (v : List Bool)
    (hv : (z :: v).length % 2 = a.val) :
    leftEnergyWord a (x :: y :: z :: v) = leftEnergyWord a (z :: v) +
      ((z :: v).length : ℤ) * ((hLeft y z : ℤ) - 1) +
      (((z :: v).length : ℤ) + 1) * (hLeft x y : ℤ) := by
  set u := z :: v; set n := u.length; have hn : 1 ≤ n := by simp [n, u]
  rw [leftEnergyWord_def, leftEnergyWord_def, show (x :: y :: u).length = n + 2 from rfl,
    sum_Ico_succ_top (by omega : 1 ≤ n + 1), sum_Ico_succ_top hn]
  have hg1 : hLeft (groundBit a (n + 1)) (groundBit a n) = 1 := by
    rw [groundBit_pos a (by omega), groundBit_pos a hn, decide_eq_true (by omega),
      decide_eq_false (by omega), hLeft_true]
  have hg2 : hLeft (groundBit a (n + 1 + 1)) (groundBit a (n + 1)) = 0 := by
    rw [groundBit_pos a (by omega), groundBit_pos a (by omega), decide_eq_false (by omega),
      decide_eq_true (by omega), hLeft_false_true]
  rw [hg1, hg2, show ∑ j ∈ Ico 1 n, (j : ℤ) * ((hLeft ((x :: y :: u)[n + 2 - 1 - j]!)
      ((x :: y :: u)[n + 2 - j]!) : ℤ) - (hLeft (groundBit a (j + 1)) (groundBit a j) : ℤ)) =
      ∑ j ∈ Ico 1 n, (j : ℤ) * ((hLeft (u[n - 1 - j]!) (u[n - j]!) : ℤ) -
        (hLeft (groundBit a (j + 1)) (groundBit a j) : ℤ)) from sum_congr rfl fun j hj ↦ by
      rw [mem_Ico] at hj; rw [show n + 2 - 1 - j = (n - 1 - j) + 2 by omega,
        show n + 2 - j = (n - j) + 2 by omega]; rfl,
    show n + 2 - 1 - n = 1 by omega, show n + 2 - n = 2 by omega,
    show n + 2 - 1 - (n + 1) = 0 by omega, show n + 2 - (n + 1) = 1 by omega]
  change _ + (n : ℤ) * ((hLeft y z : ℤ) - 1) + ((n + 1 : ℕ) : ℤ) * ((hLeft x y : ℤ) - 0) = _
  push_cast; ring
theorem leftEnergyWord_false_true_append {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    leftEnergyWord a ([false, true] ++ w) = leftEnergyWord a w := by
  cases w with
  | nil => obtain rfl : a = 0 := Fin.ext (by simp at hw; omega); simp [leftEnergyWord_pair_zero]
  | cons z v =>
    rw [List.cons_append, List.singleton_append, leftEnergyWord_step false true z v hw]; simp
theorem leftEnergyWord_stripGroundPrefix {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    leftEnergyWord a (stripGroundPrefix w) = leftEnergyWord a w := by
  induction w using stripGroundPrefix_ind with
  | h0 w hno => simp only [stripGroundPrefix_of_not_prefix hno]
  | hstep u ih =>
    have hrest : u.length % 2 = a.val := by simp at hw; omega
    exact (ih hrest).trans (leftEnergyWord_false_true_append u hrest).symm
theorem leftEnergyWord_nonneg {a : Fin 2} : ∀ {w : List Bool}, w.length % 2 = a.val →
    0 ≤ leftEnergyWord a w
  | [], _ | [_], _ => by simp
  | x :: y :: [], hw => by
    obtain rfl : a = 0 := Fin.ext (by simp at hw; omega)
    rw [leftEnergyWord_pair_zero]; exact Int.natCast_nonneg _
  | x :: y :: z :: v, hw => by
    have hzv : (z :: v).length % 2 = a.val := by simp only [List.length_cons] at hw ⊢; omega
    have ih := leftEnergyWord_nonneg (a := a) hzv
    rw [leftEnergyWord_step x y z v hzv]; cases x <;> cases y <;> cases z <;> simp <;> omega

private lemma hRight_groundBit (a : Fin 2) (j : ℕ) (hj : 0 < j) :
    hRight (groundBit a (j + 1)) (groundBit a j) = if (j + a.val) % 2 = 1 then 1 else 0 := by
  rw [groundBit_pos a (by omega), groundBit_pos a hj]
  fin_cases a <;> rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [Nat.add_mod, h]
private lemma sum_groundBit_hRight (a : Fin 2) (k : ℕ) :
    (∑ j ∈ Ico 1 (2 * k + a.val),
      (j : ℤ) * (hRight (groundBit a (j + 1)) (groundBit a j) : ℤ)) =
      (k : ℤ) * ((k : ℤ) + a.val) := by
  induction k with
  | zero => fin_cases a <;> simp
  | succ k ih =>
    rcases eq_or_ne (2 * k + a.val) 0 with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : k = 0 ∧ a = 0 := ⟨by omega, Fin.ext (by omega)⟩
      simp [Nat.Ico_succ_singleton, groundBit_pos]
    · have hlt : 1 ≤ 2 * k + a.val := Nat.pos_of_ne_zero hpos
      rw [show 2 * (k + 1) + a.val = (2 * k + a.val) + 1 + 1 by omega,
        sum_Ico_succ_top (by omega), sum_Ico_succ_top hlt, ih,
        hRight_groundBit a (2 * k + a.val + 1) (by omega), hRight_groundBit a (2 * k + a.val) hlt]
      simp [show (2 * k + a.val + a.val) % 2 ≠ 1 by omega,
        show (2 * k + a.val + 1 + a.val) % 2 = 1 by omega]; ring
theorem leftEnergyWord_eq_rightEnergy_sub {a : Fin 2} {w : List Bool} {k : ℕ}
    (hk : w.length = 2 * k + a.val) :
    leftEnergyWord a w = (rightEnergy w : ℤ) - (w.length : ℤ) * (numZeroOne w : ℤ) +
      (k : ℤ) * ((k : ℤ) + a.val) := by
  let fw : ℕ → ℤ := fun j ↦ (j : ℤ) * (hRight (w[w.length - 1 - j]!) (w[w.length - j]!) : ℤ)
  let fg : ℕ → ℤ := fun j ↦ (j : ℤ) * (hRight (groundBit a (j + 1)) (groundBit a j) : ℤ)
  have h1 : leftEnergyWord a w = (∑ j ∈ Ico 1 w.length, fg j) - ∑ j ∈ Ico 1 w.length, fw j := by
    rw [leftEnergyWord_def, ← sum_sub_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    have ha := hRight_add_hLeft (w[w.length - 1 - j]!) (w[w.length - j]!)
    have hb := hRight_add_hLeft (groundBit a (j + 1)) (groundBit a j)
    dsimp [fw, fg]; zify at ha hb; linear_combination (j : ℤ) * (ha - hb)
  have hrev : ∑ j ∈ Ico 1 w.length, fw j =
      (w.length : ℤ) * (numZeroOne w : ℤ) - (rightEnergy w : ℤ) := by
    rw [show ∑ j ∈ Ico 1 w.length, fw j = ∑ i ∈ range (w.length - 1),
        ((w.length - 1 - i : ℕ) : ℤ) * (hRight w[i]! w[i + 1]! : ℤ) from
      sum_bij' (fun j _ ↦ w.length - 1 - j) (fun i _ ↦ w.length - 1 - i)
        (fun _ hj ↦ mem_range.mpr (by rw [mem_Ico] at hj; omega))
        (fun _ hi ↦ mem_Ico.mpr (by rw [mem_range] at hi; omega))
        (fun _ hj ↦ by rw [mem_Ico] at hj; omega) (fun _ hi ↦ by rw [mem_range] at hi; omega)
        fun j hj ↦ by
          rw [mem_Ico] at hj; dsimp [fw]
          rw [show w.length - 1 - (w.length - 1 - j) = j by omega,
            show w.length - 1 - j + 1 = w.length - j by omega],
      rightEnergy_def, numZeroOne_def]; push_cast; rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi; have hwl : 1 ≤ w.length := by omega
    rw [Int.ofNat_sub (by omega), Int.ofNat_sub hwl]; push_cast; ring
  have hg : ∑ j ∈ Ico 1 w.length, fg j = (k : ℤ) * ((k : ℤ) + a.val) := by
    rw [hk]; exact sum_groundBit_hRight a k
  rw [h1, hg, hrev]; ring

private lemma hLeft_groundBit_diff (j : ℕ) (hj : 0 < j) :
    (hLeft (groundBit 0 (j + 1)) (groundBit 0 j) : ℤ) -
      (hLeft (groundBit 1 (j + 1)) (groundBit 1 j) : ℤ) = if j % 2 = 1 then -1 else 1 := by
  rw [groundBit_pos 0 (by omega), groundBit_pos 0 hj, groundBit_pos 1 (by omega),
    groundBit_pos 1 hj]
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
    simp [Nat.add_mod, h, hLeft_false_true, hLeft_true]
theorem leftEnergyWord_one_eq_zero_add {w : List Bool} {k : ℕ} (hk : w.length = 2 * k + 1) :
    leftEnergyWord 1 w = leftEnergyWord 0 w + k := by
  let fd : ℕ → ℤ := fun j ↦ (j : ℤ) * ((hLeft (groundBit 0 (j + 1)) (groundBit 0 j) : ℤ) -
    (hLeft (groundBit 1 (j + 1)) (groundBit 1 j) : ℤ))
  have hd : leftEnergyWord 1 w - leftEnergyWord 0 w = ∑ j ∈ Ico 1 (2 * k + 1), fd j := by
    rw [leftEnergyWord_def, leftEnergyWord_def, hk, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by dsimp [fd]; ring
  suffices hsum : ∑ j ∈ Ico 1 (2 * k + 1), fd j = k by omega
  clear hk hd w; induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), ih]
    dsimp [fd]
    rw [hLeft_groundBit_diff (2 * k + 1) (by omega), hLeft_groundBit_diff (2 * k + 2) (by omega)]
    simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 2) % 2 = 0 by omega]; omega

/-- Left energy of a Kyoto path `p` as an integer. -/
noncomputable def leftEnergyInt {a : Fin 2} (p : KyotoPath a) : ℤ := leftEnergyWord a (toWord p)
theorem leftEnergyInt_def {a : Fin 2} (p : KyotoPath a) :
    leftEnergyInt p = leftEnergyWord a (toWord p) := (rfl)
@[simp] theorem leftEnergyInt_ofWord {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    leftEnergyInt (ofWord a w hw) = leftEnergyWord a w := by
  rw [leftEnergyInt_def, toWord_ofWord, leftEnergyWord_stripGroundPrefix w hw]
theorem leftEnergyInt_nonneg {a : Fin 2} (p : KyotoPath a) : 0 ≤ leftEnergyInt p :=
  leftEnergyWord_nonneg (toWord_length_mod_two p)
/-- Left energy (degree) $E_\gets^{\Lambda_a}(p) \in \mathbb{N}$ of a Kyoto path `p`. -/
noncomputable def leftEnergy {a : Fin 2} (p : KyotoPath a) : ℕ := (leftEnergyInt p).toNat
theorem leftEnergy_def {a : Fin 2} (p : KyotoPath a) :
    leftEnergy p = (leftEnergyInt p).toNat := (rfl)
@[simp] theorem coe_leftEnergy {a : Fin 2} (p : KyotoPath a) :
    (leftEnergy p : ℤ) = leftEnergyInt p := Int.toNat_of_nonneg (leftEnergyInt_nonneg p)
@[simp] theorem leftEnergy_groundState (a : Fin 2) : leftEnergy (groundState a) = 0 := by
  zify; fin_cases a <;> simp [leftEnergyInt_def]
@[simp] theorem leftEnergy_ofWord {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    leftEnergy (ofWord a w hw) = (leftEnergyWord a w).toNat := by
  rw [leftEnergy_def, leftEnergyInt_ofWord]
theorem leftEnergy_of_f_eq_some {a : Fin 2} {p q : KyotoPath a}
    (h : (kyotoCrystal a).f sl2SimpleNode p = some q) : leftEnergy q = leftEnergy p := by
  have hf : wordF1 (toWord p) = some (toWord q) := by
    rw [← kyotoCrystal_f_map_toWord, h, Option.map_some]
  zify; rw [coe_leftEnergy, coe_leftEnergy, leftEnergyInt_def, leftEnergyInt_def]
  set k := (toWord p).length / 2
  have hp : (toWord p).length = 2 * k + a.val := by have := toWord_length_mod_two p; omega
  have hq : (toWord q).length = 2 * k + a.val := (length_of_wordF1_eq_some hf).trans hp
  rw [leftEnergyWord_eq_rightEnergy_sub hp, leftEnergyWord_eq_rightEnergy_sub hq,
    length_of_wordF1_eq_some hf, rightEnergy_of_wordF1_eq_some hf,
    numZeroOne_of_wordF1_eq_some hf]
theorem leftEnergy_of_e_eq_some {a : Fin 2} {p q : KyotoPath a}
    (h : (kyotoCrystal a).e sl2SimpleNode p = some q) : leftEnergy q = leftEnergy p :=
  (leftEnergy_of_f_eq_some ((kyotoCrystal a).e_eq_some_iff.mp h)).symm
theorem leftEnergy_eq_of_adj {a : Fin 2} {p q : KyotoPath a}
    (h : (kyotoCrystal a).graph.Adj p q) : leftEnergy p = leftEnergy q := by
  obtain ⟨i, h' | h'⟩ := (kyotoCrystal a).graph_adj_iff.mp h <;> rw [sl2SimpleNode_eq i] at h'
  · exact (leftEnergy_of_e_eq_some h').symm
  · exact leftEnergy_of_e_eq_some h'
private lemma walk_const {a : Fin 2} {α : Type*} (f : KyotoPath a → α)
    (hadj : ∀ ⦃x y : KyotoPath a⦄, (kyotoCrystal a).graph.Adj x y → f x = f y)
    {p q : KyotoPath a} (h : (kyotoCrystal a).graph.Reachable p q) : f p = f q := by
  obtain ⟨w⟩ := h; induction w with | nil => rfl | cons ha _ ih => exact (hadj ha).trans ih
theorem leftEnergy_eq_of_connected {a : Fin 2} {p q : KyotoPath a}
    (h : (kyotoCrystal a).graph.connectedComponentMk p =
      (kyotoCrystal a).graph.connectedComponentMk q) : leftEnergy p = leftEnergy q :=
  walk_const leftEnergy (fun _ _ ↦ leftEnergy_eq_of_adj) (SimpleGraph.ConnectedComponent.exact h)
theorem repDim_eq_of_adj {a : Fin 2} {p q : KyotoPath a}
    (h : (kyotoCrystal a).graph.Adj p q) : repDim p = repDim q := by
  obtain ⟨i, h' | h'⟩ := (kyotoCrystal a).graph_adj_iff.mp h <;> rw [sl2SimpleNode_eq i] at h'
  · exact (repDim_of_e_eq_some h').symm
  · exact repDim_of_e_eq_some h'
theorem repDim_eq_of_connected {a : Fin 2} {p q : KyotoPath a}
    (h : (kyotoCrystal a).graph.connectedComponentMk p =
      (kyotoCrystal a).graph.connectedComponentMk q) : repDim p = repDim q :=
  walk_const repDim (fun _ _ ↦ repDim_eq_of_adj) (SimpleGraph.ConnectedComponent.exact h)

/-- Set $\mathcal{P}_{\Lambda_a}(n, \mathrm{dim})$ of $\tilde{f}_1$-highest paths in
$B(\Lambda_a)$ of left energy `n` generating a `dim`-dimensional $\mathfrak{sl}_2$-module. -/
def PSet (a : Fin 2) (n dim : ℕ) : Set (KyotoPath a) :=
  {p : KyotoPath a | IsF1Highest p ∧ leftEnergy p = n ∧ repDim p = dim}
/-- Set $\mathcal{P}_{\Lambda_a}$ of Kyoto paths in $B(\Lambda_a)$ of $\mathfrak{sl}_2$-weight
$a \overline{\Lambda}_1$ (corresponding to affine weight $\Lambda_a - n\delta$). -/
def PWeightSet (a : Fin 2) : Set (KyotoPath a) :=
  {p : KyotoPath a |
    (kyotoCrystal a).φ sl2SimpleNode p = (kyotoCrystal a).ε sl2SimpleNode p + a.val}
/-- Set $\mathcal{C}_{\Lambda_a}(n, \mathrm{dim})$ of $\tilde{f}_1$-connected components in
$B(\Lambda_a)$ with `dim` vertices and constant left energy `n`. -/
def CSet (a : Fin 2) (n dim : ℕ) : Set ((kyotoCrystal a).graph.ConnectedComponent) :=
  {C : (kyotoCrystal a).graph.ConnectedComponent | Nat.card C = dim ∧ ∀ p ∈ C, leftEnergy p = n}
@[simp] theorem mem_PSet_iff {a : Fin 2} {n dim : ℕ} {p : KyotoPath a} :
    p ∈ PSet a n dim ↔ IsF1Highest p ∧ leftEnergy p = n ∧ repDim p = dim := Iff.rfl
@[simp] theorem mem_PWeightSet_iff {a : Fin 2} {p : KyotoPath a} :
    p ∈ PWeightSet a ↔
      (kyotoCrystal a).φ sl2SimpleNode p = (kyotoCrystal a).ε sl2SimpleNode p + a.val := Iff.rfl
@[simp] theorem mem_CSet_iff {a : Fin 2} {n dim : ℕ}
    {C : (kyotoCrystal a).graph.ConnectedComponent} :
    C ∈ CSet a n dim ↔ Nat.card C = dim ∧ ∀ p ∈ C, leftEnergy p = n := Iff.rfl

private noncomputable def sl2Head {a : Fin 2} (p : KyotoPath a) : KyotoPath a :=
  ((kyotoCrystal a).eIter sl2SimpleNode ((kyotoCrystal a).ε sl2SimpleNode p) p).get
    ((kyotoCrystal a).isSome_eIter_iff.mpr le_rfl)
private lemma eIter_sl2Head {a : Fin 2} (p : KyotoPath a) :
    (kyotoCrystal a).eIter sl2SimpleNode ((kyotoCrystal a).ε sl2SimpleNode p) p =
      some (sl2Head p) := (Option.some_get _).symm
private lemma reachable_of_eIter {a : Fin 2} : ∀ {n : ℕ} {p q : KyotoPath a},
    (kyotoCrystal a).eIter sl2SimpleNode n p = some q → (kyotoCrystal a).graph.Reachable p q
  | 0, _, _, h => by simp only [eIter_zero, Option.some.injEq] at h; rw [h]
  | n + 1, _, _, h => by
    rw [eIter_succ, Option.bind_eq_some_iff] at h; obtain ⟨_, hr, hq⟩ := h
    exact ((kyotoCrystal a).graph_adj_of_e_eq_some hr).reachable.trans (reachable_of_eIter hq)
private lemma sl2Head_eq_of_reachable {a : Fin 2} {p q : KyotoPath a}
    (h : (kyotoCrystal a).graph.Reachable p q) : sl2Head q = sl2Head p := by
  have he : ∀ {x y : KyotoPath a}, (kyotoCrystal a).e sl2SimpleNode x = some y →
      sl2Head y = sl2Head x := fun {x y} hxy ↦ by
    have hx := eIter_sl2Head x
    rw [((kyotoCrystal a).ε_of_e_eq_some hxy).symm, eIter_succ, hxy, Option.bind_some,
      eIter_sl2Head y] at hx
    exact Option.some.inj hx
  refine (walk_const sl2Head (fun x y hadj ↦ ?_) h).symm
  obtain ⟨i, h' | h'⟩ := (kyotoCrystal a).graph_adj_iff.mp hadj <;> rw [sl2SimpleNode_eq i] at h'
  · exact (he h').symm
  · exact he h'
private lemma sl2Head_eq_self {a : Fin 2} {p : KyotoPath a} (hp : IsF1Highest p) :
    sl2Head p = p := by
  have hε : (kyotoCrystal a).ε sl2SimpleNode p = 0 :=
    ((kyotoCrystal a).isHighestWeight_iff_forall_ε_eq_zero.mp hp) sl2SimpleNode
  have he := eIter_sl2Head p; rw [hε, eIter_zero, Option.some.injEq] at he; exact he.symm

theorem exists_unique_isF1Highest_of_component {a : Fin 2}
    (C : (kyotoCrystal a).graph.ConnectedComponent) :
    ∃! p : KyotoPath a, p ∈ C ∧ IsF1Highest p := by
  obtain ⟨x, hx⟩ := C.exists_rep
  refine ⟨sl2Head x, ⟨?_, ?_⟩, fun y ⟨hyC, hyH⟩ ↦ ?_⟩
  · rw [← hx]
    exact SimpleGraph.ConnectedComponent.sound (reachable_of_eIter (eIter_sl2Head x)).symm
  · rw [isF1Highest_def, isHighestWeight_iff_forall_ε_eq_zero]
    intro i; rw [sl2SimpleNode_eq i]
    have h := (kyotoCrystal a).ε_of_eIter_eq_some (eIter_sl2Head x); omega
  · rw [← sl2Head_eq_self hyH,
      sl2Head_eq_of_reachable (SimpleGraph.ConnectedComponent.exact (hx.trans hyC.symm))]

theorem natCard_component_eq_repDim {a : Fin 2} {p : KyotoPath a} (hp : IsF1Highest p) :
    Nat.card ((kyotoCrystal a).graph.connectedComponentMk p) = repDim p := by
  have hεp : (kyotoCrystal a).ε sl2SimpleNode p = 0 :=
    ((kyotoCrystal a).isHighestWeight_iff_forall_ε_eq_zero.mp hp) sl2SimpleNode
  have hdim : repDim p = (kyotoCrystal a).φ sl2SimpleNode p + 1 := repDim_eq_φ_add_one hp
  let elem : Fin (repDim p) → KyotoPath a := fun k ↦
    ((kyotoCrystal a).fIter sl2SimpleNode k.1 p).get
      ((kyotoCrystal a).isSome_fIter_iff.mpr (by have := k.2; omega))
  have helem : ∀ k, (kyotoCrystal a).fIter sl2SimpleNode k.1 p = some (elem k) := fun _ ↦
    (Option.some_get _).symm
  have hback : ∀ q ∈ (kyotoCrystal a).graph.connectedComponentMk p,
      (kyotoCrystal a).fIter sl2SimpleNode ((kyotoCrystal a).ε sl2SimpleNode q) p = some q :=
    fun q hq ↦ (kyotoCrystal a).fIter_eq_some_iff.mpr <| by
      rw [← sl2Head_eq_self hp,
        ← sl2Head_eq_of_reachable (SimpleGraph.ConnectedComponent.exact hq).symm]
      exact eIter_sl2Head q
  let e : Fin (repDim p) ≃ ((kyotoCrystal a).graph.connectedComponentMk p) :=
    { toFun := fun k ↦ ⟨elem k, SimpleGraph.ConnectedComponent.sound
        (reachable_of_eIter ((kyotoCrystal a).fIter_eq_some_iff.mp (helem k)))⟩
      invFun := fun q ↦ ⟨(kyotoCrystal a).ε sl2SimpleNode q.1, by
        rw [hdim]
        exact Nat.lt_succ_of_le <| (kyotoCrystal a).isSome_fIter_iff.mp
          (Option.isSome_iff_exists.mpr ⟨_, hback q.1 q.2⟩)⟩
      left_inv := fun k ↦ Fin.ext <| by
        have h := (kyotoCrystal a).ε_of_fIter_eq_some (helem k); rw [hεp, zero_add] at h; exact h
      right_inv := fun q ↦ Subtype.ext <| Option.some.inj <|
        (helem _).symm.trans (hback q.1 q.2) }
  rw [Nat.card_congr e.symm, Nat.card_fin]
theorem natCard_component_eq_repDim_of_mem {a : Fin 2} (p : KyotoPath a) :
    Nat.card ((kyotoCrystal a).graph.connectedComponentMk p) = repDim p := by
  obtain ⟨q, ⟨hq_mem, hq_high⟩, _⟩ :=
    exists_unique_isF1Highest_of_component ((kyotoCrystal a).graph.connectedComponentMk p)
  have hconn : (kyotoCrystal a).graph.connectedComponentMk p =
      (kyotoCrystal a).graph.connectedComponentMk q := hq_mem.symm
  rw [hconn, natCard_component_eq_repDim hq_high, repDim_eq_of_connected hconn]

/-- Canonical bijection between $\tilde{f}_1$-highest paths in
$\mathcal{P}_{\Lambda_a}(n, \mathrm{dim})$ and $\tilde{f}_1$-connected components in
$\mathcal{C}_{\Lambda_a}(n, \mathrm{dim})$. -/
noncomputable def psetEquivCSet (a : Fin 2) (n dim : ℕ) : PSet a n dim ≃ CSet a n dim where
  toFun p := ⟨(kyotoCrystal a).graph.connectedComponentMk p.1,
    (natCard_component_eq_repDim p.2.1).trans p.2.2.2,
    fun _ hq ↦ (leftEnergy_eq_of_connected hq).trans p.2.2.1⟩
  invFun C :=
    let hp := exists_unique_isF1Highest_of_component C.1
    ⟨hp.choose, hp.choose_spec.1.2, C.2.2 _ hp.choose_spec.1.1, by
      have hc := natCard_component_eq_repDim hp.choose_spec.1.2
      rw [show (kyotoCrystal a).graph.connectedComponentMk hp.choose = C.1 from
        hp.choose_spec.1.1] at hc; exact hc.symm.trans C.2.1⟩
  left_inv p := Subtype.ext <| ((exists_unique_isF1Highest_of_component
    ((kyotoCrystal a).graph.connectedComponentMk p.1)).choose_spec.2 p.1 ⟨rfl, p.2.1⟩).symm
  right_inv C := Subtype.ext (exists_unique_isF1Highest_of_component C.1).choose_spec.1.1
@[simp] theorem psetEquivCSet_apply_val (a : Fin 2) (n dim : ℕ) (p : PSet a n dim) :
    (psetEquivCSet a n dim p).1 = (kyotoCrystal a).graph.connectedComponentMk p.1 := (rfl)
theorem psetEquivCSet_symm_apply_mem (a : Fin 2) (n dim : ℕ) (C : CSet a n dim) :
    ((psetEquivCSet a n dim).symm C).1 ∈ C.1 ∧
      IsF1Highest ((psetEquivCSet a n dim).symm C).1 :=
  (exists_unique_isF1Highest_of_component C.1).choose_spec.1

end Papers.arxiv_2605_30806
