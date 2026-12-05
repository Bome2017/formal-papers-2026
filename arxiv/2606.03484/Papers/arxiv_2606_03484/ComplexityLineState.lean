module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03484.ComplexityMachine
public import Papers.arxiv_2606_03484.FormulaEncoding
public import Papers.arxiv_2606_03484.ProofSearch
import Mathlib.Data.Finset.Card

/-!
# Line-Sequent Bit Matrices and Stack-Machine Step Equivalences

This module defines well-formed fixed-width `(N + 1) × N` line-sequent bit matrices
`LineSeqData`, translates them faithfully to `TreeSequent ℕ ℕ` along reachable DFS configurations,
and establishes exact bit-decoding and single-step transition lemmas for `dfProveStep` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.LineSeqData`: concrete `(N + 1) × N` line-sequent representation,
  well-formedness `LineSeqData.WF`, sequent bridge `LineSeqData.toSequent`, and invariant
  `LineSeqData.Reachable`.
- `Papers.arxiv_2606_03484.evalState`, `Papers.arxiv_2606_03484.retState`: stack-machine
  evaluation and return configurations.
- `Papers.arxiv_2606_03484.step_ret_halt`, `Papers.arxiv_2606_03484.step_ret_and_false`,
  `Papers.arxiv_2606_03484.step_ret_and_true`, `Papers.arxiv_2606_03484.step_ret_or_true`,
  `Papers.arxiv_2606_03484.step_ret_or_false_next`,
  `Papers.arxiv_2606_03484.step_ret_or_false_done`: return-mode step reductions.
- `Papers.arxiv_2606_03484.step_eval_init`, `Papers.arxiv_2606_03484.step_eval_impL`,
  `Papers.arxiv_2606_03484.step_eval_impR`, `Papers.arxiv_2606_03484.step_eval_box4L`,
  `Papers.arxiv_2606_03484.step_eval_boxDB`, `Papers.arxiv_2606_03484.step_eval_stable`:
  evaluation-mode step reductions mirroring `EvalProve`.

## Source correspondence

- `sec-proof-search.tex`:
  line-sequent configuration invariants and rule-by-rule simulation by `dfProveStep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

/-! ### 1. Fixed-Width Line-Sequent Bit Matrices and Semantic Bridge -/

private lemma idx_lt_mul {m r k N : ℕ} (hm : m ≤ k) (hr : r < N) : m * N + r < (k + 1) * N := by
  have : (m + 1) * N ≤ (k + 1) * N := Nat.mul_le_mul_right N (by omega)
  rw [Nat.add_one_mul] at this; omega

private lemma grid_div {N m r : ℕ} (hr : r < N) : (m * N + r) / N = m := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]

private lemma grid_mod {N m r : ℕ} (hr : r < N) : (m * N + r) % N = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma grid_idx_inj {N m₁ r₁ m₂ r₂ : ℕ} (hr₁ : r₁ < N) (hr₂ : r₂ < N)
    (heq : m₁ * N + r₁ = m₂ * N + r₂) : m₁ = m₂ ∧ r₁ = r₂ :=
  ⟨(grid_div hr₁).symm.trans ((congrArg (· / N) heq).trans (grid_div hr₂)),
   (grid_mod hr₁).symm.trans ((congrArg (· % N) heq).trans (grid_mod hr₂))⟩

private lemma grid_ne_of_gt {N m m' r r' : ℕ} (hm : m < m') (hr : r < N) :
    m' * N + r' ≠ m * N + r := by
  have : (m + 1) * N ≤ m' * N := Nat.mul_le_mul_right N hm
  rw [Nat.add_one_mul] at this; omega

private lemma set_append_left_mid (a b : List Bool) {i : ℕ} (hi : i < a.length) (x : Bool) :
    (a ++ b).set i x = a.set i x ++ b := by
  rw [List.set_append, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]

private lemma set_append_right_mid (a b : List Bool) {i : ℕ} (hi : a.length ≤ i) (x : Bool) :
    (a ++ b).set i x = a ++ b.set (i - a.length) x := by
  rw [List.set_append, ite_eq_right_iff.mpr fun h ↦ (Nat.not_lt.mpr hi h).elim]

private lemma getD_set_eq (L : List Bool) {i j : ℕ} (hi : i < L.length) (x : Bool) :
    (L.set i x).getD j false = if j = i then x else L.getD j false := by
  by_cases hji : j = i
  · subst hji; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji), hji]

private lemma getD_replicate_false (n i : ℕ) : (List.replicate n false).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl

/-- Generic well-formed `(N + 1) × N` bit grid supporting labels `0, ..., k`. -/
structure GridWF (N k : ℕ) (g : List Bool) : Prop where
  /-- Total flattened matrix bit-length is `(N + 1) * N`. -/
  len : g.length = (N + 1) * N
  /-- All rows strictly beyond `k` contain only `false` bits. -/
  zero_above : ∀ m r, k < m → g.getD (m * N + r) false = false

private lemma GridWF.getD_set {N k : ℕ} {g : List Bool} (hg : GridWF N k g) (hk : k ≤ N)
    {m₁ m₂ r₁ r₂ : ℕ} (hm₁ : m₁ ≤ N) (hr₁ : r₁ < N) (hr₂ : r₂ < N) :
    (g.set (m₁ * N + r₁) true).getD (m₂ * N + r₂) false =
      if m₂ = m₁ ∧ r₂ = r₁ then true else g.getD (m₂ * N + r₂) false := by
  have _ := hk
  rw [getD_set_eq _ (hg.len ▸ idx_lt_mul hm₁ hr₁)]
  by_cases heq : m₂ = m₁ ∧ r₂ = r₁
  · obtain ⟨rfl, rfl⟩ := heq; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (heq (grid_idx_inj hr₂ hr₁ h')).elim,
      ite_eq_right_iff.mpr fun h' ↦ (heq h').elim]

private lemma GridWF.set_same {N k : ℕ} {g : List Bool} (hg : GridWF N k g) (hk : k ≤ N)
    {m r : ℕ} (hm : m ≤ k) (hr : r < N) : GridWF N k (g.set (m * N + r) true) where
  len := by simp [hg.len]
  zero_above := fun m' r' hm' ↦ by
    rw [getD_set_eq _ (hg.len ▸ idx_lt_mul (hm.trans hk) hr),
      ite_eq_right_iff.mpr fun h ↦ (grid_ne_of_gt (by omega) hr h).elim]
    exact hg.zero_above m' r' hm'

private lemma GridWF.set_succ {N k : ℕ} {g : List Bool} (hg : GridWF N k g) (hk : k < N)
    {r : ℕ} (hr : r < N) : GridWF N (k + 1) (g.set ((k + 1) * N + r) true) where
  len := by simp [hg.len]
  zero_above := fun m' r' hm' ↦ by
    rw [getD_set_eq _ (hg.len ▸ idx_lt_mul (m := k + 1) (by omega) hr),
      ite_eq_right_iff.mpr fun h ↦ (grid_ne_of_gt hm' hr h).elim]
    exact hg.zero_above m' r' (by omega)

private noncomputable def gridFinset (φ : Formula ℕ) (k : ℕ) (g : List Bool) :
    Finset (ℕ × Formula ℕ) :=
  ((Finset.range (k + 1) ×ˢ Finset.range (numCanon (encodeFormula φ))).filter
    fun p ↦ g.getD (p.1 * numCanon (encodeFormula φ) + p.2) false = true).image
      fun p ↦ (p.1, formAt φ p.2)

private lemma mem_gridFinset_iff {φ : Formula ℕ} {k : ℕ} {g : List Bool} {m : ℕ} {ψ : Formula ℕ} :
    (m, ψ) ∈ gridFinset φ k g ↔
      m ≤ k ∧ ∃ r < numCanon (encodeFormula φ),
        formAt φ r = ψ ∧ g.getD (m * numCanon (encodeFormula φ) + r) false = true := by
  simp only [gridFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨m', r, ⟨⟨hm', hr⟩, hget⟩, hm_eq, hψ⟩ ↦ ⟨by omega, r, hr, hψ, hm_eq ▸ hget⟩,
    fun ⟨hm, r, hr, hψ, hget⟩ ↦ ⟨m, r, ⟨⟨by omega, hr⟩, hget⟩, rfl, hψ⟩⟩

private lemma mem_gridFinset_formAt_iff {φ : Formula ℕ} {k : ℕ} {g : List Bool} {m r : ℕ}
    (hm : m ≤ k) (hr : r < numCanon (encodeFormula φ)) :
    (m, formAt φ r) ∈ gridFinset φ k g ↔
      g.getD (m * numCanon (encodeFormula φ) + r) false = true := by
  rw [mem_gridFinset_iff]
  exact ⟨fun ⟨_, r', hr', heq, hget⟩ ↦ by rwa [formAt_inj hr' hr heq] at hget,
    fun hget ↦ ⟨hm, r, hr, rfl, hget⟩⟩

private lemma gridFinset_set_same {φ : Formula ℕ} {k : ℕ} {g : List Bool}
    (hg : GridWF (numCanon (encodeFormula φ)) k g) (hk : k ≤ numCanon (encodeFormula φ))
    {m r : ℕ} (hm : m ≤ k) (hr : r < numCanon (encodeFormula φ)) :
    gridFinset φ k (g.set (m * numCanon (encodeFormula φ) + r) true) =
      insertForm m (formAt φ r) (gridFinset φ k g) := by
  ext ⟨x, y⟩
  simp only [mem_gridFinset_iff, mem_insertForm_iff, Prod.mk.injEq]
  refine ⟨fun ⟨hx, r', hr', hψ, hget⟩ ↦ ?_, fun h' ↦ ?_⟩
  · rw [hg.getD_set hk (hm.trans hk) hr hr'] at hget
    split_ifs at hget with heq
    · exact Or.inl ⟨heq.1, (heq.2 ▸ hψ).symm⟩
    · exact Or.inr ⟨hx, r', hr', hψ, hget⟩
  · rcases h' with ⟨rfl, rfl⟩ | ⟨hx, r', hr', hψ, hget⟩
    · refine ⟨hm, r, hr, rfl, ?_⟩; rw [hg.getD_set hk (hm.trans hk) hr hr]; simp
    · refine ⟨hx, r', hr', hψ, ?_⟩
      rw [hg.getD_set hk (hm.trans hk) hr hr']; split_ifs <;> [rfl; exact hget]

private lemma gridFinset_set_succ {φ : Formula ℕ} {k : ℕ} {g : List Bool}
    (hg : GridWF (numCanon (encodeFormula φ)) k g) (hk : k < numCanon (encodeFormula φ))
    {r : ℕ} (hr : r < numCanon (encodeFormula φ)) :
    gridFinset φ (k + 1) (g.set ((k + 1) * numCanon (encodeFormula φ) + r) true) =
      insertForm (k + 1) (formAt φ r) (gridFinset φ k g) := by
  ext ⟨x, y⟩
  simp only [mem_gridFinset_iff, mem_insertForm_iff, Prod.mk.injEq]
  refine ⟨fun ⟨_, r', hr', hψ, hget⟩ ↦ ?_, fun h' ↦ ?_⟩
  · rw [hg.getD_set (Nat.le_of_lt hk) (by omega) hr hr'] at hget
    split_ifs at hget with heq
    · exact Or.inl ⟨heq.1, (heq.2 ▸ hψ).symm⟩
    · have hle : x ≤ k := by
        by_contra hgt; rw [hg.zero_above x r' (by omega)] at hget; cases hget
      exact Or.inr ⟨hle, r', hr', hψ, hget⟩
  · rcases h' with ⟨rfl, rfl⟩ | ⟨hx, r', hr', hψ, hget⟩
    · refine ⟨le_rfl, r, hr, rfl, ?_⟩
      rw [hg.getD_set (Nat.le_of_lt hk) (by omega) hr hr]; simp
    · refine ⟨by omega, r', hr', hψ, ?_⟩
      rw [hg.getD_set (Nat.le_of_lt hk) (by omega) hr hr']; split_ifs <;> [rfl; exact hget]

/-- Concrete `(N + 1) × N` line-sequent bit-matrix representation for depth `k`. -/
structure LineSeqData (N : ℕ) where
  /-- Leaf index `k` of the line `0 → 1 → ... → k`. -/
  k : ℕ
  /-- Flattened `(N + 1) × N` antecedent bit matrix. -/
  ant : List Bool
  /-- Flattened `(N + 1) × N` consequent bit matrix. -/
  con : List Bool

/-- Well-formedness invariant on a concrete `LineSeqData` matrix. -/
structure LineSeqData.WF {N : ℕ} (sd : LineSeqData N) : Prop where
  /-- Line length bounded by subformula count `N`. -/
  hk : sd.k ≤ N
  /-- Antecedent matrix is well-formed. -/
  hant : GridWF N sd.k sd.ant
  /-- Consequent matrix is well-formed. -/
  hcon : GridWF N sd.k sd.con
  /-- Root target formula `φ` (rank `0`) stays in the root consequent. -/
  hroot : sd.con.getD 0 false = true

/-- Reads antecedent bit `(m, r)` from `sd`. -/
def LineSeqData.getAnt {N : ℕ} (sd : LineSeqData N) (m r : ℕ) : Bool :=
  sd.ant.getD (m * N + r) false

lemma LineSeqData.getAnt_def {N : ℕ} (sd : LineSeqData N) (m r : ℕ) :
    sd.getAnt m r = sd.ant.getD (m * N + r) false := by rfl

/-- Reads consequent bit `(m, r)` from `sd`. -/
def LineSeqData.getCon {N : ℕ} (sd : LineSeqData N) (m r : ℕ) : Bool :=
  sd.con.getD (m * N + r) false

lemma LineSeqData.getCon_def {N : ℕ} (sd : LineSeqData N) (m r : ℕ) :
    sd.getCon m r = sd.con.getD (m * N + r) false := by rfl

/-- Inserts antecedent bit `(m, r)` into `sd`. -/
@[expose] def LineSeqData.setAnt {N : ℕ} (sd : LineSeqData N) (m r : ℕ) : LineSeqData N :=
  { sd with ant := sd.ant.set (m * N + r) true }

@[simp] lemma LineSeqData.k_setAnt {N : ℕ} (sd : LineSeqData N) (m r : ℕ) :
    (sd.setAnt m r).k = sd.k := by rfl

@[simp] lemma LineSeqData.ant_setAnt {N : ℕ} (sd : LineSeqData N) (m r : ℕ) :
    (sd.setAnt m r).ant = sd.ant.set (m * N + r) true := by rfl

@[simp] lemma LineSeqData.con_setAnt {N : ℕ} (sd : LineSeqData N) (m r : ℕ) :
    (sd.setAnt m r).con = sd.con := by rfl

/-- Inserts consequent bit `(m, r)` into `sd`. -/
@[expose] def LineSeqData.setCon {N : ℕ} (sd : LineSeqData N) (m r : ℕ) : LineSeqData N :=
  { sd with con := sd.con.set (m * N + r) true }

@[simp] lemma LineSeqData.k_setCon {N : ℕ} (sd : LineSeqData N) (m r : ℕ) :
    (sd.setCon m r).k = sd.k := by rfl

@[simp] lemma LineSeqData.ant_setCon {N : ℕ} (sd : LineSeqData N) (m r : ℕ) :
    (sd.setCon m r).ant = sd.ant := by rfl

@[simp] lemma LineSeqData.con_setCon {N : ℕ} (sd : LineSeqData N) (m r : ℕ) :
    (sd.setCon m r).con = sd.con.set (m * N + r) true := by rfl

/-- Extends `sd` to leaf `k + 1` with `□ψ` (`rBox`) in antecedent and `ψ` (`rSub`) in
consequent. -/
@[expose] def LineSeqData.extendBoxDBData {N : ℕ} (sd : LineSeqData N) (rBox rSub : ℕ) :
    LineSeqData N where
  k := sd.k + 1
  ant := sd.ant.set ((sd.k + 1) * N + rBox) true
  con := sd.con.set ((sd.k + 1) * N + rSub) true

@[simp] lemma LineSeqData.k_extendBoxDBData {N : ℕ} (sd : LineSeqData N) (rBox rSub : ℕ) :
    (sd.extendBoxDBData rBox rSub).k = sd.k + 1 := by rfl

@[simp] lemma LineSeqData.ant_extendBoxDBData {N : ℕ} (sd : LineSeqData N) (rBox rSub : ℕ) :
    (sd.extendBoxDBData rBox rSub).ant = sd.ant.set ((sd.k + 1) * N + rBox) true := by rfl

@[simp] lemma LineSeqData.con_extendBoxDBData {N : ℕ} (sd : LineSeqData N) (rBox rSub : ℕ) :
    (sd.extendBoxDBData rBox rSub).con = sd.con.set ((sd.k + 1) * N + rSub) true := by rfl

/-- Encodes `sd` as a `seqBits N`-bit list. -/
def LineSeqData.encode {N : ℕ} (sd : LineSeqData N) : List Bool :=
  encodeUnary N sd.k ++ sd.ant ++ sd.con

lemma LineSeqData.encode_def {N : ℕ} (sd : LineSeqData N) :
    sd.encode = encodeUnary N sd.k ++ sd.ant ++ sd.con := by rfl

theorem LineSeqData.length_encode {N : ℕ} {sd : LineSeqData N} (h : sd.WF) :
    sd.encode.length = seqBits N := by
  simp only [LineSeqData.encode, seqBits_def, List.length_append, length_encodeUnary h.hk,
    h.hant.len, h.hcon.len]; omega

/-- Initial matrix representing `TreeSequent.initSequent 0 φ`. -/
def LineSeqData.init (N : ℕ) : LineSeqData N where
  k := 0
  ant := List.replicate ((N + 1) * N) false
  con := (List.replicate ((N + 1) * N) false).set 0 true

lemma LineSeqData.init_def (N : ℕ) :
    LineSeqData.init N =
      ⟨0, List.replicate ((N + 1) * N) false, (List.replicate ((N + 1) * N) false).set 0 true⟩ := by
  rfl

theorem LineSeqData.wf_init {N : ℕ} (hN : 0 < N) : (LineSeqData.init N).WF := by
  have hpos : 0 < (List.replicate ((N + 1) * N) false).length := by
    rw [List.length_replicate]; exact Nat.mul_pos (Nat.succ_pos N) hN
  refine ⟨Nat.zero_le N, ⟨by simp [init], fun _ _ _ ↦ getD_replicate_false _ _⟩,
    ⟨by simp [init], fun m r hm ↦ ?_⟩, ?_⟩
  · have hne : m * N + r ≠ 0 := by
      have : 1 * N ≤ m * N := Nat.mul_le_mul_right N hm; omega
    rw [init, getD_set_eq _ hpos, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, getD_replicate_false]
  · rw [init, getD_set_eq _ hpos]; rfl

theorem LineSeqData.WF.setAnt {N : ℕ} {sd : LineSeqData N} (h : sd.WF) {m r : ℕ}
    (hm : m ≤ sd.k) (hr : r < N) : (sd.setAnt m r).WF :=
  ⟨h.hk, h.hant.set_same h.hk hm hr, h.hcon, h.hroot⟩

theorem LineSeqData.WF.setCon {N : ℕ} {sd : LineSeqData N} (h : sd.WF) {m r : ℕ}
    (hm : m ≤ sd.k) (hr : r < N) : (sd.setCon m r).WF := by
  refine ⟨h.hk, h.hant, h.hcon.set_same h.hk hm hr, ?_⟩
  rw [LineSeqData.setCon, getD_set_eq _ (h.hcon.len ▸ idx_lt_mul (hm.trans h.hk) hr)]
  split_ifs <;> [rfl; exact h.hroot]

theorem LineSeqData.WF.extendBoxDB {N : ℕ} {sd : LineSeqData N} (h : sd.WF)
    (hk : sd.k < N) {rBox rSub : ℕ} (hrBox : rBox < N) (hrSub : rSub < N) :
    (sd.extendBoxDBData rBox rSub).WF := by
  refine ⟨by change sd.k + 1 ≤ N; omega, h.hant.set_succ hk hrBox, h.hcon.set_succ hk hrSub, ?_⟩
  have h0ne : (0 : ℕ) ≠ (sd.k + 1) * N + rSub := by
    have : 1 * N ≤ (sd.k + 1) * N := Nat.mul_le_mul_right N (Nat.succ_pos _); omega
  rw [LineSeqData.extendBoxDBData,
    getD_set_eq _ (h.hcon.len ▸ idx_lt_mul (m := sd.k + 1) (by omega) hrSub),
    ite_eq_right_iff.mpr fun h' ↦ (h0ne h').elim]
  exact h.hroot

private noncomputable def lineRel (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k).image fun i ↦ (i, i + 1)

private lemma mem_lineRel_iff {k a b : ℕ} : (a, b) ∈ lineRel k ↔ a < k ∧ b = a + 1 := by
  simp only [lineRel, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, hi, heq⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨hi, rfl⟩,
    fun ⟨ha, hb⟩ ↦ ⟨a, ha, Prod.ext rfl hb.symm⟩⟩

private lemma lineRel_zero : lineRel 0 = ∅ := by ext ⟨a, b⟩; simp [mem_lineRel_iff]
private lemma lineRel_succ (k : ℕ) : lineRel (k + 1) = insertEdge k (k + 1) (lineRel k) := by
  ext ⟨a, b⟩; simp only [mem_lineRel_iff, mem_insertEdge_iff, Prod.mk.injEq]; omega

private lemma isRelTree_lineRel (k : ℕ) : IsRelTree (lineRel k) := by
  induction k with
  | zero => rw [lineRel_zero]; exact isRelTree_empty
  | succ k ih =>
    rw [lineRel_succ]
    cases k with
    | zero =>
      rw [show insertEdge 0 1 (lineRel 0) = {(0, 1)} by
        ext e; simp [lineRel_zero, mem_insertEdge_iff]]
      exact isRelTree_singleton (by decide)
    | succ m =>
      exact ih.insert_fresh_leaf ⟨(0, 1), mem_lineRel_iff.mpr ⟨by omega, rfl⟩⟩
        (snd_mem_relLabels (mem_lineRel_iff.mpr ⟨by omega, rfl⟩)) fun h ↦ by
          rcases mem_relLabels_iff.mp h with ⟨_, h₁ | h₂⟩
          · have := mem_lineRel_iff.mp h₁; omega
          · have := mem_lineRel_iff.mp h₂; omega

private lemma mem_relLabels_lineRel_iff {k : ℕ} (hk : 0 < k) {x : ℕ} :
    x ∈ relLabels (lineRel k) ↔ x ≤ k := by
  simp only [mem_relLabels_iff, mem_lineRel_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · by_cases hlt : x < k
    · exact ⟨x + 1, Or.inl ⟨hlt, rfl⟩⟩
    · exact ⟨x - 1, Or.inr ⟨by omega, by omega⟩⟩

/-- Semantic `TreeSequent ℕ ℕ` decoded from a well-formed `LineSeqData`. -/
noncomputable def LineSeqData.toSequent (φ : Formula ℕ)
    (sd : LineSeqData (numCanon (encodeFormula φ))) (h : sd.WF) : TreeSequent ℕ ℕ where
  rel := lineRel sd.k
  ant := gridFinset φ sd.k sd.ant
  con := gridFinset φ sd.k sd.con
  isRelTree_rel := isRelTree_lineRel sd.k
  formLabels_subset := fun hne z hz ↦ by
    have hkpos : 0 < sd.k := by
      obtain ⟨⟨a, b⟩, hab⟩ := hne; have := mem_lineRel_iff.mp hab; omega
    rw [mem_relLabels_lineRel_iff hkpos]
    rcases mem_seqFormLabels_iff.mp hz with ha | hc
    · obtain ⟨ψ, hψ⟩ := mem_formLabels_iff.mp ha; exact (mem_gridFinset_iff.mp hψ).1
    · obtain ⟨ψ, hψ⟩ := mem_formLabels_iff.mp hc; exact (mem_gridFinset_iff.mp hψ).1
  card_formLabels_eq_one := fun hemp ↦ by
    have hk0 : sd.k = 0 := by
      by_contra hne
      have h01 : (0, 1) ∈ lineRel sd.k := mem_lineRel_iff.mpr ⟨by omega, rfl⟩
      exact Finset.ne_empty_of_mem h01 hemp
    have heq : seqFormLabels (gridFinset φ sd.k sd.ant) (gridFinset φ sd.k sd.con) = {0} := by
      ext z
      rw [Finset.mem_singleton, mem_seqFormLabels_iff, mem_formLabels_iff, mem_formLabels_iff]
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rcases hz with ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩
        · have := (mem_gridFinset_iff.mp hψ).1; omega
        · have := (mem_gridFinset_iff.mp hψ).1; omega
      · subst hz; exact Or.inr ⟨φ, mem_gridFinset_iff.mpr ⟨Nat.zero_le _, 0,
          numCanon_encodeFormula_pos φ, formAt_zero φ, by simpa using h.hroot⟩⟩
    rw [heq, Finset.card_singleton]

theorem LineSeqData.mem_ant_toSequent_iff {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF) {m : ℕ} {ψ : Formula ℕ} :
    (m, ψ) ∈ (sd.toSequent φ h).ant ↔
      m ≤ sd.k ∧ ∃ r < numCanon (encodeFormula φ), formAt φ r = ψ ∧ sd.getAnt m r = true :=
  mem_gridFinset_iff

theorem LineSeqData.mem_con_toSequent_iff {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF) {m : ℕ} {ψ : Formula ℕ} :
    (m, ψ) ∈ (sd.toSequent φ h).con ↔
      m ≤ sd.k ∧ ∃ r < numCanon (encodeFormula φ), formAt φ r = ψ ∧ sd.getCon m r = true :=
  mem_gridFinset_iff

theorem LineSeqData.mem_ant_formAt_iff {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF) {m r : ℕ}
    (hm : m ≤ sd.k) (hr : r < numCanon (encodeFormula φ)) :
    (m, formAt φ r) ∈ (sd.toSequent φ h).ant ↔ sd.getAnt m r = true :=
  mem_gridFinset_formAt_iff hm hr

theorem LineSeqData.mem_con_formAt_iff {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF) {m r : ℕ}
    (hm : m ≤ sd.k) (hr : r < numCanon (encodeFormula φ)) :
    (m, formAt φ r) ∈ (sd.toSequent φ h).con ↔ sd.getCon m r = true :=
  mem_gridFinset_formAt_iff hm hr

theorem LineSeqData.mem_labels_toSequent_iff {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF) {x : ℕ} :
    x ∈ (sd.toSequent φ h).labels ↔ x ≤ sd.k := by
  by_cases hk : sd.k = 0
  · have hemp : (sd.toSequent φ h).rel = ∅ := by change lineRel sd.k = ∅; rw [hk, lineRel_zero]
    rw [TreeSequent.labels_eq_seqFormLabels_of_empty hemp]
    simp only [toSequent, mem_seqFormLabels_iff, mem_formLabels_iff, mem_gridFinset_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with ⟨_, hm, _⟩ | ⟨_, hm, _⟩ <;> exact hm
    · obtain rfl : x = 0 := by omega
      exact Or.inr ⟨φ, Nat.zero_le _, 0, numCanon_encodeFormula_pos φ, formAt_zero φ,
        by simpa using h.hroot⟩
  · have hkpos : 0 < sd.k := by omega
    rw [TreeSequent.labels_eq_relLabels_of_nonempty ⟨(0, 1), mem_lineRel_iff.mpr ⟨hkpos, rfl⟩⟩]
    exact mem_relLabels_lineRel_iff hkpos

theorem LineSeqData.isLeaf_toSequent_iff {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF) {x : ℕ} :
    (sd.toSequent φ h).IsLeaf x ↔ x = sd.k := by
  rw [TreeSequent.isLeaf_iff, sd.mem_labels_toSequent_iff h]
  refine ⟨fun ⟨hle, hout⟩ ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hne; exact hout (x + 1) (mem_lineRel_iff.mpr ⟨by omega, rfl⟩)
  · subst hx; exact ⟨le_rfl, fun y hy ↦ by have := mem_lineRel_iff.mp hy; omega⟩

theorem LineSeqData.seqSubformulas_toSequent {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF) :
    (sd.toSequent φ h).seqSubformulas = φ.subformulas := by
  ext θ; rw [TreeSequent.mem_seqSubformulas_iff]
  refine ⟨fun ⟨_, _, hor, hθ⟩ ↦ ?_, fun hθ ↦ ?_⟩
  · rcases hor with ha | hc
    · obtain ⟨_, r, hr, rfl, _⟩ := (sd.mem_ant_toSequent_iff h).mp ha
      exact Formula.mem_subformulas_trans hθ (formAt_mem_subformulas hr)
    · obtain ⟨_, r, hr, rfl, _⟩ := (sd.mem_con_toSequent_iff h).mp hc
      exact Formula.mem_subformulas_trans hθ (formAt_mem_subformulas hr)
  · exact ⟨0, φ, Or.inr ((sd.mem_con_toSequent_iff h).mpr ⟨Nat.zero_le _, 0,
      numCanon_encodeFormula_pos φ, formAt_zero φ, by simpa [getCon] using h.hroot⟩), hθ⟩

theorem LineSeqData.toSequent_init (φ : Formula ℕ) :
    (LineSeqData.init (numCanon (encodeFormula φ))).toSequent φ
      (LineSeqData.wf_init (numCanon_encodeFormula_pos φ)) = TreeSequent.initSequent (0 : ℕ) φ := by
  have hpos : 0 < (List.replicate ((numCanon (encodeFormula φ) + 1) *
      numCanon (encodeFormula φ)) false).length := by
    rw [List.length_replicate]; exact Nat.mul_pos (Nat.succ_pos _) (numCanon_encodeFormula_pos φ)
  ext ⟨x, y⟩
  · simp [toSequent, lineRel_zero, init]
  · simp only [toSequent, TreeSequent.ant_initSequent, Finset.notMem_empty, iff_false]
    intro hm; obtain ⟨_, _, _, _, hget⟩ := mem_gridFinset_iff.mp hm
    rw [init, getD_replicate_false] at hget; cases hget
  · simp only [toSequent, TreeSequent.con_initSequent, Finset.mem_singleton, Prod.mk.injEq,
      mem_gridFinset_iff]
    refine ⟨fun ⟨hx, r, _, hψ, hget⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
    · have hx0 : x = 0 := by simpa [init] using hx
      subst hx0; rw [init, getD_set_eq _ hpos] at hget
      split_ifs at hget with hr0
      · have hr0' : r = 0 := by omega
        subst hr0'; exact ⟨rfl, (formAt_zero φ ▸ hψ).symm⟩
      · rw [getD_replicate_false] at hget; cases hget
    · subst hx; cases hy
      exact ⟨le_rfl, 0, numCanon_encodeFormula_pos φ, formAt_zero φ, by
        rw [init, Nat.zero_mul, Nat.zero_add, getD_set_eq _ hpos]; rfl⟩

theorem LineSeqData.toSequent_setAnt {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF) {m r : ℕ}
    (hm : m ≤ sd.k) (hr : r < numCanon (encodeFormula φ)) :
    (sd.setAnt m r).toSequent φ (h.setAnt hm hr) =
      (sd.toSequent φ h).insertAnt m ((sd.mem_labels_toSequent_iff h).mpr hm) (formAt φ r) := by
  ext ⟨x, y⟩
  · rfl
  · change (x, y) ∈ gridFinset φ sd.k (sd.setAnt m r).ant ↔ _
    dsimp only [LineSeqData.setAnt]
    rw [gridFinset_set_same h.hant h.hk hm hr, TreeSequent.ant_insertAnt]; rfl
  · rfl

theorem LineSeqData.toSequent_setCon {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF) {m r : ℕ}
    (hm : m ≤ sd.k) (hr : r < numCanon (encodeFormula φ)) :
    (sd.setCon m r).toSequent φ (h.setCon hm hr) =
      (sd.toSequent φ h).insertCon m ((sd.mem_labels_toSequent_iff h).mpr hm) (formAt φ r) := by
  ext ⟨x, y⟩
  · rfl
  · rfl
  · change (x, y) ∈ gridFinset φ sd.k (sd.setCon m r).con ↔ _
    dsimp only [LineSeqData.setCon]
    rw [gridFinset_set_same h.hcon h.hk hm hr, TreeSequent.con_insertCon]; rfl

theorem LineSeqData.toSequent_extendBoxDB {φ ψ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF)
    (hk : sd.k < numCanon (encodeFormula φ)) {rBox : ℕ}
    (hrBox : rBox < numCanon (encodeFormula φ)) (hbox : formAt φ rBox = ψ.box) :
    let rSub := boxSubRank (encodeFormula φ) rBox
    have hrSub := (boxSubRank_spec hrBox hbox).1
    (sd.extendBoxDBData rBox rSub).toSequent φ (h.extendBoxDB hk hrBox hrSub) =
      (sd.toSequent φ h).extendBoxDB sd.k (sd.k + 1)
        ((sd.mem_labels_toSequent_iff h).mpr le_rfl)
        (fun hmem ↦ by have := (sd.mem_labels_toSequent_iff h).mp hmem; omega) ψ := by
  dsimp only
  have hspec := boxSubRank_spec hrBox hbox
  ext ⟨x, y⟩
  · change (x, y) ∈ lineRel (sd.k + 1) ↔ (x, y) ∈ insertEdge sd.k (sd.k + 1) (lineRel sd.k)
    rw [lineRel_succ]
  · change (x, y) ∈ gridFinset φ (sd.k + 1) (sd.extendBoxDBData rBox _).ant ↔ _
    dsimp only [LineSeqData.extendBoxDBData]
    rw [gridFinset_set_succ h.hant hk hrBox, hbox, TreeSequent.ant_extendBoxDB]; rfl
  · change (x, y) ∈ gridFinset φ (sd.k + 1) (sd.extendBoxDBData rBox _).con ↔ _
    dsimp only [LineSeqData.extendBoxDBData]
    rw [gridFinset_set_succ h.hcon hk hspec.1, hspec.2, TreeSequent.con_extendBoxDB]; rfl

theorem LineSeqData.size_toSequent_le {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF) :
    (sd.toSequent φ h).size ≤
      2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) := by
  let S := sd.toSequent φ h; let N := numCanon (encodeFormula φ)
  have hrel : S.rel.card ≤ N :=
    ((Finset.card_image_le).trans (by rw [Finset.card_range])).trans h.hk
  have hlab : S.labels.card ≤ N + 1 := by rw [S.card_labels]; omega
  have hseq : S.seqSubformulas.card = N := by
    rw [show S.seqSubformulas = φ.subformulas from sd.seqSubformulas_toSequent h]
    exact (numCanon_encodeFormula φ).symm
  have hant : S.ant.card ≤ S.labels.card * N := hseq ▸ S.card_ant_le_labels_mul_seqSubformulas
  have hcon : S.con.card ≤ S.labels.card * N := hseq ▸ S.card_con_le_labels_mul_seqSubformulas
  have hmul : S.labels.card * N ≤ (N + 1) * N := Nat.mul_le_mul_right N hlab
  have hsq : 2 * N ^ 2 + 3 * N = N + (N + 1) * N + (N + 1) * N := by
    rw [sq, Nat.add_mul, Nat.one_mul]; omega
  rw [TreeSequent.size_def]; dsimp only [S, N] at hrel hant hcon hmul hsq ⊢
  rw [hsq]; omega

/-- Reachability invariant guaranteeing that `sd.k ≤ |(toSequent φ sd h).activeLeafBoxes sd.k|`. -/
structure LineSeqData.Reachable (φ : Formula ℕ)
    (sd : LineSeqData (numCanon (encodeFormula φ))) : Prop where
  /-- Underlying bit-matrix well-formedness invariant. -/
  wf : sd.WF
  /-- Active leaf-box count at `sd.k` bounds line depth `sd.k`. -/
  k_le : sd.k ≤ ((sd.toSequent φ wf).activeLeafBoxes sd.k).card

theorem LineSeqData.reachable_init (φ : Formula ℕ) :
    (LineSeqData.init (numCanon (encodeFormula φ))).Reachable φ :=
  ⟨LineSeqData.wf_init (numCanon_encodeFormula_pos φ), Nat.zero_le _⟩

private lemma activeLeafBoxes_mono {S₁ S₂ : TreeSequent ℕ ℕ} (hrel : S₁.rel = S₂.rel)
    (hlab : S₁.labels = S₂.labels) (hseq : S₁.seqSubformulas = S₂.seqSubformulas)
    (hant : S₁.ant ⊆ S₂.ant) (l : ℕ) : S₁.activeLeafBoxes l ⊆ S₂.activeLeafBoxes l := fun _ hχ ↦ by
  obtain ⟨h₁, hb, u, hu, hw, ha⟩ := TreeSequent.mem_activeLeafBoxes_iff.mp hχ
  exact TreeSequent.mem_activeLeafBoxes_iff.mpr ⟨hseq ▸ h₁, hb, u, hlab ▸ hu, hrel ▸ hw, hant ha⟩

theorem LineSeqData.reachable_setAnt {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (hR : sd.Reachable φ) {m r : ℕ}
    (hm : m ≤ sd.k) (hr : r < numCanon (encodeFormula φ)) : (sd.setAnt m r).Reachable φ := by
  obtain ⟨h, hk⟩ := hR
  refine ⟨h.setAnt hm hr, ?_⟩
  rw [LineSeqData.k_setAnt]
  refine hk.trans (Finset.card_le_card (activeLeafBoxes_mono ?_ ?_ ?_ ?_ sd.k))
  · rfl
  · rw [sd.toSequent_setAnt h hm hr, TreeSequent.labels_insertAnt]
  · rw [sd.seqSubformulas_toSequent h, (sd.setAnt m r).seqSubformulas_toSequent (h.setAnt hm hr)]
  · rw [sd.toSequent_setAnt h hm hr, TreeSequent.ant_insertAnt]; exact subset_insertForm _ _ _

theorem LineSeqData.reachable_setCon {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (hR : sd.Reachable φ) {m r : ℕ}
    (hm : m ≤ sd.k) (hr : r < numCanon (encodeFormula φ)) : (sd.setCon m r).Reachable φ := by
  obtain ⟨h, hk⟩ := hR
  refine ⟨h.setCon hm hr, ?_⟩
  rw [LineSeqData.k_setCon]
  refine hk.trans (Finset.card_le_card (activeLeafBoxes_mono ?_ ?_ ?_ ?_ sd.k))
  · rfl
  · rw [sd.toSequent_setCon h hm hr, TreeSequent.labels_insertCon]
  · rw [sd.seqSubformulas_toSequent h, (sd.setCon m r).seqSubformulas_toSequent (h.setCon hm hr)]
  · rw [sd.toSequent_setCon h hm hr, TreeSequent.ant_insertCon]

theorem LineSeqData.k_lt_of_saturated_leafBox {φ ψ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (hR : sd.Reachable φ)
    (hSat : (sd.toSequent φ hR.1).IsSaturated) (hcon : (sd.k, ψ.box) ∈ (sd.toSequent φ hR.1).con) :
    sd.k < numCanon (encodeFormula φ) := by
  obtain ⟨h, hk⟩ := hR
  have hleaf : (sd.toSequent φ h).IsLeaf sd.k := (sd.isLeaf_toSequent_iff h).mpr rfl
  have hfresh : sd.k + 1 ∉ (sd.toSequent φ h).labels := fun hm ↦ by
    have := (sd.mem_labels_toSequent_iff h).mp hm; omega
  have hgt := TreeSequent.card_activeLeafBoxes_extendBoxDB_gt hSat hleaf hcon hfresh
  have hle :=
    ((sd.toSequent φ h).extendBoxDB sd.k (sd.k + 1) hleaf.1 hfresh ψ).card_activeLeafBoxes_le
      (sd.k + 1)
  rw [(sd.toSequent φ h).seqSubformulas_extendBoxDB_eq hleaf.1 hfresh hcon,
    sd.seqSubformulas_toSequent h, ← numCanon_encodeFormula φ] at hle
  omega

theorem LineSeqData.reachable_extendBoxDB {φ ψ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (hR : sd.Reachable φ)
    (hSat : (sd.toSequent φ hR.1).IsSaturated) {rBox : ℕ}
    (hrBox : rBox < numCanon (encodeFormula φ)) (hbox : formAt φ rBox = ψ.box)
    (hget : sd.getCon sd.k rBox = true) :
    (sd.extendBoxDBData rBox (boxSubRank (encodeFormula φ) rBox)).Reachable φ := by
  obtain ⟨h, hk⟩ := hR
  have hcon : (sd.k, ψ.box) ∈ (sd.toSequent φ h).con :=
    hbox ▸ (sd.mem_con_formAt_iff h le_rfl hrBox).mpr hget
  have hklt := LineSeqData.k_lt_of_saturated_leafBox ⟨h, hk⟩ hSat hcon
  refine ⟨h.extendBoxDB hklt hrBox (boxSubRank_spec hrBox hbox).1, ?_⟩
  have hfresh : sd.k + 1 ∉ (sd.toSequent φ h).labels := fun hm ↦ by
    have := (sd.mem_labels_toSequent_iff h).mp hm; omega
  have hgt := TreeSequent.card_activeLeafBoxes_extendBoxDB_gt hSat
    ((sd.isLeaf_toSequent_iff h).mpr rfl) hcon hfresh
  simp only [LineSeqData.k_extendBoxDBData]
  rw [sd.toSequent_extendBoxDB h hklt hrBox hbox]
  omega

/-! ### 2. Exact Bit-Decoding Lemmas and Rule Equivalences -/

theorem seqK_encode {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (pre post : List Bool) :
    seqK (encodeFormula φ) (pre ++ sd.encode ++ post) pre.length = sd.k := by
  have h1 : pre ++ sd.encode ++ post =
      pre ++ encodeUnary (numCanon (encodeFormula φ)) sd.k ++ (sd.ant ++ sd.con ++ post) := by
    simp [LineSeqData.encode_def, List.append_assoc]
  rw [seqK_def, h1, decodeUnary_encodeUnary h.hk]

private lemma seqAntBit_encode {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (pre post : List Bool) {m r : ℕ} (hm : m ≤ sd.k)
    (hr : r < numCanon (encodeFormula φ)) :
    seqAntBit (encodeFormula φ) (pre ++ sd.encode ++ post) pre.length m r = sd.getAnt m r := by
  let N := numCanon (encodeFormula φ)
  have hlt : m * N + r < sd.ant.length := h.hant.len ▸ idx_lt_mul (hm.trans h.hk) hr
  have h1 : pre ++ sd.encode ++ post =
      (pre ++ encodeUnary N sd.k) ++ sd.ant ++ (sd.con ++ post) := by
    simp [LineSeqData.encode_def, List.append_assoc, N]
  have hlen : (pre ++ encodeUnary N sd.k).length = pre.length + N := by
    rw [List.length_append, length_encodeUnary h.hk]
  rw [seqAntBit_def, LineSeqData.getAnt_def, h1]; dsimp only [N] at hlen hlt ⊢; rw [← hlen]
  exact getD_append_slice _ sd.ant _ hlt

theorem seqConBit_encode {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (pre post : List Bool) {m r : ℕ} (hm : m ≤ sd.k)
    (hr : r < numCanon (encodeFormula φ)) :
    seqConBit (encodeFormula φ) (pre ++ sd.encode ++ post) pre.length m r = sd.getCon m r := by
  let N := numCanon (encodeFormula φ)
  have hlt : m * N + r < sd.con.length := h.hcon.len ▸ idx_lt_mul (hm.trans h.hk) hr
  have h1 : pre ++ sd.encode ++ post =
      (pre ++ encodeUnary N sd.k ++ sd.ant) ++ sd.con ++ post := by
    simp [LineSeqData.encode_def, List.append_assoc, N]
  have hlen : (pre ++ encodeUnary N sd.k ++ sd.ant).length = pre.length + N + (N + 1) * N := by
    rw [List.length_append, List.length_append, length_encodeUnary h.hk, h.hant.len]
  rw [seqConBit_def, LineSeqData.getCon_def, h1]; dsimp only [N] at hlen hlt ⊢; rw [← hlen]
  exact getD_append_slice _ sd.con _ hlt

private lemma seqSlice_encode {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (pre post : List Bool) :
    seqSlice (encodeFormula φ) (pre ++ sd.encode ++ post) pre.length = sd.encode := by
  rw [seqSlice_def, ← sd.length_encode h]; exact slice_take_drop pre sd.encode post

private lemma setSeqAntBit_encode {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) {m r : ℕ} (hm : m ≤ sd.k) (hr : r < numCanon (encodeFormula φ)) :
    setSeqAntBit (encodeFormula φ) sd.encode m r = (sd.setAnt m r).encode := by
  let N := numCanon (encodeFormula φ)
  have hlenU : (encodeUnary N sd.k).length = N := length_encodeUnary h.hk
  have hlt : m * N + r < sd.ant.length := h.hant.len ▸ idx_lt_mul (hm.trans h.hk) hr
  rw [setSeqAntBit_def, LineSeqData.encode_def, LineSeqData.encode_def, LineSeqData.setAnt]
  dsimp only [N] at hlenU hlt ⊢
  rw [set_append_left_mid _ _ (by rw [List.length_append, hlenU]; omega),
    set_append_right_mid _ _ (by omega), hlenU, Nat.add_sub_cancel_left]

private lemma setSeqConBit_encode {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (m r : ℕ) :
    setSeqConBit (encodeFormula φ) sd.encode m r = (sd.setCon m r).encode := by
  let N := numCanon (encodeFormula φ)
  have hlenL : (encodeUnary N sd.k ++ sd.ant).length = N + (N + 1) * N := by
    rw [List.length_append, length_encodeUnary h.hk, h.hant.len]
  rw [setSeqConBit_def, LineSeqData.encode_def, LineSeqData.encode_def, LineSeqData.setCon]
  dsimp only [N] at hlenL ⊢
  rw [set_append_right_mid _ _ (by omega), hlenL, Nat.add_sub_cancel_left]

private lemma set_encodeUnary_succ {N k : ℕ} (hk : k < N) :
    (encodeUnary N k).set k true = encodeUnary N (k + 1) := by
  rw [encodeUnary_def, encodeUnary_def, set_append_right_mid _ _ (by simp), List.length_replicate,
    Nat.sub_self, show N - k = (N - (k + 1)) + 1 by omega, List.replicate_succ, List.set_cons_zero,
    ← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']

private lemma extendSeqBoxDB_encode {φ : Formula ℕ}
    {sd : LineSeqData (numCanon (encodeFormula φ))} (h : sd.WF)
    (hk : sd.k < numCanon (encodeFormula φ)) {rBox : ℕ}
    (hrBox : rBox < numCanon (encodeFormula φ)) :
    extendSeqBoxDB (encodeFormula φ) sd.encode sd.k rBox =
      (sd.extendBoxDBData rBox (boxSubRank (encodeFormula φ) rBox)).encode := by
  let N := numCanon (encodeFormula φ)
  have hlenU : (encodeUnary N sd.k).length = N := length_encodeUnary h.hk
  have hlenU1 : (encodeUnary N (sd.k + 1)).length = N := length_encodeUnary (by omega)
  have hltA : (sd.k + 1) * N + rBox < sd.ant.length :=
    h.hant.len ▸ idx_lt_mul (m := sd.k + 1) (by omega) hrBox
  have hlenL : (encodeUnary N (sd.k + 1) ++ sd.ant.set ((sd.k + 1) * N + rBox) true).length =
      N + (N + 1) * N := by rw [List.length_append, hlenU1, List.length_set, h.hant.len]
  rw [extendSeqBoxDB_def, LineSeqData.encode_def, LineSeqData.encode_def,
    LineSeqData.extendBoxDBData]
  dsimp only [N] at hlenU hlenU1 hltA hlenL ⊢
  have h1 : (encodeUnary (numCanon (encodeFormula φ)) sd.k ++ sd.ant ++ sd.con).set sd.k true =
      encodeUnary (numCanon (encodeFormula φ)) (sd.k + 1) ++ sd.ant ++ sd.con := by
    rw [set_append_left_mid _ _ (by rw [List.length_append, hlenU]; omega),
      set_append_left_mid _ _ (by omega), set_encodeUnary_succ hk]
  have h2 : (encodeUnary (numCanon (encodeFormula φ)) (sd.k + 1) ++ sd.ant ++ sd.con).set
      (numCanon (encodeFormula φ) + ((sd.k + 1) * numCanon (encodeFormula φ) + rBox)) true =
      encodeUnary (numCanon (encodeFormula φ)) (sd.k + 1) ++
        sd.ant.set ((sd.k + 1) * numCanon (encodeFormula φ) + rBox) true ++ sd.con := by
    rw [set_append_left_mid _ _ (by rw [List.length_append, hlenU1]; omega),
      set_append_right_mid (encodeUnary (numCanon (encodeFormula φ)) (sd.k + 1)) sd.ant
        (by rw [hlenU1]; omega),
      hlenU1, Nat.add_sub_cancel_left]
  rw [h1, h2, set_append_right_mid _ sd.con (by rw [hlenL]; omega), hlenL,
    Nat.add_sub_cancel_left]

theorem isInitialAt_iff {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (pre post : List Bool) :
    isInitialAt (encodeFormula φ) (pre ++ sd.encode ++ post) pre.length = true ↔
      (sd.toSequent φ h).IsInitial := by
  have hN := numCanon_encodeFormula_pos φ
  rw [isInitialAt_def, seqK_encode h pre post, List.any_eq_true, TreeSequent.isInitial_iff]
  refine ⟨fun ⟨idx, hidx, hcond⟩ ↦ ?_, fun hInit ↦ ?_⟩
  · rw [List.mem_range] at hidx
    have hm : idx / numCanon (encodeFormula φ) ≤ sd.k := by
      have := Nat.div_lt_of_lt_mul (show idx < numCanon (encodeFormula φ) * (sd.k + 1) by
        rw [Nat.mul_comm]; exact hidx); omega
    have hr : idx % numCanon (encodeFormula φ) < numCanon (encodeFormula φ) := Nat.mod_lt idx hN
    dsimp only at hcond
    rw [seqAntBit_encode h pre post hm hr, seqConBit_encode h pre post hm hr] at hcond
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond
    rcases hcond with ⟨⟨hvb | hbx, ha⟩, hc⟩ | ⟨hb, ha⟩
    · obtain ⟨p, hp⟩ := (isVarRank_encodeFormula_iff hr).mp hvb
      exact Or.inl ⟨_, p, hp ▸ (sd.mem_ant_formAt_iff h hm hr).mpr ha,
        hp ▸ (sd.mem_con_formAt_iff h hm hr).mpr hc⟩
    · obtain ⟨ψ, hψ⟩ := (isBoxRank_encodeFormula_iff hr).mp hbx
      exact Or.inr (Or.inl ⟨_, ψ, hψ ▸ (sd.mem_ant_formAt_iff h hm hr).mpr ha,
        hψ ▸ (sd.mem_con_formAt_iff h hm hr).mpr hc⟩)
    · exact Or.inr (Or.inr ⟨_, (isBotRank_encodeFormula_iff hr).mp hb ▸
        (sd.mem_ant_formAt_iff h hm hr).mpr ha⟩)
  · rcases hInit with ⟨m, p, ha, hc⟩ | ⟨m, ψ, ha, hc⟩ | ⟨m, hbot⟩
    · obtain ⟨hm, r, hr, hform, hga⟩ := (sd.mem_ant_toSequent_iff h).mp ha
      refine ⟨m * numCanon (encodeFormula φ) + r, List.mem_range.mpr (idx_lt_mul hm hr), ?_⟩
      dsimp only; rw [grid_div hr, grid_mod hr, seqAntBit_encode h pre post hm hr,
        seqConBit_encode h pre post hm hr, (isVarRank_encodeFormula_iff hr).mpr ⟨p, hform⟩, hga,
        (sd.mem_con_formAt_iff h hm hr).mp (hform.symm ▸ hc)]; rfl
    · obtain ⟨hm, r, hr, hform, hga⟩ := (sd.mem_ant_toSequent_iff h).mp ha
      refine ⟨m * numCanon (encodeFormula φ) + r, List.mem_range.mpr (idx_lt_mul hm hr), ?_⟩
      dsimp only; rw [grid_div hr, grid_mod hr, seqAntBit_encode h pre post hm hr,
        seqConBit_encode h pre post hm hr, (isBoxRank_encodeFormula_iff hr).mpr ⟨ψ, hform⟩, hga,
        (sd.mem_con_formAt_iff h hm hr).mp (hform.symm ▸ hc)]; simp
    · obtain ⟨hm, r, hr, hform, hga⟩ := (sd.mem_ant_toSequent_iff h).mp hbot
      refine ⟨m * numCanon (encodeFormula φ) + r, List.mem_range.mpr (idx_lt_mul hm hr), ?_⟩
      dsimp only; rw [grid_div hr, grid_mod hr, seqAntBit_encode h pre post hm hr,
        (isBotRank_encodeFormula_iff hr).mpr hform, hga]; simp

theorem impLCandPred_decode {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (pre post : List Bool) {idx : ℕ}
    (hidx : idx < (sd.k + 1) * numCanon (encodeFormula φ))
    (hpred : impLCandPred (encodeFormula φ) (pre ++ sd.encode ++ post) pre.length idx = true) :
    let N := numCanon (encodeFormula φ); let m := idx / N; let r := idx % N
    m ≤ sd.k ∧ r < N ∧ ∃ ψ₁ ψ₂, formAt φ r = ψ₁.imp ψ₂ ∧
      (m, ψ₁.imp ψ₂) ∈ (sd.toSequent φ h).ant ∧
      (m, ψ₂) ∉ (sd.toSequent φ h).ant ∧ (m, ψ₁) ∉ (sd.toSequent φ h).con := by
  have hN := numCanon_encodeFormula_pos φ
  have hm : idx / numCanon (encodeFormula φ) ≤ sd.k := by
    have := Nat.div_lt_of_lt_mul (show idx < numCanon (encodeFormula φ) * (sd.k + 1) by
      rw [Nat.mul_comm]; exact hidx); omega
  have hr : idx % numCanon (encodeFormula φ) < numCanon (encodeFormula φ) := Nat.mod_lt idx hN
  rw [impLCandPred_def] at hpred
  dsimp only at hpred
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
  obtain ⟨ψ₁, ψ₂, himp⟩ := (isImpRank_encodeFormula_iff hr).mp hpred.1.1.1
  obtain ⟨hl_lt, hl_f, hr_lt, hr_f⟩ := impSubRanks_spec hr himp
  rw [seqAntBit_encode h pre post hm hr, seqAntBit_encode h pre post hm hr_lt,
    seqConBit_encode h pre post hm hl_lt] at hpred
  refine ⟨hm, hr, ψ₁, ψ₂, himp, himp ▸ (sd.mem_ant_formAt_iff h hm hr).mpr hpred.1.1.2,
    fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [← hr_f, sd.mem_ant_formAt_iff h hm hr_lt, hpred.1.2] at hc; cases hc
  · rw [← hl_f, sd.mem_con_formAt_iff h hm hl_lt, hpred.2] at hc; cases hc

theorem firstImpL_lt_iff {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (pre post : List Bool) :
    firstImpL (encodeFormula φ) (pre ++ sd.encode ++ post) pre.length <
        (sd.k + 1) * numCanon (encodeFormula φ) ↔
      (sd.toSequent φ h).impLCandidates.Nonempty := by
  rw [firstImpL_def, seqK_encode h pre post, findFirst_lt_iff]
  refine ⟨fun ⟨idx, hidx, hpred⟩ ↦ ?_, fun ⟨⟨m, ψ₁, ψ₂⟩, hcand⟩ ↦ ?_⟩
  · obtain ⟨_, _, ψ₁, ψ₂, _, hmem, hnotR, hnotL⟩ := impLCandPred_decode h pre post hidx hpred
    exact ⟨(_, ψ₁, ψ₂), TreeSequent.mem_impLCandidates_iff.mpr ⟨hmem, hnotR, hnotL⟩⟩
  · obtain ⟨hmem, hψ₂, hψ₁⟩ := TreeSequent.mem_impLCandidates_iff.mp hcand
    obtain ⟨hm, r, hr, himp, hga⟩ := (sd.mem_ant_toSequent_iff h).mp hmem
    obtain ⟨hl_lt, hl_f, hr_lt, hr_f⟩ := impSubRanks_spec hr himp
    refine ⟨m * numCanon (encodeFormula φ) + r, idx_lt_mul hm hr, ?_⟩
    have hfR : sd.getAnt m (impRightRank (encodeFormula φ) r) = false := Bool.eq_false_iff.mpr
      fun ht ↦ hψ₂ (hr_f ▸ (sd.mem_ant_formAt_iff h hm hr_lt).mpr ht)
    have hfL : sd.getCon m (impLeftRank (encodeFormula φ) r) = false := Bool.eq_false_iff.mpr
      fun ht ↦ hψ₁ (hl_f ▸ (sd.mem_con_formAt_iff h hm hl_lt).mpr ht)
    rw [impLCandPred_def]; dsimp only
    rw [grid_div hr, grid_mod hr, seqAntBit_encode h pre post hm hr,
      seqAntBit_encode h pre post hm hr_lt, seqConBit_encode h pre post hm hl_lt,
      (isImpRank_encodeFormula_iff hr).mpr ⟨ψ₁, ψ₂, himp⟩, hga, hfR, hfL]; rfl

theorem impRCandPred_decode {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (pre post : List Bool) {idx : ℕ}
    (hidx : idx < (sd.k + 1) * numCanon (encodeFormula φ))
    (hpred : impRCandPred (encodeFormula φ) (pre ++ sd.encode ++ post) pre.length idx = true) :
    let N := numCanon (encodeFormula φ); let m := idx / N; let r := idx % N
    m ≤ sd.k ∧ r < N ∧ ∃ ψ₁ ψ₂, formAt φ r = ψ₁.imp ψ₂ ∧
      (m, ψ₁.imp ψ₂) ∈ (sd.toSequent φ h).con ∧
      ((m, ψ₁) ∉ (sd.toSequent φ h).ant ∨ (m, ψ₂) ∉ (sd.toSequent φ h).con) := by
  have hN := numCanon_encodeFormula_pos φ
  have hm : idx / numCanon (encodeFormula φ) ≤ sd.k := by
    have := Nat.div_lt_of_lt_mul (show idx < numCanon (encodeFormula φ) * (sd.k + 1) by
      rw [Nat.mul_comm]; exact hidx); omega
  have hr : idx % numCanon (encodeFormula φ) < numCanon (encodeFormula φ) := Nat.mod_lt idx hN
  rw [impRCandPred_def] at hpred
  dsimp only at hpred
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hpred
  obtain ⟨ψ₁, ψ₂, himp⟩ := (isImpRank_encodeFormula_iff hr).mp hpred.1.1
  obtain ⟨hl_lt, hl_f, hr_lt, hr_f⟩ := impSubRanks_spec hr himp
  rw [seqConBit_encode h pre post hm hr, seqAntBit_encode h pre post hm hl_lt,
    seqConBit_encode h pre post hm hr_lt] at hpred
  refine ⟨hm, hr, ψ₁, ψ₂, himp, himp ▸ (sd.mem_con_formAt_iff h hm hr).mpr hpred.1.2, ?_⟩
  rcases hpred.2 with h1 | h2
  · exact Or.inl fun hc ↦ by rw [← hl_f, sd.mem_ant_formAt_iff h hm hl_lt, h1] at hc; cases hc
  · exact Or.inr fun hc ↦ by rw [← hr_f, sd.mem_con_formAt_iff h hm hr_lt, h2] at hc; cases hc

theorem firstImpR_lt_iff {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (pre post : List Bool) :
    firstImpR (encodeFormula φ) (pre ++ sd.encode ++ post) pre.length <
        (sd.k + 1) * numCanon (encodeFormula φ) ↔
      (sd.toSequent φ h).impRCandidates.Nonempty := by
  rw [firstImpR_def, seqK_encode h pre post, findFirst_lt_iff]
  refine ⟨fun ⟨idx, hidx, hpred⟩ ↦ ?_, fun ⟨⟨m, ψ₁, ψ₂⟩, hcand⟩ ↦ ?_⟩
  · obtain ⟨_, _, ψ₁, ψ₂, _, hmem, hcond⟩ := impRCandPred_decode h pre post hidx hpred
    exact ⟨(_, ψ₁, ψ₂), TreeSequent.mem_impRCandidates_iff.mpr ⟨hmem, hcond⟩⟩
  · obtain ⟨hmem, hcond⟩ := TreeSequent.mem_impRCandidates_iff.mp hcand
    obtain ⟨hm, r, hr, himp, hgc⟩ := (sd.mem_con_toSequent_iff h).mp hmem
    obtain ⟨hl_lt, hl_f, hr_lt, hr_f⟩ := impSubRanks_spec hr himp
    refine ⟨m * numCanon (encodeFormula φ) + r, idx_lt_mul hm hr, ?_⟩
    rw [impRCandPred_def]; dsimp only
    rw [grid_div hr, grid_mod hr, seqConBit_encode h pre post hm hr,
      seqAntBit_encode h pre post hm hl_lt, seqConBit_encode h pre post hm hr_lt,
      (isImpRank_encodeFormula_iff hr).mpr ⟨ψ₁, ψ₂, himp⟩, hgc]
    simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
    exact hcond.imp (fun h1 ↦ Bool.eq_false_iff.mpr fun ht ↦
        h1 (hl_f ▸ (sd.mem_ant_formAt_iff h hm hl_lt).mpr ht))
      (fun h2 ↦ Bool.eq_false_iff.mpr fun ht ↦
        h2 (hr_f ▸ (sd.mem_con_formAt_iff h hm hr_lt).mpr ht))

theorem box4LCandPred_decode {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (pre post : List Bool) {idx : ℕ}
    (hidx : idx < sd.k * numCanon (encodeFormula φ))
    (hpred : box4LCandPred (encodeFormula φ) (pre ++ sd.encode ++ post) pre.length idx = true) :
    let N := numCanon (encodeFormula φ); let m := idx / N; let r := idx % N
    m < sd.k ∧ r < N ∧ ∃ ψ, formAt φ r = ψ.box ∧
      (m, ψ.box) ∈ (sd.toSequent φ h).ant ∧ (m, m + 1) ∈ (sd.toSequent φ h).rel ∧
      ((m + 1, ψ.box) ∉ (sd.toSequent φ h).ant ∨ (m + 1, ψ) ∉ (sd.toSequent φ h).ant) := by
  have hN := numCanon_encodeFormula_pos φ
  have hm : idx / numCanon (encodeFormula φ) < sd.k :=
    Nat.div_lt_of_lt_mul (show idx < numCanon (encodeFormula φ) * sd.k by
      rw [Nat.mul_comm]; exact hidx)
  have hr : idx % numCanon (encodeFormula φ) < numCanon (encodeFormula φ) := Nat.mod_lt idx hN
  rw [box4LCandPred_def] at hpred
  dsimp only at hpred
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hpred
  obtain ⟨ψ, hbox⟩ := (isBoxRank_encodeFormula_iff hr).mp hpred.1.1
  obtain ⟨hs_lt, hs_f⟩ := boxSubRank_spec hr hbox
  rw [seqAntBit_encode h pre post (by omega) hr, seqAntBit_encode h pre post (by omega) hr,
    seqAntBit_encode h pre post (by omega) hs_lt] at hpred
  refine ⟨hm, hr, ψ, hbox, hbox ▸ (sd.mem_ant_formAt_iff h (by omega) hr).mpr hpred.1.2,
    mem_lineRel_iff.mpr ⟨hm, rfl⟩, ?_⟩
  rcases hpred.2 with h1 | h2
  · exact Or.inl fun hc ↦ by
      rw [← hbox, sd.mem_ant_formAt_iff h (by omega) hr, h1] at hc; cases hc
  · exact Or.inr fun hc ↦ by
      rw [← hs_f, sd.mem_ant_formAt_iff h (by omega) hs_lt, h2] at hc; cases hc

theorem firstBox4L_lt_iff {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (h : sd.WF) (pre post : List Bool) :
    firstBox4L (encodeFormula φ) (pre ++ sd.encode ++ post) pre.length <
        sd.k * numCanon (encodeFormula φ) ↔
      (sd.toSequent φ h).box4LCandidates.Nonempty := by
  rw [firstBox4L_def, seqK_encode h pre post, findFirst_lt_iff]
  refine ⟨fun ⟨idx, hidx, hpred⟩ ↦ ?_, fun ⟨⟨m, y, ψ⟩, hcand⟩ ↦ ?_⟩
  · obtain ⟨_, _, ψ, _, hant, hrel, hcond⟩ := box4LCandPred_decode h pre post hidx hpred
    exact ⟨(_, _ + 1, ψ), TreeSequent.mem_box4LCandidates_iff.mpr ⟨hant, hrel, hcond⟩⟩
  · obtain ⟨hant, hrel, hcond⟩ := TreeSequent.mem_box4LCandidates_iff.mp hcand
    obtain ⟨hm, rfl⟩ := mem_lineRel_iff.mp hrel
    obtain ⟨_, r, hr, hbox, hga⟩ := (sd.mem_ant_toSequent_iff h).mp hant
    obtain ⟨hs_lt, hs_f⟩ := boxSubRank_spec hr hbox
    have hlt : m * numCanon (encodeFormula φ) + r < sd.k * numCanon (encodeFormula φ) := by
      have : (m + 1) * numCanon (encodeFormula φ) ≤ sd.k * numCanon (encodeFormula φ) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_one_mul] at this; omega
    refine ⟨m * numCanon (encodeFormula φ) + r, hlt, ?_⟩
    rw [box4LCandPred_def]; dsimp only
    rw [grid_div hr, grid_mod hr, seqAntBit_encode h pre post (by omega) hr,
      seqAntBit_encode h pre post (by omega) hr, seqAntBit_encode h pre post (by omega) hs_lt,
      (isBoxRank_encodeFormula_iff hr).mpr ⟨ψ, hbox⟩, hga]
    simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
    exact hcond.imp (fun h1 ↦ Bool.eq_false_iff.mpr fun ht ↦
        h1 (hbox ▸ (sd.mem_ant_formAt_iff h (by omega) hr).mpr ht))
      (fun h2 ↦ Bool.eq_false_iff.mpr fun ht ↦
        h2 (hs_f ▸ (sd.mem_ant_formAt_iff h (by omega) hs_lt).mpr ht))

/-! ### 3. Evaluation / Return Stack Configurations and Step Reductions -/

/-- DFS stack-machine state in evaluation mode on `sd` with stack suffix `stk`. -/
@[expose] def evalState {N : ℕ} (sd : LineSeqData N) (stk : List Bool) : List Bool :=
  [false, false] ++ sd.encode ++ stk

lemma evalState_def {N : ℕ} (sd : LineSeqData N) (stk : List Bool) :
    evalState sd stk = [false, false] ++ sd.encode ++ stk := by rfl

/-- DFS stack-machine state in return mode with result `b` on `sd` and stack suffix `stk`. -/
@[expose] def retState {N : ℕ} (b : Bool) (sd : LineSeqData N) (stk : List Bool) : List Bool :=
  [true, b] ++ sd.encode ++ stk

lemma retState_def {N : ℕ} (b : Bool) (sd : LineSeqData N) (stk : List Bool) :
    retState b sd stk = [true, b] ++ sd.encode ++ stk := by rfl

theorem length_evalState {N : ℕ} {sd : LineSeqData N} (h : sd.WF) (stk : List Bool) :
    (evalState sd stk).length = 2 + seqBits N + stk.length := by
  simp [evalState, sd.length_encode h]; omega

theorem length_retState {N : ℕ} (b : Bool) {sd : LineSeqData N} (h : sd.WF)
    (stk : List Bool) : (retState b sd stk).length = 2 + seqBits N + stk.length := by
  simp [retState, sd.length_encode h]; omega

theorem length_mkFrame {N : ℕ} (isOr : Bool) {nextR : ℕ} (hnext : nextR ≤ N)
    {sd : LineSeqData N} (h : sd.WF) :
    (mkFrame N isOr nextR sd.encode).length = frameBits N := by
  simp [mkFrame_def, frameBits_def, length_encodeUnary hnext, sd.length_encode h]; omega

theorem mul_frame_step_le {a c B F : ℕ} (h : a + c ≤ B) (hc : 1 ≤ c) :
    F + (B - (a + c)) * F ≤ (B - a) * F := by
  calc F + (B - (a + c)) * F = (1 + (B - (a + c))) * F := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (B - a) * F := Nat.mul_le_mul_right F (by omega)

theorem ret_frame_access {φ : Formula ℕ}
    {sdCur sdF : LineSeqData (numCanon (encodeFormula φ))}
    (hsdCur : sdCur.WF) (hsdF : sdF.WF) (b isOr : Bool) {nextR : ℕ}
    (hnext : nextR ≤ numCanon (encodeFormula φ)) (stk : List Bool) :
    let w := encodeFormula φ; let N := numCanon w; let S := seqBits N; let F := frameBits N
    let st := retState b sdCur (mkFrame N isOr nextR sdF.encode ++ stk)
    st.drop (2 + S) = mkFrame N isOr nextR sdF.encode ++ stk ∧
      st.drop (2 + S + F) = stk ∧
      st.getD (2 + S) false = isOr ∧
      decodeUnary st (2 + S + 1) N = nextR ∧
      seqSlice w st 2 = sdCur.encode ∧
      seqSlice w st (2 + S + 1 + N) = sdF.encode ∧
      st = ([true, b] ++ sdCur.encode ++ [isOr] ++ encodeUnary N nextR) ++ sdF.encode ++ stk ∧
      ([true, b] ++ sdCur.encode ++ [isOr] ++ encodeUnary N nextR).length = 2 + S + 1 + N := by
  dsimp only
  let w := encodeFormula φ
  let N := numCanon w
  let S := seqBits N
  let F := frameBits N
  let fr := mkFrame N isOr nextR sdF.encode
  have hpre : ([true, b] ++ sdCur.encode).length = 2 + S := by
    rw [List.length_append, sdCur.length_encode hsdCur]; rfl
  have hfr : fr.length = F := length_mkFrame isOr hnext hsdF
  have hpre1 : ([true, b] ++ sdCur.encode ++ [isOr]).length = 2 + S + 1 := by
    rw [List.length_append, hpre]; rfl
  have hpreF : ([true, b] ++ sdCur.encode ++ [isOr] ++ encodeUnary N nextR).length =
      2 + S + 1 + N := by
    rw [List.length_append, hpre1, length_encodeUnary hnext]
  have hsplit : retState b sdCur (fr ++ stk) =
      ([true, b] ++ sdCur.encode ++ [isOr] ++ encodeUnary N nextR) ++ sdF.encode ++ stk := by
    simp [retState, fr, mkFrame_def, List.append_assoc]
  refine ⟨by rw [retState, ← hpre, List.drop_left], ?_, ?_, ?_, ?_, ?_, hsplit, hpreF⟩
  · rw [retState, ← List.append_assoc,
      ← show ([true, b] ++ sdCur.encode ++ fr).length = 2 + S + F by
          rw [List.length_append, hpre, hfr],
      List.drop_left]
  · have h1 : retState b sdCur (fr ++ stk) =
        ([true, b] ++ sdCur.encode) ++ [isOr] ++ (encodeUnary N nextR ++ sdF.encode ++ stk) := by
      simp [retState, fr, mkFrame_def, List.append_assoc]
    rw [h1, ← hpre, show ([true, b] ++ sdCur.encode).length =
      ([true, b] ++ sdCur.encode).length + 0 from (Nat.add_zero _).symm]
    exact getD_append_slice _ [isOr] _ (by simp)
  · have h1 : retState b sdCur (fr ++ stk) =
        ([true, b] ++ sdCur.encode ++ [isOr]) ++ encodeUnary N nextR ++ (sdF.encode ++ stk) := by
      simp [retState, fr, mkFrame_def, List.append_assoc]
    rw [h1, ← hpre1]; exact decodeUnary_encodeUnary hnext _ _
  · exact seqSlice_encode hsdCur [true, b] (fr ++ stk)
  · rw [hsplit, ← hpreF]; exact seqSlice_encode hsdF _ stk

theorem step_ret_halt {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (hsd : sd.WF) (b : Bool) : dfProveStep (φ, retState b sd []) = [true, b] := by
  have hpre : ([true, b] ++ sd.encode).length = 2 + seqBits (numCanon (encodeFormula φ)) := by
    rw [List.length_append, sd.length_encode hsd]; rfl
  have hdrop : (retState b sd []).drop (2 + seqBits (numCanon (encodeFormula φ))) = [] := by
    rw [retState, ← hpre, List.drop_left]
  have hFpos : 0 < frameBits (numCanon (encodeFormula φ)) := by
    rw [frameBits_def]; omega
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (retState b sd []).getD 0 false = true from rfl,
    show (retState b sd []).getD 1 false = b from rfl, hdrop, List.length_nil,
    decide_eq_true hFpos]; rfl

theorem step_ret_and_false {φ : Formula ℕ}
    {sdCur sdF : LineSeqData (numCanon (encodeFormula φ))}
    (hsdCur : sdCur.WF) (hsdF : sdF.WF) (stk : List Bool) :
    dfProveStep (φ, retState false sdCur (mkFrame (numCanon (encodeFormula φ)) false 0 sdF.encode ++
        stk)) =
      false :: retState false sdCur stk := by
  have hacc := ret_frame_access hsdCur hsdF false false (Nat.zero_le _) stk
  have hnotlt : ¬ (mkFrame (numCanon (encodeFormula φ)) false 0 sdF.encode ++ stk).length <
      frameBits (numCanon (encodeFormula φ)) := by
    rw [List.length_append, length_mkFrame false (Nat.zero_le _) hsdF]; omega
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (retState false sdCur _).getD 0 false = true from rfl,
    show (retState false sdCur _).getD 1 false = false from rfl,
    hacc.1, decide_eq_false hnotlt, hacc.2.2.1, hacc.2.2.2.2.1, hacc.2.1]; rfl

theorem step_ret_and_true {φ : Formula ℕ}
    {sdCur sdF : LineSeqData (numCanon (encodeFormula φ))}
    (hsdCur : sdCur.WF) (hsdF : sdF.WF) (stk : List Bool) :
    dfProveStep (φ, retState true sdCur (mkFrame (numCanon (encodeFormula φ)) false 0 sdF.encode ++
        stk)) =
      false :: evalState sdF stk := by
  have hacc := ret_frame_access hsdCur hsdF true false (Nat.zero_le _) stk
  have hnotlt : ¬ (mkFrame (numCanon (encodeFormula φ)) false 0 sdF.encode ++ stk).length <
      frameBits (numCanon (encodeFormula φ)) := by
    rw [List.length_append, length_mkFrame false (Nat.zero_le _) hsdF]; omega
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (retState true sdCur _).getD 0 false = true from rfl,
    show (retState true sdCur _).getD 1 false = true from rfl,
    hacc.1, decide_eq_false hnotlt, hacc.2.2.1, hacc.2.2.2.2.2.1, hacc.2.1]; rfl

theorem step_ret_or_true {φ : Formula ℕ}
    {sdCur sdF : LineSeqData (numCanon (encodeFormula φ))}
    (hsdCur : sdCur.WF) (hsdF : sdF.WF) {nextR : ℕ}
    (hnext : nextR ≤ numCanon (encodeFormula φ)) (stk : List Bool) :
    dfProveStep (φ, retState true sdCur
        (mkFrame (numCanon (encodeFormula φ)) true nextR sdF.encode ++ stk)) =
      false :: retState true sdCur stk := by
  have hacc := ret_frame_access hsdCur hsdF true true hnext stk
  have hnotlt : ¬ (mkFrame (numCanon (encodeFormula φ)) true nextR sdF.encode ++ stk).length <
      frameBits (numCanon (encodeFormula φ)) := by
    rw [List.length_append, length_mkFrame true hnext hsdF]; omega
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (retState true sdCur _).getD 0 false = true from rfl,
    show (retState true sdCur _).getD 1 false = true from rfl,
    hacc.1, decide_eq_false hnotlt, hacc.2.2.1, hacc.2.2.2.2.1, hacc.2.1]; rfl

theorem step_ret_or_false_next {φ : Formula ℕ}
    {sdCur sdF : LineSeqData (numCanon (encodeFormula φ))}
    (hsdCur : sdCur.WF) (hsdF : sdF.WF) (hk : sdF.k < numCanon (encodeFormula φ)) {nextR : ℕ}
    (hnext : nextR ≤ numCanon (encodeFormula φ)) (stk : List Bool)
    (hrlt : nextLeafBox (encodeFormula φ)
      (retState false sdCur (mkFrame (numCanon (encodeFormula φ)) true nextR sdF.encode ++ stk))
      (2 + seqBits (numCanon (encodeFormula φ)) + 1 + numCanon (encodeFormula φ)) nextR <
        numCanon (encodeFormula φ)) :
    let r := nextLeafBox (encodeFormula φ)
      (retState false sdCur (mkFrame (numCanon (encodeFormula φ)) true nextR sdF.encode ++ stk))
      (2 + seqBits (numCanon (encodeFormula φ)) + 1 + numCanon (encodeFormula φ)) nextR
    dfProveStep (φ, retState false sdCur
        (mkFrame (numCanon (encodeFormula φ)) true nextR sdF.encode ++ stk)) =
      false :: evalState (sdF.extendBoxDBData r (boxSubRank (encodeFormula φ) r))
        (mkFrame (numCanon (encodeFormula φ)) true (r + 1) sdF.encode ++ stk) := by
  have hacc := ret_frame_access hsdCur hsdF false true hnext stk
  have hnotlt : ¬ (mkFrame (numCanon (encodeFormula φ)) true nextR sdF.encode ++ stk).length <
      frameBits (numCanon (encodeFormula φ)) := by
    rw [List.length_append, length_mkFrame true hnext hsdF]; omega
  have hkP : seqK (encodeFormula φ) (retState false sdCur
      (mkFrame (numCanon (encodeFormula φ)) true nextR sdF.encode ++ stk))
      (2 + seqBits (numCanon (encodeFormula φ)) + 1 + numCanon (encodeFormula φ)) = sdF.k := by
    rw [hacc.2.2.2.2.2.2.1, ← hacc.2.2.2.2.2.2.2]; exact seqK_encode hsdF _ stk
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (retState false sdCur _).getD 0 false = true from rfl,
    show (retState false sdCur _).getD 1 false = false from rfl,
    hacc.1, decide_eq_false hnotlt, hacc.2.2.1, hacc.2.2.2.1, hacc.2.2.2.2.2.1, hacc.2.1,
    decide_eq_true hrlt, hkP, extendSeqBoxDB_encode hsdF hk hrlt]
  simp [evalState, List.append_assoc]

theorem step_ret_or_false_done {φ : Formula ℕ}
    {sdCur sdF : LineSeqData (numCanon (encodeFormula φ))}
    (hsdCur : sdCur.WF) (hsdF : sdF.WF) {nextR : ℕ}
    (hnext : nextR ≤ numCanon (encodeFormula φ)) (stk : List Bool)
    (hrnlt : ¬ nextLeafBox (encodeFormula φ)
      (retState false sdCur (mkFrame (numCanon (encodeFormula φ)) true nextR sdF.encode ++ stk))
      (2 + seqBits (numCanon (encodeFormula φ)) + 1 + numCanon (encodeFormula φ)) nextR <
        numCanon (encodeFormula φ)) :
    dfProveStep (φ, retState false sdCur
        (mkFrame (numCanon (encodeFormula φ)) true nextR sdF.encode ++ stk)) =
      false :: retState false sdCur stk := by
  have hacc := ret_frame_access hsdCur hsdF false true hnext stk
  have hnotlt : ¬ (mkFrame (numCanon (encodeFormula φ)) true nextR sdF.encode ++ stk).length <
      frameBits (numCanon (encodeFormula φ)) := by
    rw [List.length_append, length_mkFrame true hnext hsdF]; omega
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (retState false sdCur _).getD 0 false = true from rfl,
    show (retState false sdCur _).getD 1 false = false from rfl,
    hacc.1, decide_eq_false hnotlt, hacc.2.2.1, hacc.2.2.2.1, hacc.2.2.2.2.1, hacc.2.1,
    decide_eq_false hrnlt]; rfl

theorem eval_access {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (hsd : sd.WF) (stk : List Bool) :
    (evalState sd stk).drop (2 + seqBits (numCanon (encodeFormula φ))) = stk ∧
      seqSlice (encodeFormula φ) (evalState sd stk) 2 = sd.encode ∧
      seqK (encodeFormula φ) (evalState sd stk) 2 = sd.k := by
  have hpre : ([false, false] ++ sd.encode).length = 2 + seqBits (numCanon (encodeFormula φ)) := by
    rw [List.length_append, sd.length_encode hsd]; rfl
  exact ⟨by rw [evalState, ← hpre, List.drop_left],
    seqSlice_encode hsd [false, false] stk, seqK_encode hsd [false, false] stk⟩

theorem step_eval_init {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (hsd : sd.WF) (stk : List Bool)
    (hInit : isInitialAt (encodeFormula φ) (evalState sd stk) 2 = true) :
    dfProveStep (φ, evalState sd stk) = false :: retState true sd stk := by
  obtain ⟨hdrop, hcur, _⟩ := eval_access hsd stk
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (evalState sd stk).getD 0 false = false from rfl, hInit, hcur, hdrop]; rfl

theorem step_eval_impL {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (hsd : sd.WF) (stk : List Bool)
    (hInit : isInitialAt (encodeFormula φ) (evalState sd stk) 2 = false)
    (hiL : firstImpL (encodeFormula φ) (evalState sd stk) 2 <
      (sd.k + 1) * numCanon (encodeFormula φ))
    {m r : ℕ} (hm_eq : firstImpL (encodeFormula φ) (evalState sd stk) 2 /
      numCanon (encodeFormula φ) = m)
    (hr_eq : firstImpL (encodeFormula φ) (evalState sd stk) 2 % numCanon (encodeFormula φ) = r)
    (hm : m ≤ sd.k) (hrR : impRightRank (encodeFormula φ) r < numCanon (encodeFormula φ)) :
    dfProveStep (φ, evalState sd stk) =
      false :: evalState (sd.setAnt m (impRightRank (encodeFormula φ) r))
        (mkFrame (numCanon (encodeFormula φ)) false 0
          (sd.setCon m (impLeftRank (encodeFormula φ) r)).encode ++ stk) := by
  obtain ⟨hdrop, hcur, hk0⟩ := eval_access hsd stk
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (evalState sd stk).getD 0 false = false from rfl, hInit, hk0, decide_eq_true hiL,
    hm_eq, hr_eq, hcur, hdrop, setSeqAntBit_encode hsd hm hrR, setSeqConBit_encode hsd m _]
  simp [evalState, List.append_assoc]

theorem step_eval_impR {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (hsd : sd.WF) (stk : List Bool)
    (hInit : isInitialAt (encodeFormula φ) (evalState sd stk) 2 = false)
    (hiL : ¬ firstImpL (encodeFormula φ) (evalState sd stk) 2 <
      (sd.k + 1) * numCanon (encodeFormula φ))
    (hiR : firstImpR (encodeFormula φ) (evalState sd stk) 2 <
      (sd.k + 1) * numCanon (encodeFormula φ))
    {m r : ℕ} (hm_eq : firstImpR (encodeFormula φ) (evalState sd stk) 2 /
      numCanon (encodeFormula φ) = m)
    (hr_eq : firstImpR (encodeFormula φ) (evalState sd stk) 2 % numCanon (encodeFormula φ) = r)
    (hm : m ≤ sd.k) (hrL : impLeftRank (encodeFormula φ) r < numCanon (encodeFormula φ)) :
    dfProveStep (φ, evalState sd stk) =
      false :: evalState ((sd.setAnt m (impLeftRank (encodeFormula φ) r)).setCon m
        (impRightRank (encodeFormula φ) r)) stk := by
  obtain ⟨hdrop, hcur, hk0⟩ := eval_access hsd stk
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (evalState sd stk).getD 0 false = false from rfl, hInit, hk0, decide_eq_false hiL,
    decide_eq_true hiR, hm_eq, hr_eq, hcur, hdrop, setSeqAntBit_encode hsd hm hrL,
    setSeqConBit_encode (hsd.setAnt hm hrL) m _]; rfl

theorem step_eval_box4L {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (hsd : sd.WF) (stk : List Bool)
    (hInit : isInitialAt (encodeFormula φ) (evalState sd stk) 2 = false)
    (hiL : ¬ firstImpL (encodeFormula φ) (evalState sd stk) 2 <
      (sd.k + 1) * numCanon (encodeFormula φ))
    (hiR : ¬ firstImpR (encodeFormula φ) (evalState sd stk) 2 <
      (sd.k + 1) * numCanon (encodeFormula φ))
    (hiB : firstBox4L (encodeFormula φ) (evalState sd stk) 2 < sd.k * numCanon (encodeFormula φ))
    {m r : ℕ} (hm_eq : firstBox4L (encodeFormula φ) (evalState sd stk) 2 /
      numCanon (encodeFormula φ) = m)
    (hr_eq : firstBox4L (encodeFormula φ) (evalState sd stk) 2 % numCanon (encodeFormula φ) = r)
    (hm : m < sd.k) (hr : r < numCanon (encodeFormula φ))
    (hs : boxSubRank (encodeFormula φ) r < numCanon (encodeFormula φ)) :
    dfProveStep (φ, evalState sd stk) =
      false :: evalState ((sd.setAnt (m + 1) r).setAnt (m + 1) (boxSubRank (encodeFormula φ) r))
        stk := by
  obtain ⟨hdrop, hcur, hk0⟩ := eval_access hsd stk
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (evalState sd stk).getD 0 false = false from rfl, hInit, hk0, decide_eq_false hiL,
    decide_eq_false hiR, decide_eq_true hiB, hm_eq, hr_eq, hcur, hdrop,
    setSeqAntBit_encode hsd (by omega) hr, setSeqAntBit_encode (hsd.setAnt (by omega) hr)
      (by change m + 1 ≤ sd.k; omega) hs]; rfl

theorem step_eval_boxDB {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (hsd : sd.WF) (hk : sd.k < numCanon (encodeFormula φ)) (stk : List Bool)
    (hInit : isInitialAt (encodeFormula φ) (evalState sd stk) 2 = false)
    (hiL : ¬ firstImpL (encodeFormula φ) (evalState sd stk) 2 <
      (sd.k + 1) * numCanon (encodeFormula φ))
    (hiR : ¬ firstImpR (encodeFormula φ) (evalState sd stk) 2 <
      (sd.k + 1) * numCanon (encodeFormula φ))
    (hiB : ¬ firstBox4L (encodeFormula φ) (evalState sd stk) 2 < sd.k * numCanon (encodeFormula φ))
    (hr0 : nextLeafBox (encodeFormula φ) (evalState sd stk) 2 0 < numCanon (encodeFormula φ)) :
    let r0 := nextLeafBox (encodeFormula φ) (evalState sd stk) 2 0
    dfProveStep (φ, evalState sd stk) =
      false :: evalState (sd.extendBoxDBData r0 (boxSubRank (encodeFormula φ) r0))
        (mkFrame (numCanon (encodeFormula φ)) true (r0 + 1) sd.encode ++ stk) := by
  obtain ⟨hdrop, hcur, hk0⟩ := eval_access hsd stk
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (evalState sd stk).getD 0 false = false from rfl, hInit, hk0, decide_eq_false hiL,
    decide_eq_false hiR, decide_eq_false hiB, decide_eq_true hr0, hcur, hdrop,
    extendSeqBoxDB_encode hsd hk hr0]
  simp [evalState, List.append_assoc]

theorem step_eval_stable {φ : Formula ℕ} {sd : LineSeqData (numCanon (encodeFormula φ))}
    (hsd : sd.WF) (stk : List Bool)
    (hInit : isInitialAt (encodeFormula φ) (evalState sd stk) 2 = false)
    (hiL : ¬ firstImpL (encodeFormula φ) (evalState sd stk) 2 <
      (sd.k + 1) * numCanon (encodeFormula φ))
    (hiR : ¬ firstImpR (encodeFormula φ) (evalState sd stk) 2 <
      (sd.k + 1) * numCanon (encodeFormula φ))
    (hiB : ¬ firstBox4L (encodeFormula φ) (evalState sd stk) 2 < sd.k * numCanon (encodeFormula φ))
    (hr0 : ¬ nextLeafBox (encodeFormula φ) (evalState sd stk) 2 0 < numCanon (encodeFormula φ)) :
    dfProveStep (φ, evalState sd stk) = false :: retState false sd stk := by
  obtain ⟨hdrop, hcur, hk0⟩ := eval_access hsd stk
  rw [dfProveStep_def, dfProveStepRaw_def]; dsimp only
  rw [show (evalState sd stk).getD 0 false = false from rfl, hInit, hk0, decide_eq_false hiL,
    decide_eq_false hiR, decide_eq_false hiB, decide_eq_false hr0, hcur, hdrop]; rfl

end Papers.arxiv_2606_03484
