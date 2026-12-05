module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro G. Buda, Giuseppe Primiero,
   Leonardo Ceragioli, Melissa Antonelli, "Counting Worlds Branching Time Semantics for post-hoc
   Bias Mitigation in generative AI", arXiv:2604.19431, https://arxiv.org/abs/2604.19431.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.BTL.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Counting-Worlds Tree Models of `CTLF`

This module formalizes Definition 2 (`def:AltPrL`, `main.tex:186-239`) and Definition 6
(`main.tex:296-305`) of `arXiv:2604.19431`: the finite `l`-ary branching-time tree of worlds
`W` of depth `n`, its root and leaf layers `W¹` and `Wⁿ`, the backward childhood relation
`R_e`, the forward parenthood relation `R_f`, the reachable world sets `R_e^w` and `R_f^w`,
and the `CTLF` model structure (with a direct bridge to `Cslib.Logic.Modal.BTL.Model`).

## Main definitions

* `Papers.arxiv_2604_19431.World`: a world `w_{i.j}` at step `1 ≤ i ≤ n` and index
  `1 ≤ j ≤ l^i`.
* `Papers.arxiv_2604_19431.levelWorlds`, `rootWorlds`, `leafWorlds`: the layers `W^i`,
  `W¹`, and `Wⁿ`.
* `Papers.arxiv_2604_19431.rf` and `re`: the forward (`R_f`) and backward (`R_e`)
  accessibility relations.
* `Papers.arxiv_2604_19431.reSet` and `rfSet`: reachable world sets `R_e^w` and `R_f^w`.
* `Papers.arxiv_2604_19431.Model`: a `CTLF` model `(W, W¹, Wⁿ, R_e, R_f, 𝒱)`.
* `Papers.arxiv_2604_19431.Model.toBTLModel`: embedding into `Cslib.Logic.Modal.BTL.Model`.

## Main results

* `parentIndex_eq_ceil`: the parent index formula matches `⌈j / l⌉` (`main.tex:211`).
* `rf_refl`, `rf_antisymm`, `rf_trans`, `re_refl`, `re_antisymm`, `re_trans`, and
  `rf_eq_reflTransGen`, `re_eq_reflTransGen`: order and transitive-closure laws.
* `existsUnique_directParent` and `ncard_directChildren`: unique parent and `l` direct
  children.
* `ncard_reSet` and `ncard_rfSet_leaves`: `|R_e^{w_{i.j}}| = i` and `l^{n - i}` reachable
  leaves (`main.tex:227`).
-/

public section

namespace Papers.arxiv_2604_19431

/-- A world `w_{i.j}` in a counting-worlds branching-time tree with `l` outcomes per event and
series length `n` (`main.tex:191`): `1 ≤ step ≤ n` and `1 ≤ index ≤ l ^ step`. -/
@[ext]
structure World (l n : ℕ) where
  /-- The 1-based time step `i ∈ {1, ..., n}`. -/
  step : ℕ
  /-- The 1-based secondary index `j ∈ {1, ..., l^i}`. -/
  index : ℕ
  /-- Time step is at least `1`. -/
  step_pos : 1 ≤ step
  /-- Time step is at most `n`. -/
  step_le : step ≤ n
  /-- Secondary index is at least `1`. -/
  index_pos : 1 ≤ index
  /-- Secondary index is at most `l ^ step`. -/
  index_le : index ≤ l ^ step
  deriving DecidableEq

namespace World

/-- Any inhabited `World l n` forces `0 < l`. -/
theorem outcomes_pos {l n : ℕ} (w : World l n) : 0 < l := by
  by_contra hl
  have hl0 : l = 0 := by omega
  have hpow : l ^ w.step = 0 := by
    calc
      l ^ w.step = 0 ^ w.step := congrArg (· ^ w.step) hl0
      _ = 0 := zero_pow (by have := w.step_pos; omega)
  have h1 := w.index_pos
  have h2 := w.index_le
  omega

/-- Any inhabited `World l n` forces `0 < n`. -/
theorem length_pos {l n : ℕ} (w : World l n) : 0 < n := by
  have h1 := w.step_pos
  have h2 := w.step_le
  omega

/-- Equivalence between `World l n` and the 0-indexed sigma type
`(i : Fin n) × Fin (l ^ (i.1 + 1))`. -/
def equivSigma (l n : ℕ) : World l n ≃ (i : Fin n) × Fin (l ^ (i.1 + 1)) where
  toFun w :=
    ⟨⟨w.step - 1, by have h1 := w.step_pos; have h2 := w.step_le; omega⟩,
     ⟨w.index - 1, by
       have h1 := w.step_pos
       have h2 := w.index_pos
       have h3 := w.index_le
       rw [Nat.sub_add_cancel h1]
       omega⟩⟩
  invFun p :=
    ⟨p.1.1 + 1, p.2.1 + 1, Nat.succ_le_succ (Nat.zero_le _), p.1.2,
      Nat.succ_le_succ (Nat.zero_le _), p.2.2⟩
  left_inv w := by
    ext
    · have h1 := w.step_pos; dsimp; omega
    · have h2 := w.index_pos; dsimp; omega
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rfl

instance (l n : ℕ) : Fintype (World l n) :=
  Fintype.ofEquiv _ (equivSigma l n).symm

/-- Total number of worlds in the `l`-ary tree of depth `n`: `∑_{i=1}^n l^i`. -/
theorem card_eq_sum (l n : ℕ) :
    Fintype.card (World l n) = ∑ i : Fin n, l ^ (i.1 + 1) := by
  rw [Fintype.card_congr (equivSigma l n), Fintype.card_sigma]
  simp only [Fintype.card_fin]

end World

/-- The set `W^i` of worlds at step `i` (`main.tex:243`, with cardinality `l^i`). -/
def levelWorlds (l n i : ℕ) : Set (World l n) :=
  {w | w.step = i}

/-- The set `W¹` of root worlds (`main.tex:199`). -/
def rootWorlds (l n : ℕ) : Set (World l n) :=
  levelWorlds l n 1

/-- The set `Wⁿ` of leaf worlds (`main.tex:202`). -/
def leafWorlds (l n : ℕ) : Set (World l n) :=
  levelWorlds l n n

/-- `leafWorlds l n` is the `n`-th level `levelWorlds l n n`. -/
theorem leafWorlds_eq_levelWorlds (l n : ℕ) : leafWorlds l n = levelWorlds l n n := by rfl

@[simp]
theorem mem_levelWorlds_iff {l n i : ℕ} {w : World l n} :
    w ∈ levelWorlds l n i ↔ w.step = i := by exact Iff.rfl

@[simp]
theorem mem_rootWorlds_iff {l n : ℕ} {w : World l n} :
    w ∈ rootWorlds l n ↔ w.step = 1 := by exact Iff.rfl

@[simp]
theorem mem_leafWorlds_iff {l n : ℕ} {w : World l n} :
    w ∈ leafWorlds l n ↔ w.step = n := by exact Iff.rfl

/-- Equivalence between `levelWorlds l n i` and `Fin (l ^ i)` when `1 ≤ i ≤ n`. -/
def levelWorldsEquiv {l n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    levelWorlds l n i ≃ Fin (l ^ i) where
  toFun w := ⟨w.val.index - 1, by
    have h1 := w.val.index_pos
    have h2 := w.val.index_le
    have hw : w.val.step = i := w.property
    rw [hw] at h2
    omega⟩
  invFun j := ⟨⟨i, j.1 + 1, hi1, hin, Nat.succ_le_succ (Nat.zero_le _), j.2⟩, rfl⟩
  left_inv w := by
    apply Subtype.ext
    ext
    · exact w.property.symm
    · have h1 := w.val.index_pos; dsimp; omega
  right_inv j := by
    rcases j with ⟨j, hj⟩
    rfl

/-- Forward map of `levelWorldsEquiv` gives `index - 1`. -/
theorem levelWorldsEquiv_apply_val {l n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (w : levelWorlds l n i) :
    (levelWorldsEquiv hi1 hin w).val = w.val.index - 1 := by rfl

/-- Inverse map of `levelWorldsEquiv` gives world index `j + 1`. -/
theorem levelWorldsEquiv_symm_apply_index {l n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (j : Fin (l ^ i)) :
    ((levelWorldsEquiv hi1 hin).symm j).val.index = j.1 + 1 := by rfl

/-- Cardinality of layer `W^i`: `|W^i| = l^i` for `1 ≤ i ≤ n`. -/
theorem ncard_levelWorlds {l n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (levelWorlds l n i).ncard = l ^ i := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (levelWorldsEquiv (l := l) hi1 hin), Nat.card_fin]

/-- Cardinality of the root layer `W¹`: `|W¹| = l` for `1 ≤ n` (`main.tex:199`). -/
theorem ncard_rootWorlds {l n : ℕ} (hn : 1 ≤ n) :
    (rootWorlds l n).ncard = l := by
  simpa only [rootWorlds, pow_one] using ncard_levelWorlds (l := l) le_rfl hn

/-- Cardinality of the leaf layer `Wⁿ`: `|Wⁿ| = l^n` for `1 ≤ n` (`main.tex:202`). -/
theorem ncard_leafWorlds {l n : ℕ} (hn : 1 ≤ n) :
    (leafWorlds l n).ncard = l ^ n :=
  ncard_levelWorlds (l := l) hn le_rfl

/-- Secondary index of the direct parent of `w_{i.j}` (`main.tex:211`): `(j - 1) / l + 1`. -/
def parentIndex (l j : ℕ) : ℕ :=
  (j - 1) / l + 1

/-- Secondary index of the `r`-th direct child of `w_{i.j}` (`main.tex:225`):
`(j - 1) * l + (r + 1)`. -/
def childIndex (l j : ℕ) (r : Fin l) : ℕ :=
  (j - 1) * l + (r.1 + 1)

/-- Formula for `parentIndex l j`. -/
theorem parentIndex_eq (l j : ℕ) : parentIndex l j = (j - 1) / l + 1 := by rfl

/-- Formula for `childIndex l j r`. -/
theorem childIndex_eq (l j : ℕ) (r : Fin l) :
    childIndex l j r = (j - 1) * l + (r.1 + 1) := by rfl

/-- The parent index formula `(j - 1) / l + 1` equals `⌈j / l⌉` for `l > 0` and `j ≥ 1`
(`main.tex:211`). -/
theorem parentIndex_eq_ceil {l j : ℕ} (hl : 0 < l) (hj : 1 ≤ j) :
    parentIndex l j = ⌈(j : ℚ) / (l : ℚ)⌉₊ := by
  unfold parentIndex
  symm
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
  have hlq : (0 : ℚ) < (l : ℚ) := Nat.cast_pos.mpr hl
  have hmod : (j - 1) % l < l := Nat.mod_lt _ hl
  have hdiv : l * ((j - 1) / l) + (j - 1) % l = j - 1 := Nat.div_add_mod (j - 1) l
  constructor
  · rw [Nat.succ_sub_one, lt_div_iff₀ hlq]
    have hlt : ((j - 1) / l) * l < j := by rw [mul_comm]; omega
    exact_mod_cast hlt
  · rw [div_le_iff₀ hlq]
    have hle : j ≤ ((j - 1) / l + 1) * l := by
      rw [add_mul, one_mul, mul_comm ((j - 1) / l) l]
      omega
    exact_mod_cast hle

/-- Taking the parent of any direct child recovers the original index. -/
theorem parentIndex_childIndex {l j : ℕ} (hj : 1 ≤ j) (r : Fin l) :
    parentIndex l (childIndex l j r) = j := by
  unfold parentIndex childIndex
  have h1 : (j - 1) * l + (r.1 + 1) - 1 = r.1 + l * (j - 1) := by
    rw [mul_comm]
    omega
  rw [h1, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by have := r.2; omega)),
    Nat.div_eq_of_lt r.2, zero_add, Nat.sub_add_cancel hj]

/-- Direct parent world of a non-root world `w` (`1 < w.step`). -/
def parentWorld {l n : ℕ} (w : World l n) (h : 1 < w.step) : World l n where
  step := w.step - 1
  index := parentIndex l w.index
  step_pos := by omega
  step_le := by have hle := w.step_le; omega
  index_pos := Nat.succ_le_succ (Nat.zero_le _)
  index_le := by
    unfold parentIndex
    have hl : 0 < l := w.outcomes_pos
    have hstep : w.step = (w.step - 1) + 1 := by omega
    have hlt : w.index - 1 < l ^ (w.step - 1) * l := by
      have h1 := w.index_pos
      have h2 := w.index_le
      rw [hstep, pow_succ] at h2
      omega
    have hdiv : (w.index - 1) / l < l ^ (w.step - 1) := (Nat.div_lt_iff_lt_mul hl).mpr hlt
    omega

/-- The `r`-th direct child world of a non-leaf world `w` (`w.step < n`). -/
def childWorld {l n : ℕ} (w : World l n) (h : w.step < n) (r : Fin l) : World l n where
  step := w.step + 1
  index := childIndex l w.index r
  step_pos := by have hpos := w.step_pos; omega
  step_le := h
  index_pos := by unfold childIndex; omega
  index_le := by
    unfold childIndex
    have h1 := w.index_pos
    have h2 := w.index_le
    have h3 := r.2
    rw [pow_succ]
    have hmul : (w.index - 1) * l + l ≤ l ^ w.step * l := by
      have hsub : (w.index - 1) + 1 ≤ l ^ w.step := by omega
      calc
        (w.index - 1) * l + l = ((w.index - 1) + 1) * l := by ring
        _ ≤ l ^ w.step * l := Nat.mul_le_mul_right l hsub
    omega

/-- The `k`-step ancestor of `w` (`k < w.step`). -/
def ancestorWorld {l n : ℕ} (w : World l n) (k : ℕ) (hk : k < w.step) : World l n where
  step := w.step - k
  index := (w.index - 1) / l ^ k + 1
  step_pos := by omega
  step_le := by have hle := w.step_le; omega
  index_pos := Nat.succ_le_succ (Nat.zero_le _)
  index_le := by
    have hl : 0 < l := w.outcomes_pos
    have hpow : 0 < l ^ k := pow_pos hl k
    have hstep : w.step = (w.step - k) + k := by omega
    have hlt : w.index - 1 < l ^ (w.step - k) * l ^ k := by
      have h1 := w.index_pos
      have h2 := w.index_le
      rw [hstep, pow_add] at h2
      omega
    have hdiv : (w.index - 1) / l ^ k < l ^ (w.step - k) :=
      (Nat.div_lt_iff_lt_mul hpow).mpr hlt
    omega

@[simp]
theorem parentWorld_step {l n : ℕ} (w : World l n) (h : 1 < w.step) :
    (parentWorld w h).step = w.step - 1 := by rfl

@[simp]
theorem parentWorld_index {l n : ℕ} (w : World l n) (h : 1 < w.step) :
    (parentWorld w h).index = parentIndex l w.index := by rfl

@[simp]
theorem childWorld_step {l n : ℕ} (w : World l n) (h : w.step < n) (r : Fin l) :
    (childWorld w h r).step = w.step + 1 := by rfl

@[simp]
theorem childWorld_index {l n : ℕ} (w : World l n) (h : w.step < n) (r : Fin l) :
    (childWorld w h r).index = childIndex l w.index r := by rfl

@[simp]
theorem ancestorWorld_step {l n : ℕ} (w : World l n) (k : ℕ) (hk : k < w.step) :
    (ancestorWorld w k hk).step = w.step - k := by rfl

@[simp]
theorem ancestorWorld_index {l n : ℕ} (w : World l n) (k : ℕ) (hk : k < w.step) :
    (ancestorWorld w k hk).index = (w.index - 1) / l ^ k + 1 := by rfl

@[simp]
theorem ancestorWorld_zero {l n : ℕ} (w : World l n) :
    ancestorWorld w 0 (by have := w.step_pos; omega) = w := by
  ext
  · simp
  · simp [Nat.sub_add_cancel w.index_pos]

/-- One-step forward parent-to-child relation. -/
def directChild {l n : ℕ} (w₁ w₂ : World l n) : Prop :=
  w₂.step = w₁.step + 1 ∧ parentIndex l w₂.index = w₁.index

/-- One-step backward child-to-parent relation. -/
def directParent {l n : ℕ} (w₁ w₂ : World l n) : Prop :=
  directChild w₂ w₁

/-- Forward parenthood relation `R_f` (`main.tex:218-228`): `w₁ R_f w₂` iff `w₁` is an
ancestor of (or equal to) `w₂`. -/
def rf {l n : ℕ} (w₁ w₂ : World l n) : Prop :=
  w₁.step ≤ w₂.step ∧ (w₂.index - 1) / l ^ (w₂.step - w₁.step) + 1 = w₁.index

/-- Backward childhood relation `R_e` (`main.tex:204-216`): `w₁ R_e w₂` iff `w₂ R_f w₁`. -/
def re {l n : ℕ} (w₁ w₂ : World l n) : Prop :=
  rf w₂ w₁

instance {l n : ℕ} : DecidableRel (@directChild l n) := fun w₁ w₂ ↦
  inferInstanceAs (Decidable (w₂.step = w₁.step + 1 ∧ parentIndex l w₂.index = w₁.index))

instance {l n : ℕ} : DecidableRel (@directParent l n) := fun w₁ w₂ ↦
  inferInstanceAs (Decidable (directChild w₂ w₁))

instance {l n : ℕ} : DecidableRel (@rf l n) := fun w₁ w₂ ↦
  inferInstanceAs
    (Decidable (w₁.step ≤ w₂.step ∧ (w₂.index - 1) / l ^ (w₂.step - w₁.step) + 1 = w₁.index))

instance {l n : ℕ} : DecidableRel (@re l n) := fun w₁ w₂ ↦
  inferInstanceAs (Decidable (rf w₂ w₁))

/-- Duality between `R_e` and `R_f`. -/
theorem re_iff_rf_swap {l n : ℕ} (w₁ w₂ : World l n) :
    re w₁ w₂ ↔ rf w₂ w₁ := Iff.rfl

/-- Reflexivity of `R_f` (`main.tex:218`). -/
theorem rf_refl {l n : ℕ} (w : World l n) : rf w w := by
  refine ⟨le_rfl, ?_⟩
  rw [Nat.sub_self, pow_zero, Nat.div_one, Nat.sub_add_cancel w.index_pos]

/-- Antisymmetry of `R_f` (`main.tex:218`). -/
theorem rf_antisymm {l n : ℕ} {w₁ w₂ : World l n} (h₁ : rf w₁ w₂) (h₂ : rf w₂ w₁) :
    w₁ = w₂ := by
  have hstep : w₁.step = w₂.step := le_antisymm h₁.1 h₂.1
  have hidx : w₂.index = w₁.index := by
    have h := h₁.2
    rw [hstep, Nat.sub_self, pow_zero, Nat.div_one, Nat.sub_add_cancel w₂.index_pos] at h
    exact h
  exact World.ext hstep hidx.symm

/-- Transitivity of `R_f` (`main.tex:218`). -/
theorem rf_trans {l n : ℕ} {w₁ w₂ w₃ : World l n} (h₁ : rf w₁ w₂) (h₂ : rf w₂ w₃) :
    rf w₁ w₃ := by
  refine ⟨le_trans h₁.1 h₂.1, ?_⟩
  have h12 := h₁.1
  have h23 := h₂.1
  have hadd : w₃.step - w₁.step = (w₃.step - w₂.step) + (w₂.step - w₁.step) := by omega
  rw [hadd, pow_add, ← Nat.div_div_eq_div_mul]
  have hmid : (w₃.index - 1) / l ^ (w₃.step - w₂.step) = w₂.index - 1 := by
    rw [← h₂.2, Nat.add_sub_cancel]
  rw [hmid]
  exact h₁.2

/-- Reflexivity of `R_e` (`main.tex:204`). -/
theorem re_refl {l n : ℕ} (w : World l n) : re w w := rf_refl w

/-- Antisymmetry of `R_e` (`main.tex:204`). -/
theorem re_antisymm {l n : ℕ} {w₁ w₂ : World l n} (h₁ : re w₁ w₂) (h₂ : re w₂ w₁) :
    w₁ = w₂ := rf_antisymm h₂ h₁

/-- Transitivity of `R_e` (`main.tex:204`). -/
theorem re_trans {l n : ℕ} {w₁ w₂ w₃ : World l n} (h₁ : re w₁ w₂) (h₂ : re w₂ w₃) :
    re w₁ w₃ := rf_trans h₂ h₁

/-- Non-root events are children of previous events (`main.tex:208`). -/
theorem re_step_ge {l n : ℕ} {w₁ w₂ : World l n} (h : re w₁ w₂) : w₂.step ≤ w₁.step := h.1

/-- Previous events are parents of following events (`main.tex:222`). -/
theorem rf_step_le {l n : ℕ} {w₁ w₂ : World l n} (h : rf w₁ w₂) : w₁.step ≤ w₂.step := h.1

/-- Root worlds have no proper parents (`main.tex:206`, corrected relation direction). -/
theorem re_of_mem_rootWorlds_iff {l n : ℕ} {w w' : World l n} (hw : w ∈ rootWorlds l n) :
    re w w' ↔ w' = w := by
  constructor
  · intro h
    have hstep1 : w.step = 1 := hw
    have hle := h.1
    have hpos := w'.step_pos
    have h1 : w'.step = w.step := by omega
    have hidx : w.index = w'.index := by
      have h2 := h.2
      rw [h1, Nat.sub_self, pow_zero, Nat.div_one, Nat.sub_add_cancel w.index_pos] at h2
      exact h2
    exact World.ext h1 hidx.symm
  · rintro rfl
    exact re_refl _

/-- Leaf worlds have no proper children (`main.tex:220`, corrected relation direction). -/
theorem rf_of_mem_leafWorlds_iff {l n : ℕ} {w w' : World l n} (hw : w ∈ leafWorlds l n) :
    rf w w' ↔ w' = w := by
  constructor
  · intro h
    have hstepn : w.step = n := hw
    have hle := h.1
    have hwn := w'.step_le
    have h1 : w'.step = w.step := by omega
    have hidx : w'.index = w.index := by
      have h2 := h.2
      rw [h1, Nat.sub_self, pow_zero, Nat.div_one, Nat.sub_add_cancel w'.index_pos] at h2
      exact h2
    exact World.ext h1 hidx
  · rintro rfl
    exact rf_refl _

/-- Direct parent-child steps belong to `R_f`. -/
theorem rf_of_directChild {l n : ℕ} {w₁ w₂ : World l n} (h : directChild w₁ w₂) :
    rf w₁ w₂ := by
  have hs := h.1
  refine ⟨by omega, ?_⟩
  have hsub : w₂.step - w₁.step = 1 := by omega
  rw [hsub, pow_one]
  exact h.2

/-- Characterization of direct child step in terms of `R_f` and step increment. -/
theorem directChild_iff_rf {l n : ℕ} (w₁ w₂ : World l n) :
    directChild w₁ w₂ ↔ w₂.step = w₁.step + 1 ∧ rf w₁ w₂ := by
  constructor
  · intro h
    exact ⟨h.1, rf_of_directChild h⟩
  · rintro ⟨hstep, hrf⟩
    refine ⟨hstep, ?_⟩
    have hsub : w₂.step - w₁.step = 1 := by omega
    have h := hrf.2
    rw [hsub, pow_one] at h
    exact h

/-- `parentWorld w h` is a direct parent of `w`. -/
theorem directChild_parentWorld {l n : ℕ} (w : World l n) (h : 1 < w.step) :
    directChild (parentWorld w h) w := by
  refine ⟨?_, rfl⟩
  dsimp [parentWorld]
  omega

/-- `childWorld w h r` is a direct child of `w`. -/
theorem directChild_childWorld {l n : ℕ} (w : World l n) (h : w.step < n) (r : Fin l) :
    directChild w (childWorld w h r) :=
  ⟨rfl, parentIndex_childIndex w.index_pos r⟩

/-- `R_f` equals the reflexive-transitive closure of the 1-step `directChild` relation
(`main.tex:302`). -/
theorem rf_eq_reflTransGen (l n : ℕ) :
    @rf l n = Relation.ReflTransGen (@directChild l n) := by
  funext w₁ w₂
  apply propext
  constructor
  · intro hrf
    have haux : ∀ d : ℕ, ∀ w₂ : World l n, w₂.step - w₁.step = d → rf w₁ w₂ →
        Relation.ReflTransGen directChild w₁ w₂ := by
      intro d
      induction d with
      | zero =>
        intro w₂ hd h
        have hle := h.1
        have hstep : w₁.step = w₂.step := by omega
        have heq : w₁ = w₂ := by
          apply World.ext hstep
          have h2 := h.2
          rw [hstep, Nat.sub_self, pow_zero, Nat.div_one, Nat.sub_add_cancel w₂.index_pos] at h2
          exact h2.symm
        rw [heq]
      | succ d ih =>
        intro w₂ hd h
        have hpos := w₁.step_pos
        have hle := h.1
        have hw2 : 1 < w₂.step := by omega
        let p := parentWorld w₂ hw2
        have hdp : directChild p w₂ := directChild_parentWorld w₂ hw2
        have hstep_p : p.step - w₁.step = d := by
          dsimp [p, parentWorld]; omega
        have hrf_p : rf w₁ p := by
          refine ⟨by dsimp [p, parentWorld]; omega, ?_⟩
          have hp_idx : p.index - 1 = (w₂.index - 1) / l := rfl
          rw [hp_idx, Nat.div_div_eq_div_mul, hstep_p]
          have hpow : l * l ^ d = l ^ (w₂.step - w₁.step) := by
            rw [hd, pow_succ']
          rw [hpow]
          exact h.2
        exact Relation.ReflTransGen.tail (ih p hstep_p hrf_p) hdp
    exact haux (w₂.step - w₁.step) w₂ rfl hrf
  · intro hrt
    induction hrt with
    | refl => exact rf_refl w₁
    | tail _ hstep ih => exact rf_trans ih (rf_of_directChild hstep)

/-- `R_e` equals the reflexive-transitive closure of the 1-step `directParent` relation
(`main.tex:300`). -/
theorem re_eq_reflTransGen (l n : ℕ) :
    @re l n = Relation.ReflTransGen (@directParent l n) := by
  funext w₁ w₂
  apply propext
  rw [re_iff_rf_swap, rf_eq_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head hstep ih
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head hstep ih

/-- Every non-root world `w_{i.j}` (`i > 1`) has a unique direct parent `w_{i-1.k}` in `R_e`,
whose secondary index is `k = ⌈j / l⌉` (`main.tex:211`). -/
theorem existsUnique_directParent {l n : ℕ} (w : World l n) (h : 1 < w.step) :
    ∃! p : World l n, p.step = w.step - 1 ∧ re w p ∧
      p.index = ⌈(w.index : ℚ) / (l : ℚ)⌉₊ := by
  refine ⟨parentWorld w h, ?_, ?_⟩
  · refine ⟨rfl, rf_of_directChild (directChild_parentWorld w h), ?_⟩
    exact parentIndex_eq_ceil w.outcomes_pos w.index_pos
  · rintro p ⟨hstep, hre, _⟩
    apply World.ext
    · exact hstep
    · have hsub : w.step - p.step = 1 := by omega
      have hidx := hre.2
      rw [hsub, pow_one] at hidx
      exact hidx.symm

/-- For every non-leaf world `w_{i.j}` (`i < n`), the set of direct children at step `i + 1`
equals `{childWorld w h r | r : Fin l}` (`main.tex:225`). -/
theorem directChildren_eq_range {l n : ℕ} (w : World l n) (h : w.step < n) :
    {c : World l n | c.step = w.step + 1 ∧ rf w c} = Set.range (childWorld w h) := by
  ext c
  constructor
  · rintro ⟨hstep, hrf⟩
    have hdc : directChild w c := (directChild_iff_rf w c).mpr ⟨hstep, hrf⟩
    have hl : 0 < l := w.outcomes_pos
    have hmod : (c.index - 1) % l < l := Nat.mod_lt _ hl
    refine ⟨⟨(c.index - 1) % l, hmod⟩, ?_⟩
    apply World.ext
    · exact hstep.symm
    · dsimp [childWorld, childIndex]
      have hpar : (c.index - 1) / l = w.index - 1 := by
        have h2 := hdc.2
        unfold parentIndex at h2
        rw [← h2, Nat.add_sub_cancel]
      have hdiv := Nat.div_add_mod (c.index - 1) l
      rw [hpar, mul_comm] at hdiv
      have hpos := c.index_pos
      omega
  · rintro ⟨r, rfl⟩
    exact ⟨rfl, rf_of_directChild (directChild_childWorld w h r)⟩

/-- Cardinality of direct children of a non-leaf world `w` is `l` (`main.tex:225`). -/
theorem ncard_directChildren {l n : ℕ} (w : World l n) (h : w.step < n) :
    {c : World l n | c.step = w.step + 1 ∧ rf w c}.ncard = l := by
  rw [directChildren_eq_range w h]
  have hinj : Function.Injective (childWorld w h) := by
    intro r₁ r₂ heq
    have hidx := congrArg World.index heq
    dsimp [childWorld, childIndex] at hidx
    exact Fin.ext (by omega)
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Backward reachable world set `R_e^w = {w' ∈ W | w R_e w'}` (Definition 6, `main.tex:300`). -/
def reSet {l n : ℕ} (w : World l n) : Set (World l n) :=
  {w' | re w w'}

/-- Forward reachable world set `R_f^w = {w' ∈ W | w R_f w'}` (Definition 6, `main.tex:302`). -/
def rfSet {l n : ℕ} (w : World l n) : Set (World l n) :=
  {w' | rf w w'}

@[simp]
theorem mem_reSet_iff {l n : ℕ} {w u : World l n} : u ∈ reSet w ↔ re w u := by exact Iff.rfl

@[simp]
theorem mem_rfSet_iff {l n : ℕ} {w u : World l n} : u ∈ rfSet w ↔ rf w u := by exact Iff.rfl

/-- Characterization of `R_f` in terms of step ordering and base-`l` ancestor division. -/
theorem rf_iff {l n : ℕ} (w₁ w₂ : World l n) :
    rf w₁ w₂ ↔ w₁.step ≤ w₂.step ∧ (w₂.index - 1) / l ^ (w₂.step - w₁.step) + 1 = w₁.index := by
  exact Iff.rfl

/-- If `w₁ R_f w₂`, then `w₁` equals `ancestorWorld w₂ (w₂.step - w₁.step)`. -/
theorem eq_ancestorWorld_of_rf {l n : ℕ} {w₁ w₂ : World l n} (h : rf w₁ w₂) :
    w₁ = ancestorWorld w₂ (w₂.step - w₁.step) (by have := w₁.step_pos; have := h.1; omega) := by
  apply World.ext
  · simp only [ancestorWorld_step]; have := h.1; omega
  · simp only [ancestorWorld_index]; exact h.2.symm

/-- Stepping one level deeper in `ancestorWorld` gives a `directChild` edge. -/
theorem directChild_ancestorWorld_succ {l n : ℕ} (w : World l n) (k : ℕ) (hk : k + 1 < w.step) :
    directChild (ancestorWorld w (k + 1) hk) (ancestorWorld w k (by omega)) := by
  refine ⟨by simp; omega, ?_⟩
  simp only [ancestorWorld_index, parentIndex_eq, Nat.add_sub_cancel]
  rw [Nat.div_div_eq_div_mul, ← pow_succ]

/-- Every `ancestorWorld w k hk` is related to `w` by `R_f`. -/
theorem rf_ancestorWorld {l n : ℕ} (w : World l n) (k : ℕ) (hk : k < w.step) :
    rf (ancestorWorld w k hk) w := by
  refine ⟨by simp, ?_⟩
  simp only [ancestorWorld_step, ancestorWorld_index]
  have hsub : w.step - (w.step - k) = k := by omega
  rw [hsub]

/-- Two ancestors of the same world are related by `R_f` when `k₂ ≤ k₁`. -/
theorem rf_ancestorWorld_of_le {l n : ℕ} (w : World l n) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < w.step) (hk₂ : k₂ < w.step) (hle : k₂ ≤ k₁) :
    rf (ancestorWorld w k₁ hk₁) (ancestorWorld w k₂ hk₂) := by
  refine ⟨by simp; omega, ?_⟩
  simp only [ancestorWorld_step, ancestorWorld_index, Nat.add_sub_cancel]
  have hsub : w.step - k₂ - (w.step - k₁) = k₁ - k₂ := by omega
  rw [hsub, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hle]

/-- Every `w` has a unique root ancestor `rootOf w ∈ W¹`. -/
def rootOf {l n : ℕ} (w : World l n) : World l n :=
  ancestorWorld w (w.step - 1) (by have := w.step_pos; omega)

/-- `rootOf w` belongs to the root layer `W¹`. -/
theorem rootOf_mem_rootWorlds {l n : ℕ} (w : World l n) : rootOf w ∈ rootWorlds l n := by
  simp only [mem_rootWorlds_iff, rootOf, ancestorWorld_step]
  have := w.step_pos
  omega

/-- `rootOf w` is an `R_f`-ancestor of `w`. -/
theorem rf_rootOf {l n : ℕ} (w : World l n) : rf (rootOf w) w :=
  rf_ancestorWorld w (w.step - 1) (by have := w.step_pos; omega)

/-- Any root world `R_f`-preceding `w` equals `rootOf w`. -/
theorem rootOf_eq_of_rf {l n : ℕ} {r w : World l n} (hr : r ∈ rootWorlds l n) (h : rf r w) :
    r = rootOf w := by
  have h1 : r.step = 1 := hr
  have h2 := eq_ancestorWorld_of_rf h
  simpa only [rootOf, h1] using h2

/-- Every world `w` has at least one leaf descendant (taking child `0` repeatedly). -/
def leftmostLeaf {l n : ℕ} (w : World l n) : World l n where
  step := n
  index := (w.index - 1) * l ^ (n - w.step) + 1
  step_pos := w.length_pos
  step_le := le_rfl
  index_pos := Nat.succ_le_succ (Nat.zero_le _)
  index_le := by
    have h1 := w.index_pos
    have h2 := w.index_le
    have hpow : l ^ w.step * l ^ (n - w.step) = l ^ n := by
      rw [← pow_add, Nat.add_sub_of_le w.step_le]
    have hpos : 0 < l ^ (n - w.step) := pow_pos w.outcomes_pos _
    have hsub : (w.index - 1) + 1 ≤ l ^ w.step := by omega
    have hmul : ((w.index - 1) + 1) * l ^ (n - w.step) ≤ l ^ n := by
      rw [← hpow]
      exact Nat.mul_le_mul_right _ hsub
    rw [add_mul, one_mul] at hmul
    omega

/-- `leftmostLeaf w` lies in the leaf layer `Wⁿ`. -/
theorem leftmostLeaf_mem_leafWorlds {l n : ℕ} (w : World l n) :
    leftmostLeaf w ∈ leafWorlds l n := by rfl

/-- `w` is an `R_f`-ancestor of `leftmostLeaf w`. -/
theorem rf_leftmostLeaf {l n : ℕ} (w : World l n) : rf w (leftmostLeaf w) := by
  refine ⟨w.step_le, ?_⟩
  dsimp [leftmostLeaf]
  have hpow : 0 < l ^ (n - w.step) := pow_pos w.outcomes_pos _
  rw [Nat.mul_div_cancel _ hpow, Nat.sub_add_cancel w.index_pos]

/-- Every world belongs to its own `R_e^w`. -/
theorem mem_reSet_self {l n : ℕ} (w : World l n) : w ∈ reSet w := re_refl w

/-- Every world belongs to its own `R_f^w`. -/
theorem mem_rfSet_self {l n : ℕ} (w : World l n) : w ∈ rfSet w := rf_refl w

/-- `R_e^w` is always nonempty. -/
theorem reSet_nonempty {l n : ℕ} (w : World l n) : (reSet w).Nonempty := ⟨w, mem_reSet_self w⟩

/-- `R_f^w` is always nonempty. -/
theorem rfSet_nonempty {l n : ℕ} (w : World l n) : (rfSet w).Nonempty := ⟨w, mem_rfSet_self w⟩

/-- `reSet w` is in bijection with `Fin w.step` via `k ↦ ancestorWorld w k`. -/
def reSetEquiv {l n : ℕ} (w : World l n) : Fin w.step ≃ reSet w where
  toFun k := ⟨ancestorWorld w k.1 k.2, by
    refine ⟨by dsimp [ancestorWorld]; omega, ?_⟩
    have hsub : w.step - (w.step - k.1) = k.1 := by omega
    dsimp [ancestorWorld]
    rw [hsub]⟩
  invFun u := ⟨w.step - u.val.step, by
    have hpos := u.val.step_pos; have hle := u.property.1; omega⟩
  left_inv k := by
    apply Fin.ext
    dsimp [ancestorWorld]
    omega
  right_inv u := by
    apply Subtype.ext
    apply World.ext
    · dsimp [ancestorWorld]; have hle := u.property.1; omega
    · dsimp [ancestorWorld]; exact u.property.2

/-- Exact cardinality of `R_e^{w_{i.j}}`: `|R_e^{w_{i.j}}| = i`. -/
theorem ncard_reSet {l n : ℕ} (w : World l n) : (reSet w).ncard = w.step := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (reSetEquiv w), Nat.card_fin]

/-- Every `w` has a unique ancestor at each step `t` with `1 ≤ t ≤ w.step`. -/
theorem existsUnique_re_at_step {l n : ℕ} (w : World l n) {t : ℕ}
    (ht1 : 1 ≤ t) (htw : t ≤ w.step) :
    ∃! u : World l n, u.step = t ∧ re w u := by
  refine ⟨ancestorWorld w (w.step - t) (by omega), ?_, ?_⟩
  · refine ⟨by dsimp [ancestorWorld]; omega, ?_⟩
    refine ⟨by dsimp [ancestorWorld]; omega, ?_⟩
    have hsub : w.step - (w.step - (w.step - t)) = w.step - t := by omega
    dsimp [ancestorWorld]
    rw [hsub]
  · rintro u ⟨hstep, hre⟩
    apply World.ext
    · dsimp [ancestorWorld]; omega
    · dsimp [ancestorWorld]
      have h2 := hre.2
      rw [hstep] at h2
      exact h2.symm

/-- Descendants of `w` at any target step `t` (`w.step ≤ t ≤ n`) are in bijection with
`Fin (l ^ (t - w.step))`. -/
def rfAtStepEquiv {l n : ℕ} (w : World l n) {t : ℕ} (hwt : w.step ≤ t) (htn : t ≤ n) :
    Fin (l ^ (t - w.step)) ≃ {u : World l n | u.step = t ∧ rf w u} where
  toFun d :=
    ⟨⟨t, (w.index - 1) * l ^ (t - w.step) + (d.1 + 1), by have hpos := w.step_pos; omega, htn,
      by omega, by
        have h1 := w.index_pos
        have h2 := w.index_le
        have h3 := d.2
        have hpow : l ^ w.step * l ^ (t - w.step) = l ^ t := by
          rw [← pow_add, Nat.add_sub_of_le hwt]
        have hmul : (w.index - 1) * l ^ (t - w.step) + l ^ (t - w.step) ≤ l ^ t := by
          rw [← hpow]
          have hsub : (w.index - 1) + 1 ≤ l ^ w.step := by omega
          calc
            (w.index - 1) * l ^ (t - w.step) + l ^ (t - w.step)
                = ((w.index - 1) + 1) * l ^ (t - w.step) := by ring
            _ ≤ l ^ w.step * l ^ (t - w.step) := Nat.mul_le_mul_right _ hsub
        omega⟩,
      ⟨rfl, hwt, by
        have hl : 0 < l := w.outcomes_pos
        have hpow : 0 < l ^ (t - w.step) := pow_pos hl _
        have h1 : (w.index - 1) * l ^ (t - w.step) + (d.1 + 1) - 1 =
            d.1 + l ^ (t - w.step) * (w.index - 1) := by
          rw [mul_comm]; omega
        rw [h1, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt d.2, zero_add,
          Nat.sub_add_cancel w.index_pos]⟩⟩
  invFun u := ⟨(u.val.index - 1) % l ^ (t - w.step),
    Nat.mod_lt _ (pow_pos w.outcomes_pos _)⟩
  left_inv d := by
    apply Fin.ext
    dsimp
    rw [mul_comm, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.2]
  right_inv u := by
    apply Subtype.ext
    apply World.ext
    · exact u.property.1.symm
    · dsimp
      have hdiv := Nat.div_add_mod (u.val.index - 1) (l ^ (t - w.step))
      have hquot : (u.val.index - 1) / l ^ (t - w.step) = w.index - 1 := by
        have h2 := u.property.2.2
        have hstep : u.val.step = t := u.property.1
        rw [hstep] at h2
        rw [← h2, Nat.add_sub_cancel]
      rw [hquot, mul_comm] at hdiv
      have hpos := u.val.index_pos
      omega

/-- Secondary index of `(rfAtStepEquiv w hwt htn d).val`. -/
theorem rfAtStepEquiv_apply_index {l n : ℕ} (w : World l n) {t : ℕ}
    (hwt : w.step ≤ t) (htn : t ≤ n) (d : Fin (l ^ (t - w.step))) :
    (rfAtStepEquiv w hwt htn d).val.index = (w.index - 1) * l ^ (t - w.step) + (d.1 + 1) := by rfl

/-- Exact number of descendants of `w` at step `t` (`w.step ≤ t ≤ n`): `l ^ (t - w.step)`. -/
theorem ncard_rf_at_step {l n : ℕ} (w : World l n) {t : ℕ} (hwt : w.step ≤ t) (htn : t ≤ n) :
    {u : World l n | u.step = t ∧ rf w u}.ncard = l ^ (t - w.step) := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (rfAtStepEquiv w hwt htn), Nat.card_fin]

/-- Number of leaf worlds reachable from `w_{i.j}` is `l ^ (n - i)` (`main.tex:227`). -/
theorem ncard_rfSet_leaves {l n : ℕ} (w : World l n) :
    {u : World l n | u ∈ leafWorlds l n ∧ rf w u}.ncard = l ^ (n - w.step) :=
  ncard_rf_at_step w w.step_le le_rfl

/-- Total number of worlds in the forward subtree `R_f^{w_{i.j}}`:
`∑_{k=0}^{n - i} l^k`. -/
theorem ncard_rfSet {l n : ℕ} (w : World l n) :
    (rfSet w).ncard = ∑ k ∈ Finset.range (n - w.step + 1), l ^ k := by
  classical
  have hpart :
      (rfSet w).toFinset =
        (Finset.range (n - w.step + 1)).biUnion
          (fun k ↦ ({u : World l n | u.step = w.step + k ∧ rf w u}).toFinset) := by
    ext u
    simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_range]
    change rf w u ↔ ∃ k < n - w.step + 1, u.step = w.step + k ∧ rf w u
    constructor
    · intro hrf
      have hle := hrf.1
      have hun := u.step_le
      refine ⟨u.step - w.step, by omega, by omega, hrf⟩
    · rintro ⟨_, _, _, hrf⟩
      exact hrf
  rw [Set.ncard_eq_toFinset_card', hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hwn := w.step_le
    have hkn : w.step + k ≤ n := by omega
    have hcard := ncard_rf_at_step w (Nat.le_add_right w.step k) hkn
    rw [Nat.add_sub_cancel_left] at hcard
    simpa only [Set.ncard_eq_toFinset_card'] using hcard
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [Set.mem_toFinset] at hu₁ hu₂
    have h1 : u.step = w.step + k₁ := hu₁.1
    have h2 : u.step = w.step + k₂ := hu₂.1
    exact hne (by omega)

/-- A `CTLF` counting-worlds model `ℳ = (W, W¹, Wⁿ, R_e, R_f, 𝒱)` (Definition 2,
`main.tex:186-239`), where `W`, `W¹`, `Wⁿ`, `R_e`, `R_f` are determined canonically by the
branching factor `l ≥ 1` and series length `n ≥ 1`, and `val` assigns atomic propositions to
worlds. -/
@[ext]
structure Model (l n : ℕ) (Atom : Type*) where
  /-- Number of outcomes per event is at least `1`. -/
  outcomes_pos : 1 ≤ l
  /-- Number of events per series is at least `1`. -/
  length_pos : 1 ≤ n
  /-- Valuation `𝒱 : W → 𝒫(𝔓)` assigning to each world the set of atoms holding there
  (`main.tex:233`). -/
  val : World l n → Set Atom

namespace Model

/-- Dual valuation `𝒱(p) = {w ∈ W | p ∈ M.val w}` (`main.tex:275, 311`). -/
def atomWorlds {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (p : Atom) : Set (World l n) :=
  {w | p ∈ M.val w}

@[simp]
theorem mem_atomWorlds_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (p : Atom) (w : World l n) :
    w ∈ M.atomWorlds p ↔ p ∈ M.val w := by exact Iff.rfl

/-- View a `CTLF` model as a bidirectional temporal `Cslib.Logic.Modal.BTL.Model` whose future
relation is `R_f` and past relation is `R_e`. -/
def toBTLModel {l n : ℕ} {Atom : Type*} (M : Model l n Atom) :
    Cslib.Logic.Modal.BTL.Model (World l n) Atom where
  r := rf
  v w p := p ∈ M.val w

/-- The BTL future relation coincides with `R_f`. -/
theorem toBTLModel_future_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (w₁ w₂ : World l n) :
    M.toBTLModel.toFrame.diagonal Cslib.Logic.Modal.BTL.F w₁ w₂ ↔ rf w₁ w₂ := Iff.rfl

/-- The BTL past relation coincides with `R_e`. -/
theorem toBTLModel_past_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (w₁ w₂ : World l n) :
    M.toBTLModel.toFrame.diagonal Cslib.Logic.Modal.BTL.P w₁ w₂ ↔ re w₁ w₂ := Iff.rfl

/-- Mutual exclusivity and collective exhaustivity of atomic propositions at every world
(`main.tex:163`). -/
def IsExclusiveExhaustive {l n : ℕ} {Atom : Type*} (M : Model l n Atom) : Prop :=
  ∀ w : World l n, ∃! p : Atom, p ∈ M.val w

/-- Characterization of `Model.IsExclusiveExhaustive`. -/
theorem isExclusiveExhaustive_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) :
    M.IsExclusiveExhaustive ↔ ∀ w : World l n, ∃! p : Atom, p ∈ M.val w := by exact Iff.rfl

end Model

end Papers.arxiv_2604_19431
