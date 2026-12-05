module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, Zixuan Xu, "Generalized short
   monochromatic odd cycles", arXiv:2609.17773, https://arxiv.org/abs/2609.17773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17773.BraceletLowerBound

/-!
# Rooted Bracelet Decompositions and Inductive Blowup Construction

This module formalizes rooted bracelet decompositions (RBDs) and the inductive blowup lemma
from Sammy Luo and Zixuan Xu, "Generalized Short Monochromatic Odd Cycles" (`arXiv:2609.17773`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_17773.HasRootedBraceletDecomp`,
  `Papers.arxiv_2609_17773.hasRootedBraceletDecomp_def`,
  `Papers.arxiv_2609_17773.HasRootedBraceletDecomp.congr`,
  `Papers.arxiv_2609_17773.HasRootedBraceletDecomp.perm`,
  `Papers.arxiv_2609_17773.hasRootedBraceletDecomp_one`:
  definition of an $(r; n_1, \dots, n_k)$-rooted bracelet decomposition, transport under graph
  isomorphisms and color permutations, and the base case for $k = 1$.
- `Papers.arxiv_2609_17773.hasRootedBraceletDecomp_succ`:
  the inductive blowup lemma extending an $(r; n_1, \dots, n_k)$-RBD of $K_{r^k + 1}$ to an
  $(r; n_1 + 1, n_2, \dots, n_k, 2 n_1)$-RBD of $K_{r^{k+1} + 1}$.
-/

public section

namespace Papers.arxiv_2609_17773

/-! ### 1. Rooted Bracelet Decompositions -/

section RootedBraceletDecomp

/-- A graph `G` with root `O` admits an `(r; n₁, ..., n_k)`-rooted bracelet decomposition (RBD)
if its edges can be `k`-colored so that each color class `i` admits a graph homomorphism into
`braceletGraph r (n i)` mapping `O` — and only `O` — to the root vertex `0`. -/
def HasRootedBraceletDecomp {V : Type*} (G : SimpleGraph V) (O : V) (r : ℕ) {k : ℕ}
    (n : Fin k → ℕ) : Prop :=
  ∃ (C : G.EdgeLabeling (Fin k))
    (φ : ∀ i : Fin k, C.labelGraph i →g braceletGraph r (n i)),
    ∀ i : Fin k, ∀ v : V, φ i v = 0 ↔ v = O

/-- Definitional unfolding of `HasRootedBraceletDecomp`. -/
theorem hasRootedBraceletDecomp_def {V : Type*} (G : SimpleGraph V) (O : V) (r : ℕ) {k : ℕ}
    (n : Fin k → ℕ) :
    HasRootedBraceletDecomp G O r n =
      (∃ (C : G.EdgeLabeling (Fin k))
        (φ : ∀ i : Fin k, C.labelGraph i →g braceletGraph r (n i)),
        ∀ i : Fin k, ∀ v : V, φ i v = 0 ↔ v = O) := by rfl

/-- Transporting a rooted bracelet decomposition along a graph isomorphism. -/
theorem HasRootedBraceletDecomp.congr {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {O : V} {r k : ℕ} {n : Fin k → ℕ} (e : G ≃g G')
    (h : HasRootedBraceletDecomp G O r n) :
    HasRootedBraceletDecomp G' (e O) r n := by
  obtain ⟨C, φ, hzero⟩ := h
  let C' : G'.EdgeLabeling (Fin k) := C.pullback e.symm.toHom
  let φ' : ∀ i : Fin k, C'.labelGraph i →g braceletGraph r (n i) := fun i ↦
    { toFun := fun v ↦ φ i (e.symm v)
      map_rel' := fun {u v} hadj ↦ by
        rw [SimpleGraph.EdgeLabeling.labelGraph_adj] at hadj
        obtain ⟨hG', hcol⟩ := hadj
        apply (φ i).map_rel
        rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
        exact ⟨e.symm.map_rel_iff.mpr hG', hcol⟩ }
  exact ⟨C', φ', fun i v ↦ by simpa [φ', e.symm_apply_eq] using hzero i (e.symm v)⟩

/-- Permuting the color indices of a rooted bracelet decomposition. -/
theorem HasRootedBraceletDecomp.perm {V : Type*} {G : SimpleGraph V} {O : V} {r k : ℕ}
    {n : Fin k → ℕ} (e : Fin k ≃ Fin k) (h : HasRootedBraceletDecomp G O r n) :
    HasRootedBraceletDecomp G O r (n ∘ e) := by
  obtain ⟨C, φ, hzero⟩ := h
  let C' : G.EdgeLabeling (Fin k) := C.compRight e.symm
  let φ' : ∀ i : Fin k, C'.labelGraph i →g braceletGraph r (n (e i)) := fun i ↦
    { toFun := fun v ↦ φ (e i) v
      map_rel' := fun {u v} hadj ↦ by
        rw [SimpleGraph.EdgeLabeling.labelGraph_adj] at hadj
        obtain ⟨hG, hcol⟩ := hadj
        apply (φ (e i)).map_rel
        rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
        refine ⟨hG, ?_⟩
        simp only [C', SimpleGraph.EdgeLabeling.compRight_apply] at hcol
        exact e.symm_apply_eq.mp hcol }
  exact ⟨C', φ', fun i v ↦ hzero (e i) v⟩

/-- Base case: `K_{r + 1}` admits an `(r; 1)`-rooted bracelet decomposition. -/
theorem hasRootedBraceletDecomp_one (r : ℕ) :
    HasRootedBraceletDecomp (⊤ : SimpleGraph (Fin (r + 1))) 0 r (fun _ : Fin 1 ↦ 1) := by
  let C : SimpleGraph.TopEdgeLabeling (Fin (r + 1)) (Fin 1) := fun _ ↦ 0
  let φ : ∀ i : Fin 1, C.labelGraph i →g braceletGraph r 1 := fun _ ↦
    { toFun := fun v ↦ (braceletGraph_one_iso_top r).symm v
      map_rel' := fun hadj ↦ (braceletGraph_one_iso_top r).symm.map_rel_iff.mpr
        (SimpleGraph.EdgeLabeling.labelGraph_le C hadj) }
  refine ⟨C, φ, fun i v ↦ ?_⟩
  rw [Fin.ext_iff, Fin.ext_iff]
  change ((braceletGraph_one_iso_top r).symm v).1 = (0 : Fin (r * 1 + 1)).1 ↔ v.1 = 0
  simp

end RootedBraceletDecomp

/-! ### 2. Inductive Blowup Construction -/

section Blowup

private def copyIdx (r k : ℕ) (hr : 0 < r) (v : Fin (r ^ (k + 1) + 1)) : Fin r :=
  ⟨((v.1 - 1) / r ^ k) % r, Nat.mod_lt _ hr⟩

private def baseVert (r k : ℕ) (hr : 0 < r) (v : Fin (r ^ (k + 1) + 1)) : Fin (r ^ k + 1) :=
  if v = 0 then 0
  else ⟨(v.1 - 1) % r ^ k + 1, Nat.succ_lt_succ (Nat.mod_lt _ (Nat.pow_pos hr))⟩

private lemma baseVert_zero {r k : ℕ} (hr : 0 < r) : baseVert r k hr 0 = 0 := by
  simp [baseVert]

private lemma baseVert_ne_zero {r k : ℕ} (hr : 0 < r) {v : Fin (r ^ (k + 1) + 1)}
    (hv : v ≠ 0) : baseVert r k hr v ≠ 0 := by
  simp [baseVert, hv, Fin.ext_iff]

private lemma baseVert_eq_zero_iff {r k : ℕ} (hr : 0 < r) (v : Fin (r ^ (k + 1) + 1)) :
    baseVert r k hr v = 0 ↔ v = 0 := by
  by_cases hv : v = 0
  · simp [hv, baseVert_zero]
  · simp [hv, baseVert_ne_zero hr hv]

private lemma copyIdx_val_of_ne_zero {r k : ℕ} (hr : 0 < r) {v : Fin (r ^ (k + 1) + 1)}
    (hv : v ≠ 0) : (copyIdx r k hr v).1 = (v.1 - 1) / r ^ k := by
  have hv1 : 1 ≤ v.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hv)
  have hv2 : v.1 ≤ r ^ (k + 1) := Nat.lt_succ_iff.mp v.isLt
  have hlt : v.1 - 1 < r * r ^ k := by rw [Nat.mul_comm, ← pow_succ]; omega
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos hr)).mpr hlt)

private lemma eq_of_copyIdx_eq_of_baseVert_eq {r k : ℕ} (hr : 0 < r)
    {v w : Fin (r ^ (k + 1) + 1)} (hv : v ≠ 0) (hw : w ≠ 0)
    (hc : copyIdx r k hr v = copyIdx r k hr w)
    (hb : baseVert r k hr v = baseVert r k hr w) : v = w := by
  have hdv : (v.1 - 1) / r ^ k = (w.1 - 1) / r ^ k := by
    simpa [copyIdx_val_of_ne_zero hr hv, copyIdx_val_of_ne_zero hr hw] using congrArg Fin.val hc
  have hbv : (v.1 - 1) % r ^ k = (w.1 - 1) % r ^ k := by
    have := congrArg Fin.val hb
    simp only [baseVert, hv, hw, ↓reduceIte] at this
    omega
  have hv1 : 1 ≤ v.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hv)
  have hw1 : 1 ≤ w.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw)
  have hv_dm := Nat.div_add_mod' (v.1 - 1) (r ^ k)
  have hw_dm := Nat.div_add_mod' (w.1 - 1) (r ^ k)
  rw [hdv, hbv] at hv_dm
  exact Fin.ext (by omega)

private def beadIdx (r w : ℕ) : ℕ :=
  2 * (w / r) + if w % r = 0 then 0 else 1

private lemma beadIdx_pos_and_le {r n₁ w : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n₁)
    (hw1 : 1 ≤ w) (hw2 : w ≤ r * n₁) :
    1 ≤ beadIdx r w ∧ beadIdx r w ≤ 2 * n₁ := by
  have hrpos : 0 < r := by omega
  rcases eq_or_lt_of_le hw2 with rfl | hlt
  · simp [beadIdx, Nat.mul_div_right n₁ hrpos, Nat.mul_mod_right]; omega
  · have hd : w / r < n₁ := (Nat.div_lt_iff_lt_mul hrpos).mpr (by simpa [Nat.mul_comm] using hlt)
    by_cases hmod : w % r = 0
    · have hd_pos : 1 ≤ w / r := by
        by_contra h0
        have hdiv0 : w / r = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
        have hdm := Nat.div_add_mod w r
        rw [hdiv0, mul_zero, zero_add, hmod] at hdm
        omega
      simp only [beadIdx, hmod, ↓reduceIte, add_zero]; omega
    · simp only [beadIdx, hmod, ↓reduceIte]; omega

private lemma beadIdx_of_mem_open_block {r w m : ℕ} (hr : 0 < r)
    (hw1 : m * r < w) (hw2 : w < (m + 1) * r) :
    beadIdx r w = 2 * m + 1 := by
  let a := w - m * r
  have hsr : (m + 1) * r = m * r + r := Nat.add_mul m 1 r |>.trans (by simp)
  have hrm : r * m = m * r := Nat.mul_comm r m
  have ha2 : a < r := by omega
  have hwa : w = a + r * m := by omega
  have hdiv : w / r = m := by
    rw [hwa, Nat.add_mul_div_left a m hr, Nat.div_eq_of_lt ha2, zero_add]
  have hmod : w % r = a := by
    rw [hwa, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha2]
  have ha0 : w % r ≠ 0 := by omega
  simp [beadIdx, hdiv, ha0]

private lemma beadIdx_of_mul {r k : ℕ} (hr : 0 < r) : beadIdx r (k * r) = 2 * k := by
  simp [beadIdx, Nat.mul_div_left k hr, Nat.mul_mod_left]

private def recolorDir (r n₁ : ℕ) (i j : Fin r) (a b : Fin (r * n₁ + 1)) : Prop :=
  (a.1 = 0 ∧ ((j.1 = 0 ∧ 1 ≤ b.1 ∧ b.1 < r) ∨ (j.1 ≠ 0 ∧ b.1 = r * n₁))) ∨
  (i ≠ j ∧ ∃ m < n₁, m * r < a.1 ∧ a.1 < (m + 1) * r ∧
    m * r < b.1 ∧ b.1 < (m + 1) * r) ∨
  (i.1 = 0 ∧ j.1 ≠ 0 ∧ ∃ m < n₁,
    m * r < b.1 ∧ b.1 < (m + 1) * r ∧ a.1 = (m + 1) * r) ∨
  (i.1 = 0 ∧ j.1 ≠ 0 ∧ ∃ m < n₁,
    m * r < a.1 ∧ a.1 < (m + 1) * r ∧ b.1 = m * r ∧ b.1 ≠ 0)

private def recolorRed {r k n₁ : ℕ} (hr : 0 < r) (φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1))
    (v w : Fin (r ^ (k + 1) + 1)) : Prop :=
  recolorDir r n₁ (copyIdx r k hr v) (copyIdx r k hr w)
    (φ₀ (baseVert r k hr v)) (φ₀ (baseVert r k hr w)) ∨
  recolorDir r n₁ (copyIdx r k hr w) (copyIdx r k hr v)
    (φ₀ (baseVert r k hr w)) (φ₀ (baseVert r k hr v))

private lemma recolorRed_symm {r k n₁ : ℕ} (hr : 0 < r)
    (φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)) (v w : Fin (r ^ (k + 1) + 1)) :
    recolorRed hr φ₀ w v ↔ recolorRed hr φ₀ v w :=
  or_comm

private def blueMap {r k n₁ : ℕ} (hr : 0 < r) (φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1))
    (v : Fin (r ^ (k + 1) + 1)) : Fin (r * (n₁ + 1) + 1) :=
  if v = 0 then 0
  else if (copyIdx r k hr v).1 = 0 then
    ⟨(φ₀ (baseVert r k hr v)).1 + r, by
      have h := (φ₀ (baseVert r k hr v)).isLt
      rw [Nat.mul_add, mul_one]; omega⟩
  else
    ⟨(φ₀ (baseVert r k hr v)).1, by
      have h := (φ₀ (baseVert r k hr v)).isLt
      rw [Nat.mul_add, mul_one]; omega⟩

private lemma blueMap_zero {r k n₁ : ℕ} (hr : 0 < r) (φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)) :
    blueMap hr φ₀ 0 = 0 := by simp [blueMap]

private lemma blueMap_val_copy_zero {r k n₁ : ℕ} (hr : 0 < r)
    (φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)) {v : Fin (r ^ (k + 1) + 1)} (hv : v ≠ 0)
    (hi : (copyIdx r k hr v).1 = 0) :
    (blueMap hr φ₀ v).1 = (φ₀ (baseVert r k hr v)).1 + r := by
  simp [blueMap, hv, hi]

private lemma blueMap_val_copy_ne {r k n₁ : ℕ} (hr : 0 < r)
    (φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)) {v : Fin (r ^ (k + 1) + 1)} (hv : v ≠ 0)
    (hi : (copyIdx r k hr v).1 ≠ 0) :
    (blueMap hr φ₀ v).1 = (φ₀ (baseVert r k hr v)).1 := by
  simp [blueMap, hv, hi]

private lemma blueMap_eq_zero_iff {r k n₁ : ℕ} (hr : 0 < r)
    {φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)}
    (hzero : ∀ x, φ₀ x = 0 ↔ x = 0) (v : Fin (r ^ (k + 1) + 1)) :
    blueMap hr φ₀ v = 0 ↔ v = 0 := by
  by_cases hv : v = 0
  · simp [blueMap_zero, hv]
  · have hb : baseVert r k hr v ≠ 0 := baseVert_ne_zero hr hv
    have hφ : (φ₀ (baseVert r k hr v)).1 ≠ 0 :=
      Fin.val_ne_of_ne (fun h ↦ hb ((hzero _).mp h))
    rw [Fin.ext_iff, Fin.val_zero]
    by_cases hi : (copyIdx r k hr v).1 = 0
    · rw [blueMap_val_copy_zero hr φ₀ hv hi]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h hv⟩
    · rw [blueMap_val_copy_ne hr φ₀ hv hi]; exact ⟨fun h ↦ absurd h hφ, fun h ↦ absurd h hv⟩

private lemma blueMap_adj_zero {r k n₁ : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n₁)
    {φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)} (hzero : ∀ x, φ₀ x = 0 ↔ x = 0)
    {w : Fin (r ^ (k + 1) + 1)} (hw : w ≠ 0)
    (hadj : (braceletGraph r n₁).Adj 0 (φ₀ (baseVert r k (by omega) w)))
    (hnot : ¬ recolorRed (by omega) φ₀ 0 w) :
    (braceletGraph r (n₁ + 1)).Adj (blueMap (by omega) φ₀ 0) (blueMap (by omega) φ₀ w) := by
  have hrpos : 0 < r := by omega
  rw [blueMap_zero, braceletGraph_adj_zero_iff hr (by omega)]
  rw [braceletGraph_adj_zero_iff hr hn] at hadj
  have hφ0 : φ₀ (baseVert r k hrpos 0) = 0 := (hzero _).mpr (baseVert_zero hrpos)
  have hnd : ¬ recolorDir r n₁ (copyIdx r k hrpos 0) (copyIdx r k hrpos w)
      (φ₀ (baseVert r k hrpos 0)) (φ₀ (baseVert r k hrpos w)) := fun h ↦ hnot (Or.inl h)
  by_cases hj : (copyIdx r k hrpos w).1 = 0
  · have hbw : (φ₀ (baseVert r k hrpos w)).1 = r * n₁ := by
      rcases hadj with hsmall | hbig
      · exact absurd (Or.inl ⟨congrArg Fin.val hφ0, Or.inl ⟨hj, hsmall⟩⟩) hnd
      · exact hbig
    right; rw [blueMap_val_copy_zero hrpos φ₀ hw hj, hbw, Nat.mul_add, mul_one]
  · have hbw : 1 ≤ (φ₀ (baseVert r k hrpos w)).1 ∧ (φ₀ (baseVert r k hrpos w)).1 < r := by
      rcases hadj with hsmall | hbig
      · exact hsmall
      · exact absurd (Or.inl ⟨congrArg Fin.val hφ0, Or.inr ⟨hj, hbig⟩⟩) hnd
    left; rw [blueMap_val_copy_ne hrpos φ₀ hw hj]; exact hbw

private lemma blueMap_adj_ne_zero {r k n₁ : ℕ} (hr : 2 ≤ r)
    {φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)} (hzero : ∀ x, φ₀ x = 0 ↔ x = 0)
    {v w : Fin (r ^ (k + 1) + 1)} (hv : v ≠ 0) (hw : w ≠ 0)
    (hadj : (braceletGraph r n₁).Adj (φ₀ (baseVert r k (by omega) v))
      (φ₀ (baseVert r k (by omega) w)))
    (hnot : ¬ recolorRed (by omega) φ₀ v w) :
    (braceletGraph r (n₁ + 1)).Adj (blueMap (by omega) φ₀ v) (blueMap (by omega) φ₀ w) := by
  have hrpos : 0 < r := by omega
  have hφv : φ₀ (baseVert r k hrpos v) ≠ 0 :=
    fun h ↦ baseVert_ne_zero hrpos hv ((hzero _).mp h)
  have hφw : φ₀ (baseVert r k hrpos w) ≠ 0 :=
    fun h ↦ baseVert_ne_zero hrpos hw ((hzero _).mp h)
  by_cases hi : (copyIdx r k hrpos v).1 = 0 <;> by_cases hj : (copyIdx r k hrpos w).1 = 0
  · exact braceletGraph_adj_shift hφv hφw
      (blueMap_val_copy_zero hrpos φ₀ hv hi) (blueMap_val_copy_zero hrpos φ₀ hw hj) hadj
  · have hnd : ¬ recolorDir r n₁ (copyIdx r k hrpos v) (copyIdx r k hrpos w)
        (φ₀ (baseVert r k hrpos v)) (φ₀ (baseVert r k hrpos w)) := fun h ↦ hnot (Or.inl h)
    rcases braceletGraph_adj_ne_zero_cases hφv hφw hadj with
      ⟨m, hm, ⟨h1, h2, h3, h4, _⟩ | ⟨ha, hb1, hb2⟩ | ⟨ha1, ha2, hb⟩ |
        ⟨ha, hb1, hb2⟩ | ⟨ha1, ha2, hb⟩⟩
    · exact absurd (Or.inr (Or.inl ⟨Fin.ne_of_val_ne (by omega), m, hm, h1, h2, h3, h4⟩)) hnd
    · refine braceletGraph_adj_of_block_right (Nat.lt_succ_of_lt hm) ?_ ?_ ?_
      · rw [blueMap_val_copy_zero hrpos φ₀ hv hi, ha, Nat.add_mul, one_mul]
      · rw [blueMap_val_copy_ne hrpos φ₀ hw hj]; exact hb1
      · rw [blueMap_val_copy_ne hrpos φ₀ hw hj]; exact hb2
    · have hb0 : (φ₀ (baseVert r k hrpos w)).1 ≠ 0 := Fin.val_ne_of_ne hφw
      exact absurd (Or.inr (Or.inr (Or.inr ⟨hi, hj, m, hm, ha1, ha2, hb, hb0⟩))) hnd
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨hi, hj, m, hm, hb1, hb2, ha⟩))) hnd
    · refine (braceletGraph_adj_of_block_left (m := m + 1) (Nat.succ_lt_succ hm) ?_ ?_ ?_).symm
      · rw [blueMap_val_copy_ne hrpos φ₀ hw hj, hb]
      · rw [blueMap_val_copy_zero hrpos φ₀ hv hi, Nat.add_mul, one_mul]
        exact Nat.add_lt_add_right ha1 r
      · rw [blueMap_val_copy_zero hrpos φ₀ hv hi, Nat.add_mul (m + 1) 1 r, Nat.add_mul m 1 r,
          one_mul] at *
        omega
  · have hnd : ¬ recolorDir r n₁ (copyIdx r k hrpos w) (copyIdx r k hrpos v)
        (φ₀ (baseVert r k hrpos w)) (φ₀ (baseVert r k hrpos v)) := fun h ↦ hnot (Or.inr h)
    rcases braceletGraph_adj_ne_zero_cases hφw hφv hadj.symm with
      ⟨m, hm, ⟨h1, h2, h3, h4, _⟩ | ⟨hb, ha1, ha2⟩ | ⟨hb1, hb2, ha⟩ |
        ⟨hb, ha1, ha2⟩ | ⟨hb1, hb2, ha⟩⟩
    · exact absurd (Or.inr (Or.inl ⟨Fin.ne_of_val_ne (by omega), m, hm, h1, h2, h3, h4⟩)) hnd
    · refine (braceletGraph_adj_of_block_right (Nat.lt_succ_of_lt hm) ?_ ?_ ?_).symm
      · rw [blueMap_val_copy_zero hrpos φ₀ hw hj, hb, Nat.add_mul, one_mul]
      · rw [blueMap_val_copy_ne hrpos φ₀ hv hi]; exact ha1
      · rw [blueMap_val_copy_ne hrpos φ₀ hv hi]; exact ha2
    · have ha0 : (φ₀ (baseVert r k hrpos v)).1 ≠ 0 := Fin.val_ne_of_ne hφv
      exact absurd (Or.inr (Or.inr (Or.inr ⟨hj, hi, m, hm, hb1, hb2, ha, ha0⟩))) hnd
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨hj, hi, m, hm, ha1, ha2, hb⟩))) hnd
    · refine braceletGraph_adj_of_block_left (m := m + 1) (Nat.succ_lt_succ hm) ?_ ?_ ?_
      · rw [blueMap_val_copy_ne hrpos φ₀ hv hi, ha]
      · rw [blueMap_val_copy_zero hrpos φ₀ hw hj, Nat.add_mul, one_mul]
        exact Nat.add_lt_add_right hb1 r
      · rw [blueMap_val_copy_zero hrpos φ₀ hw hj, Nat.add_mul (m + 1) 1 r, Nat.add_mul m 1 r,
          one_mul] at *
        omega
  · rw [braceletGraph_adj_iff_of_ne_zero hφv hφw] at hadj
    rcases hadj with ⟨hne, m, hm, h1, h2, h3, h4, hnot_end⟩
    have hv' := blueMap_val_copy_ne hrpos φ₀ hv hi
    have hw' := blueMap_val_copy_ne hrpos φ₀ hw hj
    refine braceletGraph_adj_of_block (Nat.lt_succ_of_lt hm)
      (Fin.ne_of_val_ne (by rw [hv', hw']; exact Fin.val_ne_of_ne hne))
      (by rw [hv']; exact h1) (by rw [hv']; exact h2)
      (by rw [hw']; exact h3) (by rw [hw']; exact h4)
      (by rw [hv', hw']; exact hnot_end)

private lemma beadIdx_pos_of_ne_zero {r k n₁ : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n₁)
    {φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)} (hzero : ∀ x, φ₀ x = 0 ↔ x = 0)
    {v : Fin (r ^ (k + 1) + 1)} (hv : v ≠ 0) :
    1 ≤ beadIdx r (φ₀ (baseVert r k (by omega) v)).1 ∧
      beadIdx r (φ₀ (baseVert r k (by omega) v)).1 ≤ 2 * n₁ := by
  have hrpos : 0 < r := by omega
  have hφ : φ₀ (baseVert r k hrpos v) ≠ 0 := fun h ↦ baseVert_ne_zero hrpos hv ((hzero _).mp h)
  exact beadIdx_pos_and_le hr hn (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hφ))
    (Nat.lt_succ_iff.mp (φ₀ (baseVert r k hrpos v)).isLt)

private def redMap {r k n₁ : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n₁)
    {φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)} (hzero : ∀ x, φ₀ x = 0 ↔ x = 0)
    (v : Fin (r ^ (k + 1) + 1)) : Fin (r * (2 * n₁) + 1) :=
  let hrpos : 0 < r := by omega
  if hv : v = 0 then 0
  else
    let m := 2 * n₁ - beadIdx r (φ₀ (baseVert r k hrpos v)).1
    if (copyIdx r k hrpos v).1 = 0 then
      ⟨(m + 1) * r, by
        have hb := (beadIdx_pos_of_ne_zero hr hn hzero hv).1
        have hm : m + 1 ≤ 2 * n₁ := by omega
        have hmul := Nat.mul_le_mul_right r hm
        rw [Nat.mul_comm (2 * n₁) r] at hmul
        omega⟩
    else
      ⟨m * r + (copyIdx r k hrpos v).1, by
        have hb := (beadIdx_pos_of_ne_zero hr hn hzero hv).1
        have hc := (copyIdx r k hrpos v).isLt
        have hm : m + 1 ≤ 2 * n₁ := by omega
        have hmul := Nat.mul_le_mul_right r hm
        rw [Nat.add_mul, one_mul, Nat.mul_comm (2 * n₁) r] at hmul
        omega⟩

private lemma redMap_zero {r k n₁ : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n₁)
    {φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)} (hzero : ∀ x, φ₀ x = 0 ↔ x = 0) :
    redMap hr hn hzero 0 = 0 := by simp [redMap]

private lemma redMap_val_copy_zero {r k n₁ : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n₁)
    {φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)} (hzero : ∀ x, φ₀ x = 0 ↔ x = 0)
    {v : Fin (r ^ (k + 1) + 1)} (hv : v ≠ 0)
    (hi : (copyIdx r k (by omega) v).1 = 0) :
    (redMap hr hn hzero v).1 =
      (2 * n₁ - beadIdx r (φ₀ (baseVert r k (by omega) v)).1 + 1) * r := by
  simp only [redMap, hv, ↓reduceDIte, hi, ↓reduceIte]

private lemma redMap_val_copy_ne {r k n₁ : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n₁)
    {φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)} (hzero : ∀ x, φ₀ x = 0 ↔ x = 0)
    {v : Fin (r ^ (k + 1) + 1)} (hv : v ≠ 0)
    (hi : (copyIdx r k (by omega) v).1 ≠ 0) :
    (redMap hr hn hzero v).1 =
      (2 * n₁ - beadIdx r (φ₀ (baseVert r k (by omega) v)).1) * r +
        (copyIdx r k (by omega) v).1 := by
  simp only [redMap, hv, ↓reduceDIte, hi, ↓reduceIte]

private lemma redMap_eq_zero_iff {r k n₁ : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n₁)
    {φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)} (hzero : ∀ x, φ₀ x = 0 ↔ x = 0)
    (v : Fin (r ^ (k + 1) + 1)) :
    redMap hr hn hzero v = 0 ↔ v = 0 := by
  by_cases hv : v = 0
  · simp [redMap_zero hr hn hzero, hv]
  · have hrpos : 0 < r := by omega
    rw [Fin.ext_iff, Fin.val_zero]
    by_cases hi : (copyIdx r k hrpos v).1 = 0
    · rw [redMap_val_copy_zero hr hn hzero hv hi]
      have hpos : 0 < (2 * n₁ - beadIdx r (φ₀ (baseVert r k hrpos v)).1 + 1) * r :=
        Nat.mul_pos (Nat.succ_pos _) hrpos
      exact ⟨fun h ↦ by omega, fun h ↦ absurd h hv⟩
    · rw [redMap_val_copy_ne hr hn hzero hv hi]
      exact ⟨fun h ↦ by omega, fun h ↦ absurd h hv⟩

private lemma redMap_adj_same_block {r k n₁ : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n₁)
    {φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)} (hzero : ∀ x, φ₀ x = 0 ↔ x = 0)
    {v w : Fin (r ^ (k + 1) + 1)} (hv : v ≠ 0) (hw : w ≠ 0)
    (hci : copyIdx r k (by omega) v ≠ copyIdx r k (by omega) w)
    (hbw : beadIdx r (φ₀ (baseVert r k (by omega) v)).1 =
      beadIdx r (φ₀ (baseVert r k (by omega) w)).1) :
    (braceletGraph r (2 * n₁)).Adj (redMap hr hn hzero v) (redMap hr hn hzero w) := by
  have hrpos : 0 < r := by omega
  have hbv := (beadIdx_pos_of_ne_zero hr hn hzero hv).1
  set m := 2 * n₁ - beadIdx r (φ₀ (baseVert r k hrpos v)).1
  have hm : m < 2 * n₁ := by omega
  have hm_w : 2 * n₁ - beadIdx r (φ₀ (baseVert r k hrpos w)).1 = m := by rw [← hbw]
  have hne_i : (copyIdx r k hrpos v).1 ≠ (copyIdx r k hrpos w).1 := Fin.val_ne_of_ne hci
  have hlt_v := (copyIdx r k hrpos v).isLt
  have hlt_w := (copyIdx r k hrpos w).isLt
  have hci_pos_of_ne : ∀ {z : Fin (r ^ (k + 1) + 1)}, (copyIdx r k hrpos z).1 ≠ 0 →
      0 < (copyIdx r k hrpos z).1 := fun hz ↦ Nat.pos_of_ne_zero hz
  by_cases hi : (copyIdx r k hrpos v).1 = 0 <;> by_cases hj : (copyIdx r k hrpos w).1 = 0
  · exact absurd (hi.trans hj.symm) hne_i
  · have hv' := redMap_val_copy_zero hr hn hzero hv hi
    have hw' := redMap_val_copy_ne hr hn hzero hw hj
    change (redMap hr hn hzero v).1 = (m + 1) * r at hv'
    rw [hm_w] at hw'
    have hj_pos := hci_pos_of_ne hj
    exact braceletGraph_adj_of_block_right hm hv' (by rw [hw']; omega)
      (by rw [hw', Nat.add_mul, one_mul]; omega)
  · have hv' := redMap_val_copy_ne hr hn hzero hv hi
    have hw' := redMap_val_copy_zero hr hn hzero hw hj
    change (redMap hr hn hzero v).1 = m * r + (copyIdx r k hrpos v).1 at hv'
    rw [hm_w] at hw'
    have hi_pos := hci_pos_of_ne hi
    exact (braceletGraph_adj_of_block_right hm hw' (by rw [hv']; omega)
      (by rw [hv', Nat.add_mul, one_mul]; omega)).symm
  · have hv' := redMap_val_copy_ne hr hn hzero hv hi
    have hw' := redMap_val_copy_ne hr hn hzero hw hj
    change (redMap hr hn hzero v).1 = m * r + (copyIdx r k hrpos v).1 at hv'
    rw [hm_w] at hw'
    have hi_pos := hci_pos_of_ne hi
    have hj_pos := hci_pos_of_ne hj
    exact braceletGraph_adj_of_block_interior hm
      (Fin.ne_of_val_ne (by rw [hv', hw']; omega))
      (by rw [hv']; omega) (by rw [hv', Nat.add_mul, one_mul]; omega)
      (by rw [hw']; omega) (by rw [hw', Nat.add_mul, one_mul]; omega)

private lemma redMap_adj_of_dir {r k n₁ : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n₁)
    {φ₀ : Fin (r ^ k + 1) → Fin (r * n₁ + 1)} (hzero : ∀ x, φ₀ x = 0 ↔ x = 0)
    {v w : Fin (r ^ (k + 1) + 1)} (hvw : v ≠ w)
    (hdir : recolorDir r n₁ (copyIdx r k (by omega) v) (copyIdx r k (by omega) w)
      (φ₀ (baseVert r k (by omega) v)) (φ₀ (baseVert r k (by omega) w))) :
    (braceletGraph r (2 * n₁)).Adj (redMap hr hn hzero v) (redMap hr hn hzero w) := by
  have hrpos : 0 < r := by omega
  rcases hdir with ⟨ha0, h0case⟩ | ⟨hij, m, hm, ha1, ha2, hb1, hb2⟩ |
      ⟨hi, hj, m, hm, hb1, hb2, ha⟩ | ⟨hi, hj, m, hm, ha1, ha2, hb, hb0⟩
  · have hv : v = 0 := (baseVert_eq_zero_iff hrpos v).mp ((hzero _).mp (Fin.ext ha0))
    have hw : w ≠ 0 := by subst hv; exact hvw.symm
    rw [hv, redMap_zero hr hn hzero]
    rcases h0case with ⟨hj, hb1, hb2⟩ | ⟨hj, hbn⟩
    · have hbi : beadIdx r (φ₀ (baseVert r k hrpos w)).1 = 1 :=
        beadIdx_of_mem_open_block hrpos (m := 0) (by rw [zero_mul]; omega)
          (by rw [zero_add, one_mul]; exact hb2)
      have hred_w : (redMap hr hn hzero w).1 = r * (2 * n₁) := by
        rw [redMap_val_copy_zero hr hn hzero hw hj, hbi,
          Nat.sub_add_cancel (by omega), Nat.mul_comm]
      exact braceletGraph_adj_of_ends hr (by omega) (Or.inl ⟨rfl, hred_w⟩)
    · have hbi : beadIdx r (φ₀ (baseVert r k hrpos w)).1 = 2 * n₁ := by
        rw [hbn, Nat.mul_comm r n₁]; exact beadIdx_of_mul hrpos
      have hlt_j : (copyIdx r k hrpos w).1 < r := (copyIdx r k hrpos w).isLt
      have hred_w : 1 ≤ (redMap hr hn hzero w).1 ∧ (redMap hr hn hzero w).1 < r := by
        rw [redMap_val_copy_ne hr hn hzero hw hj, hbi, Nat.sub_self, zero_mul, zero_add]; omega
      exact (braceletGraph_adj_zero_iff hr (by omega) _).mpr (Or.inl hred_w)
  · have ha_ne : φ₀ (baseVert r k hrpos v) ≠ 0 :=
      Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega)
    have hb_ne : φ₀ (baseVert r k hrpos w) ≠ 0 :=
      Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega)
    have hv : v ≠ 0 := (baseVert_eq_zero_iff hrpos v).not.mp fun h ↦ ha_ne ((hzero _).mpr h)
    have hw : w ≠ 0 := (baseVert_eq_zero_iff hrpos w).not.mp fun h ↦ hb_ne ((hzero _).mpr h)
    have hba := beadIdx_of_mem_open_block hrpos ha1 ha2
    have hbb := beadIdx_of_mem_open_block hrpos hb1 hb2
    exact redMap_adj_same_block hr hn hzero hv hw hij (hba.trans hbb.symm)
  · have ha_ne : φ₀ (baseVert r k hrpos v) ≠ 0 :=
      Fin.ne_of_val_ne (by
        rw [Fin.val_zero, ha]
        exact Nat.mul_ne_zero (Nat.succ_ne_zero m) hrpos.ne')
    have hb_ne : φ₀ (baseVert r k hrpos w) ≠ 0 :=
      Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega)
    have hv : v ≠ 0 := (baseVert_eq_zero_iff hrpos v).not.mp fun h ↦ ha_ne ((hzero _).mpr h)
    have hw : w ≠ 0 := (baseVert_eq_zero_iff hrpos w).not.mp fun h ↦ hb_ne ((hzero _).mpr h)
    have hba : beadIdx r (φ₀ (baseVert r k hrpos v)).1 = 2 * m + 2 := by
      rw [ha]; simpa [Nat.mul_add] using beadIdx_of_mul (r := r) (k := m + 1) hrpos
    have hbb := beadIdx_of_mem_open_block hrpos hb1 hb2
    let M := 2 * n₁ - (2 * m + 1)
    have hv' : (redMap hr hn hzero v).1 = M * r := by
      rw [redMap_val_copy_zero hr hn hzero hv hi, hba,
        show 2 * n₁ - (2 * m + 2) + 1 = M by omega]
    have hw' : (redMap hr hn hzero w).1 = M * r + (copyIdx r k hrpos w).1 := by
      rw [redMap_val_copy_ne hr hn hzero hw hj, hbb]
    have hlt_j := (copyIdx r k hrpos w).isLt
    have hj_pos : 0 < (copyIdx r k hrpos w).1 := Nat.pos_of_ne_zero hj
    exact braceletGraph_adj_of_block_left (m := M) (by omega) hv' (by rw [hw']; omega)
      (by rw [hw', Nat.add_mul, one_mul]; omega)
  · have ha_ne : φ₀ (baseVert r k hrpos v) ≠ 0 :=
      Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega)
    have hb_ne : φ₀ (baseVert r k hrpos w) ≠ 0 := Fin.ne_of_val_ne hb0
    have hv : v ≠ 0 := (baseVert_eq_zero_iff hrpos v).not.mp fun h ↦ ha_ne ((hzero _).mpr h)
    have hw : w ≠ 0 := (baseVert_eq_zero_iff hrpos w).not.mp fun h ↦ hb_ne ((hzero _).mpr h)
    have hm_pos : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, zero_mul] at hb; exact hb0 hb
    have hba := beadIdx_of_mem_open_block hrpos ha1 ha2
    have hbb : beadIdx r (φ₀ (baseVert r k hrpos w)).1 = 2 * m := by
      rw [hb]; exact beadIdx_of_mul hrpos
    let M := 2 * n₁ - 2 * m
    have hv' : (redMap hr hn hzero v).1 = M * r := by
      rw [redMap_val_copy_zero hr hn hzero hv hi, hba,
        show 2 * n₁ - (2 * m + 1) + 1 = M by omega]
    have hw' : (redMap hr hn hzero w).1 = M * r + (copyIdx r k hrpos w).1 := by
      rw [redMap_val_copy_ne hr hn hzero hw hj, hbb]
    have hlt_j := (copyIdx r k hrpos w).isLt
    have hj_pos : 0 < (copyIdx r k hrpos w).1 := Nat.pos_of_ne_zero hj
    exact braceletGraph_adj_of_block_left (m := M) (by omega) hv' (by rw [hw']; omega)
      (by rw [hw', Nat.add_mul, one_mul]; omega)

private lemma braceletGraph_adj_cast {r m m' : ℕ} (h : m = m')
    {u v : Fin (r * m + 1)} (hadj : (braceletGraph r m).Adj u v) :
    (braceletGraph r m').Adj (u.cast (by subst h; rfl)) (v.cast (by subst h; rfl)) := by
  subst h; exact hadj

/-- Inductive blowup lemma (`lem:induct`): if `K_{r^k + 1}` admits an `(r; n₁, ..., n_k)`-RBD
with all `n i ≥ 1`, then `K_{r^{k+1} + 1}` admits an `(r; n₁ + 1, n₂, ..., n_k, 2 * n₁)`-RBD. -/
theorem hasRootedBraceletDecomp_succ {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    {n : Fin k → ℕ} (hn : ∀ i, 1 ≤ n i)
    (h : HasRootedBraceletDecomp (⊤ : SimpleGraph (Fin (r ^ k + 1))) 0 r n) :
    HasRootedBraceletDecomp (⊤ : SimpleGraph (Fin (r ^ (k + 1) + 1))) 0 r
      (Fin.snoc (α := fun _ ↦ ℕ) (Function.update n ⟨0, hk⟩ (n ⟨0, hk⟩ + 1)) (2 * n ⟨0, hk⟩)) := by
  classical
  obtain ⟨C, φ, hzero⟩ := h
  have hrpos : 0 < r := by omega
  let φ₀ := φ ⟨0, hk⟩
  have hzero₀ : ∀ x, φ₀ x = 0 ↔ x = 0 := hzero ⟨0, hk⟩
  have hn0 : 1 ≤ n ⟨0, hk⟩ := hn ⟨0, hk⟩
  let C' : SimpleGraph.TopEdgeLabeling (Fin (r ^ (k + 1) + 1)) (Fin (k + 1)) :=
    SimpleGraph.EdgeLabeling.mk
      (fun v w _ ↦
        if hbw : baseVert r k hrpos v = baseVert r k hrpos w then Fin.last k
        else if C.get (baseVert r k hrpos v) (baseVert r k hrpos w) hbw = ⟨0, hk⟩ ∧
            recolorRed hrpos φ₀ v w then Fin.last k
        else (C.get (baseVert r k hrpos v) (baseVert r k hrpos w) hbw).castSucc)
      (fun v w _ ↦ by
        by_cases hbw : baseVert r k hrpos w = baseVert r k hrpos v
        · rw [dite_eq_left hbw, dite_eq_left hbw.symm]
        · have hbw' : baseVert r k hrpos v ≠ baseVert r k hrpos w := Ne.symm hbw
          rw [dite_eq_right hbw, dite_eq_right hbw',
            SimpleGraph.EdgeLabeling.get_comm (C := C) (baseVert r k hrpos v)
              (baseVert r k hrpos w) hbw,
            recolorRed_symm])
  let n' : Fin (k + 1) → ℕ :=
    Fin.snoc (α := fun _ ↦ ℕ) (Function.update n ⟨0, hk⟩ (n ⟨0, hk⟩ + 1)) (2 * n ⟨0, hk⟩)
  have hn'_zero : n ⟨0, hk⟩ + 1 = n' (⟨0, hk⟩ : Fin k).castSucc := by
    dsimp only [n']; rw [Fin.snoc_castSucc, Function.update_self]
  have hn'_ne : ∀ c : Fin k, c ≠ ⟨0, hk⟩ → n c = n' c.castSucc := fun c hc ↦ by
    dsimp only [n']; rw [Fin.snoc_castSucc, Function.update_of_ne hc]
  have hn'_last : 2 * n ⟨0, hk⟩ = n' (Fin.last k) := by
    dsimp only [n']; rw [Fin.snoc_last]
  let φ' : ∀ i : Fin (k + 1), C'.labelGraph i →g braceletGraph r (n' i) :=
    Fin.snoc
      (fun c ↦
        if hc : c = ⟨0, hk⟩ then
          { toFun := fun v ↦ (blueMap hrpos φ₀ v).cast (by subst hc; rw [hn'_zero])
            map_rel' := fun {v w} hadj ↦ by
              subst hc
              rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
              obtain ⟨hvw, hcol⟩ := hadj
              simp only [C', SimpleGraph.EdgeLabeling.get_mk] at hcol
              split_ifs at hcol with hbw hred
              · exfalso
                have : (Fin.last k).1 = (Fin.castSucc (⟨0, hk⟩ : Fin k)).1 :=
                  congrArg Fin.val hcol
                simp at this; omega
              · exfalso
                have : (Fin.last k).1 = (Fin.castSucc (⟨0, hk⟩ : Fin k)).1 :=
                  congrArg Fin.val hcol
                simp at this; omega
              · have hc_eq : C.get (baseVert r k hrpos v) (baseVert r k hrpos w) hbw =
                    ⟨0, hk⟩ := Fin.castSucc_injective k hcol
                have hC0 : (C.labelGraph ⟨0, hk⟩).Adj (baseVert r k hrpos v)
                    (baseVert r k hrpos w) :=
                  (SimpleGraph.TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hbw, hc_eq⟩
                have hφ_adj := (φ ⟨0, hk⟩).map_rel hC0
                have hnot : ¬ recolorRed hrpos φ₀ v w := fun hr_red ↦ hred ⟨hc_eq, hr_red⟩
                have hadj_b : (braceletGraph r (n ⟨0, hk⟩ + 1)).Adj
                    (blueMap hrpos φ₀ v) (blueMap hrpos φ₀ w) := by
                  by_cases hv : v = 0
                  · subst hv
                    rw [show φ ⟨0, hk⟩ (baseVert r k hrpos 0) = 0 from
                      (hzero₀ _).mpr (baseVert_zero hrpos)] at hφ_adj
                    exact blueMap_adj_zero hr hn0 hzero₀ (Ne.symm hvw) hφ_adj hnot
                  · by_cases hw : w = 0
                    · subst hw
                      rw [show φ ⟨0, hk⟩ (baseVert r k hrpos 0) = 0 from
                        (hzero₀ _).mpr (baseVert_zero hrpos)] at hφ_adj
                      exact (blueMap_adj_zero hr hn0 hzero₀ hv hφ_adj.symm
                        (by rwa [recolorRed_symm])).symm
                    · exact blueMap_adj_ne_zero hr hzero₀ hv hw hφ_adj hnot
                exact braceletGraph_adj_cast hn'_zero hadj_b }
        else
          { toFun := fun v ↦ (φ c (baseVert r k hrpos v)).cast (by rw [hn'_ne c hc])
            map_rel' := fun {v w} hadj ↦ by
              rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
              obtain ⟨_, hcol⟩ := hadj
              simp only [C', SimpleGraph.EdgeLabeling.get_mk] at hcol
              split_ifs at hcol with hbw _
              · exfalso
                have : (Fin.last k).1 = (c.castSucc).1 := congrArg Fin.val hcol
                simp only [Fin.val_last, Fin.val_castSucc] at this
                exact absurd this c.isLt.ne'
              · exfalso
                have : (Fin.last k).1 = (c.castSucc).1 := congrArg Fin.val hcol
                simp only [Fin.val_last, Fin.val_castSucc] at this
                exact absurd this c.isLt.ne'
              · have hc_eq : C.get (baseVert r k hrpos v) (baseVert r k hrpos w) hbw = c :=
                  Fin.castSucc_injective k hcol
                have hCc : (C.labelGraph c).Adj (baseVert r k hrpos v) (baseVert r k hrpos w) :=
                  (SimpleGraph.TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hbw, hc_eq⟩
                exact braceletGraph_adj_cast (hn'_ne c hc) ((φ c).map_rel hCc) })
      { toFun := fun v ↦ (redMap hr hn0 hzero₀ v).cast (by rw [hn'_last])
        map_rel' := fun {v w} hadj ↦ by
          rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
          obtain ⟨hvw, hcol⟩ := hadj
          simp only [C', SimpleGraph.EdgeLabeling.get_mk] at hcol
          have hadj_r : (braceletGraph r (2 * n ⟨0, hk⟩)).Adj
              (redMap hr hn0 hzero₀ v) (redMap hr hn0 hzero₀ w) := by
            split_ifs at hcol with hbw hred
            · have hv : v ≠ 0 := fun h ↦ by
                subst h; exact hvw ((baseVert_eq_zero_iff hrpos w).mp hbw.symm).symm
              have hw : w ≠ 0 := fun h ↦ by
                subst h; exact hvw ((baseVert_eq_zero_iff hrpos v).mp hbw)
              have hci : copyIdx r k hrpos v ≠ copyIdx r k hrpos w := fun h ↦
                hvw (eq_of_copyIdx_eq_of_baseVert_eq hrpos hv hw h hbw)
              exact redMap_adj_same_block hr hn0 hzero₀ hv hw hci (by rw [hbw])
            · rcases hred.2 with hdir | hdir
              · exact redMap_adj_of_dir hr hn0 hzero₀ hvw hdir
              · exact (redMap_adj_of_dir hr hn0 hzero₀ hvw.symm hdir).symm
            · exfalso
              have : (C.get (baseVert r k hrpos v) (baseVert r k hrpos w) hbw).1 = k :=
                congrArg Fin.val hcol
              exact (C.get _ _ _).isLt.ne this
          exact braceletGraph_adj_cast hn'_last hadj_r }
  refine ⟨C', φ', fun i v ↦ ?_⟩
  induction i using Fin.lastCases with
  | last =>
    simp only [φ', Fin.snoc_last]
    rw [← Fin.val_eq_zero_iff]
    change ((redMap hr hn0 hzero₀ v).cast (congrArg (fun x ↦ r * x + 1) hn'_last)).1 = 0 ↔ v = 0
    rw [Fin.val_cast, Fin.val_eq_zero_iff]
    exact redMap_eq_zero_iff hr hn0 hzero₀ v
  | cast c =>
    simp only [φ', Fin.snoc_castSucc]
    by_cases hc : c = ⟨0, hk⟩
    · subst hc
      simp only [↓reduceDIte]
      rw [← Fin.val_eq_zero_iff]
      change ((blueMap hrpos φ₀ v).cast (congrArg (fun x ↦ r * x + 1) hn'_zero)).1 = 0 ↔ v = 0
      rw [Fin.val_cast, Fin.val_eq_zero_iff]
      exact blueMap_eq_zero_iff hrpos hzero₀ v
    · simp only [hc, ↓reduceDIte]
      rw [← Fin.val_eq_zero_iff]
      change ((φ c (baseVert r k hrpos v)).cast (by rw [hn'_ne c hc])).1 = 0 ↔ v = 0
      rw [Fin.val_cast, Fin.val_eq_zero_iff, hzero c, baseVert_eq_zero_iff hrpos v]

end Blowup

end Papers.arxiv_2609_17773
