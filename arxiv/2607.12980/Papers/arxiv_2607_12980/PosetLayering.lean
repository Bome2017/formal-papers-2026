module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Marcelo
   Sales, "Even smaller universal posets", arXiv:2607.12980, https://arxiv.org/abs/2607.12980v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Antichain
public import Mathlib.Order.KrullDimension

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antichain Layering and Layer-Respecting Block Partition

Formalization of the antichain layering (`posetRank`, `antichainLayer`), layer-respecting linear
order $\prec$ (`layerOrdEquiv`), and consecutive `k`-block partition $W_1,\dots,W_k$
(`layerBlock`) from Section 4 of *Even smaller universal posets* (`arXiv:2607.12980` by József
Balogh, Ramon I. Garcia, and Marcelo Sales; `EvenSmallerUniversalPosets.tex` lines 464–480,
`\label{eq:sizeW_i}` and `\label{eq:star_property}`).
-/

public section

open Finset

namespace Papers.arxiv_2607_12980

/-! ### Section 4.1: Antichain Layering via `Order.height` -/

section AntichainLayering

/-- Zero-indexed rank of `a` in `(Fin n, inst)`, defined as `(Order.height a).toNat`. -/
noncomputable def posetRank {n : ℕ} (inst : PartialOrder (Fin n)) (a : Fin n) : ℕ :=
  (@Order.height (Fin n) inst.toPreorder a).toNat

lemma posetRank_def {n : ℕ} (inst : PartialOrder (Fin n)) (a : Fin n) :
    posetRank inst a = (@Order.height (Fin n) inst.toPreorder a).toNat := by simp [posetRank]

/-- Every element of a finite poset `(Fin n, inst)` has `Order.height` at most `n - 1`. -/
theorem height_le_sub_one {n : ℕ} (inst : PartialOrder (Fin n)) (a : Fin n) :
    @Order.height (Fin n) inst.toPreorder a ≤ ((n - 1 : ℕ) : ℕ∞) := by
  rw [@Order.height_le_iff (Fin n) inst.toPreorder]; intro p _
  have hinj : Function.Injective p :=
    @StrictMono.injective _ _ _ inst.toPreorder p (@LTSeries.strictMono (Fin n) inst.toPreorder p)
  have hcard : p.length + 1 ≤ n := by simpa using Fintype.card_le_of_injective p hinj
  exact Nat.cast_le.2 (by omega)

/-- Every element of `(Fin n, inst)` has strictly finite `Order.height`. -/
theorem height_lt_top_of_finite {n : ℕ} (inst : PartialOrder (Fin n)) (a : Fin n) :
    @Order.height (Fin n) inst.toPreorder a < ⊤ :=
  lt_of_le_of_lt (height_le_sub_one inst a) (ENat.natCast_lt_top _)

lemma natCast_posetRank {n : ℕ} (inst : PartialOrder (Fin n)) (a : Fin n) :
    (posetRank inst a : ℕ∞) = @Order.height (Fin n) inst.toPreorder a := by
  rw [posetRank_def]; exact ENat.natCast_toNat (height_lt_top_of_finite inst a).ne

/-- Every element of `(Fin n, inst)` has `posetRank` strictly less than `n`. -/
theorem posetRank_lt {n : ℕ} (inst : PartialOrder (Fin n)) (a : Fin n) :
    posetRank inst a < n := by
  rw [posetRank_def]
  have hle := ENat.toNat_le_of_le_natCast (height_le_sub_one inst a)
  have hn := a.pos; omega

/-- `posetRank` is monotone with respect to `inst.le`. -/
theorem posetRank_mono {n : ℕ} (inst : PartialOrder (Fin n)) {a b : Fin n}
    (hab : inst.le a b) : posetRank inst a ≤ posetRank inst b := by
  rw [posetRank_def, posetRank_def]
  exact ENat.toNat_le_toNat (@Order.height_mono (Fin n) inst.toPreorder a b hab)
    (height_lt_top_of_finite inst b).ne

/-- `posetRank` is strictly monotone with respect to `inst.lt`. -/
theorem posetRank_strictMono {n : ℕ} (inst : PartialOrder (Fin n)) {a b : Fin n}
    (hab : inst.lt a b) : posetRank inst a < posetRank inst b := by
  rw [← ENat.natCast_lt_natCast, natCast_posetRank, natCast_posetRank]
  exact @Order.height_strictMono (Fin n) inst.toPreorder a b hab (height_lt_top_of_finite inst a)

/-- The `r`-th antichain layer $L_r = \{a \in \mathrm{Fin}\,n \mid \mathrm{posetRank}(a) = r\}$.
-/
noncomputable def antichainLayer {n : ℕ} (inst : PartialOrder (Fin n)) (r : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun a ↦ posetRank inst a = r

lemma antichainLayer_def {n : ℕ} (inst : PartialOrder (Fin n)) (r : ℕ) :
    antichainLayer inst r = Finset.univ.filter fun a ↦ posetRank inst a = r := by
  simp [antichainLayer]

@[simp, grind =]
lemma mem_antichainLayer {n : ℕ} (inst : PartialOrder (Fin n)) (r : ℕ) (a : Fin n) :
    a ∈ antichainLayer inst r ↔ posetRank inst a = r := by simp [antichainLayer]

/-- Each layer `antichainLayer inst r` is an antichain with respect to `inst.le`. -/
theorem isAntichain_antichainLayer {n : ℕ} (inst : PartialOrder (Fin n)) (r : ℕ) :
    @IsAntichain (Fin n) inst.le (antichainLayer inst r) := by
  intro a ha b hb hab hle; rw [Finset.mem_coe, mem_antichainLayer] at ha hb
  have hlt := posetRank_strictMono inst (@lt_of_le_of_ne (Fin n) inst a b hle hab); omega

/-- Distinct antichain layers are pairwise disjoint. -/
theorem antichainLayer_pairwiseDisjoint {n : ℕ} (inst : PartialOrder (Fin n)) :
    Pairwise fun r s ↦ Disjoint (antichainLayer inst r) (antichainLayer inst s) := by
  intro r s hrs; rw [Finset.disjoint_left]; intro a har has
  rw [mem_antichainLayer] at har has; exact hrs (har.symm.trans has)

/-- The antichain layers `antichainLayer inst r` for `r < n` cover `Fin n`. -/
theorem biUnion_antichainLayer {n : ℕ} (inst : PartialOrder (Fin n)) :
    (Finset.range n).biUnion (antichainLayer inst) = Finset.univ := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_antichainLayer, Finset.mem_univ, iff_true]
  exact ⟨posetRank inst a, posetRank_lt inst a, rfl⟩

/-- No element in a strictly higher antichain layer lies below an element in a lower layer. -/
theorem lt_not_le_of_posetRank_lt {n : ℕ} (inst : PartialOrder (Fin n)) {a b : Fin n}
    (h : posetRank inst a < posetRank inst b) : ¬ inst.le b a := fun hba ↦ by
  have := posetRank_mono inst hba; omega

end AntichainLayering

/-! ### Section 4.2: Layer-Respecting Linear Ordering $\prec$ -/

section LayerLinearOrder

private noncomputable def layerKey {n : ℕ} (inst : PartialOrder (Fin n)) (a : Fin n) :
    ℕ ×ₗ Fin n := toLex (posetRank inst a, a)

private lemma layerKey_injective {n : ℕ} (inst : PartialOrder (Fin n)) :
    Function.Injective (layerKey inst) := fun _ _ hab ↦
  (Prod.ext_iff.1 (toLex.injective hab)).2

private noncomputable def layerKeyImage {n : ℕ} (inst : PartialOrder (Fin n)) :
    Finset (ℕ ×ₗ Fin n) := Finset.univ.image (layerKey inst)

private noncomputable def layerKeyEquiv {n : ℕ} (inst : PartialOrder (Fin n)) :
    Fin n ≃ layerKeyImage inst :=
  Equiv.ofBijective
    (fun a ↦ ⟨layerKey inst a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
    ⟨fun _ _ hab ↦ layerKey_injective inst (congrArg Subtype.val hab),
     fun ⟨_, hy⟩ ↦ by rcases Finset.mem_image.1 hy with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩⟩

private noncomputable def layerOrdIso {n : ℕ} (inst : PartialOrder (Fin n)) :
    Fin n ≃o layerKeyImage inst :=
  (layerKeyImage inst).orderIsoOfFin (by
    rw [layerKeyImage, Finset.card_image_of_injective _ (layerKey_injective inst),
      Finset.card_univ, Fintype.card_fin])

/-- Layer-respecting linear ordering bijection `Fin n ≃ Fin n` ordering elements by
`(posetRank inst a, a)` lexicographically, so `L_0 ≺ L_1 ≺ ⋯`. -/
noncomputable def layerOrdEquiv {n : ℕ} (inst : PartialOrder (Fin n)) : Fin n ≃ Fin n :=
  (layerKeyEquiv inst).trans (layerOrdIso inst).symm.toEquiv

/-- Characterization of `<` under `layerOrdEquiv inst`: lexicographic comparison of
`(posetRank inst a, a)`. -/
theorem layerOrdEquiv_lt_iff {n : ℕ} (inst : PartialOrder (Fin n)) {a b : Fin n} :
    layerOrdEquiv inst a < layerOrdEquiv inst b ↔
      posetRank inst a < posetRank inst b ∨ (posetRank inst a = posetRank inst b ∧ a < b) := by
  have hle : ∀ x y : Fin n, x ≤ y ↔ layerOrdIso inst x ≤ layerOrdIso inst y :=
    fun _ _ ↦ ((layerOrdIso inst).map_rel_iff).symm
  have hfin : ∀ x y : Fin n, x < y ↔ x ≤ y ∧ ¬ y ≤ x := fun _ _ ↦ by
    rw [Fin.lt_def, Fin.le_def, Fin.le_def]; omega
  have hlex : ∀ x y : ℕ ×ₗ Fin n, x < y ↔ x ≤ y ∧ ¬ y ≤ x := fun _ _ ↦ by
    rw [Prod.Lex.lt_iff, Prod.Lex.le_iff, Prod.Lex.le_iff, Fin.lt_def, Fin.le_def, Fin.le_def]
    omega
  have ha : (layerOrdIso inst (layerOrdEquiv inst a)).1 = layerKey inst a := by
    simp only [layerOrdEquiv, Equiv.trans_apply, RelIso.coe_fn_toEquiv, OrderIso.apply_symm_apply]
    rfl
  have hb : (layerOrdIso inst (layerOrdEquiv inst b)).1 = layerKey inst b := by
    simp only [layerOrdEquiv, Equiv.trans_apply, RelIso.coe_fn_toEquiv, OrderIso.apply_symm_apply]
    rfl
  rw [hfin, hle, hle, Subtype.mk_le_mk, Subtype.mk_le_mk, ← hlex, ha, hb]
  exact Prod.Lex.toLex_lt_toLex

/-- Every strict poset relation `inst.lt a b` is respected by `layerOrdEquiv inst`. -/
theorem layerOrdEquiv_lt_of_posetLt {n : ℕ} (inst : PartialOrder (Fin n)) {a b : Fin n}
    (hab : inst.lt a b) : layerOrdEquiv inst a < layerOrdEquiv inst b :=
  (layerOrdEquiv_lt_iff inst).2 (Or.inl (posetRank_strictMono inst hab))

/-- If `a` precedes `b` under `layerOrdEquiv inst` and `a, b` are comparable in `inst`, then
necessarily `inst.lt a b`. -/
theorem posetLt_of_layerOrdEquiv_lt_of_comparable {n : ℕ} (inst : PartialOrder (Fin n))
    {a b : Fin n} (hord : layerOrdEquiv inst a < layerOrdEquiv inst b)
    (hcomp : inst.le a b ∨ inst.le b a) : inst.lt a b := by
  have hne : a ≠ b := fun h ↦ by subst h; exact Nat.lt_irrefl _ (Fin.lt_def.1 hord)
  rcases hcomp with hab | hba
  · exact @lt_of_le_of_ne (Fin n) inst a b hab hne
  · have hlt :=
      layerOrdEquiv_lt_of_posetLt inst (@lt_of_le_of_ne (Fin n) inst b a hba hne.symm)
    exact absurd hlt (Nat.lt_asymm (Fin.lt_def.1 hord))

end LayerLinearOrder

/-! ### Section 4.3: Consecutive `k`-Block Partition $W_1, \dots, W_k$ -/

section BlockPartition

private def blockStart (n k j : ℕ) : ℕ := j * (n / k) + min j (n % k)

private lemma blockStart_mono {n k i j : ℕ} (hij : i ≤ j) :
    blockStart n k i ≤ blockStart n k j :=
  add_le_add (Nat.mul_le_mul_right _ hij) (min_le_min_right _ hij)

private lemma blockStart_le_of_le {n k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k) :
    blockStart n k j ≤ n :=
  calc blockStart n k j ≤ blockStart n k k := blockStart_mono hj
    _ = k * (n / k) + n % k := by simp [blockStart, min_eq_right (Nat.mod_lt n hk).le]
    _ = n := Nat.div_add_mod n k

private lemma blockStart_of_le_mod {n k j : ℕ} (hj : j ≤ n % k) :
    blockStart n k j = j * (n / k + 1) := by unfold blockStart; rw [min_eq_left hj]; ring

private lemma blockStart_of_mod_le {n k j : ℕ} (hj : n % k ≤ j) :
    blockStart n k j = n % k * (n / k + 1) + (j - n % k) * (n / k) := by
  unfold blockStart; rw [min_eq_right hj]
  have hmul : j * (n / k) = n % k * (n / k) + (j - n % k) * (n / k) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hj]
  change j * (n / k) + n % k = n % k * (n / k + 1) + (j - n % k) * (n / k)
  rw [hmul]; ring

private lemma blockStart_succ {n k : ℕ} (j : ℕ) :
    blockStart n k (j + 1) = blockStart n k j + if j < n % k then n / k + 1 else n / k := by
  split_ifs with h
  · rw [blockStart_of_le_mod h, blockStart_of_le_mod h.le]; simp only [Nat.succ_eq_add_one]; ring
  · have hle := Nat.le_of_not_lt h
    rw [blockStart_of_mod_le (hle.trans (Nat.le_succ j)), blockStart_of_mod_le hle,
      show j + 1 - n % k = (j - n % k) + 1 by omega]; ring

private lemma nat_div_eq_iff {a d j : ℕ} (hd : 0 < d) :
    a / d = j ↔ j * d ≤ a ∧ a < (j + 1) * d := by
  refine ⟨fun h ↦ h ▸ ⟨Nat.div_mul_le_self a d,
    by simpa [Nat.add_mul] using Nat.lt_div_mul_add hd (a := a)⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  have hlt : a / d < j + 1 := (Nat.div_lt_iff_lt_mul hd).2 hhi
  have hge : j ≤ a / d := by
    by_contra hnot
    have h1 : a / d + 1 ≤ j := Nat.lt_of_not_ge hnot
    have h2 : a < (a / d + 1) * d := by simpa [Nat.add_mul] using Nat.lt_div_mul_add hd (a := a)
    have h3 := Nat.mul_le_mul_right d h1
    omega
  omega

/-- Map an index `m : Fin n` to its block index `Fin k` when partitioning `Fin n` into `k`
consecutive intervals of sizes `⌈n/k⌉` (first `n % k` blocks) and `⌊n/k⌋` (remaining blocks). -/
def consecutiveBlockIdx {n k : ℕ} (hk : 1 ≤ k) (m : Fin n) : Fin k :=
  if hm : m.1 < n % k * (n / k + 1) then
    ⟨m.1 / (n / k + 1), ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).2
      (by rw [Nat.succ_eq_add_one]; exact hm)).trans (Nat.mod_lt n hk)⟩
  else
    ⟨n % k + (m.1 - n % k * (n / k + 1)) / (n / k), by
      have hrem := Nat.mod_lt n hk; have hmod := Nat.div_add_mod n k
      have hq : 0 < n / k := Nat.pos_of_ne_zero fun h ↦ by
        simp only [h, mul_zero, zero_add, mul_one] at hmod hm
        exact hm (lt_of_lt_of_eq m.isLt hmod.symm)
      have hsplit : (k - n % k) * (n / k) + n % k * (n / k) = k * (n / k) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hrem.le]
      have hsub : m.1 - n % k * (n / k + 1) < (k - n % k) * (n / k) := by
        have := m.isLt; have := Nat.le_of_not_lt hm
        have : n % k * (n / k + 1) = n % k * (n / k) + n % k := by ring
        omega
      have hdiv : (m.1 - n % k * (n / k + 1)) / (n / k) < k - n % k :=
        (Nat.div_lt_iff_lt_mul hq).2 hsub
      omega⟩

private lemma consecutiveBlockIdx_eq_iff {n k : ℕ} (hk : 1 ≤ k) (m : Fin n) (j : Fin k) :
    consecutiveBlockIdx hk m = j ↔
      blockStart n k j.1 ≤ m.1 ∧ m.1 < blockStart n k (j.1 + 1) := by
  have hmod := Nat.div_add_mod n k; unfold consecutiveBlockIdx
  split_ifs with hm
  · rw [Fin.ext_iff]; dsimp only
    by_cases hj : j.1 < n % k
    · rw [blockStart_of_le_mod hj.le, blockStart_of_le_mod hj]
      exact nat_div_eq_iff (Nat.succ_pos _)
    · have hdiv : m.1 / (n / k + 1) < n % k :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).2 (by rw [Nat.succ_eq_add_one]; exact hm)
      have hs : n % k * (n / k + 1) ≤ blockStart n k j.1 := by
        rw [← blockStart_of_le_mod le_rfl]; exact blockStart_mono (Nat.le_of_not_lt hj)
      exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd (hs.trans h.1) (not_le_of_gt hm)⟩
  · rw [Fin.ext_iff]; dsimp only
    have hmge := Nat.le_of_not_lt hm
    have hq : 0 < n / k := Nat.pos_of_ne_zero fun h ↦ by
      simp only [h, mul_zero, zero_add, mul_one] at hmod hmge
      exact absurd hmge (not_le_of_gt (lt_of_lt_of_eq m.isLt hmod.symm))
    by_cases hj : j.1 < n % k
    · have hs1 : blockStart n k (j.1 + 1) ≤ n % k * (n / k + 1) := by
        rw [← blockStart_of_le_mod le_rfl]; exact blockStart_mono hj
      exact ⟨fun h ↦ absurd (h ▸ Nat.le_add_right (n % k) _) (not_le_of_gt hj),
        fun h ↦ absurd (h.2.trans_le hs1) (not_lt_of_ge hmge)⟩
    · have hle := Nat.le_of_not_lt hj
      rw [blockStart_of_mod_le hle, blockStart_of_mod_le (hle.trans (Nat.le_succ j.1)),
        show j.1 + 1 - n % k = j.1 - n % k + 1 by omega]
      have heq : n % k + (m.1 - n % k * (n / k + 1)) / (n / k) = j.1 ↔
          (m.1 - n % k * (n / k + 1)) / (n / k) = j.1 - n % k := by omega
      rw [heq, nat_div_eq_iff hq]; omega

/-- `consecutiveBlockIdx hk` is monotone on `Fin n`. -/
theorem consecutiveBlockIdx_mono {n k : ℕ} (hk : 1 ≤ k) {m₁ m₂ : Fin n} (hm : m₁ ≤ m₂) :
    consecutiveBlockIdx hk m₁ ≤ consecutiveBlockIdx hk m₂ := by
  by_contra hlt
  have h1 := (consecutiveBlockIdx_eq_iff hk m₁ (consecutiveBlockIdx hk m₁)).1 rfl
  have h2 := (consecutiveBlockIdx_eq_iff hk m₂ (consecutiveBlockIdx hk m₂)).1 rfl
  have hlt' : (consecutiveBlockIdx hk m₂).1 + 1 ≤ (consecutiveBlockIdx hk m₁).1 :=
    Fin.lt_def.1 (lt_of_not_ge hlt)
  have hstep := blockStart_mono (n := n) (k := k) hlt'
  have hm' : m₁.1 ≤ m₂.1 := hm; omega

/-- Each consecutive block index `j : Fin k` has preimage size `n / k + 1` if `j.1 < n % k`
and `n / k` otherwise. -/
theorem card_filter_consecutiveBlockIdx {n k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    #(Finset.univ.filter fun m : Fin n ↦ consecutiveBlockIdx hk m = j) =
      if j.1 < n % k then n / k + 1 else n / k := by
  have hbij :
      #(Finset.univ.filter fun m : Fin n ↦ consecutiveBlockIdx hk m = j) =
        #(Finset.Ico (blockStart n k j.1) (blockStart n k (j.1 + 1))) := by
    refine Finset.card_bij (fun m _ ↦ m.1)
      (fun m hm ↦ Finset.mem_Ico.2 ((consecutiveBlockIdx_eq_iff hk m j).1
        (Finset.mem_filter.1 hm).2))
      (fun _ _ _ _ heq ↦ Fin.ext heq) fun x hx ↦ ?_
    rw [Finset.mem_Ico] at hx
    have hxn : x < n := lt_of_lt_of_le hx.2 (blockStart_le_of_le hk j.isLt)
    exact ⟨⟨x, hxn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (consecutiveBlockIdx_eq_iff hk ⟨x, hxn⟩ j).2 hx⟩, rfl⟩
  rw [hbij, Nat.card_Ico, blockStart_succ, Nat.add_sub_cancel_left]

/-- The `j`-th consecutive block $W_j$ (`j : Fin k`) of the layer-respecting linear order
`layerOrdEquiv inst` on `(Fin n, inst)`. -/
noncomputable def layerBlock {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n)) (j : Fin k) :
    Finset (Fin n) :=
  Finset.univ.filter fun a ↦ consecutiveBlockIdx hk (layerOrdEquiv inst a) = j

lemma layerBlock_def {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n)) (j : Fin k) :
    layerBlock hk inst j =
      Finset.univ.filter fun a ↦ consecutiveBlockIdx hk (layerOrdEquiv inst a) = j := by
  simp [layerBlock]

@[simp, grind =]
lemma mem_layerBlock {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n)) (j : Fin k)
    (a : Fin n) :
    a ∈ layerBlock hk inst j ↔ consecutiveBlockIdx hk (layerOrdEquiv inst a) = j := by
  simp [layerBlock]

/-- The blocks `layerBlock hk inst j` are pairwise disjoint. -/
theorem layerBlock_pairwiseDisjoint {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n)) :
    Pairwise fun i j ↦ Disjoint (layerBlock hk inst i) (layerBlock hk inst j) := by
  intro i j hij; rw [Finset.disjoint_left]; intro a hai haj
  rw [mem_layerBlock] at hai haj; exact hij (hai.symm.trans haj)

/-- The blocks `layerBlock hk inst j` partition `Fin n`. -/
theorem biUnion_layerBlock {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n)) :
    Finset.univ.biUnion (layerBlock hk inst) = Finset.univ := by
  ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_layerBlock, iff_true]
  exact ⟨consecutiveBlockIdx hk (layerOrdEquiv inst a), rfl⟩

/-- Exact cardinality of the `j`-th block `layerBlock hk inst j`. -/
theorem card_layerBlock_eq {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n)) (j : Fin k) :
    #(layerBlock hk inst j) = if j.1 < n % k then n / k + 1 else n / k := by
  have hbij :
      #(layerBlock hk inst j) =
        #(Finset.univ.filter fun m : Fin n ↦ consecutiveBlockIdx hk m = j) :=
    Finset.card_bij (fun a _ ↦ layerOrdEquiv inst a)
      (fun a ha ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_layerBlock hk inst j a).1 ha⟩)
      (fun _ _ _ _ heq ↦ (layerOrdEquiv inst).injective heq)
      (fun m hm ↦ ⟨(layerOrdEquiv inst).symm m, (mem_layerBlock hk inst j _).2
        (by rw [(layerOrdEquiv inst).apply_symm_apply]; exact (Finset.mem_filter.1 hm).2),
        (layerOrdEquiv inst).apply_symm_apply m⟩)
  rw [hbij, card_filter_consecutiveBlockIdx hk j]

/-- Lower bound $\lfloor n / k \rfloor \le |W_j|$. -/
theorem div_le_card_layerBlock {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n)) (j : Fin k) :
    n / k ≤ #(layerBlock hk inst j) := by rw [card_layerBlock_eq hk inst j]; split_ifs <;> omega

/-- Upper bound $|W_j| \le \lceil n / k \rceil = (n + k - 1) / k$. -/
theorem card_layerBlock_le {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n)) (j : Fin k) :
    #(layerBlock hk inst j) ≤ (n + k - 1) / k := by
  rw [card_layerBlock_eq hk inst j]
  split_ifs with h
  · have hmod := Nat.div_add_mod n k; have hrem : 1 ≤ n % k := Nat.pos_of_ne_zero (by omega)
    have hmul : k * (n / k + 1) ≤ n + k - 1 := by
      have : k * (n / k + 1) = k * (n / k) + k := by ring
      omega
    exact (Nat.mul_div_right (n / k + 1) hk).symm.trans_le (Nat.div_le_div_right hmul)
  · exact Nat.div_le_div_right (by omega)

/-- The block cardinalities sum to `n`. -/
theorem sum_card_layerBlock_eq {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n)) :
    ∑ j : Fin k, #(layerBlock hk inst j) = n := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ layerBlock_pairwiseDisjoint hk inst hij),
    biUnion_layerBlock, Finset.card_univ, Fintype.card_fin]

/-- Quadratic block-size bound: $k \sum_{j} |W_j|^2 \le 2 n^2$ whenever $k \le n$. -/
theorem sum_sq_card_layerBlock_le {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n))
    (hkn : k ≤ n) :
    (k : ℝ) * ∑ j : Fin k, (#(layerBlock hk inst j) : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
  have hq : 1 ≤ n / k := Nat.div_pos hkn hk
  have hnat : k * ∑ j : Fin k, #(layerBlock hk inst j) ^ 2 ≤ 2 * n ^ 2 := by
    have hsum : ∑ j : Fin k, #(layerBlock hk inst j) ^ 2 ≤
        2 * (n / k) * ∑ j : Fin k, #(layerBlock hk inst j) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hle : #(layerBlock hk inst j) ≤ 2 * (n / k) := by
        rw [card_layerBlock_eq hk inst j]; split_ifs <;> omega
      rw [sq]; exact Nat.mul_le_mul_right _ hle
    rw [sum_card_layerBlock_eq hk inst] at hsum; have hmul := Nat.mul_div_le n k
    calc k * ∑ j : Fin k, #(layerBlock hk inst j) ^ 2 ≤ k * (2 * (n / k) * n) :=
          Nat.mul_le_mul_left k hsum
      _ = 2 * (k * (n / k)) * n := by ring
      _ ≤ 2 * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hmul)
      _ = 2 * n ^ 2 := by ring
  have hreal :
      ((k * ∑ j : Fin k, #(layerBlock hk inst j) ^ 2 : ℕ) : ℝ) ≤ ((2 * n ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.2 hnat
  push_cast at hreal; exact hreal

/-- Divided quadratic block-size bound: $\frac{1}{2} \sum_j |W_j|^2 \le n^2 / k$
whenever $k \le n$. -/
theorem half_sum_sq_card_layerBlock_le {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n))
    (hkn : k ≤ n) :
    (1 / 2 : ℝ) * ∑ j : Fin k, (#(layerBlock hk inst j) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hkpos]; linarith [sum_sq_card_layerBlock_le hk inst hkn]

/-- Block comparability property: if $i < j$, $a \in W_i$,
$b \in W_j$, and $a, b$ are comparable in `(Fin n, inst)`, then $a <_P b$. -/
theorem layerBlock_lt_of_comparable {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n))
    {i j : Fin k} {a b : Fin n} (hij : i < j)
    (ha : a ∈ layerBlock hk inst i) (hb : b ∈ layerBlock hk inst j)
    (hcomp : inst.le a b ∨ inst.le b a) : inst.lt a b := by
  rw [mem_layerBlock] at ha hb
  have hord : layerOrdEquiv inst a < layerOrdEquiv inst b := by
    by_contra hnot
    have hblk : j ≤ i := by
      rw [← ha, ← hb]; exact consecutiveBlockIdx_mono hk (le_of_not_gt hnot)
    exact absurd hij (not_lt_of_ge hblk)
  exact posetLt_of_layerOrdEquiv_lt_of_comparable inst hord hcomp

end BlockPartition

end Papers.arxiv_2607_12980
