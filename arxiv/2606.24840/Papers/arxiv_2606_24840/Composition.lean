module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24840.CompositionFinset
public import Papers.arxiv_2606_24840.ExpandingGeneral

/-!
# Watanabe's Composition Formula and Inverse Reduction Composition (Section 4)

This module formalizes Section 4 of Azenhas (`arXiv:2606.24840v2`):
1. Watanabe's column decomposition operators `colSplitTop` ($\bigvee$), `colAppendTop`
   ($\bigwedge$), `colK` ($K$), `colKInv` ($K^{-1}$), `colPi` ($\pi$), and `colPiInv` ($\pi^{-1}$)
   on single-column bounded semistandard Young tableaux, together with their mutual inverse laws.
2. Theorem `\label{thm:composition}` (Watanabe Cor. 4.4.3): `thm_composition` proving
   `watanabeStep hl2 T = ⟨T.redSigma.1.1, T.red.1⟩` and `colList_watanabeStep`.
3. The inverse composition identity (`watanabeInvStep`, `thm_inv_composition`,
   `redSigma_watanabeInvStep`) expressing `exp` as the reversed composition of inverse maps and
   combinatorial $R$-matrices, together with concrete witnesses at `(n = 2, l = 2, t = 0)`,
   `(n = 2, l = 4, t = 0)`, and `(n = 2, l = 3, t = 1)`, all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_24840

open Finset
open TauCeti (BoundedSSYT)
open Young (SymplecticTableau)
open YoungDiagram (vertical)

/-! ### 1. Watanabe's column decomposition operators -/

private theorem ofColFinset_singleton_apply {m a : ℕ} (ha : a ∈ range m) :
    (ofColFinset {a} (singleton_subset_iff.mpr ha) (card_singleton a)).1 0 0 = a := by
  have hmem :
      (ofColFinset {a} (singleton_subset_iff.mpr ha) (card_singleton a)).1 0 0 ∈
        toColFinset (ofColFinset {a} (singleton_subset_iff.mpr ha) (card_singleton a)) :=
    (mem_toColFinset _).mpr ⟨0, Nat.zero_lt_one, rfl⟩
  rw [toColFinset_ofColFinset, mem_singleton] at hmem
  exact hmem

private theorem erase_unique_of_card_sdiff_one {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m)
    (hc : (range m \ s).card = 1) (hne : (range m \ s).Nonempty) :
    let y := (range m \ s).min' hne
    y < m ∧ s = (range m).erase y := by
  obtain ⟨y0, hy0⟩ := card_eq_one.mp hc
  have hy_min : (range m \ s).min' hne = y0 := by simp_rw [hy0]; exact min'_singleton y0
  rw [hy_min]
  have hy_mem : y0 ∈ range m \ s := hy0 ▸ mem_singleton_self y0
  refine ⟨mem_range.mp (sdiff_subset hy_mem), ?_⟩
  ext z
  have hzx : z ∈ range m \ s ↔ z = y0 := by rw [hy0, mem_singleton]
  simp only [mem_sdiff, mem_range, mem_erase] at hzx ⊢
  refine ⟨fun hz ↦ ⟨fun h ↦ (hzx.mpr h).2 hz, mem_range.mp (hs hz)⟩, fun ⟨hne_z, hzr⟩ ↦ ?_⟩
  by_contra hnot
  exact hne_z (hzx.mp ⟨hzr, hnot⟩)

/-- Detaches the largest (bottom-most) entry of a nonempty single-column tableau `T` of height
`l + 1`, yielding a pair `(a, T')` where `a` strictly exceeds every entry of `T'`. -/
def colSplitTop {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1))) :
    {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical l) //
      ∀ x ∈ toColFinset p.2, x < p.1.1 0 0} :=
  ⟨(ofColFinset {T.1 l 0}
      (singleton_subset_iff.mpr
        (mem_range.mpr (T.entry_lt (YoungDiagram.mem_vertical.mpr ⟨Nat.lt_succ_self l, rfl⟩))))
      (card_singleton _),
    ofColFinset ((toColFinset T).erase (T.1 l 0))
      ((erase_subset _ _).trans (toColFinset_subset_range T))
      (by
        rw [card_erase_of_mem ((mem_toColFinset T).mpr ⟨l, Nat.lt_succ_self l, rfl⟩),
          card_toColFinset, Nat.add_sub_cancel])),
    fun x hx ↦ by
      rw [toColFinset_ofColFinset, mem_erase] at hx
      rw [ofColFinset_singleton_apply
        (mem_range.mpr (T.entry_lt (YoungDiagram.mem_vertical.mpr ⟨Nat.lt_succ_self l, rfl⟩)))]
      obtain ⟨i, hi, rfl⟩ := (mem_toColFinset T).mp hx.2
      rcases eq_or_lt_of_le (by omega : i ≤ l) with rfl | hlt
      · exact absurd rfl hx.1
      · exact T.1.col_strict hlt (YoungDiagram.mem_vertical.mpr ⟨Nat.lt_succ_self l, rfl⟩)⟩

/-- Entry finset of the top singleton column produced by `colSplitTop`. -/
@[simp, grind =]
theorem toColFinset_colSplitTop_fst {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1))) :
    toColFinset (colSplitTop T).1.1 = {T.1 l 0} := by
  simp [colSplitTop]

/-- Entry finset of the remaining sub-column produced by `colSplitTop`. -/
@[simp, grind =]
theorem toColFinset_colSplitTop_snd {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1))) :
    toColFinset (colSplitTop T).1.2 = (toColFinset T).erase (T.1 l 0) := by
  simp [colSplitTop]

/-- The unique entry of `(colSplitTop T).1.1` equals `T.1 l 0`. -/
@[simp]
theorem colSplitTop_fst_apply {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1))) :
    (colSplitTop T).1.1.1 0 0 = T.1 l 0 := by
  have hmem : (colSplitTop T).1.1.1 0 0 ∈ toColFinset (colSplitTop T).1.1 :=
    (mem_toColFinset _).mpr ⟨0, Nat.zero_lt_one, rfl⟩
  rw [toColFinset_colSplitTop_fst, mem_singleton] at hmem
  exact hmem

/-- Adjoins a height-1 column `p.1` strictly larger than all entries of a height-`t` column `p.2`,
producing a single-column tableau of height `t + 1`. -/
def colAppendTop {m t : ℕ}
    (p : {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical t) //
      ∀ x ∈ toColFinset p.2, x < p.1.1 0 0}) :
    BoundedSSYT m (vertical (t + 1)) :=
  let a := p.1.1.1 0 0
  have ha_mem : a ∈ range m :=
    mem_range.mpr (p.1.1.entry_lt (YoungDiagram.mem_vertical.mpr ⟨Nat.zero_lt_one, rfl⟩))
  have ha_not : a ∉ toColFinset p.1.2 := fun h ↦ lt_irrefl a (p.2 a h)
  ofColFinset (insert a (toColFinset p.1.2))
    (insert_subset ha_mem (toColFinset_subset_range p.1.2))
    (by rw [card_insert_of_notMem ha_not, card_toColFinset])

/-- Entry finset of `colAppendTop p`. -/
@[simp, grind =]
theorem toColFinset_colAppendTop {m t : ℕ}
    (p : {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical t) //
      ∀ x ∈ toColFinset p.2, x < p.1.1 0 0}) :
    toColFinset (colAppendTop p) = insert (p.1.1.1 0 0) (toColFinset p.1.2) := by
  simp [colAppendTop]

/-- Left inverse relation between `colAppendTop` and `colSplitTop`. -/
@[simp, grind =]
theorem colAppendTop_colSplitTop {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1))) :
    colAppendTop (colSplitTop T) = T := by
  apply toColFinset_injective
  rw [toColFinset_colAppendTop, colSplitTop_fst_apply, toColFinset_colSplitTop_snd, insert_erase]
  exact (mem_toColFinset T).mpr ⟨l, Nat.lt_succ_self l, rfl⟩

/-- Right inverse relation between `colSplitTop` and `colAppendTop`. -/
@[simp, grind =]
theorem colSplitTop_colAppendTop {m t : ℕ}
    (p : {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical t) //
      ∀ x ∈ toColFinset p.2, x < p.1.1 0 0}) :
    colSplitTop (colAppendTop p) = p := by
  apply Subtype.ext
  have h_eq : (colAppendTop p).1 t 0 = p.1.1.1 0 0 := by
    let T := colAppendTop p
    have ht : T.1 t 0 ∈ insert (p.1.1.1 0 0) (toColFinset p.1.2) := by
      rw [← toColFinset_colAppendTop p]
      exact (mem_toColFinset T).mpr ⟨t, Nat.lt_succ_self t, rfl⟩
    have ha : p.1.1.1 0 0 ∈ toColFinset T := by
      rw [toColFinset_colAppendTop]; exact mem_insert_self _ _
    obtain ⟨i, hi, hie⟩ := (mem_toColFinset T).mp ha
    rcases eq_or_lt_of_le (by omega : i ≤ t) with rfl | hlt
    · exact hie
    · have hlt2 := T.1.col_strict hlt (YoungDiagram.mem_vertical.mpr ⟨Nat.lt_succ_self t, rfl⟩)
      rw [hie] at hlt2
      rcases mem_insert.mp ht with h | h
      · omega
      · exact absurd (hlt2.trans (p.2 _ h)) (lt_irrefl _)
  ext1 <;> apply toColFinset_injective
  · rw [toColFinset_colSplitTop_fst, h_eq]
    ext z; rw [mem_singleton, mem_toColFinset]
    exact ⟨fun h ↦ ⟨0, Nat.zero_lt_one, h.symm⟩, fun ⟨i, hi, heq⟩ ↦ by
      obtain rfl : i = 0 := by omega
      exact heq.symm⟩
  · rw [toColFinset_colSplitTop_snd, toColFinset_colAppendTop, h_eq, erase_insert]
    exact fun h ↦ lt_irrefl _ (p.2 _ h)

/-- Parity-swapped complement map `K : BoundedSSYT (2 * n) (vertical 1) →
BoundedSSYT (2 * n) (vertical (2 * n - 1))`. -/
def colK {n : ℕ} (T : BoundedSSYT (2 * n) (vertical 1)) :
    BoundedSSYT (2 * n) (vertical (2 * n - 1)) :=
  colComplement (paritySwap0 (T.1 0 0))
    ((paritySwap0_lt_two_mul_iff _ _).mpr
      (T.entry_lt (YoungDiagram.mem_vertical.mpr ⟨Nat.zero_lt_one, rfl⟩)))

/-- Entry finset of `colK T`. -/
@[simp, grind =]
theorem toColFinset_colK {n : ℕ} (T : BoundedSSYT (2 * n) (vertical 1)) :
    toColFinset (colK T) = (range (2 * n)).erase (paritySwap0 (T.1 0 0)) := by
  rw [colK, toColFinset_colComplement]

/-- Inverse `K⁻¹` of `colK` for `0 < n`, extracting the parity swap of the unique missing element
in `Finset.range (2 * n)`. -/
def colKInv {n : ℕ} (hn : 0 < n) (T : BoundedSSYT (2 * n) (vertical (2 * n - 1))) :
    BoundedSSYT (2 * n) (vertical 1) :=
  let miss := range (2 * n) \ toColFinset T
  have hmiss : miss.card = 1 := by
    rw [card_sdiff_of_subset (toColFinset_subset_range T), card_range, card_toColFinset]; omega
  have hne : miss.Nonempty := card_pos.mp (by omega)
  let y := miss.min' hne
  have hy_lt : y < 2 * n := mem_range.mp (sdiff_subset (miss.min'_mem hne))
  ofColFinset {paritySwap0 y}
    (singleton_subset_iff.mpr (mem_range.mpr ((paritySwap0_lt_two_mul_iff _ _).mpr hy_lt)))
    (card_singleton _)

/-- Entry finset of `colKInv hn T` when `T` omits `x < 2 * n`. -/
theorem toColFinset_colKInv {n : ℕ} (hn : 0 < n)
    (T : BoundedSSYT (2 * n) (vertical (2 * n - 1))) {x : ℕ} (hx : x < 2 * n)
    (hT : toColFinset T = (range (2 * n)).erase x) :
    toColFinset (colKInv hn T) = {paritySwap0 x} := by
  dsimp only [colKInv]
  rw [toColFinset_ofColFinset]
  have hmiss : range (2 * n) \ toColFinset T = {x} := by
    rw [hT]
    ext z; simp only [mem_sdiff, mem_range, mem_erase, mem_singleton]
    refine ⟨fun ⟨hz, hnot⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hx, fun h' ↦ h'.1 rfl⟩⟩
    by_contra hne; exact hnot ⟨hne, hz⟩
  congr 1
  simp_rw [hmiss]
  exact congrArg paritySwap0 (min'_singleton x)

/-- Left inverse relation `K⁻¹ (K T) = T`. -/
@[simp, grind =]
theorem colKInv_colK {n : ℕ} (hn : 0 < n) (T : BoundedSSYT (2 * n) (vertical 1)) :
    colKInv hn (colK T) = T := by
  apply toColFinset_injective
  have hx : paritySwap0 (T.1 0 0) < 2 * n :=
    (paritySwap0_lt_two_mul_iff _ _).mpr
      (T.entry_lt (YoungDiagram.mem_vertical.mpr ⟨Nat.zero_lt_one, rfl⟩))
  rw [toColFinset_colKInv hn (colK T) hx (toColFinset_colK T), paritySwap0_involutive]
  ext z; rw [mem_toColFinset, mem_singleton]
  exact ⟨fun h ↦ ⟨0, Nat.zero_lt_one, h.symm⟩, fun ⟨i, hi, heq⟩ ↦ by
    obtain rfl : i = 0 := by omega
    exact heq.symm⟩

/-- Right inverse relation `K (K⁻¹ T) = T`. -/
@[simp, grind =]
theorem colK_colKInv {n : ℕ} (hn : 0 < n) (T : BoundedSSYT (2 * n) (vertical (2 * n - 1))) :
    colK (colKInv hn T) = T := by
  have hmiss : (range (2 * n) \ toColFinset T).card = 1 := by
    rw [card_sdiff_of_subset (toColFinset_subset_range T), card_range, card_toColFinset]; omega
  have hne : (range (2 * n) \ toColFinset T).Nonempty := card_pos.mp (by omega)
  obtain ⟨hx_lt, hT_eq⟩ :=
    erase_unique_of_card_sdiff_one (toColFinset_subset_range T) hmiss hne
  apply toColFinset_injective
  have h0 : (colKInv hn T).1 0 0 = paritySwap0 ((range (2 * n) \ toColFinset T).min' hne) := by
    have hmem : (colKInv hn T).1 0 0 ∈ toColFinset (colKInv hn T) :=
      (mem_toColFinset _).mpr ⟨0, Nat.zero_lt_one, rfl⟩
    rw [toColFinset_colKInv hn T hx_lt hT_eq, mem_singleton] at hmem
    exact hmem
  rw [toColFinset_colK, h0, paritySwap0_involutive]
  exact hT_eq.symm

/-- Terminal projection `π` mapping `(2, {0, 1})` (1-based `[1, 2]`) to `(0, ∅)` and fixing all
other single-column tableaux. -/
def colPi {n : ℕ} (p : Σ t, BoundedSSYT (2 * n) (vertical t)) :
    Σ t, BoundedSSYT (2 * n) (vertical t) :=
  if p.1 = 2 ∧ toColFinset p.2 = {0, 1} then
    ⟨0, ofColFinset ∅ (empty_subset _) card_empty⟩
  else
    p

/-- Definitional formula for `colPi`. -/
theorem colPi_def {n : ℕ} (p : Σ t, BoundedSSYT (2 * n) (vertical t)) :
    colPi p =
      if p.1 = 2 ∧ toColFinset p.2 = {0, 1} then
        ⟨0, ofColFinset ∅ (empty_subset _) card_empty⟩
      else p := by rfl

/-- Every King symplectic column is fixed by `colPi`. -/
theorem colPi_eq_self_of_isKingSymplectic {n : ℕ} (p : Σ t, BoundedSSYT (2 * n) (vertical t))
    (hp : p.2.IsKingSymplectic) : colPi p = p := by
  rw [colPi_def]
  split_ifs with h
  · exfalso
    have hred : redFinset (toColFinset p.2) = toColFinset p.2 := by
      rw [redFinset_toColFinset]
      have hcol := (TauCeti.BoundedSSYT.red_colList_eq_iff p.2).mpr hp
      ext x; rw [mem_toColFinset_iff_mem_colList, mem_toColFinset_iff_mem_colList, hcol]
    exact not_redFinset_eq_zero_one (toColFinset p.2) (hred.trans h.2)
  · rfl

private theorem toColFinset_colPi {n : ℕ} (p : Σ t, BoundedSSYT (2 * n) (vertical t)) :
    toColFinset (colPi p).2 =
      if p.1 = 2 ∧ toColFinset p.2 = {0, 1} then ∅ else toColFinset p.2 := by
  by_cases h : p.1 = 2 ∧ toColFinset p.2 = {0, 1}
  · have hpi : colPi p = ⟨0, ofColFinset ∅ (empty_subset _) card_empty⟩ := by
      rw [colPi_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    rw [hpi, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    exact toColFinset_ofColFinset _ _ _
  · have hpi : colPi p = p := by
      rw [colPi_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    rw [hpi, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- Inverse terminal projection `π⁻¹` for `0 < n`, mapping `(0, ∅)` to `(2, {0, 1})` (1-based
`[1, 2]`) and fixing all columns of positive height. -/
def colPiInv {n : ℕ} (hn : 0 < n) (p : Σ t, BoundedSSYT (2 * n) (vertical t)) :
    Σ t, BoundedSSYT (2 * n) (vertical t) :=
  if p.1 = 0 then
    ⟨2, ofColFinset {0, 1}
      (fun x hx ↦ by simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega)
      (by decide)⟩
  else
    p

/-- Definitional formula for `colPiInv`. -/
theorem colPiInv_def {n : ℕ} (hn : 0 < n) (p : Σ t, BoundedSSYT (2 * n) (vertical t)) :
    colPiInv hn p =
      if p.1 = 0 then
        ⟨2, ofColFinset {0, 1}
          (fun x hx ↦ by simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega)
          (by decide)⟩
      else p := by rfl

private theorem sigma_eq_of_toColFinset_eq {m t₁ t₂ : ℕ}
    {A : BoundedSSYT m (vertical t₁)} {B : BoundedSSYT m (vertical t₂)}
    (h : toColFinset A = toColFinset B) :
    (⟨t₁, A⟩ : Σ t, BoundedSSYT m (vertical t)) = ⟨t₂, B⟩ := by
  have ht : t₁ = t₂ := by rw [← card_toColFinset A, h, card_toColFinset B]
  subst ht
  exact congrArg (Sigma.mk t₁) (toColFinset_injective h)

/-- `colPi (colPiInv hn p) = p` on every King symplectic column `p`. -/
theorem colPi_colPiInv {n : ℕ} (hn : 0 < n) (p : Σ t, BoundedSSYT (2 * n) (vertical t))
    (hp : p.2.IsKingSymplectic) : colPi (colPiInv hn p) = p := by
  rw [colPiInv_def]
  split_ifs with h0
  · rw [colPi_def]
    have hcond : (2 : ℕ) = 2 ∧
        toColFinset (ofColFinset (m := 2 * n) (k := 2) {0, 1}
          (fun x hx ↦ by simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega)
          (by decide)) = {0, 1} := ⟨rfl, toColFinset_ofColFinset _ _ _⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    refine sigma_eq_of_toColFinset_eq ?_
    rw [toColFinset_ofColFinset]
    exact (card_eq_zero.mp (by rw [card_toColFinset, h0])).symm
  · exact colPi_eq_self_of_isKingSymplectic p hp

/-- `colPiInv hn (colPi p) = p` whenever `p` has positive height and is either symplectic or
`(2, {0, 1})`. -/
theorem colPiInv_colPi {n : ℕ} (hn : 0 < n) (p : Σ t, BoundedSSYT (2 * n) (vertical t))
    (hpos : 1 ≤ p.1) (hp : p.2.IsKingSymplectic ∨ (p.1 = 2 ∧ toColFinset p.2 = {0, 1})) :
    colPiInv hn (colPi p) = p := by
  rcases hp with hsym | h01
  · rw [colPi_eq_self_of_isKingSymplectic p hsym, colPiInv_def,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
  · rw [colPi_def, ite_eq_left_iff.mpr fun h ↦ absurd h01 h, colPiInv_def]
    simp only [↓reduceIte]
    exact sigma_eq_of_toColFinset_eq ((toColFinset_ofColFinset _ _ _).trans h01.2.symm)

private theorem colPiInv_fst_eq_succ {n : ℕ} (hn : 0 < n)
    (p : Σ t, BoundedSSYT (2 * n) (vertical t)) :
    (colPiInv hn p).1 = (if p.1 = 0 then 1 else p.1 - 1) + 1 := by
  rw [colPiInv_def]
  split_ifs with h0
  · rfl
  · omega

/-! ### 2. Forward composition (`thm_composition`, Watanabe Corollary 4.4.3) -/

private theorem max'_toColFinset {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1)))
    (hne : (toColFinset T).Nonempty) : (toColFinset T).max' hne = T.1 l 0 := by
  refine le_antisymm (max'_le _ _ _ fun z hz ↦ ?_)
    (le_max' _ _ ((mem_toColFinset T).mpr ⟨l, Nat.lt_succ_self l, rfl⟩))
  obtain ⟨i, hi, rfl⟩ := (mem_toColFinset T).mp hz
  rcases eq_or_lt_of_le (by omega : i ≤ l) with rfl | hlt_i
  · exact le_rfl
  · exact (T.1.col_strict hlt_i (YoungDiagram.mem_vertical.mpr ⟨Nat.lt_succ_self l, rfl⟩)).le

private theorem pos_of_vertical_ge_two {n l : ℕ} (hl2 : 2 ≤ l)
    (T : BoundedSSYT (2 * n) (vertical l)) : 0 < n := by
  have hlt0 : T.1 0 0 < T.1 1 0 :=
    T.1.col_strict Nat.zero_lt_one (YoungDiagram.mem_vertical.mpr ⟨by omega, rfl⟩)
  have hbd1 : T.1 1 0 < 2 * n := T.entry_lt (YoungDiagram.mem_vertical.mpr ⟨by omega, rfl⟩)
  omega

private theorem watanabe_pre_step_cols_eq {n l : ℕ} (hl2 : 2 ≤ l)
    (T : BoundedSSYT (2 * n) (vertical l)) (hne : (toColFinset T).Nonempty) :
    let hn_pos := pos_of_vertical_ge_two hl2 T
    let T₁ := castCol (by omega : l = l - 1 + 1) T
    let p := colSplitTop T₁
    let cd := columnRMatrix (colK p.1.1, p.1.2)
    let kb := columnRMatrix (cd.1.red.1, cd.2)
    let btop := colKInv hn_pos kb.1
    watanabePreStepFinset n (toColFinset T) hne = (btop.1 0 0, toColFinset kb.2) := by
  intro hn_pos T₁ p cd kb btop
  have hne₁ : (toColFinset T₁).Nonempty := by simpa [T₁] using hne
  have hmax : (toColFinset T).max' hne = T₁.1 (l - 1) 0 := by
    have h1 := max'_toColFinset T₁ hne₁
    simpa [T₁] using h1
  have htop_fst : p.1.1.1 0 0 = T₁.1 (l - 1) 0 := colSplitTop_fst_apply T₁
  have hk_eq : toColFinset kb.1 =
      (columnRMatrixFinset (redFinset (columnRMatrixFinset
        ((range (2 * n)).erase (paritySwap0 (T₁.1 (l - 1) 0)))
        ((toColFinset T).erase (T₁.1 (l - 1) 0))).1)
        (columnRMatrixFinset
        ((range (2 * n)).erase (paritySwap0 (T₁.1 (l - 1) 0)))
        ((toColFinset T).erase (T₁.1 (l - 1) 0))).2).1 := by
    simp only [kb, toColFinset_columnRMatrix_fst, ← redFinset_toColFinset, cd,
      toColFinset_columnRMatrix_snd, toColFinset_colK, htop_fst, p, toColFinset_colSplitTop_snd,
      T₁, toColFinset_castCol]
  have hb_eq : toColFinset kb.2 =
      (columnRMatrixFinset (redFinset (columnRMatrixFinset
        ((range (2 * n)).erase (paritySwap0 (T₁.1 (l - 1) 0)))
        ((toColFinset T).erase (T₁.1 (l - 1) 0))).1)
        (columnRMatrixFinset
        ((range (2 * n)).erase (paritySwap0 (T₁.1 (l - 1) 0)))
        ((toColFinset T).erase (T₁.1 (l - 1) 0))).2).2 := by
    simp only [kb, toColFinset_columnRMatrix_snd, ← redFinset_toColFinset, cd,
      toColFinset_columnRMatrix_fst, toColFinset_colK, htop_fst, p, toColFinset_colSplitTop_snd,
      T₁, toColFinset_castCol]
  have hmiss : (range (2 * n) \ toColFinset kb.1).card = 1 := by
    rw [card_sdiff_of_subset (toColFinset_subset_range kb.1), card_range, card_toColFinset]; omega
  have hmiss_ne : (range (2 * n) \ toColFinset kb.1).Nonempty := card_pos.mp (by omega)
  obtain ⟨hy_lt, hkb_er⟩ :=
    erase_unique_of_card_sdiff_one (toColFinset_subset_range kb.1) hmiss hmiss_ne
  have hbt_eq : btop.1 0 0 = paritySwap0 ((range (2 * n) \ toColFinset kb.1).min' hmiss_ne) := by
    have hmem : btop.1 0 0 ∈ toColFinset btop :=
      (mem_toColFinset _).mpr ⟨0, Nat.zero_lt_one, rfl⟩
    rw [toColFinset_colKInv hn_pos kb.1 hy_lt hkb_er, mem_singleton] at hmem
    exact hmem
  rw [hbt_eq, watanabePreStepFinset_def]
  dsimp only
  simp_rw [hmax, ← hk_eq, ← hb_eq]
  split_ifs
  rfl

/-- Pre-projection step of Watanabe's composition
`colAppendTop ∘ (colKInv, id) ∘ columnRMatrix ∘ (red, id) ∘ columnRMatrix ∘ (colK, id) ∘
colSplitTop` on a single-column tableau of height `l ≥ 2`. -/
def watanabePreStep {n l : ℕ} (hl2 : 2 ≤ l) (T : BoundedSSYT (2 * n) (vertical l)) :
    Σ t, BoundedSSYT (2 * n) (vertical t) :=
  let hn_pos := pos_of_vertical_ge_two hl2 T
  let T₁ := castCol (by omega : l = l - 1 + 1) T
  let p := colSplitTop T₁
  let cd := columnRMatrix (colK p.1.1, p.1.2)
  let kb := columnRMatrix (cd.1.red.1, cd.2)
  let btop := colKInv hn_pos kb.1
  have hlt : ∀ x ∈ toColFinset kb.2, x < btop.1 0 0 := by
    have hne : (toColFinset T).Nonempty := card_pos.mp (by rw [card_toColFinset]; omega)
    have ⟨hpre_lt, _⟩ := watanabePreStepFinset_eq hne (toColFinset_subset_range T)
      (by rw [card_toColFinset]; omega)
    have hpre := watanabe_pre_step_cols_eq hl2 T hne
    intro x hx
    rw [hpre] at hpre_lt
    exact hpre_lt x hx
  ⟨(l - 1 - cd.1.rem.length) + 1, colAppendTop ⟨(btop, kb.2), hlt⟩⟩

/-- Watanabe's inductive composition `Φ_W = π ∘ ∧ ∘ (K⁻¹, id) ∘ R ∘ (red, id) ∘ R ∘ (K, id) ∘ ∨`
on a single-column tableau `T : BoundedSSYT (2 * n) (vertical l)` with `2 ≤ l`. -/
def watanabeStep {n l : ℕ} (hl2 : 2 ≤ l) (T : BoundedSSYT (2 * n) (vertical l)) :
    Σ t, BoundedSSYT (2 * n) (vertical t) :=
  colPi (watanabePreStep hl2 T)

/-- Definitional factorization `watanabeStep hl2 T = colPi (watanabePreStep hl2 T)`. -/
theorem watanabeStep_def {n l : ℕ} (hl2 : 2 ≤ l) (T : BoundedSSYT (2 * n) (vertical l)) :
    watanabeStep hl2 T = colPi (watanabePreStep hl2 T) := by rfl

/-- Composition theorem for symplectic column reduction: for every `l ≥ 2` and
`T : BoundedSSYT (2 * n) (vertical l)`, Watanabe's composition `watanabeStep hl2 T` equals
`⟨T.redSigma.1.1, T.red.1⟩`. -/
theorem thm_composition {n l : ℕ} (hl2 : 2 ≤ l) (T : BoundedSSYT (2 * n) (vertical l)) :
    watanabeStep hl2 T = ⟨T.redSigma.1.1, T.red.1⟩ := by
  have hne : (toColFinset T).Nonempty := card_pos.mp (by rw [card_toColFinset]; omega)
  have hstep := watanabeStepFinset_eq hne (toColFinset_subset_range T)
    (by rw [card_toColFinset]; omega)
  have hpre := watanabe_pre_step_cols_eq hl2 T hne
  have hb_col : toColFinset (watanabeStep hl2 T).2 = redFinset (toColFinset T) := by
    let hn_pos := pos_of_vertical_ge_two hl2 T
    let T₁ := castCol (by omega : l = l - 1 + 1) T
    let p := colSplitTop T₁
    let cd := columnRMatrix (colK p.1.1, p.1.2)
    let kb := columnRMatrix (cd.1.red.1, cd.2)
    let btop := colKInv hn_pos kb.1
    have hpre2 : toColFinset (watanabePreStep hl2 T).2 =
        insert (btop.1 0 0) (toColFinset kb.2) := by
      dsimp only [watanabePreStep]
      rw [toColFinset_colAppendTop]
    have hpre1 : (watanabePreStep hl2 T).1 = (insert (btop.1 0 0) (toColFinset kb.2)).card := by
      rw [← hpre2, card_toColFinset]
    rw [watanabeStep_def, toColFinset_colPi]
    simp only [hpre1, hpre2]
    rw [watanabeStepFinset_def] at hstep
    dsimp only at hstep
    rw [hpre] at hstep
    exact hstep
  exact sigma_eq_of_toColFinset_eq (hb_col.trans (redFinset_toColFinset T))

/-- Column-list consequence of `thm_composition`:
`(watanabeStep hl2 T).2.colList = T.red.1.colList`. -/
theorem colList_watanabeStep {n l : ℕ} (hl2 : 2 ≤ l) (T : BoundedSSYT (2 * n) (vertical l)) :
    (watanabeStep hl2 T).2.colList = T.red.1.colList := by
  have h := thm_composition hl2 T
  have hto : toColFinset (watanabeStep hl2 T).2 = toColFinset T.red.1 := by
    rw [h]; rfl
  rw [colList_eq_map_sort_toColFinset, colList_eq_map_sort_toColFinset, hto]

/-! ### 3. Inverse composition identity (`watanabeInvStep`, `thm_inv_composition`) -/

private theorem watanabeInvStep_ht {n l t : ℕ} (hl2 : 2 ≤ l) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) :
    (if t = 0 then 1 else t - 1) ≤ min (l - 1) (2 * n - (l - 1)) := by
  have h1 : t ≤ l := ht.trans (min_le_left _ _)
  have h2 : t ≤ 2 * n - l := ht.trans (min_le_right _ _)
  split_ifs <;> omega

private theorem watanabeInvStep_heven {l t : ℕ} (hl2 : 2 ≤ l) (ht : t ≤ l) (heven : Even (l - t)) :
    Even ((l - 1) - (if t = 0 then 1 else t - 1)) := by
  split_ifs with h0
  · subst h0
    rcases heven with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  · rwa [show (l - 1) - (t - 1) = l - t by omega]

private theorem watanabePreStep_eq_colPiInv_exp {n l t : ℕ} (hl2 : 2 ≤ l) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t)) (G : SymplecticTableau n (vertical t)) :
    watanabePreStep hl2 (expColTableau hl ht heven G) = colPiInv (by omega) ⟨t, G.1⟩ := by
  let T := expColTableau hl ht heven G
  have hn_pos : 0 < n := by omega
  have hne : (toColFinset T).Nonempty := card_pos.mp (by rw [card_toColFinset]; omega)
  have hstep_eq : colPi (watanabePreStep hl2 T) = ⟨t, G.1⟩ := by
    rw [← watanabeStep_def, thm_composition hl2 T]
    refine sigma_eq_of_toColFinset_eq ?_
    change toColFinset T.red.1 = toColFinset G.1
    ext x
    rw [mem_toColFinset_iff_mem_colList, mem_toColFinset_iff_mem_colList,
      red_colList_expColTableau hl ht heven G]
  have hpos : 1 ≤ (watanabePreStep hl2 T).1 := by
    dsimp only [watanabePreStep]; omega
  have hpre_alt : (watanabePreStep hl2 T).2.IsKingSymplectic ∨
      ((watanabePreStep hl2 T).1 = 2 ∧ toColFinset (watanabePreStep hl2 T).2 = {0, 1}) := by
    have ⟨_, hpre_eq⟩ := watanabePreStepFinset_eq hne (toColFinset_subset_range T)
      (by rw [card_toColFinset]; omega)
    have hcols := watanabe_pre_step_cols_eq hl2 T hne
    have hto : toColFinset (watanabePreStep hl2 T).2 =
        if Even (toColFinset T).card ∧ toColFinset T = range (toColFinset T).card then {0, 1}
        else redFinset (toColFinset T) := by
      rw [← hpre_eq, hcols]
      dsimp only [watanabePreStep]
      rw [toColFinset_colAppendTop]
    split_ifs at hto with hcond
    · exact Or.inr ⟨by rw [← card_toColFinset (watanabePreStep hl2 T).2, hto]; decide, hto⟩
    · left
      rw [redFinset_toColFinset] at hto
      rw [TauCeti.BoundedSSYT.isKingSymplectic_iff_isSymplecticCol, colList_eq_map_sort_toColFinset,
        hto, ← colList_eq_map_sort_toColFinset,
        ← TauCeti.BoundedSSYT.isKingSymplectic_iff_isSymplecticCol]
      exact T.red.2
  rw [← hstep_eq, colPiInv_colPi hn_pos (watanabePreStep hl2 T) hpos hpre_alt]

private theorem watanabeInvStep_bridge {n l t : ℕ} (hl2 : 2 ≤ l) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t)) (G : SymplecticTableau n (vertical t)) :
    let hn_pos : 0 < n := by omega
    let T := expColTableau hl ht heven G
    let T₁ := castCol (by omega : l = l - 1 + 1) T
    let p := colSplitTop T₁
    let cd := columnRMatrix (colK p.1.1, p.1.2)
    let q := colPiInv hn_pos ⟨t, G.1⟩
    let q' := castCol (colPiInv_fst_eq_succ hn_pos ⟨t, G.1⟩) q.2
    let sp := colSplitTop q'
    let gd := columnRMatrix (colK sp.1.1, sp.1.2)
    toColFinset gd.1 = toColFinset cd.1.red.1 ∧ gd.2 = cd.2 := by
  intro hn_pos T T₁ p cd q q' sp gd
  have hpre := watanabePreStep_eq_colPiInv_exp hl2 hl ht heven G
  let kb := columnRMatrix (cd.1.red.1, cd.2)
  let btop := colKInv hn_pos kb.1
  have hto_q : toColFinset q' = insert (btop.1 0 0) (toColFinset kb.2) := by
    have h2 : toColFinset (watanabePreStep hl2 T).2 = toColFinset q.2 := by rw [hpre]
    rw [toColFinset_castCol, ← h2]
    dsimp only [watanabePreStep]
    rw [toColFinset_colAppendTop]
  have hne_q : (toColFinset q').Nonempty := card_pos.mp (by rw [card_toColFinset]; omega)
  have hne_T : (toColFinset T).Nonempty := card_pos.mp (by rw [card_toColFinset]; omega)
  have hlt_b : ∀ x ∈ toColFinset kb.2, x < btop.1 0 0 := by
    have ⟨hpre_lt, _⟩ := watanabePreStepFinset_eq hne_T (toColFinset_subset_range T)
      (by rw [card_toColFinset]; omega)
    have hcols := watanabe_pre_step_cols_eq hl2 T hne_T
    intro x hx
    rw [hcols] at hpre_lt
    exact hpre_lt x hx
  have htop_eq : q'.1 (if t = 0 then 1 else t - 1) 0 = btop.1 0 0 := by
    rw [← max'_toColFinset q' hne_q]
    refine le_antisymm (max'_le _ _ _ fun z hz ↦ ?_) (le_max' _ _ (by rw [hto_q]; simp))
    rw [hto_q, mem_insert] at hz
    rcases hz with rfl | hzk
    · exact le_rfl
    · exact (hlt_b z hzk).le
  have hsp1 : sp.1.1 = btop := by
    apply toColFinset_injective
    rw [toColFinset_colSplitTop_fst, htop_eq]
    ext z; rw [mem_singleton, mem_toColFinset]
    exact ⟨fun h ↦ ⟨0, Nat.zero_lt_one, h.symm⟩, fun ⟨i, hi, heq⟩ ↦ by
      obtain rfl : i = 0 := by omega
      exact heq.symm⟩
  have hsp2 : toColFinset sp.1.2 = toColFinset kb.2 := by
    rw [toColFinset_colSplitTop_snd, hto_q, htop_eq, erase_insert]
    exact fun h ↦ lt_irrefl _ (hlt_b _ h)
  have hcolK : colK sp.1.1 = kb.1 := by
    rw [hsp1]; exact colK_colKInv hn_pos kb.1
  have hR1 : toColFinset gd.1 = toColFinset cd.1.red.1 := by
    simp only [gd, toColFinset_columnRMatrix_fst, hcolK, hsp2, kb,
      toColFinset_columnRMatrix_fst, toColFinset_columnRMatrix_snd, columnRMatrixFinset_involutive]
  have hR2 : gd.2 = cd.2 := by
    apply toColFinset_injective
    simp only [gd, toColFinset_columnRMatrix_snd, hcolK, hsp2, kb,
      toColFinset_columnRMatrix_fst, toColFinset_columnRMatrix_snd, columnRMatrixFinset_involutive]
  exact ⟨hR1, hR2⟩

private theorem watanabeInvStep_gd_symplectic {n l t : ℕ} (hl2 : 2 ≤ l) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t)) (G : SymplecticTableau n (vertical t)) :
    let hn_pos : 0 < n := by omega
    let q := colPiInv hn_pos ⟨t, G.1⟩
    let q' := castCol (colPiInv_fst_eq_succ hn_pos ⟨t, G.1⟩) q.2
    let sp := colSplitTop q'
    (columnRMatrix (colK sp.1.1, sp.1.2)).1.IsKingSymplectic := by
  have ⟨hR1, _⟩ := watanabeInvStep_bridge hl2 hl ht heven G
  rw [TauCeti.BoundedSSYT.isKingSymplectic_iff_isSymplecticCol, colList_eq_map_sort_toColFinset,
    hR1, ← colList_eq_map_sort_toColFinset,
    ← TauCeti.BoundedSSYT.isKingSymplectic_iff_isSymplecticCol]
  exact (columnRMatrix _).1.red.2

private theorem watanabeInvStep_c_eq {n l t : ℕ} (hl2 : 2 ≤ l) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t)) (G : SymplecticTableau n (vertical t)) :
    let hn_pos : 0 < n := by omega
    let T := expColTableau hl ht heven G
    let T₁ := castCol (by omega : l = l - 1 + 1) T
    let p := colSplitTop T₁
    let cd := columnRMatrix (colK p.1.1, p.1.2)
    let q := colPiInv hn_pos ⟨t, G.1⟩
    let q' := castCol (colPiInv_fst_eq_succ hn_pos ⟨t, G.1⟩) q.2
    let sp := colSplitTop q'
    let gd := columnRMatrix (colK sp.1.1, sp.1.2)
    expColTableau (by omega : l - 1 ≤ 2 * n) (watanabeInvStep_ht hl2 hl ht)
      (watanabeInvStep_heven hl2 (ht.trans (min_le_left _ _)) heven)
      ⟨gd.1, watanabeInvStep_gd_symplectic hl2 hl ht heven G⟩ = cd.1 := by
  intro hn_pos T T₁ p cd q q' sp gd
  have ⟨hR1, _⟩ := watanabeInvStep_bridge hl2 hl ht heven G
  set c := expColTableau (by omega : l - 1 ≤ 2 * n) (watanabeInvStep_ht hl2 hl ht)
    (watanabeInvStep_heven hl2 (ht.trans (min_le_left _ _)) heven)
    ⟨gd.1, watanabeInvStep_gd_symplectic hl2 hl ht heven G⟩
  have hcol : Young.redCol c.colList = Young.redCol cd.1.colList := by
    rw [← TauCeti.BoundedSSYT.colList_red, red_colList_expColTableau,
      ← TauCeti.BoundedSSYT.colList_red, colList_eq_map_sort_toColFinset,
      colList_eq_map_sort_toColFinset, hR1]
  have hlist : c.colList = cd.1.colList :=
    Young.redCol_injOn c.isStrictBoundedColumn_colList cd.1.isStrictBoundedColumn_colList hcol
  exact (Young.boundedSSYTColEquiv n (l - 1)).injective (Subtype.ext hlist)

private theorem watanabeInvStep_utop_gt {n l t : ℕ} (hl2 : 2 ≤ l) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t)) (G : SymplecticTableau n (vertical t)) :
    let hn_pos : 0 < n := by omega
    let q := colPiInv hn_pos ⟨t, G.1⟩
    let q' := castCol (colPiInv_fst_eq_succ hn_pos ⟨t, G.1⟩) q.2
    let sp := colSplitTop q'
    let gd := columnRMatrix (colK sp.1.1, sp.1.2)
    let c := expColTableau (by omega : l - 1 ≤ 2 * n) (watanabeInvStep_ht hl2 hl ht)
      (watanabeInvStep_heven hl2 (ht.trans (min_le_left _ _)) heven)
      ⟨gd.1, watanabeInvStep_gd_symplectic hl2 hl ht heven G⟩
    let ku := columnRMatrix (c, gd.2)
    let utop := colKInv hn_pos ku.1
    ∀ x ∈ toColFinset ku.2, x < utop.1 0 0 := by
  intro hn_pos q q' sp gd c ku utop
  have ⟨_, hR2⟩ := watanabeInvStep_bridge hl2 hl ht heven G
  have hc := watanabeInvStep_c_eq hl2 hl ht heven G
  dsimp only at hc hR2
  have hku : ku = (colK (colSplitTop (castCol (by omega : l = l - 1 + 1)
      (expColTableau hl ht heven G))).1.1,
      (colSplitTop (castCol (by omega : l = l - 1 + 1) (expColTableau hl ht heven G))).1.2) := by
    dsimp only [ku, c, gd, sp, q', q]
    rw [hc, hR2, columnRMatrix_involutive]
  have hutop : utop = (colSplitTop (castCol (by omega : l = l - 1 + 1)
      (expColTableau hl ht heven G))).1.1 := by
    dsimp only [utop]
    rw [hku, colKInv_colK]
  rw [hutop, hku]
  exact (colSplitTop (castCol (by omega : l = l - 1 + 1) (expColTableau hl ht heven G))).2

/-- Watanabe's inverse composition map
`Φ_W⁻¹ = ∨⁻¹ ∘ (K⁻¹, id) ∘ R⁻¹ ∘ (exp_{l-1}, id) ∘ R⁻¹ ∘ (K, id) ∘ ∧⁻¹ ∘ π⁻¹`
for `2 ≤ l ≤ 2 * n`, `t ≤ min l (2 * n - l)`, and `Even (l - t)`. -/
def watanabeInvStep {n l t : ℕ} (hl2 : 2 ≤ l) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (G : SymplecticTableau n (vertical t)) :
    BoundedSSYT (2 * n) (vertical l) :=
  have hn_pos : 0 < n := by omega
  let q := colPiInv hn_pos ⟨t, G.1⟩
  let q' := castCol (colPiInv_fst_eq_succ hn_pos ⟨t, G.1⟩) q.2
  let sp := colSplitTop q'
  let gd := columnRMatrix (colK sp.1.1, sp.1.2)
  let c := expColTableau (by omega : l - 1 ≤ 2 * n) (watanabeInvStep_ht hl2 hl ht)
    (watanabeInvStep_heven hl2 (ht.trans (min_le_left _ _)) heven)
    ⟨gd.1, watanabeInvStep_gd_symplectic hl2 hl ht heven G⟩
  let ku := columnRMatrix (c, gd.2)
  let utop := colKInv hn_pos ku.1
  castCol (by omega : l - 1 + 1 = l)
    (colAppendTop ⟨(utop, ku.2), watanabeInvStep_utop_gt hl2 hl ht heven G⟩)

/-- Inverse composition identity: `watanabeInvStep` coincides with the explicit inverse reduction
map `exp`. -/
theorem thm_inv_composition {n l t : ℕ} (hl2 : 2 ≤ l) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (G : SymplecticTableau n (vertical t)) :
    watanabeInvStep hl2 hl ht heven G = exp hl ⟨⟨t, ht, heven⟩, G⟩ := by
  have ⟨_, hR2⟩ := watanabeInvStep_bridge hl2 hl ht heven G
  have hc := watanabeInvStep_c_eq hl2 hl ht heven G
  dsimp only at hc hR2
  let p := colSplitTop (castCol (by omega : l = l - 1 + 1) (expColTableau hl ht heven G))
  apply toColFinset_injective
  dsimp only [watanabeInvStep]
  rw [toColFinset_castCol, toColFinset_colAppendTop]
  dsimp only
  rw [hc, hR2, columnRMatrix_involutive, colKInv_colK, ← toColFinset_colAppendTop p,
    colAppendTop_colSplitTop, toColFinset_castCol, exp_def]

/-- Applying `redSigma` after `watanabeInvStep` recovers the input symplectic column. -/
theorem redSigma_watanabeInvStep {n l t : ℕ} (hl2 : 2 ≤ l) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (G : SymplecticTableau n (vertical t)) :
    (watanabeInvStep hl2 hl ht heven G).redSigma = ⟨⟨t, ht, heven⟩, G⟩ := by
  rw [thm_inv_composition, redSigma_exp]

/-! ### 4. Concrete witnesses at `n = 2` -/

/-- Witness `(n = 2, l = 2, t = 0)`: `watanabeStep` on `[1, 2]` recovers the empty column, and
`watanabeInvStep` on `[]` recovers `[1, 2]`. -/
theorem witness_n2_l2_t0 :
    let T : BoundedSSYT (2 * 2) (vertical 2) :=
      Young.ofColList (n := 2) (l := 2) (a := [1, 2]) (by decide)
    let G : SymplecticTableau 2 (vertical 0) :=
      (SymplecticTableau.colEquiv 2 0).symm ⟨[], by decide, by decide⟩
    (watanabeStep (by decide : 2 ≤ 2) T).2.colList = [] ∧
      (watanabeInvStep (n := 2) (l := 2) (t := 0) (by decide) (by decide) (by decide)
        (by decide : Even (2 - 0)) G).colList = [1, 2] := by
  intro T G
  refine ⟨?_, ?_⟩
  · rw [colList_watanabeStep]; exact Young.colList_red_ofColList_one_two
  · rw [thm_inv_composition, exp_def, colList_expColTableau]
    have hT : Young.redCol T.colList = G.1.colList := by
      rw [← TauCeti.BoundedSSYT.colList_red, Young.colList_red_ofColList_one_two]
      simp [G]
    have heq := eq_expCol_of_redCol_eq T.isStrictBoundedColumn_colList
      G.1.isStrictBoundedColumn_colList
      (TauCeti.BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2)
      (by decide : 2 ≤ 2 * 2) (by decide : 0 ≤ min 2 (2 * 2 - 2)) (by decide : Even (2 - 0)) hT
    rw [← heq]; simp [T]

/-- Witness `(n = 2, l = 4, t = 0)`: `watanabeStep` on `[1, 2, 3, 4]` recovers `[]`, and
`watanabeInvStep` on `[]` recovers `[1, 2, 3, 4]`. -/
theorem witness_n2_l4_t0 :
    let T : BoundedSSYT (2 * 2) (vertical 4) :=
      Young.ofColList (n := 2) (l := 4) (a := [1, 2, 3, 4]) (by decide)
    let G : SymplecticTableau 2 (vertical 0) :=
      (SymplecticTableau.colEquiv 2 0).symm ⟨[], by decide, by decide⟩
    (watanabeStep (by decide : 2 ≤ 4) T).2.colList = [] ∧
      (watanabeInvStep (n := 2) (l := 4) (t := 0) (by decide) (by decide) (by decide)
        (by decide : Even (4 - 0)) G).colList = [1, 2, 3, 4] := by
  intro T G
  have hred : Young.redCol [1, 2, 3, 4] = [] := by
    have h := Young.redCol_range'_one_even (l := 4) (by decide : Even 4)
    simpa [List.range'] using h
  refine ⟨?_, ?_⟩
  · rw [colList_watanabeStep, TauCeti.BoundedSSYT.colList_red]; simpa [T] using hred
  · rw [thm_inv_composition, exp_def, colList_expColTableau]
    have hT : Young.redCol T.colList = G.1.colList := by simp [T, G, hred]
    have heq := eq_expCol_of_redCol_eq T.isStrictBoundedColumn_colList
      G.1.isStrictBoundedColumn_colList
      (TauCeti.BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2)
      (by decide : 4 ≤ 2 * 2) (by decide : 0 ≤ min 4 (2 * 2 - 4)) (by decide : Even (4 - 0)) hT
    rw [← heq]; simp [T]

/-- Witness `(n = 2, l = 3, t = 1)`: `watanabeStep` on `[1, 3, 4]` recovers `[1]`, and
`watanabeInvStep` on `[1]` recovers `[1, 3, 4]`. -/
theorem witness_n2_l3_t1 :
    let T : BoundedSSYT (2 * 2) (vertical 3) :=
      Young.ofColList (n := 2) (l := 3) (a := [1, 3, 4]) (by decide)
    let G : SymplecticTableau 2 (vertical 1) :=
      (SymplecticTableau.colEquiv 2 1).symm ⟨[1], by decide, by decide⟩
    (watanabeStep (by decide : 2 ≤ 3) T).2.colList = [1] ∧
      (watanabeInvStep (n := 2) (l := 3) (t := 1) (by decide) (by decide) (by decide)
        (by decide : Even (3 - 1)) G).colList = [1, 3, 4] := by
  intro T G
  refine ⟨?_, ?_⟩
  · rw [colList_watanabeStep, TauCeti.BoundedSSYT.colList_red]
    simpa [T] using Young.redCol_witness_partial
  · rw [thm_inv_composition, exp_def, colList_expColTableau]
    have hT : Young.redCol T.colList = G.1.colList := by
      simp [T, G, Young.redCol_witness_partial]
    have heq := eq_expCol_of_redCol_eq T.isStrictBoundedColumn_colList
      G.1.isStrictBoundedColumn_colList
      (TauCeti.BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2)
      (by decide : 3 ≤ 2 * 2) (by decide : 1 ≤ min 3 (2 * 2 - 3)) (by decide : Even (3 - 1)) hT
    rw [← heq]; simp [T]

end Papers.arxiv_2606_24840
