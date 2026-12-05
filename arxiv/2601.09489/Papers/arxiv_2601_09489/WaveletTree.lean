module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.CellProbePrimitives
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `B`-Ary Wavelet Tree for Uncolored 2D Dominance Counting

This module builds a pointer-free `B`-ary wavelet tree on top of `PackedDigitArray`
(`CellProbePrimitives.lean`) for exact 2D uncolored rank dominance counting:
- `rankDomCount ys rx ry = #{i : Fin n | i.val < rx ∧ (ys i).val < ry}`,
- `waveletHeight B n`: number of base-`B` digit levels (`≤ Nat.log B n + 1`),
- `waveletDom2D_exists`: stores `n` points `(i, ys i)` in `h * packedDigitSpace n w B` words of
  `w` bits and answers `rankDomCount ys rx ry` in at most `12 * h` cell probes!

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe
open scoped BigOperators

/-! ### 3. `B`-ary Wavelet Tree for Uncolored 2D Dominance Counting -/

/-- Uncolored 2D dominance count in rank space: `#{i : Fin n | i.val < rx ∧ (ys i).val < ry}`. -/
def rankDomCount {n : ℕ} (ys : Fin n → Fin n) (rx ry : ℕ) : ℕ :=
  (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val < ry).card

/-- Semantic correspondence for padded `(m + 1)`-point rank dominance: when every `i : Fin m` with
`i.val < rx` satisfies `(ys ⟨i.val, _⟩).val < ry ↔ P i`, `rankDomCount ys rx ry` equals the
filtered count `#{i : Fin m | i.val < rx ∧ P i}`. -/
theorem rankDomCount_eq_card_filter {m rx ry : ℕ} (ys : Fin (m + 1) → Fin (m + 1)) (hrx : rx ≤ m)
    (P : Fin m → Prop) [DecidablePred P]
    (hiff : ∀ i : Fin m, i.val < rx → ((ys ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < ry ↔ P i)) :
    rankDomCount ys rx ry = (univ.filter fun i : Fin m => i.val < rx ∧ P i).card := by
  unfold rankDomCount
  refine Finset.card_bij
    (fun (i : Fin (m + 1)) hi => (⟨i.val, lt_of_lt_of_le (mem_filter.mp hi).2.1 hrx⟩ : Fin m))
    (fun i hi => by
      have hi' := (mem_filter.mp hi).2
      have hlt : i.val < m := lt_of_lt_of_le hi'.1 hrx
      exact mem_filter.mpr ⟨mem_univ _, hi'.1, (hiff ⟨i.val, hlt⟩ hi'.1).mp hi'.2⟩)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun i hi => by
      have hi' := (mem_filter.mp hi).2
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
        mem_filter.mpr ⟨mem_univ _, hi'.1, (hiff i hi'.1).mpr hi'.2⟩, Fin.ext rfl⟩)

/-- Number of base-`B` digit levels needed to represent `Fin n`: `0` when `n ≤ 1`, else
`Nat.log B (n - 1) + 1`. -/
def waveletHeight (B n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else Nat.log B (n - 1) + 1

/-- Every `y < n` is strictly bounded by `B ^ waveletHeight B n` whenever `2 ≤ B`. -/
theorem lt_pow_waveletHeight {B n y : ℕ} (hB : 2 ≤ B) (hy : y < n) :
    y < B ^ waveletHeight B n := by
  unfold waveletHeight
  split_ifs with hn
  · rw [pow_zero]; omega
  · have hy1 : y ≤ n - 1 := by omega
    exact lt_of_le_of_lt hy1 (Nat.lt_pow_succ_log_self (by omega) (n - 1))

/-- If `n ≤ B ^ k`, then the `B`-ary wavelet height of `n` is at most `k`. -/
theorem waveletHeight_le_of_le_pow {B n k : ℕ} (hn : n ≤ B ^ k) :
    waveletHeight B n ≤ k := by
  unfold waveletHeight
  split_ifs with h1
  · exact Nat.zero_le k
  · have hlt : n - 1 < B ^ k := by omega
    have hlog : Nat.log B (n - 1) < k := Nat.log_lt_of_lt_pow (by omega) hlt
    omega

/-- For any `2 ≤ B`, `waveletHeight B n ≤ Nat.log 2 n + 1`. -/
theorem waveletHeight_le_log2_succ {B n : ℕ} (hB : 2 ≤ B) :
    waveletHeight B n ≤ Nat.log 2 n + 1 := by
  unfold waveletHeight
  split_ifs with h1
  · exact Nat.zero_le _
  · exact Nat.add_le_add_right
      ((Nat.log_anti_left (by decide) hB).trans (Nat.log_mono_right (Nat.sub_le n 1))) 1

/-- Order key for stably partitioning `ys : Fin n → Fin n` at wavelet level `ℓ` (`0 ≤ ℓ ≤ h`):
sort `i : Fin n` by `(ys i / B ^ (h - ℓ), i)` (which is injective!). -/
private def waveletOrderKey (B h ℓ : ℕ) {n : ℕ} (ys : Fin n → Fin n) (i : Fin n) : ℕ ×ₗ ℕ :=
  toLex ((ys i).val / B ^ (h - ℓ), i.val)

private theorem waveletOrderKey_injective (B h ℓ : ℕ) {n : ℕ} (ys : Fin n → Fin n) :
    Function.Injective (waveletOrderKey B h ℓ ys) := by
  intro i j hij
  exact Fin.ext (congrArg (fun p => (ofLex p).2) hij)

/-- Permutation `waveletPerm B h ℓ ys : Fin n ≃ Fin n` giving the exact order of elements at
wavelet level `ℓ` (sorted by top `ℓ` base-`B` digits of `ys i`, breaking ties by index `i`). -/
private noncomputable def waveletPerm (B h ℓ : ℕ) {n : ℕ} (ys : Fin n → Fin n) : Fin n ≃ Fin n := by
  classical
  let keys := univ.image (waveletOrderKey B h ℓ ys)
  have hcard : keys.card = n := by
    rw [card_image_of_injective _ (waveletOrderKey_injective B h ℓ ys), card_univ, Fintype.card_fin]
  let emb : Fin n ↪o ℕ ×ₗ ℕ := keys.orderEmbOfFin hcard
  let fwd : Fin n → Fin n :=
    fun pos => Classical.choose (mem_image.mp (orderEmbOfFin_mem keys hcard pos))
  have hkey : ∀ pos, waveletOrderKey B h ℓ ys (fwd pos) = emb pos :=
    fun pos => (Classical.choose_spec (mem_image.mp (orderEmbOfFin_mem keys hcard pos))).2
  have hinj : Function.Injective fwd := fun p₁ p₂ h =>
    emb.injective (by rw [← hkey p₁, ← hkey p₂, h])
  exact Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hinj, rfl⟩)

private theorem waveletPerm_strictMono (B h ℓ : ℕ) {n : ℕ} (ys : Fin n → Fin n) :
    StrictMono (fun pos : Fin n => waveletOrderKey B h ℓ ys (waveletPerm B h ℓ ys pos)) := by
  classical
  let keys := univ.image (waveletOrderKey B h ℓ ys)
  have hcard : keys.card = n := by
    rw [card_image_of_injective _ (waveletOrderKey_injective B h ℓ ys), card_univ, Fintype.card_fin]
  let emb : Fin n ↪o ℕ ×ₗ ℕ := keys.orderEmbOfFin hcard
  have hkey : ∀ pos, waveletOrderKey B h ℓ ys (waveletPerm B h ℓ ys pos) = emb pos := fun pos => by
    unfold waveletPerm
    dsimp only [Equiv.ofBijective_apply]
    exact (Classical.choose_spec (mem_image.mp (orderEmbOfFin_mem keys hcard pos))).2
  intro p₁ p₂ hlt
  dsimp only
  rw [hkey p₁, hkey p₂]
  exact emb.lt_iff_lt.mpr hlt

/-- At level `ℓ`, the position `pos` satisfies `pos < #{i | prefix_ℓ(ys i) < P}` iff
`prefix_ℓ(ys (perm pos)) < P`. -/
private theorem waveletPerm_prefix_lt_iff (B h ℓ : ℕ) {n : ℕ} (ys : Fin n → Fin n) (P : ℕ)
    (pos : Fin n) :
    pos.val < (univ.filter fun i : Fin n => (ys i).val / B ^ (h - ℓ) < P).card ↔
      (ys (waveletPerm B h ℓ ys pos)).val / B ^ (h - ℓ) < P := by
  let perm := waveletPerm B h ℓ ys
  have hmono := waveletPerm_strictMono B h ℓ ys
  have hcard_eq : (univ.filter fun i : Fin n => (ys i).val / B ^ (h - ℓ) < P).card =
      (univ.filter fun q : Fin n => (ys (perm q)).val / B ^ (h - ℓ) < P).card := by
    refine Finset.card_bij (fun i _ => perm.symm i)
      (fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; simpa using hi)
      (fun _ _ _ _ h => perm.symm.injective h)
      (fun q hq => ⟨perm q, by simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact hq,
        perm.symm_apply_apply q⟩)
  rw [hcard_eq]
  have hdown : ∀ q₁ q₂ : Fin n, q₁ ≤ q₂ →
      (ys (perm q₂)).val / B ^ (h - ℓ) < P → (ys (perm q₁)).val / B ^ (h - ℓ) < P := by
    intro q₁ q₂ hle hlt2
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hlt2
    · have hk := Prod.Lex.toLex_lt_toLex.mp (hmono hlt)
      dsimp only [perm] at hlt2 ⊢
      rcases hk with h1 | ⟨h1, _⟩ <;> omega
  constructor
  · intro hpos
    by_contra hge
    have hsub : (univ.filter fun q : Fin n => (ys (perm q)).val / B ^ (h - ℓ) < P) ⊆
        Finset.Iio pos := fun q hq => by
      rw [mem_Iio]
      by_contra hle
      exact hge (hdown pos q (not_lt.mp hle) (mem_filter.mp hq).2)
    have := (card_le_card hsub).trans_eq (Fin.card_Iio pos)
    omega
  · intro hlt
    have hsub : Finset.Iic pos ⊆
        univ.filter fun q : Fin n => (ys (perm q)).val / B ^ (h - ℓ) < P := fun q hq =>
      mem_filter.mpr ⟨mem_univ _, hdown q pos (mem_Iic.mp hq) hlt⟩
    have := (Fin.card_Iic pos).symm.trans_le (card_le_card hsub)
    omega

/-- At level `ℓ = 0`, `waveletPerm B h 0 ys` is the identity (assuming `B ^ h ≥ n` and `2 ≤ B`). -/
private theorem waveletPerm_zero {B h n : ℕ} (_hB : 2 ≤ B) (hBh : ∀ y < n, y < B ^ h)
    (ys : Fin n → Fin n) : waveletPerm B h 0 ys = Equiv.refl (Fin n) := by
  ext pos
  have hmono := waveletPerm_strictMono B h 0 ys
  have hstrict : StrictMono (waveletPerm B h 0 ys) := by
    intro p₁ p₂ hlt
    have hk := Prod.Lex.toLex_lt_toLex.mp (hmono hlt)
    have hz1 : (ys (waveletPerm B h 0 ys p₁)).val / B ^ (h - 0) = 0 :=
      Nat.div_eq_of_lt (hBh _ (ys _).isLt)
    have hz2 : (ys (waveletPerm B h 0 ys p₂)).val / B ^ (h - 0) = 0 :=
      Nat.div_eq_of_lt (hBh _ (ys _).isLt)
    rcases hk with h1 | ⟨_, h2⟩
    · omega
    · exact Fin.lt_def.mpr h2
  have hge : ∀ k : ℕ, ∀ hk : k < n, k ≤ (waveletPerm B h 0 ys ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : (waveletPerm B h 0 ys ⟨k, by omega⟩).val <
          (waveletPerm B h 0 ys ⟨k + 1, hk⟩).val :=
        Fin.lt_def.mp (hstrict (Fin.lt_def.mpr (Nat.lt_succ_self k)))
      have := ih (by omega)
      omega
  have hle : ∀ k : ℕ, ∀ hk : k < n,
      (waveletPerm B h 0 ys ⟨n - 1 - k, by omega⟩).val ≤ n - 1 - k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.le_sub_one_of_lt (waveletPerm B h 0 ys _).isLt
    | succ k ih =>
      intro hk
      have hlt : (waveletPerm B h 0 ys ⟨n - 1 - (k + 1), by omega⟩).val <
          (waveletPerm B h 0 ys ⟨n - 1 - k, by omega⟩).val :=
        Fin.lt_def.mp (hstrict (Fin.lt_def.mpr (by dsimp; omega)))
      have := ih (by omega)
      omega
  have h1 := hge pos.val pos.isLt
  have hpos_mk : (⟨pos.val, pos.isLt⟩ : Fin n) = pos := Fin.ext rfl
  rw [hpos_mk] at h1
  have h2 := hle (n - 1 - pos.val) (by omega)
  have hidx : (⟨n - 1 - (n - 1 - pos.val), by omega⟩ : Fin n) = pos := Fin.ext (by dsimp; omega)
  rw [hidx] at h2
  dsimp only [Equiv.refl_apply]
  omega

/-- Pointer-free recursive descent across wavelet levels `ℓ = 0 .. h` maintaining
`(lo, hi, pos, acc)` via level-`ℓ` rank-select queries `queryLevel`. -/
private def waveletDescend {h S w B : ℕ} (hBpos : 0 < B)
    (queryLevel : Fin h → ℕ → Fin B → ProbeTree S w (ℕ × ℕ)) (rx ry : ℕ) :
    (ℓ : ℕ) → ℓ ≤ h → ℕ → ℕ → ℕ → ℕ → ProbeTree S w ℕ
  | ℓ, hℓ, lo, hi, pos, acc =>
      if hlt : ℓ < h then
        let d : Fin B := ⟨(ry / B ^ (h - 1 - ℓ)) % B, Nat.mod_lt _ hBpos⟩
        (queryLevel ⟨ℓ, hlt⟩ lo d) >>= fun rLo =>
        (queryLevel ⟨ℓ, hlt⟩ hi d) >>= fun rHi =>
        (queryLevel ⟨ℓ, hlt⟩ (lo + pos) d) >>= fun rPos =>
        let lo' := lo + (rHi.1 - rLo.1)
        let hi' := lo' + (rHi.2 - rLo.2)
        let pos' := rPos.2 - rLo.2
        let acc' := acc + (rPos.1 - rLo.1)
        waveletDescend hBpos queryLevel rx ry (ℓ + 1) (by omega) lo' hi' pos' acc'
      else pure acc
termination_by ℓ _ _ _ _ _ => h - ℓ

/-- Lexicographic inequality for base-`B` quotient-remainder decomposition (`r < B`, `d < B`). -/
private theorem mul_add_lt_iff {a r P d B : ℕ} (hr : r < B) (hd : d < B) :
    a * B + r < P * B + d ↔ a < P ∨ (a = P ∧ r < d) := by
  constructor
  · intro h
    rcases lt_trichotomy a P with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, by omega⟩
    · have h1 : (P + 1) * B ≤ a * B := Nat.mul_le_mul_right B hgt
      have h2 : (P + 1) * B = P * B + B := by ring
      omega
  · rintro (hlt | ⟨rfl, hlt⟩)
    · have h1 : (a + 1) * B ≤ P * B := Nat.mul_le_mul_right B hlt
      have h2 : (a + 1) * B = a * B + B := by ring
      omega
    · omega

/-- Uniform `B`-ary Wavelet Tree scheme for 2D rank dominance counting:
produces a SINGLE instance-independent read-only query tree `qTree` (performing at most
`12 * waveletHeight B n` probes on ANY memory) such that every point set `ys : Fin n → Fin n`
encodes into `waveletHeight B n * packedDigitSpace n w B` words with exact `rankDomCount`
answers. -/
theorem waveletDom2D_scheme {n w B : ℕ} (hB : 2 ≤ B) (hn : n < 2 ^ w)
    (hwB : Nat.log 2 B + 1 ≤ w)
    (hsumFit : ((B + 1) * digitsPerWord w B + 1) ^ B ≤ 2 ^ w) :
    let h := waveletHeight B n
    ∃ qTree : ℕ × ℕ → ProbeTree (h * packedDigitSpace n w B) w ℕ,
      (∀ q, IsReadOnly (qTree q)) ∧
      (∀ mem q, (qTree q).probes mem ≤ 12 * h) ∧
      ∀ ys : Fin n → Fin n, ∃ mem : Mem (h * packedDigitSpace n w B) w,
        ∀ rx ry, rx ≤ n → ry ≤ n → (qTree (rx, ry)).eval mem = rankDomCount ys rx ry := by
  classical
  set h := waveletHeight B n
  have hB1 : 1 ≤ B := by omega
  have hBpos : 0 < B := by omega
  obtain ⟨treeDigit, hroD, hprD, hexD⟩ := packedDigitArray_scheme (n := n) hB1 hn hwB hsumFit
  let sz : Fin h → ℕ := fun _ => packedDigitSpace n w B
  have hsumSz : ∑ _ℓ : Fin h, packedDigitSpace n w B = h * packedDigitSpace n w B := by
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  let queryLevel (ℓ : Fin h) (idx : ℕ) (d : Fin B) :
      ProbeTree (∑ _ℓ : Fin h, packedDigitSpace n w B) w (ℕ × ℕ) :=
    shiftTree (blockOffset sz ℓ) (blockOffset_add_le sz ℓ) (treeDigit idx d)
  let qTreeRaw : ℕ × ℕ → ProbeTree (∑ _ℓ : Fin h, packedDigitSpace n w B) w ℕ := fun q =>
    if h1 : n = 0 then pure 0
    else if h2 : n = 1 then
      pure (if q.1 ≥ 1 ∧ q.2 ≥ 1 then 1 else 0)
    else if h3 : n ≤ q.2 then pure (min q.1 n)
    else waveletDescend hBpos queryLevel q.1 q.2 0 (Nat.zero_le h) 0 n q.1 0
  let castTree : ProbeTree (∑ _ℓ : Fin h, packedDigitSpace n w B) w ℕ →
      ProbeTree (h * packedDigitSpace n w B) w ℕ :=
    shiftTree 0 (by rw [zero_add, hsumSz])
  have hdesc_ro : ∀ rx ry ℓ (hℓ : ℓ ≤ h) lo hi pos acc,
      IsReadOnly (waveletDescend hBpos queryLevel rx ry ℓ hℓ lo hi pos acc) := by
    intro rx ry ℓ
    induction hd : h - ℓ generalizing ℓ with
    | zero =>
      intro hℓ lo hi pos acc
      unfold waveletDescend
      have hnot : ¬ ℓ < h := by omega
      simp only [hnot, ↓reduceDIte]
      exact isReadOnly_pure _
    | succ k ih =>
      intro hℓ lo hi pos acc
      unfold waveletDescend
      have hlt : ℓ < h := by omega
      simp only [hlt, ↓reduceDIte]
      refine isReadOnly_bind (isReadOnly_shiftTree _ _ (hroD _ _)) fun _ =>
        isReadOnly_bind (isReadOnly_shiftTree _ _ (hroD _ _)) fun _ =>
        isReadOnly_bind (isReadOnly_shiftTree _ _ (hroD _ _)) fun _ =>
        ih (ℓ + 1) (by omega) (by omega) _ _ _ _
  have hraw_ro : ∀ q, IsReadOnly (qTreeRaw q) := fun q => by
    dsimp only [qTreeRaw]
    split_ifs
    all_goals first
      | exact isReadOnly_pure _
      | exact hdesc_ro q.1 q.2 0 (Nat.zero_le h) 0 n q.1 0
  have hdesc_pr_any : ∀ (mRaw : Mem (∑ _ℓ : Fin h, packedDigitSpace n w B) w)
      rx ry ℓ (hℓ : ℓ ≤ h) lo hi pos acc,
      (waveletDescend hBpos queryLevel rx ry ℓ hℓ lo hi pos acc).probes mRaw ≤ 12 * (h - ℓ) := by
    intro mRaw rx ry ℓ
    induction hd : h - ℓ generalizing ℓ with
    | zero =>
      intro hℓ lo hi pos acc
      unfold waveletDescend
      have hnot : ¬ ℓ < h := by omega
      simp only [hnot, ↓reduceDIte, ProbeTree.probes_pure]
      omega
    | succ k ih =>
      intro hℓ lo hi pos acc
      unfold waveletDescend
      have hlt : ℓ < h := by omega
      simp only [hlt, ↓reduceDIte]
      have hq : ∀ idx d,
          IsReadOnly (queryLevel ⟨ℓ, hlt⟩ idx d) ∧
          (queryLevel ⟨ℓ, hlt⟩ idx d).probes mRaw ≤ 4 := fun idx d => by
        have hro := isReadOnly_shiftTree (blockOffset sz ⟨ℓ, hlt⟩)
          (blockOffset_add_le sz ⟨ℓ, hlt⟩) (hroD idx d)
        let slice : Mem (packedDigitSpace n w B) w := fun j =>
          mRaw ⟨blockOffset sz ⟨ℓ, hlt⟩ + j.val,
            lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (blockOffset_add_le sz ⟨ℓ, hlt⟩)⟩
        have hsp := shiftTree_eval_and_probes (blockOffset sz ⟨ℓ, hlt⟩)
          (blockOffset_add_le sz ⟨ℓ, hlt⟩) (hroD idx d) slice mRaw (fun _ => rfl)
        exact ⟨hro, hsp.2.trans_le (hprD slice idx d)⟩
      set d : Fin B := ⟨(ry / B ^ (h - 1 - ℓ)) % B, Nat.mod_lt _ hBpos⟩
      rw [probes_bind_of_readOnly (hq lo d).1, probes_bind_of_readOnly (hq hi d).1,
        probes_bind_of_readOnly (hq (lo + pos) d).1]
      have h1 := (hq lo d).2
      have h2 := (hq hi d).2
      have h3 := (hq (lo + pos) d).2
      set rLo := (queryLevel ⟨ℓ, hlt⟩ lo d).eval mRaw
      set rHi := (queryLevel ⟨ℓ, hlt⟩ hi d).eval mRaw
      set rPos := (queryLevel ⟨ℓ, hlt⟩ (lo + pos) d).eval mRaw
      have h4 := ih (ℓ + 1) (by omega) (by omega) (lo + (rHi.1 - rLo.1))
        (lo + (rHi.1 - rLo.1) + (rHi.2 - rLo.2)) (rPos.2 - rLo.2) (acc + (rPos.1 - rLo.1))
      omega
  refine ⟨fun q => castTree (qTreeRaw q),
    fun q => isReadOnly_shiftTree 0 _ (hraw_ro q), ?_, fun ys => ?_⟩
  · intro mem q
    let mRaw : Mem (∑ _ℓ : Fin h, packedDigitSpace n w B) w :=
      fun i => mem ⟨0 + i.val, by rw [zero_add]; exact lt_of_lt_of_eq i.isLt hsumSz⟩
    have hsp := shiftTree_eval_and_probes 0 (by rw [zero_add, hsumSz]) (hraw_ro q) mRaw mem
      (fun _ => rfl)
    rw [hsp.2]
    dsimp only [qTreeRaw]
    split_ifs
    all_goals first
      | (simp; done)
      | exact (hdesc_pr_any mRaw q.1 q.2 0 (Nat.zero_le h) 0 n q.1 0).trans_eq (by simp)
  · let seq : Fin h → Fin n → Fin B := fun ℓ pos =>
      ⟨((ys (waveletPerm B h ℓ.val ys pos)).val / B ^ (h - 1 - ℓ.val)) % B, Nat.mod_lt _ hBpos⟩
    choose memL hevL using fun ℓ : Fin h => hexD (seq ℓ)
    let totalMem : Mem (∑ _ℓ : Fin h, packedDigitSpace n w B) w := concatBlocks sz memL
    let finalMem : Mem (h * packedDigitSpace n w B) w :=
      fun i => totalMem ⟨i.val, hsumSz.symm ▸ i.isLt⟩
    have hdesc_eval : ∀ rx ry, rx ≤ n → ry < B ^ h →
        ∀ ℓ (hℓ : ℓ ≤ h),
        let P := ry / B ^ (h - ℓ)
        let lo := (univ.filter fun i : Fin n => (ys i).val / B ^ (h - ℓ) < P).card
        let hi := (univ.filter fun i : Fin n => (ys i).val / B ^ (h - ℓ) < P + 1).card
        let pos := (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val / B ^ (h - ℓ) = P).card
        let acc := (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val / B ^ (h - ℓ) < P).card
        (waveletDescend hBpos queryLevel rx ry ℓ hℓ lo hi pos acc).eval totalMem =
          rankDomCount ys rx ry := by
      intro rx ry hrx hry ℓ
      induction hd : h - ℓ generalizing ℓ with
      | zero =>
        intro hℓ P lo hi pos acc
        unfold waveletDescend
        have hnot : ¬ ℓ < h := by omega
        simp only [hnot, ↓reduceDIte, ProbeTree.eval_pure]
        dsimp only [acc, P]
        simp only [pow_zero, Nat.div_one]
        rfl
      | succ k ih =>
        intro hℓ P lo hi pos acc
        unfold waveletDescend
        have hlt : ℓ < h := by omega
        simp only [hlt, ↓reduceDIte]
        set d : Fin B := ⟨(ry / B ^ (h - 1 - ℓ)) % B, Nat.mod_lt _ hBpos⟩
        have hlo_le : lo ≤ n := (card_filter_le _ _).trans_eq (Fintype.card_fin n)
        have hhi_le : hi ≤ n := (card_filter_le _ _).trans_eq (Fintype.card_fin n)
        have hpos_le : lo + pos ≤ hi := by
          have hdisj : Disjoint
              (univ.filter fun i : Fin n => (ys i).val / B ^ (k + 1) < P)
              (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val / B ^ (k + 1) = P) :=
            Finset.disjoint_left.mpr fun i h1 h2 => by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.2; omega
          have hsub : (univ.filter fun i : Fin n => (ys i).val / B ^ (k + 1) < P) ∪
              (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val / B ^ (k + 1) = P) ⊆
              univ.filter fun i : Fin n => (ys i).val / B ^ (k + 1) < P + 1 := by
            intro i hi_mem
            rcases mem_union.mp hi_mem with h1 | h2
            · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp h1).2; omega⟩
            · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp h2).2.2; omega⟩
          dsimp only [lo, pos, hi]
          rw [← card_union_of_disjoint hdisj]
          exact card_le_card hsub
        have hq_ev : ∀ idx, idx ≤ n →
            (queryLevel ⟨ℓ, hlt⟩ idx d).nextMem totalMem = totalMem ∧
            (queryLevel ⟨ℓ, hlt⟩ idx d).eval totalMem =
              (digitCountLt (seq ⟨ℓ, hlt⟩) idx d, digitCountEq (seq ⟨ℓ, hlt⟩) idx d) :=
            fun idx hidx => by
          have hro := isReadOnly_shiftTree _ (blockOffset_add_le sz ⟨ℓ, hlt⟩) (hroD idx d)
          have hsp := shiftTree_eval_and_probes (blockOffset sz ⟨ℓ, hlt⟩)
            (blockOffset_add_le sz ⟨ℓ, hlt⟩) (hroD idx d) (memL ⟨ℓ, hlt⟩) totalMem
            (fun i => concatBlocks_apply sz memL ⟨ℓ, hlt⟩ i)
          exact ⟨hro.nextMem_eq totalMem, hsp.1.trans (hevL ⟨ℓ, hlt⟩ idx d hidx)⟩
        simp only [ProbeTree.eval_bind, (hq_ev lo hlo_le).1, (hq_ev lo hlo_le).2,
          (hq_ev hi hhi_le).1, (hq_ev hi hhi_le).2,
          (hq_ev (lo + pos) (hpos_le.trans hhi_le)).1, (hq_ev (lo + pos) (hpos_le.trans hhi_le)).2]
        -- Identify the next-level prefix `P' = ry / B ^ (h - (ℓ + 1)) = P * B + d.val`
        have hpow_step : B ^ (h - ℓ) = B ^ (h - (ℓ + 1)) * B := by
          have : h - ℓ = (h - (ℓ + 1)) + 1 := by omega
          rw [this, pow_succ]
        have hP'_eq : ry / B ^ (h - (ℓ + 1)) = P * B + d.val := by
          have hsub_eq : h - 1 - ℓ = h - (ℓ + 1) := by omega
          have hdiv : (ry / B ^ (h - (ℓ + 1))) / B = P := by
            dsimp only [P]
            rw [Nat.div_div_eq_div_mul, ← hpow_step, hd]
          have hmod : (ry / B ^ (h - (ℓ + 1))) % B = d.val := by
            dsimp only [d]; rw [hsub_eq]
          have := Nat.div_add_mod (ry / B ^ (h - (ℓ + 1))) B
          rw [hdiv, hmod, mul_comm B P] at this
          exact this.symm
        -- Key characterization of positions `q : Fin n` in `[lo, hi)` and `[lo, lo + pos)`
        let perm := waveletPerm B h ℓ ys
        have hmono := waveletPerm_strictMono B h ℓ ys
        have hnode_mem : ∀ q : Fin n,
            (lo ≤ q.val ∧ q.val < hi) ↔ (ys (perm q)).val / B ^ (h - ℓ) = P := fun q => by
          have h1 := waveletPerm_prefix_lt_iff B h ℓ ys P q
          have h2 := waveletPerm_prefix_lt_iff B h ℓ ys (P + 1) q
          rw [hd] at h1 h2
          change q.val < lo ↔ _ at h1
          change q.val < hi ↔ _ at h2
          dsimp only [perm]; rw [hd]
          omega
        have hpos_mem : ∀ q : Fin n,
            (lo ≤ q.val ∧ q.val < lo + pos) ↔
              ((perm q).val < rx ∧ (ys (perm q)).val / B ^ (h - ℓ) = P) := by
          intro q
          let nodeSet : Finset (Fin n) := univ.filter fun j : Fin n =>
            (ys (perm j)).val / B ^ (h - ℓ) = P
          let hitSet : Finset (Fin n) := univ.filter fun j : Fin n =>
            (perm j).val < rx ∧ (ys (perm j)).val / B ^ (h - ℓ) = P
          have hhit_card : hitSet.card = pos := by
            dsimp only [pos]; rw [← hd]
            refine Finset.card_bij (fun j _ => perm j)
              (fun j hj => by simp only [hitSet, mem_filter, mem_univ, true_and] at hj ⊢; exact hj)
              (fun _ _ _ _ h => perm.injective h)
              (fun i hi => ⟨perm.symm i, by
                simp only [hitSet, mem_filter, mem_univ, true_and] at hi ⊢; simpa using hi,
                perm.apply_symm_apply i⟩)
          have hdown_node : ∀ q₁ q₂ : Fin n,
              q₁ ≤ q₂ → q₁ ∈ nodeSet → q₂ ∈ hitSet → q₁ ∈ hitSet := by
            intro q₁ q₂ hle h1 h2
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact h2
            · have h1p := (mem_filter.mp h1).2
              have h2p := (mem_filter.mp h2).2
              have hk := Prod.Lex.toLex_lt_toLex.mp (hmono hlt)
              rcases hk with hlt_p | ⟨_, hlt_i⟩
              · dsimp only [perm] at h1p h2p; omega
              · exact mem_filter.mpr ⟨mem_univ _, lt_trans hlt_i h2p.1, h1p⟩
          constructor
          · intro ⟨hloq, hltq⟩
            have hqnode : q ∈ nodeSet := mem_filter.mpr ⟨mem_univ _, (hnode_mem q).mp ⟨hloq,
              lt_of_lt_of_le hltq hpos_le⟩⟩
            by_contra hnot
            have hsub : hitSet ⊆ (univ.filter fun j : Fin n => lo ≤ j.val ∧ j.val < q.val) := by
              intro j hj
              have hjnode := (hnode_mem j).mpr (mem_filter.mp hj).2.2
              refine mem_filter.mpr ⟨mem_univ _, hjnode.1, ?_⟩
              by_contra hge
              exact hnot (mem_filter.mp (hdown_node q j (not_lt.mp hge) hqnode hj)).2
            have hcard_int : (univ.filter fun j : Fin n => lo ≤ j.val ∧ j.val < q.val).card =
                q.val - lo := by
              refine Finset.card_bij (fun j _ => j.val)
                (fun j hj => mem_Ico.mpr (mem_filter.mp hj).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun x hx => ⟨⟨x, lt_trans (mem_Ico.mp hx).2 q.isLt⟩,
                  mem_filter.mpr ⟨mem_univ _, mem_Ico.mp hx⟩, rfl⟩)
                |>.trans (Nat.card_Ico lo q.val)
            have := (card_le_card hsub).trans_eq hcard_int
            omega
          · intro ⟨hrxq, hPq⟩
            have hqhit : q ∈ hitSet := mem_filter.mpr ⟨mem_univ _, hrxq, hPq⟩
            have hqnode := (hnode_mem q).mpr hPq
            refine ⟨hqnode.1, ?_⟩
            have hsub : (univ.filter fun j : Fin n => lo ≤ j.val ∧ j.val ≤ q.val) ⊆ hitSet := by
              intro j hj
              have hj' := (mem_filter.mp hj).2
              have hjnode : j ∈ nodeSet := mem_filter.mpr ⟨mem_univ _,
                (hnode_mem j).mp ⟨hj'.1, lt_of_le_of_lt hj'.2 hqnode.2⟩⟩
              exact hdown_node j q (Fin.le_iff_val_le_val.mpr hj'.2) hjnode hqhit
            have hcard_int : (univ.filter fun j : Fin n => lo ≤ j.val ∧ j.val ≤ q.val).card =
                q.val + 1 - lo := by
              refine Finset.card_bij (fun j _ => j.val)
                (fun j hj => mem_Icc.mpr (mem_filter.mp hj).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun x hx => ⟨⟨x, lt_of_le_of_lt (mem_Icc.mp hx).2 q.isLt⟩,
                  mem_filter.mpr ⟨mem_univ _, mem_Icc.mp hx⟩, rfl⟩)
                |>.trans (Nat.card_Icc lo q.val)
            have := hcard_int.symm.trans_le ((card_le_card hsub).trans_eq hhit_card)
            omega
        -- Helper: difference of prefix counts on `[lo, hi2)`
        have hdiff_lt : ∀ hi2, lo ≤ hi2 →
            digitCountLt (seq ⟨ℓ, hlt⟩) hi2 d - digitCountLt (seq ⟨ℓ, hlt⟩) lo d =
              (univ.filter fun q : Fin n =>
                lo ≤ q.val ∧ q.val < hi2 ∧ seq ⟨ℓ, hlt⟩ q < d).card :=
          fun _ hle => digitCountLt_sub (seq ⟨ℓ, hlt⟩) hle d
        have hdiff_eq : ∀ hi2, lo ≤ hi2 →
            digitCountEq (seq ⟨ℓ, hlt⟩) hi2 d - digitCountEq (seq ⟨ℓ, hlt⟩) lo d =
              (univ.filter fun q : Fin n =>
                lo ≤ q.val ∧ q.val < hi2 ∧ seq ⟨ℓ, hlt⟩ q = d).card :=
          fun _ hle => digitCountEq_sub (seq ⟨ℓ, hlt⟩) hle d
        -- Next-level prefix arithmetic for any `y : ℕ`
        have hy_step : ∀ y : ℕ,
            y / B ^ (h - (ℓ + 1)) = (y / B ^ (h - ℓ)) * B + (y / B ^ (h - 1 - ℓ)) % B := by
          intro y
          have hsub_eq : h - 1 - ℓ = h - (ℓ + 1) := by omega
          have hdiv : (y / B ^ (h - (ℓ + 1))) / B = y / B ^ (h - ℓ) := by
            rw [Nat.div_div_eq_div_mul, ← hpow_step]
          have := Nat.div_add_mod (y / B ^ (h - (ℓ + 1))) B
          rw [hdiv, mul_comm B] at this
          rw [hsub_eq]
          exact this.symm
        -- Match the 4 updated arguments `(lo', hi', pos', acc')` to the level `ℓ + 1` invariants
        have hlo_le_hi : lo ≤ hi := by
          refine card_le_card fun i hi_mem =>
            mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hi_mem).2; omega⟩
        have hlo'_eq : lo + (digitCountLt (seq ⟨ℓ, hlt⟩) hi d - digitCountLt (seq ⟨ℓ, hlt⟩) lo d) =
            (univ.filter fun i : Fin n =>
              (ys i).val / B ^ (h - (ℓ + 1)) < ry / B ^ (h - (ℓ + 1))).card := by
          rw [hdiff_lt hi hlo_le_hi]
          have hbij : (univ.filter fun q : Fin n =>
                lo ≤ q.val ∧ q.val < hi ∧ seq ⟨ℓ, hlt⟩ q < d).card =
              (univ.filter fun i : Fin n =>
                (ys i).val / B ^ (h - ℓ) = P ∧ (ys i).val / B ^ (h - 1 - ℓ) % B < d.val).card := by
            refine Finset.card_bij (fun q _ => perm q)
              (fun q hq => by
                have hq' := (mem_filter.mp hq).2
                exact mem_filter.mpr ⟨mem_univ _, (hnode_mem q).mp ⟨hq'.1, hq'.2.1⟩,
                  Fin.lt_def.mp hq'.2.2⟩)
              (fun _ _ _ _ h => perm.injective h)
              (fun i hi_mem => by
                have hi' := (mem_filter.mp hi_mem).2
                refine ⟨perm.symm i, mem_filter.mpr ⟨mem_univ _, ?_⟩, perm.apply_symm_apply i⟩
                have hnd := (hnode_mem (perm.symm i)).mpr (by simpa [perm] using hi'.1)
                refine ⟨hnd.1, hnd.2, ?_⟩
                exact Fin.lt_def.mpr (by simpa [seq, perm] using hi'.2))
          rw [hbij]
          have hpart : (univ.filter fun i : Fin n =>
                (ys i).val / B ^ (h - (ℓ + 1)) < ry / B ^ (h - (ℓ + 1))) =
              (univ.filter fun i : Fin n => (ys i).val / B ^ (h - ℓ) < P) ∪
              (univ.filter fun i : Fin n =>
                (ys i).val / B ^ (h - ℓ) = P ∧ (ys i).val / B ^ (h - 1 - ℓ) % B < d.val) := by
            ext i
            simp only [mem_union, mem_filter, mem_univ, true_and, hP'_eq, hy_step (ys i).val]
            exact mul_add_lt_iff (Nat.mod_lt _ hBpos) d.isLt
          have hdisj : Disjoint
              (univ.filter fun i : Fin n => (ys i).val / B ^ (h - ℓ) < P)
              (univ.filter fun i : Fin n =>
                (ys i).val / B ^ (h - ℓ) = P ∧ (ys i).val / B ^ (h - 1 - ℓ) % B < d.val) :=
            Finset.disjoint_left.mpr fun i h1 h2 => by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
          dsimp only [lo]; rw [← hd, hpart, card_union_of_disjoint hdisj]
        have hhi'_eq : lo + (digitCountLt (seq ⟨ℓ, hlt⟩) hi d - digitCountLt (seq ⟨ℓ, hlt⟩) lo d) +
            (digitCountEq (seq ⟨ℓ, hlt⟩) hi d - digitCountEq (seq ⟨ℓ, hlt⟩) lo d) =
            (univ.filter fun i : Fin n =>
              (ys i).val / B ^ (h - (ℓ + 1)) < ry / B ^ (h - (ℓ + 1)) + 1).card := by
          rw [hlo'_eq, hdiff_eq hi hlo_le_hi]
          have hbij : (univ.filter fun q : Fin n =>
                lo ≤ q.val ∧ q.val < hi ∧ seq ⟨ℓ, hlt⟩ q = d).card =
              (univ.filter fun i : Fin n =>
                (ys i).val / B ^ (h - (ℓ + 1)) = ry / B ^ (h - (ℓ + 1))).card := by
            refine Finset.card_bij (fun q _ => perm q)
              (fun q hq => by
                have hq' := (mem_filter.mp hq).2
                have h1 := (hnode_mem q).mp ⟨hq'.1, hq'.2.1⟩
                have h2 := congrArg Fin.val hq'.2.2
                exact mem_filter.mpr ⟨mem_univ _, by
                  rw [hP'_eq, hy_step, h1]; exact congrArg (P * B + ·) h2⟩)
              (fun _ _ _ _ h => perm.injective h)
              (fun i hi_mem => by
                have hi' := (mem_filter.mp hi_mem).2
                rw [hP'_eq, hy_step] at hi'
                have hmod_lt : (ys i).val / B ^ (h - 1 - ℓ) % B < B := Nat.mod_lt _ hBpos
                have hd_lt : d.val < B := d.isLt
                have h1 : (ys i).val / B ^ (h - ℓ) = P := by
                  have := congrArg (· / B) hi'
                  rw [Nat.mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hmod_lt,
                    Nat.mul_comm P B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hd_lt] at this
                  omega
                have h2 : (ys i).val / B ^ (h - 1 - ℓ) % B = d.val := by rw [h1] at hi'; omega
                refine ⟨perm.symm i, mem_filter.mpr ⟨mem_univ _, ?_⟩, perm.apply_symm_apply i⟩
                have hnd := (hnode_mem (perm.symm i)).mpr (by simpa [perm] using h1)
                exact ⟨hnd.1, hnd.2, Fin.ext (by simpa [seq, perm] using h2)⟩)
          rw [hbij]
          have hpart : (univ.filter fun i : Fin n =>
                (ys i).val / B ^ (h - (ℓ + 1)) < ry / B ^ (h - (ℓ + 1)) + 1) =
              (univ.filter fun i : Fin n =>
                (ys i).val / B ^ (h - (ℓ + 1)) < ry / B ^ (h - (ℓ + 1))) ∪
              (univ.filter fun i : Fin n =>
                (ys i).val / B ^ (h - (ℓ + 1)) = ry / B ^ (h - (ℓ + 1))) := by
            ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
          have hdisj : Disjoint
              (univ.filter fun i : Fin n =>
                (ys i).val / B ^ (h - (ℓ + 1)) < ry / B ^ (h - (ℓ + 1)))
              (univ.filter fun i : Fin n =>
                (ys i).val / B ^ (h - (ℓ + 1)) = ry / B ^ (h - (ℓ + 1))) :=
            Finset.disjoint_left.mpr fun i h1 h2 => by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          rw [hpart, card_union_of_disjoint hdisj]
        have hpos'_eq : digitCountEq (seq ⟨ℓ, hlt⟩) (lo + pos) d -
              digitCountEq (seq ⟨ℓ, hlt⟩) lo d =
            (univ.filter fun i : Fin n =>
              i.val < rx ∧ (ys i).val / B ^ (h - (ℓ + 1)) = ry / B ^ (h - (ℓ + 1))).card := by
          rw [hdiff_eq (lo + pos) (Nat.le_add_right lo pos)]
          refine Finset.card_bij (fun q _ => perm q)
            (fun q hq => by
              have hq' := (mem_filter.mp hq).2
              have h1 := (hpos_mem q).mp ⟨hq'.1, hq'.2.1⟩
              have h2 := congrArg Fin.val hq'.2.2
              exact mem_filter.mpr ⟨mem_univ _, h1.1, by
                rw [hP'_eq, hy_step, h1.2]; exact congrArg (P * B + ·) h2⟩)
            (fun _ _ _ _ h => perm.injective h)
            (fun i hi_mem => by
              have hi' := (mem_filter.mp hi_mem).2
              have heq_y := hi'.2
              rw [hP'_eq, hy_step] at heq_y
              have hmod_lt : (ys i).val / B ^ (h - 1 - ℓ) % B < B := Nat.mod_lt _ hBpos
              have hd_lt : d.val < B := d.isLt
              have h1 : (ys i).val / B ^ (h - ℓ) = P := by
                have := congrArg (· / B) heq_y
                rw [Nat.mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hmod_lt,
                  Nat.mul_comm P B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hd_lt] at this
                omega
              have h2 : (ys i).val / B ^ (h - 1 - ℓ) % B = d.val := by rw [h1] at heq_y; omega
              refine ⟨perm.symm i, mem_filter.mpr ⟨mem_univ _, ?_⟩, perm.apply_symm_apply i⟩
              have hp := (hpos_mem (perm.symm i)).mpr (by simpa [perm] using And.intro hi'.1 h1)
              exact ⟨hp.1, hp.2, Fin.ext (by simpa [seq, perm] using h2)⟩)
        have hacc'_eq : acc + (digitCountLt (seq ⟨ℓ, hlt⟩) (lo + pos) d -
              digitCountLt (seq ⟨ℓ, hlt⟩) lo d) =
            (univ.filter fun i : Fin n =>
              i.val < rx ∧ (ys i).val / B ^ (h - (ℓ + 1)) < ry / B ^ (h - (ℓ + 1))).card := by
          rw [hdiff_lt (lo + pos) (Nat.le_add_right lo pos)]
          have hbij : (univ.filter fun q : Fin n =>
                lo ≤ q.val ∧ q.val < lo + pos ∧ seq ⟨ℓ, hlt⟩ q < d).card =
              (univ.filter fun i : Fin n => i.val < rx ∧
                (ys i).val / B ^ (h - ℓ) = P ∧ (ys i).val / B ^ (h - 1 - ℓ) % B < d.val).card := by
            refine Finset.card_bij (fun q _ => perm q)
              (fun q hq => by
                have hq' := (mem_filter.mp hq).2
                have h1 := (hpos_mem q).mp ⟨hq'.1, hq'.2.1⟩
                exact mem_filter.mpr ⟨mem_univ _, h1.1, h1.2, Fin.lt_def.mp hq'.2.2⟩)
              (fun _ _ _ _ h => perm.injective h)
              (fun i hi_mem => by
                have hi' := (mem_filter.mp hi_mem).2
                refine ⟨perm.symm i, mem_filter.mpr ⟨mem_univ _, ?_⟩, perm.apply_symm_apply i⟩
                have hp := (hpos_mem (perm.symm i)).mpr
                  (by simpa [perm] using And.intro hi'.1 hi'.2.1)
                exact ⟨hp.1, hp.2, Fin.lt_def.mpr (by simpa [seq, perm] using hi'.2.2)⟩)
          rw [hbij]
          have hpart : (univ.filter fun i : Fin n =>
                i.val < rx ∧ (ys i).val / B ^ (h - (ℓ + 1)) < ry / B ^ (h - (ℓ + 1))) =
              (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val / B ^ (h - ℓ) < P) ∪
              (univ.filter fun i : Fin n => i.val < rx ∧
                (ys i).val / B ^ (h - ℓ) = P ∧ (ys i).val / B ^ (h - 1 - ℓ) % B < d.val) := by
            ext i
            simp only [mem_union, mem_filter, mem_univ, true_and, hP'_eq, hy_step (ys i).val]
            rw [mul_add_lt_iff (Nat.mod_lt _ hBpos) d.isLt]
            tauto
          have hdisj : Disjoint
              (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val / B ^ (h - ℓ) < P)
              (univ.filter fun i : Fin n => i.val < rx ∧
                (ys i).val / B ^ (h - ℓ) = P ∧ (ys i).val / B ^ (h - 1 - ℓ) % B < d.val) :=
            Finset.disjoint_left.mpr fun i h1 h2 => by
              have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2.1; omega
          dsimp only [acc]; rw [← hd, hpart, card_union_of_disjoint hdisj]
        rw [hhi'_eq, hlo'_eq, hpos'_eq, hacc'_eq]
        have hk' : h - (ℓ + 1) = k := by omega
        simpa only [hk'] using ih (ℓ + 1) hk' (by omega)
    have hagree : ∀ i : Fin (∑ _ℓ : Fin h, packedDigitSpace n w B),
        finalMem ⟨0 + i.val, by rw [zero_add]; exact lt_of_lt_of_eq i.isLt hsumSz⟩ =
          totalMem i := fun i => by
      simp [finalMem]
    refine ⟨finalMem, fun rx ry hrx hry => ?_⟩
    have hsp := shiftTree_eval_and_probes 0 (by rw [zero_add, hsumSz]) (hraw_ro (rx, ry))
      totalMem finalMem hagree
    rw [hsp.1]
    dsimp only [qTreeRaw]
    split_ifs with h1 h2 hcond h3
    · rw [ProbeTree.eval_pure]
      unfold rankDomCount
      have hemp : (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val < ry) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro i _; have := i.isLt; omega
      rw [hemp, card_empty]
    · rw [ProbeTree.eval_pure]
      unfold rankDomCount
      let z : Fin n := ⟨0, by omega⟩
      have hz_eq : ∀ i : Fin n, i = z := fun i => Fin.ext (by have := i.isLt; omega)
      have hyz : (ys z).val = 0 := by have := (ys z).isLt; omega
      have hall : (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val < ry) = univ := by
        ext i
        rw [hz_eq i]
        simp only [mem_filter, mem_univ, true_and, iff_true, z, hyz]
        omega
      rw [hall, card_univ, Fintype.card_fin]
      exact h2.symm
    · rw [ProbeTree.eval_pure]
      unfold rankDomCount
      let z : Fin n := ⟨0, by omega⟩
      have hz_eq : ∀ i : Fin n, i = z := fun i => Fin.ext (by have := i.isLt; omega)
      have hyz : (ys z).val = 0 := by have := (ys z).isLt; omega
      have hemp : (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val < ry) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro i hi
        rw [hz_eq i] at hi
        have := (mem_filter.mp hi).2
        dsimp only [z] at this
        omega
      rw [hemp, card_empty]
    · rw [ProbeTree.eval_pure]
      unfold rankDomCount
      have hsub : (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val < ry) =
          univ.filter fun i : Fin n => i.val < rx := by
        ext i; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le (ys i).isLt h3⟩⟩
      rw [hsub, min_eq_left hrx]
      exact (Finset.card_bij (fun i _ => i.val)
        (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun x hx => ⟨⟨x, lt_of_lt_of_le (mem_range.mp hx) hrx⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp hx⟩, rfl⟩)
        |>.trans (card_range rx)).symm
    · have hry_lt : ry < B ^ h := lt_pow_waveletHeight hB (not_le.mp h3)
      have h0_div : ∀ y < n, y / B ^ (h - 0) = 0 := fun y hy =>
        Nat.div_eq_of_lt (by simpa using lt_pow_waveletHeight hB hy)
      have hry0 : ry / B ^ (h - 0) = 0 := Nat.div_eq_of_lt (by simpa using hry_lt)
      have hlo0 : (univ.filter fun i : Fin n =>
            (ys i).val / B ^ (h - 0) < ry / B ^ (h - 0)).card = 0 := by
        rw [hry0, card_eq_zero]; ext i; simp
      have hhi0 : (univ.filter fun i : Fin n =>
            (ys i).val / B ^ (h - 0) < ry / B ^ (h - 0) + 1).card = n := by
        rw [hry0]
        have hall : (univ.filter fun i : Fin n => (ys i).val / B ^ (h - 0) < 1) = univ := by
          ext i
          simp only [mem_filter, mem_univ, true_and, iff_true]
          rw [h0_div (ys i).val (ys i).isLt]
          decide
        rw [hall, card_univ, Fintype.card_fin]
      have hpos0 : (univ.filter fun i : Fin n =>
            i.val < rx ∧ (ys i).val / B ^ (h - 0) = ry / B ^ (h - 0)).card = rx := by
        rw [hry0]
        have heq : (univ.filter fun i : Fin n => i.val < rx ∧ (ys i).val / B ^ (h - 0) = 0) =
            univ.filter fun i : Fin n => i.val < rx := by
          ext i
          simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
          intro _
          exact h0_div (ys i).val (ys i).isLt
        rw [heq]
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun x hx => ⟨⟨x, lt_of_lt_of_le (mem_range.mp hx) hrx⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hx⟩, rfl⟩)
          |>.trans (card_range rx)
      have hacc0 : (univ.filter fun i : Fin n =>
            i.val < rx ∧ (ys i).val / B ^ (h - 0) < ry / B ^ (h - 0)).card = 0 := by
        rw [hry0, card_eq_zero]; ext i; simp
      have hev := hdesc_eval rx ry hrx hry_lt 0 (Nat.zero_le h)
      simpa only [hlo0, hhi0, hpos0, hacc0] using hev

/-- Exact 2D dominance counting via a `B`-ary Wavelet Tree (`StaticCellProbeDS`, corollary of
`waveletDom2D_scheme`). -/
theorem waveletDom2D_exists {n w B : ℕ} (hB : 2 ≤ B) (hn : n < 2 ^ w)
    (hwB : Nat.log 2 B + 1 ≤ w)
    (hsumFit : ((B + 1) * digitsPerWord w B + 1) ^ B ≤ 2 ^ w)
    (ys : Fin n → Fin n) :
    let h := waveletHeight B n
    ∃ D : StaticCellProbeDS (ℕ × ℕ) ℕ,
      D.space = h * packedDigitSpace n w B ∧
      D.wordBits = w ∧
      (∀ q, IsReadOnly (D.queryTree q)) ∧
      (∀ q, D.queryProbes q ≤ 12 * h) ∧
      (∀ rx ry, rx ≤ n → ry ≤ n → D.answer (rx, ry) = rankDomCount ys rx ry) := by
  obtain ⟨qTree, hro, hpr, hex⟩ := waveletDom2D_scheme hB hn hwB hsumFit
  obtain ⟨mem, hev⟩ := hex ys
  let D : StaticCellProbeDS (ℕ × ℕ) ℕ := ⟨_, w, mem, qTree⟩
  refine ⟨D, rfl, rfl, hro, fun q => ?_, fun rx ry hrx hry => ?_⟩
  · rw [D.queryProbes_eq]
    exact hpr mem q
  · rw [D.answer_eq]
    exact hev rx ry hrx hry


end Papers.arxiv_2601_09489
