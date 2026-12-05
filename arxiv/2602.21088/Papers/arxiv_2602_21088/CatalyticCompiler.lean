module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Edenhofer, "A Space-space Trade-off
   for Directed st-Connectivity", arXiv:2602.21088, https://arxiv.org/abs/2602.21088. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21088.CatalyticRAM
public import Papers.arxiv_2602_21088.CRRToBinaryLogSpaceQM
public import Papers.arxiv_2602_21088.CRRWalkEngine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Catalyst `CatalyticRAM` Compiler and Shared Complexity Bounds

Provides reusable compilation and asymptotic-bound machinery shared by the `STCON` space-space
trade-off (`CatalyticSavitch.lean`) and the `NSPACE(S)` trade-off (`NspaceTradeoff.lean`):

* `CatalyticRAM.computableInCatalyticSpace_of_bounded`: eliminates arbitrary-catalyst time
  dependence via finite-prefix agreement (`catReadNat`/`catWriteNat` on `[0, cap a)`), compiling
  any bounded-catalyst `CatalyticRAM` directly into a genuine catalytic `MultiTapeTM`.
* `alg2Mod_bounds` and `crrWalk_bounds`: unified `Nat.log2` and catalytic-size bounds for
  `Alg2ModState` and `CRRWalkState`, applicable simultaneously to `STCON` (`n = I.n`) and
  `NSPACE(S)` configuration graphs (`n = vertexBound B + 1`).
* `lastTruePos` and `take_map_testBit_eq_encNat`: black-box two-pass exact binary trimming from
  fixed-width `N`-bit LSB-first streams to canonical `encNat x = x.bits`.
* `frame_getElem?_even`, `frame_getElem?_odd`, `frame_getElem?_end`: random-access indexing
  lemmas for streaming binary-framed `encNat` headers (`encPair encNat ...`).

## Main results

* `Papers.arxiv_2602_21088.CatalyticRAM.computableInCatalyticSpace_of_bounded`
* `Papers.arxiv_2602_21088.alg2Mod_bounds`, `Papers.arxiv_2602_21088.crrWalk_bounds`
* `Papers.arxiv_2602_21088.take_map_testBit_eq_encNat`
-/

public section

namespace Papers.arxiv_2602_21088

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-! ### Part 1: Bounded-Catalyst `CatalyticRAM` Compiler -/

/-- Viewing an `encNat`-producing `ComputableInSpace` function as an `encBits`-producing one
(since `encBits (encNat n) = encNat n`). -/
theorem computableInSpace_encNat_to_encBits {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {f : α → ℕ} (hf : ComputableInSpace f enc encNat S) :
    ComputableInSpace (fun a => encNat (f a)) enc encBits S :=
  hf

/-- Viewing an `encBool`-producing `ComputableInSpace` function as a 1-bit `encBits`-producing one
(since `encBits [b] = [b] = encBool b`). -/
theorem computableInSpace_encBool_to_encBits {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {f : α → Bool} (hf : ComputableInSpace f enc encBool S) :
    ComputableInSpace (fun a => [f a]) enc encBits S :=
  hf

/-- Any function computable in `O(Nat.log2 n + 1)` space from `encNat` is computable in linear
space `O((encNat n).length)` from `encNat`. -/
theorem computableInSpace_natLog2_to_len {β : Type} {encOut : β ↪ List Bool} {f : ℕ → β}
    (hf : ComputableInSpace f encNat encOut fun n => Nat.log2 n + 1) :
    ComputableInSpace f encNat encOut fun n => (encNat n).length := by
  obtain ⟨t, c, hcomp, hlen⟩ := hf
  have hbound : ∀ n, c * (Nat.log2 n + 1 + 1) ≤ 2 * c * ((encNat n).length + 1) := by
    intro n
    have h2 : Nat.log2 n ≤ (encNat n).length := natLog2_le_length_encNat n
    have h3 : Nat.log2 n + 1 + 1 ≤ 2 * ((encNat n).length + 1) := by omega
    calc c * (Nat.log2 n + 1 + 1) ≤ c * (2 * ((encNat n).length + 1)) := Nat.mul_le_mul_left c h3
      _ = 2 * c * ((encNat n).length + 1) := by ring
  exact ⟨t, 2 * c, hcomp.mono (fun _ => le_rfl) hbound, fun n => (hlen n).trans (hbound n)⟩

/-- **Bounded-Catalyst `CatalyticRAM` Compiler**: given a `CatalyticRAM` whose runs from any
initial catalyst `cat : ℤ → Bool` halt, access only catalytic cells `< cap a`, stay within encoded
state length `cS * S a`, restore `cat` identically, and produce `encOut (f a)`, compiles `M` into
a genuine catalytic `MultiTapeTM` with catalyst-independent time bound, regular workspace
`O(S a)`, and exact catalytic space `max (cap a) 1`. -/
theorem CatalyticRAM.computableInCatalyticSpace_of_bounded
    {α β : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {σ : Type} {encS : σ ↪ List Bool} (M : CatalyticRAM σ)
    (hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length)
    (hcatIdx : ComputableInSpace M.catIdx encS encNat fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (CatalyticQueryMachine.encCatStateRead encS) encS
      fun p => (CatalyticQueryMachine.encCatStateRead encS p).length)
    (hcatWrite : ComputableInSpace M.catWrite (CatalyticQueryMachine.encCatStateRead encS) encBool
      fun p => (CatalyticQueryMachine.encCatStateRead encS p).length)
    (hemit : ComputableInSpace M.emit (CatalyticQueryMachine.encCatStateRead encS) encBits
      fun p => (CatalyticQueryMachine.encCatStateRead encS p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (hfinish : ComputableInSpace M.finish encS encBits fun s => (encS s).length)
    {start : α → σ} {f : α → β} (S cap : α → ℕ) {cS : ℕ}
    (hinit : ComputableInSpace start enc encS S)
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hlogCap : ∀ a, Nat.log2 (cap a) + 1 ≤ S a)
    (hexec : ∀ a (cat : ℤ → Bool), ∃ T,
      M.halted (M.runFrom (enc a) (start a) cat T).1 = true ∧
      (∀ t < T, M.halted (M.runFrom (enc a) (start a) cat t).1 = false ∧
        M.catIdx (M.runFrom (enc a) (start a) cat t).1 < cap a) ∧
      (∀ t ≤ T, (encS (M.runFrom (enc a) (start a) cat t).1).length ≤ cS * S a) ∧
      (M.runFrom (enc a) (start a) cat T).2 = cat ∧
      M.outputFrom (enc a) (start a) cat T = encOut (f a)) :
    ∃ t c, ComputableInCatalyticTimeAndSpace f enc encOut t (fun a => c * S a)
      (fun a => max (cap a) 1) := by
  classical
  let timeOfBits (a : α) (bits : Fin (2 ^ cap a)) : ℕ :=
    (hexec a (catWriteNat (fun _ => false) (cap a) bits.val)).choose
  let timeBound (a : α) : ℕ :=
    (Finset.univ : Finset (Fin (2 ^ cap a))).sup (timeOfBits a)
  let timeCat (a : α) (cat : ℤ → Bool) : ℕ :=
    timeOfBits a ⟨catReadNat cat (cap a), catReadNat_lt cat _⟩
  have hagree : ∀ (a : α) (cat : ℤ → Bool),
      let B := cap a
      let cat' := catWriteNat (fun _ => false) B (catReadNat cat B)
      let T := timeCat a cat
      ∀ t ≤ T,
        (M.runFrom (enc a) (start a) cat t).1 =
          (M.runFrom (enc a) (start a) cat' t).1 ∧
        (∀ i : ℤ, 0 ≤ i → i < B →
          (M.runFrom (enc a) (start a) cat t).2 i =
            (M.runFrom (enc a) (start a) cat' t).2 i) ∧
        (∀ i : ℤ, ¬ (0 ≤ i ∧ i < B) →
          (M.runFrom (enc a) (start a) cat t).2 i = cat i) := by
    intro a cat
    dsimp only
    set B := cap a
    set cat' := catWriteNat (fun _ => false) B (catReadNat cat B)
    set T := timeCat a cat
    have hspec := (hexec a cat').choose_spec
    intro t ht
    induction t with
    | zero =>
      refine ⟨rfl, fun i hi0 hiB => ?_, fun _ _ => rfl⟩
      rw [CatalyticRAM.runFrom_zero, CatalyticRAM.runFrom_zero]
      dsimp only [cat']
      rw [catWriteNat_apply]
      simp only [hi0, hiB, and_self, ↓reduceIte]
      have hlt : i.toNat < B := by omega
      rw [catReadNat_testBit cat hlt]
      congr 1; omega
    | succ t ih =>
      obtain ⟨hst_eq, hin_eq, hout_eq⟩ := ih (by omega)
      have hpre' := hspec.2.1 t (by dsimp only [T, timeCat, timeOfBits] at ht; omega)
      have hnh1 : M.halted (M.runFrom (enc a) (start a) cat t).1 = false := by
        rw [hst_eq]; exact hpre'.1
      have hidx_lt : M.catIdx (M.runFrom (enc a) (start a) cat t).1 < B := by
        rw [hst_eq]; exact hpre'.2
      have hcb_eq : (M.runFrom (enc a) (start a) cat t).2
          (M.catIdx (M.runFrom (enc a) (start a) cat t).1 : ℤ) =
          (M.runFrom (enc a) (start a) cat' t).2
            (M.catIdx (M.runFrom (enc a) (start a) cat' t).1 : ℤ) := by
        rw [← hst_eq]
        exact hin_eq _ (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hidx_lt)
      rw [CatalyticRAM.runFrom_succ, CatalyticRAM.runFrom_succ,
        CatalyticRAM.step_of_not_halted _ _ hnh1, CatalyticRAM.step_of_not_halted _ _ hpre'.1]
      dsimp only
      refine ⟨by rw [hcb_eq, hst_eq], fun i hi0 hiB => ?_, fun i hnot => ?_⟩
      · by_cases hi : i = (M.catIdx (M.runFrom (enc a) (start a) cat t).1 : ℤ)
        · subst hi
          rw [Function.update_self, hst_eq, Function.update_self, ← hst_eq, hcb_eq, hst_eq]
        · have hi' : i ≠ (M.catIdx (M.runFrom (enc a) (start a) cat' t).1 : ℤ) := by
            rwa [← hst_eq]
          rw [Function.update_of_ne hi, Function.update_of_ne hi']
          exact hin_eq i hi0 hiB
      · have hne : i ≠ (M.catIdx (M.runFrom (enc a) (start a) cat t).1 : ℤ) := by
          intro heq; apply hnot; rw [heq]
          exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hidx_lt⟩
        rw [Function.update_of_ne hne]
        exact hout_eq i hnot
  exact M.computableInCatalyticSpaceFrom hquery hcatIdx hnext hcatWrite hemit hhalted hfinish
    timeCat timeBound S cap hinit
    (fun a cat => Finset.le_sup (f := timeOfBits a)
      (Finset.mem_univ (⟨catReadNat cat (cap a), catReadNat_lt cat _⟩ : Fin _)))
    (fun a cat => by
      have hspec := (hexec a (catWriteNat (fun _ => false) (cap a)
        (catReadNat cat (cap a)))).choose_spec
      rw [(hagree a cat (timeCat a cat) le_rfl).1]; exact hspec.1)
    (fun a cat t ht => by
      have hspec := (hexec a (catWriteNat (fun _ => false) (cap a)
        (catReadNat cat (cap a)))).choose_spec
      rw [(hagree a cat t ht.le).1]; exact (hspec.2.1 t ht).1)
    (fun a cat => by
      have hspec := (hexec a (catWriteNat (fun _ => false) (cap a)
        (catReadNat cat (cap a)))).choose_spec
      obtain ⟨_, hin, hout⟩ := hagree a cat (timeCat a cat) le_rfl
      funext i
      by_cases h : 0 ≤ i ∧ i < (cap a : ℤ)
      · rw [hin i h.1 h.2, hspec.2.2.2.1, catWriteNat_apply]
        simp only [h.1, h.2, and_self, ↓reduceIte]
        have hlt : i.toNat < cap a := by omega
        rw [catReadNat_testBit cat hlt]; congr 1; omega
      · exact hout i h)
    (fun a cat => by
      set cat' := catWriteNat (fun _ => false) (cap a) (catReadNat cat (cap a))
      have hspec := (hexec a cat').choose_spec
      have hsame_out : M.outputFrom (enc a) (start a) cat (timeCat a cat) =
          M.outputFrom (enc a) (start a) cat' (timeCat a cat) := by
        rw [CatalyticRAM.outputFrom_eq_flatten_append, CatalyticRAM.outputFrom_eq_flatten_append]
        congr 1
        · congr 1
          refine List.map_congr_left fun i hi => ?_
          have hilt : i < timeCat a cat := List.mem_range.mp hi
          obtain ⟨hst_i, hin_i, _⟩ := hagree a cat i hilt.le
          have hpre_i := hspec.2.1 i hilt
          have hcb_i : (M.runFrom (enc a) (start a) cat i).2
              (M.catIdx (M.runFrom (enc a) (start a) cat i).1 : ℤ) =
              (M.runFrom (enc a) (start a) cat' i).2
                (M.catIdx (M.runFrom (enc a) (start a) cat' i).1 : ℤ) := by
            rw [hst_i]
            exact hin_i _ (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hpre_i.2)
          dsimp only
          rw [hcb_i]
          simp only [hst_i, cat']
        · rw [(hagree a cat (timeCat a cat) le_rfl).1]
      rw [hsame_out, hspec.2.2.2.2])
    hlog hlogCap
    (fun a cat t ht => by
      have hspec := (hexec a (catWriteNat (fun _ => false) (cap a)
        (catReadNat cat (cap a)))).choose_spec
      rw [(hagree a cat t ht.le).1]; exact (hspec.2.1 t ht).2)
    ⟨cS, fun a cat t ht => by
      have hspec := (hexec a (catWriteNat (fun _ => false) (cap a)
        (catReadNat cat (cap a)))).choose_spec
      rw [(hagree a cat t ht).1]; exact hspec.2.2.1 t ht⟩

/-! ### Part 2: `Nat.log2` Algebra and Unified Asymptotic Bounds -/

theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

theorem log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  rcases Nat.eq_zero_or_pos (a * b) with h0 | hpos
  · rw [h0]; simp
  · have hlt : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
      calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
            Nat.mul_lt_mul'' Nat.lt_log2_self Nat.lt_log2_self
        _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by rw [← pow_add]; congr 1; omega
    have h := (Nat.log2_lt (by omega)).mpr hlt
    omega

theorem log2_pow_le (a e : ℕ) : Nat.log2 (a ^ e) ≤ e * (Nat.log2 a + 1) := by
  rcases Nat.eq_zero_or_pos (a ^ e) with h0 | hpos
  · rw [h0]; simp
  · have hlt : a ^ e < 2 ^ (e * (Nat.log2 a + 1) + 1) := by
      have h1 : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
      calc a ^ e ≤ (2 ^ (Nat.log2 a + 1)) ^ e := Nat.pow_le_pow_left h1.le e
        _ = 2 ^ (e * (Nat.log2 a + 1)) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (e * (Nat.log2 a + 1) + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
    have h := (Nat.log2_lt (by omega)).mpr hlt
    omega

theorem log2_add_le_max (a b : ℕ) : Nat.log2 (a + b) ≤ max (Nat.log2 a) (Nat.log2 b) + 1 := by
  have h1 : a + b ≤ 2 * max a b := by omega
  have h2 : Nat.log2 (a + b) ≤ Nat.log2 (2 * max a b) := log2_mono h1
  have h3 : Nat.log2 (2 * max a b) ≤ Nat.log2 (max a b) + 1 := by
    rcases Nat.eq_zero_or_pos (max a b) with h0 | hpos
    · rw [h0]; simp
    · have hlt : 2 * max a b < 2 ^ (Nat.log2 (max a b) + 2) := by
        calc 2 * max a b < 2 * 2 ^ (Nat.log2 (max a b) + 1) :=
              Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
          _ = 2 ^ (Nat.log2 (max a b) + 2) := by rw [← pow_succ']
      have h := (Nat.log2_lt (by omega)).mpr hlt
      omega
  have hmax : Nat.log2 (max a b) = max (Nat.log2 a) (Nat.log2 b) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (log2_mono hab)]
    · rw [max_eq_left hba, max_eq_left (log2_mono hba)]
  omega

theorem log2_max (a b : ℕ) : Nat.log2 (max a b) = max (Nat.log2 a) (Nat.log2 b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (log2_mono hab)]
  · rw [max_eq_left hba, max_eq_left (log2_mono hba)]

theorem clog2_le_log2_succ (x : ℕ) : Nat.clog 2 x ≤ Nat.log2 x + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact Nat.clog_le_iff_le_pow one_lt_two |>.mpr Nat.lt_log2_self.le

theorem blockLen_le_div_add_one {n k : ℕ} (hk : 1 ≤ k) : blockLen n k ≤ n / k + 1 := by
  rw [blockLen_eq_div]
  have h1 : n + k - 1 ≤ n + k := by omega
  calc (n + k - 1) / k ≤ (n + k) / k := Nat.div_le_div_right h1
    _ = n / k + 1 := Nat.add_div_right n (by omega)

/-- Unified `Nat.log2` and catalytic-size bounds for `Alg2ModState`. -/
theorem alg2Mod_bounds {n ℓ k q : ℕ} (hℓn : ℓ ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let r := Nat.clog 2 ℓ
    let blk := blockLen n k
    let m := (r + 2) * blk
    let B := baseQBits q m
    let Wmax := max (max n ℓ) (max k (max (r + 2) (max q B)))
    let capMax := baseQFieldCap q m
    Nat.log2 Wmax + 1 ≤ 8 * (Nat.log2 n + Nat.log2 q + 1) ∧
    Nat.log2 capMax + 1 ≤ 250 * (Nat.log2 n + Nat.log2 q + 1) ∧
    B ≤ ((n / k) + 1) * (r + 2) * (Nat.log2 q + 1) := by
  dsimp only
  set r := Nat.clog 2 ℓ
  set blk := blockLen n k
  set m := (r + 2) * blk
  set B := baseQBits q m
  set Wmax := max (max n ℓ) (max k (max (r + 2) (max q B)))
  set capMax := baseQFieldCap q m
  have hr_le : r ≤ Nat.log2 n + 1 := (clog2_le_log2_succ ℓ).trans (by
    have := log2_mono hℓn; omega)
  have hblk_le : blk ≤ n := blockLen_le hk1
  have hblk_div : blk ≤ n / k + 1 := blockLen_le_div_add_one hk1
  have hB_le : B ≤ m * (Nat.log2 q + 1) := baseQBits_le q m
  have hB_trade : B ≤ ((n / k) + 1) * (r + 2) * (Nat.log2 q + 1) := by
    calc B ≤ (r + 2) * blk * (Nat.log2 q + 1) := hB_le
      _ ≤ (r + 2) * ((n / k) + 1) * (Nat.log2 q + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hblk_div)
      _ = ((n / k) + 1) * (r + 2) * (Nat.log2 q + 1) := by ring
  have hlog_r2 : Nat.log2 (r + 2) ≤ Nat.log2 n + 2 := by
    have h1 : r + 2 ≤ Nat.log2 n + 3 := by omega
    calc Nat.log2 (r + 2) ≤ Nat.log2 (Nat.log2 n + 3) := log2_mono h1
      _ ≤ max (Nat.log2 (Nat.log2 n)) (Nat.log2 3) + 1 := log2_add_le_max _ 3
      _ ≤ Nat.log2 n + 2 := by
        have hln : Nat.log2 (Nat.log2 n) ≤ Nat.log2 n := Nat.log2_le_self _
        have h3 : Nat.log2 3 = 1 := by decide
        omega
  have hlog_m : Nat.log2 m ≤ 2 * Nat.log2 n + 3 := by
    have h1 := log2_mul_le (r + 2) blk
    have h2 : Nat.log2 blk ≤ Nat.log2 n := log2_mono hblk_le
    dsimp only [m]; omega
  have hlog_B : Nat.log2 B ≤ 2 * Nat.log2 n + Nat.log2 q + 5 := by
    have h1 : Nat.log2 B ≤ Nat.log2 (m * (Nat.log2 q + 1)) := log2_mono hB_le
    have h2 := log2_mul_le m (Nat.log2 q + 1)
    have h3 : Nat.log2 (Nat.log2 q + 1) ≤ Nat.log2 q + 1 := Nat.log2_le_self _
    omega
  have hlog_W : Nat.log2 Wmax + 1 ≤ 8 * (Nat.log2 n + Nat.log2 q + 1) := by
    simp only [Wmax, log2_max]
    have hℓ' : Nat.log2 ℓ ≤ Nat.log2 n := log2_mono hℓn
    have hk' : Nat.log2 k ≤ Nat.log2 n := log2_mono hkn
    omega
  have hlog_cap : Nat.log2 capMax + 1 ≤ 250 * (Nat.log2 n + Nat.log2 q + 1) := by
    dsimp only [capMax]; rw [baseQFieldCap_eq]
    have h1 := log2_pow_le (max q m + 4) 25
    have h2 := log2_add_le_max (max q m) 4
    simp only [log2_max] at h2
    have h4 : Nat.log2 4 = 2 := by decide
    have hbase : Nat.log2 (max q m + 4) ≤ 2 * Nat.log2 n + Nat.log2 q + 6 := by omega
    omega
  exact ⟨hlog_W, hlog_cap, hB_trade⟩

/-- Unified `Nat.log2` and catalytic-size bounds for `CRRWalkState`, applicable to both explicit
`STCON` graphs (`n = I.n`) and implicit `NSPACE(S)` graphs (`n = vertexBound B + 1`). -/
theorem crrWalk_bounds {n ℓ k : ℕ} (hℓn : ℓ ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let r := Nat.clog 2 ℓ
    let blk := blockLen n k
    let m := (r + 2) * blk
    let N := ℓ * (Nat.log2 n + 1) + 1
    let pMax := oddPrimeBound ((N + 4) * (N + 1))
    let Bmax := baseQBits pMax m
    let precMax := 128 * (2 * N + 4) ^ 3
    let Wmax := max (max n ℓ) (max k (max (r + 2) (max pMax (max Bmax precMax))))
    let capMax := baseQFieldCap pMax m
    Nat.log2 Wmax + 1 ≤ 45 * (Nat.log2 n + 1) ∧
    Nat.log2 capMax + 1 ≤ 1200 * (Nat.log2 n + 1) ∧
    Bmax ≤ 30 * ((n / k) + 1) * (r + 2) * (Nat.log2 n + 1) := by
  dsimp only
  set r := Nat.clog 2 ℓ
  set blk := blockLen n k
  set m := (r + 2) * blk
  set N := ℓ * (Nat.log2 n + 1) + 1
  set U := (N + 4) * (N + 1)
  set pMax := oddPrimeBound U
  set Bmax := baseQBits pMax m
  set precMax := 128 * (2 * N + 4) ^ 3
  set Wmax := max (max n ℓ) (max k (max (r + 2) (max pMax (max Bmax precMax))))
  set capMax := baseQFieldCap pMax m
  have hlog_N : Nat.log2 N ≤ 3 * (Nat.log2 n + 1) := by
    have h1 := log2_add_le_max (ℓ * (Nat.log2 n + 1)) 1
    have h2 := log2_mul_le ℓ (Nat.log2 n + 1)
    have h3 : Nat.log2 ℓ ≤ Nat.log2 n := log2_mono hℓn
    have h4 : Nat.log2 (Nat.log2 n + 1) ≤ Nat.log2 n + 1 := Nat.log2_le_self _
    have h5 : Nat.log2 1 = 0 := by decide
    dsimp only [N]; omega
  have hlog_U : Nat.log2 U ≤ 10 * (Nat.log2 n + 1) := by
    have h1 := log2_mul_le (N + 4) (N + 1)
    have h2 := log2_add_le_max N 4
    have h3 := log2_add_le_max N 1
    have h4 : Nat.log2 4 = 2 := by decide
    have h5 : Nat.log2 1 = 0 := by decide
    dsimp only [U]; omega
  have hlog_pMax : Nat.log2 pMax + 1 ≤ 30 * (Nat.log2 n + 1) := by
    have hp : pMax = (U + 3) * (2 * Nat.log 2 (U + 3) + 4) := rfl
    have h1 : Nat.log2 pMax ≤ Nat.log2 (U + 3) + Nat.log2 (2 * Nat.log 2 (U + 3) + 4) + 1 := by
      rw [hp]; exact log2_mul_le _ _
    have h2 := log2_add_le_max U 3
    have h2' : Nat.log2 3 = 1 := by decide
    have h3 : Nat.log2 (U + 3) ≤ 11 * (Nat.log2 n + 1) := by omega
    have h4 : Nat.log2 (2 * Nat.log 2 (U + 3) + 4) ≤ 11 * (Nat.log2 n + 1) + 4 := by
      have ha := log2_add_le_max (2 * Nat.log 2 (U + 3)) 4
      have hb := log2_mul_le 2 (Nat.log 2 (U + 3))
      have hc : Nat.log2 (Nat.log 2 (U + 3)) ≤ Nat.log 2 (U + 3) := Nat.log2_le_self _
      have hd : Nat.log 2 (U + 3) = Nat.log2 (U + 3) := (Nat.log2_eq_log_two).symm
      have h4' : Nat.log2 4 = 2 := by decide
      have h2'' : Nat.log2 2 = 1 := by decide
      omega
    omega
  have hB_le : Bmax ≤ m * (Nat.log2 pMax + 1) := baseQBits_le pMax m
  have hblk_div : blk ≤ n / k + 1 := blockLen_le_div_add_one hk1
  have hB_trade : Bmax ≤ 30 * ((n / k) + 1) * (r + 2) * (Nat.log2 n + 1) := by
    calc Bmax ≤ (r + 2) * blk * (Nat.log2 pMax + 1) := hB_le
      _ ≤ (r + 2) * ((n / k) + 1) * (30 * (Nat.log2 n + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hblk_div) hlog_pMax
      _ = 30 * ((n / k) + 1) * (r + 2) * (Nat.log2 n + 1) := by ring
  have hr_le : r ≤ Nat.log2 n + 1 := (clog2_le_log2_succ ℓ).trans (by
    have := log2_mono hℓn; omega)
  have hlog_r2 : Nat.log2 (r + 2) ≤ Nat.log2 n + 2 := by
    have h1 : r + 2 ≤ Nat.log2 n + 3 := by omega
    calc Nat.log2 (r + 2) ≤ Nat.log2 (Nat.log2 n + 3) := log2_mono h1
      _ ≤ max (Nat.log2 (Nat.log2 n)) (Nat.log2 3) + 1 := log2_add_le_max _ 3
      _ ≤ Nat.log2 n + 2 := by
        have hln : Nat.log2 (Nat.log2 n) ≤ Nat.log2 n := Nat.log2_le_self _
        have h3 : Nat.log2 3 = 1 := by decide
        omega
  have hlog_m : Nat.log2 m ≤ 2 * Nat.log2 n + 3 := by
    have h1 := log2_mul_le (r + 2) blk
    have h2 : Nat.log2 blk ≤ Nat.log2 n := log2_mono (blockLen_le hk1)
    dsimp only [m]; omega
  have hlog_B : Nat.log2 Bmax ≤ 36 * (Nat.log2 n + 1) := by
    have h1 : Nat.log2 Bmax ≤ Nat.log2 (m * (Nat.log2 pMax + 1)) := log2_mono hB_le
    have h2 := log2_mul_le m (Nat.log2 pMax + 1)
    have h3 : Nat.log2 (Nat.log2 pMax + 1) ≤ Nat.log2 pMax + 1 := Nat.log2_le_self _
    omega
  have hlog_prec : Nat.log2 precMax ≤ 32 * (Nat.log2 n + 1) := by
    have h1 := log2_mul_le 128 ((2 * N + 4) ^ 3)
    have h2 := log2_pow_le (2 * N + 4) 3
    have h3 := log2_add_le_max (2 * N) 4
    have h4 := log2_mul_le 2 N
    have h128 : Nat.log2 128 = 7 := by decide
    have h4' : Nat.log2 4 = 2 := by decide
    have h2' : Nat.log2 2 = 1 := by decide
    dsimp only [precMax]; omega
  have hlog_W : Nat.log2 Wmax + 1 ≤ 45 * (Nat.log2 n + 1) := by
    simp only [Wmax, log2_max]
    have hℓ' : Nat.log2 ℓ ≤ Nat.log2 n := log2_mono hℓn
    have hk' : Nat.log2 k ≤ Nat.log2 n := log2_mono hkn
    omega
  have hlog_cap : Nat.log2 capMax + 1 ≤ 1200 * (Nat.log2 n + 1) := by
    dsimp only [capMax]; rw [baseQFieldCap_eq]
    have h1 := log2_pow_le (max pMax m + 4) 25
    have h2 := log2_add_le_max (max pMax m) 4
    simp only [log2_max] at h2
    have h4' : Nat.log2 4 = 2 := by decide
    have hbase : Nat.log2 (max pMax m + 4) ≤ 34 * (Nat.log2 n + 1) := by omega
    omega
  exact ⟨hlog_W, hlog_cap, hB_trade⟩

/-! ### Part 3: Two-Pass Exact Binary Stream Trimming to `encNat` -/

/-- Index past the last `true` entry in a Boolean list (`0` if all entries are `false`). -/
@[expose] def lastTruePos : List Bool → ℕ
  | [] => 0
  | b :: bs =>
    match lastTruePos bs with
    | 0 => if b then 1 else 0
    | k + 1 => k + 2

theorem lastTruePos_append_singleton (l : List Bool) (b : Bool) :
    lastTruePos (l ++ [b]) = if b then l.length + 1 else lastTruePos l := by
  induction l with
  | nil => cases b <;> rfl
  | cons a t ih =>
    simp only [List.cons_append, lastTruePos, ih, List.length_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]

theorem lastTruePos_le_length (l : List Bool) : lastTruePos l ≤ l.length := by
  induction l with
  | nil => simp [lastTruePos]
  | cons a t ih =>
    simp only [lastTruePos, List.length_cons]
    cases h : lastTruePos t with
    | zero => cases a <;> simp
    | succ k => dsimp only; omega

theorem bits_eq_map_testBit (x : ℕ) :
    x.bits = (List.range (Nat.size x)).map x.testBit := by
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · rw [List.length_map, List.length_range, Nat.size_eq_bits_len]
  · rw [List.getElem_map, List.getElem_range, Nat.testBit_eq_inth, List.getI_eq_getElem _ hi1]

theorem lastTruePos_range_testBit {x N : ℕ} (hx : x < 2 ^ N) :
    lastTruePos ((List.range N).map x.testBit) = Nat.size x := by
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · simp only [Nat.size_zero]
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, lastTruePos_append_singleton]
      simpa using ih (by positivity)
  · have hsz_le : Nat.size x ≤ N := Nat.size_le.mpr hx
    have hsz_pos : 1 ≤ Nat.size x := by
      have hne : Nat.size x ≠ 0 := by
        intro h0
        have := Nat.lt_size_self x
        rw [h0] at this; omega
      omega
    have htop : x.testBit (Nat.size x - 1) = true := by
      have hlog : Nat.size x - 1 = Nat.log2 x := by
        have h1 : 2 ^ (Nat.size x - 1) ≤ x := by
          by_contra hlt
          have hle : Nat.size x ≤ Nat.size x - 1 := Nat.size_le.mpr (by omega)
          omega
        have h2 : x < 2 ^ Nat.size x := Nat.lt_size_self x
        have h3 : Nat.log2 x < Nat.size x := (Nat.log2_lt hxpos.ne').mpr h2
        have h4 : Nat.size x - 1 ≤ Nat.log2 x := by
          by_contra hlt
          have := Nat.lt_log2_self (n := x)
          have hpow : 2 ^ (Nat.log2 x + 1) ≤ 2 ^ (Nat.size x - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
      rw [hlog, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hxpos.ne'
      have h2 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
      rw [pow_succ] at h2
      have hge1 : 1 ≤ x / 2 ^ Nat.log2 x :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hlt2 : x / 2 ^ Nat.log2 x < 2 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
      have hdiv : x / 2 ^ Nat.log2 x = 1 := by omega
      rw [hdiv]; rfl
    have hbase : lastTruePos ((List.range (Nat.size x)).map x.testBit) = Nat.size x := by
      conv_lhs => rw [show Nat.size x = (Nat.size x - 1) + 1 by omega]
      rw [List.range_succ, List.map_append, List.map_singleton, lastTruePos_append_singleton,
        List.length_map, List.length_range, htop]
      simp only [↓reduceIte]; omega
    have htail : ∀ d : ℕ,
        lastTruePos ((List.range (Nat.size x + d)).map x.testBit) = Nat.size x := by
      intro d
      induction d with
      | zero => simpa using hbase
      | succ d ih =>
        rw [show Nat.size x + (d + 1) = (Nat.size x + d) + 1 by omega,
          List.range_succ, List.map_append, List.map_singleton, lastTruePos_append_singleton]
        have hbit0 : x.testBit (Nat.size x + d) = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_size_self x)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simpa [hbit0] using ih
    simpa [Nat.add_sub_of_le hsz_le] using htail (N - Nat.size x)

/-- Trimming the `N`-bit LSB-first stream of `x < 2 ^ N` to `Nat.size x` produces `encNat x`. -/
theorem take_map_testBit_eq_encNat {x N : ℕ} (hx : x < 2 ^ N) :
    ((List.range N).map x.testBit).take (Nat.size x) = encNat x := by
  have hsz : Nat.size x ≤ N := Nat.size_le.mpr hx
  rw [encNat_apply, bits_eq_map_testBit, ← List.map_take, List.take_range, Nat.min_eq_left hsz]

/-! ### Part 4: Streaming Binary-Framed `encNat` Indexing Helpers -/

theorem frame_getElem?_even (l : List Bool) (i : ℕ) (hi : i < l.length) :
    (frame l)[2 * i]? = some true := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b t ih =>
    cases i with
    | zero => simp [frame_cons]
    | succ i =>
      simp only [List.length_cons] at hi
      rw [frame_cons, show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
      simpa using ih i (by omega)

theorem frame_getElem?_odd (l : List Bool) (i : ℕ) (hi : i < l.length) :
    (frame l)[2 * i + 1]? = some l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b t ih =>
    cases i with
    | zero => simp [frame_cons]
    | succ i =>
      simp only [List.length_cons] at hi
      rw [frame_cons, show 2 * (i + 1) + 1 = (2 * i + 2) + 1 by omega]
      simpa using ih i (by omega)

theorem frame_getElem?_end (l : List Bool) :
    (frame l)[2 * l.length]? = some false := by
  induction l with
  | nil => simp [frame_nil]
  | cons b t ih =>
    rw [frame_cons, List.length_cons, show 2 * (t.length + 1) = (2 * t.length + 1) + 1 by omega]
    simpa using ih

/-- Reconstructing a natural number bit-by-bit from its LSB-first `encNat` prefix. -/
theorem prefixVal_encNat (x : ℕ) :
    ∀ j ≤ (encNat x).length,
      (∑ i ∈ Finset.range j, if (encNat x)[i]?.getD false then 2 ^ i else 0) = x % 2 ^ j := by
  intro j hj
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hlt : j < (encNat x).length := by omega
    have hbit : (encNat x)[j]?.getD false = x.testBit j := by
      rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      have hlt' : j < x.bits.length := by simpa [encNat_apply] using hlt
      rw [Nat.testBit_eq_inth, List.getI_eq_getElem _ hlt']
      simp only [encNat_apply]
    rw [hbit, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hmod : x % 2 ^ (j + 1) = x % 2 ^ j + 2 ^ j * ((x / 2 ^ j) % 2) := by
      rw [pow_succ, Nat.mod_mul]
    rw [hmod]
    have h2 : (x / 2 ^ j) % 2 = 0 ∨ (x / 2 ^ j) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases h2 with h0 | h1
    · simp [h0]
    · simp [h1]

/-- `2 ^ (encNat x).length ≤ 2 * x + 1` for every natural number `x`. -/
theorem two_pow_length_encNat_le (x : ℕ) : 2 ^ (encNat x).length ≤ 2 * x + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hsz : (encNat x).length = Nat.size x := by
      rw [encNat_apply, Nat.size_eq_bits_len]
    have hne : 1 ≤ Nat.size x := by
      have h0 : Nat.size x ≠ 0 := by
        intro h0; have := Nat.lt_size_self x; rw [h0] at this; omega
      omega
    have h1 : 2 ^ (Nat.size x - 1) ≤ x := by
      by_contra hlt
      have := Nat.size_le.mpr (by omega : x < 2 ^ (Nat.size x - 1))
      omega
    rw [hsz, show Nat.size x = (Nat.size x - 1) + 1 by omega, pow_succ']; omega

/-- Constant encoded-length upper bound for the idle `alg2ModInit 0 ...` state. -/
theorem length_encAlg2ModInit_zero :
    (encAlg2ModState (alg2ModInit 0 0 0 0 0 0 0 0 0)).length ≤ 20000000 := by
  have hb : Alg2ModBounded 1 (baseQFieldCap 2 1) 0 1 (alg2ModInit 0 0 0 0 0 0 0 0 0) := by
    rw [Alg2ModBounded_iff, alg2ModInit_eq]
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega,
      progPModInit_zero_bounded le_rfl (by omega) le_rfl,
      baseQOpInit_zero_bounded (by omega) le_rfl⟩
  have hlen0 := length_encAlg2ModState_of_bounded hb
  have hc1 : (encNat 1).length = 1 := by decide
  have hcap_eq : baseQFieldCap 2 1 = 6 ^ 25 := by decide
  have hc2 : (encNat (baseQFieldCap 2 1)).length ≤ 80 := by
    rw [hcap_eq]
    have h1 := length_encNat_le_log2 (le_refl (6 ^ 25))
    have h2 := log2_pow_le 6 25
    have h6 : Nat.log2 6 = 2 := by decide
    omega
  omega

/-- Constant encoded-length upper bound for the idle `crrWalkInit 0 ...` state. -/
theorem length_encCRRWalkInit_zero :
    (encCRRWalkState (crrWalkInit 0 0 0 0 0 0 0 0)).length ≤ 100000000 := by
  have hpr : crrBitPrec 0 0 0 ≤ 10000 := by decide
  have hb : CRRWalkBounded 10000 (baseQFieldCap 3 1) 0 1 (crrWalkInit 0 0 0 0 0 0 0 0) := by
    rw [CRRWalkBounded_iff, crrWalkInit_eq, CRRBitBounded_iff, crrBitInit_eq,
      Alg2ModBounded_iff, alg2ModInit_eq]
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
       by omega, by omega, by omega, by omega, by omega, by omega,
       progPModInit_zero_bounded (by omega) (by omega) le_rfl,
       baseQOpInit_zero_bounded (by omega) le_rfl⟩⟩
  have hlen0 := length_encCRRWalkState_of_bounded hb
  have hc1 : (encNat 10000).length = 14 := by decide
  have hcap_eq : baseQFieldCap 3 1 = 7 ^ 25 := by decide
  have hc2 : (encNat (baseQFieldCap 3 1)).length ≤ 80 := by
    rw [hcap_eq]
    have h1 := length_encNat_le_log2 (le_refl (7 ^ 25))
    have h2 := log2_pow_le 7 25
    have h7 : Nat.log2 7 = 2 := by decide
    omega
  omega

end Papers.arxiv_2602_21088
