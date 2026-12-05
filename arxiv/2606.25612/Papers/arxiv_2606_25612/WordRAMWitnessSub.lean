module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25612.WordRAMPrimitives
public import Papers.arxiv_2606_25612.WitnessAlgorithm
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Ring

/-!
# Concrete Word-RAM Subroutines for the Deterministic Witness Algorithm

This file compiles all fixed-register (`Code .standard k`) array, masking, scoring, and filtering
subroutines called by the deterministic Word-RAM witness algorithm (`WordRAMWitness.lean`,
**Theorem 1.2**, `thm:witness-det`, `main.tex:385-387`):

* `MaskAt`, `ActiveAt`: memory predicates for `0/1` column masks and active `(i, j)` indicators.
* `fillBlockCode`, `copyBlockCode`: linear-time array initialization and block copy.
* `buildMaskedCode`, `buildWeightedCode`: branch-free builders for `maskedNatMat A U` and
  `weightedNatMat A U`.
* `mergeWitnessCode`: linear-time unique-witness merger implementing `uniqueWitnessUpdate`.
* `isoMaskCode`, `halvingMaskCode`: column-mask builders calling `polyEvalModCode` and
  `halvingBitCode`.

## Main definitions

* `Papers.arxiv_2606_25612.MaskAt`, `Papers.arxiv_2606_25612.ActiveAt`
* `Papers.arxiv_2606_25612.fillBlockCode`, `Papers.arxiv_2606_25612.copyBlockCode`
* `Papers.arxiv_2606_25612.buildMaskMatCode`
* `Papers.arxiv_2606_25612.mergeWitnessCode`
* `Papers.arxiv_2606_25612.isoMaskCode`, `Papers.arxiv_2606_25612.halvingMaskCode`
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM
open scoped BigOperators

/-! ### Memory predicates for masks and active sets -/

/-- Column mask `U : Fin n → Bool` stored as `0/1` words at `[base, base + n)`. -/
@[expose] def MaskAt {n : ℕ} (U : Fin n → Bool) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k : Fin n, mem (base + k.val) = if U k then 1 else 0

/-- Active pair set `act ⊆ Fin a × Fin n` stored as a row-major `0/1` indicator at
`[base, base + a * n)`. -/
@[expose] def ActiveAt {a n : ℕ} (act : Finset (Fin a × Fin n)) (base : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  ∀ (i : Fin a) (j : Fin n), mem (base + i.val * n + j.val) = if (i, j) ∈ act then 1 else 0

/-! ### Linear-time block fill (`fillBlockCode`) and block copy (`copyBlockCode`) -/

section BlockOps

private abbrev fbDst : Fin 8 := 0
private abbrev fbLen : Fin 8 := 1
private abbrev fbVal : Fin 8 := 2
private abbrev fbI : Fin 8 := 3
private abbrev fbAddr : Fin 8 := 4
private abbrev fbOne : Fin 8 := 5

/-- Fill `[dst, dst + len)` with constant `val` (`regs 0..2 = dst, len, val`) in
`len * 5 + 4` instructions. -/
def fillBlockCode : Code .standard 8 :=
  ram[
    fbI ← #0;
    fbOne ← #1;
    while fbI < fbLen do [
      fbAddr ← fbDst + fbI;
      *fbAddr ← fbVal;
      fbI ← fbI + fbOne
    ]
  ]

theorem isRandFree_fillBlockCode : fillBlockCode.IsRandFree := by decide +kernel

theorem not_readsWidth_fillBlockCode : ¬ fillBlockCode.ReadsWidth := by decide +kernel

theorem fillBlockCode_spec {dst len val w : ℕ} (hfit : Fits w (dst + len + 2)) {x : Data 8}
    (h0 : x.regs 0 = dst) (h1 : x.regs 1 = len) (h2 : x.regs 2 = val) :
    ∃ y : Data 8,
      ExecWithin w fillBlockCode x y (len * 5 + 4) ∧
      (∀ i < len, y.mem (dst + i) = val) ∧
      ∀ addr, ¬ (dst ≤ addr ∧ addr < dst + len) → y.mem addr = x.mem addr := by
  have hd0 : x.regs fbDst = dst := h0
  have hl0 : x.regs fbLen = len := h1
  have hv0 : x.regs fbVal = val := h2
  let s1 := x.set fbI 0
  let s2 := s1.set fbOne 1
  have h1' : ExecWithin (B := .standard) w (ram[ fbI ← #0 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have h2' : ExecWithin (B := .standard) w (ram[ fbOne ← #1 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  let Inv : ℕ → Data 8 → Prop := fun k s ↦
    s.regs fbDst = dst ∧ s.regs fbLen = len ∧ s.regs fbVal = val ∧ s.regs fbOne = 1 ∧
    (∀ i < k, s.mem (dst + i) = val) ∧
    ∀ addr, ¬ (dst ≤ addr ∧ addr < dst + k) → s.mem addr = x.mem addr
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := len) (T := 3)
    (index := fbI) (limit := fbLen)
    (body := ram[ fbAddr ← fbDst + fbI; *fbAddr ← fbVal; fbI ← fbI + fbOne ]) (x := s2) Inv
    (fun s hs ↦ hs.2.1)
    (fun s hs hlt ↦ by
      set k := s.regs fbI with hk_eq
      let t1 := s.set fbAddr (dst + k)
      let t2 := t1.write (dst + k) val
      let t3 := t2.set fbI (k + 1)
      have ht1 : ExecWithin (B := .standard) w (ram[ fbAddr ← fbDst + fbI ]) s t1 1 :=
        execBin (by simp [BinOp.eval, hs.1, hk_eq.symm]) (hfit.of_le (by omega))
      have ht2 : ExecWithin (B := .standard) w (ram[ *fbAddr ← fbVal ]) t1 t2 1 :=
        execStore (by wram_simp [t1]) (by wram_simp [t1, hs.2.2.1])
      have ht3 : ExecWithin (B := .standard) w (ram[ fbI ← fbI + fbOne ]) t2 t3 1 :=
        execBin (by wram_simp [BinOp.eval, t2, t1, hk_eq.symm, hs.2.2.2.1])
          (hfit.of_le (by omega))
      refine ⟨t3, (ht1.seq (ht2.seq ht3)).mono (by omega),
        ⟨by wram_simp [t3, t2, t1, hs.1], by wram_simp [t3, t2, t1, hs.2.1],
          by wram_simp [t3, t2, t1, hs.2.2.1], by wram_simp [t3, t2, t1, hs.2.2.2.1],
          fun i hi ↦ ?_, fun addr haddr ↦ ?_⟩, by wram_simp [t3]⟩
      · by_cases hik : i = k
        · subst hik; simp [t3, t2]
        · have hne : dst + i ≠ dst + k := by omega
          simp only [t3, t2, t1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
          exact hs.2.2.2.2.1 i (by omega)
      · have hne : addr ≠ dst + k := by omega
        simp only [t3, t2, t1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
        exact hs.2.2.2.2.2 addr (by omega))
    (by wram_simp [s2, s1]; exact Nat.zero_le len)
    ⟨by wram_simp [s2, s1, hd0], by wram_simp [s2, s1, hl0], by wram_simp [s2, s1, hv0],
      by wram_simp [s2], fun _ hi ↦ by wram_simp [s2, s1] at hi, fun _ _ ↦ rfl⟩
  refine ⟨y, (h1'.seq (h2'.seq hy_ex)).mono ?_, hyP.2.2.2.2.1, hyP.2.2.2.2.2⟩
  have hi2 : s2.regs fbI = 0 := by wram_simp [s2, s1]
  rw [hi2, Nat.sub_zero]; omega

private abbrev cbSrc : Fin 8 := 0
private abbrev cbDst : Fin 8 := 1
private abbrev cbLen : Fin 8 := 2
private abbrev cbI : Fin 8 := 3
private abbrev cbAddr : Fin 8 := 4
private abbrev cbVal : Fin 8 := 5
private abbrev cbOne : Fin 8 := 6

/-- Copy `len` words from `[src, src + len)` to disjoint `[dst, dst + len)`
(`regs 0..2 = src, dst, len`) in `len * 7 + 4` instructions. -/
def copyBlockCode : Code .standard 8 :=
  ram[
    cbI ← #0;
    cbOne ← #1;
    while cbI < cbLen do [
      cbAddr ← cbSrc + cbI;
      cbVal ← *cbAddr;
      cbAddr ← cbDst + cbI;
      *cbAddr ← cbVal;
      cbI ← cbI + cbOne
    ]
  ]

theorem isRandFree_copyBlockCode : copyBlockCode.IsRandFree := by decide +kernel

theorem not_readsWidth_copyBlockCode : ¬ copyBlockCode.ReadsWidth := by decide +kernel

theorem copyBlockCode_spec {src dst len w : ℕ} (hd : DisjointRange dst len src len)
    (hfit : Fits w (max (src + len) (dst + len) + 2)) {x : Data 8}
    (h0 : x.regs 0 = src) (h1 : x.regs 1 = dst) (h2 : x.regs 2 = len) :
    ∃ y : Data 8,
      ExecWithin w copyBlockCode x y (len * 7 + 4) ∧
      (∀ i < len, y.mem (dst + i) = x.mem (src + i)) ∧
      ∀ addr, ¬ (dst ≤ addr ∧ addr < dst + len) → y.mem addr = x.mem addr := by
  have hs0 : x.regs cbSrc = src := h0
  have hd0 : x.regs cbDst = dst := h1
  have hl0 : x.regs cbLen = len := h2
  let s1 := x.set cbI 0
  let s2 := s1.set cbOne 1
  have h1' : ExecWithin (B := .standard) w (ram[ cbI ← #0 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have h2' : ExecWithin (B := .standard) w (ram[ cbOne ← #1 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  let Inv : ℕ → Data 8 → Prop := fun k s ↦
    s.regs cbSrc = src ∧ s.regs cbDst = dst ∧ s.regs cbLen = len ∧ s.regs cbOne = 1 ∧
    (∀ i < k, s.mem (dst + i) = x.mem (src + i)) ∧
    ∀ addr, ¬ (dst ≤ addr ∧ addr < dst + k) → s.mem addr = x.mem addr
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := len) (T := 5)
    (index := cbI) (limit := cbLen)
    (body := ram[ cbAddr ← cbSrc + cbI; cbVal ← *cbAddr; cbAddr ← cbDst + cbI;
      *cbAddr ← cbVal; cbI ← cbI + cbOne ]) (x := s2) Inv
    (fun s hs ↦ hs.2.2.1)
    (fun s hs hlt ↦ by
      set k := s.regs cbI with hk_eq
      have hsrc_mem : s.mem (src + k) = x.mem (src + k) := by
        apply hs.2.2.2.2.2
        intro hbad
        exact hd.not_mem_of_mem ⟨hbad.1, by omega⟩ ⟨by omega, by omega⟩
      let t1 := s.set cbAddr (src + k)
      let t2 := t1.set cbVal (x.mem (src + k))
      let t3 := t2.set cbAddr (dst + k)
      let t4 := t3.write (dst + k) (x.mem (src + k))
      let t5 := t4.set cbI (k + 1)
      have hmaxS : src + len ≤ max (src + len) (dst + len) := le_max_left _ _
      have hmaxD : dst + len ≤ max (src + len) (dst + len) := le_max_right _ _
      have ht1 : ExecWithin (B := .standard) w (ram[ cbAddr ← cbSrc + cbI ]) s t1 1 :=
        execBin (by simp [BinOp.eval, hs.1, hk_eq.symm]) (hfit.of_le (by omega))
      have ht2 : ExecWithin (B := .standard) w (ram[ cbVal ← *cbAddr ]) t1 t2 1 :=
        execLoad (addr := src + k) (by wram_simp [t1]) (by simpa [t1] using hsrc_mem)
      have ht3 : ExecWithin (B := .standard) w (ram[ cbAddr ← cbDst + cbI ]) t2 t3 1 :=
        execBin (by wram_simp [BinOp.eval, t2, t1, hs.2.1, hk_eq.symm]) (hfit.of_le (by omega))
      have ht4 : ExecWithin (B := .standard) w (ram[ *cbAddr ← cbVal ]) t3 t4 1 :=
        execStore (by wram_simp [t3]) (by wram_simp [t3, t2])
      have ht5 : ExecWithin (B := .standard) w (ram[ cbI ← cbI + cbOne ]) t4 t5 1 :=
        execBin (by wram_simp [BinOp.eval, t4, t3, t2, t1, hk_eq.symm, hs.2.2.2.1])
          (hfit.of_le (by omega))
      refine ⟨t5, (ht1.seq (ht2.seq (ht3.seq (ht4.seq ht5)))).mono (by omega),
        ⟨by wram_simp [t5, t4, t3, t2, t1, hs.1], by wram_simp [t5, t4, t3, t2, t1, hs.2.1],
          by wram_simp [t5, t4, t3, t2, t1, hs.2.2.1],
          by wram_simp [t5, t4, t3, t2, t1, hs.2.2.2.1],
          fun i hi ↦ ?_, fun addr haddr ↦ ?_⟩, by wram_simp [t5]⟩
      · by_cases hik : i = k
        · subst hik; simp [t5, t4]
        · have hne : dst + i ≠ dst + k := by omega
          simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
          exact hs.2.2.2.2.1 i (by omega)
      · have hne : addr ≠ dst + k := by omega
        simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
        exact hs.2.2.2.2.2 addr (by omega))
    (by wram_simp [s2, s1]; exact Nat.zero_le len)
    ⟨by wram_simp [s2, s1, hs0], by wram_simp [s2, s1, hd0], by wram_simp [s2, s1, hl0],
      by wram_simp [s2], fun _ hi ↦ by wram_simp [s2, s1] at hi, fun _ _ ↦ rfl⟩
  refine ⟨y, (h1'.seq (h2'.seq hy_ex)).mono ?_, hyP.2.2.2.2.1, hyP.2.2.2.2.2⟩
  have hi2 : s2.regs cbI = 0 := by wram_simp [s2, s1]
  rw [hi2, Nat.sub_zero]; omega

end BlockOps

/-! ### Branch-free `maskedNatMat` and `weightedNatMat` builders -/

section MaskBuilders

private abbrev bmA : Fin 14 := 0
private abbrev bmN : Fin 14 := 1
private abbrev bmBaseA : Fin 14 := 2
private abbrev bmBaseM : Fin 14 := 3
private abbrev bmBaseO : Fin 14 := 4
private abbrev bmFlag : Fin 14 := 5
private abbrev bmI : Fin 14 := 6
private abbrev bmK : Fin 14 := 7
private abbrev bmRowA : Fin 14 := 8
private abbrev bmRowO : Fin 14 := 9
private abbrev bmAddr : Fin 14 := 10
private abbrev bmVA : Fin 14 := 11
private abbrev bmVM : Fin 14 := 12
private abbrev bmOne : Fin 14 := 13

private def maskMatInnerBody : Code .standard 14 :=
  ram[
    bmAddr ← bmRowA + bmK;
    bmVA ← *bmAddr;
    bmAddr ← bmBaseM + bmK;
    bmVM ← *bmAddr;
    bmVA ← bmVA * bmVM;
    if bmFlag = bmOne then [ bmVA ← bmVA * bmK ] else [ bmOne ← #1 ];
    bmAddr ← bmRowO + bmK;
    *bmAddr ← bmVA;
    bmK ← bmK + bmOne
  ]

private def maskMatOuterBody : Code .standard 14 :=
  ram[
    bmK ← #0;
    while bmK < bmN do [ ⟪maskMatInnerBody⟫ ];
    bmRowA ← bmRowA + bmN;
    bmRowO ← bmRowO + bmN;
    bmI ← bmI + bmOne
  ]

/-- Build `maskedNatMat A U` (`flag = 0`) or `weightedNatMat A U` (`flag = 1`) at `baseOut`
(`regs 0..5 = a, n, baseA, baseM, baseO, flag`) in `a * (n * 13 + 8) + 6` instructions. -/
def buildMaskMatCode : Code .standard 14 :=
  ram[
    bmOne ← #1;
    bmI ← #0;
    bmRowA ← bmBaseA;
    bmRowO ← bmBaseO;
    while bmI < bmA do [ ⟪maskMatOuterBody⟫ ]
  ]

theorem isRandFree_buildMaskMatCode : buildMaskMatCode.IsRandFree := by decide +kernel

theorem not_readsWidth_buildMaskMatCode : ¬ buildMaskMatCode.ReadsWidth := by decide +kernel

theorem buildMaskMatCode_spec {a n flag w : ℕ} (A : Matrix (Fin a) (Fin n) Bool) (U : Fin n → Bool)
    (baseA baseM baseO : ℕ)
    (hdOA : DisjointRange baseO (a * n) baseA (a * n))
    (hdOM : DisjointRange baseO (a * n) baseM n)
    (hfit : Fits w (max (max (baseA + a * n) (baseM + n)) (baseO + a * n) + a + n + 4))
    {x : Data 14}
    (h0 : x.regs 0 = a) (h1 : x.regs 1 = n) (h2 : x.regs 2 = baseA)
    (h3 : x.regs 3 = baseM) (h4 : x.regs 4 = baseO) (h5 : x.regs 5 = flag)
    (hA : BoolMatAt A baseA x.mem) (hM : MaskAt U baseM x.mem) :
    ∃ y : Data 14,
      ExecWithin w buildMaskMatCode x y (a * (n * 13 + 8) + 6) ∧
      MatAt (if flag = 1 then weightedNatMat A U else maskedNatMat A U) baseO y.mem ∧
      ∀ addr, ¬ (baseO ≤ addr ∧ addr < baseO + a * n) → y.mem addr = x.mem addr := by
  have h0' : x.regs bmA = a := h0
  have h1' : x.regs bmN = n := h1
  have h2' : x.regs bmBaseA = baseA := h2
  have h3' : x.regs bmBaseM = baseM := h3
  have h4' : x.regs bmBaseO = baseO := h4
  have h5' : x.regs bmFlag = flag := h5
  let s1 := x.set bmOne 1
  let s2 := s1.set bmI 0
  let s3 := s2.set bmRowA baseA
  let s4 := s3.set bmRowO baseO
  have hs1 : ExecWithin (B := .standard) w (ram[ bmOne ← #1 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have hs2 : ExecWithin (B := .standard) w (ram[ bmI ← #0 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  have hs3 : ExecWithin (B := .standard) w (ram[ bmRowA ← bmBaseA ]) s2 s3 1 :=
    execCopy (by wram_simp [s2, s1, h2'])
  have hs4 : ExecWithin (B := .standard) w (ram[ bmRowO ← bmBaseO ]) s3 s4 1 :=
    execCopy (by wram_simp [s3, s2, s1, h4'])
  let Mtarget : Matrix (Fin a) (Fin n) ℕ :=
    if flag = 1 then weightedNatMat A U else maskedNatMat A U
  have hmaxA : baseA + a * n ≤ max (max (baseA + a * n) (baseM + n)) (baseO + a * n) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hmaxM : baseM + n ≤ max (max (baseA + a * n) (baseM + n)) (baseO + a * n) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hmaxO : baseO + a * n ≤ max (max (baseA + a * n) (baseM + n)) (baseO + a * n) :=
    le_max_right _ _
  let OuterInv : ℕ → Data 14 → Prop := fun i s ↦
    s.regs bmA = a ∧ s.regs bmN = n ∧ s.regs bmBaseA = baseA ∧ s.regs bmBaseM = baseM ∧
    s.regs bmBaseO = baseO ∧ s.regs bmFlag = flag ∧ s.regs bmOne = 1 ∧
    s.regs bmRowA = baseA + i * n ∧ s.regs bmRowO = baseO + i * n ∧
    (∀ r (hr : r < i) (hr' : r < a) (k : Fin n),
      s.mem (baseO + r * n + k.val) = Mtarget ⟨r, hr'⟩ k) ∧
    ∀ addr, ¬ (baseO ≤ addr ∧ addr < baseO + i * n) → s.mem addr = x.mem addr
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := a) (T := n * 13 + 6)
    (index := bmI) (limit := bmA) (body := maskMatOuterBody) (x := s4) OuterInv
    (fun s hs ↦ hs.1)
    (fun s hs hlt ↦ by
      set i := s.regs bmI with hi_eq
      have hia : i < a := hlt
      let iFin : Fin a := ⟨i, hia⟩
      let u0 := s.set bmK 0
      have hu0 : ExecWithin (B := .standard) w (ram[ bmK ← #0 ]) s u0 1 :=
        execConst (hfit.of_le (by omega))
      let InnerInv : ℕ → Data 14 → Prop := fun k u ↦
        u.regs bmA = a ∧ u.regs bmN = n ∧ u.regs bmBaseA = baseA ∧ u.regs bmBaseM = baseM ∧
        u.regs bmBaseO = baseO ∧ u.regs bmFlag = flag ∧ u.regs bmOne = 1 ∧
        u.regs bmI = i ∧ u.regs bmRowA = baseA + i * n ∧ u.regs bmRowO = baseO + i * n ∧
        (∀ t (ht : t < k) (ht' : t < n),
          u.mem (baseO + i * n + t) = Mtarget iFin ⟨t, ht'⟩) ∧
        ∀ addr, ¬ (baseO + i * n ≤ addr ∧ addr < baseO + i * n + k) → u.mem addr = s.mem addr
      obtain ⟨u, hu_ex, huP, _⟩ := ExecWithin.loop_count (w := w) (N := n) (T := 11)
        (index := bmK) (limit := bmN) (body := maskMatInnerBody) (x := u0) InnerInv
        (fun u hu ↦ hu.2.1)
        (fun u hu hkn ↦ by
          set k := u.regs bmK with hk_eq
          let kFin : Fin n := ⟨k, hkn⟩
          have himul : (i + 1) * n ≤ a * n := Nat.mul_le_mul_right n hia
          have hiadd : i * n + n = (i + 1) * n := by ring
          have hmemA_in : baseA ≤ baseA + i * n + k ∧ baseA + i * n + k < baseA + a * n := by
            omega
          have hmemA_notO : ¬ (baseO ≤ baseA + i * n + k ∧ baseA + i * n + k < baseO + a * n) :=
            hdOA.symm.not_mem_of_mem hmemA_in
          have hmemA_u : u.mem (baseA + i * n + k) = if A iFin kFin then 1 else 0 := by
            rw [hu.2.2.2.2.2.2.2.2.2.2.2 _ (fun hbad ↦ hmemA_notO ⟨by omega, by omega⟩)]
            rw [hs.2.2.2.2.2.2.2.2.2.2 _ (fun hbad ↦ hmemA_notO ⟨hbad.1, by omega⟩)]
            exact hA iFin kFin
          have hmemM_in : baseM ≤ baseM + k ∧ baseM + k < baseM + n := by omega
          have hmemM_notO : ¬ (baseO ≤ baseM + k ∧ baseM + k < baseO + a * n) :=
            hdOM.symm.not_mem_of_mem hmemM_in
          have hmemM_u : u.mem (baseM + k) = if U kFin then 1 else 0 := by
            rw [hu.2.2.2.2.2.2.2.2.2.2.2 _ (fun hbad ↦ hmemM_notO ⟨by omega, by omega⟩)]
            rw [hs.2.2.2.2.2.2.2.2.2.2 _ (fun hbad ↦ hmemM_notO ⟨hbad.1, by omega⟩)]
            exact hM kFin
          set vA := if A iFin kFin then 1 else 0
          set vM := if U kFin then 1 else 0
          have hvAM : vA * vM = if A iFin kFin && U kFin then 1 else 0 := by
            dsimp only [vA, vM]; cases A iFin kFin <;> cases U kFin <;> rfl
          have hval_final : (if flag = 1 then vA * vM * k else vA * vM) = Mtarget iFin kFin := by
            dsimp only [Mtarget]
            rw [hvAM]
            by_cases hf : flag = 1
            · simp only [hf, ite_true, weightedNatMat_apply]
              cases A iFin kFin <;> cases U kFin <;> simp [kFin]
            · simp [hf, maskedNatMat_apply]
          let t1 := u.set bmAddr (baseA + i * n + k)
          let t2 := t1.set bmVA vA
          let t3 := t2.set bmAddr (baseM + k)
          let t4 := t3.set bmVM vM
          let t5 := t4.set bmVA (vA * vM)
          let t6 := if flag = 1 then t5.set bmVA (vA * vM * k) else t5.set bmOne 1
          let t7 := t6.set bmAddr (baseO + i * n + k)
          let t8 := t7.write (baseO + i * n + k) (Mtarget iFin kFin)
          let t9 := t8.set bmK (k + 1)
          have ht1 : ExecWithin (B := .standard) w (ram[ bmAddr ← bmRowA + bmK ]) u t1 1 :=
            execBin (by simp [BinOp.eval, hu.2.2.2.2.2.2.2.2.1, hk_eq.symm]) (hfit.of_le (by omega))
          have ht2 : ExecWithin (B := .standard) w (ram[ bmVA ← *bmAddr ]) t1 t2 1 :=
            execLoad (addr := baseA + i * n + k) (by wram_simp [t1]) (by simpa [t1] using hmemA_u)
          have ht3 : ExecWithin (B := .standard) w (ram[ bmAddr ← bmBaseM + bmK ]) t2 t3 1 :=
            execBin (by wram_simp [BinOp.eval, t2, t1, hu.2.2.2.1, hk_eq.symm])
              (hfit.of_le (by omega))
          have ht4 : ExecWithin (B := .standard) w (ram[ bmVM ← *bmAddr ]) t3 t4 1 :=
            execLoad (addr := baseM + k) (by wram_simp [t3]) (by simpa [t3, t2, t1] using hmemM_u)
          have hvAM_le : vA * vM ≤ 1 := by rw [hvAM]; split_ifs <;> omega
          have ht5 : ExecWithin (B := .standard) w (ram[ bmVA ← bmVA * bmVM ]) t4 t5 1 :=
            execBin (by wram_simp [BinOp.eval, t4, t3, t2]) (hfit.of_le (by omega))
          have ht6 : ExecWithin (B := .standard) w
              (ram[ if bmFlag = bmOne then [ bmVA ← bmVA * bmK ] else [ bmOne ← #1 ] ])
              t5 t6 3 := by
            have hfl5 : t5.regs bmFlag = flag := by wram_simp [t5, t4, t3, t2, t1, hu.2.2.2.2.2.1]
            have ho5 : t5.regs bmOne = 1 := by wram_simp [t5, t4, t3, t2, t1, hu.2.2.2.2.2.2.1]
            by_cases hf : flag = 1
            · simp only [t6, hf, ite_true]
              refine (ExecWithin.branch_pos (T := 1) (by simp [Cond.holds_eq, hfl5, ho5, hf])
                ?_).mono (by omega)
              exact execBin (by wram_simp [BinOp.eval, t5, t4, t3, t2, t1, hk_eq.symm])
                (hfit.of_le (by
                  have : vA * vM * k ≤ 1 * k := Nat.mul_le_mul_right k hvAM_le
                  omega))
            · simp only [t6, hf, ite_false]
              refine (ExecWithin.branch_neg (T := 1) (by simp [Cond.holds_eq, hfl5, ho5, hf])
                ?_).mono (by omega)
              exact execConst (hfit.of_le (by omega))
          have ht6_va : t6.regs bmVA = Mtarget iFin kFin := by
            rw [← hval_final]
            dsimp only [t6]; split_ifs <;> wram_simp [t5]
          have ht7 : ExecWithin (B := .standard) w (ram[ bmAddr ← bmRowO + bmK ]) t6 t7 1 :=
            execBin (by
              have hr : t6.regs bmRowO = baseO + i * n := by
                dsimp only [t6]; split_ifs <;>
                  wram_simp [t5, t4, t3, t2, t1, hu.2.2.2.2.2.2.2.2.2.1]
              have hk' : t6.regs bmK = k := by
                dsimp only [t6]; split_ifs <;> wram_simp [t5, t4, t3, t2, t1, hk_eq.symm]
              simp [BinOp.eval, hr, hk']) (hfit.of_le (by omega))
          have ht8 : ExecWithin (B := .standard) w (ram[ *bmAddr ← bmVA ]) t7 t8 1 :=
            execStore (by wram_simp [t7]) (by wram_simp [t7, ht6_va])
          have ht9 : ExecWithin (B := .standard) w (ram[ bmK ← bmK + bmOne ]) t8 t9 1 :=
            execBin (by
              have hk' : t8.regs bmK = k := by
                dsimp only [t8, t7, t6]; split_ifs <;> wram_simp [t5, t4, t3, t2, t1, hk_eq.symm]
              have ho' : t8.regs bmOne = 1 := by
                dsimp only [t8, t7, t6]; split_ifs <;>
                  wram_simp [t5, t4, t3, t2, t1, hu.2.2.2.2.2.2.1]
              simp [BinOp.eval, hk', ho']) (hfit.of_le (by omega))
          refine ⟨t9, (ht1.seq (ht2.seq (ht3.seq (ht4.seq (ht5.seq (ht6.seq (ht7.seq
            (ht8.seq ht9)))))))).mono (by omega),
            ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t ht ht' ↦ ?_, fun addr haddr ↦ ?_⟩,
            by wram_simp [t9]⟩
          · dsimp only [t9, t8, t7, t6]; split_ifs <;> wram_simp [t5, t4, t3, t2, t1, hu.1]
          · dsimp only [t9, t8, t7, t6]; split_ifs <;> wram_simp [t5, t4, t3, t2, t1, hu.2.1]
          · dsimp only [t9, t8, t7, t6]; split_ifs <;> wram_simp [t5, t4, t3, t2, t1, hu.2.2.1]
          · dsimp only [t9, t8, t7, t6]; split_ifs <;> wram_simp [t5, t4, t3, t2, t1, hu.2.2.2.1]
          · dsimp only [t9, t8, t7, t6]; split_ifs <;> wram_simp [t5, t4, t3, t2, t1, hu.2.2.2.2.1]
          · dsimp only [t9, t8, t7, t6]; split_ifs <;>
              wram_simp [t5, t4, t3, t2, t1, hu.2.2.2.2.2.1]
          · dsimp only [t9, t8, t7, t6]; split_ifs <;>
              wram_simp [t5, t4, t3, t2, t1, hu.2.2.2.2.2.2.1]
          · dsimp only [t9, t8, t7, t6]; split_ifs <;>
              wram_simp [t5, t4, t3, t2, t1, hu.2.2.2.2.2.2.2.1]
          · dsimp only [t9, t8, t7, t6]; split_ifs <;>
              wram_simp [t5, t4, t3, t2, t1, hu.2.2.2.2.2.2.2.2.1]
          · dsimp only [t9, t8, t7, t6]; split_ifs <;>
              wram_simp [t5, t4, t3, t2, t1, hu.2.2.2.2.2.2.2.2.2.1]
          · by_cases htk : t = k
            · subst htk; simp [t9, t8, kFin]
            · have hne : baseO + i * n + t ≠ baseO + i * n + k := by omega
              have hmem : t9.mem (baseO + i * n + t) = u.mem (baseO + i * n + t) := by
                dsimp only [t9, t8, t7, t6]; split_ifs <;>
                  simp [t5, t4, t3, t2, t1, Function.update_of_ne hne]
              rw [hmem]; exact hu.2.2.2.2.2.2.2.2.2.2.1 t (by omega) ht'
          · have hne : addr ≠ baseO + i * n + k := by omega
            have hmem : t9.mem addr = u.mem addr := by
              dsimp only [t9, t8, t7, t6]; split_ifs <;>
                simp [t5, t4, t3, t2, t1, Function.update_of_ne hne]
            rw [hmem]; exact hu.2.2.2.2.2.2.2.2.2.2.2 addr (by omega))
        (by wram_simp [u0]; exact Nat.zero_le n)
        ⟨by wram_simp [u0, hs.1], by wram_simp [u0, hs.2.1], by wram_simp [u0, hs.2.2.1],
          by wram_simp [u0, hs.2.2.2.1], by wram_simp [u0, hs.2.2.2.2.1],
          by wram_simp [u0, hs.2.2.2.2.2.1], by wram_simp [u0, hs.2.2.2.2.2.2.1],
          by wram_simp [u0, hi_eq.symm], by wram_simp [u0, hs.2.2.2.2.2.2.2.1],
          by wram_simp [u0, hs.2.2.2.2.2.2.2.2.1],
          fun _ ht _ ↦ by wram_simp [u0] at ht, fun _ _ ↦ rfl⟩
      have himul : (i + 1) * n ≤ a * n := Nat.mul_le_mul_right n hia
      have hiadd : i * n + n = (i + 1) * n := by ring
      let v1 := u.set bmRowA (baseA + (i + 1) * n)
      let v2 := v1.set bmRowO (baseO + (i + 1) * n)
      let v3 := v2.set bmI (i + 1)
      have hv1 : ExecWithin (B := .standard) w (ram[ bmRowA ← bmRowA + bmN ]) u v1 1 :=
        execBin (by simp [BinOp.eval, huP.2.2.2.2.2.2.2.2.1, huP.2.1]; ring) (hfit.of_le (by omega))
      have hv2 : ExecWithin (B := .standard) w (ram[ bmRowO ← bmRowO + bmN ]) v1 v2 1 :=
        execBin (by wram_simp [BinOp.eval, v1, huP.2.2.2.2.2.2.2.2.2.1, huP.2.1]; ring)
          (hfit.of_le (by omega))
      have hv3 : ExecWithin (B := .standard) w (ram[ bmI ← bmI + bmOne ]) v2 v3 1 :=
        execBin (by wram_simp [BinOp.eval, v2, v1, huP.2.2.2.2.2.2.2.1, huP.2.2.2.2.2.2.1])
          (hfit.of_le (by omega))
      have hu_ex' : ExecWithin w (.loop (.lt bmK bmN) maskMatInnerBody) u0 u (n * 13 + 2) := by
        have hk0 : u0.regs bmK = 0 := by wram_simp [u0]
        exact hu_ex.mono (by rw [hk0, Nat.sub_zero])
      refine ⟨v3, (hu0.seq (hu_ex'.seq (hv1.seq (hv2.seq hv3)))).mono (by omega),
        ⟨by wram_simp [v3, v2, v1, huP.1], by wram_simp [v3, v2, v1, huP.2.1],
          by wram_simp [v3, v2, v1, huP.2.2.1], by wram_simp [v3, v2, v1, huP.2.2.2.1],
          by wram_simp [v3, v2, v1, huP.2.2.2.2.1], by wram_simp [v3, v2, v1, huP.2.2.2.2.2.1],
          by wram_simp [v3, v2, v1, huP.2.2.2.2.2.2.1], by wram_simp [v3, v2, v1],
          by wram_simp [v3, v2], fun r hr hr' k ↦ ?_, fun addr haddr ↦ ?_⟩,
        by wram_simp [v3]⟩
      · by_cases hri : r = i
        · subst hri
          simpa [v3, v2, v1, iFin] using huP.2.2.2.2.2.2.2.2.2.2.1 k.val k.isLt k.isLt
        · simp only [v3, v2, v1, Data.set_mem]
          rw [huP.2.2.2.2.2.2.2.2.2.2.2]
          · exact hs.2.2.2.2.2.2.2.2.2.1 r (by omega) hr' k
          · have hrmul : (r + 1) * n ≤ i * n := Nat.mul_le_mul_right n (by omega)
            have hradd : r * n + n = (r + 1) * n := by ring
            have hk := k.isLt
            omega
      · simp only [v3, v2, v1, Data.set_mem]
        rw [huP.2.2.2.2.2.2.2.2.2.2.2 _ (by omega)]
        exact hs.2.2.2.2.2.2.2.2.2.2 addr (by omega))
    (by wram_simp [s4, s3, s2]; exact Nat.zero_le a)
    ⟨by wram_simp [s4, s3, s2, s1, h0'], by wram_simp [s4, s3, s2, s1, h1'],
      by wram_simp [s4, s3, s2, s1, h2'], by wram_simp [s4, s3, s2, s1, h3'],
      by wram_simp [s4, s3, s2, s1, h4'], by wram_simp [s4, s3, s2, s1, h5'],
      by wram_simp [s4, s3, s2, s1], by wram_simp [s4, s3, s2, s1]; omega,
      by wram_simp [s4, s3, s2, s1]; omega,
      fun _ hr _ _ ↦ by wram_simp [s4, s3, s2] at hr, fun _ _ ↦ by simp [s4, s3, s2, s1]⟩
  refine ⟨y, (hs1.seq (hs2.seq (hs3.seq (hs4.seq hy_ex)))).mono ?_,
    fun i k ↦ hyP.2.2.2.2.2.2.2.2.2.1 i.val i.isLt i.isLt k, hyP.2.2.2.2.2.2.2.2.2.2⟩
  have hi4 : s4.regs bmI = 0 := by wram_simp [s4, s3, s2]
  rw [hi4, Nat.sub_zero, show n * 13 + 6 + 2 = n * 13 + 8 by omega]
  omega

end MaskBuilders

/-! ### Unique-witness merger (`mergeWitnessCode`) -/

section MergeWitness

private abbrev mwSz : Fin 14 := 0
private abbrev mwN : Fin 14 := 1
private abbrev mwBaseW : Fin 14 := 2
private abbrev mwBaseC : Fin 14 := 3
private abbrev mwBaseS : Fin 14 := 4
private abbrev mwI : Fin 14 := 5
private abbrev mwAddr : Fin 14 := 6
private abbrev mwW : Fin 14 := 7
private abbrev mwC : Fin 14 := 8
private abbrev mwS : Fin 14 := 9
private abbrev mwOne : Fin 14 := 10

private def mergeWitnessBody : Code .standard 14 :=
  ram[
    mwAddr ← mwBaseW + mwI;
    mwW ← *mwAddr;
    if mwW = mwN then [
      mwAddr ← mwBaseC + mwI;
      mwC ← *mwAddr;
      if mwC = mwOne then [
        mwAddr ← mwBaseS + mwI;
        mwS ← *mwAddr;
        if mwS < mwN then [
          mwAddr ← mwBaseW + mwI;
          *mwAddr ← mwS
        ] else [ mwOne ← #1 ]
      ] else [ mwOne ← #1 ]
    ] else [ mwOne ← #1 ];
    mwI ← mwI + mwOne
  ]

/-- Linear-time unique-witness update over `sz = a * n` entries
(`regs 0..4 = sz, n, baseW, baseCnt, baseSum`) in `sz * 17 + 4` instructions. -/
def mergeWitnessCode : Code .standard 14 :=
  ram[
    mwI ← #0;
    mwOne ← #1;
    while mwI < mwSz do [ ⟪mergeWitnessBody⟫ ]
  ]

theorem isRandFree_mergeWitnessCode : mergeWitnessCode.IsRandFree := by decide +kernel

theorem not_readsWidth_mergeWitnessCode : ¬ mergeWitnessCode.ReadsWidth := by decide +kernel

theorem mergeWitnessCode_spec {a n w : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin n) Bool) (U : Fin n → Bool)
    (W : Matrix (Fin a) (Fin n) (Option (Fin n))) (baseW baseC baseS : ℕ)
    (hdWC : DisjointRange baseW (a * n) baseC (a * n))
    (hdWS : DisjointRange baseW (a * n) baseS (a * n))
    (hfit : Fits w (max (max (baseW + a * n) (baseC + a * n)) (baseS + a * n) + 4))
    {x : Data 14}
    (h0 : x.regs 0 = a * n) (h1 : x.regs 1 = n)
    (h2 : x.regs 2 = baseW) (h3 : x.regs 3 = baseC) (h4 : x.regs 4 = baseS)
    (hW : WitnessMatAt W baseW x.mem)
    (hC : MatAt (maskedNatMat A U * boolMatrixToNat B) baseC x.mem)
    (hS : MatAt (weightedNatMat A U * boolMatrixToNat B) baseS x.mem) :
    ∃ y : Data 14,
      ExecWithin w mergeWitnessCode x y (a * n * 17 + 4) ∧
      WitnessMatAt (uniqueWitnessUpdate A B U W) baseW y.mem ∧
      ∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) → y.mem addr = x.mem addr := by
  have h0' : x.regs mwSz = a * n := h0
  have h1' : x.regs mwN = n := h1
  have h2' : x.regs mwBaseW = baseW := h2
  have h3' : x.regs mwBaseC = baseC := h3
  have h4' : x.regs mwBaseS = baseS := h4
  let s1 := x.set mwI 0
  let s2 := s1.set mwOne 1
  have hs1 : ExecWithin (B := .standard) w (ram[ mwI ← #0 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have hs2 : ExecWithin (B := .standard) w (ram[ mwOne ← #1 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  let Wnew := uniqueWitnessUpdate A B U W
  let enc (idx : ℕ) : ℕ :=
    if h : idx < a * n then
      let i : Fin a := ⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let j : Fin n := ⟨idx % n, Nat.mod_lt idx (by
        by_contra hn0; simp [show n = 0 by omega] at h)⟩
      match Wnew i j with | none => n | some k => k.val
    else 0
  let Inv : ℕ → Data 14 → Prop := fun idx s ↦
    s.regs mwSz = a * n ∧ s.regs mwN = n ∧ s.regs mwBaseW = baseW ∧
    s.regs mwBaseC = baseC ∧ s.regs mwBaseS = baseS ∧ s.regs mwOne = 1 ∧
    (∀ t < idx, s.mem (baseW + t) = enc t) ∧
    ∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + idx) → s.mem addr = x.mem addr
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := a * n) (T := 15)
    (index := mwI) (limit := mwSz) (body := mergeWitnessBody) (x := s2) Inv
    (fun s hs ↦ hs.1)
    (fun s hs hlt ↦ by
      set idx := s.regs mwI with hidx_eq
      have hn_pos : 0 < n := by
        by_contra h0n; simp [show n = 0 by omega] at hlt
      let i : Fin a := ⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let j : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
      have hidx_eq_ij : i.val * n + j.val = idx := by
        dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
      have hmaxW : baseW + a * n ≤ max (max (baseW + a * n) (baseC + a * n)) (baseS + a * n) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hmaxC : baseC + a * n ≤ max (max (baseW + a * n) (baseC + a * n)) (baseS + a * n) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hmaxS : baseS + a * n ≤ max (max (baseW + a * n) (baseC + a * n)) (baseS + a * n) :=
        le_max_right _ _
      have hW_cur : s.mem (baseW + idx) = match W i j with | none => n | some k => k.val := by
        rw [hs.2.2.2.2.2.2.2 _ (by omega), ← hidx_eq_ij, ← Nat.add_assoc]
        exact hW i j
      have hC_cur : s.mem (baseC + idx) = (maskedNatMat A U * boolMatrixToNat B) i j := by
        have hnotW : ¬ (baseW ≤ baseC + idx ∧ baseC + idx < baseW + a * n) :=
          hdWC.symm.not_mem_of_mem ⟨by omega, by omega⟩
        rw [hs.2.2.2.2.2.2.2 _ (fun hb ↦ hnotW ⟨hb.1, by omega⟩), ← hidx_eq_ij, ← Nat.add_assoc]
        exact hC i j
      have hS_cur : s.mem (baseS + idx) = (weightedNatMat A U * boolMatrixToNat B) i j := by
        have hnotW : ¬ (baseW ≤ baseS + idx ∧ baseS + idx < baseW + a * n) :=
          hdWS.symm.not_mem_of_mem ⟨by omega, by omega⟩
        rw [hs.2.2.2.2.2.2.2 _ (fun hb ↦ hnotW ⟨hb.1, by omega⟩), ← hidx_eq_ij, ← Nat.add_assoc]
        exact hS i j
      set wVal := match W i j with | none => n | some k => k.val
      set cVal := (maskedNatMat A U * boolMatrixToNat B) i j
      set sVal := (weightedNatMat A U * boolMatrixToNat B) i j
      let t1 := s.set mwAddr (baseW + idx)
      let t2 := t1.set mwW wVal
      have ht1 : ExecWithin (B := .standard) w (ram[ mwAddr ← mwBaseW + mwI ]) s t1 1 :=
        execBin (by simp [BinOp.eval, hs.2.2.1, hidx_eq.symm]) (hfit.of_le (by omega))
      have ht2 : ExecWithin (B := .standard) w (ram[ mwW ← *mwAddr ]) t1 t2 1 :=
        execLoad (addr := baseW + idx) (by wram_simp [t1]) (by simpa [t1] using hW_cur)
      have hbranch : ∃ t3 : Data 14,
          ExecWithin (B := .standard) w
            (ram[
              if mwW = mwN then [
                mwAddr ← mwBaseC + mwI;
                mwC ← *mwAddr;
                if mwC = mwOne then [
                  mwAddr ← mwBaseS + mwI;
                  mwS ← *mwAddr;
                  if mwS < mwN then [
                    mwAddr ← mwBaseW + mwI;
                    *mwAddr ← mwS
                  ] else [ mwOne ← #1 ]
                ] else [ mwOne ← #1 ]
              ] else [ mwOne ← #1 ]
            ]) t2 t3 12 ∧
          t3.regs mwSz = a * n ∧ t3.regs mwN = n ∧ t3.regs mwBaseW = baseW ∧
          t3.regs mwBaseC = baseC ∧ t3.regs mwBaseS = baseS ∧ t3.regs mwOne = 1 ∧
          t3.regs mwI = idx ∧
          t3.mem (baseW + idx) = enc idx ∧
          ∀ addr, addr ≠ baseW + idx → t3.mem addr = s.mem addr := by
        have henc_val : enc idx = match Wnew i j with | none => n | some k => k.val := by
          simp only [enc, hlt, dite_true, i, j]
        cases hWij : W i j with
        | some k =>
          have hwVal : wVal = k.val := by simp [wVal, hWij]
          have hne_wn : wVal ≠ n := by have := k.isLt; omega
          have henc_k : enc idx = k.val := by
            rw [henc_val]; simp [Wnew, uniqueWitnessUpdate_apply, hWij]
          let t3 := t2.set mwOne 1
          refine ⟨t3, (ExecWithin.branch_neg (T := 1)
            (by wram_simp [Cond.holds_eq, t2, t1, hs.2.1, hne_wn])
            (execConst (hfit.of_le (by omega)))).mono (by omega),
            by wram_simp [t3, t2, t1, hs.1], by wram_simp [t3, t2, t1, hs.2.1],
            by wram_simp [t3, t2, t1, hs.2.2.1], by wram_simp [t3, t2, t1, hs.2.2.2.1],
            by wram_simp [t3, t2, t1, hs.2.2.2.2.1], by wram_simp [t3],
            by wram_simp [t3, t2, t1, hidx_eq.symm],
            by rw [show t3.mem (baseW + idx) = s.mem (baseW + idx) from rfl, hW_cur, hwVal,
              henc_k],
            fun _ _ ↦ by simp [t3, t2, t1]⟩
        | none =>
          have hwVal : wVal = n := by simp [wVal, hWij]
          let u1 := t2.set mwAddr (baseC + idx)
          let u2 := u1.set mwC cVal
          have hu1 : ExecWithin (B := .standard) w (ram[ mwAddr ← mwBaseC + mwI ]) t2 u1 1 :=
            execBin (by wram_simp [BinOp.eval, t2, t1, hs.2.2.2.1, hidx_eq.symm])
              (hfit.of_le (by omega))
          have hu2 : ExecWithin (B := .standard) w (ram[ mwC ← *mwAddr ]) u1 u2 1 :=
            execLoad (addr := baseC + idx) (by wram_simp [u1]) (by simpa [u1, t2, t1] using hC_cur)
          by_cases hc1 : cVal = 1
          · let u3 := u2.set mwAddr (baseS + idx)
            let u4 := u3.set mwS sVal
            have hu3 : ExecWithin (B := .standard) w (ram[ mwAddr ← mwBaseS + mwI ]) u2 u3 1 :=
              execBin (by wram_simp [BinOp.eval, u2, u1, t2, t1, hs.2.2.2.2.1, hidx_eq.symm])
                (hfit.of_le (by omega))
            have hu4 : ExecWithin (B := .standard) w (ram[ mwS ← *mwAddr ]) u3 u4 1 :=
              execLoad (addr := baseS + idx) (by wram_simp [u3])
                (by simpa [u3, u2, u1, t2, t1] using hS_cur)
            by_cases hs_lt : sVal < n
            · have henc_s : enc idx = sVal := by
                rw [henc_val]; simp [Wnew, uniqueWitnessUpdate_apply, hWij, cVal, sVal, hc1, hs_lt]
              let u5 := u4.set mwAddr (baseW + idx)
              let t3 := u5.write (baseW + idx) sVal
              have hu5 : ExecWithin (B := .standard) w (ram[ mwAddr ← mwBaseW + mwI ]) u4 u5 1 :=
                execBin (by wram_simp [BinOp.eval, u4, u3, u2, u1, t2, t1, hs.2.2.1, hidx_eq.symm])
                  (hfit.of_le (by omega))
              have hu6 : ExecWithin (B := .standard) w (ram[ *mwAddr ← mwS ]) u5 t3 1 :=
                execStore (by wram_simp [u5]) (by wram_simp [u5, u4])
              have hbr3 : ExecWithin (B := .standard) w
                  (ram[ if mwS < mwN then [ mwAddr ← mwBaseW + mwI; *mwAddr ← mwS ]
                    else [ mwOne ← #1 ] ]) u4 t3 3 :=
                (ExecWithin.branch_pos (T := 2)
                  (by wram_simp [Cond.holds_lt, u4, u3, u2, u1, t2, t1, hs.2.1]; exact hs_lt)
                  (hu5.seq hu6)).mono (by omega)
              have hbr2 : ExecWithin (B := .standard) w
                  (ram[ if mwC = mwOne then [
                    mwAddr ← mwBaseS + mwI; mwS ← *mwAddr;
                    if mwS < mwN then [ mwAddr ← mwBaseW + mwI; *mwAddr ← mwS ]
                    else [ mwOne ← #1 ] ] else [ mwOne ← #1 ] ]) u2 t3 6 :=
                (ExecWithin.branch_pos (T := 5)
                  (by wram_simp [Cond.holds_eq, u2, u1, t2, t1, hs.2.2.2.2.2.1, hc1])
                  ((hu3.seq (hu4.seq hbr3)).mono (by omega))).mono (by omega)
              refine ⟨t3, (ExecWithin.branch_pos (T := 8)
                (by wram_simp [Cond.holds_eq, t2, t1, hs.2.1, hwVal])
                ((hu1.seq (hu2.seq hbr2)).mono (by omega))).mono (by omega),
                by wram_simp [t3, u5, u4, u3, u2, u1, t2, t1, hs.1],
                by wram_simp [t3, u5, u4, u3, u2, u1, t2, t1, hs.2.1],
                by wram_simp [t3, u5, u4, u3, u2, u1, t2, t1, hs.2.2.1],
                by wram_simp [t3, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.1],
                by wram_simp [t3, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.1],
                by wram_simp [t3, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.2.1],
                by wram_simp [t3, u5, u4, u3, u2, u1, t2, t1, hidx_eq.symm],
                by simp [t3, henc_s],
                fun addr hne ↦ by simp [t3, u5, u4, u3, u2, u1, t2, t1, Function.update_of_ne hne]⟩
            · have henc_n : enc idx = n := by
                rw [henc_val]; simp [Wnew, uniqueWitnessUpdate_apply, hWij, cVal, sVal, hc1, hs_lt]
              let t3 := u4.set mwOne 1
              have hbr3 : ExecWithin (B := .standard) w
                  (ram[ if mwS < mwN then [ mwAddr ← mwBaseW + mwI; *mwAddr ← mwS ]
                    else [ mwOne ← #1 ] ]) u4 t3 3 :=
                (ExecWithin.branch_neg (T := 1)
                  (by wram_simp [Cond.holds_lt, u4, u3, u2, u1, t2, t1, hs.2.1]; exact hs_lt)
                  (execConst (hfit.of_le (by omega)))).mono (by omega)
              have hbr2 : ExecWithin (B := .standard) w
                  (ram[ if mwC = mwOne then [
                    mwAddr ← mwBaseS + mwI; mwS ← *mwAddr;
                    if mwS < mwN then [ mwAddr ← mwBaseW + mwI; *mwAddr ← mwS ]
                    else [ mwOne ← #1 ] ] else [ mwOne ← #1 ] ]) u2 t3 6 :=
                (ExecWithin.branch_pos (T := 5)
                  (by wram_simp [Cond.holds_eq, u2, u1, t2, t1, hs.2.2.2.2.2.1, hc1])
                  ((hu3.seq (hu4.seq hbr3)).mono (by omega))).mono (by omega)
              refine ⟨t3, (ExecWithin.branch_pos (T := 8)
                (by wram_simp [Cond.holds_eq, t2, t1, hs.2.1, hwVal])
                ((hu1.seq (hu2.seq hbr2)).mono (by omega))).mono (by omega),
                by wram_simp [t3, u4, u3, u2, u1, t2, t1, hs.1],
                by wram_simp [t3, u4, u3, u2, u1, t2, t1, hs.2.1],
                by wram_simp [t3, u4, u3, u2, u1, t2, t1, hs.2.2.1],
                by wram_simp [t3, u4, u3, u2, u1, t2, t1, hs.2.2.2.1],
                by wram_simp [t3, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.1],
                by wram_simp [t3],
                by wram_simp [t3, u4, u3, u2, u1, t2, t1, hidx_eq.symm],
                by rw [show t3.mem (baseW + idx) = s.mem (baseW + idx) from rfl, hW_cur, hwVal,
                  henc_n],
                fun _ _ ↦ by simp [t3, u4, u3, u2, u1, t2, t1]⟩
          · have henc_n : enc idx = n := by
              rw [henc_val]; simp [Wnew, uniqueWitnessUpdate_apply, hWij, cVal, hc1]
            let t3 := u2.set mwOne 1
            have hbr2 : ExecWithin (B := .standard) w
                (ram[ if mwC = mwOne then [
                  mwAddr ← mwBaseS + mwI; mwS ← *mwAddr;
                  if mwS < mwN then [ mwAddr ← mwBaseW + mwI; *mwAddr ← mwS ]
                  else [ mwOne ← #1 ] ] else [ mwOne ← #1 ] ]) u2 t3 6 :=
              (ExecWithin.branch_neg (T := 1)
                (by wram_simp [Cond.holds_eq, u2, u1, t2, t1, hs.2.2.2.2.2.1, hc1])
                (execConst (hfit.of_le (by omega)))).mono (by omega)
            refine ⟨t3, (ExecWithin.branch_pos (T := 8)
              (by wram_simp [Cond.holds_eq, t2, t1, hs.2.1, hwVal])
              ((hu1.seq (hu2.seq hbr2)).mono (by omega))).mono (by omega),
              by wram_simp [t3, u2, u1, t2, t1, hs.1],
              by wram_simp [t3, u2, u1, t2, t1, hs.2.1],
              by wram_simp [t3, u2, u1, t2, t1, hs.2.2.1],
              by wram_simp [t3, u2, u1, t2, t1, hs.2.2.2.1],
              by wram_simp [t3, u2, u1, t2, t1, hs.2.2.2.2.1],
              by wram_simp [t3],
              by wram_simp [t3, u2, u1, t2, t1, hidx_eq.symm],
              by rw [show t3.mem (baseW + idx) = s.mem (baseW + idx) from rfl, hW_cur, hwVal,
                henc_n],
              fun _ _ ↦ by simp [t3, u2, u1, t2, t1]⟩
      obtain ⟨t3, ht3_ex, ht3Sz, ht3N, ht3W, ht3C, ht3S, ht3One, ht3I, ht3_at, ht3_fr⟩ := hbranch
      let t4 := t3.set mwI (idx + 1)
      have ht4 : ExecWithin (B := .standard) w (ram[ mwI ← mwI + mwOne ]) t3 t4 1 :=
        execBin (by simp [BinOp.eval, ht3I, ht3One]) (hfit.of_le (by omega))
      refine ⟨t4, (ht1.seq (ht2.seq (ht3_ex.seq ht4))).mono (by omega),
        ⟨by wram_simp [t4, ht3Sz], by wram_simp [t4, ht3N], by wram_simp [t4, ht3W],
          by wram_simp [t4, ht3C], by wram_simp [t4, ht3S], by wram_simp [t4, ht3One],
          fun t ht ↦ ?_, fun addr haddr ↦ ?_⟩, by wram_simp [t4]⟩
      · by_cases hti : t = idx
        · subst hti; simpa [t4] using ht3_at
        · simp only [t4, Data.set_mem]
          rw [ht3_fr _ (by omega)]
          exact hs.2.2.2.2.2.2.1 t (by omega)
      · simp only [t4, Data.set_mem]
        rw [ht3_fr _ (by omega)]
        exact hs.2.2.2.2.2.2.2 addr (by omega))
    (by wram_simp [s2, s1]; exact Nat.zero_le (a * n))
    ⟨by wram_simp [s2, s1, h0'], by wram_simp [s2, s1, h1'], by wram_simp [s2, s1, h2'],
      by wram_simp [s2, s1, h3'], by wram_simp [s2, s1, h4'], by wram_simp [s2],
      fun _ ht ↦ by wram_simp [s2, s1] at ht, fun _ _ ↦ rfl⟩
  refine ⟨y, (hs1.seq (hs2.seq hy_ex)).mono ?_, fun i j ↦ ?_, hyP.2.2.2.2.2.2.2⟩
  · have hi2 : s2.regs mwI = 0 := by wram_simp [s2, s1]
    rw [hi2, Nat.sub_zero]; omega
  · have hlt_ij : i.val * n + j.val < a * n := by
      have hmul : (i.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n i.isLt
      have hadd : i.val * n + n = (i.val + 1) * n := by ring
      have hj := j.isLt
      omega
    have hmem := hyP.2.2.2.2.2.2.1 (i.val * n + j.val) hlt_ij
    rw [Nat.add_assoc, hmem]
    simp only [enc, hlt_ij, dite_true]
    have hi_eq : (⟨(i.val * n + j.val) / n,
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n a]; exact hlt_ij)⟩ : Fin a) = i := by
      ext; dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div (by have := j.isLt; omega),
        Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hj_eq : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ (by have := j.isLt; omega)⟩ : Fin n) =
        j := by
      ext; dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [hi_eq, hj_eq]; rfl

end MergeWitness

/-! ### Isolation and halving column-mask builders (`isoMaskCode`, `halvingMaskCode`) -/

section ColumnMasks

private def imReg (k : Fin 10) : Fin 22 := ⟨12 + k.val, by omega⟩

private theorem imReg_eq_iff {i j : Fin 10} : imReg i = imReg j ↔ i = j := by
  constructor
  · intro h; ext; have := congrArg Fin.val h; simp only [imReg] at this; omega
  · rintro rfl; rfl

private def isoMaskPrep : Code .standard 22 :=
  let c0 : Fin 22 := 0; let c1 : Fin 22 := 1; let c2 : Fin 22 := 2; let c3 : Fin 22 := 3
  let rQ := imReg 1; let rR := imReg 2; let rAlpha := imReg 3; let rK := imReg 7
  ram[ c0 ← rQ; c1 ← rR; c2 ← rK; c3 ← rAlpha ]

private def isoMaskCont : Code .standard 22 :=
  let c4 : Fin 22 := 4; let c5 : Fin 22 := 5; let c6 : Fin 22 := 6
  let rY := imReg 4; let rBaseU := imReg 5; let rBaseO := imReg 6
  let rK := imReg 7; let rOne := imReg 8
  ram[
    c5 ← rBaseU + rK;
    c5 ← *c5;
    if c4 = rY then [ c6 ← c5 ] else [ c6 ← #0 ];
    c5 ← rBaseO + rK;
    *c5 ← c6;
    rK ← rK + rOne
  ]

private def isoMaskBody : Code .standard 22 :=
  .seq isoMaskPrep (.seq (polyEvalModCode.rename (Fin.castAdd 10)) isoMaskCont)

/-- Build column mask `fun k ↦ U k && isoSubset q r α y k.val` at `baseOut`
(`regs 12..18 = n, q, r, α, y, baseU, baseO`) in `n * (r * 11 + 21) + 4` instructions. -/
def isoMaskCode : Code .standard 22 :=
  let rN := imReg 0; let rK := imReg 7; let rOne := imReg 8
  ram[
    rK ← #0;
    rOne ← #1;
    while rK < rN do [ ⟪isoMaskBody⟫ ]
  ]

theorem isRandFree_isoMaskCode : isoMaskCode.IsRandFree := by
  simp only [isoMaskCode, isoMaskBody, isoMaskPrep, isoMaskCont,
    Code.IsRandFree, true_and, and_true]
  exact isRandFree_rename (Fin.castAdd 10) isRandFree_polyEvalModCode

theorem not_readsWidth_isoMaskCode : ¬ isoMaskCode.ReadsWidth := by
  have hne := not_readsWidth_rename (Fin.castAdd 10) not_readsWidth_polyEvalModCode
  simp [isoMaskCode, isoMaskBody, isoMaskPrep, isoMaskCont,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, hne]

theorem isoMaskCode_spec {n q r α y w : ℕ} (hq : 1 ≤ q) (hα : α < q)
    (U : Fin n → Bool) (baseU baseO : ℕ) (hd : DisjointRange baseO n baseU n)
    (hfit : Fits w (max (baseU + n) (baseO + n) + q * q + n + r + 4))
    {x : Data 22}
    (h12 : x.regs 12 = n) (h13 : x.regs 13 = q) (h14 : x.regs 14 = r)
    (h15 : x.regs 15 = α) (h16 : x.regs 16 = y)
    (h17 : x.regs 17 = baseU) (h18 : x.regs 18 = baseO)
    (hU : MaskAt U baseU x.mem) :
    ∃ z : Data 22,
      ExecWithin w isoMaskCode x z (n * (r * 11 + 21) + 4) ∧
      MaskAt (fun k ↦ U k && isoSubset q r α y k.val) baseO z.mem ∧
      ∀ addr, ¬ (baseO ≤ addr ∧ addr < baseO + n) → z.mem addr = x.mem addr := by
  let rN := imReg 0; let rQ := imReg 1; let rR := imReg 2; let rAlpha := imReg 3
  let rY := imReg 4; let rBaseU := imReg 5; let rBaseO := imReg 6
  let rK := imReg 7; let rOne := imReg 8
  have hN0 : x.regs rN = n := h12
  have hQ0 : x.regs rQ = q := h13
  have hR0 : x.regs rR = r := h14
  have hA0 : x.regs rAlpha = α := h15
  have hY0 : x.regs rY = y := h16
  have hU0 : x.regs rBaseU = baseU := h17
  have hO0 : x.regs rBaseO = baseO := h18
  let s1 := x.set rK 0
  let s2 := s1.set rOne 1
  have hs1 : ExecWithin (B := .standard) w (ram[ rK ← #0 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have hs2 : ExecWithin (B := .standard) w (ram[ rOne ← #1 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  let Inv : ℕ → Data 22 → Prop := fun k s ↦
    s.regs rN = n ∧ s.regs rQ = q ∧ s.regs rR = r ∧ s.regs rAlpha = α ∧ s.regs rY = y ∧
    s.regs rBaseU = baseU ∧ s.regs rBaseO = baseO ∧ s.regs rOne = 1 ∧
    (∀ t (ht : t < k) (ht' : t < n),
      s.mem (baseO + t) = if U ⟨t, ht'⟩ && isoSubset q r α y t then 1 else 0) ∧
    ∀ addr, ¬ (baseO ≤ addr ∧ addr < baseO + k) → s.mem addr = x.mem addr
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := n) (T := r * 11 + 19)
    (index := rK) (limit := rN) (body := isoMaskBody) (x := s2) Inv
    (fun s hs ↦ hs.1)
    (fun s hs hlt ↦ by
      set k := s.regs rK with hk_eq
      have hQ_s : s.regs (imReg 1) = q := hs.2.1
      have hR_s : s.regs (imReg 2) = r := hs.2.2.1
      have hAl_s : s.regs (imReg 3) = α := hs.2.2.2.1
      have hY_s : s.regs (imReg 4) = y := hs.2.2.2.2.1
      have hU_s : s.regs (imReg 5) = baseU := hs.2.2.2.2.2.1
      have hO_s : s.regs (imReg 6) = baseO := hs.2.2.2.2.2.2.1
      have hOne_s : s.regs (imReg 8) = 1 := hs.2.2.2.2.2.2.2.1
      have hK_s : s.regs (imReg 7) = k := hk_eq.symm
      let p1 := s.set 0 q
      let p2 := p1.set 1 r
      let p3 := p2.set 2 k
      let p4 := p3.set 3 α
      have hne_c : ∀ (j : Fin 22) (l : Fin 10), j.val < 12 → imReg l ≠ j := fun j l hj h ↦ by
        have := congrArg Fin.val h; simp only [imReg] at this; omega
      have hprep : ExecWithin w isoMaskPrep s p4 4 := by
        dsimp only [isoMaskPrep]
        have hp1 : ExecWithin (B := .standard) w (.op (.copy 0 (imReg 1))) s p1 1 := execCopy hQ_s
        have hp2 : ExecWithin (B := .standard) w (.op (.copy 1 (imReg 2))) p1 p2 1 :=
          execCopy (by
            simp only [p1, Data.set_regs, Function.update_of_ne (hne_c 0 2 (by decide)), hR_s])
        have hp3 : ExecWithin (B := .standard) w (.op (.copy 2 (imReg 7))) p2 p3 1 :=
          execCopy (by
            simp only [p2, p1, Data.set_regs, Function.update_of_ne (hne_c 1 7 (by decide)),
              Function.update_of_ne (hne_c 0 7 (by decide)), hK_s])
        have hp4 : ExecWithin (B := .standard) w (.op (.copy 3 (imReg 3))) p3 p4 1 :=
          execCopy (by
            simp only [p3, p2, p1, Data.set_regs, Function.update_of_ne (hne_c 2 3 (by decide)),
              Function.update_of_ne (hne_c 1 3 (by decide)),
              Function.update_of_ne (hne_c 0 3 (by decide)), hAl_s])
        exact (hp1.seq (hp2.seq (hp3.seq hp4))).mono (by omega)
      have hcallee := polyEvalModCode_spec (p := q) (r := r) (k := k) (α := α) hq hα
        (hfit.of_le (by omega)) (x := p4.comap (Fin.castAdd 10))
        (by simp [p4, p3, p2, p1]) (by simp [p4, p3, p2]) (by simp [p4, p3]) (by simp [p4])
      dsimp only [isoMaskBody]
      obtain ⟨t, ht_ex, ht_inv, ht_k⟩ := ExecWithin.call
        (R := fun t ↦ Inv (k + 1) t ∧ t.regs rK = k + 1) (tCont := 8)
        (Fin.castAdd_injective 12 10) hprep hcallee
        (fun b0 ⟨hb_ev, hb_mem⟩ hreg_frame ↦ by
          dsimp only [Data.comap] at hb_ev hb_mem
          have hcaller : ∀ l : Fin 10, b0.regs (imReg l) = s.regs (imReg l) := fun l ↦ by
            rw [hreg_frame (imReg l) (fun j heq ↦ by
              have := congrArg Fin.val heq; simp only [Fin.val_castAdd, imReg] at this; omega)]
            simp only [p4, p3, p2, p1, Data.set_regs,
              Function.update_of_ne (hne_c 3 l (by decide)),
              Function.update_of_ne (hne_c 2 l (by decide)),
              Function.update_of_ne (hne_c 1 l (by decide)),
              Function.update_of_ne (hne_c 0 l (by decide))]
          have hb_mem_s : b0.mem = s.mem := by rw [hb_mem]; simp [p4, p3, p2, p1]
          have hmemU : b0.mem (baseU + k) = if U ⟨k, hlt⟩ then 1 else 0 := by
            rw [hb_mem_s, hs.2.2.2.2.2.2.2.2.2]
            · exact hU ⟨k, hlt⟩
            · intro hbad
              exact hd.not_mem_of_mem ⟨hbad.1, by omega⟩ ⟨by omega, by omega⟩
          set uVal := if U ⟨k, hlt⟩ then 1 else 0
          set outVal := if U ⟨k, hlt⟩ && isoSubset q r α y k then 1 else 0
          have hmaxU : baseU + n ≤ max (baseU + n) (baseO + n) := le_max_left _ _
          have hmaxO : baseO + n ≤ max (baseU + n) (baseO + n) := le_max_right _ _
          let b1 := b0.set 5 (baseU + k)
          let b2 := b1.set 5 uVal
          let b3 := b2.set 6 outVal
          let b4 := b3.set 5 (baseO + k)
          let b5 := b4.write (baseO + k) outVal
          let t := b5.set rK (k + 1)
          have hb1 : ExecWithin (B := .standard) w (.op (.bin .add 5 (imReg 5) (imReg 7)))
              b0 b1 1 :=
            execBin (by simp [BinOp.eval, hcaller 5, hcaller 7, hU_s, hK_s])
              (hfit.of_le (by omega))
          have hb2 : ExecWithin (B := .standard) w (.op (.load 5 5)) b1 b2 1 :=
            execLoad (addr := baseU + k) (by simp [b1]) (by simpa [b1] using hmemU)
          have hb3 : ExecWithin (B := .standard) w
              (.branch (.eq 4 (imReg 4)) (.op (.copy 6 5)) (.op (.const 6 0))) b2 b3 3 := by
            have hr4 : b2.regs 4 = polyEvalMod q r k α := by
              have : (4 : Fin 22) ≠ 5 := by decide
              simp only [b2, b1, Data.set_regs, Function.update_of_ne this]; exact hb_ev
            have hrY' : b2.regs (imReg 4) = y := by
              simp only [b2, b1, Data.set_regs,
                Function.update_of_ne (hne_c 5 4 (by decide)), hcaller 4, hY_s]
            by_cases heq : polyEvalMod q r k α = y
            · have hiso : isoSubset q r α y k = true := (isoSubset_eq_true_iff q r α y k).mpr heq
              have hout : outVal = uVal := by simp [outVal, uVal, hiso]
              refine (ExecWithin.branch_pos (T := 1) (by simp [Cond.holds_eq, hr4, hrY', heq])
                ?_).mono (by omega)
              exact execCopy (by simp [b2, hout])
            · have hiso : isoSubset q r α y k = false :=
                Bool.eq_false_iff.mpr fun h ↦ heq ((isoSubset_eq_true_iff q r α y k).mp h)
              have hout : outVal = 0 := by simp [outVal, hiso]
              refine (ExecWithin.branch_neg (T := 1) (by simp [Cond.holds_eq, hr4, hrY', heq])
                ?_).mono (by omega)
              simpa [b3, hout] using execConst (r := 22) (d := 6) (v := 0) (x := b2)
                (hfit.of_le (by omega))
          have hb4 : ExecWithin (B := .standard) w (.op (.bin .add 5 (imReg 6) (imReg 7)))
              b3 b4 1 :=
            execBin (by
              have hO' : b3.regs (imReg 6) = baseO := by
                simp only [b3, b2, b1, Data.set_regs,
                  Function.update_of_ne (hne_c 6 6 (by decide)),
                  Function.update_of_ne (hne_c 5 6 (by decide)), hcaller 6, hO_s]
              have hK' : b3.regs (imReg 7) = k := by
                simp only [b3, b2, b1, Data.set_regs,
                  Function.update_of_ne (hne_c 6 7 (by decide)),
                  Function.update_of_ne (hne_c 5 7 (by decide)), hcaller 7, hK_s]
              simp [BinOp.eval, hO', hK']) (hfit.of_le (by omega))
          have hb5 : ExecWithin (B := .standard) w (.op (.store 5 6)) b4 b5 1 :=
            execStore (by simp [b4]) (by
              have : (6 : Fin 22) ≠ 5 := by decide
              simp only [b4, b3, Data.set_regs, Function.update_of_ne this, Function.update_self])
          have hb6 : ExecWithin (B := .standard) w (.op (.bin .add (imReg 7) (imReg 7) (imReg 8)))
              b5 t 1 :=
            execBin (by
              have hK' : b5.regs (imReg 7) = k := by
                simp only [b5, b4, b3, b2, b1, Data.write_regs, Data.set_regs,
                  Function.update_of_ne (hne_c 5 7 (by decide)),
                  Function.update_of_ne (hne_c 6 7 (by decide)), hcaller 7, hK_s]
              have hOne' : b5.regs (imReg 8) = 1 := by
                simp only [b5, b4, b3, b2, b1, Data.write_regs, Data.set_regs,
                  Function.update_of_ne (hne_c 5 8 (by decide)),
                  Function.update_of_ne (hne_c 6 8 (by decide)), hcaller 8, hOne_s]
              simp [BinOp.eval, hK', hOne']) (hfit.of_le (by omega))
          have ht_reg : ∀ l : Fin 10, l ≠ 7 → t.regs (imReg l) = s.regs (imReg l) := fun l hl ↦ by
            have hne7 : imReg l ≠ rK := fun h ↦ hl (imReg_eq_iff.mp h)
            simp only [t, b5, b4, b3, b2, b1, Data.set_regs, Data.write_regs,
              Function.update_of_ne hne7, Function.update_of_ne (hne_c 5 l (by decide)),
              Function.update_of_ne (hne_c 6 l (by decide)), hcaller l]
          refine ⟨t, (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq hb6))))).mono (by omega),
            ⟨(ht_reg 0 (by decide)).trans hs.1, (ht_reg 1 (by decide)).trans hs.2.1,
              (ht_reg 2 (by decide)).trans hs.2.2.1, (ht_reg 3 (by decide)).trans hs.2.2.2.1,
              (ht_reg 4 (by decide)).trans hs.2.2.2.2.1,
              (ht_reg 5 (by decide)).trans hs.2.2.2.2.2.1,
              (ht_reg 6 (by decide)).trans hs.2.2.2.2.2.2.1,
              (ht_reg 8 (by decide)).trans hs.2.2.2.2.2.2.2.1,
              fun u hu hu' ↦ ?_, fun addr haddr ↦ ?_⟩, by simp [t]⟩
          · by_cases huk : u = k
            · subst huk; simp [t, b5, outVal]
            · have hne : baseO + u ≠ baseO + k := by omega
              simp only [t, b5, b4, b3, b2, b1, Data.set_mem, Data.write_mem,
                Function.update_of_ne hne, hb_mem_s]
              exact hs.2.2.2.2.2.2.2.2.1 u (by omega) hu'
          · have hne : addr ≠ baseO + k := by omega
            simp only [t, b5, b4, b3, b2, b1, Data.set_mem, Data.write_mem,
              Function.update_of_ne hne, hb_mem_s]
            exact hs.2.2.2.2.2.2.2.2.2 addr (by omega))
      exact ⟨t, ht_ex.mono (by omega), ht_inv, ht_k⟩)
    (by simp [s2, s1, rK, rOne, imReg_eq_iff])
    ⟨by simp [s2, s1, rN, rK, rOne, imReg_eq_iff, hN0],
      by simp [s2, s1, rQ, rK, rOne, imReg_eq_iff, hQ0],
      by simp [s2, s1, rR, rK, rOne, imReg_eq_iff, hR0],
      by simp [s2, s1, rAlpha, rK, rOne, imReg_eq_iff, hA0],
      by simp [s2, s1, rY, rK, rOne, imReg_eq_iff, hY0],
      by simp [s2, s1, rBaseU, rK, rOne, imReg_eq_iff, hU0],
      by simp [s2, s1, rBaseO, rK, rOne, imReg_eq_iff, hO0],
      by simp [s2],
      fun _ ht _ ↦ by simp [s2, s1, rK, rOne, imReg_eq_iff] at ht,
      fun _ _ ↦ by simp [s2, s1]⟩
  refine ⟨z, (hs1.seq (hs2.seq hz_ex)).mono ?_,
    fun k ↦ hzP.2.2.2.2.2.2.2.2.1 k.val k.isLt k.isLt, hzP.2.2.2.2.2.2.2.2.2⟩
  have hk2 : s2.regs rK = 0 := by simp [s2, s1, rK, rOne, imReg_eq_iff]
  have h19 : r * 11 + 19 + 2 = r * 11 + 21 := by omega
  rw [hk2, Nat.sub_zero, h19]; omega

private def hmReg (k : Fin 10) : Fin 28 := ⟨18 + k.val, by omega⟩

private theorem hmReg_eq_iff {i j : Fin 10} : hmReg i = hmReg j ↔ i = j := by
  constructor
  · intro h; ext; have := congrArg Fin.val h; simp only [hmReg] at this; omega
  · rintro rfl; rfl

private def halvingMaskPrep : Code .standard 28 :=
  let c12 : Fin 28 := 12; let c13 : Fin 28 := 13; let c14 : Fin 28 := 14
  let c15 : Fin 28 := 15; let c16 : Fin 28 := 16; let c17 : Fin 28 := 17
  let rP := hmReg 1; let rK := hmReg 2; let rAlpha := hmReg 3
  let rA := hmReg 4; let rB := hmReg 5; let rIdx := hmReg 8
  ram[ c12 ← rP; c13 ← rK; c14 ← rIdx; c15 ← rAlpha; c16 ← rA; c17 ← rB ]

private def halvingMaskCont : Code .standard 28 :=
  let c7 : Fin 28 := 7; let c8 : Fin 28 := 8; let c9 : Fin 28 := 9
  let rBaseU := hmReg 6; let rBaseO := hmReg 7; let rIdx := hmReg 8; let rOne := hmReg 9
  ram[
    c8 ← rBaseU + rIdx;
    c9 ← *c8;
    c9 ← c9 * c7;
    c8 ← rBaseO + rIdx;
    *c8 ← c9;
    rIdx ← rIdx + rOne
  ]

private def halvingMaskBody : Code .standard 28 :=
  .seq halvingMaskPrep (.seq (halvingBitCode.rename (Fin.castAdd 10)) halvingMaskCont)

/-- Build column mask `fun k ↦ U k && halvingBit p K α a b k.val` at `baseO`
(`regs 18..25 = n, p, K, α, a, b, baseU, baseO`) in `n * (K * 11 + 33) + 4` instructions. -/
def halvingMaskCode : Code .standard 28 :=
  let rN := hmReg 0; let rIdx := hmReg 8; let rOne := hmReg 9
  ram[
    rIdx ← #0;
    rOne ← #1;
    while rIdx < rN do [ ⟪halvingMaskBody⟫ ]
  ]

theorem isRandFree_halvingMaskCode : halvingMaskCode.IsRandFree := by
  simp only [halvingMaskCode, halvingMaskBody, halvingMaskPrep, halvingMaskCont,
    Code.IsRandFree, true_and, and_true]
  exact isRandFree_rename (Fin.castAdd 10) isRandFree_halvingBitCode

theorem not_readsWidth_halvingMaskCode : ¬ halvingMaskCode.ReadsWidth := by
  have hne := not_readsWidth_rename (Fin.castAdd 10) not_readsWidth_halvingBitCode
  simp [halvingMaskCode, halvingMaskBody, halvingMaskPrep, halvingMaskCont,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, hne]

theorem halvingMaskCode_spec {n p K α a b w : ℕ} (hp : 1 ≤ p) (hα : α < p) (ha : a < p)
    (hb : b < p) (U : Fin n → Bool) (baseU baseO : ℕ) (hd : DisjointRange baseO n baseU n)
    (hfit : Fits w (max (baseU + n) (baseO + n) + p * p + n + K + 4))
    {x : Data 28}
    (h18 : x.regs 18 = n) (h19 : x.regs 19 = p) (h20 : x.regs 20 = K)
    (h21 : x.regs 21 = α) (h22 : x.regs 22 = a) (h23 : x.regs 23 = b)
    (h24 : x.regs 24 = baseU) (h25 : x.regs 25 = baseO)
    (hU : MaskAt U baseU x.mem) :
    ∃ z : Data 28,
      ExecWithin w halvingMaskCode x z (n * (K * 11 + 33) + 4) ∧
      MaskAt (fun k ↦ U k && halvingBit p K α a b k.val) baseO z.mem ∧
      ∀ addr, ¬ (baseO ≤ addr ∧ addr < baseO + n) → z.mem addr = x.mem addr := by
  let rN := hmReg 0; let rP := hmReg 1; let rK := hmReg 2; let rAlpha := hmReg 3
  let rA := hmReg 4; let rB := hmReg 5; let rBaseU := hmReg 6; let rBaseO := hmReg 7
  let rIdx := hmReg 8; let rOne := hmReg 9
  have hN0 : x.regs rN = n := h18
  have hP0 : x.regs rP = p := h19
  have hK0 : x.regs rK = K := h20
  have hAl0 : x.regs rAlpha = α := h21
  have hA0 : x.regs rA = a := h22
  have hB0 : x.regs rB = b := h23
  have hU0 : x.regs rBaseU = baseU := h24
  have hO0 : x.regs rBaseO = baseO := h25
  let s1 := x.set rIdx 0
  let s2 := s1.set rOne 1
  have hs1 : ExecWithin (B := .standard) w (ram[ rIdx ← #0 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have hs2 : ExecWithin (B := .standard) w (ram[ rOne ← #1 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  let Inv : ℕ → Data 28 → Prop := fun k s ↦
    s.regs rN = n ∧ s.regs rP = p ∧ s.regs rK = K ∧ s.regs rAlpha = α ∧
    s.regs rA = a ∧ s.regs rB = b ∧ s.regs rBaseU = baseU ∧ s.regs rBaseO = baseO ∧
    s.regs rOne = 1 ∧
    (∀ t (ht : t < k) (ht' : t < n),
      s.mem (baseO + t) = if U ⟨t, ht'⟩ && halvingBit p K α a b t then 1 else 0) ∧
    ∀ addr, ¬ (baseO ≤ addr ∧ addr < baseO + k) → s.mem addr = x.mem addr
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := n) (T := K * 11 + 31)
    (index := rIdx) (limit := rN) (body := halvingMaskBody) (x := s2) Inv
    (fun s hs ↦ hs.1)
    (fun s hs hlt ↦ by
      set k := s.regs rIdx with hk_eq
      have hP_s : s.regs (hmReg 1) = p := hs.2.1
      have hK_s : s.regs (hmReg 2) = K := hs.2.2.1
      have hAl_s : s.regs (hmReg 3) = α := hs.2.2.2.1
      have hA_s : s.regs (hmReg 4) = a := hs.2.2.2.2.1
      have hB_s : s.regs (hmReg 5) = b := hs.2.2.2.2.2.1
      have hU_s : s.regs (hmReg 6) = baseU := hs.2.2.2.2.2.2.1
      have hO_s : s.regs (hmReg 7) = baseO := hs.2.2.2.2.2.2.2.1
      have hOne_s : s.regs (hmReg 9) = 1 := hs.2.2.2.2.2.2.2.2.1
      have hIdx_s : s.regs (hmReg 8) = k := hk_eq.symm
      let p1 := s.set 12 p
      let p2 := p1.set 13 K
      let p3 := p2.set 14 k
      let p4 := p3.set 15 α
      let p5 := p4.set 16 a
      let p6 := p5.set 17 b
      have hne_c : ∀ (j : Fin 28) (l : Fin 10), j.val < 18 → hmReg l ≠ j := fun j l hj h ↦ by
        have := congrArg Fin.val h; simp only [hmReg] at this; omega
      have hprep : ExecWithin w halvingMaskPrep s p6 6 := by
        dsimp only [halvingMaskPrep]
        have hp1 : ExecWithin (B := .standard) w (.op (.copy 12 (hmReg 1))) s p1 1 := execCopy hP_s
        have hp2 : ExecWithin (B := .standard) w (.op (.copy 13 (hmReg 2))) p1 p2 1 :=
          execCopy (by
            simp only [p1, Data.set_regs, Function.update_of_ne (hne_c 12 2 (by decide)), hK_s])
        have hp3 : ExecWithin (B := .standard) w (.op (.copy 14 (hmReg 8))) p2 p3 1 :=
          execCopy (by
            simp only [p2, p1, Data.set_regs, Function.update_of_ne (hne_c 13 8 (by decide)),
              Function.update_of_ne (hne_c 12 8 (by decide)), hIdx_s])
        have hp4 : ExecWithin (B := .standard) w (.op (.copy 15 (hmReg 3))) p3 p4 1 :=
          execCopy (by
            simp only [p3, p2, p1, Data.set_regs, Function.update_of_ne (hne_c 14 3 (by decide)),
              Function.update_of_ne (hne_c 13 3 (by decide)),
              Function.update_of_ne (hne_c 12 3 (by decide)), hAl_s])
        have hp5 : ExecWithin (B := .standard) w (.op (.copy 16 (hmReg 4))) p4 p5 1 :=
          execCopy (by
            simp only [p4, p3, p2, p1, Data.set_regs,
              Function.update_of_ne (hne_c 15 4 (by decide)),
              Function.update_of_ne (hne_c 14 4 (by decide)),
              Function.update_of_ne (hne_c 13 4 (by decide)),
              Function.update_of_ne (hne_c 12 4 (by decide)), hA_s])
        have hp6 : ExecWithin (B := .standard) w (.op (.copy 17 (hmReg 5))) p5 p6 1 :=
          execCopy (by
            simp only [p5, p4, p3, p2, p1, Data.set_regs,
              Function.update_of_ne (hne_c 16 5 (by decide)),
              Function.update_of_ne (hne_c 15 5 (by decide)),
              Function.update_of_ne (hne_c 14 5 (by decide)),
              Function.update_of_ne (hne_c 13 5 (by decide)),
              Function.update_of_ne (hne_c 12 5 (by decide)), hB_s])
        exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq hp6))))).mono (by omega)
      have hcallee := halvingBitCode_spec (p := p) (r := K) (k := k) (α := α) (a := a) (b := b)
        hp hα ha hb (hfit.of_le (by omega)) (x := p6.comap (Fin.castAdd 10))
        (by simp [p6, p5, p4, p3, p2, p1]) (by simp [p6, p5, p4, p3, p2])
        (by simp [p6, p5, p4, p3]) (by simp [p6, p5, p4]) (by simp [p6, p5]) (by simp [p6])
      dsimp only [halvingMaskBody]
      obtain ⟨t, ht_ex, ht_inv, ht_k⟩ := ExecWithin.call
        (R := fun t ↦ Inv (k + 1) t ∧ t.regs rIdx = k + 1) (tCont := 6)
        (Fin.castAdd_injective 18 10) hprep hcallee
        (fun b0 ⟨hb_bit, _, hb_mem⟩ hreg_frame ↦ by
          dsimp only [Data.comap] at hb_bit hb_mem
          have hcaller : ∀ l : Fin 10, b0.regs (hmReg l) = s.regs (hmReg l) := fun l ↦ by
            rw [hreg_frame (hmReg l) (fun j heq ↦ by
              have := congrArg Fin.val heq; simp only [Fin.val_castAdd, hmReg] at this; omega)]
            simp only [p6, p5, p4, p3, p2, p1, Data.set_regs,
              Function.update_of_ne (hne_c 17 l (by decide)),
              Function.update_of_ne (hne_c 16 l (by decide)),
              Function.update_of_ne (hne_c 15 l (by decide)),
              Function.update_of_ne (hne_c 14 l (by decide)),
              Function.update_of_ne (hne_c 13 l (by decide)),
              Function.update_of_ne (hne_c 12 l (by decide))]
          have hb_mem_s : b0.mem = s.mem := by rw [hb_mem]; simp [p6, p5, p4, p3, p2, p1]
          have hmemU : b0.mem (baseU + k) = if U ⟨k, hlt⟩ then 1 else 0 := by
            rw [hb_mem_s, hs.2.2.2.2.2.2.2.2.2.2]
            · exact hU ⟨k, hlt⟩
            · intro hbad
              exact hd.not_mem_of_mem ⟨hbad.1, by omega⟩ ⟨by omega, by omega⟩
          set uVal := if U ⟨k, hlt⟩ then 1 else 0
          set bitVal := if halvingBit p K α a b k then 1 else 0
          have hmul_eq : uVal * bitVal = if U ⟨k, hlt⟩ && halvingBit p K α a b k then 1 else 0 := by
            dsimp only [uVal, bitVal]; cases U ⟨k, hlt⟩ <;> cases halvingBit p K α a b k <;> rfl
          have hmul_le : uVal * bitVal ≤ 1 := by rw [hmul_eq]; split_ifs <;> omega
          have hmaxU : baseU + n ≤ max (baseU + n) (baseO + n) := le_max_left _ _
          have hmaxO : baseO + n ≤ max (baseU + n) (baseO + n) := le_max_right _ _
          let b1 := b0.set 8 (baseU + k)
          let b2 := b1.set 9 uVal
          let b3 := b2.set 9 (uVal * bitVal)
          let b4 := b3.set 8 (baseO + k)
          let b5 := b4.write (baseO + k) (uVal * bitVal)
          let t := b5.set rIdx (k + 1)
          have hb1 : ExecWithin (B := .standard) w (.op (.bin .add 8 (hmReg 6) (hmReg 8)))
              b0 b1 1 :=
            execBin (by simp [BinOp.eval, hcaller 6, hcaller 8, hU_s, hIdx_s])
              (hfit.of_le (by omega))
          have hb2 : ExecWithin (B := .standard) w (.op (.load 9 8)) b1 b2 1 :=
            execLoad (addr := baseU + k) (by simp [b1]) (by simpa [b1] using hmemU)
          have hb3 : ExecWithin (B := .standard) w (.op (.bin .mul 9 9 7)) b2 b3 1 :=
            execBin (by
              have h7' : b2.regs 7 = bitVal := by
                have h97 : (7 : Fin 28) ≠ 9 := by decide
                have h87 : (7 : Fin 28) ≠ 8 := by decide
                simp only [b2, b1, Data.set_regs, Function.update_of_ne h97,
                  Function.update_of_ne h87]
                exact hb_bit
              simp [BinOp.eval, b2, h7']) (hfit.of_le (by omega))
          have hb4 : ExecWithin (B := .standard) w (.op (.bin .add 8 (hmReg 7) (hmReg 8)))
              b3 b4 1 :=
            execBin (by
              have hO' : b3.regs (hmReg 7) = baseO := by
                simp only [b3, b2, b1, Data.set_regs,
                  Function.update_of_ne (hne_c 9 7 (by decide)),
                  Function.update_of_ne (hne_c 8 7 (by decide)), hcaller 7, hO_s]
              have hI' : b3.regs (hmReg 8) = k := by
                simp only [b3, b2, b1, Data.set_regs,
                  Function.update_of_ne (hne_c 9 8 (by decide)),
                  Function.update_of_ne (hne_c 8 8 (by decide)), hcaller 8, hIdx_s]
              simp [BinOp.eval, hO', hI']) (hfit.of_le (by omega))
          have hb5 : ExecWithin (B := .standard) w (.op (.store 8 9)) b4 b5 1 :=
            execStore (by simp [b4]) (by
              have : (9 : Fin 28) ≠ 8 := by decide
              simp only [b4, b3, Data.set_regs, Function.update_of_ne this, Function.update_self])
          have hb6 : ExecWithin (B := .standard) w (.op (.bin .add (hmReg 8) (hmReg 8) (hmReg 9)))
              b5 t 1 :=
            execBin (by
              have hI' : b5.regs (hmReg 8) = k := by
                simp only [b5, b4, b3, b2, b1, Data.write_regs, Data.set_regs,
                  Function.update_of_ne (hne_c 8 8 (by decide)),
                  Function.update_of_ne (hne_c 9 8 (by decide)), hcaller 8, hIdx_s]
              have hOne' : b5.regs (hmReg 9) = 1 := by
                simp only [b5, b4, b3, b2, b1, Data.write_regs, Data.set_regs,
                  Function.update_of_ne (hne_c 8 9 (by decide)),
                  Function.update_of_ne (hne_c 9 9 (by decide)), hcaller 9, hOne_s]
              simp [BinOp.eval, hI', hOne']) (hfit.of_le (by omega))
          have ht_reg : ∀ l : Fin 10, l ≠ 8 → t.regs (hmReg l) = s.regs (hmReg l) := fun l hl ↦ by
            have hne8 : hmReg l ≠ rIdx := fun h ↦ hl (hmReg_eq_iff.mp h)
            simp only [t, b5, b4, b3, b2, b1, Data.set_regs, Data.write_regs,
              Function.update_of_ne hne8, Function.update_of_ne (hne_c 8 l (by decide)),
              Function.update_of_ne (hne_c 9 l (by decide)), hcaller l]
          refine ⟨t, (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq hb6))))).mono (by omega),
            ⟨(ht_reg 0 (by decide)).trans hs.1, (ht_reg 1 (by decide)).trans hs.2.1,
              (ht_reg 2 (by decide)).trans hs.2.2.1, (ht_reg 3 (by decide)).trans hs.2.2.2.1,
              (ht_reg 4 (by decide)).trans hs.2.2.2.2.1,
              (ht_reg 5 (by decide)).trans hs.2.2.2.2.2.1,
              (ht_reg 6 (by decide)).trans hs.2.2.2.2.2.2.1,
              (ht_reg 7 (by decide)).trans hs.2.2.2.2.2.2.2.1,
              (ht_reg 9 (by decide)).trans hs.2.2.2.2.2.2.2.2.1,
              fun u hu hu' ↦ ?_, fun addr haddr ↦ ?_⟩, by simp [t]⟩
          · by_cases huk : u = k
            · subst huk; simp [t, b5, hmul_eq]
            · have hne : baseO + u ≠ baseO + k := by omega
              simp only [t, b5, b4, b3, b2, b1, Data.set_mem, Data.write_mem,
                Function.update_of_ne hne, hb_mem_s]
              exact hs.2.2.2.2.2.2.2.2.2.1 u (by omega) hu'
          · have hne : addr ≠ baseO + k := by omega
            simp only [t, b5, b4, b3, b2, b1, Data.set_mem, Data.write_mem,
              Function.update_of_ne hne, hb_mem_s]
            exact hs.2.2.2.2.2.2.2.2.2.2 addr (by omega))
      exact ⟨t, ht_ex.mono (by omega), ht_inv, ht_k⟩)
    (by simp [s2, s1, rIdx, rOne, hmReg_eq_iff])
    ⟨by simp [s2, s1, rN, rIdx, rOne, hmReg_eq_iff, hN0],
      by simp [s2, s1, rP, rIdx, rOne, hmReg_eq_iff, hP0],
      by simp [s2, s1, rK, rIdx, rOne, hmReg_eq_iff, hK0],
      by simp [s2, s1, rAlpha, rIdx, rOne, hmReg_eq_iff, hAl0],
      by simp [s2, s1, rA, rIdx, rOne, hmReg_eq_iff, hA0],
      by simp [s2, s1, rB, rIdx, rOne, hmReg_eq_iff, hB0],
      by simp [s2, s1, rBaseU, rIdx, rOne, hmReg_eq_iff, hU0],
      by simp [s2, s1, rBaseO, rIdx, rOne, hmReg_eq_iff, hO0],
      by simp [s2],
      fun _ ht _ ↦ by simp [s2, s1, rIdx, rOne, hmReg_eq_iff] at ht,
      fun _ _ ↦ by simp [s2, s1]⟩
  refine ⟨z, (hs1.seq (hs2.seq hz_ex)).mono ?_,
    fun k ↦ hzP.2.2.2.2.2.2.2.2.2.1 k.val k.isLt k.isLt, hzP.2.2.2.2.2.2.2.2.2.2⟩
  have hk2 : s2.regs rIdx = 0 := by simp [s2, s1, rIdx, rOne, hmReg_eq_iff]
  have h31 : K * 11 + 31 + 2 = K * 11 + 33 := by omega
  rw [hk2, Nat.sub_zero, h31]; omega

end ColumnMasks

end Papers.arxiv_2606_25612
