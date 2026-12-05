module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.GeneratorsPSBSGS
public import Papers.arxiv_2606_23162.HandleOracle
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed-Radix Table Builder and Subgroup-Chain Invariant for Sublinear Generators

Provides the shared mixed-radix table builder and subgroup-chain infrastructure for
`GeneratorsPSSplitBox.lean` and `GeneratorsPS.lean`:

1. `mixedRadixDigit`, `mixedRadixProd`, and `mixedRadixEncode`: mixed-radix arithmetic and
   coordinate bijection for products `∏_{j < m} gen j ^ d_j`.
2. `buildRadixTableProg`: incremental handle-oracle RAM builder computing all `L = ∏_{j < m} rad j`
   mixed-radix handles in `L - 1` multiplication queries and `O(m + L)` RAM steps, with both a
   group-correctness specification (`buildRadixTableProg_spec`) and a magma-independent universal
   cost bound (`buildRadixTableProg_bounds`).
3. `GenPSInv`: handle-oracle subgroup-chain invariant maintained across generator discovery.
4. `genPS_extend`: algebraic extension of an injective monomial presentation by a new generator
   `x ∉ H` of relative order `k = orderOf (QuotientGroup.mk x)`.
5. `packLFlatToLProg`: pure-RAM repacking of `arrLFlat` (stride `bitsB2`) into `arrL` (stride `t`)
   to establish `RAMHasKL K L`.

## Main definitions

* `mixedRadixDigit`, `mixedRadixProd`, `mixedRadixEncode`.
* `buildRadixTableProg`, `GenPSInv`, `packLFlatToLProg`.

## Main results

* `mixedRadixDigit_lt`, `mixedRadixDigit_add_mul`, `mixedRadixDigit_top`, `mixedRadixProd_succ`,
  `mixedRadixEncode_lt`, `mixedRadixDigit_encode`.
* `buildRadixTableProg_isDetFS`, `buildRadixTableProg_bounds`, `buildRadixTableProg_spec`.
* `genPS_extend`, `packLFlatToLProg_isPure`, `packLFlatToLProg_spec`.
-/

public section

namespace Papers.arxiv_2606_23162

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

/-! ### Mixed-Radix Arithmetic -/

/-- The `j`-th mixed-radix digit of `code` with respect to radices `rad : ℕ → ℕ`. -/
@[expose]
def mixedRadixDigit (rad : ℕ → ℕ) (code j : ℕ) : ℕ :=
  (code / ∏ i ∈ Finset.range j, rad i) % rad j

/-- Formula for `mixedRadixDigit`. -/
theorem mixedRadixDigit_eq (rad : ℕ → ℕ) (code j : ℕ) :
    mixedRadixDigit rad code j = (code / ∏ i ∈ Finset.range j, rad i) % rad j := rfl

/-- The group element `∏_{j < m} gen j ^ (mixedRadixDigit rad code j)`. -/
@[expose]
def mixedRadixProd {G : Type} [CommGroup G] (rad : ℕ → ℕ) (gen : ℕ → G) (m code : ℕ) : G :=
  ∏ j ∈ Finset.range m, gen j ^ mixedRadixDigit rad code j

/-- Formula for `mixedRadixProd`. -/
theorem mixedRadixProd_eq {G : Type} [CommGroup G] (rad : ℕ → ℕ) (gen : ℕ → G) (m code : ℕ) :
    mixedRadixProd rad gen m code = ∏ j ∈ Finset.range m, gen j ^ mixedRadixDigit rad code j := rfl

/-- Encode a digit vector `d : ℕ → ℕ` in mixed-radix base `rad` over coordinates `0..m-1`. -/
@[expose]
def mixedRadixEncode (rad d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => d k * (∏ i ∈ Finset.range k, rad i) + mixedRadixEncode rad d k

/-- Zero-coordinate mixed-radix encoding is `0`. -/
theorem mixedRadixEncode_zero (rad d : ℕ → ℕ) : mixedRadixEncode rad d 0 = 0 := rfl

/-- Recursive step of `mixedRadixEncode`. -/
theorem mixedRadixEncode_succ (rad d : ℕ → ℕ) (k : ℕ) :
    mixedRadixEncode rad d (k + 1) =
      d k * (∏ i ∈ Finset.range k, rad i) + mixedRadixEncode rad d k := rfl

/-- Each mixed-radix digit lies strictly below its radix whenever the radix is positive. -/
theorem mixedRadixDigit_lt {rad : ℕ → ℕ} {code j : ℕ} (hr : 0 < rad j) :
    mixedRadixDigit rad code j < rad j :=
  Nat.mod_lt _ hr

/-- Adding a multiple of `∏_{i < k} rad i` leaves all lower mixed-radix digits `j < k` unchanged. -/
theorem mixedRadixDigit_add_mul {rad : ℕ → ℕ} {k j q r : ℕ} (hjk : j < k)
    (hrad : ∀ i < k, 0 < rad i) :
    mixedRadixDigit rad (q * (∏ i ∈ Finset.range k, rad i) + r) j = mixedRadixDigit rad r j := by
  unfold mixedRadixDigit
  set Pj := ∏ i ∈ Finset.range j, rad i
  set Pk := ∏ i ∈ Finset.range k, rad i
  have hPj_pos : 0 < Pj :=
    Finset.prod_pos fun i hi => hrad i (lt_trans (Finset.mem_range.mp hi) hjk)
  have hmul_split : ∃ Q : ℕ, Pk = Q * (Pj * rad j) := by
    have hsub : Finset.range (j + 1) ⊆ Finset.range k := Finset.range_mono (by omega)
    refine ⟨∏ i ∈ Finset.range k \ Finset.range (j + 1), rad i, ?_⟩
    rw [show Pj * rad j = ∏ i ∈ Finset.range (j + 1), rad i from (Finset.prod_range_succ _ j).symm]
    exact (Finset.prod_sdiff hsub).symm
  obtain ⟨Q, hQ⟩ := hmul_split
  have hrew : q * Pk + r = r + (q * Q * rad j) * Pj := by rw [hQ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hPj_pos]
  have hrew2 : r / Pj + q * Q * rad j = r / Pj + rad j * (q * Q) := by ring
  rw [hrew2, Nat.add_mul_mod_self_left]

/-- Top mixed-radix digit of `q * (∏_{i < k} rad i) + r` when `r < ∏_{i < k} rad i` and
`q < rad k`. -/
theorem mixedRadixDigit_top {rad : ℕ → ℕ} {k q r : ℕ}
    (hr : r < ∏ i ∈ Finset.range k, rad i) (hq : q < rad k) :
    mixedRadixDigit rad (q * (∏ i ∈ Finset.range k, rad i) + r) k = q := by
  unfold mixedRadixDigit
  set Pk := ∏ i ∈ Finset.range k, rad i
  have hPk_pos : 0 < Pk := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPk_pos, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.mod_eq_of_lt hq]

/-- Empty mixed-radix product is `1`. -/
theorem mixedRadixProd_zero {G : Type} [CommGroup G] (rad : ℕ → ℕ) (gen : ℕ → G) (code : ℕ) :
    mixedRadixProd rad gen 0 code = 1 := by
  simp [mixedRadixProd]

/-- Recursive factorization of `mixedRadixProd` at `k + 1`. -/
theorem mixedRadixProd_succ {G : Type} [CommGroup G] {rad : ℕ → ℕ} {gen : ℕ → G} {k q r : ℕ}
    (hrad : ∀ i < k, 0 < rad i) (hr : r < ∏ i ∈ Finset.range k, rad i) (hq : q < rad k) :
    mixedRadixProd rad gen (k + 1) (q * (∏ i ∈ Finset.range k, rad i) + r) =
      mixedRadixProd rad gen k r * gen k ^ q := by
  unfold mixedRadixProd
  rw [Finset.prod_range_succ, mixedRadixDigit_top hr hq]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [mixedRadixDigit_add_mul (Finset.mem_range.mp hj) hrad]

/-- `mixedRadixEncode` stays strictly below `∏_{i < m} rad i` whenever `d i < rad i`. -/
theorem mixedRadixEncode_lt {rad d : ℕ → ℕ} {m : ℕ} (hd : ∀ i < m, d i < rad i) :
    mixedRadixEncode rad d m < ∏ i ∈ Finset.range m, rad i := by
  induction m with
  | zero => simp [mixedRadixEncode]
  | succ k ih =>
    rw [mixedRadixEncode, Finset.prod_range_succ]
    have hlt := ih fun i hi => hd i (by omega)
    have hdk : d k < rad k := hd k (by omega)
    set P := ∏ i ∈ Finset.range k, rad i
    have h1 : (d k + 1) * P ≤ rad k * P := Nat.mul_le_mul_right P hdk
    have h2 : rad k * P = P * rad k := Nat.mul_comm _ _
    have h3 : (d k + 1) * P = d k * P + P := by ring
    omega

/-- Decoding `mixedRadixEncode` recovers every original digit `d j` (`j < m`). -/
theorem mixedRadixDigit_encode {rad d : ℕ → ℕ} {m j : ℕ} (hd : ∀ i < m, d i < rad i)
    (hj : j < m) : mixedRadixDigit rad (mixedRadixEncode rad d m) j = d j := by
  induction m with
  | zero => omega
  | succ k ih =>
    have hrad : ∀ i < k, 0 < rad i := fun i hi => lt_of_le_of_lt (Nat.zero_le _) (hd i (by omega))
    have hlt : mixedRadixEncode rad d k < ∏ i ∈ Finset.range k, rad i :=
      mixedRadixEncode_lt fun i hi => hd i (by omega)
    rw [mixedRadixEncode]
    by_cases hjk : j < k
    · rw [mixedRadixDigit_add_mul hjk hrad]
      exact ih (fun i hi => hd i (by omega)) hjk
    · have hjeq : j = k := by omega
      subst hjeq
      exact mixedRadixDigit_top hlt (hd j (by omega))

/-! ### Incremental Handle-Oracle Mixed-Radix Table Builder (`buildRadixTableProg`) -/

private def radixInnerStep (arrOutK arrOutV : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regT2_9 (.add (.mul (.reg regT2_5) (.reg regT2_4)) (.reg regT2_7)),
      .assign regT2_10 (.add (.reg regT2_9) (.reg regT2_4)),
      .oracleMul regT2_9 (.load arrOutK (.reg regT2_9)) (.reg regT2_3),
      .store arrOutK (.reg regT2_10) (.reg regT2_9),
      .store arrOutV (.reg regT2_10) (.reg regT2_10) ]

private def radixOuterBody (arrOutK arrOutV regLen : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regT2_2 (.load arrRad (.reg regT2_0)),
      .assign regT2_3 (.load arrRadGen (.reg regT2_0)),
      .assign regT2_4 (.reg regLen),
      forUpProg regT2_5 regT2_6 (.sub (.reg regT2_2) (.const 1))
        (forUpProg regT2_7 regT2_8 (.reg regT2_4) (radixInnerStep arrOutK arrOutV)),
      .assign regLen (.mul (.reg regT2_4) (.reg regT2_2)) ]

/-- Incremental mixed-radix table builder: given `m = s.regs regM`, positive `arrRad[0..m-1]`,
generator handles `arrRadGen[0..m-1]`, and identity handle `regId`, fills `arrOutK[0..L-1]` and
`arrOutV[0..L-1]` with all `L = ∏_{j < m} arrRad[j]` mixed-radix products and their codes, setting
`regLen := L` in `L - 1` multiplication queries and `O(m + L)` RAM steps. Uses `regT2_0..regT2_10`.
-/
def buildRadixTableProg (arrOutK arrOutV regM regLen : ℕ) : RAMStmt :=
  ramSeq
    [ .store arrOutK (.const 0) (.reg regId),
      .store arrOutV (.const 0) (.const 0),
      .assign regLen (.const 1),
      forUpProg regT2_0 regT2_1 (.reg regM) (radixOuterBody arrOutK arrOutV regLen) ]

/-- `buildRadixTableProg` is `.oracleMul`-only (`IsDetFS`). -/
theorem buildRadixTableProg_isDetFS (arrOutK arrOutV regM regLen : ℕ) :
    (buildRadixTableProg arrOutK arrOutV regM regLen).IsDetFS :=
  ⟨trivial, trivial, trivial,
   forUpProg_isDetFS
     ⟨trivial, trivial, trivial,
      forUpProg_isDetFS (forUpProg_isDetFS ⟨trivial, trivial, trivial, trivial, trivial⟩),
      trivial⟩⟩

private theorem radixBlockLoop_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (arrOutK arrOutV : ℕ)
    (s : RAMState) (ω : O.Ω) (hcur : 1 ≤ s.regs regT2_4) :
    let prog := forUpProg regT2_5 regT2_6 (.sub (.reg regT2_2) (.const 1))
      (forUpProg regT2_7 regT2_8 (.reg regT2_4) (radixInnerStep arrOutK arrOutV))
    let res := prog.execDetH O s ω
    let rj := s.regs regT2_2
    let curLen := s.regs regT2_4
    (∀ a, a ≠ arrOutK → a ≠ arrOutV → res.1.arrs a = s.arrs a) ∧
    (∀ r, (r < 125 ∨ r = regT2_0 ∨ r = regT2_1 ∨ r = regT2_2 ∨ r = regT2_3 ∨ r = regT2_4 ∨
      r = regT2_11 ∨ r = regT2_12) → res.1.regs r = s.regs r) ∧
    res.2.2.1 ≤ 42 * ((rj - 1) * curLen) + 12 ∧
    res.2.2.2 ≤ (rj - 1) * curLen := by
  set rj := s.regs regT2_2
  set curLen := s.regs regT2_4
  let inLoop := forUpProg regT2_7 regT2_8 (.reg regT2_4) (radixInnerStep arrOutK arrOutV)
  have hIn : ∀ (u : RAMState) (ωu : O.Ω), u.regs regT2_4 = curLen →
      let r := inLoop.execDetH O u ωu
      (∀ a, a ≠ arrOutK → a ≠ arrOutV → r.1.arrs a = u.arrs a) ∧
      (∀ r', (r' < 125 ∨ r' = regT2_0 ∨ r' = regT2_1 ∨ r' = regT2_2 ∨ r' = regT2_3 ∨
        r' = regT2_4 ∨ r' = regT2_5 ∨ r' = regT2_6 ∨ r' = regT2_11 ∨ r' = regT2_12) →
        r.1.regs r' = u.regs r') ∧
      r.2.2.1 ≤ 27 * curLen + 8 ∧ r.2.2.2 ≤ curLen := by
    intro u ωu hu4
    let InvI (_ : ℕ) (st : RAMState) (_ : O.Ω) : Prop :=
      (∀ a, a ≠ arrOutK → a ≠ arrOutV → st.arrs a = u.arrs a) ∧
      (∀ r', (r' < 125 ∨ r' = regT2_0 ∨ r' = regT2_1 ∨ r' = regT2_2 ∨ r' = regT2_3 ∨
        r' = regT2_4 ∨ r' = regT2_5 ∨ r' = regT2_6 ∨ r' = regT2_11 ∨ r' = regT2_12) →
        st.regs r' = u.regs r')
    have hL := forUpProg_detH_spec O (by decide : regT2_7 ≠ regT2_8) (.reg regT2_4)
      (radixInnerStep arrOutK arrOutV) u ωu InvI 20 1
      ⟨fun _ _ _ => by simp, fun r' hr' => by
        have h1 : r' ≠ regT2_7 := by
          rcases hr' with h | h | h | h | h | h | h | h | h | h <;>
            (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
              rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 := rfl; have : regT2_5 = 130 :=
                rfl; have : regT2_6 = 131 := rfl; have : regT2_7 = 132 :=
                  rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl; omega)
        have h2 : r' ≠ regT2_8 := by
          rcases hr' with h | h | h | h | h | h | h | h | h | h <;>
            (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
              rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 := rfl; have : regT2_5 = 130 :=
                rfl; have : regT2_6 = 131 := rfl; have : regT2_8 = 133 :=
                  rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl; omega)
        simp [RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2]⟩
      (fun k st ωs _ hI hL ⟨hA, hR⟩ => by
        simp only [radixInnerStep, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
          execDetH_assign, execDetH_oracleMul, execDetH_store, RAMExpr.eval_reg,
          RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul, RAMExpr.cost_reg,
          RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul]
        refine ⟨by simp [RAMState.setArr_regs, hI],
          by simp [RAMState.setArr_regs, hL],
          ⟨fun a ha1 ha2 => by
             ext i
             simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha2,
               RAMState.setArr_arrs_ne_arr _ ha1]
             exact congrFun (hA a ha1 ha2) i,
           fun r' hr' => by
             have h7 : r' ≠ regT2_7 := by
               rcases hr' with h | h | h | h | h | h | h | h | h | h <;>
                 (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
                   rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 :=
                     rfl; have : regT2_5 = 130 := rfl; have : regT2_6 = 131 :=
                       rfl; have : regT2_7 = 132 := rfl; have : regT2_11 = 136 :=
                         rfl; have : regT2_12 = 137 := rfl; omega)
             have h9 : r' ≠ regT2_9 := by
               rcases hr' with h | h | h | h | h | h | h | h | h | h <;>
                 (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
                   rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 :=
                     rfl; have : regT2_5 = 130 := rfl; have : regT2_6 = 131 :=
                       rfl; have : regT2_9 = 134 := rfl; have : regT2_11 = 136 :=
                         rfl; have : regT2_12 = 137 := rfl; omega)
             have h10 : r' ≠ regT2_10 := by
               rcases hr' with h | h | h | h | h | h | h | h | h | h <;>
                 (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
                   rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 :=
                     rfl; have : regT2_5 = 130 := rfl; have : regT2_6 = 131 :=
                       rfl; have : regT2_10 = 135 := rfl; have : regT2_11 = 136 :=
                         rfl; have : regT2_12 = 137 := rfl; omega)
             simp only [RAMState.setReg_regs_ne _ h7, RAMState.setArr_regs,
               RAMState.setReg_regs_ne _ h9, RAMState.setReg_regs_ne _ h10]
             exact hR r' hr'⟩,
          by omega, by omega⟩)
    have hev : RAMExpr.eval u (.reg regT2_4) = curLen := hu4
    rw [hev] at hL
    have hc : (inLoop.execDetH O u ωu).2.2.1 ≤ 1 + 6 + curLen * (20 + 7) := by
      simpa [inLoop] using hL.2.2.2.1
    have hq : (inLoop.execDetH O u ωu).2.2.2 ≤ curLen * 1 := by simpa [inLoop] using hL.2.2.2.2
    exact ⟨hL.2.2.1.1, hL.2.2.1.2, by omega, by omega⟩
  let InvQ (_ : ℕ) (st : RAMState) (_ : O.Ω) : Prop :=
    (∀ a, a ≠ arrOutK → a ≠ arrOutV → st.arrs a = s.arrs a) ∧
    (∀ r', (r' < 125 ∨ r' = regT2_0 ∨ r' = regT2_1 ∨ r' = regT2_2 ∨ r' = regT2_3 ∨
      r' = regT2_4 ∨ r' = regT2_11 ∨ r' = regT2_12) → st.regs r' = s.regs r')
  have hQ := forUpProg_detH_spec O (by decide : regT2_5 ≠ regT2_6)
    (.sub (.reg regT2_2) (.const 1)) inLoop s ω InvQ (27 * curLen + 8) curLen
    ⟨fun _ _ _ => by simp, fun r' hr' => by
      have h5 : r' ≠ regT2_5 := by
        rcases hr' with h | h | h | h | h | h | h | h <;>
          (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
            rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 := rfl; have : regT2_5 = 130 :=
              rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl; omega)
      have h6 : r' ≠ regT2_6 := by
        rcases hr' with h | h | h | h | h | h | h | h <;>
          (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
            rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 := rfl; have : regT2_6 = 131 :=
              rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl; omega)
      simp [RAMState.setReg_regs_ne _ h5, RAMState.setReg_regs_ne _ h6]⟩
    (fun q u ωu _ hI hL ⟨hA, hR⟩ => by
      have hu4 : u.regs regT2_4 = curLen :=
        hR regT2_4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hi := hIn u ωu hu4
      refine ⟨(hi.2.1 regT2_5 (by right; right; right; right; right; right; left; rfl)).trans hI,
        (hi.2.1 regT2_6 (by right; right; right; right; right; right; right; left; rfl)).trans hL,
        ⟨fun a ha1 ha2 => by
           simp only [RAMState.setReg_arrs]
           exact (hi.1 a ha1 ha2).trans (hA a ha1 ha2),
         fun r' hr' => by
           have h5 : r' ≠ regT2_5 := by
             rcases hr' with h | h | h | h | h | h | h | h <;>
               (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
                 rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 :=
                   rfl; have : regT2_5 = 130 := rfl; have : regT2_11 = 136 :=
                     rfl; have : regT2_12 = 137 := rfl; omega)
           rw [RAMState.setReg_regs_ne _ h5]
           have hr'' : r' < 125 ∨ r' = regT2_0 ∨ r' = regT2_1 ∨ r' = regT2_2 ∨ r' = regT2_3 ∨
               r' = regT2_4 ∨ r' = regT2_5 ∨ r' = regT2_6 ∨ r' = regT2_11 ∨ r' = regT2_12 := by
             rcases hr' with h | h | h | h | h | h | h | h <;> tauto
           exact (hi.2.1 r' hr'').trans (hR r' hr')⟩,
        hi.2.2.1, hi.2.2.2⟩)
  have hev : RAMExpr.eval s (.sub (.reg regT2_2) (.const 1)) = rj - 1 := rfl
  rw [hev] at hQ
  have hcost : ((forUpProg regT2_5 regT2_6 (.sub (.reg regT2_2) (.const 1))
      inLoop).execDetH O s ω).2.2.1 ≤ 3 + 6 + (rj - 1) * (27 * curLen + 8 + 7) := by
    simpa using hQ.2.2.2.1
  have hq : ((forUpProg regT2_5 regT2_6 (.sub (.reg regT2_2) (.const 1))
      inLoop).execDetH O s ω).2.2.2 ≤ (rj - 1) * curLen := hQ.2.2.2.2
  have hle : (rj - 1) * (27 * curLen + 8 + 7) ≤ 42 * ((rj - 1) * curLen) := by
    have h1 : 27 * curLen + 8 + 7 ≤ 42 * curLen := by omega
    calc (rj - 1) * (27 * curLen + 8 + 7) ≤ (rj - 1) * (42 * curLen) :=
          Nat.mul_le_mul_left _ h1
      _ = 42 * ((rj - 1) * curLen) := by ring
  dsimp only [inLoop] at hcost hq
  exact ⟨hQ.2.2.1.1, hQ.2.2.1.2, by omega, hq⟩

/-- Magma-independent universal query and step bounds for `buildRadixTableProg` (valid on every
`DetHandleOracle`, even for non-groups, whenever `arrRad[0..m-1]` are all positive). -/
theorem buildRadixTableProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    {arrOutK arrOutV regM regLen : ℕ}
    (hKR : arrOutK ≠ arrRad) (hVR : arrOutV ≠ arrRad)
    (hLen : regLen < 125) (hMLen : regM ≠ regLen)
    (s₀ : RAMState) (ω₀ : O.Ω)
    (hrad : ∀ j < s₀.regs regM, 1 ≤ s₀.arrs arrRad j) :
    let res := (buildRadixTableProg arrOutK arrOutV regM regLen).execDetH O s₀ ω₀
    let m := s₀.regs regM
    let totalLen := ∏ j ∈ Finset.range m, s₀.arrs arrRad j
    res.1.regs regLen = totalLen ∧
    (∀ a, a ≠ arrOutK → a ≠ arrOutV → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 125 ∨ r = regT2_11 ∨ r = regT2_12) → r ≠ regLen → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ 42 * totalLen + 35 * m + 25 ∧
    res.2.2.2 ≤ totalLen - 1 := by
  set m := s₀.regs regM
  set s1 := ((s₀.setArr arrOutK 0 (s₀.regs regId)).setArr arrOutV 0 0).setReg regLen 1
  have hs1M : s1.regs regM = m := by
    simp only [s1, RAMState.setReg_regs_ne _ hMLen, RAMState.setArr_regs, m]
  let body := radixOuterBody arrOutK arrOutV regLen
  let stepF : RAMState → O.Ω → RAMState × O.Ω × ℕ × ℕ :=
    fun st ω =>
      (RAMStmt.seq body (.assign regT2_0 (.add (.reg regT2_0) (.const 1)))).execDetH O st ω
  let Inv (j : ℕ) (u : RAMState) : Prop :=
    u.regs regLen = ∏ i ∈ Finset.range j, s₀.arrs arrRad i ∧
    (∀ a, a ≠ arrOutK → a ≠ arrOutV → u.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 125 ∨ r = regT2_11 ∨ r = regT2_12) → r ≠ regLen → u.regs r = s₀.regs r)
  have hloop : ∀ (rem j : ℕ) (u : RAMState) (ω : O.Ω), j + rem = m →
      u.regs regT2_0 = j → u.regs regT2_1 = m → Inv j u →
      let r := RAMStmt.execDetHLoop stepF (.lt (.reg regT2_0) (.reg regT2_1)) rem u ω
      Inv m r.1 ∧
      r.2.2.1 + 42 * (∏ i ∈ Finset.range j, s₀.arrs arrRad i) ≤
        1 + 42 * (∏ i ∈ Finset.range m, s₀.arrs arrRad i) + 35 * rem ∧
      r.2.2.2 + (∏ i ∈ Finset.range j, s₀.arrs arrRad i) ≤
        ∏ i ∈ Finset.range m, s₀.arrs arrRad i := by
    intro rem
    induction rem with
    | zero =>
      intro j u ω hsum _ _ hinv
      have hjm : j = m := by omega
      subst hjm
      exact ⟨hinv, by simp [execDetHLoop_zero], by simp [execDetHLoop_zero]⟩
    | succ rem ih =>
      intro j u ω hsum hI hL ⟨huLen, huArr, huReg⟩
      have hjm : j < m := by omega
      have hcond : (RAMExpr.lt (.reg regT2_0) (.reg regT2_1)).eval u ≠ 0 := by
        simp [hI, hL, hjm]
      set curLen := ∏ i ∈ Finset.range j, s₀.arrs arrRad i
      have hcur1 : 1 ≤ curLen := Finset.one_le_prod fun i hi =>
        hrad i (lt_trans (Finset.mem_range.mp hi) hjm)
      set rj := s₀.arrs arrRad j
      have hrj1 : 1 ≤ rj := hrad j hjm
      set uPre := ((u.setReg regT2_2 rj).setReg regT2_3 (u.arrs arrRadGen j)).setReg regT2_4 curLen
      have huR : u.arrs arrRad j = rj := congrFun (huArr arrRad hKR.symm hVR.symm) j
      have huPre2 : uPre.regs regT2_2 = rj := by
        simp [uPre]
      have huPre4 : uPre.regs regT2_4 = curLen := by simp [uPre]
      have hblk := radixBlockLoop_bounds O arrOutK arrOutV uPre ω (by rw [huPre4]; exact hcur1)
      let blkProg := forUpProg regT2_5 regT2_6 (.sub (.reg regT2_2) (.const 1))
        (forUpProg regT2_7 regT2_8 (.reg regT2_4) (radixInnerStep arrOutK arrOutV))
      dsimp only at hblk
      rcases hrb : blkProg.execDetH O uPre ω with ⟨uB, ωB, cB, qB⟩
      rw [show (forUpProg regT2_5 regT2_6 (.sub (.reg regT2_2) (.const 1))
        (forUpProg regT2_7 regT2_8 (.reg regT2_4) (radixInnerStep arrOutK arrOutV))).execDetH
        O uPre ω = (uB, ωB, cB, qB) from hrb] at hblk
      dsimp only at hblk
      rw [huPre2, huPre4] at hblk
      obtain ⟨hBArr, hBReg, hcB, hqB⟩ := hblk
      have huB2 : uB.regs regT2_2 = rj :=
        (hBReg regT2_2 (by right; right; right; left; rfl)).trans huPre2
      have huB4 : uB.regs regT2_4 = curLen :=
        (hBReg regT2_4 (by right; right; right; right; right; left; rfl)).trans huPre4
      have huB0 : uB.regs regT2_0 = j :=
        (hBReg regT2_0 (by right; left; rfl)).trans (by
          simp [uPre, hI])
      have huB1 : uB.regs regT2_1 = m :=
        (hBReg regT2_1 (by right; right; left; rfl)).trans (by
          simp [uPre, hL])
      have hst_eq : stepF u ω =
          ((uB.setReg regLen (curLen * rj)).setReg regT2_0 (j + 1), ωB, 12 + cB + 4, qB) := by
        have hlen0 : regLen ≠ regT2_0 := by have : regT2_0 = 125 := rfl; omega
        have hlen2 : regLen ≠ regT2_2 := by have : regT2_2 = 127 := rfl; omega
        have hlen3 : regLen ≠ regT2_3 := by have : regT2_3 = 128 := rfl; omega
        simp only [stepF, body, radixOuterBody, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
          execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.eval_mul, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul, hI, huR, huLen,
          RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_2),
          RAMState.setReg_regs_ne _ hlen3, RAMState.setReg_regs_ne _ hlen2, RAMState.setReg_arrs,
          show ((u.setReg regT2_2 rj).setReg regT2_3 (u.arrs arrRadGen j)).setReg regT2_4 curLen
            = uPre from rfl,
          show (forUpProg regT2_5 regT2_6 (.sub (.reg regT2_2) (.const 1))
            (forUpProg regT2_7 regT2_8 (.reg regT2_4) (radixInnerStep arrOutK arrOutV))).execDetH
            O uPre ω = (uB, ωB, cB, qB) from hrb,
          huB4, huB2, RAMState.setReg_regs_ne _ hlen0.symm, huB0, zero_add, add_zero]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
      set uNext := (uB.setReg regLen (curLen * rj)).setReg regT2_0 (j + 1)
      have hprod_succ : ∏ i ∈ Finset.range (j + 1), s₀.arrs arrRad i = curLen * rj :=
        Finset.prod_range_succ _ j
      have hrec := ih (j + 1) uNext ωB (by omega)
        (RAMState.setReg_regs_same _ _ _)
        (by simp [uNext,
              RAMState.setReg_regs_ne _
              (by have : regT2_1 = 126 := rfl; omega : regT2_1 ≠ regLen),
              huB1])
        ⟨by rw [hprod_succ]; simp [uNext,
          RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega : regLen ≠ regT2_0)],
         fun a ha1 ha2 => by
           simp only [uNext, RAMState.setReg_arrs]
           refine (hBArr a ha1 ha2).trans ?_
           simp only [uPre, RAMState.setReg_arrs]
           exact huArr a ha1 ha2,
         fun r hr hrL => by
           have hr0 : r ≠ regT2_0 := by
             have : regT2_0 = 125 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h | h <;> omega
           have hr2 : r ≠ regT2_2 := by
             have : regT2_2 = 127 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h | h <;> omega
           have hr3 : r ≠ regT2_3 := by
             have : regT2_3 = 128 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h | h <;> omega
           have hr4 : r ≠ regT2_4 := by
             have : regT2_4 = 129 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h | h <;> omega
           have hrB : r < 125 ∨ r = regT2_0 ∨ r = regT2_1 ∨ r = regT2_2 ∨ r = regT2_3 ∨
               r = regT2_4 ∨ r = regT2_11 ∨ r = regT2_12 := by
             rcases hr with h | h | h <;> tauto
           simp only [uNext, RAMState.setReg_regs_ne _ hr0, RAMState.setReg_regs_ne _ hrL]
           exact (hBReg r hrB).trans (by
             simp only [uPre, RAMState.setReg_regs_ne _ hr4, RAMState.setReg_regs_ne _ hr3,
               RAMState.setReg_regs_ne _ hr2]
             exact huReg r hr hrL)⟩
      simp only [execDetHLoop_succ]
      split_ifs
      rw [hst_eq]
      rcases hrr : RAMStmt.execDetHLoop stepF (.lt (.reg regT2_0) (.reg regT2_1)) rem uNext ωB
        with ⟨sf, ωf, cf, qf⟩
      rw [hrr] at hrec; dsimp only at hrec ⊢
      rw [hprod_succ] at hrec
      have hmul_sub : (rj - 1) * curLen + curLen = curLen * rj := by
        have h1 : rj - 1 + 1 = rj := by omega
        calc (rj - 1) * curLen + curLen = (rj - 1 + 1) * curLen := by ring
          _ = curLen * rj := by rw [h1, mul_comm]
      have hc3 : (RAMExpr.lt (.reg regT2_0) (.reg regT2_1)).cost = 3 := rfl
      rw [hc3]
      refine ⟨hrec.1, ?_, ?_⟩
      · have hmul42 : 42 * ((rj - 1) * curLen) + 42 * curLen = 42 * (curLen * rj) := by
          rw [← Nat.mul_add, hmul_sub]
        have h35 : 35 * (rem + 1) = 35 * rem + 35 := by ring
        omega
      · omega
  set s1L := (s1.setReg regT2_1 m).setReg regT2_0 0
  have hL := hloop m 0 s1L ω₀ (Nat.zero_add m) (RAMState.setReg_regs_same _ _ _)
    (by simp [s1L])
    ⟨by simp [s1L, s1, RAMState.setReg_regs_ne _
      (by have : regT2_0 = 125 := rfl; omega : regLen ≠ regT2_0),
        RAMState.setReg_regs_ne _ (by have : regT2_1 = 126 := rfl; omega : regLen ≠ regT2_1)],
     fun a ha1 ha2 => by
       ext i; simp only [s1L, s1, RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha2,
         RAMState.setArr_arrs_ne_arr _ ha1],
     fun r hr hrL => by
       have hr0 : r ≠ regT2_0 := by
         have : regT2_0 = 125 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
         rcases hr with h | h | h <;> omega
       have hr1 : r ≠ regT2_1 := by
         have : regT2_1 = 126 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
         rcases hr with h | h | h <;> omega
       simp only [s1L, s1, RAMState.setReg_regs_ne _ hr0, RAMState.setReg_regs_ne _ hr1,
         RAMState.setReg_regs_ne _ hrL, RAMState.setArr_regs]⟩
  have hprog_eq : (buildRadixTableProg arrOutK arrOutV regM regLen).execDetH O s₀ ω₀ =
      let r := RAMStmt.execDetHLoop stepF (.lt (.reg regT2_0) (.reg regT2_1)) m s1L ω₀
      (r.1, r.2.1, 13 + r.2.2.1, r.2.2.2) := by
    simp only [buildRadixTableProg, forUpProg_eq, ramSeq_cons_cons, ramSeq_singleton,
      execDetH_assign, execDetH_store, execDetH_seq, execDetH_whileBound, RAMExpr.eval_const,
      RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add]
    rw [show ((s₀.setArr arrOutK 0 (s₀.regs regId)).setArr arrOutV 0 0).setReg regLen 1 =
      s1 from rfl,
      hs1M, RAMState.setReg_regs_ne _ (by decide : regT2_1 ≠ regT2_0), RAMState.setReg_regs_same,
      show (s1.setReg regT2_1 m).setReg regT2_0 0 = s1L from rfl]
    let r := RAMStmt.execDetHLoop stepF (.lt (.reg regT2_0) (.reg regT2_1)) m s1L ω₀
    change (r.1, r.2.1, 3 + (3 + (2 + (2 + (2 + (1 + r.2.2.1))))), 0 + (0 + (0 + (0 + (0 +
      r.2.2.2))))) =
      (r.1, r.2.1, 13 + r.2.2.1, r.2.2.2)
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  rw [hprog_eq]; dsimp only
  rcases hrr : RAMStmt.execDetHLoop stepF (.lt (.reg regT2_0) (.reg regT2_1)) m s1L ω₀
    with ⟨sf, ωf, cf, qf⟩
  rw [hrr] at hL; dsimp only at hL ⊢
  simp only [Finset.range_zero, Finset.prod_empty] at hL
  exact ⟨hL.1.1, hL.1.2.1, hL.1.2.2, by omega, by omega⟩

private theorem radixBlockLoop_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    {arrOutK arrOutV : ℕ} (hKV : arrOutK ≠ arrOutV)
    (rad : ℕ → ℕ) (gen : ℕ → G) (j : ℕ)
    (hrad : ∀ i ≤ j, 1 ≤ rad i)
    (s : RAMState) (ω : O.Ω)
    (hR : s.regs regT2_2 = rad j)
    (hG : O.decode ω (s.regs regT2_3) = some (gen j))
    (hC : s.regs regT2_4 = ∏ i ∈ Finset.range j, rad i)
    (hBase : ∀ idx < ∏ i ∈ Finset.range j, rad i,
      O.decode ω (s.arrs arrOutK idx) = some (mixedRadixProd rad gen j idx) ∧
      s.arrs arrOutV idx = idx) :
    let prog := forUpProg regT2_5 regT2_6 (.sub (.reg regT2_2) (.const 1))
      (forUpProg regT2_7 regT2_8 (.reg regT2_4) (radixInnerStep arrOutK arrOutV))
    let res := prog.execDetH O s ω
    (∀ code < (∏ i ∈ Finset.range j, rad i) * rad j,
      O.decode res.2.1 (res.1.arrs arrOutK code) = some (mixedRadixProd rad gen (j + 1) code) ∧
      res.1.arrs arrOutV code = code) ∧
    (∀ h g, O.decode ω h = some g → O.decode res.2.1 h = some g) ∧
    (∀ a, a ≠ arrOutK → a ≠ arrOutV → res.1.arrs a = s.arrs a) ∧
    (∀ r, (r < 125 ∨ r = regT2_0 ∨ r = regT2_1 ∨ r = regT2_2 ∨ r = regT2_3 ∨ r = regT2_4 ∨
      r = regT2_11 ∨ r = regT2_12) → res.1.regs r = s.regs r) := by
  set curLen := ∏ i ∈ Finset.range j, rad i
  set rj := rad j
  have hcur_pos : 0 < curLen := Finset.prod_pos fun i hi => by
    have hlt : i < j := Finset.mem_range.mp hi
    have := hrad i (by omega)
    omega
  have hrj1 : 1 ≤ rj := hrad j le_rfl
  have hrad_lt : ∀ i < j, 0 < rad i := fun i hi => by have := hrad i (by omega); omega
  let inLoop := forUpProg regT2_7 regT2_8 (.reg regT2_4) (radixInnerStep arrOutK arrOutV)
  let InvQ (q : ℕ) (u : RAMState) (ωu : O.Ω) : Prop :=
    (∀ code < (q + 1) * curLen,
      O.decode ωu (u.arrs arrOutK code) = some (mixedRadixProd rad gen (j + 1) code) ∧
      u.arrs arrOutV code = code) ∧
    (∀ h g, O.decode ω h = some g → O.decode ωu h = some g) ∧
    (∀ a, a ≠ arrOutK → a ≠ arrOutV → u.arrs a = s.arrs a) ∧
    (∀ r, (r < 125 ∨ r = regT2_0 ∨ r = regT2_1 ∨ r = regT2_2 ∨ r = regT2_3 ∨ r = regT2_4 ∨
      r = regT2_11 ∨ r = regT2_12) → u.regs r = s.regs r)
  have hInit : InvQ 0 ((s.setReg regT2_6 (rj - 1)).setReg regT2_5 0) ω := by
    refine ⟨fun code hcode => ?_, fun _ _ h => h, fun _ _ _ => by simp, fun r hr => ?_⟩
    · simp only [Nat.zero_add, one_mul] at hcode
      have h0 : 0 * curLen + code = code := by ring
      have hprod := mixedRadixProd_succ (gen := gen) hrad_lt hcode (by omega : 0 < rj)
      rw [h0, pow_zero, mul_one] at hprod
      rw [hprod]; simpa using hBase code hcode
    · have h5 : r ≠ regT2_5 := by
        rcases hr with h | h | h | h | h | h | h | h <;>
          (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
            rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 := rfl; have : regT2_5 = 130 :=
              rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl; omega)
      have h6 : r ≠ regT2_6 := by
        rcases hr with h | h | h | h | h | h | h | h <;>
          (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
            rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 := rfl; have : regT2_6 = 131 :=
              rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl; omega)
      simp [RAMState.setReg_regs_ne _ h5, RAMState.setReg_regs_ne _ h6]
  have hQ := forUpProg_detH_spec O (by decide : regT2_5 ≠ regT2_6)
    (.sub (.reg regT2_2) (.const 1)) inLoop s ω InvQ (27 * curLen + 8) curLen
    (by simpa [hR] using hInit)
    (fun q u ωu hq_lt hqI hqL ⟨hTab, hMono, hArr, hReg⟩ => by
      have hq_rj : q < rj - 1 := by simpa [hR] using hq_lt
      have hu4 : u.regs regT2_4 = curLen :=
        (hReg regT2_4 (by right; right; right; right; right; left; rfl)).trans hC
      have hu3 : u.regs regT2_3 = s.regs regT2_3 :=
        hReg regT2_3 (by right; right; right; right; left; rfl)
      let InvI (idx : ℕ) (st : RAMState) (ωs : O.Ω) : Prop :=
        (∀ code < (q + 1) * curLen + idx,
          O.decode ωs (st.arrs arrOutK code) = some (mixedRadixProd rad gen (j + 1) code) ∧
          st.arrs arrOutV code = code) ∧
        (∀ h g, O.decode ωu h = some g → O.decode ωs h = some g) ∧
        (∀ a, a ≠ arrOutK → a ≠ arrOutV → st.arrs a = u.arrs a) ∧
        (∀ r, (r < 125 ∨ r = regT2_0 ∨ r = regT2_1 ∨ r = regT2_2 ∨ r = regT2_3 ∨ r = regT2_4 ∨
          r = regT2_5 ∨ r = regT2_6 ∨ r = regT2_11 ∨ r = regT2_12) → st.regs r = u.regs r)
      have hI := forUpProg_detH_spec O (by decide : regT2_7 ≠ regT2_8) (.reg regT2_4)
        (radixInnerStep arrOutK arrOutV) u ωu InvI 20 1
        ⟨by simpa using hTab, fun _ _ h => h, fun _ _ _ => by simp, fun r hr => by
          have h7 : r ≠ regT2_7 := by
            rcases hr with h | h | h | h | h | h | h | h | h | h <;>
              (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
                rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 :=
                  rfl; have : regT2_5 = 130 := rfl; have : regT2_6 = 131 :=
                    rfl; have : regT2_7 = 132 := rfl; have : regT2_11 = 136 :=
                      rfl; have : regT2_12 = 137 := rfl; omega)
          have h8 : r ≠ regT2_8 := by
            rcases hr with h | h | h | h | h | h | h | h | h | h <;>
              (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
                rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 :=
                  rfl; have : regT2_5 = 130 := rfl; have : regT2_6 = 131 :=
                    rfl; have : regT2_8 = 133 := rfl; have : regT2_11 = 136 :=
                      rfl; have : regT2_12 = 137 := rfl; omega)
          simp [RAMState.setReg_regs_ne _ h7, RAMState.setReg_regs_ne _ h8]⟩
        (fun idx st ωs hidx_lt hiI hiL ⟨hITab, hIMono, hIArr, hIReg⟩ => by
          have hidx_c : idx < curLen := by simpa [hu4] using hidx_lt
          have hst4 : st.regs regT2_4 = curLen :=
            (hIReg regT2_4 (by right; right; right; right; right; left; rfl)).trans hu4
          have hst5 : st.regs regT2_5 = q :=
            (hIReg regT2_5 (by right; right; right; right; right; right; left; rfl)).trans hqI
          have hst3 : st.regs regT2_3 = s.regs regT2_3 :=
            (hIReg regT2_3 (by right; right; right; right; left; rfl)).trans hu3
          set src := q * curLen + idx
          set dst := src + curLen
          have hsrc_lt : src < (q + 1) * curLen + idx := by
            have : (q + 1) * curLen = q * curLen + curLen := by ring
            omega
          have hdst_eq : dst = (q + 1) * curLen + idx := by dsimp [dst, src]; ring
          have hsrcD := (hITab src hsrc_lt).1
          have hgenD : O.decode ωs (st.regs regT2_3) = some (gen j) := by
            rw [hst3]; exact hIMono _ _ (hMono _ _ hG)
          have hmul := O.mul_spec ωs (st.arrs arrOutK src) (st.regs regT2_3)
            (mixedRadixProd rad gen (j + 1) src) (gen j) hsrcD hgenD
          have hprod_dst : mixedRadixProd rad gen (j + 1) src * gen j =
              mixedRadixProd rad gen (j + 1) dst := by
            have hs_eq := mixedRadixProd_succ (gen := gen) hrad_lt hidx_c (by omega : q < rj)
            have hd_eq := mixedRadixProd_succ (gen := gen) hrad_lt hidx_c (by omega : q + 1 < rj)
            rw [← hdst_eq] at hd_eq
            rw [hs_eq, hd_eq, mul_assoc, ← pow_succ]
          set hNew := (O.mulStep ωs (st.arrs arrOutK src) (st.regs regT2_3)).1
          set ωNew := (O.mulStep ωs (st.arrs arrOutK src) (st.regs regT2_3)).2
          have hstep : (radixInnerStep arrOutK arrOutV).execDetH O st ωs =
              ((((((st.setReg regT2_9 src).setReg regT2_10 dst).setReg regT2_9 hNew).setArr
                arrOutK dst hNew).setArr arrOutV dst dst), ωNew, 20, 1) := by
            simp only [radixInnerStep, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
              execDetH_assign, execDetH_oracleMul, execDetH_store, RAMExpr.eval_reg,
              RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul, RAMExpr.cost_reg,
              RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul, hst5, hst4, hiI,
              RAMState.setReg_regs_same,
              RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regT2_9),
              RAMState.setReg_regs_ne _ (by decide : regT2_9 ≠ regT2_10),
              RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_10),
              RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_9),
              RAMState.setReg_regs_ne _ (by decide : regT2_10 ≠ regT2_9), RAMState.setReg_arrs,
              RAMState.setArr_regs, src, dst, hNew, ωNew, zero_add, add_zero]
          rw [hstep]; dsimp only
          refine ⟨by simp [RAMState.setArr_regs, hiI],
            by simp [RAMState.setArr_regs, hiL],
            ⟨fun code hcode => by
               simp only [RAMState.setReg_arrs]
               by_cases hcd : code = dst
               · subst hcd
                 rw [RAMState.setArr_arrs_ne_arr _ hKV, RAMState.setArr_arrs_same,
                   RAMState.setArr_arrs_same, ← hprod_dst]
                 exact ⟨hmul.1, rfl⟩
               · have hlt_old : code < (q + 1) * curLen + idx := by omega
                 rw [RAMState.setArr_arrs_ne_arr _ hKV, RAMState.setArr_arrs_ne_idx _ _ hcd,
                   RAMState.setArr_arrs_ne_idx _ _ hcd, RAMState.setArr_arrs_ne_arr _ hKV.symm]
                 simp only [RAMState.setReg_arrs]
                 exact ⟨hmul.2 _ _ (hITab code hlt_old).1, (hITab code hlt_old).2⟩,
             fun h g hg => hmul.2 h g (hIMono h g hg),
             fun a ha1 ha2 => by
               ext i; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha2,
                 RAMState.setArr_arrs_ne_arr _ ha1]
               exact congrFun (hIArr a ha1 ha2) i,
             fun r hr => by
               have h7 : r ≠ regT2_7 := by
                 rcases hr with h | h | h | h | h | h | h | h | h | h <;>
                   (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 :=
                     rfl; have : regT2_2 = 127 := rfl; have : regT2_3 = 128 :=
                       rfl; have : regT2_4 = 129 := rfl; have : regT2_5 = 130 :=
                         rfl; have : regT2_6 = 131 := rfl; have : regT2_7 = 132 :=
                           rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl; omega)
               have h9 : r ≠ regT2_9 := by
                 rcases hr with h | h | h | h | h | h | h | h | h | h <;>
                   (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 :=
                     rfl; have : regT2_2 = 127 := rfl; have : regT2_3 = 128 :=
                       rfl; have : regT2_4 = 129 := rfl; have : regT2_5 = 130 :=
                         rfl; have : regT2_6 = 131 := rfl; have : regT2_9 = 134 :=
                           rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl; omega)
               have h10 : r ≠ regT2_10 := by
                 rcases hr with h | h | h | h | h | h | h | h | h | h <;>
                   (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 :=
                     rfl; have : regT2_2 = 127 := rfl; have : regT2_3 = 128 :=
                       rfl; have : regT2_4 = 129 := rfl; have : regT2_5 = 130 :=
                         rfl; have : regT2_6 = 131 := rfl; have : regT2_10 = 135 :=
                           rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl; omega)
               simp only [RAMState.setReg_regs_ne _ h7, RAMState.setArr_regs,
                 RAMState.setReg_regs_ne _ h9, RAMState.setReg_regs_ne _ h10]
               exact hIReg r hr⟩,
            le_rfl, le_rfl⟩)
      have hevI : RAMExpr.eval u (.reg regT2_4) = curLen := hu4
      rw [hevI] at hI
      obtain ⟨_, _, ⟨hFTab, hFMono, hFArr, hFReg⟩, hFc, hFq⟩ := hI
      have hmul_c : (q + 1 + 1) * curLen = (q + 1) * curLen + curLen := by ring
      refine ⟨(hFReg regT2_5 (by right; right; right; right; right; right; left; rfl)).trans hqI,
        (hFReg regT2_6 (by right; right; right; right; right; right; right; left; rfl)).trans hqL,
        ⟨fun code hcode => by
           simp only [RAMState.setReg_arrs]
           rw [hmul_c] at hcode; exact hFTab code hcode,
         fun h g hg => hFMono h g (hMono h g hg),
         fun a ha1 ha2 => by
           simp only [RAMState.setReg_arrs]
           exact (hFArr a ha1 ha2).trans (hArr a ha1 ha2),
         fun r hr => by
           have h5 : r ≠ regT2_5 := by
             rcases hr with h | h | h | h | h | h | h | h <;>
               (have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 :=
                 rfl; have : regT2_3 = 128 := rfl; have : regT2_4 = 129 :=
                   rfl; have : regT2_5 = 130 := rfl; have : regT2_11 = 136 :=
                     rfl; have : regT2_12 = 137 := rfl; omega)
           rw [RAMState.setReg_regs_ne _ h5]
           have hr' : r < 125 ∨ r = regT2_0 ∨ r = regT2_1 ∨ r = regT2_2 ∨ r = regT2_3 ∨
               r = regT2_4 ∨ r = regT2_5 ∨ r = regT2_6 ∨ r = regT2_11 ∨ r = regT2_12 := by
             rcases hr with h | h | h | h | h | h | h | h <;> tauto
           exact (hFReg r hr').trans (hReg r hr)⟩,
        by have hc := hFc; simp only [RAMExpr.cost_reg] at hc; dsimp only [inLoop]; omega,
        by simpa using hFq⟩)
  have hev : RAMExpr.eval s (.sub (.reg regT2_2) (.const 1)) = rj - 1 := by simp [hR]
  rw [hev] at hQ
  have hlen_eq : (rj - 1 + 1) * curLen = curLen * rj := by
    have h1 : rj - 1 + 1 = rj := by omega
    rw [h1, mul_comm]
  obtain ⟨hFTab, hFMono, hFArr, hFReg⟩ := hQ.2.2.1
  rw [hlen_eq] at hFTab
  exact ⟨hFTab, hFMono, hFArr, hFReg⟩

/-- Full group-correctness and `O(m + L)` complexity specification of `buildRadixTableProg`. -/
theorem buildRadixTableProg_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    {arrOutK arrOutV regM regLen : ℕ} (hKV : arrOutK ≠ arrOutV)
    (hKR : arrOutK ≠ arrRad) (hVR : arrOutV ≠ arrRad)
    (hKG : arrOutK ≠ arrRadGen) (hVG : arrOutV ≠ arrRadGen)
    (hLen : regLen < 125) (hMLen : regM ≠ regLen)
    (s₀ : RAMState) (ω₀ : O.Ω) (gen : ℕ → G)
    (hid : O.decode ω₀ (s₀.regs regId) = some 1)
    (hrad : ∀ j < s₀.regs regM, 1 ≤ s₀.arrs arrRad j)
    (hgen : ∀ j < s₀.regs regM, O.decode ω₀ (s₀.arrs arrRadGen j) = some (gen j)) :
    let res := (buildRadixTableProg arrOutK arrOutV regM regLen).execDetH O s₀ ω₀
    let m := s₀.regs regM
    let rad := s₀.arrs arrRad
    let totalLen := ∏ j ∈ Finset.range m, rad j
    res.1.regs regLen = totalLen ∧
    (∀ code < totalLen,
      O.decode res.2.1 (res.1.arrs arrOutK code) = some (mixedRadixProd rad gen m code) ∧
      res.1.arrs arrOutV code = code) ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
    (∀ a, a ≠ arrOutK → a ≠ arrOutV → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 125 ∨ r = regT2_11 ∨ r = regT2_12) → r ≠ regLen → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ 42 * totalLen + 35 * m + 25 ∧
    res.2.2.2 ≤ totalLen - 1 := by
  have hBnd := buildRadixTableProg_bounds O hKR hVR hLen hMLen s₀ ω₀ hrad
  set m := s₀.regs regM
  set rad := s₀.arrs arrRad
  set s1 := ((s₀.setArr arrOutK 0 (s₀.regs regId)).setArr arrOutV 0 0).setReg regLen 1
  have hs1M : s1.regs regM = m := by
    simp only [s1, RAMState.setReg_regs_ne _ hMLen, RAMState.setArr_regs, m]
  let Inv (j : ℕ) (u : RAMState) (ω : O.Ω) : Prop :=
    u.regs regLen = ∏ i ∈ Finset.range j, rad i ∧
    (∀ code < ∏ i ∈ Finset.range j, rad i,
      O.decode ω (u.arrs arrOutK code) = some (mixedRadixProd rad gen j code) ∧
      u.arrs arrOutV code = code) ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode ω h = some g) ∧
    (∀ a, a ≠ arrOutK → a ≠ arrOutV → u.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 125 ∨ r = regT2_11 ∨ r = regT2_12) → r ≠ regLen → u.regs r = s₀.regs r)
  have hL := forUpProg_detH_spec O (by decide : regT2_0 ≠ regT2_1) (.reg regM)
    (radixOuterBody arrOutK arrOutV regLen) s1 ω₀ Inv
    (42 * (∏ j ∈ Finset.range m, rad j) + 30) (∏ j ∈ Finset.range m, rad j)
    ⟨by simp [s1,
        RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega : regLen ≠ regT2_0),
        RAMState.setReg_regs_ne _ (by have : regT2_1 = 126 := rfl; omega : regLen ≠ regT2_1)],
     fun code hcode => by
       simp only [Finset.range_zero, Finset.prod_empty, Nat.lt_one_iff] at hcode
       subst hcode
       simp only [RAMState.setReg_arrs, s1, RAMState.setArr_arrs_ne_arr _ hKV,
         RAMState.setArr_arrs_same, mixedRadixProd_zero]
       exact ⟨hid, trivial⟩,
     fun _ _ h => h,
     fun a ha1 ha2 => by
       ext i; simp only [RAMState.setReg_arrs, s1, RAMState.setArr_arrs_ne_arr _ ha2,
         RAMState.setArr_arrs_ne_arr _ ha1],
     fun r hr hrL => by
       have hr0 : r ≠ regT2_0 := by
         have : regT2_0 = 125 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
         rcases hr with h | h | h <;> omega
       have hr1 : r ≠ regT2_1 := by
         have : regT2_1 = 126 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
         rcases hr with h | h | h <;> omega
       simp only [RAMState.setReg_regs_ne _ hr0, RAMState.setReg_regs_ne _ hr1, s1,
         RAMState.setReg_regs_ne _ hrL, RAMState.setArr_regs]⟩
    (fun j u ω hj_lt hjI hjL ⟨huLen, huTab, huMono, huArr, huReg⟩ => by
      have hjm : j < m := by simpa [hs1M] using hj_lt
      have huR : u.arrs arrRad j = rad j := congrFun (huArr arrRad hKR.symm hVR.symm) j
      have huG : u.arrs arrRadGen j = s₀.arrs arrRadGen j :=
        congrFun (huArr arrRadGen hKG.symm hVG.symm) j
      set curLen := ∏ i ∈ Finset.range j, rad i
      set uPre := ((u.setReg regT2_2 (rad j)).setReg regT2_3 (s₀.arrs arrRadGen j)).setReg
        regT2_4 curLen
      have huPre2 : uPre.regs regT2_2 = rad j := by
        simp [uPre]
      have huPre3 : uPre.regs regT2_3 = s₀.arrs arrRadGen j := by
        simp [uPre]
      have huPre4 : uPre.regs regT2_4 = curLen := by simp [uPre]
      have hblkS := radixBlockLoop_spec O hKV rad gen j
        (fun i hi => hrad i (by omega)) uPre ω huPre2
        (by rw [huPre3]; exact huMono _ _ (hgen j hjm))
        huPre4 (by simpa [uPre] using huTab)
      have hblkB := radixBlockLoop_bounds O arrOutK arrOutV uPre ω
        (by rw [huPre4]
            exact Finset.one_le_prod fun i hi => hrad i (lt_trans (Finset.mem_range.mp hi) hjm))
      let blkProg := forUpProg regT2_5 regT2_6 (.sub (.reg regT2_2) (.const 1))
        (forUpProg regT2_7 regT2_8 (.reg regT2_4) (radixInnerStep arrOutK arrOutV))
      dsimp only at hblkS hblkB
      rcases hrb : blkProg.execDetH O uPre ω with ⟨uB, ωB, cB, qB⟩
      rw [show (forUpProg regT2_5 regT2_6 (.sub (.reg regT2_2) (.const 1))
        (forUpProg regT2_7 regT2_8 (.reg regT2_4) (radixInnerStep arrOutK arrOutV))).execDetH
        O uPre ω = (uB, ωB, cB, qB) from hrb] at hblkS hblkB
      dsimp only at hblkS hblkB
      rw [huPre2, huPre4] at hblkB
      obtain ⟨hBTab, hBMono, hBArr, hBReg⟩ := hblkS
      have huB2 : uB.regs regT2_2 = rad j :=
        (hBReg regT2_2 (by right; right; right; left; rfl)).trans huPre2
      have huB4 : uB.regs regT2_4 = curLen :=
        (hBReg regT2_4 (by right; right; right; right; right; left; rfl)).trans huPre4
      have huB0 : uB.regs regT2_0 = j :=
        (hBReg regT2_0 (by right; left; rfl)).trans (by
          simp [uPre, hjI])
      have huB1 : uB.regs regT2_1 = RAMExpr.eval s1 (.reg regM) :=
        (hBReg regT2_1 (by right; right; left; rfl)).trans (by
          simp [uPre, hjL])
      have hbody_eq : (radixOuterBody arrOutK arrOutV regLen).execDetH O u ω =
          (uB.setReg regLen (curLen * rad j), ωB, 12 + cB, qB) := by
        have hlen2 : regLen ≠ regT2_2 := by have : regT2_2 = 127 := rfl; omega
        have hlen3 : regLen ≠ regT2_3 := by have : regT2_3 = 128 := rfl; omega
        simp only [radixOuterBody, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
          execDetH_assign, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_mul,
          RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_mul, hjI, huR, huG, huLen,
          RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_2),
          RAMState.setReg_regs_ne _ hlen3, RAMState.setReg_regs_ne _ hlen2, RAMState.setReg_arrs,
          show ((u.setReg regT2_2 (rad j)).setReg regT2_3 (s₀.arrs arrRadGen j)).setReg
            regT2_4 curLen = uPre from rfl,
          show (forUpProg regT2_5 regT2_6 (.sub (.reg regT2_2) (.const 1))
            (forUpProg regT2_7 regT2_8 (.reg regT2_4) (radixInnerStep arrOutK arrOutV))).execDetH
            O uPre ω = (uB, ωB, cB, qB) from hrb,
          huB4, huB2, zero_add, add_zero]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
      rw [hbody_eq]; dsimp only
      have hprod_le : curLen * rad j ≤ ∏ i ∈ Finset.range m, rad i := by
        rw [← Finset.prod_range_succ rad j]
        have hsub : Finset.range (j + 1) ⊆ Finset.range m := Finset.range_mono (by omega)
        have hrem : 1 ≤ ∏ i ∈ Finset.range m \ Finset.range (j + 1), rad i :=
          Finset.one_le_prod fun i hi => hrad i (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1)
        calc ∏ i ∈ Finset.range (j + 1), rad i
            ≤ (∏ i ∈ Finset.range m \ Finset.range (j + 1), rad i) *
              (∏ i ∈ Finset.range (j + 1), rad i) := Nat.le_mul_of_pos_left _ hrem
          _ = ∏ i ∈ Finset.range m, rad i := Finset.prod_sdiff hsub
      have hsub_le : (rad j - 1) * curLen ≤ ∏ i ∈ Finset.range m, rad i :=
        calc (rad j - 1) * curLen ≤ rad j * curLen := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = curLen * rad j := Nat.mul_comm _ _
          _ ≤ ∏ i ∈ Finset.range m, rad i := hprod_le
      refine ⟨by rw [RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega : regT2_0 ≠
        regLen)]; exact huB0,
        by rw [RAMState.setReg_regs_ne _
          (by have : regT2_1 = 126 := rfl; omega : regT2_1 ≠ regLen)]; exact huB1,
        ⟨by rw [Finset.prod_range_succ,
          RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega : regLen ≠ regT2_0),
            RAMState.setReg_regs_same],
         fun code hcode => by
           rw [Finset.prod_range_succ] at hcode
           simp only [RAMState.setReg_arrs]; exact hBTab code hcode,
         fun h g hg => hBMono h g (huMono h g hg),
         fun a ha1 ha2 => by
           simp only [RAMState.setReg_arrs]
           refine (hBArr a ha1 ha2).trans ?_
           simp only [uPre, RAMState.setReg_arrs]
           exact huArr a ha1 ha2,
         fun r hr hrL => by
           have hr0 : r ≠ regT2_0 := by
             have : regT2_0 = 125 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h | h <;> omega
           have hr2 : r ≠ regT2_2 := by
             have : regT2_2 = 127 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h | h <;> omega
           have hr3 : r ≠ regT2_3 := by
             have : regT2_3 = 128 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h | h <;> omega
           have hr4 : r ≠ regT2_4 := by
             have : regT2_4 = 129 := rfl; have : regT2_11 = 136 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h | h <;> omega
           have hrB : r < 125 ∨ r = regT2_0 ∨ r = regT2_1 ∨ r = regT2_2 ∨ r = regT2_3 ∨
               r = regT2_4 ∨ r = regT2_11 ∨ r = regT2_12 := by
             rcases hr with h | h | h <;> tauto
           simp only [RAMState.setReg_regs_ne _ hr0, RAMState.setReg_regs_ne _ hrL]
           exact (hBReg r hrB).trans (by
             simp only [uPre, RAMState.setReg_regs_ne _ hr4, RAMState.setReg_regs_ne _ hr3,
               RAMState.setReg_regs_ne _ hr2]
             exact huReg r hr hrL)⟩,
        by have := hblkB.2.2.1; omega, by have := hblkB.2.2.2; omega⟩)
  have hfin : Inv m
      ((forUpProg regT2_0 regT2_1 (.reg regM)
        (radixOuterBody arrOutK arrOutV regLen)).execDetH O s1 ω₀).1
      ((forUpProg regT2_0 regT2_1 (.reg regM)
        (radixOuterBody arrOutK arrOutV regLen)).execDetH O s1 ω₀).2.1
      := by simpa [hs1M] using hL.2.2.1
  have hprog_fst : ((buildRadixTableProg arrOutK arrOutV regM regLen).execDetH O s₀ ω₀).1 =
      ((forUpProg regT2_0 regT2_1 (.reg regM)
        (radixOuterBody arrOutK arrOutV regLen)).execDetH O s1 ω₀).1 ∧
      ((buildRadixTableProg arrOutK arrOutV regM regLen).execDetH O s₀ ω₀).2.1 =
      ((forUpProg regT2_0 regT2_1 (.reg regM)
        (radixOuterBody arrOutK arrOutV regLen)).execDetH O s1 ω₀).2.1 := by
    simp only [buildRadixTableProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_assign,
      execDetH_store, execDetH_seq, RAMExpr.eval_const, RAMExpr.eval_reg]
    rw [show ((s₀.setArr arrOutK 0 (s₀.regs regId)).setArr arrOutV 0 0).setReg regLen 1 =
      s1 from rfl]
    exact ⟨rfl, rfl⟩
  refine ⟨hBnd.1, ?_, ?_, hBnd.2.1, hBnd.2.2.1, hBnd.2.2.2.1, hBnd.2.2.2.2⟩
  · rw [hprog_fst.1, hprog_fst.2]; exact hfin.2.1
  · rw [hprog_fst.2]; exact hfin.2.2.1

/-! ### Handle-Oracle Subgroup-Chain Invariant (`GenPSInv`) and Algebraic Extension -/

/-- Handle-oracle subgroup-chain invariant maintained during generator discovery (`GeneratorsPS`).
-/
structure GenPSInv {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    (s : RAMState) (ω : O.Ω) : Type where
  /-- Current number of discovered generators `t`. -/
  t : ℕ
  /-- Relative orders `K i ≥ 2`. -/
  K : Fin t → ℕ
  /-- Triangular relation exponents `L i j < K j` (`j < i`, `0` for `i ≤ j`). -/
  L : Fin t → Fin t → ℕ
  /-- Discovered group elements `a i : G`. -/
  a : Fin t → G
  /-- Each relative order is at least `2`. -/
  hK2 : ∀ i, 2 ≤ K i
  /-- Strictly lower-triangular exponents satisfy `L i j < K j`. -/
  hLlt : ∀ i j : Fin t, j < i → L i j < K j
  /-- Upper-triangular and diagonal entries vanish (`i ≤ j → L i j = 0`). -/
  hLzero : ∀ i j : Fin t, i ≤ j → L i j = 0
  /-- Each generator power `a i ^ K i` equals the triangular monomial product. -/
  hrel : ∀ i : Fin t,
    (a i) ^ K i = ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i), (a j) ^ L i j
  /-- The evaluation homomorphism `Γ(K, L) →* G` is injective. -/
  hinj : Function.Injective
    (evalHom K L (fun i => by have := hK2 i; omega) a hrel)
  /-- Register `regId` holds a handle for `1 : G`. -/
  hId : O.decode ω (s.regs regId) = some 1
  /-- Register `regT` holds `t`. -/
  hT : s.regs regT = t
  /-- Register `regHSize` holds `∏ i, K i`. -/
  hHSize : s.regs regHSize = ∏ i : Fin t, K i
  /-- Array `arrGen[0..t-1]` stores handles decoding to `a i`. -/
  hGen : ∀ i : Fin t, O.decode ω (s.arrs arrGen i.val) = some (a i)
  /-- Array `arrK[0..t-1]` stores the relative orders `K i`. -/
  hKarr : ∀ i : Fin t, s.arrs arrK i.val = K i
  /-- Array `arrLFlat[i * bitsB2 + j]` stores `L i j` for `j < i`. -/
  hLFarr : ∀ i j : Fin t, j < i → s.arrs arrLFlat (i.val * s.regs regBitsB2 + j.val) = L i j

/-- Subgroup `H = range (evalHom ...)` represented by `inv : GenPSInv O s ω`. -/
@[expose]
def GenPSInv.subgroup {G : Type} [CommGroup G] {O : DetHandleOracle G (· * ·)}
    {s : RAMState} {ω : O.Ω} (inv : GenPSInv O s ω) : Subgroup G :=
  (evalHom inv.K inv.L (fun i => by have := inv.hK2 i; omega) inv.a inv.hrel).range

/-- Every element of `inv.subgroup` satisfies `g ^ (∏ i, inv.K i) = 1`. -/
theorem GenPSInv.pow_prod_K_eq_one {G : Type} [CommGroup G] {O : DetHandleOracle G (· * ·)}
    {s : RAMState} {ω : O.Ω} (inv : GenPSInv O s ω) {g : G} (hg : g ∈ inv.subgroup) :
    g ^ (∏ i : Fin inv.t, inv.K i) = 1 := by
  let hK : ∀ i, 0 < inv.K i := fun i => by have := inv.hK2 i; omega
  let φ := evalHom inv.K inv.L hK inv.a inv.hrel
  obtain ⟨u, rfl⟩ := hg
  have hcard : Fintype.card (MonomialGroup inv.K inv.L hK) = ∏ i : Fin inv.t, inv.K i :=
    card_monomialGroup inv.K inv.L hK
  rw [← map_pow, ← hcard, pow_card_eq_one, map_one]

/-- In a finite commutative group `G`, `∏ i, inv.K i ≤ Fintype.card G`. -/
theorem GenPSInv.prod_K_le_card {G : Type} [CommGroup G] [Fintype G]
    {O : DetHandleOracle G (· * ·)} {s : RAMState} {ω : O.Ω} (inv : GenPSInv O s ω) :
    ∏ i : Fin inv.t, inv.K i ≤ Fintype.card G := by
  have hle := Fintype.card_le_of_injective _ inv.hinj
  rwa [card_monomialGroup] at hle

/-- In a finite commutative group `G`, `inv.subgroup = ⊤` iff `∏ i, inv.K i = Fintype.card G`. -/
theorem GenPSInv.subgroup_eq_top_iff {G : Type} [CommGroup G] [Fintype G]
    {O : DetHandleOracle G (· * ·)} {s : RAMState} {ω : O.Ω} (inv : GenPSInv O s ω) :
    inv.subgroup = ⊤ ↔ ∏ i : Fin inv.t, inv.K i = Fintype.card G := by
  let hK : ∀ i, 0 < inv.K i := fun i => by have := inv.hK2 i; omega
  let φ := evalHom inv.K inv.L hK inv.a inv.hrel
  have hcardM : Fintype.card (MonomialGroup inv.K inv.L hK) = ∏ i : Fin inv.t, inv.K i :=
    card_monomialGroup inv.K inv.L hK
  constructor
  · intro htop
    have hsurj : Function.Surjective φ := fun g => by
      have hg : g ∈ inv.subgroup := by rw [htop]; trivial
      exact hg
    have hbij : Function.Bijective φ := ⟨inv.hinj, hsurj⟩
    rw [← hcardM]
    exact Fintype.card_of_bijective hbij
  · intro heq
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨inv.hinj, by rw [hcardM, heq]⟩
    ext g
    exact ⟨fun _ => trivial, fun _ => hbij.2 g⟩

/-- Algebraic extension of an injective monomial presentation `(K, L, a)` by a new element `x ∉ H`
of relative order `k = orderOf (QuotientGroup.mk x : G ⧸ H)` with `x ^ k = evalHom u_k`. -/
theorem genPS_extend {G : Type} [CommGroup G] {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {a : Fin t → G} (hK2 : ∀ i, 2 ≤ K i) (hLlt : ∀ i j : Fin t, j < i → L i j < K j)
    (hLzero : ∀ i j : Fin t, i ≤ j → L i j = 0)
    (hrel : ∀ i : Fin t,
      (a i) ^ K i = ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i), (a j) ^ L i j)
    (hinj : Function.Injective (evalHom K L (fun i => by have := hK2 i; omega) a hrel))
    {x : G} (hxH : x ∉ (evalHom K L (fun i => by have := hK2 i; omega) a hrel).range)
    {k : ℕ} (hk : k = orderOf (QuotientGroup.mk x :
      G ⧸ (evalHom K L (fun i => by have := hK2 i; omega) a hrel).range))
    (hk_pos : 0 < k)
    (u_k : MonomialGroup K L (fun i => by have := hK2 i; omega))
    (hu_k : evalHom K L (fun i => by have := hK2 i; omega) a hrel u_k = x ^ k) :
    let K' : Fin (t + 1) → ℕ := Fin.snoc K k
    let L' : Fin (t + 1) → Fin (t + 1) → ℕ := fun i j =>
      if hi : i.val < t then
        if hj : j.val < t then L ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < t then (u_k.exp ⟨j.val, hj⟩).val else 0
    let a' : Fin (t + 1) → G := Fin.snoc a x
    (∀ i, 2 ≤ K' i) ∧
    (∀ i j : Fin (t + 1), j < i → L' i j < K' j) ∧
    (∀ i j : Fin (t + 1), i ≤ j → L' i j = 0) ∧
    (∃ hrel' : ∀ i : Fin (t + 1),
      (a' i) ^ K' i = ∏ j ∈ Finset.univ.filter (fun j : Fin (t + 1) => j < i), (a' j) ^ L' i j,
      Function.Injective (evalHom K' L' (fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [K'] using hk_pos
        · have := hK2 j; simpa [K'] using (by omega : 0 < K j)) a' hrel')) := by
  let hK : ∀ i, 0 < K i := fun i => by have := hK2 i; omega
  let φ := evalHom K L hK a hrel
  let H := φ.range
  let qx : G ⧸ H := QuotientGroup.mk x
  have hqx_ne1 : qx ≠ 1 := fun h1 => hxH ((QuotientGroup.eq_one_iff x).mp h1)
  have hk_ge2 : 2 ≤ k := by
    have hne1 : k ≠ 1 := fun h1 => by
      have hp := pow_orderOf_eq_one qx
      rw [← hk, h1, pow_one] at hp
      exact hqx_ne1 hp
    omega
  have hpow_not_H : ∀ r : ℕ, 1 ≤ r → r < k → x ^ r ∉ H := by
    intro r hr1 hrk hmem
    have hq1 : qx ^ r = 1 := by
      rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hmem
    have hdvd : k ∣ r := by rw [hk]; exact orderOf_dvd_of_pow_eq_one hq1
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le.mpr hrk)
  let K' : Fin (t + 1) → ℕ := Fin.snoc K k
  let L' : Fin (t + 1) → Fin (t + 1) → ℕ := fun i j =>
    if hi : i.val < t then
      if hj : j.val < t then L ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < t then (u_k.exp ⟨j.val, hj⟩).val else 0
  let a' : Fin (t + 1) → G := Fin.snoc a x
  have hK'2 : ∀ i : Fin (t + 1), 2 ≤ K' i := fun i =>
    Fin.lastCases (by simpa [K'] using hk_ge2) (fun j => by simpa [K'] using hK2 j) i
  have hL'lt : ∀ i j : Fin (t + 1), j < i → L' i j < K' j := by
    intro i j hji
    have hjt : j.val < t := by omega
    have hKj : K' j = K ⟨j.val, hjt⟩ := by
      convert Fin.snoc_castSucc (α := fun _ => ℕ) k K ⟨j.val, hjt⟩
      exact Fin.ext rfl
    rw [hKj]; dsimp only [L']; split_ifs with hi
    · exact hLlt ⟨i.val, hi⟩ ⟨j.val, hjt⟩ hji
    · exact (u_k.exp ⟨j.val, hjt⟩).isLt
  have hL'zero : ∀ i j : Fin (t + 1), i ≤ j → L' i j = 0 := by
    intro i j hij
    dsimp only [L']; split_ifs with hi hj
    · exact hLzero ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · rfl
    · omega
    · rfl
  have hrel' : ∀ i : Fin (t + 1),
      (a' i) ^ K' i = ∏ j ∈ Finset.univ.filter (fun j : Fin (t + 1) => j < i), (a' j) ^ L' i j := by
    intro i
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · simp only [a', K', Fin.snoc_last]
      have hfilt : Finset.univ.filter (fun j : Fin (t + 1) => j < Fin.last t) =
          Finset.univ.image Fin.castSucc := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨j₀, hj₀⟩ => hj₀ ▸ j₀.isLt⟩
      rw [hfilt, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
      have hcongr : ∏ j₀ : Fin t, (a' j₀.castSucc) ^ L' (Fin.last t) j₀.castSucc =
          ∏ j₀ : Fin t, (a j₀) ^ (u_k.exp j₀).val :=
        Finset.prod_congr rfl fun j₀ _ => by simp [a', L', j₀.isLt]
      rw [hcongr, ← evalHom_apply K L hK a hrel u_k, hu_k]
    · simp only [a', K', Fin.snoc_castSucc]
      have hfilt : Finset.univ.filter (fun j : Fin (t + 1) => j < i₀.castSucc) =
          (Finset.univ.filter (fun j₀ : Fin t => j₀ < i₀)).image Fin.castSucc := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.val, lt_trans hj i₀.isLt⟩, hj, rfl⟩, fun ⟨j₀, hj₀, h⟩ => h ▸ hj₀⟩
      rw [hfilt, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h), hrel i₀]
      exact Finset.prod_congr rfl fun j₀ _ => by simp [L', i₀.isLt, j₀.isLt]
  let hK' : ∀ i : Fin (t + 1), 0 < K' i := fun i =>
    Fin.lastCases (by simpa [K'] using hk_pos)
      (fun j => by have := hK2 j; simpa [K'] using (by omega : 0 < K j)) i
  refine ⟨hK'2, hL'lt, hL'zero, hrel', ?_⟩
  let φ' := evalHom K' L' hK' a' hrel'
  have hone : ∀ {m : ℕ} {Km : Fin m → ℕ} {Lm : Fin m → Fin m → ℕ} {hKm : ∀ i, 0 < Km i}
      (i : Fin m), ((1 : MonomialGroup Km Lm hKm).exp i).val = 0 := by
    intro m Km Lm hKm i
    let z : MonomialGroup Km Lm hKm := ⟨fun j => ⟨0, hKm j⟩⟩
    have hz : z.toIntVec = 0 := by ext j; simp [monomialGroup_toIntVec_apply, z]
    have h1 : (1 : MonomialGroup Km Lm hKm) = z := by
      rw [monomialGroup_one, ← hz, reduce_toIntVec]
    rw [h1]
  rw [injective_iff_map_eq_one]
  intro u hu
  let splitInit : MonomialGroup K L hK :=
    ⟨fun j => ⟨(u.exp j.castSucc).val, by simpa [K'] using (u.exp j.castSucc).isLt⟩⟩
  have hsplit : φ' u = φ splitInit * x ^ (u.exp (Fin.last t)).val := by
    rw [evalHom_apply, Fin.prod_univ_castSucc, evalHom_apply]
    simp [splitInit, a']
  rw [hsplit] at hu
  set r := (u.exp (Fin.last t)).val
  have hrk : r < k := by simpa [K'] using (u.exp (Fin.last t)).isLt
  have hxr_H : x ^ r ∈ H :=
    ⟨splitInit⁻¹, by rw [map_inv]; exact (eq_inv_of_mul_eq_one_right hu).symm⟩
  have hr0 : r = 0 := by by_contra hne; exact hpow_not_H r (by omega) hrk hxr_H
  have hφ1 : φ splitInit = 1 := by simpa [r, hr0] using hu
  have hinit1 := hinj (hφ1.trans (map_one φ).symm)
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change r = ((1 : MonomialGroup K' L' hK').exp (Fin.last t)).val
    rw [hone]; exact hr0
  · have hj := congrArg (fun z : MonomialGroup K L hK => (z.exp j).val) hinit1
    rw [hone] at hj
    rw [hone]
    simpa [splitInit] using hj

/-! ### Pure-RAM Repacking `arrLFlat` (Stride `bitsB2`) to `arrL` (Stride `t`) -/

/-- Pure-RAM program copying triangular relations from `arrLFlat[i * bitsB2 + j]` (`j < i`) and
zeros (`i ≤ j`) into `arrL[i * t + j]` (`0 ≤ i, j < t`), establishing `RAMHasKL K L` in
`O((t + 1)²)` steps and `0` queries. Uses `regT2_0..regT2_3`. -/
def packLFlatToLProg : RAMStmt :=
  forUpProg regT2_0 regT2_1 (.reg regT)
    (forUpProg regT2_2 regT2_3 (.reg regT)
      (.ite (.lt (.reg regT2_2) (.reg regT2_0))
        (.store arrL (.add (.mul (.reg regT2_0) (.reg regT)) (.reg regT2_2))
          (.load arrLFlat (.add (.mul (.reg regT2_0) (.reg regBitsB2)) (.reg regT2_2))))
        (.store arrL (.add (.mul (.reg regT2_0) (.reg regT)) (.reg regT2_2)) (.const 0))))

/-- `packLFlatToLProg` is pure (zero oracle queries). -/
theorem packLFlatToLProg_isPure : packLFlatToLProg.IsPure :=
  forUpProg_isPure (forUpProg_isPure ⟨trivial, trivial⟩)

/-- Correctness and `O(t²)` step bound of `packLFlatToLProg`. -/
theorem packLFlatToLProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    (hLzero : ∀ i j : Fin t, i ≤ j → L i j = 0)
    (s₀ : RAMState) (hT : s₀.regs regT = t)
    (hK : ∀ i : Fin t, s₀.arrs arrK i.val = K i)
    (hLF : ∀ i j : Fin t, j < i → s₀.arrs arrLFlat (i.val * s₀.regs regBitsB2 + j.val) = L i j) :
    let res := packLFlatToLProg.execPure s₀
    RAMHasKL K L res.1 ∧
    (∀ a, a ≠ arrL → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, r < 125 → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 35 * t * t + 25 * t + 10 := by
  let innerBody : RAMStmt :=
    .ite (.lt (.reg regT2_2) (.reg regT2_0))
      (.store arrL (.add (.mul (.reg regT2_0) (.reg regT)) (.reg regT2_2))
        (.load arrLFlat (.add (.mul (.reg regT2_0) (.reg regBitsB2)) (.reg regT2_2))))
      (.store arrL (.add (.mul (.reg regT2_0) (.reg regT)) (.reg regT2_2)) (.const 0))
  let InvOut (i : ℕ) (u : RAMState) : Prop :=
    (∀ i₀ j₀ : Fin t, i₀.val < i → u.arrs arrL (i₀.val * t + j₀.val) = L i₀ j₀) ∧
    (∀ a, a ≠ arrL → u.arrs a = s₀.arrs a) ∧
    (∀ r, r < 125 → u.regs r = s₀.regs r)
  have hOut := forUpProg_spec (by decide : regT2_0 ≠ regT2_1) (.reg regT)
    (forUpProg regT2_2 regT2_3 (.reg regT) innerBody) s₀ InvOut (26 * t + 10)
    ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ => by simp, fun r hr => by
      simp [RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega : r ≠ regT2_0),
        RAMState.setReg_regs_ne _ (by have : regT2_1 = 126 := rfl; omega : r ≠ regT2_1)]⟩
    (fun i u hi_lt hiI hiL ⟨hDone, hArr, hReg⟩ => by
      have hit : i < t := by simpa [hT] using hi_lt
      have huT : u.regs regT = t := (hReg regT (by decide)).trans hT
      have huBi : u.regs regBitsB2 = s₀.regs regBitsB2 := hReg regBitsB2 (by decide)
      let InvIn (j : ℕ) (st : RAMState) : Prop :=
        (∀ i₀ j₀ : Fin t, i₀.val < i → st.arrs arrL (i₀.val * t + j₀.val) = L i₀ j₀) ∧
        (∀ j₀ : Fin t, j₀.val < j → st.arrs arrL (i * t + j₀.val) = L ⟨i, hit⟩ j₀) ∧
        (∀ a, a ≠ arrL → st.arrs a = s₀.arrs a) ∧
        (∀ r, (r < 125 ∨ r = regT2_0 ∨ r = regT2_1) → st.regs r = u.regs r)
      have hIn := forUpProg_spec (by decide : regT2_2 ≠ regT2_3) (.reg regT) innerBody u InvIn 19
        ⟨by simpa using hDone, fun _ h => absurd h (Nat.not_lt_zero _), by simpa using hArr,
         fun r hr => by
          have h2 : r ≠ regT2_2 := by
            have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_2 = 127 := rfl
            rcases hr with h | h | h <;> omega
          have h3 : r ≠ regT2_3 := by
            have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl; have : regT2_3 = 128 := rfl
            rcases hr with h | h | h <;> omega
          simp [RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h3]⟩
        (fun j st hj_lt hjI hjL ⟨hPrev, hCur, hIArr, hIReg⟩ => by
          have hjt : j < t := by simpa [huT] using hj_lt
          have hst0 : st.regs regT2_0 = i := (hIReg regT2_0 (Or.inr (Or.inl rfl))).trans hiI
          have hstT : st.regs regT = t := (hIReg regT (Or.inl (by decide))).trans huT
          have hstBi : st.regs regBitsB2 = s₀.regs regBitsB2 :=
            (hIReg regBitsB2 (Or.inl (by decide))).trans huBi
          have hidx_ne : ∀ (i₀ j₀ : Fin t), i₀.val < i → i₀.val * t + j₀.val ≠ i * t + j := by
            intro i₀ j₀ hi₀ heq
            have h1 : i₀.val * t + j₀.val < (i₀.val + 1) * t := by
              have : (i₀.val + 1) * t = i₀.val * t + t := by ring
              omega
            have h2 : (i₀.val + 1) * t ≤ i * t := Nat.mul_le_mul_right t (by omega)
            omega
          by_cases hji : j < i
          · have hflat : st.arrs arrLFlat (i * s₀.regs regBitsB2 + j) = L ⟨i, hit⟩ ⟨j, hjt⟩ := by
              rw [congrFun (hIArr arrLFlat (by decide)) _]
              exact hLF ⟨i, hit⟩ ⟨j, hjt⟩ hji
            have hstep : innerBody.execPure st =
                (st.setArr arrL (i * t + j) (L ⟨i, hit⟩ ⟨j, hjt⟩), 15) := by
              simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                RAMExpr.eval_mul, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
                RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_lt, hjI,
                hst0, hji, ↓reduceIte, ite_one_ne_zero, hstT, hstBi, hflat]
            rw [hstep]; dsimp only
            refine ⟨by simp [hjI], by simp [hjL],
              ⟨fun i₀ j₀ hi₀ => by
                 simp only [RAMState.setReg_arrs]
                 rw [RAMState.setArr_arrs_ne_idx _ _ (hidx_ne i₀ j₀ hi₀)]
                 exact hPrev i₀ j₀ hi₀,
               fun j₀ hj₀ => by
                 simp only [RAMState.setReg_arrs]
                 by_cases hjeq : j₀.val = j
                 · have : j₀ = ⟨j, hjt⟩ := Fin.ext hjeq
                   subst this; rw [RAMState.setArr_arrs_same]
                 · rw [RAMState.setArr_arrs_ne_idx _ _ (by omega)]; exact hCur j₀ (by omega),
               fun a ha => by
                 ext k; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha]
                 exact congrFun (hIArr a ha) k,
               fun r hr => by
                 have h2 : r ≠ regT2_2 := by
                   have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl
                   have : regT2_2 = 127 := rfl
                   rcases hr with h | h | h <;> omega
                 rw [RAMState.setReg_regs_ne _ h2, RAMState.setArr_regs]; exact hIReg r hr⟩,
              by omega⟩
          · have hzero : L ⟨i, hit⟩ ⟨j, hjt⟩ = 0 :=
              hLzero ⟨i, hit⟩ ⟨j, hjt⟩ (by change i ≤ j; omega)
            have hstep : innerBody.execPure st = (st.setArr arrL (i * t + j) 0, 10) := by
              simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                RAMExpr.eval_mul, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
                RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_lt, hjI,
                hst0, hji, ↓reduceIte, ite_zero_ne_zero, hstT]
            rw [hstep]; dsimp only
            refine ⟨by simp [hjI], by simp [hjL],
              ⟨fun i₀ j₀ hi₀ => by
                 simp only [RAMState.setReg_arrs]
                 rw [RAMState.setArr_arrs_ne_idx _ _ (hidx_ne i₀ j₀ hi₀)]
                 exact hPrev i₀ j₀ hi₀,
               fun j₀ hj₀ => by
                 simp only [RAMState.setReg_arrs]
                 by_cases hjeq : j₀.val = j
                 · have : j₀ = ⟨j, hjt⟩ := Fin.ext hjeq
                   subst this; rw [RAMState.setArr_arrs_same, hzero]
                 · rw [RAMState.setArr_arrs_ne_idx _ _ (by omega)]; exact hCur j₀ (by omega),
               fun a ha => by
                 ext k; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha]
                 exact congrFun (hIArr a ha) k,
               fun r hr => by
                 have h2 : r ≠ regT2_2 := by
                   have : regT2_0 = 125 := rfl; have : regT2_1 = 126 := rfl
                   have : regT2_2 = 127 := rfl
                   rcases hr with h | h | h <;> omega
                 rw [RAMState.setReg_regs_ne _ h2, RAMState.setArr_regs]; exact hIReg r hr⟩,
              by omega⟩)
      have hevIn : RAMExpr.eval u (.reg regT) = t := huT
      rw [hevIn] at hIn
      obtain ⟨_, _, ⟨hP1, hP2, hPA, hPR⟩, hPc⟩ := hIn
      refine ⟨(hPR regT2_0 (Or.inr (Or.inl rfl))).trans hiI,
        (hPR regT2_1 (Or.inr (Or.inr rfl))).trans hiL,
        ⟨fun i₀ j₀ hi₀ => by
           simp only [RAMState.setReg_arrs]
           by_cases hieq : i₀.val = i
           · have : i₀ = ⟨i, hit⟩ := Fin.ext hieq
             subst this; exact hP2 j₀ j₀.isLt
           · exact hP1 i₀ j₀ (by omega),
         fun a ha => by simp only [RAMState.setReg_arrs]; exact hPA a ha,
         fun r hr => by
           rw [RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega : r ≠ regT2_0)]
           exact (hPR r (Or.inl hr)).trans (hReg r hr)⟩,
        by have hc := hPc; simp only [RAMExpr.cost_reg] at hc; omega⟩)
  have hevOut : RAMExpr.eval s₀ (.reg regT) = t := hT
  rw [hevOut] at hOut
  obtain ⟨_, _, ⟨hLfin, hAfin, hRfin⟩, hCfin⟩ := hOut
  refine ⟨⟨(hRfin regT (by decide)).trans hT,
      fun i => (congrFun (hAfin arrK (by decide)) i.val).trans (hK i),
      fun i j => hLfin i j i.isLt⟩,
    hAfin, hRfin, ?_⟩
  have hc : (packLFlatToLProg.execPure s₀).2 ≤ 1 + 6 + t * (26 * t + 10 + 7) := by
    simpa [packLFlatToLProg] using hCfin
  have hmul : t * (26 * t + 10 + 7) = 26 * t * t + 17 * t := by ring
  have hle : 26 * t * t ≤ 35 * t * t := Nat.mul_le_mul_right t (by omega)
  omega

end Papers.arxiv_2606_23162
