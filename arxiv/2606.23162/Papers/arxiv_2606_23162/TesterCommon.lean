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

public import Papers.arxiv_2606_23162.Defs
public import Papers.arxiv_2606_23162.GeneratorsFSBounds
public import Papers.arxiv_2606_23162.GeneratorsPSRadix
public import Papers.arxiv_2606_23162.HandleOracle
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Oracle RAM Tester Primitives and Mixed-Radix Bridges

Provides the shared mathematical bridges and cost-enforced Oracle RAM subroutines used by both
Algorithm 1 (`TestersOneSided.lean`) and Algorithm 2 (`TestersTwoSided.lean`):

* `monomialCodeEquiv`: explicit mixed-radix bijection `MonomialGroup K L hK ≃ Fin (∏ i, K i)`
  bridging `evalHom` with `mixedRadixProd`.
* `one_sub_pow_le_inv_one_add`: elementary Bernoulli amplification bound
  `(1 - p)^R ≤ 1 / (1 + R * p)`.
* `OSValid` and `checkOSProg n`: pure `O((log n)²)` RAM verifier of conditions `OS1`–`OS2` /
  `OS1R`–`OS2R` (`main.tex:273-277, 342-346`).
* `findIdProg n`: deterministic `O(log n)` FS-RAM routine computing the candidate identity handle
  `a₀^{K₀}` (or `0` when `t = 0`).
* `decodeCodeProg` and `encodeCodeProg`: pure `O(log n)` mixed-radix code-to-exponent converters.

## Main definitions

* `monomialCodeEquiv`, `OSValid`, `checkOSProg`, `findIdProg`, `decodeCodeProg`, `encodeCodeProg`.

## Main results

* `evalHom_monomialCodeEquiv_symm`, `one_sub_pow_le_inv_one_add`.
* `checkOSProg_spec`, `findIdProg_bounds`, `findIdProg_spec`.
* `decodeCodeProg_spec`, `encodeCodeProg_spec`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Mixed-Radix Bijection on `MonomialGroup` and Amplification Bounds -/

/-- `mixedRadixDigit` depends only on `rad` at indices `≤ j`. -/
theorem mixedRadixDigit_congr {rad₁ rad₂ : ℕ → ℕ} {code j : ℕ}
    (h : ∀ i ≤ j, rad₁ i = rad₂ i) :
    mixedRadixDigit rad₁ code j = mixedRadixDigit rad₂ code j := by
  simp only [mixedRadixDigit_eq]
  rw [Finset.prod_congr rfl fun i hi => h i (le_of_lt (Finset.mem_range.mp hi)), h j le_rfl]

/-- `mixedRadixEncode` depends only on `rad` and `d` at indices `< m`. -/
theorem mixedRadixEncode_congr {rad₁ rad₂ d₁ d₂ : ℕ → ℕ} {m : ℕ}
    (hr : ∀ i < m, rad₁ i = rad₂ i) (hd : ∀ i < m, d₁ i = d₂ i) :
    mixedRadixEncode rad₁ d₁ m = mixedRadixEncode rad₂ d₂ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [mixedRadixEncode_succ, hd k (by omega),
      Finset.prod_congr rfl fun i hi =>
        hr i (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self k)),
      ih (fun i hi => hr i (by omega)) (fun i hi => hd i (by omega))]

/-- Re-encoding the mixed-radix digits of any `code < ∏_{i < m} rad i` recovers `code`. -/
theorem mixedRadixEncode_digit {rad : ℕ → ℕ} {m code : ℕ}
    (hrad : ∀ i < m, 0 < rad i) (hcode : code < ∏ i ∈ Finset.range m, rad i) :
    mixedRadixEncode rad (mixedRadixDigit rad code) m = code := by
  induction m generalizing code with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.lt_one_iff] at hcode
    subst hcode; rfl
  | succ k ih =>
    rw [Finset.prod_range_succ] at hcode
    set Pk := ∏ i ∈ Finset.range k, rad i
    have hPk_pos : 0 < Pk :=
      Finset.prod_pos fun i hi => hrad i (by have := Finset.mem_range.mp hi; omega)
    have hq_lt : code / Pk < rad k :=
      (Nat.div_lt_iff_lt_mul hPk_pos).mpr (by rw [mul_comm]; exact hcode)
    have hr_lt : code % Pk < Pk := Nat.mod_lt code hPk_pos
    have hsplit : (code / Pk) * Pk + code % Pk = code := by
      have := Nat.div_add_mod code Pk; linarith
    have htop : mixedRadixDigit rad code k = code / Pk := by
      conv_lhs => rw [← hsplit]
      exact mixedRadixDigit_top hr_lt hq_lt
    have hlow : mixedRadixEncode rad (mixedRadixDigit rad code) k =
        mixedRadixEncode rad (mixedRadixDigit rad (code % Pk)) k :=
      mixedRadixEncode_congr (fun _ _ => rfl) fun j hj => by
        conv_lhs => rw [← hsplit]
        exact mixedRadixDigit_add_mul hj fun i hi => hrad i (by omega)
    rw [mixedRadixEncode_succ, htop, hlow, ih (fun i hi => hrad i (by omega)) hr_lt, hsplit]

/-- Explicit mixed-radix bijection `MonomialGroup K L hK ≃ Fin (∏ i, K i)`. -/
def monomialCodeEquiv {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK : ∀ i, 0 < K i) : MonomialGroup K L hK ≃ Fin (∏ i : Fin t, K i) :=
  let rad : ℕ → ℕ := fun i => if h : i < t then K ⟨i, h⟩ else 1
  have hprod : ∏ i ∈ Finset.range t, rad i = ∏ i : Fin t, K i := by
    symm
    calc ∏ i : Fin t, K i = ∏ i : Fin t, rad i.val :=
          Finset.prod_congr rfl fun i _ => by simp [rad, i.isLt]
      _ = ∏ i ∈ Finset.range t, rad i := Fin.prod_univ_eq_prod_range rad t
  { toFun := fun x =>
      ⟨mixedRadixEncode rad (fun i => if h : i < t then (x.exp ⟨i, h⟩).val else 0) t, by
        rw [← hprod]
        exact mixedRadixEncode_lt fun i hi => by simp [rad, hi]⟩
    invFun := fun c =>
      ⟨fun i => ⟨mixedRadixDigit rad c.val i.val, by
        have hpos : 0 < rad i.val := by simp [rad, i.isLt, hK i]
        simpa [rad, i.isLt] using mixedRadixDigit_lt (code := c.val) hpos⟩⟩
    left_inv := fun x => by
      ext i
      dsimp only
      have hdig := mixedRadixDigit_encode (rad := rad)
        (d := fun j => if h : j < t then (x.exp ⟨j, h⟩).val else 0)
        (fun j hj => by simp [rad, hj]) i.isLt
      simpa [i.isLt] using hdig
    right_inv := fun c => by
      apply Fin.ext
      dsimp only
      have heq := mixedRadixEncode_congr (m := t) (rad₁ := rad) (rad₂ := rad)
        (d₁ := fun i => if h : i < t then mixedRadixDigit rad c.val i else 0)
        (d₂ := mixedRadixDigit rad c.val)
        (fun _ _ => rfl) (fun i hi => by split_ifs; rfl)
      rw [heq]
      exact mixedRadixEncode_digit (fun i hi => by simp [rad, hi, hK ⟨i, hi⟩])
        (by rw [hprod]; exact c.isLt) }

/-- Formula for `(monomialCodeEquiv K L hK).symm c` coordinates as mixed-radix digits. -/
theorem monomialCodeEquiv_symm_exp {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK : ∀ i, 0 < K i) (c : Fin (∏ i : Fin t, K i)) (i : Fin t) :
    (((monomialCodeEquiv K L hK).symm c).exp i).val =
      mixedRadixDigit (fun j => if h : j < t then K ⟨j, h⟩ else 1) c.val i.val := by rfl

/-- Formula for `(monomialCodeEquiv K L hK x).val` as `mixedRadixEncode`. -/
theorem monomialCodeEquiv_val {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK : ∀ i, 0 < K i) (x : MonomialGroup K L hK) :
    (monomialCodeEquiv K L hK x).val =
      mixedRadixEncode (fun j => if h : j < t then K ⟨j, h⟩ else 1)
        (fun j => if h : j < t then (x.exp ⟨j, h⟩).val else 0) t := by rfl

/-- `evalHom` composed with `(monomialCodeEquiv K L hK).symm` equals `mixedRadixProd`. -/
theorem evalHom_monomialCodeEquiv_symm {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK : ∀ i, 0 < K i) {G : Type} [CommGroup G] (a : Fin t → G)
    (hrel : ∀ i : Fin t,
      a i ^ K i = ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i), a j ^ L i j)
    (rad : ℕ → ℕ) (gen : ℕ → G)
    (hrad : ∀ i : Fin t, rad i.val = K i) (hgen : ∀ i : Fin t, gen i.val = a i)
    (c : Fin (∏ i : Fin t, K i)) :
    evalHom K L hK a hrel ((monomialCodeEquiv K L hK).symm c) =
      mixedRadixProd rad gen t c.val := by
  rw [evalHom_apply, mixedRadixProd_eq,
    ← Fin.prod_univ_eq_prod_range (fun j => gen j ^ mixedRadixDigit rad c.val j) t]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hgen j, monomialCodeEquiv_symm_exp]
  congr 1
  exact mixedRadixDigit_congr fun i hij => by
    have hit : i < t := by omega
    simp [hit, hrad ⟨i, hit⟩]

/-- Elementary Bernoulli amplification inequality: `(1 - p)^R ≤ 1 / (1 + R * p)` for `0 ≤ p ≤ 1`.
-/
theorem one_sub_pow_le_inv_one_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ) :
    (1 - p) ^ R ≤ 1 / (1 + (R : ℝ) * p) := by
  have hpos : (0 : ℝ) < 1 + (R : ℝ) * p := by positivity
  rw [le_div_iff₀ hpos]
  have hbern : 1 + (R : ℝ) * p ≤ (1 + p) ^ R := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ p) R
    linarith
  have h1mp : 0 ≤ (1 - p) ^ R := pow_nonneg (by linarith) R
  calc (1 - p) ^ R * (1 + (R : ℝ) * p)
      ≤ (1 - p) ^ R * (1 + p) ^ R := mul_le_mul_of_nonneg_left hbern h1mp
    _ = ((1 - p) * (1 + p)) ^ R := (mul_pow _ _ _).symm
    _ ≤ 1 ^ R := by
        refine pow_le_pow_left₀ (by nlinarith) ?_ R
        nlinarith
    _ = 1 := one_pow R

/-- If `2 ≤ R * p` and `0 ≤ p ≤ 1`, then `(1 - p)^R ≤ 1 / 3`. -/
theorem one_sub_pow_le_one_third {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R : ℕ}
    (hR : 2 ≤ (R : ℝ) * p) : (1 - p) ^ R ≤ 1 / 3 := by
  refine (one_sub_pow_le_inv_one_add hp0 hp1 R).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- If `3 ≤ R * p` and `0 ≤ p ≤ 1`, then `(1 - p)^R ≤ 1 / 4`. -/
theorem one_sub_pow_le_one_fourth {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R : ℕ}
    (hR : 3 ≤ (R : ℝ) * p) : (1 - p) ^ R ≤ 1 / 4 := by
  refine (one_sub_pow_le_inv_one_add hp0 hp1 R).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-! ### Shared Tester RAM Layout (`arr ≥ 40`, `reg ≥ 150`) -/

/-- Array storing the full `Ψ : Fin n → Fin n` table in Algorithm 1. -/
abbrev arrPsi : ℕ := 40
/-- Auxiliary value array passed to `buildRadixTableProg` in Algorithm 1. -/
abbrev arrPsiIdx : ℕ := 41
/-- Bijectivity mark array `seen[0..n-1]` in Algorithm 1. -/
abbrev arrSeen : ℕ := 42
/-- Collision-sample keys `Ψ(c_k)` in Algorithm 2. -/
abbrev arrColK : ℕ := 43
/-- Collision-sample codes `c_k` in Algorithm 2. -/
abbrev arrColV : ℕ := 44
/-- Scratch key array for `mergeSortProg` in Algorithm 2. -/
abbrev arrColTK : ℕ := 45
/-- Scratch value array for `mergeSortProg` in Algorithm 2. -/
abbrev arrColTV : ℕ := 46

/-- Output length register `< 125` passed to `buildRadixTableProg` in Algorithm 1. -/
abbrev regPsiLen : ℕ := 120
/-- Result flag of `checkOSProg` (`1` iff `OS1`–`OS2` hold). -/
abbrev regOSOk : ℕ := 150
/-- Running product `∏ K[i]` inside `checkOSProg`. -/
abbrev regOSProd : ℕ := 151
/-- Outer loop index in `checkOSProg`. -/
abbrev regOSI : ℕ := 152
/-- Outer loop limit in `checkOSProg`. -/
abbrev regOSILim : ℕ := 153
/-- Inner loop index in `checkOSProg`. -/
abbrev regOSJ : ℕ := 154
/-- Inner loop limit in `checkOSProg`. -/
abbrev regOSJLim : ℕ := 155
/-- Scratch register caching `arrK[i]` in `checkOSProg`. -/
abbrev regOSKi : ℕ := 156

/-- Running accept flag (`1` while all tester checks pass) in Algorithms 1 and 2. -/
abbrev regTestAcc : ℕ := 160
/-- Candidate identity handle computed by `findIdProg`. -/
abbrev regTestId : ℕ := 161
/-- Scratch remainder register in `decodeCodeProg`. -/
abbrev regCodeRem : ℕ := 162
/-- Loop index in `decodeCodeProg` / `encodeCodeProg`. -/
abbrev regCodeI : ℕ := 163
/-- Loop limit in `decodeCodeProg` / `encodeCodeProg`. -/
abbrev regCodeILim : ℕ := 164
/-- Running mixed-radix stride in `encodeCodeProg`. -/
abbrev regCodeStride : ℕ := 165
/-- Running encoded code accumulator in `encodeCodeProg`. -/
abbrev regCodeAcc : ℕ := 166

/-- Loop index in `evalPsiProg`. -/
abbrev regPsiI : ℕ := 167
/-- Loop limit in `evalPsiProg`. -/
abbrev regPsiILim : ℕ := 168
/-- Running code remainder in `evalPsiProg`. -/
abbrev regPsiRem : ℕ := 169
/-- Running product accumulator in `evalPsiProg`. -/
abbrev regPsiAcc : ℕ := 170
/-- Base register for `ramPowProg` in `findIdProg` / `evalPsiProg`. -/
abbrev regPsiBase : ℕ := 171
/-- Exponent register for `ramPowProg` in `findIdProg` / `evalPsiProg`. -/
abbrev regPsiExp : ℕ := 172
/-- Bit-length register for `ramPowProg` in `findIdProg` / `evalPsiProg`. -/
abbrev regPsiBits : ℕ := 173
/-- Current power register for `ramPowProg` in `findIdProg` / `evalPsiProg`. -/
abbrev regPsiCur : ℕ := 174
/-- Remaining exponent register for `ramPowProg` in `findIdProg` / `evalPsiProg`. -/
abbrev regPsiE : ℕ := 175
/-- Inner bit-loop index for `ramPowProg` in `findIdProg` / `evalPsiProg`. -/
abbrev regPsiPI : ℕ := 176
/-- Inner bit-loop limit for `ramPowProg` in `findIdProg` / `evalPsiProg`. -/
abbrev regPsiPLim : ℕ := 177
/-- Temporary output register for `ramPowProg` in `evalPsiProg`. -/
abbrev regPsiTmp : ℕ := 178

/-- Homomorphism trial loop index. -/
abbrev regTrialI : ℕ := 180
/-- Homomorphism trial loop limit. -/
abbrev regTrialLim : ℕ := 181
/-- Random mixed-radix code `u` in a homomorphism trial. -/
abbrev regU : ℕ := 182
/-- Random mixed-radix code `v` in a homomorphism trial. -/
abbrev regV : ℕ := 183
/-- Product code `w = u * v` in a homomorphism trial. -/
abbrev regW : ℕ := 184
/-- Oracle product `op (Ψ u) (Ψ v)` in a homomorphism trial. -/
abbrev regProd : ℕ := 185
/-- Evaluated `Ψ u` in a sublinear homomorphism trial. -/
abbrev regPsiU : ℕ := 186
/-- Evaluated `Ψ v` in a sublinear homomorphism trial. -/
abbrev regPsiV : ℕ := 187
/-- Evaluated `Ψ w` in a sublinear homomorphism trial. -/
abbrev regPsiW : ℕ := 188

/-- Collision-test loop index. -/
abbrev regColI : ℕ := 190
/-- Collision-test loop limit. -/
abbrev regColLim : ℕ := 191
/-- Drawn mixed-radix code `c_k` in collision test. -/
abbrev regColC : ℕ := 192
/-- Evaluated `Ψ(c_k)` in collision test. -/
abbrev regColV : ℕ := 193

/-! ### Verifying Conditions `OS1`–`OS2` (`checkOSProg`) -/

/-- Semantic predicate for conditions `OS1`–`OS2` (`main.tex:273-277, 342-346`) on a RAM state `s`
for size `n`: `t ≤ log₂ n`, `K[i] ≥ 2`, `∏_{i < t} K[i] = n`, strictly lower-triangular
`L[i*t+j] < K[j]` (`j < i`) and `0` for `j ≥ i`, and valid generator handles `arrGen[i] < n`. -/
@[expose]
def OSValid (n : ℕ) (s : RAMState) : Prop :=
  s.regs regT ≤ Nat.log 2 n ∧
  (∀ i < s.regs regT, 2 ≤ s.arrs arrK i) ∧
  (∏ i ∈ Finset.range (s.regs regT), s.arrs arrK i) = n ∧
  (∀ i < s.regs regT, ∀ j < i, s.arrs arrL (i * s.regs regT + j) < s.arrs arrK j) ∧
  (∀ i < s.regs regT, ∀ j < s.regs regT, i ≤ j → s.arrs arrL (i * s.regs regT + j) = 0) ∧
  (∀ i < s.regs regT, s.arrs arrGen i < n)

/-- Extract typed `K`, `L`, `a` and `RAMHasKL K L s` from `OSValid n s`. -/
theorem OSValid.toData {n : ℕ} {s : RAMState} (h : OSValid n s) :
    let t := s.regs regT
    let K : Fin t → ℕ := fun i => s.arrs arrK i.val
    let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
    let a : Fin t → Fin n := fun i => ⟨s.arrs arrGen i.val, h.2.2.2.2.2 i.val i.isLt⟩
    t ≤ Nat.log 2 n ∧
    (∀ i, 2 ≤ K i) ∧
    (∏ i : Fin t, K i) = n ∧
    RAMHasKL K L s ∧
    (∀ i, s.arrs arrGen i.val = (a i).val) := by
  refine ⟨h.1, fun i => h.2.1 i.val i.isLt, ?_, ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩,
    fun _ => rfl⟩
  rw [← h.2.2.1, Fin.prod_univ_eq_prod_range (fun j => s.arrs arrK j) (s.regs regT)]

private def checkOSInnerBody : RAMStmt :=
  .ite (.lt (.reg regOSJ) (.reg regOSI))
    (.ite (.lt (.load arrL (.add (.mul (.reg regOSI) (.reg regT)) (.reg regOSJ)))
        (.load arrK (.reg regOSJ)))
      .skip
      (.assign regOSOk (.const 0)))
    (.ite (.eq (.load arrL (.add (.mul (.reg regOSI) (.reg regT)) (.reg regOSJ))) (.const 0))
      .skip
      (.assign regOSOk (.const 0)))

private def checkOSPre (n : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regOSKi (.load arrK (.reg regOSI)),
      .ite (.lt (.const 1) (.reg regOSKi)) .skip (.assign regOSOk (.const 0)),
      .ite (.lt (.load arrGen (.reg regOSI)) (.const n)) .skip (.assign regOSOk (.const 0)),
      .ite (.lt (.reg regOSProd) (.const (n + 1)))
        (.assign regOSProd (.mul (.reg regOSProd) (.reg regOSKi)))
        (.assign regOSOk (.const 0)) ]

private def checkOSOuterBody (n : ℕ) : RAMStmt :=
  .seq (checkOSPre n) (forUpProg regOSJ regOSJLim (.reg regT) checkOSInnerBody)

/-- Pure `RAMStmt` verifying `OSValid n s` (`OS1`–`OS2` / `OS1R`–`OS2R`) in `O((log n)²)` RAM
steps, writing `1` to `regOSOk` iff all conditions hold (`0` otherwise). Preserves all arrays and
all registers outside `150..156`. -/
def checkOSProg (n : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regOSOk (.const 1),
      .assign regOSProd (.const 1),
      .ite (.lt (.reg regT) (.const (Nat.log 2 n + 1)))
        (ramSeq
          [ forUpProg regOSI regOSILim (.reg regT) (checkOSOuterBody n),
            .ite (.eq (.reg regOSProd) (.const n)) .skip (.assign regOSOk (.const 0)) ])
        (.assign regOSOk (.const 0)) ]

/-- `checkOSProg n` is a pure deterministic `RAMStmt`. -/
theorem checkOSProg_isPure (n : ℕ) : (checkOSProg n).IsPure :=
  ⟨trivial, trivial,
    ⟨forUpProg_isPure ⟨⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
      forUpProg_isPure ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
     ⟨trivial, trivial⟩⟩,
    trivial⟩

private theorem checkOSPre_stepB (i : ℕ) (s₀ uA : RAMState)
    (hI : uA.regs regOSI = i) (hOk : uA.regs regOSOk = 0 ∨ uA.regs regOSOk = 1)
    (hKi : uA.regs regOSKi = s₀.arrs arrK i) (hArr : uA.arrs = s₀.arrs)
    (hReg : ∀ r, (r < 150 ∨ 157 ≤ r) → uA.regs r = s₀.regs r) :
    let r := (RAMStmt.ite (.lt (.const 1) (.reg regOSKi)) .skip
      (.assign regOSOk (.const 0))).execPure uA
    (r.1.regs regOSOk = 0 ∨ r.1.regs regOSOk = 1) ∧
    r.1.regs regOSI = i ∧ r.1.regs regOSILim = uA.regs regOSILim ∧
    r.1.regs regOSKi = s₀.arrs arrK i ∧ r.1.regs regOSProd = uA.regs regOSProd ∧
    r.1.arrs = s₀.arrs ∧ (∀ r', (r' < 150 ∨ 157 ≤ r') → r.1.regs r' = s₀.regs r') ∧
    (r.1.regs regOSOk = 1 ↔ uA.regs regOSOk = 1 ∧ 2 ≤ s₀.arrs arrK i) ∧ r.2 ≤ 6 := by
  by_cases hk : 1 < s₀.arrs arrK i
  · have heq : (RAMStmt.ite (.lt (.const 1) (.reg regOSKi)) .skip
        (.assign regOSOk (.const 0))).execPure uA = (uA, 4) := by
      simp [hKi, hk]
    rw [heq]; dsimp only
    exact ⟨hOk, hI, rfl, hKi, rfl, hArr, hReg, by simp [show 2 ≤ s₀.arrs arrK i by omega], by omega⟩
  · have heq : (RAMStmt.ite (.lt (.const 1) (.reg regOSKi)) .skip
        (.assign regOSOk (.const 0))).execPure uA = (uA.setReg regOSOk 0, 5) := by
      simp [hKi, hk]
    rw [heq]; dsimp only
    refine ⟨Or.inl (by simp), by simp [regOSI, regOSOk, hI], by simp [regOSILim, regOSOk],
      by simp [regOSKi, regOSOk, hKi], by simp [regOSProd, regOSOk], by simp [hArr],
      fun r' hr' => by rw [RAMState.setReg_regs_ne _ (by unfold regOSOk; omega)]; exact hReg r' hr',
      by simp [show ¬ 2 ≤ s₀.arrs arrK i by omega], by omega⟩

private theorem checkOSPre_stepC (n i : ℕ) (s₀ uB : RAMState)
    (hI : uB.regs regOSI = i) (hOk : uB.regs regOSOk = 0 ∨ uB.regs regOSOk = 1)
    (hKi : uB.regs regOSKi = s₀.arrs arrK i) (hArr : uB.arrs = s₀.arrs)
    (hReg : ∀ r, (r < 150 ∨ 157 ≤ r) → uB.regs r = s₀.regs r) :
    let r := (RAMStmt.ite (.lt (.load arrGen (.reg regOSI)) (.const n)) .skip
      (.assign regOSOk (.const 0))).execPure uB
    (r.1.regs regOSOk = 0 ∨ r.1.regs regOSOk = 1) ∧
    r.1.regs regOSI = i ∧ r.1.regs regOSILim = uB.regs regOSILim ∧
    r.1.regs regOSKi = s₀.arrs arrK i ∧ r.1.regs regOSProd = uB.regs regOSProd ∧
    r.1.arrs = s₀.arrs ∧ (∀ r', (r' < 150 ∨ 157 ≤ r') → r.1.regs r' = s₀.regs r') ∧
    (r.1.regs regOSOk = 1 ↔ uB.regs regOSOk = 1 ∧ s₀.arrs arrGen i < n) ∧ r.2 ≤ 7 := by
  by_cases hg : s₀.arrs arrGen i < n
  · have heq : (RAMStmt.ite (.lt (.load arrGen (.reg regOSI)) (.const n)) .skip
        (.assign regOSOk (.const 0))).execPure uB = (uB, 5) := by
      simp [hI, hArr, hg]
    rw [heq]; dsimp only
    exact ⟨hOk, hI, rfl, hKi, rfl, hArr, hReg, by simp [hg], by omega⟩
  · have heq : (RAMStmt.ite (.lt (.load arrGen (.reg regOSI)) (.const n)) .skip
        (.assign regOSOk (.const 0))).execPure uB = (uB.setReg regOSOk 0, 6) := by
      simp [hI, hArr, hg]
    rw [heq]; dsimp only
    refine ⟨Or.inl (by simp), by simp [regOSI, regOSOk, hI], by simp [regOSILim, regOSOk],
      by simp [regOSKi, regOSOk, hKi], by simp [regOSProd, regOSOk], by simp [hArr],
      fun r' hr' => by rw [RAMState.setReg_regs_ne _ (by unfold regOSOk; omega)]; exact hReg r' hr',
      by simp [hg], by omega⟩

private theorem checkOSPre_stepD (n i : ℕ) (s₀ uC : RAMState)
    (hI : uC.regs regOSI = i) (hOk : uC.regs regOSOk = 0 ∨ uC.regs regOSOk = 1)
    (hKi : uC.regs regOSKi = s₀.arrs arrK i) (hArr : uC.arrs = s₀.arrs)
    (hReg : ∀ r, (r < 150 ∨ 157 ≤ r) → uC.regs r = s₀.regs r) :
    let r := (RAMStmt.ite (.lt (.reg regOSProd) (.const (n + 1)))
      (.assign regOSProd (.mul (.reg regOSProd) (.reg regOSKi)))
      (.assign regOSOk (.const 0))).execPure uC
    (r.1.regs regOSOk = 0 ∨ r.1.regs regOSOk = 1) ∧
    r.1.regs regOSI = i ∧ r.1.regs regOSILim = uC.regs regOSILim ∧
    r.1.arrs = s₀.arrs ∧ (∀ r', (r' < 150 ∨ 157 ≤ r') → r.1.regs r' = s₀.regs r') ∧
    (r.1.regs regOSOk = 1 ↔ uC.regs regOSOk = 1 ∧ uC.regs regOSProd ≤ n) ∧
    (r.1.regs regOSOk = 1 → r.1.regs regOSProd = uC.regs regOSProd * s₀.arrs arrK i) ∧
    r.2 ≤ 8 := by
  by_cases hp : uC.regs regOSProd < n + 1
  · have heq : (RAMStmt.ite (.lt (.reg regOSProd) (.const (n + 1)))
        (.assign regOSProd (.mul (.reg regOSProd) (.reg regOSKi)))
        (.assign regOSOk (.const 0))).execPure uC =
        (uC.setReg regOSProd (uC.regs regOSProd * s₀.arrs arrK i), 7) := by
      simp [hKi, hp]
    rw [heq]; dsimp only
    refine ⟨by simpa [regOSOk, regOSProd] using hOk, by simp [regOSI, regOSProd, hI],
      by simp [regOSILim, regOSProd], by simp [hArr],
      fun r' hr' => by
        rw [RAMState.setReg_regs_ne _ (by unfold regOSProd; omega)]; exact hReg r' hr',
      by simp [regOSOk, regOSProd, show uC.regs regOSProd ≤ n by omega],
      fun _ => by simp, by omega⟩
  · have heq : (RAMStmt.ite (.lt (.reg regOSProd) (.const (n + 1)))
        (.assign regOSProd (.mul (.reg regOSProd) (.reg regOSKi)))
        (.assign regOSOk (.const 0))).execPure uC = (uC.setReg regOSOk 0, 5) := by
      simp [hp]
    rw [heq]; dsimp only
    refine ⟨Or.inl (by simp), by simp [regOSI, regOSOk, hI], by simp [regOSILim, regOSOk],
      by simp [hArr],
      fun r' hr' => by rw [RAMState.setReg_regs_ne _ (by unfold regOSOk; omega)]; exact hReg r' hr',
      by simp [show ¬ uC.regs regOSProd ≤ n by omega], fun h => by simp at h, by omega⟩

private theorem checkOSPre_spec (n i : ℕ) (s₀ u : RAMState)
    (hI : u.regs regOSI = i) (hu01 : u.regs regOSOk = 0 ∨ u.regs regOSOk = 1)
    (huArr : u.arrs = s₀.arrs)
    (huReg : ∀ r, (r < 150 ∨ 157 ≤ r) → u.regs r = s₀.regs r) :
    let r1 := (checkOSPre n).execPure u
    (r1.1.regs regOSOk = 0 ∨ r1.1.regs regOSOk = 1) ∧
    r1.1.regs regOSI = i ∧ r1.1.regs regOSILim = u.regs regOSILim ∧
    r1.1.arrs = s₀.arrs ∧
    (∀ r, (r < 150 ∨ 157 ≤ r) → r1.1.regs r = s₀.regs r) ∧
    (r1.1.regs regOSOk = 1 ↔ u.regs regOSOk = 1 ∧ 2 ≤ s₀.arrs arrK i ∧
      s₀.arrs arrGen i < n ∧ u.regs regOSProd ≤ n) ∧
    (r1.1.regs regOSOk = 1 → r1.1.regs regOSProd = u.regs regOSProd * s₀.arrs arrK i) ∧
    r1.2 ≤ 30 := by
  let stA := RAMStmt.assign regOSKi (.load arrK (.reg regOSI))
  let stB := RAMStmt.ite (.lt (.const 1) (.reg regOSKi)) .skip (.assign regOSOk (.const 0))
  let stC := RAMStmt.ite (.lt (.load arrGen (.reg regOSI)) (.const n)) .skip
    (.assign regOSOk (.const 0))
  let stD := RAMStmt.ite (.lt (.reg regOSProd) (.const (n + 1)))
    (.assign regOSProd (.mul (.reg regOSProd) (.reg regOSKi))) (.assign regOSOk (.const 0))
  have hA : stA.execPure u = (u.setReg regOSKi (s₀.arrs arrK i), 3) := by
    simp [stA, huArr, hI]
  set uA := u.setReg regOSKi (s₀.arrs arrK i)
  have hB := checkOSPre_stepB i s₀ uA (by simp [uA, regOSI, regOSKi, hI])
    (by simpa [uA, regOSOk, regOSKi] using hu01) (by simp [uA]) (by simp [uA, huArr])
    (fun r hr => by rw [RAMState.setReg_regs_ne _ (by unfold regOSKi; omega)]; exact huReg r hr)
  set rB := stB.execPure uA
  have hC := checkOSPre_stepC n i s₀ rB.1 hB.2.1 hB.1 hB.2.2.2.1 hB.2.2.2.2.2.1
    hB.2.2.2.2.2.2.1
  set rC := stC.execPure rB.1
  have hD := checkOSPre_stepD n i s₀ rC.1 hC.2.1 hC.1 hC.2.2.2.1 hC.2.2.2.2.2.1
    hC.2.2.2.2.2.2.1
  set rD := stD.execPure rC.1
  have hseq : (checkOSPre n).execPure u = (rD.1, 3 + (rB.2 + (rC.2 + rD.2))) := by
    have hEqSeq : ∀ a b st, (RAMStmt.seq a b).execPure st =
        let x := a.execPure st; let y := b.execPure x.1; (y.1, x.2 + y.2) :=
      fun _ _ _ => rfl
    change (stA.seq (stB.seq (stC.seq stD))).execPure u = _
    rw [hEqSeq, hA]; dsimp only
    rw [hEqSeq]; dsimp only
    rw [hEqSeq]
  have hProdEq : rC.1.regs regOSProd = u.regs regOSProd := by
    rw [hC.2.2.2.2.1, hB.2.2.2.2.1]; simp [uA, regOSProd, regOSKi]
  have hLimEq : rC.1.regs regOSILim = u.regs regOSILim := by
    rw [hC.2.2.1, hB.2.2.1]; simp [uA, regOSILim, regOSKi]
  have hOkEq : uA.regs regOSOk = u.regs regOSOk := by simp [uA, regOSOk, regOSKi]
  rw [hseq]; dsimp only
  refine ⟨hD.1, hD.2.1, hD.2.2.1.trans hLimEq, hD.2.2.2.1, hD.2.2.2.2.1, ?_,
    fun h => by rw [hD.2.2.2.2.2.2.1 h, hProdEq], by omega⟩
  rw [hD.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hOkEq, hProdEq]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

/-- Specification of `checkOSProg n`: `regOSOk = 1 ↔ OSValid n s` (with `regOSOk ∈ {0, 1}`),
preserves all arrays and all registers outside `150..156`, and runs in at most
`50 * (Nat.log 2 n + 1)² + 40` RAM steps on every input state `s`. -/
theorem checkOSProg_spec (n : ℕ) (s₀ : RAMState) :
    let res := (checkOSProg n).execPure s₀
    (res.1.regs regOSOk = 0 ∨ res.1.regs regOSOk = 1) ∧
    (res.1.regs regOSOk = 1 ↔ OSValid n s₀) ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r, (r < 150 ∨ 157 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 50 * (Nat.log 2 n + 1) ^ 2 + 40 := by
  set t := s₀.regs regT
  set B := Nat.log 2 n
  set s1 := (s₀.setReg regOSOk 1).setReg regOSProd 1
  have hs1T : s1.regs regT = t := by simp [s1, regOSOk, regOSProd, t]
  have hCondEq : (RAMExpr.lt (.reg regT) (.const (B + 1))).eval s1 =
      if t < B + 1 then 1 else 0 := by
    simp [hs1T]
  by_cases ht : t ≤ B
  · have htl : t < B + 1 := by omega
    let RowOK (i : ℕ) : Prop :=
      2 ≤ s₀.arrs arrK i ∧ s₀.arrs arrGen i < n ∧
      (∀ j < i, s₀.arrs arrL (i * t + j) < s₀.arrs arrK j) ∧
      (∀ j < t, i ≤ j → s₀.arrs arrL (i * t + j) = 0)
    let OuterInv (m : ℕ) (u : RAMState) : Prop :=
      (u.regs regOSOk = 0 ∨ u.regs regOSOk = 1) ∧
      u.arrs = s₀.arrs ∧
      (∀ r, (r < 150 ∨ 157 ≤ r) → u.regs r = s₀.regs r) ∧
      (u.regs regOSOk = 1 ↔
        (∀ i < m, RowOK i) ∧
        (∀ i < m, (∏ k ∈ Finset.range i, s₀.arrs arrK k) ≤ n)) ∧
      (u.regs regOSOk = 1 → u.regs regOSProd = ∏ k ∈ Finset.range m, s₀.arrs arrK k)
    have hOut := forUpProg_spec (by decide : regOSI ≠ regOSILim) (.reg regT) (checkOSOuterBody n) s1
      OuterInv (35 * t + 38)
      ⟨Or.inr (by simp [s1, regOSOk, regOSProd, regOSI, regOSILim]),
       by simp [s1],
       fun r hr => by
         have h1 : r ≠ regOSI := by dsimp [regOSI]; omega
         have h2 : r ≠ regOSILim := by dsimp [regOSILim]; omega
         have h3 : r ≠ regOSProd := by dsimp [regOSProd]; omega
         have h4 : r ≠ regOSOk := by dsimp [regOSOk]; omega
         simp [s1, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2,
           RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h4],
       ⟨fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _),
         fun _ h => absurd h (Nat.not_lt_zero _)⟩,
        fun _ => by simp [s1, regOSOk, regOSProd, regOSI, regOSILim]⟩,
       fun _ => by simp [s1, regOSProd, regOSI, regOSILim]⟩
      (fun i u hi hI hL ⟨hu01, huArr, huReg, huIff, huProd⟩ => by
        have hit : i < t := by simpa [hs1T] using hi
        have hp1 := checkOSPre_spec n i s₀ u hI hu01 huArr huReg
        rcases hr1 : (checkOSPre n).execPure u with ⟨u1, c1⟩
        rw [hr1] at hp1; dsimp only at hp1
        obtain ⟨h101, h1I, h1L, h1Arr, h1Reg, h1Iff, h1Prod, h1c⟩ := hp1
        have hu1T : u1.regs regT = t := h1Reg regT (by have : regT = 0 := rfl; omega)
        let InInv (jm : ℕ) (v : RAMState) : Prop :=
          (v.regs regOSOk = 0 ∨ v.regs regOSOk = 1) ∧
          v.regs regOSI = i ∧ v.regs regOSILim = u.regs regOSILim ∧
          v.regs regOSProd = u1.regs regOSProd ∧
          v.arrs = s₀.arrs ∧
          (∀ r, (r < 150 ∨ 157 ≤ r) → v.regs r = s₀.regs r) ∧
          (v.regs regOSOk = 1 ↔
            u1.regs regOSOk = 1 ∧
            (∀ j < jm, j < i → s₀.arrs arrL (i * t + j) < s₀.arrs arrK j) ∧
            (∀ j < jm, i ≤ j → s₀.arrs arrL (i * t + j) = 0))
        have hIn := forUpProg_spec (by decide : regOSJ ≠ regOSJLim) (.reg regT) checkOSInnerBody u1
          InInv 25
          ⟨by simpa [regOSOk, regOSJ, regOSJLim] using h101,
           by simp [regOSI, regOSJ, regOSJLim, h1I],
           by simp [regOSILim, regOSJ, regOSJLim, h1L],
           by simp [regOSProd, regOSJ, regOSJLim],
           by simp [h1Arr],
           fun r hr => by
             rw [RAMState.setReg_regs_ne _ (by unfold regOSJ; omega),
               RAMState.setReg_regs_ne _ (by unfold regOSJLim; omega)]
             exact h1Reg r hr,
           ⟨fun h => by
              simp only [RAMState.setReg_regs_ne _ (by decide : regOSOk ≠ regOSJ),
                RAMState.setReg_regs_ne _ (by decide : regOSOk ≠ regOSJLim)] at h
              exact ⟨h, fun _ h0 => absurd h0 (Nat.not_lt_zero _),
                fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩,
            fun h => by
              simp only [RAMState.setReg_regs_ne _ (by decide : regOSOk ≠ regOSJ),
                RAMState.setReg_regs_ne _ (by decide : regOSOk ≠ regOSJLim)]
              exact h.1⟩⟩
          (fun j v _ hJ hJL ⟨hv01, hvI, hvIL, hvP, hvArr, hvReg, hvIff⟩ => by
            have hvT : v.regs regT = t := hvReg regT (by have : regT = 0 := rfl; omega)
            by_cases hji : j < i
            · by_cases hlt : s₀.arrs arrL (i * t + j) < s₀.arrs arrK j
              · have hst : (checkOSInnerBody.execPure v).1 = v ∧
                    (checkOSInnerBody.execPure v).2 ≤ 25 := by
                  simp [checkOSInnerBody, hJ, hvI, hvT, hvArr, hji, hlt]
                rw [hst.1]
                refine ⟨hJ, hJL, ⟨by simp [hv01, regOSOk, regOSJ], by simp [hvI, regOSI, regOSJ],
                  by simp [hvIL, regOSILim, regOSJ], by simp [hvP, regOSProd, regOSJ],
                  by simp [hvArr], fun r hr => by
                    rw [RAMState.setReg_regs_ne _ (by unfold regOSJ; omega)]; exact hvReg r hr,
                  ⟨fun h => by
                     rw [RAMState.setReg_regs_ne _ (by decide : regOSOk ≠ regOSJ)] at h
                     obtain ⟨h1, h2, h3⟩ := hvIff.mp h
                     refine ⟨h1, fun j' hj' hji' => ?_, fun j' hj' hij' => h3 j' (by omega) hij'⟩
                     by_cases heq : j' = j
                     · subst heq; exact hlt
                     · exact h2 j' (by omega) hji',
                   fun ⟨h1, h2, h3⟩ => by
                     rw [RAMState.setReg_regs_ne _ (by decide : regOSOk ≠ regOSJ)]
                     exact hvIff.mpr ⟨h1, fun j' hj' => h2 j' (by omega),
                       fun j' hj' => h3 j' (by omega)⟩⟩⟩, hst.2⟩
              · have hst : (checkOSInnerBody.execPure v).1 = v.setReg regOSOk 0 ∧
                    (checkOSInnerBody.execPure v).2 ≤ 25 := by
                  simp [checkOSInnerBody, hJ, hvI, hvT, hvArr, hji, hlt]
                rw [hst.1]
                refine ⟨by simp [hJ, regOSJ, regOSOk], by simp [hJL, regOSJLim, regOSOk],
                  ⟨Or.inl (by simp [regOSOk, regOSJ]), by simp [hvI, regOSI, regOSJ, regOSOk],
                   by simp [hvIL, regOSILim, regOSJ, regOSOk],
                   by simp [hvP, regOSProd, regOSJ, regOSOk], by simp [hvArr],
                   fun r hr => by
                     rw [RAMState.setReg_regs_ne _ (by unfold regOSJ; omega),
                       RAMState.setReg_regs_ne _ (by unfold regOSOk; omega)]
                     exact hvReg r hr,
                   ⟨fun h => by simp [regOSOk, regOSJ] at h,
                    fun ⟨_, h2, _⟩ => absurd (h2 j (by omega) hji) hlt⟩⟩, hst.2⟩
            · by_cases heq0 : s₀.arrs arrL (i * t + j) = 0
              · have hst : (checkOSInnerBody.execPure v).1 = v ∧
                    (checkOSInnerBody.execPure v).2 ≤ 25 := by
                  simp [checkOSInnerBody, hJ, hvI, hvT, hvArr, hji, heq0]
                rw [hst.1]
                refine ⟨hJ, hJL, ⟨by simp [hv01, regOSOk, regOSJ], by simp [hvI, regOSI, regOSJ],
                  by simp [hvIL, regOSILim, regOSJ], by simp [hvP, regOSProd, regOSJ],
                  by simp [hvArr], fun r hr => by
                    rw [RAMState.setReg_regs_ne _ (by unfold regOSJ; omega)]; exact hvReg r hr,
                  ⟨fun h => by
                     rw [RAMState.setReg_regs_ne _ (by decide : regOSOk ≠ regOSJ)] at h
                     obtain ⟨h1, h2, h3⟩ := hvIff.mp h
                     refine ⟨h1, fun j' hj' hji' => h2 j' (by omega) hji', fun j' hj' hij' => ?_⟩
                     by_cases heq : j' = j
                     · subst heq; exact heq0
                     · exact h3 j' (by omega) hij',
                   fun ⟨h1, h2, h3⟩ => by
                     rw [RAMState.setReg_regs_ne _ (by decide : regOSOk ≠ regOSJ)]
                     exact hvIff.mpr ⟨h1, fun j' hj' => h2 j' (by omega),
                       fun j' hj' => h3 j' (by omega)⟩⟩⟩, hst.2⟩
              · have hst : (checkOSInnerBody.execPure v).1 = v.setReg regOSOk 0 ∧
                    (checkOSInnerBody.execPure v).2 ≤ 25 := by
                  simp [checkOSInnerBody, hJ, hvI, hvT, hvArr, hji, heq0]
                rw [hst.1]
                refine ⟨by simp [hJ, regOSJ, regOSOk], by simp [hJL, regOSJLim, regOSOk],
                  ⟨Or.inl (by simp [regOSOk, regOSJ]), by simp [hvI, regOSI, regOSJ, regOSOk],
                   by simp [hvIL, regOSILim, regOSJ, regOSOk],
                   by simp [hvP, regOSProd, regOSJ, regOSOk], by simp [hvArr],
                   fun r hr => by
                     rw [RAMState.setReg_regs_ne _ (by unfold regOSJ; omega),
                       RAMState.setReg_regs_ne _ (by unfold regOSOk; omega)]
                     exact hvReg r hr,
                   ⟨fun h => by simp [regOSOk, regOSJ] at h,
                    fun ⟨_, _, h3⟩ => absurd (h3 j (by omega) (by omega)) heq0⟩⟩, hst.2⟩)
        have hevT : RAMExpr.eval u1 (.reg regT) = t := hu1T
        rw [hevT] at hIn
        have hbody_eq : (checkOSOuterBody n).execPure u =
            let r2 := (forUpProg regOSJ regOSJLim (.reg regT) checkOSInnerBody).execPure u1
            (r2.1, c1 + r2.2) := by
          simp only [checkOSOuterBody, RAMStmt.execPure_seq, hr1]
        rw [hbody_eq]
        rcases hr2 : (forUpProg regOSJ regOSJLim (.reg regT) checkOSInnerBody).execPure u1 with
          ⟨u2, c2⟩
        rw [hr2] at hIn; dsimp only at hIn ⊢
        obtain ⟨_, _, ⟨h201, h2I, h2L, h2P, h2Arr, h2Reg, h2Iff⟩, h2c⟩ := hIn
        refine ⟨h2I, h2L.trans hL,
          ⟨by simp [h201, regOSOk, regOSI], by simp [h2Arr],
           fun r hr => by
             rw [RAMState.setReg_regs_ne _ (by unfold regOSI; omega)]; exact h2Reg r hr,
           ⟨fun h => by
              rw [RAMState.setReg_regs_ne _ (by decide : regOSOk ≠ regOSI)] at h
              obtain ⟨hu1ok, hL1, hL2⟩ := h2Iff.mp h
              obtain ⟨huok, hk2, hgn, hple⟩ := h1Iff.mp hu1ok
              obtain ⟨hRows, hProds⟩ := huIff.mp huok
              refine ⟨fun i' hi' => ?_, fun i' hi' => ?_⟩
              · by_cases heq : i' = i
                · subst heq; exact ⟨hk2, hgn, fun j hji => hL1 j (by omega) hji, hL2⟩
                · exact hRows i' (by omega)
              · by_cases heq : i' = i
                · subst heq; rw [← huProd huok]; exact hple
                · exact hProds i' (by omega),
            fun ⟨hRows, hProds⟩ => by
              rw [RAMState.setReg_regs_ne _ (by decide : regOSOk ≠ regOSI)]
              have huok : u.regs regOSOk = 1 :=
                huIff.mpr ⟨fun i' hi' => hRows i' (by omega), fun i' hi' => hProds i' (by omega)⟩
              have hRowI := hRows i (by omega)
              have hu1ok : u1.regs regOSOk = 1 :=
                h1Iff.mpr ⟨huok, hRowI.1, hRowI.2.1, by rw [huProd huok]; exact hProds i (by omega)⟩
              exact h2Iff.mpr ⟨hu1ok, fun j _ hji => hRowI.2.2.1 j hji, hRowI.2.2.2⟩⟩,
           fun h => by
             rw [RAMState.setReg_regs_ne _ (by decide : regOSOk ≠ regOSI)] at h
             rw [RAMState.setReg_regs_ne _ (by decide : regOSProd ≠ regOSI), h2P]
             have hu1ok := (h2Iff.mp h).1
             have huok := (h1Iff.mp hu1ok).1
             rw [h1Prod hu1ok, huProd huok, Finset.prod_range_succ]⟩,
          by simp only [RAMExpr.cost_reg] at h2c; omega⟩)
    have hevS1T : RAMExpr.eval s1 (.reg regT) = t := hs1T
    rw [hevS1T] at hOut
    rcases hrL : (forUpProg regOSI regOSILim (.reg regT) (checkOSOuterBody n)).execPure s1 with
      ⟨s2, cL⟩
    rw [hrL] at hOut; dsimp only at hOut
    obtain ⟨_, _, ⟨h201, h2Arr, h2Reg, h2Iff, h2Prod⟩, h2c⟩ := hOut
    have hProdSubLe : (∀ i < t, 2 ≤ s₀.arrs arrK i) →
        (∏ k ∈ Finset.range t, s₀.arrs arrK k) = n →
        ∀ i < t, (∏ k ∈ Finset.range i, s₀.arrs arrK k) ≤ n := by
      intro hK2 hEq i hilt
      rw [← hEq]
      have hsub : Finset.range i ⊆ Finset.range t := Finset.range_mono (by omega)
      rw [(Finset.prod_sdiff hsub (f := s₀.arrs arrK)).symm]
      exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun k hk => by
        have hk' := hK2 k (Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1); omega)
    have hres_eq : (checkOSProg n).execPure s₀ =
        let rF := (RAMStmt.ite (.eq (.reg regOSProd) (.const n)) .skip
          (.assign regOSOk (.const 0))).execPure s2
        (rF.1, 7 + (cL + rF.2)) := by
      simp only [checkOSProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
        RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite]
      have h1 : (s₀.setReg regOSOk ((RAMExpr.const 1).eval s₀)).setReg regOSProd
          ((RAMExpr.const 1).eval (s₀.setReg regOSOk ((RAMExpr.const 1).eval s₀))) = s1 := rfl
      rw [h1, hCondEq]
      simp only [htl, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, hrL, RAMExpr.cost_const,
        RAMExpr.cost_reg, RAMExpr.cost_eq, RAMExpr.cost_lt]
      exact Prod.ext rfl (by omega)
    rw [hres_eq]
    by_cases hpEq : s2.regs regOSProd = n
    · have hrf : (RAMStmt.ite (.eq (.reg regOSProd) (.const n)) .skip
          (.assign regOSOk (.const 0))).execPure s2 = (s2, 4) := by
        simp [hpEq]
      rw [hrf]; dsimp only
      refine ⟨h201, ⟨fun h => ?_, fun h => ?_⟩, h2Arr, h2Reg, ?_⟩
      · obtain ⟨hRows, _⟩ := h2Iff.mp h
        exact ⟨ht, fun i hi => (hRows i hi).1, (h2Prod h).symm.trans hpEq,
          fun i hi j hji => (hRows i hi).2.2.1 j hji,
          fun i hi j hj hij => (hRows i hi).2.2.2 j hj hij,
          fun i hi => (hRows i hi).2.1⟩
      · exact h2Iff.mpr ⟨fun i hi => ⟨h.2.1 i hi, h.2.2.2.2.2 i hi, h.2.2.2.1 i hi,
          h.2.2.2.2.1 i hi⟩, hProdSubLe h.2.1 h.2.2.1⟩
      · simp only [RAMExpr.cost_reg] at h2c
        have : t * (35 * t + 38 + 7) ≤ 50 * (B + 1) ^ 2 := by nlinarith
        omega
    · have hrf : (RAMStmt.ite (.eq (.reg regOSProd) (.const n)) .skip
          (.assign regOSOk (.const 0))).execPure s2 = (s2.setReg regOSOk 0, 5) := by
        simp [hpEq]
      rw [hrf]; dsimp only
      refine ⟨Or.inl (by simp), ⟨fun h => by simp at h, fun h => ?_⟩, by simp [h2Arr],
        fun r hr => by rw [RAMState.setReg_regs_ne _ (by unfold regOSOk; omega)]; exact h2Reg r hr,
        ?_⟩
      · exfalso
        have hok : s2.regs regOSOk = 1 := h2Iff.mpr
          ⟨fun i hi => ⟨h.2.1 i hi, h.2.2.2.2.2 i hi, h.2.2.2.1 i hi, h.2.2.2.2.1 i hi⟩,
           hProdSubLe h.2.1 h.2.2.1⟩
        exact hpEq ((h2Prod hok).trans h.2.2.1)
      · simp only [RAMExpr.cost_reg] at h2c
        have : t * (35 * t + 38 + 7) ≤ 50 * (B + 1) ^ 2 := by nlinarith
        omega
  · have htl : ¬ t < B + 1 := by omega
    have hres_eq : (checkOSProg n).execPure s₀ = (s1.setReg regOSOk 0, 9) := by
      simp only [checkOSProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
        RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite]
      have h1 : (s₀.setReg regOSOk ((RAMExpr.const 1).eval s₀)).setReg regOSProd
          ((RAMExpr.const 1).eval (s₀.setReg regOSOk ((RAMExpr.const 1).eval s₀))) = s1 := rfl
      rw [h1, hCondEq]
      simp only [htl, ↓reduceIte, ne_eq, not_true_eq_false, RAMExpr.eval_const,
        RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt]
    rw [hres_eq]; dsimp only
    refine ⟨Or.inl (by simp), ⟨fun h => by simp at h, fun h => absurd h.1 ht⟩,
      by simp [s1], fun r hr => by
        rw [RAMState.setReg_regs_ne _ (by unfold regOSOk; omega),
          RAMState.setReg_regs_ne _ (by unfold regOSProd; omega),
          RAMState.setReg_regs_ne _ (by unfold regOSOk; omega)],
      by omega⟩

/-! ### Finding Candidate Identity Handle (`findIdProg`) -/

private theorem findId_nodup :
    List.Nodup [regPsiAcc, regPsiBase, regPsiExp, regPsiBits, regTestId, regPsiCur, regPsiE,
      regPsiPI, regPsiPLim] := by decide

/-- Deterministic FS-RAM routine computing a candidate identity handle in `regTestId` (`< n`):
if `regT = 0` (`n = 1`), sets `regTestId := 0`; otherwise computes `(a₀ * a₀^(K₀ - 1)) % n`
using `ramPowProg` in `O(log n)` queries and RAM steps. -/
def findIdProg (n : ℕ) : RAMStmt :=
  .ite (.eq (.reg regT) (.const 0))
    (.assign regTestId (.const 0))
    (ramSeq
      [ .assign regPsiAcc (.load arrGen (.const 0)),
        .assign regPsiBase (.load arrGen (.const 0)),
        .assign regPsiExp (.sub (.load arrK (.const 0)) (.const 1)),
        .assign regPsiBits (.const (Nat.log 2 n + 1)),
        ramPowProg regPsiAcc regPsiBase regPsiExp regPsiBits regTestId regPsiCur regPsiE
          regPsiPI regPsiPLim,
        .assign regTestId (.mod (.reg regTestId) (.const n)) ])

/-- `findIdProg n` is `.oracleMul`-only (`IsDetFS`). -/
theorem findIdProg_isDetFS (n : ℕ) : (findIdProg n).IsDetFS :=
  ⟨trivial, ⟨trivial, trivial, trivial, trivial, ramPowProg_isDetFS _ _ _ _ _ _ _ _ _, trivial⟩⟩

/-- Universal `DetHandleOracle` bounds for `findIdProg n`: valid on every `DetHandleOracle`
(including `tapeHandleOracle` and `fsHandleOracle`), preserving all arrays and all registers
outside `{regTestId, 170..177}`, producing `regTestId < n`, in `O(log n)` steps and queries. -/
theorem findIdProg_detH_bounds {G : Type} {opG : G → G → G} (O : DetHandleOracle G opG)
    {n : ℕ} [NeZero n] (s₀ : RAMState) (ω : O.Ω) :
    let res := (findIdProg n).execDetH O s₀ ω
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regTestId → (r < 170 ∨ 178 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.1.regs regTestId < n ∧
    res.2.2.1 ≤ 35 * (Nat.log 2 n + 1) + 50 ∧
    res.2.2.2 ≤ 2 * (Nat.log 2 n + 1) := by
  dsimp only
  rw [findIdProg, execDetH_ite]
  by_cases ht0 : s₀.regs regT = 0
  · have hc : (RAMExpr.eq (.reg regT) (.const 0)).eval s₀ ≠ 0 := by simp [ht0]
    split_ifs
    simp only [execDetH_assign, RAMExpr.eval_const, RAMExpr.cost_const, RAMExpr.cost_reg,
      RAMExpr.cost_eq]
    exact ⟨by simp, fun r hr _ => by simp [hr], by simp [NeZero.pos n],
      by omega, Nat.zero_le _⟩
  · have hc : ¬ (RAMExpr.eq (.reg regT) (.const 0)).eval s₀ ≠ 0 := by simp [ht0]
    split_ifs
    set s1 := (((s₀.setReg regPsiAcc (s₀.arrs arrGen 0)).setReg regPsiBase
      (s₀.arrs arrGen 0)).setReg regPsiExp (s₀.arrs arrK 0 - 1)).setReg regPsiBits
      (Nat.log 2 n + 1)
    have hB := ramPowProg_bounds O findId_nodup s1 ω
    have hrun : ((ramSeq
        [ .assign regPsiAcc (.load arrGen (.const 0)),
          .assign regPsiBase (.load arrGen (.const 0)),
          .assign regPsiExp (.sub (.load arrK (.const 0)) (.const 1)),
          .assign regPsiBits (.const (Nat.log 2 n + 1)),
          ramPowProg regPsiAcc regPsiBase regPsiExp regPsiBits regTestId regPsiCur regPsiE
            regPsiPI regPsiPLim,
          .assign regTestId (.mod (.reg regTestId) (.const n)) ]).execDetH O s₀ ω) =
        let r := (ramPowProg regPsiAcc regPsiBase regPsiExp regPsiBits regTestId regPsiCur regPsiE
          regPsiPI regPsiPLim).execDetH O s1 ω
        (r.1.setReg regTestId (r.1.regs regTestId % n), r.2.1, 13 + (r.2.2.1 + 4), r.2.2.2) := by
      simp only [ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_assign,
        RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_sub,
        RAMExpr.eval_mod, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
        RAMExpr.cost_sub, RAMExpr.cost_mod, RAMState.setReg_arrs, zero_add, add_zero]
      rcases (ramPowProg regPsiAcc regPsiBase regPsiExp regPsiBits regTestId regPsiCur regPsiE
        regPsiPI regPsiPLim).execDetH O s1 ω with ⟨stP, ωP, cP, qP⟩
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
    rw [hrun]; dsimp only
    have hs1Bits : s1.regs regPsiBits = Nat.log 2 n + 1 := by simp [s1]
    rw [hs1Bits] at hB
    refine ⟨by simpa [s1] using hB.1, fun r hr hrange => ?_,
      by simpa using Nat.mod_lt _ (NeZero.pos n), by simp only [RAMExpr.cost_const,
                                                       RAMExpr.cost_reg, RAMExpr.cost_eq]; omega,
                                                         hB.2.2.2⟩
    rw [RAMState.setReg_regs_ne _ hr,
      hB.2.1 r hr (by unfold regPsiCur; omega) (by unfold regPsiE; omega)
        (by unfold regPsiPI; omega) (by unfold regPsiPLim; omega)]
    dsimp only [s1]
    rw [RAMState.setReg_regs_ne _ (by unfold regPsiBits; omega),
      RAMState.setReg_regs_ne _ (by unfold regPsiExp; omega),
      RAMState.setReg_regs_ne _ (by unfold regPsiBase; omega),
      RAMState.setReg_regs_ne _ (by unfold regPsiAcc; omega)]

/-- Universal magma-independent bounds for `findIdProg n`: preserves all arrays and all registers
outside `{regTestId, 170..177}`, runs in `O(log n)` steps and queries, and always produces
`regTestId < n`. -/
theorem findIdProg_bounds {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s₀ : RAMState) :
    let res := (findIdProg n).execDetFS op s₀
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regTestId → (r < 170 ∨ 178 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.1.regs regTestId < n ∧
    res.2.1 ≤ 35 * (Nat.log 2 n + 1) + 50 ∧
    res.2.2 ≤ 2 * (Nat.log 2 n + 1) := by
  have heq := RAMStmt.execDetH_fsHandleOracle op (findIdProg_isDetFS n) s₀
  have h0 := findIdProg_detH_bounds (fsHandleOracle op) (n := n) s₀ ()
  dsimp only at heq h0 ⊢
  rw [← heq]; exact h0

/-- Group correctness of `findIdProg n`: on any finite abelian group `(Fin n, g.mul)` with
`OSValid n s₀` and triangular relation `a₀^{K₀} = 1` (the `i = 0` case of `hrel`), `findIdProg n`
sets `regTestId = (1 : OnGroup g).val`. -/
theorem findIdProg_spec {n : ℕ} [NeZero n] (g : CommGroup (Fin n)) (s₀ : RAMState)
    (hOS : OSValid n s₀)
    (hrel0 : ∀ h0 : 0 < s₀.regs regT,
      ((onGroupEquiv g).symm ⟨s₀.arrs arrGen 0, hOS.2.2.2.2.2 0 h0⟩) ^ (s₀.arrs arrK 0) = 1) :
    ((findIdProg n).execDetFS g.mul s₀).1.regs regTestId = (1 : OnGroup g).val := by
  suffices hH : ∀ (ω : (fsHandleOracle g.mul).Ω),
      ((findIdProg n).execDetH (fsHandleOracle g.mul) s₀ ω).1.regs regTestId =
        (1 : OnGroup g).val by
    have heq := RAMStmt.execDetH_fsHandleOracle g.mul (findIdProg_isDetFS n) s₀
    have h0 := hH ()
    dsimp only at heq h0; rw [← heq]; exact h0
  intro ω
  rw [findIdProg, execDetH_ite]
  by_cases ht0 : s₀.regs regT = 0
  · have hc : (RAMExpr.eq (.reg regT) (.const 0)).eval s₀ ≠ 0 := by simp [ht0]
    split_ifs
    simp only [execDetH_assign, RAMExpr.eval_const, RAMState.setReg_regs_same]
    have hn1 : n = 1 := by
      have hp := hOS.2.2.1; rw [ht0] at hp; simpa using hp.symm
    have hlt : (1 : OnGroup g).val < n := (1 : OnGroup g).val.isLt
    omega
  · have hc : ¬ (RAMExpr.eq (.reg regT) (.const 0)).eval s₀ ≠ 0 := by simp [ht0]
    split_ifs
    have h0lt : 0 < s₀.regs regT := Nat.pos_of_ne_zero ht0
    set s1 := (((s₀.setReg regPsiAcc (s₀.arrs arrGen 0)).setReg regPsiBase
      (s₀.arrs arrGen 0)).setReg regPsiExp (s₀.arrs arrK 0 - 1)).setReg regPsiBits
      (Nat.log 2 n + 1)
    have hrun : ((ramSeq
        [ .assign regPsiAcc (.load arrGen (.const 0)),
          .assign regPsiBase (.load arrGen (.const 0)),
          .assign regPsiExp (.sub (.load arrK (.const 0)) (.const 1)),
          .assign regPsiBits (.const (Nat.log 2 n + 1)),
          ramPowProg regPsiAcc regPsiBase regPsiExp regPsiBits regTestId regPsiCur regPsiE
            regPsiPI regPsiPLim,
          .assign regTestId (.mod (.reg regTestId) (.const n)) ]).execDetH
          (fsHandleOracle g.mul) s₀ ω).1.regs regTestId =
        ((ramPowProg regPsiAcc regPsiBase regPsiExp regPsiBits regTestId regPsiCur regPsiE
          regPsiPI regPsiPLim).execDetH (fsHandleOracle g.mul) s1 ω).1.regs regTestId % n := by
      simp only [ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_assign,
        RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_sub,
        RAMExpr.eval_mod, RAMState.setReg_arrs, RAMState.setReg_regs_same, s1]
    rw [hrun]
    let O : DetHandleOracle (OnGroup g) (· * ·) :=
      { Ω := (fsHandleOracle g.mul).Ω
        mulStep := (fsHandleOracle g.mul).mulStep
        decode := fun _ h => if hh : h < n then some ((onGroupEquiv g).symm ⟨h, hh⟩) else none
        decode_inj := fun _ h₁ h₂ x hx₁ hx₂ => by
          split_ifs at hx₁ hx₂ with h1 h2
          exact congrArg Fin.val
            ((onGroupEquiv g).symm.injective (Option.some.inj (hx₁.trans hx₂.symm)))
        mul_spec := fun ωm h₁ h₂ a b ha hb => by
          split_ifs at ha hb with h1 h2
          have ha' : (⟨h₁, h1⟩ : Fin n) = onGroupEquiv g a := by
            simpa using congrArg (onGroupEquiv g) (Option.some.inj ha)
          have hb' : (⟨h₂, h2⟩ : Fin n) = onGroupEquiv g b := by
            simpa using congrArg (onGroupEquiv g) (Option.some.inj hb)
          refine ⟨?_, fun _ _ h => h⟩
          have hm1 : (⟨h₁ % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = a.val := by
            rw [← onGroupEquiv_apply, ← ha']; exact Fin.ext (Nat.mod_eq_of_lt h1)
          have hm2 : (⟨h₂ % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = b.val := by
            rw [← onGroupEquiv_apply, ← hb']; exact Fin.ext (Nat.mod_eq_of_lt h2)
          have hstep_val : ((fsHandleOracle g.mul).mulStep ωm h₁ h₂).1 = (a * b).val.val := by
            change (g.mul ⟨h₁ % n, Nat.mod_lt _ (NeZero.pos n)⟩
              ⟨h₂ % n, Nat.mod_lt _ (NeZero.pos n)⟩).val = _
            rw [hm1, hm2]; exact congrArg Fin.val (onGroup_mul_val g a b).symm
          simp only [hstep_val, (a * b).val.isLt, ↓reduceDIte]
          exact congrArg some (by
            apply (onGroupEquiv g).injective
            simp only [Equiv.apply_symm_apply, onGroupEquiv_apply, Fin.eta]) }
    have hOeq : ∀ (p : RAMStmt) (st : RAMState) (ω' : (fsHandleOracle g.mul).Ω),
        p.execDetH (fsHandleOracle g.mul) st ω' = p.execDetH O st ω' := by
      intro p
      induction p with
      | skip => intro _ _; rfl
      | assign _ _ => intro _ _; rfl
      | store _ _ _ => intro _ _; rfl
      | seq s₁ s₂ ih₁ ih₂ =>
        intro st ω'; simp only [execDetH_seq]; rw [ih₁ st ω']; rw [ih₂]
      | ite _ s₁ s₂ ih₁ ih₂ =>
        intro st ω'; simp only [execDetH_ite]; split_ifs
        · rw [ih₁ st ω']
        · rw [ih₂ st ω']
      | whileBound _ cond body ih =>
        intro st ω'; simp only [execDetH_whileBound]
        suffices ∀ k u (ω0 : (fsHandleOracle g.mul).Ω),
            RAMStmt.execDetHLoop (fun x w => body.execDetH (fsHandleOracle g.mul) x w)
              cond k u ω0 =
            RAMStmt.execDetHLoop (fun x w => body.execDetH O x w) cond k u ω0 by
          rw [this]
        intro k; induction k with
        | zero => intro _ _; rfl
        | succ k ihk =>
          intro u ω0; simp only [execDetHLoop_succ]; split_ifs
          · rw [ih u ω0]; rw [ihk]
          · rfl
      | rand _ _ => intro _ _; rfl
      | oracleSample _ => intro _ _; rfl
      | oracleMul _ _ _ => intro _ _; rfl
    rw [hOeq]
    let a0 : OnGroup g := (onGroupEquiv g).symm ⟨s₀.arrs arrGen 0, hOS.2.2.2.2.2 0 h0lt⟩
    have hK0le : s₀.arrs arrK 0 ≤ n := by
      rw [← hOS.2.2.1]
      have h0mem : 0 ∈ Finset.range (s₀.regs regT) := Finset.mem_range.mpr h0lt
      rw [← Finset.mul_prod_erase _ _ h0mem]
      exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i hi => by
        have := hOS.2.1 i (Finset.mem_range.mp (Finset.mem_erase.mp hi).2); omega)
    have hPow := ramPowProg_spec_mul O findId_nodup s1 ω a0 a0
      (by simp [O, s1, regPsiAcc, regPsiBase, regPsiExp, regPsiBits, hOS.2.2.2.2.2 0 h0lt, a0])
      (by simp [O, s1, regPsiBase, regPsiExp, regPsiBits, hOS.2.2.2.2.2 0 h0lt, a0])
      (by
        simp only [s1, RAMState.setReg_regs_same,
          RAMState.setReg_regs_ne _ (by decide : regPsiExp ≠ regPsiBits)]
        have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
        omega)
    have hPowDec := hPow.1
    simp only [s1, RAMState.setReg_regs_ne _ (by decide : regPsiExp ≠ regPsiBits),
      RAMState.setReg_regs_same] at hPowDec
    have ha0pow : a0 * a0 ^ (s₀.arrs arrK 0 - 1) = 1 := by
      have hk2 := hOS.2.1 0 h0lt
      rw [← pow_succ', show s₀.arrs arrK 0 - 1 + 1 = s₀.arrs arrK 0 by omega]
      exact hrel0 h0lt
    rw [ha0pow] at hPowDec
    dsimp only [O] at hPowDec
    split_ifs at hPowDec with hlt
    have heq := congrArg (onGroupEquiv g) (Option.some.inj hPowDec)
    have hval : ((ramPowProg regPsiAcc regPsiBase regPsiExp regPsiBits regTestId regPsiCur regPsiE
        regPsiPI regPsiPLim).execDetH O s1 ω).1.regs regTestId = (1 : OnGroup g).val.val := by
      simpa [onGroupEquiv_apply] using congrArg Fin.val heq
    rw [hval, Nat.mod_eq_of_lt (1 : OnGroup g).val.isLt]

/-! ### Pure Mixed-Radix Decode & Encode (`decodeCodeProg`, `encodeCodeProg`) -/

/-- Pure `RAMStmt` decoding the mixed-radix code in `regCode` into exponent vector
`arrDst[0..t-1]` using radices `arrK[0..t-1]` (`O(t)` steps). Uses scratch `162..164`. -/
def decodeCodeProg (arrDst regCode : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regCodeRem (.reg regCode),
      forUpProg regCodeI regCodeILim (.reg regT)
        (ramSeq
          [ .store arrDst (.reg regCodeI) (.mod (.reg regCodeRem) (.load arrK (.reg regCodeI))),
            .assign regCodeRem (.div (.reg regCodeRem) (.load arrK (.reg regCodeI))) ]) ]

/-- `decodeCodeProg` is pure. -/
theorem decodeCodeProg_isPure (arrDst regCode : ℕ) : (decodeCodeProg arrDst regCode).IsPure :=
  ⟨trivial, forUpProg_isPure ⟨trivial, trivial⟩⟩

/-- Specification of `decodeCodeProg arrDst regCode`: given `t = s₀.regs regT`, writes
`arrDst[i] = mixedRadixDigit (s₀.arrs arrK) (s₀.regs regCode) i` for all `i < t`, preserves all
other arrays and all registers outside `{162, 163, 164}`, and runs in at most `24 * t + 12` RAM
steps. -/
theorem decodeCodeProg_spec {arrDst regCode : ℕ} (hDstK : arrDst ≠ arrK) (s₀ : RAMState) :
    let res := (decodeCodeProg arrDst regCode).execPure s₀
    let t := s₀.regs regT
    let c := s₀.regs regCode
    (∀ i < t, res.1.arrs arrDst i = mixedRadixDigit (s₀.arrs arrK) c i) ∧
    (∀ a, a ≠ arrDst → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regCodeRem → r ≠ regCodeI → r ≠ regCodeILim → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 24 * t + 12 := by
  set t := s₀.regs regT
  set c := s₀.regs regCode
  set s1 := s₀.setReg regCodeRem c
  let body : RAMStmt := ramSeq
    [ .store arrDst (.reg regCodeI) (.mod (.reg regCodeRem) (.load arrK (.reg regCodeI))),
      .assign regCodeRem (.div (.reg regCodeRem) (.load arrK (.reg regCodeI))) ]
  let Inv (m : ℕ) (u : RAMState) : Prop :=
    u.regs regCodeRem = c / ∏ j ∈ Finset.range m, s₀.arrs arrK j ∧
    (∀ i < m, u.arrs arrDst i = mixedRadixDigit (s₀.arrs arrK) c i) ∧
    (∀ a, a ≠ arrDst → u.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regCodeRem → r ≠ regCodeI → r ≠ regCodeILim → u.regs r = s₀.regs r)
  have hL := forUpProg_spec (by decide : regCodeI ≠ regCodeILim) (.reg regT) body s1 Inv 16
    ⟨by simp [s1, regCodeRem, regCodeI, regCodeILim],
     fun _ h => absurd h (Nat.not_lt_zero _),
     fun _ _ => by simp [s1],
     fun r h1 h2 h3 => by
       simp [s1, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2,
         RAMState.setReg_regs_ne _ h3]⟩
    (fun i u _ hI hL ⟨hRem, hDig, hArr, hReg⟩ => by
      have hKi : u.arrs arrK i = s₀.arrs arrK i := congrFun (hArr arrK hDstK.symm) i
      have hstep : (body.execPure u).1 =
          (u.setArr arrDst i (u.regs regCodeRem % s₀.arrs arrK i)).setReg regCodeRem
            (u.regs regCodeRem / s₀.arrs arrK i) ∧ (body.execPure u).2 ≤ 16 := by
        simp [body, ramSeq_cons_cons, ramSeq_singleton, hI, hKi,
          RAMState.setArr_arrs_ne_arr _ hDstK.symm]
      rw [hstep.1]
      refine ⟨by simp [regCodeI, regCodeRem, hI], by simp [regCodeILim, regCodeRem, hL],
        ⟨by
           rw [RAMState.setReg_regs_ne _ (by decide : regCodeRem ≠ regCodeI),
             RAMState.setReg_regs_same, hRem, Nat.div_div_eq_div_mul, Finset.prod_range_succ],
         fun j hj => by
           simp only [RAMState.setReg_arrs]
           by_cases heq : j = i
           · subst heq; rw [RAMState.setArr_arrs_same, hRem]; rfl
           · rw [RAMState.setArr_arrs_ne_idx _ _ heq]; exact hDig j (by omega),
         fun a ha => by
           ext k; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha]
           exact congrFun (hArr a ha) k,
         fun r h1 h2 h3 => by
           simp only [RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1,
             RAMState.setArr_regs]
           exact hReg r h1 h2 h3⟩,
        hstep.2⟩)
  have hev : RAMExpr.eval s1 (.reg regT) = t := by simp [s1, regCodeRem, t]
  rw [hev] at hL
  have hfin : (decodeCodeProg arrDst regCode).execPure s₀ =
      let r := (forUpProg regCodeI regCodeILim (.reg regT) body).execPure s1
      (r.1, 2 + r.2) := by
    simp only [decodeCodeProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
      RAMStmt.execPure_seq, RAMExpr.eval_reg, RAMExpr.cost_reg, s1, body, c]
  rw [hfin]; dsimp only
  have hc := hL.2.2.2; simp only [RAMExpr.cost_reg] at hc
  exact ⟨hL.2.2.1.2.1, hL.2.2.1.2.2.1, hL.2.2.1.2.2.2, by omega⟩

/-- Pure `RAMStmt` encoding exponent vector `arrSrc[0..t-1]` in mixed-radix base `arrK[0..t-1]`
into register `regDst` (`O(t)` steps). Uses scratch `163..166`. -/
def encodeCodeProg (arrSrc regDst : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regCodeAcc (.const 0),
      .assign regCodeStride (.const 1),
      forUpProg regCodeI regCodeILim (.reg regT)
        (ramSeq
          [ .assign regCodeAcc (.add (.reg regCodeAcc)
              (.mul (.load arrSrc (.reg regCodeI)) (.reg regCodeStride))),
            .assign regCodeStride (.mul (.reg regCodeStride) (.load arrK (.reg regCodeI))) ]),
      .assign regDst (.reg regCodeAcc) ]

/-- `encodeCodeProg` is pure. -/
theorem encodeCodeProg_isPure (arrSrc regDst : ℕ) : (encodeCodeProg arrSrc regDst).IsPure :=
  ⟨trivial, trivial, forUpProg_isPure ⟨trivial, trivial⟩, trivial⟩

/-- Specification of `encodeCodeProg arrSrc regDst`: computes `mixedRadixEncode (arrK) (arrSrc) t`
into `regDst`, preserves all arrays and all registers outside `{regDst, 163..166}`, and runs in at
most `25 * t + 20` RAM steps. -/
theorem encodeCodeProg_spec (arrSrc regDst : ℕ) (s₀ : RAMState) :
    let res := (encodeCodeProg arrSrc regDst).execPure s₀
    let t := s₀.regs regT
    res.1.regs regDst = mixedRadixEncode (s₀.arrs arrK) (s₀.arrs arrSrc) t ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regDst → r ≠ regCodeI → r ≠ regCodeILim → r ≠ regCodeStride → r ≠ regCodeAcc →
      res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 25 * t + 20 := by
  set t := s₀.regs regT
  set s1 := (s₀.setReg regCodeAcc 0).setReg regCodeStride 1
  let body : RAMStmt := ramSeq
    [ .assign regCodeAcc (.add (.reg regCodeAcc)
        (.mul (.load arrSrc (.reg regCodeI)) (.reg regCodeStride))),
      .assign regCodeStride (.mul (.reg regCodeStride) (.load arrK (.reg regCodeI))) ]
  let Inv (m : ℕ) (u : RAMState) : Prop :=
    u.regs regCodeAcc = mixedRadixEncode (s₀.arrs arrK) (s₀.arrs arrSrc) m ∧
    u.regs regCodeStride = ∏ j ∈ Finset.range m, s₀.arrs arrK j ∧
    u.arrs = s₀.arrs ∧
    (∀ r, r ≠ regCodeI → r ≠ regCodeILim → r ≠ regCodeStride → r ≠ regCodeAcc →
      u.regs r = s₀.regs r)
  have hL := forUpProg_spec (by decide : regCodeI ≠ regCodeILim) (.reg regT) body s1 Inv 16
    ⟨by simp [s1, regCodeAcc, regCodeStride, regCodeI, regCodeILim, mixedRadixEncode_zero],
     by simp [s1, regCodeStride, regCodeI, regCodeILim],
     by simp [s1],
     fun r h1 h2 h3 h4 => by
       simp [s1, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2,
         RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h4]⟩
    (fun i u _ hI hL ⟨hAcc, hStr, hArr, hReg⟩ => by
      have hstep : (body.execPure u).1 =
          (u.setReg regCodeAcc (u.regs regCodeAcc + s₀.arrs arrSrc i * u.regs regCodeStride)).setReg
            regCodeStride (u.regs regCodeStride * s₀.arrs arrK i) ∧ (body.execPure u).2 ≤ 16 := by
        simp [body, ramSeq_cons_cons, ramSeq_singleton, hI, hArr]
      rw [hstep.1]
      refine ⟨by simp [regCodeI, regCodeStride, regCodeAcc, hI],
        by simp [regCodeILim, regCodeStride, regCodeAcc, hL],
        ⟨by
           simp only [RAMState.setReg_regs_ne _ (by decide : regCodeAcc ≠ regCodeI),
             RAMState.setReg_regs_ne _ (by decide : regCodeAcc ≠ regCodeStride),
             RAMState.setReg_regs_same, hAcc, hStr, mixedRadixEncode_succ]
           ring,
         by
           simp only [RAMState.setReg_regs_ne _ (by decide : regCodeStride ≠ regCodeI),
             RAMState.setReg_regs_same, hStr, Finset.prod_range_succ],
         by simp [hArr],
         fun r h1 h2 h3 h4 => by
           simp only [RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h3,
             RAMState.setReg_regs_ne _ h4]
           exact hReg r h1 h2 h3 h4⟩,
        hstep.2⟩)
  have hev : RAMExpr.eval s1 (.reg regT) = t := by
    simp [s1, regCodeStride, regCodeAcc, t]
  rw [hev] at hL
  have hfin : (encodeCodeProg arrSrc regDst).execPure s₀ =
      let r := (forUpProg regCodeI regCodeILim (.reg regT) body).execPure s1
      (r.1.setReg regDst (r.1.regs regCodeAcc), 2 + (2 + (r.2 + 2))) := by
    simp only [encodeCodeProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
      RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.cost_const,
      RAMExpr.cost_reg, s1, body]
  rw [hfin]; dsimp only
  have hc := hL.2.2.2; simp only [RAMExpr.cost_reg] at hc
  refine ⟨by simp [hL.2.2.1.1], by simp [hL.2.2.1.2.2.1], fun r hd h1 h2 h3 h4 => ?_, by omega⟩
  rw [RAMState.setReg_regs_ne _ hd]; exact hL.2.2.1.2.2.2 r h1 h2 h3 h4

end Papers.arxiv_2606_23162
