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
public import Papers.arxiv_2606_23162.GeneratorsPSRadix
public import Papers.arxiv_2606_23162.HandleOracle
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
public import Papers.arxiv_2606_23162.RAMSort
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split-Box Algebra, Split-Point Finder, and Sorted Left Table `S_L`

Provides the shared split-box predicates (`GenPSArith`, `SplitBoxArith`, `SplitBoxReady`),
pure algebraic meet-in-the-middle identities (`splitBox_prod_eq_evalHom`, `splitBox_of_monomial`,
`splitBox_left_inj`), the pure-RAM split-point finder (`splitBoxFindProg`), and the sorted left
table builder (`splitBoxLeftProg`), supporting `GeneratorsPSSplitBox.lean`.

## Main definitions

* `GenPSArith`, `SplitBoxArith`, `splitRadL`, `splitGenL`, `splitRadR`, `splitGenR`,
  `extNat`, `extElem`, `SplitBoxReady`.
* `splitBoxFindProg`, `splitBoxLeftProg`.

## Main results

* `splitRadL_prod`, `splitRadR_prod`, `splitBox_prod_eq_evalHom`, `splitBox_of_monomial`,
  `splitBox_left_inj`.
* `splitBoxFindProg_isPure`, `splitBoxFindProg_spec`.
* `splitBoxLeftProg_isDetFS`, `splitBoxLeftProg_bounds`, `splitBoxLeftProg_spec`.
-/

public section

namespace Papers.arxiv_2606_23162

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

private theorem setReg_regs_ite (s : RAMState) (r t v : ℕ) :
    (s.setReg t v).regs r = if r = t then v else s.regs r := by
  by_cases h : r = t
  · subst h; simp [RAMState.setReg_regs_same]
  · simp [h]

private theorem ne_of_out_t1 {r t : ℕ} (hr : r < 110 ∨ r ≥ 125) (ht1 : 110 ≤ t) (ht2 : t < 125) :
    r ≠ t := by omega

/-! ### Arithmetic & Group Predicates for Balanced Split-Box -/

/-- Magma-independent arithmetic precondition on the BSGS subgroup state `(B, t, arrK, regHSize)`.
-/
structure GenPSArith (s : RAMState) : Prop where
  /-- `1 ≤ B`. -/
  hB1 : 1 ≤ s.regs regPSB
  /-- `B < 2 ^ bitsB`. -/
  hBbits : s.regs regPSB < 2 ^ s.regs regBitsB
  /-- `regB2 = B * B`. -/
  hB2 : s.regs regB2 = s.regs regPSB * s.regs regPSB
  /-- `B * B < 2 ^ bitsB2`. -/
  hB2bits : s.regs regB2 < 2 ^ s.regs regBitsB2
  /-- Every stored relative order is at least `2`. -/
  hK2 : ∀ i < s.regs regT, 2 ≤ s.arrs arrK i
  /-- `regHSize = ∏_{i < t} arrK[i]`. -/
  hHSize : s.regs regHSize = ∏ i ∈ Finset.range (s.regs regT), s.arrs arrK i
  /-- Subgroup size is capped by `B * B`. -/
  hHle : s.regs regHSize ≤ s.regs regB2
  /-- Number of generators is strictly smaller than `bitsB2`. -/
  ht_lt : s.regs regT < s.regs regBitsB2

/-- Magma-independent arithmetic postcondition established by `buildSplitBoxProg`. -/
structure SplitBoxArith (s : RAMState) : Prop where
  /-- Input arithmetic invariant is preserved. -/
  arith : GenPSArith s
  /-- Left table size is positive. -/
  hLenL_pos : 1 ≤ s.regs regLenL
  /-- Left table size upper bound `< 2 * B + 2`. -/
  hLenL_lt : s.regs regLenL < 2 * s.regs regPSB + 2
  /-- Right table size is positive. -/
  hLenR_pos : 1 ≤ s.regs regLenR
  /-- Right table size upper bound `< 2 * B + 2`. -/
  hLenR_lt : s.regs regLenR < 2 * s.regs regPSB + 2
  /-- Bit bound `bitsL ≤ bitsB + 2`. -/
  hBitsL_le : s.regs regBitsL ≤ s.regs regBitsB + 2
  /-- `lenL < 2 ^ bitsL`. -/
  hLenL_bits : s.regs regLenL < 2 ^ s.regs regBitsL
  /-- Trivial case `t = 0`. -/
  hZero : s.regs regT = 0 → s.regs regLenL = 1 ∧ s.regs regLenR = 1 ∧ s.regs regBitsL = 1
  /-- Split index `< t` when `t ≥ 1`. -/
  hSplitIdx : 0 < s.regs regT → s.regs regSplitIdx < s.regs regT
  /-- Prefix product `regPrefL = ∏_{i < s} arrK[i]`. -/
  hPrefL : 0 < s.regs regT →
    s.regs regPrefL = ∏ i ∈ Finset.range (s.regs regSplitIdx), s.arrs arrK i
  /-- Split divisor `1 ≤ d ≤ K_s`. -/
  hSplitD : 0 < s.regs regT →
    1 ≤ s.regs regSplitD ∧ s.regs regSplitD ≤ s.arrs arrK (s.regs regSplitIdx)
  /-- Split quotient count `1 ≤ Q_s` and `K_s ≤ d * Q_s`. -/
  hSplitQ : 0 < s.regs regT →
    1 ≤ s.regs regSplitQ ∧
    s.arrs arrK (s.regs regSplitIdx) ≤ s.regs regSplitD * s.regs regSplitQ
  /-- Exact left table size `lenL = P_L * d`. -/
  hLenL_eq : 0 < s.regs regT → s.regs regLenL = s.regs regPrefL * s.regs regSplitD
  /-- Exact right table size `lenR = Q_s * P_R`. -/
  hLenR_eq : 0 < s.regs regT →
    s.regs regLenR = s.regs regSplitQ *
      ∏ k ∈ Finset.range (s.regs regT - 1 - s.regs regSplitIdx),
        s.arrs arrK (s.regs regSplitIdx + 1 + k)
  /-- Left key array `arrSLK[0..lenL-1]` is sorted (even on arbitrary magmas). -/
  hSortedL : ∀ i j, i ≤ j → j < s.regs regLenL → s.arrs arrSLK i ≤ s.arrs arrSLK j

/-- Left mixed-radix bases `[K_0, …, K_{s-1}, d]`. -/
@[expose]
def splitRadL (K : ℕ → ℕ) (sIdx d j : ℕ) : ℕ :=
  if j < sIdx then K j else d

/-- Characterization of `splitRadL`. -/
theorem splitRadL_eq (K : ℕ → ℕ) (sIdx d j : ℕ) :
    splitRadL K sIdx d j = if j < sIdx then K j else d := rfl

/-- Left generators `[a_0, …, a_s]`. -/
@[expose]
def splitGenL {G : Type} (a : ℕ → G) (j : ℕ) : G :=
  a j

/-- Characterization of `splitGenL`. -/
theorem splitGenL_eq {G : Type} (a : ℕ → G) (j : ℕ) : splitGenL a j = a j := rfl

/-- Right mixed-radix bases `[Q_s, K_{s+1}, …, K_{t-1}]`. -/
@[expose]
def splitRadR (K : ℕ → ℕ) (sIdx Q k : ℕ) : ℕ :=
  if k = 0 then Q else K (sIdx + k)

/-- Characterization of `splitRadR`. -/
theorem splitRadR_eq (K : ℕ → ℕ) (sIdx Q k : ℕ) :
    splitRadR K sIdx Q k = if k = 0 then Q else K (sIdx + k) := rfl

/-- Right inverse generators `[(a_s ^ d)⁻¹, a_{s+1}⁻¹, …, a_{t-1}⁻¹]`. -/
@[expose]
def splitGenR {G : Type} [CommGroup G] (a : ℕ → G) (sIdx d k : ℕ) : G :=
  if k = 0 then (a sIdx ^ d)⁻¹ else (a (sIdx + k))⁻¹

/-- Characterization of `splitGenR`. -/
theorem splitGenR_eq {G : Type} [CommGroup G] (a : ℕ → G) (sIdx d k : ℕ) :
    splitGenR a sIdx d k = if k = 0 then (a sIdx ^ d)⁻¹ else (a (sIdx + k))⁻¹ := rfl

/-- Helper extending `Fin t → ℕ` by `1` outside `< t`. -/
@[expose]
def extNat {t : ℕ} (f : Fin t → ℕ) (j : ℕ) : ℕ :=
  if h : j < t then f ⟨j, h⟩ else 1

/-- Characterization of `extNat`. -/
theorem extNat_eq {t : ℕ} (f : Fin t → ℕ) (j : ℕ) :
    extNat f j = if h : j < t then f ⟨j, h⟩ else 1 := rfl

/-- Helper extending `Fin t → G` by `1` outside `< t`. -/
@[expose]
def extElem {G : Type} [CommGroup G] {t : ℕ} (a : Fin t → G) (j : ℕ) : G :=
  if h : j < t then a ⟨j, h⟩ else 1

/-- Characterization of `extElem`. -/
theorem extElem_eq {G : Type} [CommGroup G] {t : ℕ} (a : Fin t → G) (j : ℕ) :
    extElem a j = if h : j < t then a ⟨j, h⟩ else 1 := rfl

/-- Full group-level invariant established by `buildSplitBoxProg` on `(s, ω)` for `inv`. -/
structure SplitBoxReady {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    (s : RAMState) (ω : O.Ω) (inv : GenPSInv O s ω) : Prop where
  /-- Arithmetic split-box invariant holds. -/
  arith : SplitBoxArith s
  /-- Trivial case `t = 0`: both tables hold the identity handle at index `0`. -/
  hZero : inv.t = 0 →
    O.decode ω (s.arrs arrSLK 0) = some 1 ∧ O.decode ω (s.arrs arrSRK 0) = some 1
  /-- Left key array `arrSLK[0..lenL-1]` is sorted. -/
  hSortedL : 0 < inv.t →
    ∀ i j, i ≤ j → j < s.regs regLenL → s.arrs arrSLK i ≤ s.arrs arrSLK j
  /-- Every left-table entry `(arrSLK[i], arrSLV[i])` decodes to its mixed-radix product. -/
  hTabL : 0 < inv.t → ∀ i < s.regs regLenL,
    s.arrs arrSLV i < s.regs regLenL ∧
    O.decode ω (s.arrs arrSLK i) =
      some (mixedRadixProd (splitRadL (extNat inv.K) (s.regs regSplitIdx) (s.regs regSplitD))
        (splitGenL (extElem inv.a)) (s.regs regSplitIdx + 1) (s.arrs arrSLV i))
  /-- Every left code `codeL < lenL` appears in `(arrSLK, arrSLV)`. -/
  hHasL : 0 < inv.t → ∀ codeL < s.regs regLenL,
    ∃ i < s.regs regLenL, s.arrs arrSLV i = codeL ∧
      O.decode ω (s.arrs arrSLK i) =
        some (mixedRadixProd (splitRadL (extNat inv.K) (s.regs regSplitIdx) (s.regs regSplitD))
          (splitGenL (extElem inv.a)) (s.regs regSplitIdx + 1) codeL)
  /-- Every right-table entry `codeR < lenR` decodes to its inverse mixed-radix product. -/
  hTabR : 0 < inv.t → ∀ codeR < s.regs regLenR,
    O.decode ω (s.arrs arrSRK codeR) =
      some (mixedRadixProd (splitRadR (extNat inv.K) (s.regs regSplitIdx) (s.regs regSplitQ))
        (splitGenR (extElem inv.a) (s.regs regSplitIdx) (s.regs regSplitD))
        (inv.t - s.regs regSplitIdx) codeR) ∧
    s.arrs arrSRV codeR = codeR

/-! ### Pure Algebraic Split-Box Identities -/

/-- Product of left split-box radices equals `(∏_{j < sIdx} K j) * d`. -/
theorem splitRadL_prod {t sIdx d : ℕ} (K : Fin t → ℕ) :
    ∏ j ∈ Finset.range (sIdx + 1), splitRadL (extNat K) sIdx d j =
      (∏ j ∈ Finset.range sIdx, extNat K j) * d := by
  rw [Finset.prod_range_succ]
  simp only [splitRadL, lt_irrefl, ↓reduceIte]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]

/-- Product of right split-box radices equals `Q * ∏_{k < t - 1 - sIdx} K (sIdx + 1 + k)`. -/
theorem splitRadR_prod {t sIdx Q : ℕ} (K : Fin t → ℕ) (hs : sIdx < t) :
    ∏ k ∈ Finset.range (t - sIdx), splitRadR (extNat K) sIdx Q k =
      Q * ∏ k ∈ Finset.range (t - 1 - sIdx), extNat K (sIdx + 1 + k) := by
  have hsub : t - sIdx = (t - 1 - sIdx) + 1 := by omega
  rw [hsub, Finset.prod_range_succ', mul_comm]
  simp only [splitRadR, ↓reduceIte]
  congr 1
  exact Finset.prod_congr rfl fun k _ => by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1; omega

/-- Combining a left split-box product and the inverse of a right split-box product yields the full
monomial product `evalHom u`. -/
theorem splitBox_prod_eq_evalHom {G : Type} [CommGroup G] {t sIdx d Q : ℕ}
    {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {a : Fin t → G}
    (hK2 : ∀ i, 2 ≤ K i)
    (hrel : ∀ i : Fin t,
      a i ^ K i = ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i), a j ^ L i j)
    (hs : sIdx < t) (codeL codeR : ℕ) (e : Fin t → ℕ) (he_lt : ∀ j : Fin t, e j < K j)
    (he_l : ∀ j : Fin t, j.val < sIdx →
      e j = mixedRadixDigit (splitRadL (extNat K) sIdx d) codeL j.val)
    (he_s : e ⟨sIdx, hs⟩ =
      mixedRadixDigit (splitRadL (extNat K) sIdx d) codeL sIdx +
      d * mixedRadixDigit (splitRadR (extNat K) sIdx Q) codeR 0)
    (he_r : ∀ j : Fin t, sIdx < j.val →
      e j = mixedRadixDigit (splitRadR (extNat K) sIdx Q) codeR (j.val - sIdx)) :
    let hK : ∀ i, 0 < K i := fun i => by have := hK2 i; omega
    let u : MonomialGroup K L hK := ⟨fun j => ⟨e j, he_lt j⟩⟩
    evalHom K L hK a hrel u *
      mixedRadixProd (splitRadR (extNat K) sIdx Q) (splitGenR (extElem a) sIdx d) (t - sIdx) codeR
      = mixedRadixProd (splitRadL (extNat K) sIdx d) (splitGenL (extElem a)) (sIdx + 1) codeL := by
  intro hK u
  rw [evalHom_apply]
  let f : ℕ → G := fun j => if h : j < t then a ⟨j, h⟩ ^ e ⟨j, h⟩ else 1
  have hL_eq : mixedRadixProd (splitRadL (extNat K) sIdx d) (splitGenL (extElem a))
      (sIdx + 1) codeL =
      (∏ j ∈ Finset.range sIdx, f j) *
      a ⟨sIdx, hs⟩ ^ mixedRadixDigit (splitRadL (extNat K) sIdx d) codeL sIdx := by
    simp only [mixedRadixProd_eq]
    rw [Finset.prod_range_succ]
    simp only [splitGenL, extElem, hs, ↓reduceDIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjs : j < sIdx := Finset.mem_range.mp hj
    have hjt : j < t := lt_trans hjs hs
    simp only [f, hjt, ↓reduceDIte]
    rw [he_l ⟨j, hjt⟩ hjs]
  have hR_eq : mixedRadixProd (splitRadR (extNat K) sIdx Q) (splitGenR (extElem a) sIdx d)
      (t - sIdx) codeR =
      (a ⟨sIdx, hs⟩ ^ (d * mixedRadixDigit (splitRadR (extNat K) sIdx Q) codeR 0))⁻¹ *
      (∏ k ∈ Finset.range (t - 1 - sIdx),
        extElem a (sIdx + 1 + k) ^
          mixedRadixDigit (splitRadR (extNat K) sIdx Q) codeR (k + 1))⁻¹ := by
    simp only [mixedRadixProd_eq]
    have hsub : t - sIdx = (t - 1 - sIdx) + 1 := by omega
    rw [hsub, Finset.prod_range_succ', mul_comm]
    simp only [splitGenR, ↓reduceIte, extElem, hs, ↓reduceDIte, inv_pow, ← pow_mul]
    congr 1
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, inv_pow]
    rw [show sIdx + (k + 1) = sIdx + 1 + k by omega]
  have hU_eq : (∏ i : Fin t, a i ^ (u.exp i).val) =
      (∏ j ∈ Finset.range sIdx, f j) *
      a ⟨sIdx, hs⟩ ^ e ⟨sIdx, hs⟩ *
      (∏ k ∈ Finset.range (t - 1 - sIdx),
        extElem a (sIdx + 1 + k) ^
          mixedRadixDigit (splitRadR (extNat K) sIdx Q) codeR (k + 1)) := by
    have hf_eq : (∏ i : Fin t, a i ^ (u.exp i).val) = ∏ i : Fin t, f i.val :=
      Finset.prod_congr rfl fun i _ => by simp [f, u, i.isLt]
    rw [hf_eq, Fin.prod_univ_eq_prod_range f]
    have ht_split : t = sIdx + 1 + (t - 1 - sIdx) := by omega
    conv_lhs => rw [ht_split, Finset.prod_range_add, Finset.prod_range_succ]
    congr 1
    · congr 1; simp [f, hs]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hkt : sIdx + 1 + k < t := by have := Finset.mem_range.mp hk; omega
      have hgt : sIdx < sIdx + 1 + k := by omega
      have hsubk : sIdx + 1 + k - sIdx = k + 1 := by omega
      simp only [f, hkt, ↓reduceDIte, extElem]
      rw [he_r ⟨sIdx + 1 + k, hkt⟩ hgt, hsubk]
  rw [hU_eq, hR_eq, hL_eq, he_s, pow_add]
  have h1 : ∀ (A B C D : G), (A * (B * C) * D) * (C⁻¹ * D⁻¹) = A * B := by
    intro A B C D
    calc (A * (B * C) * D) * (C⁻¹ * D⁻¹)
        = (A * B) * (C * C⁻¹) * (D * D⁻¹) := by ac_rfl
      _ = A * B := by simp
  exact h1 _ _ _ _

/-- Every element `u : MonomialGroup K L hK` splits into valid codes `codeL < P_L * d` and
`codeR < Q * P_R` satisfying the meet-in-the-middle equation and the coordinate-`s` guard. -/
theorem splitBox_of_monomial {G : Type} [CommGroup G] {t sIdx d Q : ℕ}
    {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {a : Fin t → G}
    (hK2 : ∀ i, 2 ≤ K i)
    (hrel : ∀ i : Fin t,
      a i ^ K i = ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i), a j ^ L i j)
    (hs : sIdx < t) (hd1 : 1 ≤ d) (hdQ : K ⟨sIdx, hs⟩ ≤ d * Q)
    (u : MonomialGroup K L (fun i => by have := hK2 i; omega)) :
    let radL := splitRadL (extNat K) sIdx d
    let radR := splitRadR (extNat K) sIdx Q
    ∃ codeL codeR : ℕ,
      codeL < (∏ j ∈ Finset.range sIdx, extNat K j) * d ∧
      codeR < Q * ∏ k ∈ Finset.range (t - 1 - sIdx), extNat K (sIdx + 1 + k) ∧
      mixedRadixDigit radL codeL sIdx + d * mixedRadixDigit radR codeR 0 =
        (u.exp ⟨sIdx, hs⟩).val ∧
      evalHom K L (fun i => by have := hK2 i; omega) a hrel u *
        mixedRadixProd radR (splitGenR (extElem a) sIdx d) (t - sIdx) codeR =
        mixedRadixProd radL (splitGenL (extElem a)) (sIdx + 1) codeL := by
  intro radL radR
  let dL : ℕ → ℕ := fun j =>
    if h : j < sIdx then (u.exp ⟨j, lt_trans h hs⟩).val else (u.exp ⟨sIdx, hs⟩).val % d
  let dR : ℕ → ℕ := fun k =>
    if k = 0 then (u.exp ⟨sIdx, hs⟩).val / d
    else if h : sIdx + k < t then (u.exp ⟨sIdx + k, h⟩).val else 0
  have hdL : ∀ j < sIdx + 1, dL j < radL j := by
    intro j hj
    dsimp only [dL, radL, splitRadL]
    split_ifs with h
    · simp only [extNat, lt_trans h hs, ↓reduceDIte]; exact (u.exp ⟨j, lt_trans h hs⟩).isLt
    · exact Nat.mod_lt _ (by omega)
  have hdR : ∀ k < t - sIdx, dR k < radR k := by
    intro k hk
    dsimp only [dR, radR, splitRadR]
    split_ifs with h0 hlt
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hltS := (u.exp ⟨sIdx, hs⟩).isLt
      rw [mul_comm]; exact lt_of_lt_of_le hltS hdQ
    · simp only [extNat, hlt, ↓reduceDIte]; exact (u.exp ⟨sIdx + k, hlt⟩).isLt
    · omega
  refine ⟨mixedRadixEncode radL dL (sIdx + 1), mixedRadixEncode radR dR (t - sIdx), ?_, ?_, ?_, ?_⟩
  · rw [← splitRadL_prod K]; exact mixedRadixEncode_lt hdL
  · rw [← splitRadR_prod K hs]; exact mixedRadixEncode_lt hdR
  · rw [mixedRadixDigit_encode hdL (by omega), mixedRadixDigit_encode hdR (by omega)]
    dsimp only [dL, dR]; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
    rw [add_comm]; exact Nat.div_add_mod _ _
  · have hEq := splitBox_prod_eq_evalHom hK2 hrel hs
      (mixedRadixEncode radL dL (sIdx + 1)) (mixedRadixEncode radR dR (t - sIdx))
      (fun j => (u.exp j).val) (fun j => (u.exp j).isLt)
      (fun j hj => by
        rw [mixedRadixDigit_encode hdL (by omega)]
        dsimp only [dL]; simp [hj])
      (by
        rw [mixedRadixDigit_encode hdL (by omega), mixedRadixDigit_encode hdR (by omega)]
        dsimp only [dL, dR]; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
        rw [add_comm]; exact (Nat.div_add_mod _ _).symm)
      (fun j hj => by
        rw [mixedRadixDigit_encode hdR (by omega)]
        have hne : j.val - sIdx ≠ 0 := by omega
        have hsum : sIdx + (j.val - sIdx) = j.val := by omega
        have hlt : sIdx + (j.val - sIdx) < t := by omega
        dsimp only [dR]; simp only [hne, ↓reduceIte, hlt, ↓reduceDIte]
        exact congrArg (fun x => (u.exp x).val) (Fin.ext hsum.symm))
    have hu_eq : (⟨fun j => ⟨(u.exp j).val, (u.exp j).isLt⟩⟩ :
        MonomialGroup K L (fun i => by have := hK2 i; omega)) = u := by
      ext j; rfl
    simpa [hu_eq] using hEq

/-- The left split-box map `codeL ↦ mixedRadixProd radL genL (sIdx + 1) codeL` is injective on
`codeL < P_L * d` whenever `evalHom` is injective and `d ≤ K_s`. -/
theorem splitBox_left_inj {G : Type} [CommGroup G] {t sIdx d : ℕ}
    {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {a : Fin t → G}
    (hK2 : ∀ i, 2 ≤ K i)
    (hrel : ∀ i : Fin t,
      a i ^ K i = ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i), a j ^ L i j)
    (hinj : Function.Injective (evalHom K L (fun i => by have := hK2 i; omega) a hrel))
    (hs : sIdx < t) (hd1 : 1 ≤ d) (hdK : d ≤ K ⟨sIdx, hs⟩)
    {c₁ c₂ : ℕ}
    (hc₁ : c₁ < (∏ j ∈ Finset.range sIdx, extNat K j) * d)
    (hc₂ : c₂ < (∏ j ∈ Finset.range sIdx, extNat K j) * d)
    (heq : mixedRadixProd (splitRadL (extNat K) sIdx d) (splitGenL (extElem a)) (sIdx + 1) c₁ =
      mixedRadixProd (splitRadL (extNat K) sIdx d) (splitGenL (extElem a)) (sIdx + 1) c₂) :
    c₁ = c₂ := by
  let hK : ∀ i, 0 < K i := fun i => by have := hK2 i; omega
  let radL := splitRadL (extNat K) sIdx d
  let mkU (c : ℕ) : MonomialGroup K L hK :=
    ⟨fun j =>
      if h1 : j.val < sIdx then
        ⟨mixedRadixDigit radL c j.val, by
          have hlt := mixedRadixDigit_lt (rad := radL) (code := c) (j := j.val) (by
            simp only [radL, splitRadL, h1, ↓reduceIte, extNat, j.isLt, ↓reduceDIte]; exact hK j)
          simpa [radL, splitRadL, h1, extNat, j.isLt] using hlt⟩
      else if h2 : j.val = sIdx then
        ⟨mixedRadixDigit radL c sIdx, by
          have hlt := mixedRadixDigit_lt (rad := radL) (code := c) (j := sIdx) (by
            simp only [radL, splitRadL, lt_irrefl, ↓reduceIte]; omega)
          simp only [radL, splitRadL, lt_irrefl, ↓reduceIte] at hlt
          have hKj : K j = K ⟨sIdx, hs⟩ := congrArg K (Fin.ext h2)
          rw [hKj]; exact lt_of_lt_of_le hlt hdK⟩
      else ⟨0, hK j⟩⟩
  have heval : ∀ c, evalHom K L hK a hrel (mkU c) =
      mixedRadixProd radL (splitGenL (extElem a)) (sIdx + 1) c := by
    intro c
    rw [evalHom_apply]
    let g : ℕ → G := fun j => if h : j < t then a ⟨j, h⟩ ^ ((mkU c).exp ⟨j, h⟩).val else 1
    have hg : (∏ i : Fin t, a i ^ ((mkU c).exp i).val) = ∏ i : Fin t, g i.val :=
      Finset.prod_congr rfl fun i _ => by simp [g, i.isLt]
    rw [hg, Fin.prod_univ_eq_prod_range g]
    have hsplit : t = sIdx + 1 + (t - 1 - sIdx) := by omega
    conv_lhs => rw [hsplit, Finset.prod_range_add]
    have htail : ∏ x ∈ Finset.range (t - 1 - sIdx), g (sIdx + 1 + x) = 1 :=
      Finset.prod_eq_one fun x hx => by
        have hlt : sIdx + 1 + x < t := by have := Finset.mem_range.mp hx; omega
        have hn1 : ¬ (sIdx + 1 + x < sIdx) := by omega
        have hn2 : sIdx + 1 + x ≠ sIdx := by omega
        simp [g, hlt, mkU, hn1, hn2]
    rw [htail, mul_one, Finset.prod_range_succ]
    simp only [mixedRadixProd_eq]
    rw [Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hjs : j < sIdx := Finset.mem_range.mp hj
      have hjt : j < t := lt_trans hjs hs
      simp [g, mkU, hjs, hjt, splitGenL, extElem]
    · simp [g, mkU, hs, splitGenL, extElem]
  have huEq : mkU c₁ = mkU c₂ := hinj (by rw [heval, heval, heq])
  have hdig : ∀ j < sIdx + 1, mixedRadixDigit radL c₁ j = mixedRadixDigit radL c₂ j := by
    intro j hj
    have hjt : j < t := by omega
    have hjeq := congrArg (fun u : MonomialGroup K L hK => (u.exp ⟨j, hjt⟩).val) huEq
    by_cases hjs : j < sIdx
    · simpa [mkU, hjs] using hjeq
    · have hje : j = sIdx := by omega
      subst hje
      simpa [mkU] using hjeq
  have huniq : ∀ m x₁ x₂,
      (∀ i < m, 0 < radL i) →
      x₁ < ∏ i ∈ Finset.range m, radL i →
      x₂ < ∏ i ∈ Finset.range m, radL i →
      (∀ j < m, mixedRadixDigit radL x₁ j = mixedRadixDigit radL x₂ j) →
      x₁ = x₂ := by
    intro m
    induction m with
    | zero => intro _ _ _ h1 h2 _; simp at h1 h2; omega
    | succ m ih =>
      intro x₁ x₂ hpos hx₁ hx₂ hd
      set P := ∏ i ∈ Finset.range m, radL i
      have hP : 0 < P :=
        Finset.prod_pos fun i hi => hpos i (by have := Finset.mem_range.mp hi; omega)
      rw [Finset.prod_range_succ] at hx₁ hx₂
      have hq₁ : x₁ / P < radL m := (Nat.div_lt_iff_lt_mul hP).mpr (by rw [mul_comm]; exact hx₁)
      have hq₂ : x₂ / P < radL m := (Nat.div_lt_iff_lt_mul hP).mpr (by rw [mul_comm]; exact hx₂)
      have hqm : x₁ / P = x₂ / P := by
        have hdm := hd m (by omega)
        simp only [mixedRadixDigit_eq] at hdm
        rwa [Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] at hdm
      have hr : x₁ % P = x₂ % P := ih (x₁ % P) (x₂ % P) (fun i hi => hpos i (by omega))
        (Nat.mod_lt _ hP) (Nat.mod_lt _ hP) (fun j hj => by
          have h1 : x₁ = (x₁ / P) * P + x₁ % P := by
            rw [mul_comm]; exact (Nat.div_add_mod x₁ P).symm
          have h2 : x₂ = (x₂ / P) * P + x₂ % P := by
            rw [mul_comm]; exact (Nat.div_add_mod x₂ P).symm
          have hd1' := mixedRadixDigit_add_mul (rad := radL) (q := x₁ / P) (r := x₁ % P) hj
            (fun i hi => hpos i (by omega))
          have hd2' := mixedRadixDigit_add_mul (rad := radL) (q := x₂ / P) (r := x₂ % P) hj
            (fun i hi => hpos i (by omega))
          rw [← h1] at hd1'; rw [← h2] at hd2'
          rw [← hd1', ← hd2']; exact hd j (by omega))
      have h1 := Nat.div_add_mod x₁ P
      have h2 := Nat.div_add_mod x₂ P
      rw [hqm, hr] at h1; linarith
  refine huniq (sIdx + 1) c₁ c₂ (fun i hi => ?_) ?_ ?_ hdig
  · dsimp only [radL, splitRadL]; split_ifs with h
    · simp only [extNat, lt_trans h hs, ↓reduceDIte]; exact hK ⟨i, lt_trans h hs⟩
    · omega
  · rwa [splitRadL_prod K]
  · rwa [splitRadL_prod K]

/-! ### Step 1: Pure-RAM Split-Point Finder (`splitBoxFindProg`) -/

private def splitBoxFindBody : RAMStmt :=
  ramSeq
    [ .assign regT2_4 (.load arrK (.reg regT2_0)),
      .assign regT2_5 (.mul (.reg regT2_3) (.reg regT2_4)),
      .ite (.eq (.reg regT2_2) (.const 0))
        (.ite (.lt (.reg regSplitS) (.add (.reg regT2_5) (.const 1)))
          (ramSeq
            [ .assign regT2_2 (.const 1),
              .assign regSplitIdx (.reg regT2_0),
              .assign regPrefL (.reg regT2_3),
              .assign regSplitD (.div (.sub (.add (.reg regSplitS) (.reg regT2_3)) (.const 1))
                (.reg regT2_3)),
              .assign regSplitQ (.div (.sub (.add (.reg regT2_4) (.reg regSplitD)) (.const 1))
                (.reg regSplitD)) ])
          .skip)
        .skip,
      .assign regT2_3 (.reg regT2_5) ]

/-- Pure-RAM program finding the unique split coordinate `s < t`, prefix product `P_L`, divisor
`d`, quotient count `Q_s`, and bit bound `regBitsL = regBitsB + 2`. -/
def splitBoxFindProg : RAMStmt :=
  ramSeq
    [ .assign regT2_2 (.const 0),
      .assign regT2_3 (.const 1),
      forUpProg regT2_0 regT2_1 (.reg regT) splitBoxFindBody,
      .assign regBitsL (.add (.reg regBitsB) (.const 2)) ]

/-- `splitBoxFindProg` is pure (`0` oracle queries). -/
theorem splitBoxFindProg_isPure : splitBoxFindProg.IsPure :=
  ⟨trivial, trivial,
   forUpProg_isPure
     ⟨trivial, trivial, ⟨⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩, trivial⟩,
      trivial⟩,
   trivial⟩

private theorem splitBoxFindBody_spec (s : RAMState) (j : ℕ) (hI : s.regs regT2_0 = j)
    (hL : s.regs regT2_1 = s.regs regT) :
    let K := s.arrs arrK
    let Kj := K j
    let pref := s.regs regT2_3
    let S := s.regs regSplitS
    let res := splitBoxFindBody.execPure s
    res.1.regs regT2_0 = j ∧ res.1.regs regT2_1 = s.regs regT ∧
    res.1.regs regT2_3 = pref * Kj ∧
    res.1.arrs = s.arrs ∧
    (∀ r < 100, res.1.regs r = s.regs r) ∧
    res.1.regs regSplitS = S ∧
    res.2 ≤ 50 ∧
    (s.regs regT2_2 = 0 → S ≤ pref * Kj →
      res.1.regs regT2_2 = 1 ∧
      res.1.regs regSplitIdx = j ∧
      res.1.regs regPrefL = pref ∧
      res.1.regs regSplitD = (S + pref - 1) / pref ∧
      res.1.regs regSplitQ = (Kj + (S + pref - 1) / pref - 1) / ((S + pref - 1) / pref)) ∧
    ((s.regs regT2_2 = 1 ∨ pref * Kj < S) →
      res.1.regs regT2_2 = s.regs regT2_2 ∧
      res.1.regs regSplitIdx = s.regs regSplitIdx ∧
      res.1.regs regPrefL = s.regs regPrefL ∧
      res.1.regs regSplitD = s.regs regSplitD ∧
      res.1.regs regSplitQ = s.regs regSplitQ) := by
  set Kj := s.arrs arrK j
  set pref := s.regs regT2_3
  set S := s.regs regSplitS
  set s1 := (s.setReg regT2_4 Kj).setReg regT2_5 (pref * Kj)
  by_cases hhit : s.regs regT2_2 = 0 ∧ S < pref * Kj + 1
  · set d := (S + pref - 1) / pref
    set Q := (Kj + d - 1) / d
    have hstep : splitBoxFindBody.execPure s =
        (((((((s1.setReg regT2_2 1).setReg regSplitIdx j).setReg regPrefL pref).setReg
          regSplitD d).setReg regSplitQ Q).setReg regT2_3 (pref * Kj)),
          (splitBoxFindBody.execPure s).2) ∧ (splitBoxFindBody.execPure s).2 ≤ 50 := by
      simp only [splitBoxFindBody, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
        RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite, RAMExpr.eval_const,
        RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_sub,
        RAMExpr.eval_mul, RAMExpr.eval_div, RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const,
        RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_sub,
        RAMExpr.cost_mul, RAMExpr.cost_div, RAMExpr.cost_eq, RAMExpr.cost_lt, hI,
        RAMState.setReg_regs_same, RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_4),
        RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_5),
        RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_4),
        RAMState.setReg_regs_ne _ (by decide : regSplitS ≠ regT2_5),
        RAMState.setReg_regs_ne _ (by decide : regSplitS ≠ regT2_4),
        RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_2),
        RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_5),
        RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_4),
        RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regSplitIdx),
        RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_2),
        RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_5),
        RAMState.setReg_regs_ne _ (by decide : regSplitS ≠ regPrefL),
        RAMState.setReg_regs_ne _ (by decide : regSplitS ≠ regSplitIdx),
        RAMState.setReg_regs_ne _ (by decide : regSplitS ≠ regT2_2),
        RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regPrefL),
        RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regSplitD),
        RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regPrefL),
        RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regSplitIdx),
        RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regT2_2),
        RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regT2_5),
        RAMState.setReg_regs_ne _ (by decide : regT2_5 ≠ regSplitQ),
        RAMState.setReg_regs_ne _ (by decide : regT2_5 ≠ regSplitD),
        RAMState.setReg_regs_ne _ (by decide : regT2_5 ≠ regPrefL),
        RAMState.setReg_regs_ne _ (by decide : regT2_5 ≠ regSplitIdx),
        RAMState.setReg_regs_ne _ (by decide : regT2_5 ≠ regT2_2), hhit.1, hhit.2, ↓reduceIte,
        ite_one_ne_zero, Kj, pref, S, s1, d, Q]
      exact ⟨trivial, by omega⟩
    rw [hstep.1]; dsimp only
    refine ⟨by rw [← hI]; simp [s1],
      by rw [← hL]; simp [s1],
      by rw [RAMState.setReg_regs_same], by simp [s1],
      fun r hr => by
        simp only [s1, setReg_regs_ite]
        split_ifs
        all_goals first | rfl | (subst_vars; exact absurd hr (by decide)),
      by simp [s1, S],
      hstep.2,
      fun _ _ =>
        ⟨by simp [s1],
         by simp [s1],
         by simp [s1],
         by simp [s1, d],
         by simp [s1, Q, d, Kj]⟩,
      fun h => by
        rcases h with h1 | hlt
        · exact absurd h1 (by have := hhit.1; omega)
        · dsimp only [Kj, pref, S] at hhit hlt; omega⟩
  · have hstep : splitBoxFindBody.execPure s = (s1.setReg regT2_3 (pref * Kj),
        (splitBoxFindBody.execPure s).2) ∧ (splitBoxFindBody.execPure s).2 ≤ 50 := by
      by_cases hf : s.regs regT2_2 = 0
      · have hge : ¬ (S < pref * Kj + 1) := fun h => hhit ⟨hf, h⟩
        simp only [splitBoxFindBody, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
          RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
          RAMExpr.eval_sub, RAMExpr.eval_mul, RAMExpr.eval_div, RAMExpr.eval_eq, RAMExpr.eval_lt,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
          RAMExpr.cost_sub, RAMExpr.cost_mul, RAMExpr.cost_div, RAMExpr.cost_eq, RAMExpr.cost_lt,
          hI, RAMState.setReg_regs_same,
          RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_4),
          RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_5),
          RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_4),
          RAMState.setReg_regs_ne _ (by decide : regSplitS ≠ regT2_5),
          RAMState.setReg_regs_ne _ (by decide : regSplitS ≠ regT2_4), hf, hge, ↓reduceIte,
          ite_one_ne_zero, ite_zero_ne_zero, Kj, pref, S, s1]
        exact ⟨trivial, by omega⟩
      · simp only [splitBoxFindBody, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
          RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
          RAMExpr.eval_sub, RAMExpr.eval_mul, RAMExpr.eval_div, RAMExpr.eval_eq, RAMExpr.eval_lt,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
          RAMExpr.cost_sub, RAMExpr.cost_mul, RAMExpr.cost_div, RAMExpr.cost_eq, RAMExpr.cost_lt,
          hI, RAMState.setReg_regs_same,
          RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_4),
          RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_5),
          RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_4), hf, ↓reduceIte,
          ite_zero_ne_zero, Kj, pref, s1]
        exact ⟨trivial, by omega⟩
    rw [hstep.1]; dsimp only
    refine ⟨by rw [← hI]; simp [s1],
      by rw [← hL]; simp [s1],
      by rw [RAMState.setReg_regs_same], by simp [s1],
      fun r hr => by
        simp only [s1, setReg_regs_ite]
        split_ifs
        all_goals first | rfl | (subst_vars; exact absurd hr (by decide)),
      by simp [s1, S], hstep.2,
      fun h0 hle => absurd ⟨h0, by dsimp only [Kj, pref, S] at hle ⊢; omega⟩ hhit,
      fun _ =>
        ⟨by simp [s1],
         by simp [s1],
         by simp [s1],
         by simp [s1],
         by simp [s1]⟩⟩

/-- Exact arithmetic specification of `splitBoxFindProg` under `GenPSArith`. -/
theorem splitBoxFindProg_spec (s₀ : RAMState) (hA : GenPSArith s₀)
    (ht : 0 < s₀.regs regT) (hS : s₀.regs regSplitS = Nat.sqrt (s₀.regs regHSize) + 1) :
    let res := splitBoxFindProg.execPure s₀
    let K := s₀.arrs arrK
    let t := s₀.regs regT
    let s := res.1.regs regSplitIdx
    let P_L := res.1.regs regPrefL
    let d := res.1.regs regSplitD
    let Q := res.1.regs regSplitQ
    let B := s₀.regs regPSB
    s < t ∧
    P_L = ∏ i ∈ Finset.range s, K i ∧
    1 ≤ d ∧ d ≤ K s ∧
    1 ≤ Q ∧ K s ≤ d * Q ∧
    1 ≤ P_L * d ∧ P_L * d < 2 * B + 2 ∧
    1 ≤ Q * ∏ k ∈ Finset.range (t - 1 - s), K (s + 1 + k) ∧
    Q * ∏ k ∈ Finset.range (t - 1 - s), K (s + 1 + k) < 2 * B + 2 ∧
    res.1.regs regBitsL = s₀.regs regBitsB + 2 ∧
    P_L * d < 2 ^ res.1.regs regBitsL ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r < 100, res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 60 * t + 20 := by
  set K := s₀.arrs arrK
  set t := s₀.regs regT
  set M := s₀.regs regHSize
  set B := s₀.regs regPSB
  set S := s₀.regs regSplitS
  have hM2 : 2 ≤ M := by
    rw [show M = ∏ i ∈ Finset.range t, K i from hA.hHSize]
    have h1 : 2 ≤ K 0 := hA.hK2 0 ht
    have hsub : Finset.range 1 ⊆ Finset.range t := Finset.range_mono ht
    have hrem : 1 ≤ ∏ i ∈ Finset.range t \ Finset.range 1, K i :=
      Finset.one_le_prod fun i hi => by
        have : 2 ≤ K i := hA.hK2 i (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1); omega
    calc 2 ≤ K 0 := h1
      _ = ∏ i ∈ Finset.range 1, K i := by simp
      _ ≤ (∏ i ∈ Finset.range t \ Finset.range 1, K i) * (∏ i ∈ Finset.range 1, K i) :=
            Nat.le_mul_of_pos_left _ hrem
      _ = ∏ i ∈ Finset.range t, K i := Finset.prod_sdiff hsub
  have hS2 : 2 ≤ S := by
    have : 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by omega)
    omega
  have hS_le_M : S ≤ M := by
    have hlt : Nat.sqrt M < M := by
      by_contra hge
      have hsq : M * M ≤ Nat.sqrt M * Nat.sqrt M :=
        Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
      have hle : Nat.sqrt M * Nat.sqrt M ≤ M := Nat.sqrt_le M
      nlinarith
    omega
  have hM_lt_S2 : M < S * S := by rw [hS, ← sq]; exact Nat.lt_succ_sqrt' M
  have hS_le_B1 : S ≤ B + 1 := by
    have hle : M ≤ B * B := by rw [← hA.hB2]; exact hA.hHle
    have hsq : Nat.sqrt M ≤ B := by
      calc Nat.sqrt M ≤ Nat.sqrt (B * B) := Nat.sqrt_le_sqrt hle
        _ = B := Nat.sqrt_eq B
    omega
  set s1 := (s₀.setReg regT2_2 0).setReg regT2_3 1
  let Inv (j : ℕ) (u : RAMState) : Prop :=
    u.regs regT2_3 = ∏ i ∈ Finset.range j, K i ∧
    (u.regs regT2_2 = 0 ∨ u.regs regT2_2 = 1) ∧
    (u.regs regT2_2 = 0 → ∏ i ∈ Finset.range j, K i < S) ∧
    (u.regs regT2_2 = 1 →
      u.regs regSplitIdx < j ∧
      u.regs regPrefL = ∏ i ∈ Finset.range (u.regs regSplitIdx), K i ∧
      u.regs regPrefL < S ∧
      S ≤ u.regs regPrefL * K (u.regs regSplitIdx) ∧
      u.regs regSplitD = (S + u.regs regPrefL - 1) / u.regs regPrefL ∧
      u.regs regSplitQ =
        (K (u.regs regSplitIdx) + u.regs regSplitD - 1) / u.regs regSplitD) ∧
    u.regs regSplitS = S ∧
    u.arrs = s₀.arrs ∧
    (∀ r < 100, u.regs r = s₀.regs r)
  have hLoop := forUpProg_spec (by decide : regT2_0 ≠ regT2_1) (.reg regT) splitBoxFindBody s1
    Inv 50
    ⟨by simp [s1],
     Or.inl (by simp [s1]),
     fun _ => by simp; omega,
     fun h => by simp [s1] at h,
     by simp [s1, S],
     by simp [s1],
     fun r hr => by
       simp only [s1, setReg_regs_ite]
       split_ifs
       all_goals first | rfl | (subst_vars; exact absurd hr (by decide))⟩
    (fun j u hj hI hL ⟨huP, h01, h0, h1, huS, huA, huR⟩ => by
      have huT : u.regs regT = t := huR regT (by decide)
      have hs1T : RAMExpr.eval s1 (.reg regT) = t := by
        simp [s1, t]
      rw [hs1T] at hj hL
      have hB := splitBoxFindBody_spec u j hI (by rw [huT]; exact hL)
      rw [huP, huS, huA] at hB
      rcases hrB : splitBoxFindBody.execPure u with ⟨uB, cB⟩
      rw [hrB] at hB; dsimp only at hB
      obtain ⟨hBI, hBL, hBP, hBA, hBR, hBS, hBc, hBhit, hBkeep⟩ := hB
      refine ⟨hBI, by rw [hs1T, ← huT]; exact hBL,
        ⟨by rw [Finset.prod_range_succ, RAMState.setReg_regs_ne _ (by decide)]; exact hBP,
         ?_, ?_, ?_,
         by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hBS,
         by rw [RAMState.setReg_arrs]; exact hBA,
         fun r hr => by
           rw [RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega)]
           exact (hBR r hr).trans (huR r hr)⟩,
        hBc⟩
      · rcases h01 with hF0 | hF1
        · by_cases hge : S ≤ (∏ i ∈ Finset.range j, K i) * K j
          · right; rw [RAMState.setReg_regs_ne _ (by decide)]; exact (hBhit hF0 hge).1
          · left; rw [RAMState.setReg_regs_ne _ (by decide)]
            exact (hBkeep (Or.inr (not_le.mp hge))).1.trans hF0
        · right; rw [RAMState.setReg_regs_ne _ (by decide)]
          exact (hBkeep (Or.inl hF1)).1.trans hF1
      · intro hF0'
        rw [RAMState.setReg_regs_ne _ (by decide)] at hF0'
        dsimp only at hF0'
        rw [Finset.prod_range_succ]
        by_contra hge
        rcases h01 with hF0 | hF1
        · have := (hBhit hF0 (not_lt.mp hge)).1; omega
        · have := (hBkeep (Or.inl hF1)).1; omega
      · intro hF1'
        rw [RAMState.setReg_regs_ne _ (by decide)] at hF1'
        dsimp only at hF1'
        simp only [RAMState.setReg_regs_ne _ (by decide : regSplitIdx ≠ regT2_0),
          RAMState.setReg_regs_ne _ (by decide : regPrefL ≠ regT2_0),
          RAMState.setReg_regs_ne _ (by decide : regSplitD ≠ regT2_0),
          RAMState.setReg_regs_ne _ (by decide : regSplitQ ≠ regT2_0)]
        rcases h01 with hF0 | hF1
        · by_cases hge : S ≤ (∏ i ∈ Finset.range j, K i) * K j
          · obtain ⟨_, hIdx, hPL, hD, hQ⟩ := hBhit hF0 hge
            rw [hIdx, hPL, hD, hQ]
            exact ⟨by omega, rfl, h0 hF0, hge, rfl, rfl⟩
          · have := (hBkeep (Or.inr (not_le.mp hge))).1; omega
        · obtain ⟨_, hIdx, hPL, hD, hQ⟩ := hBkeep (Or.inl hF1)
          rw [hIdx, hPL, hD, hQ]
          obtain ⟨h1a, h1b, h1c, h1d, h1e, h1f⟩ := h1 hF1
          exact ⟨by omega, h1b, h1c, h1d, h1e, h1f⟩)
  have hs1T : RAMExpr.eval s1 (.reg regT) = t := by
    simp [s1, t]
  rw [hs1T] at hLoop
  set sL := (forUpProg regT2_0 regT2_1 (.reg regT) splitBoxFindBody |>.execPure s1).1
  set cL := (forUpProg regT2_0 regT2_1 (.reg regT) splitBoxFindBody |>.execPure s1).2
  have hfin : Inv t sL := hLoop.2.2.1
  have hcL : cL ≤ 1 + 6 + t * (50 + 7) := by simpa using hLoop.2.2.2
  have hF1 : sL.regs regT2_2 = 1 := by
    rcases hfin.2.1 with hF0 | hF1
    · have hlt := hfin.2.2.1 hF0
      have hM_eq : M = ∏ i ∈ Finset.range t, K i := hA.hHSize
      omega
    · exact hF1
  obtain ⟨hs_lt, hPL_eq, hPL_lt, hS_le_PLK, hD_eq, hQ_eq⟩ := hfin.2.2.2.1 hF1
  set s := sL.regs regSplitIdx
  set P_L := sL.regs regPrefL
  set d := sL.regs regSplitD
  set Q := sL.regs regSplitQ
  have hPL_pos : 1 ≤ P_L := by
    rw [hPL_eq]
    exact Finset.one_le_prod fun i hi => by
      have : 2 ≤ K i := hA.hK2 i (lt_trans (Finset.mem_range.mp hi) hs_lt); omega
  have hKs2 : 2 ≤ K s := hA.hK2 s hs_lt
  have hd1 : 1 ≤ d := by
    rw [hD_eq, Nat.le_div_iff_mul_le hPL_pos]; omega
  have hdK : d ≤ K s := by
    rw [hD_eq]
    have hlt : S + P_L - 1 < P_L * (K s + 1) := by
      have : P_L * (K s + 1) = P_L * K s + P_L := by ring
      omega
    have hdiv : (S + P_L - 1) / P_L < K s + 1 :=
      (Nat.div_lt_iff_lt_mul hPL_pos).mpr (by rw [mul_comm]; exact hlt)
    omega
  have hS_le_PLd : S ≤ P_L * d := by
    have hmod := Nat.div_add_mod (S + P_L - 1) P_L
    have hlt : (S + P_L - 1) % P_L < P_L := Nat.mod_lt _ hPL_pos
    rw [← hD_eq] at hmod; omega
  have hPLd_lt_2S : P_L * d < 2 * S := by
    have hmod := Nat.div_add_mod (S + P_L - 1) P_L
    rw [← hD_eq] at hmod; omega
  have hQ1 : 1 ≤ Q := by
    rw [hQ_eq, Nat.le_div_iff_mul_le hd1]; omega
  have hKs_le_dQ : K s ≤ d * Q := by
    have hmod := Nat.div_add_mod (K s + d - 1) d
    have hlt : (K s + d - 1) % d < d := Nat.mod_lt _ hd1
    rw [← hQ_eq] at hmod; omega
  have hdQ1_lt : d * (Q - 1) < K s := by
    have hmod := Nat.div_add_mod (K s + d - 1) d
    rw [← hQ_eq] at hmod
    have hsub : d * (Q - 1) + d = d * Q := by
      have : Q - 1 + 1 = Q := by omega
      calc d * (Q - 1) + d = d * (Q - 1 + 1) := by ring
        _ = d * Q := by rw [this]
    omega
  set P_R := ∏ k ∈ Finset.range (t - 1 - s), K (s + 1 + k)
  have hPR_pos : 1 ≤ P_R := Finset.one_le_prod fun k hk => by
    have : 2 ≤ K (s + 1 + k) := hA.hK2 (s + 1 + k) (by have := Finset.mem_range.mp hk; omega)
    omega
  have hM_fac : P_L * K s * P_R = M := by
    rw [show M = ∏ i ∈ Finset.range t, K i from hA.hHSize, hPL_eq]
    have ht_eq : t = s + 1 + (t - 1 - s) := by omega
    conv_rhs => rw [ht_eq, Finset.prod_range_add, Finset.prod_range_succ]
  have hPR_lt_S : P_R < S := by
    have hmul : S * P_R < S * S := calc
      S * P_R ≤ (P_L * d) * P_R := Nat.mul_le_mul_right P_R hS_le_PLd
      _ ≤ (P_L * K s) * P_R := Nat.mul_le_mul_right P_R (Nat.mul_le_mul_left P_L hdK)
      _ = M := hM_fac
      _ < S * S := hM_lt_S2
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hQ1PR_lt_S : (Q - 1) * P_R < S := by
    have hmul : S * ((Q - 1) * P_R) < S * S := calc
      S * ((Q - 1) * P_R) ≤ (P_L * d) * ((Q - 1) * P_R) := Nat.mul_le_mul_right _ hS_le_PLd
      _ = P_L * (d * (Q - 1)) * P_R := by ring
      _ < P_L * K s * P_R := by
            have h1 : P_L * (d * (Q - 1)) < P_L * K s :=
              Nat.mul_lt_mul_of_pos_left hdQ1_lt hPL_pos
            exact Nat.mul_lt_mul_of_pos_right h1 hPR_pos
      _ = M := hM_fac
      _ < S * S := hM_lt_S2
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hQPR_lt_2S : Q * P_R < 2 * S := by
    have h1 : Q * P_R = (Q - 1) * P_R + P_R := by
      have hq : Q - 1 + 1 = Q := by omega
      calc Q * P_R = (Q - 1 + 1) * P_R := by rw [hq]
        _ = (Q - 1) * P_R + P_R := by ring
    omega
  have hBitsB : sL.regs regBitsB = s₀.regs regBitsB := hfin.2.2.2.2.2.2 regBitsB (by decide)
  have hprog_eq : splitBoxFindProg.execPure s₀ =
      (sL.setReg regBitsL (s₀.regs regBitsB + 2), 4 + (cL + 4)) := by
    simp only [splitBoxFindProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
      RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add,
      RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add,
      show (s₀.setReg regT2_2 0).setReg regT2_3 1 = s1 from rfl, sL, cL, hBitsB]
    exact Prod.ext rfl (by dsimp only; omega)
  rw [hprog_eq]; dsimp only
  have h2pow : 2 * B + 2 ≤ 2 ^ (s₀.regs regBitsB + 2) := by
    have h1 : B + 1 ≤ 2 ^ s₀.regs regBitsB := hA.hBbits
    have h2 : 2 ^ (s₀.regs regBitsB + 2) = 4 * 2 ^ s₀.regs regBitsB := by ring
    have h3 : 1 ≤ B := hA.hB1
    omega
  refine ⟨by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hs_lt,
    by rw [RAMState.setReg_regs_ne _ (by decide), RAMState.setReg_regs_ne _ (by decide)]
       exact hPL_eq,
    by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hd1,
    by rw [RAMState.setReg_regs_ne _ (by decide), RAMState.setReg_regs_ne _ (by decide)]
       exact hdK,
    by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hQ1,
    by rw [RAMState.setReg_regs_ne _ (by decide), RAMState.setReg_regs_ne _ (by decide),
           RAMState.setReg_regs_ne _ (by decide)]; exact hKs_le_dQ,
    by rw [RAMState.setReg_regs_ne _ (by decide), RAMState.setReg_regs_ne _ (by decide)]
       exact Nat.mul_pos hPL_pos hd1,
    by rw [RAMState.setReg_regs_ne _ (by decide), RAMState.setReg_regs_ne _ (by decide)]
       change P_L * d < 2 * B + 2; omega,
    by rw [RAMState.setReg_regs_ne _ (by decide), RAMState.setReg_regs_ne _ (by decide)]
       exact Nat.mul_pos hQ1 hPR_pos,
    by rw [RAMState.setReg_regs_ne _ (by decide), RAMState.setReg_regs_ne _ (by decide)]
       change Q * P_R < 2 * B + 2; omega,
    by rw [RAMState.setReg_regs_same],
    by rw [RAMState.setReg_regs_ne _ (by decide), RAMState.setReg_regs_ne _ (by decide),
           RAMState.setReg_regs_same]
       change P_L * d < 2 ^ (s₀.regs regBitsB + 2); omega,
    by rw [RAMState.setReg_arrs]; exact hfin.2.2.2.2.2.1,
    fun r hr => by rw [RAMState.setReg_regs_ne _ (by have : regBitsL = 106 := rfl; omega)]
                   exact hfin.2.2.2.2.2.2 r hr,
    by omega⟩

/-! ### Step 2: Left Table `S_L` Builder & Sorter (`splitBoxLeftProg`) -/

private def splitBoxLeftFillProg : RAMStmt :=
  ramSeq
    [ forUpProg regT2_0 regT2_1 (.reg regSplitIdx)
        (ramSeq
          [ .store arrRad (.reg regT2_0) (.load arrK (.reg regT2_0)),
            .store arrRadGen (.reg regT2_0) (.load arrGen (.reg regT2_0)) ]),
      .store arrRad (.reg regSplitIdx) (.reg regSplitD),
      .store arrRadGen (.reg regSplitIdx) (.load arrGen (.reg regSplitIdx)),
      .assign regT2_11 (.add (.reg regSplitIdx) (.const 1)) ]

/-- Builds and sorts the left split-box table `S_L` in `(arrSLK, arrSLV)` of length `regLenL`. -/
def splitBoxLeftProg : RAMStmt :=
  ramSeq
    [ splitBoxLeftFillProg,
      buildRadixTableProg arrSLK arrSLV regT2_11 regLenL,
      mergeSortProg arrSLK arrSLV arrSortTK arrSortTV regLenL regBitsL
        regT1_0 regT1_1 regT1_2 regT1_3 regT1_4 regT1_5 regT1_6 regT1_7 regT1_8 regT1_9 regT1_10 ]

private theorem splitBoxLeftFillProg_isPure : splitBoxLeftFillProg.IsPure :=
  ⟨forUpProg_isPure ⟨trivial, trivial⟩, trivial, trivial, trivial⟩

/-- `splitBoxLeftProg` is `.oracleMul`-only (`IsDetFS`). -/
theorem splitBoxLeftProg_isDetFS : splitBoxLeftProg.IsDetFS :=
  ⟨splitBoxLeftFillProg_isPure.isDetFS, buildRadixTableProg_isDetFS ..,
   (mergeSortProg_isPure ..).isDetFS⟩

private theorem splitBoxLeftFillProg_spec (s₀ : RAMState) :
    let res := splitBoxLeftFillProg.execPure s₀
    let s := s₀.regs regSplitIdx
    res.1.regs regT2_11 = s + 1 ∧
    (∀ j < s + 1, res.1.arrs arrRad j =
      if j < s then s₀.arrs arrK j else s₀.regs regSplitD) ∧
    (∀ j < s + 1, res.1.arrs arrRadGen j = s₀.arrs arrGen j) ∧
    (∀ a, a ≠ arrRad → a ≠ arrRadGen → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 125, res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 20 * s + 30 := by
  set s := s₀.regs regSplitIdx
  let body : RAMStmt := ramSeq
    [ .store arrRad (.reg regT2_0) (.load arrK (.reg regT2_0)),
      .store arrRadGen (.reg regT2_0) (.load arrGen (.reg regT2_0)) ]
  let Inv (k : ℕ) (u : RAMState) : Prop :=
    (∀ j < k, u.arrs arrRad j = s₀.arrs arrK j ∧ u.arrs arrRadGen j = s₀.arrs arrGen j) ∧
    (∀ a, a ≠ arrRad → a ≠ arrRadGen → u.arrs a = s₀.arrs a) ∧
    (∀ r < 125, u.regs r = s₀.regs r)
  have hL := forUpProg_spec (by decide : regT2_0 ≠ regT2_1) (.reg regSplitIdx) body s₀ Inv 12
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => by simp, fun r hr => by
      simp [RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega : r ≠ regT2_0),
        RAMState.setReg_regs_ne _ (by have : regT2_1 = 126 := rfl; omega : r ≠ regT2_1)]⟩
    (fun k u _ hI hL ⟨hTab, hArr, hReg⟩ => by
      have huK : u.arrs arrK k = s₀.arrs arrK k := congrFun (hArr arrK (by decide) (by decide)) k
      have huG : u.arrs arrGen k = s₀.arrs arrGen k :=
        congrFun (hArr arrGen (by decide) (by decide)) k
      have hst : body.execPure u =
          ((u.setArr arrRad k (s₀.arrs arrK k)).setArr arrRadGen k (s₀.arrs arrGen k), 8) := by
        simp only [body, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_store,
          RAMStmt.execPure_seq, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.cost_reg,
          RAMExpr.cost_load, hI, huK, huG, RAMState.setArr_regs,
          RAMState.setArr_arrs_ne_arr _ (by decide : arrGen ≠ arrRad)]
      rw [hst]; dsimp only
      refine ⟨by simp [hI], by simp [hL],
        ⟨fun j hj => by
           simp only [RAMState.setReg_arrs]
           by_cases hjk : j = k
           · subst hjk
             simp only [RAMState.setArr_arrs_ne_arr _ (by decide : arrRad ≠ arrRadGen),
               RAMState.setArr_arrs_same, and_self]
           · simp only [RAMState.setArr_arrs_ne_arr _ (by decide : arrRad ≠ arrRadGen),
               RAMState.setArr_arrs_ne_idx _ _ hjk,
               RAMState.setArr_arrs_ne_arr _ (by decide : arrRadGen ≠ arrRad)]
             exact hTab j (by omega),
         fun a ha1 ha2 => by
           ext i; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha2,
             RAMState.setArr_arrs_ne_arr _ ha1]
           exact congrFun (hArr a ha1 ha2) i,
         fun r hr => by
           rw [RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega : r ≠ regT2_0),
             RAMState.setArr_regs, RAMState.setArr_regs]
           exact hReg r hr⟩,
        by omega⟩)
  have hev : RAMExpr.eval s₀ (.reg regSplitIdx) = s := rfl
  rw [hev] at hL
  set s1 := (forUpProg regT2_0 regT2_1 (.reg regSplitIdx) body |>.execPure s₀).1
  set c1 := (forUpProg regT2_0 regT2_1 (.reg regSplitIdx) body |>.execPure s₀).2
  obtain ⟨h1Tab, h1Arr, h1Reg⟩ := hL.2.2.1
  have hc1 : c1 ≤ 1 + 6 + s * (12 + 7) := by simpa using hL.2.2.2
  have hs1Idx : s1.regs regSplitIdx = s := h1Reg regSplitIdx (by decide)
  have hs1D : s1.regs regSplitD = s₀.regs regSplitD := h1Reg regSplitD (by decide)
  have hs1Gen : s1.arrs arrGen s = s₀.arrs arrGen s :=
    congrFun (h1Arr arrGen (by decide) (by decide)) s
  have hfull : splitBoxLeftFillProg.execPure s₀ =
      (((s1.setArr arrRad s (s₀.regs regSplitD)).setArr arrRadGen s (s₀.arrs arrGen s)).setReg
        regT2_11 (s + 1), c1 + 11) := by
    have hl : (forUpProg regT2_0 regT2_1 (.reg regSplitIdx) body).execPure s₀ = (s1, c1) := rfl
    simp only [body, ramSeq_cons_cons, ramSeq_singleton] at hl
    simp only [splitBoxLeftFillProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
      RAMStmt.execPure_store, RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg,
      RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.cost_const, RAMExpr.cost_reg,
      RAMExpr.cost_load, RAMExpr.cost_add, hl, hs1Idx, hs1D, RAMState.setArr_regs,
      RAMState.setArr_arrs_ne_arr _ (by decide : arrGen ≠ arrRad), hs1Gen]
  rw [hfull]; dsimp only
  refine ⟨by rw [RAMState.setReg_regs_same], fun j hj => ?_, fun j hj => ?_, fun a ha1 ha2 => ?_,
    fun r hr => ?_, by omega⟩
  · simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ (by decide : arrRad ≠ arrRadGen)]
    by_cases hjs : j < s
    · rw [RAMState.setArr_arrs_ne_idx _ _ (by omega : j ≠ s)]
      simp only [hjs, ↓reduceIte]; exact (h1Tab j hjs).1
    · have hje : j = s := by omega
      subst hje; simp
  · simp only [RAMState.setReg_arrs]
    by_cases hjs : j < s
    · rw [RAMState.setArr_arrs_ne_idx _ _ (by omega : j ≠ s),
        RAMState.setArr_arrs_ne_arr _ (by decide : arrRadGen ≠ arrRad)]
      exact (h1Tab j hjs).2
    · have hje : j = s := by omega
      subst hje; rw [RAMState.setArr_arrs_same]
  · ext i
    simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha2,
      RAMState.setArr_arrs_ne_arr _ ha1]
    exact congrFun (h1Arr a ha1 ha2) i
  · rw [RAMState.setReg_regs_ne _ (by have : regT2_11 = 136 := rfl; omega : r ≠ regT2_11),
      RAMState.setArr_regs, RAMState.setArr_regs]
    exact h1Reg r hr

/-- Magma-independent cost and frame bounds for `splitBoxLeftProg`. -/
theorem splitBoxLeftProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s₀ : RAMState) (ω₀ : O.Ω)
    (hK : ∀ j < s₀.regs regSplitIdx, 1 ≤ s₀.arrs arrK j)
    (hd1 : 1 ≤ s₀.regs regSplitD)
    (hPL : s₀.regs regPrefL = ∏ j ∈ Finset.range (s₀.regs regSplitIdx), s₀.arrs arrK j)
    (hbitsL : s₀.regs regPrefL * s₀.regs regSplitD < 2 ^ s₀.regs regBitsL) :
    let res := splitBoxLeftProg.execDetH O s₀ ω₀
    let s := s₀.regs regSplitIdx
    let lenL := s₀.regs regPrefL * s₀.regs regSplitD
    let bitsL := s₀.regs regBitsL
    res.1.regs regLenL = lenL ∧
    (∀ i j, i ≤ j → j < lenL → res.1.arrs arrSLK i ≤ res.1.arrs arrSLK j) ∧
    (∀ a, a ≠ arrSLK → a ≠ arrSLV → a ≠ arrSortTK → a ≠ arrSortTV →
      a ≠ arrRad → a ≠ arrRadGen → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 110, r ≠ regLenL → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ bitsL * (120 * lenL + 80) + 42 * lenL + 55 * s + 120 ∧
    res.2.2.2 ≤ lenL - 1 := by
  set s := s₀.regs regSplitIdx
  set lenL := s₀.regs regPrefL * s₀.regs regSplitD
  set bitsL := s₀.regs regBitsL
  have hFillP := splitBoxLeftFillProg_spec s₀
  have hFillH := RAMStmt.execDetH_pure O splitBoxLeftFillProg_isPure s₀ ω₀
  set s1 := (splitBoxLeftFillProg.execPure s₀).1
  set c1 := (splitBoxLeftFillProg.execPure s₀).2
  have hrad1 : ∀ j < s1.regs regT2_11, 1 ≤ s1.arrs arrRad j := by
    intro j hj
    rw [hFillP.1] at hj
    rw [hFillP.2.1 j hj]
    split_ifs with h
    · exact hK j h
    · exact hd1
  have hprod1 : ∏ j ∈ Finset.range (s1.regs regT2_11), s1.arrs arrRad j = lenL := by
    rw [hFillP.1, Finset.prod_range_succ, hFillP.2.1 s (by omega)]
    simp only [s, lt_irrefl, ↓reduceIte, lenL, hPL]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      have hjs : j < s := Finset.mem_range.mp hj
      rw [hFillP.2.1 j (by omega)]; simp [s, hjs]
  have hRad := buildRadixTableProg_bounds O (arrOutK := arrSLK) (arrOutV := arrSLV)
    (regM := regT2_11) (regLen := regLenL)
    (by decide) (by decide) (by decide) (by decide) s1 ω₀ hrad1
  rcases hrR : (buildRadixTableProg arrSLK arrSLV regT2_11 regLenL).execDetH O s1 ω₀
    with ⟨s2, ω2, c2, q2⟩
  rw [hrR] at hRad; dsimp only at hRad
  rw [hprod1, hFillP.1] at hRad
  obtain ⟨hs2Len, hs2Arr, hs2Reg, hc2, hq2⟩ := hRad
  have hs2BitsL : s2.regs regBitsL = bitsL :=
    (hs2Reg regBitsL (Or.inl (by decide)) (by decide)).trans (hFillP.2.2.2.2.1 regBitsL (by decide))
  let sortP := mergeSortProg arrSLK arrSLV arrSortTK arrSortTV regLenL regBitsL
    regT1_0 regT1_1 regT1_2 regT1_3 regT1_4 regT1_5 regT1_6 regT1_7 regT1_8 regT1_9 regT1_10
  have hSortH := RAMStmt.execDetH_pure O (p := sortP) (mergeSortProg_isPure ..) s2 ω2
  have hSortP := mergeSortProg_spec (arrK := arrSLK) (arrV := arrSLV) (arrTK := arrSortTK)
    (arrTV := arrSortTV) (regLen := regLenL) (regPasses := regBitsL) (regP := regT1_0)
    (regPLim := regT1_1) (regW := regT1_2) (regK := regT1_3) (regKLim := regT1_4)
    (regLo := regT1_5) (regMid := regT1_6) (regHi := regT1_7) (regI := regT1_8)
    (regJ := regT1_9) (regTake := regT1_10) (by decide) (by decide) s2
    (by rw [hs2Len, hs2BitsL]; exact le_of_lt hbitsL)
  set s3 := (sortP.execPure s2).1
  set c3 := (sortP.execPure s2).2
  have hfull : splitBoxLeftProg.execDetH O s₀ ω₀ = (s3, ω2, c1 + (c2 + c3), q2) := by
    simp only [splitBoxLeftProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hFillH, hrR,
      hSortH, sortP, s1, c1, s3, c3, zero_add, add_zero]
  rw [hfull]; dsimp only
  have hs3Reg : ∀ r < 110, s3.regs r = s2.regs r := fun r hr =>
    hSortP.2.2.2.1 r (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
  have hc3 : c3 ≤ bitsL * (120 * lenL + 80) + 20 := by
    simpa [c3, sortP, hs2Len, hs2BitsL] using hSortP.2.2.2.2
  refine ⟨(hs3Reg regLenL (by decide)).trans hs2Len,
    by simpa [s3, sortP, hs2Len] using hSortP.1,
    fun a h1 h2 h3 h4 h5 h6 =>
      (hSortP.2.2.1 a h1 h2 h3 h4).trans ((hs2Arr a h1 h2).trans (hFillP.2.2.2.1 a h5 h6)),
    fun r hr hrL =>
      (hs3Reg r hr).trans ((hs2Reg r (Or.inl (by omega)) hrL).trans
        (hFillP.2.2.2.2.1 r (by omega))),
    by have := hFillP.2.2.2.2.2; omega, hq2⟩

/-- Group-correctness specification of `splitBoxLeftProg`. -/
theorem splitBoxLeftProg_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    (s₀ : RAMState) (ω₀ : O.Ω) (inv : GenPSInv O s₀ ω₀)
    (hs : s₀.regs regSplitIdx < inv.t)
    (hd1 : 1 ≤ s₀.regs regSplitD)
    (hPL : s₀.regs regPrefL = ∏ j ∈ Finset.range (s₀.regs regSplitIdx), extNat inv.K j)
    (hbitsL : s₀.regs regPrefL * s₀.regs regSplitD < 2 ^ s₀.regs regBitsL) :
    let res := splitBoxLeftProg.execDetH O s₀ ω₀
    let s := s₀.regs regSplitIdx
    let d := s₀.regs regSplitD
    let lenL := s₀.regs regPrefL * d
    res.1.regs regLenL = lenL ∧
    (∀ i j, i ≤ j → j < lenL → res.1.arrs arrSLK i ≤ res.1.arrs arrSLK j) ∧
    (∀ i < lenL, res.1.arrs arrSLV i < lenL ∧
      O.decode res.2.1 (res.1.arrs arrSLK i) =
        some (mixedRadixProd (splitRadL (extNat inv.K) s d) (splitGenL (extElem inv.a))
          (s + 1) (res.1.arrs arrSLV i))) ∧
    (∀ codeL < lenL, ∃ i < lenL, res.1.arrs arrSLV i = codeL ∧
      O.decode res.2.1 (res.1.arrs arrSLK i) =
        some (mixedRadixProd (splitRadL (extNat inv.K) s d) (splitGenL (extElem inv.a))
          (s + 1) codeL)) ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
    (∀ a, a ≠ arrSLK → a ≠ arrSLV → a ≠ arrSortTK → a ≠ arrSortTV →
      a ≠ arrRad → a ≠ arrRadGen → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 110, r ≠ regLenL → res.1.regs r = s₀.regs r) := by
  set s := s₀.regs regSplitIdx
  set d := s₀.regs regSplitD
  set lenL := s₀.regs regPrefL * d
  set bitsL := s₀.regs regBitsL
  have hFillP := splitBoxLeftFillProg_spec s₀
  have hFillH := RAMStmt.execDetH_pure O splitBoxLeftFillProg_isPure s₀ ω₀
  set s1 := (splitBoxLeftFillProg.execPure s₀).1
  have hrad_eq : ∀ j < s + 1, s1.arrs arrRad j = splitRadL (extNat inv.K) s d j := by
    intro j hj
    rw [hFillP.2.1 j hj]
    dsimp only [splitRadL]
    split_ifs with h
    · have hjt : j < inv.t := lt_trans h hs
      simpa [extNat, hjt] using inv.hKarr ⟨j, hjt⟩
    · rfl
  have hrad1 : ∀ j < s1.regs regT2_11, 1 ≤ s1.arrs arrRad j := by
    intro j hj
    rw [hFillP.1] at hj
    rw [hrad_eq j hj]; dsimp only [splitRadL]
    split_ifs with h
    · have hjt : j < inv.t := lt_trans h hs
      have := inv.hK2 ⟨j, hjt⟩; simp [extNat, hjt]; omega
    · exact hd1
  have hgen1 : ∀ j < s1.regs regT2_11,
      O.decode ω₀ (s1.arrs arrRadGen j) = some (splitGenL (extElem inv.a) j) := by
    intro j hj
    rw [hFillP.1] at hj
    rw [hFillP.2.2.1 j hj]
    have hjt : j < inv.t := by omega
    simpa [splitGenL, extElem, hjt] using inv.hGen ⟨j, hjt⟩
  have hRad := buildRadixTableProg_spec O (arrOutK := arrSLK) (arrOutV := arrSLV)
    (regM := regT2_11) (regLen := regLenL)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s1 ω₀ (splitGenL (extElem inv.a))
    (by rw [hFillP.2.2.2.2.1 regId (by decide)]; exact inv.hId) hrad1 hgen1
  rcases hrR : (buildRadixTableProg arrSLK arrSLV regT2_11 regLenL).execDetH O s1 ω₀
    with ⟨s2, ω2, c2, q2⟩
  rw [hrR] at hRad; dsimp only at hRad
  have hprod_eq : ∏ j ∈ Finset.range (s1.regs regT2_11), s1.arrs arrRad j = lenL := by
    rw [hFillP.1]
    have hcongr : ∏ j ∈ Finset.range (s + 1), s1.arrs arrRad j =
        ∏ j ∈ Finset.range (s + 1), splitRadL (extNat inv.K) s d j :=
      Finset.prod_congr rfl fun j hj => hrad_eq j (Finset.mem_range.mp hj)
    rw [hcongr, splitRadL_prod inv.K, ← hPL]
  rw [hprod_eq, hFillP.1] at hRad
  obtain ⟨hs2Len, hs2Tab, hs2Mono, hs2Arr, hs2Reg, _, _⟩ := hRad
  have hprod_congr : ∀ code,
      mixedRadixProd (s1.arrs arrRad) (splitGenL (extElem inv.a)) (s + 1) code =
      mixedRadixProd (splitRadL (extNat inv.K) s d) (splitGenL (extElem inv.a)) (s + 1) code := by
    intro code
    simp only [mixedRadixProd_eq]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjs : j < s + 1 := Finset.mem_range.mp hj
    congr 1
    simp only [mixedRadixDigit_eq]
    rw [hrad_eq j hjs]
    congr 2
    exact Finset.prod_congr rfl fun i hi => hrad_eq i (lt_trans (Finset.mem_range.mp hi) hjs)
  have hs2BitsL : s2.regs regBitsL = bitsL :=
    (hs2Reg regBitsL (Or.inl (by decide)) (by decide)).trans (hFillP.2.2.2.2.1 regBitsL (by decide))
  let sortP := mergeSortProg arrSLK arrSLV arrSortTK arrSortTV regLenL regBitsL
    regT1_0 regT1_1 regT1_2 regT1_3 regT1_4 regT1_5 regT1_6 regT1_7 regT1_8 regT1_9 regT1_10
  have hSortH := RAMStmt.execDetH_pure O (p := sortP) (mergeSortProg_isPure ..) s2 ω2
  have hSortP := mergeSortProg_spec (arrK := arrSLK) (arrV := arrSLV) (arrTK := arrSortTK)
    (arrTV := arrSortTV) (regLen := regLenL) (regPasses := regBitsL) (regP := regT1_0)
    (regPLim := regT1_1) (regW := regT1_2) (regK := regT1_3) (regKLim := regT1_4)
    (regLo := regT1_5) (regMid := regT1_6) (regHi := regT1_7) (regI := regT1_8)
    (regJ := regT1_9) (regTake := regT1_10) (by decide) (by decide) s2
    (by rw [hs2Len, hs2BitsL]; exact le_of_lt hbitsL)
  set s3 := (sortP.execPure s2).1
  have hfull : splitBoxLeftProg.execDetH O s₀ ω₀ = (s3, ω2,
      (splitBoxLeftFillProg.execPure s₀).2 + (c2 + (sortP.execPure s2).2), q2) := by
    simp only [splitBoxLeftProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hFillH, hrR,
      hSortH, sortP, s1, s3, zero_add, add_zero]
  rw [hfull]; dsimp only
  have hs3Reg : ∀ r < 110, s3.regs r = s2.regs r := fun r hr =>
    hSortP.2.2.2.1 r (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
  have hPair : PairSetEq (s3.arrs arrSLK) (s3.arrs arrSLV) (s2.arrs arrSLK) (s2.arrs arrSLV) lenL
      := by simpa [s3, sortP, hs2Len] using hSortP.2.1
  refine ⟨(hs3Reg regLenL (by decide)).trans hs2Len,
    by simpa [s3, sortP, hs2Len] using hSortP.1,
    fun i hi => by
      obtain ⟨r, hr, hkr, hvr⟩ :=
        (hPair (s3.arrs arrSLK i) (s3.arrs arrSLV i)).mp ⟨i, hi, rfl, rfl⟩
      have ht := hs2Tab r hr
      rw [← hvr, ht.2, ← hkr, hprod_congr r] at *
      exact ⟨hr, ht.1⟩,
    fun codeL hcode => by
      have ht := hs2Tab codeL hcode
      obtain ⟨i, hi, hki, hvi⟩ :=
        (hPair (s2.arrs arrSLK codeL) codeL).mpr ⟨codeL, hcode, rfl, ht.2⟩
      exact ⟨i, hi, hvi, by rw [hki, ← hprod_congr codeL]; exact ht.1⟩,
    hs2Mono,
    fun a h1 h2 h3 h4 h5 h6 =>
      (hSortP.2.2.1 a h1 h2 h3 h4).trans ((hs2Arr a h1 h2).trans (hFillP.2.2.2.1 a h5 h6)),
    fun r hr hrL =>
      (hs3Reg r hr).trans ((hs2Reg r (Or.inl (by omega)) hrL).trans
        (hFillP.2.2.2.2.1 r (by omega)))⟩

end Papers.arxiv_2606_23162
