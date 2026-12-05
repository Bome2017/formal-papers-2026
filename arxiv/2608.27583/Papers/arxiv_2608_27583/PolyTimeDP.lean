module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Alejandro B.
   Galván, Michaela A. Polley, David Shuster, "Enumerating separable derangements",
   arXiv:2608.27583, https://arxiv.org/abs/2608.27583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27583.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Computability.Encoding

import Papers.arxiv_2608_27583.DecompositionAndSystem
import Papers.arxiv_2608_27583.PolyTimeBitOps
import PaperLib.Combinatorics.Analytic.LargeSchroder
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Dynamic Programming Machine for Separable Derangements

Constructs the multi-stack polynomial-time Turing machine computing `sepDerCount n` via the
empty-diagonal recurrences (`emptySepDiagCount`, `emptySumSepDiagCount`,
`emptySkewSepDiagCount`) on a fixed-width `(3n+4)`-bit DP table, and proves its exactness
given the Schröder exponential and convolution bounds.

## Source correspondence

- `sepDerCount_computableInPolyTime_of_bounds`: core DP polynomial-time reduction supporting
  the Introduction Theorem (`paper_draft_2.tex:64-67`) and Section 5.1 empty-diagonal dynamic
  programming recurrences (`paper_draft_2.tex:489-504`).
-/

public section

namespace Papers.arxiv_2608_27583

open Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma cip_reencode_target {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma cip_const_nat {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (c : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ c) :=
  computableInPolyTime_const ea unaryUnit c

private lemma cip_const_bool {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (b : Bool) :
    ComputableInPolyTime ea encodeBool (fun _ ↦ b) :=
  computableInPolyTime_const ea encodeBool b

private lemma cip_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma cip_sub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma cip_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma cip_min {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  (cip_sub hf (cip_sub hf hg)).of_eq fun x ↦ by omega

private lemma cip_natAbsDiff {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x - g x) + (g x - f x)) :=
  cip_add (cip_sub hf hg) (cip_sub hg hf)

private lemma cip_lt_nat {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma cip_eq_nat {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma cip_append {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : α → List Bool}
    (h1 : ComputableInPolyTime ea (id : List Bool → List Bool) L₁)
    (h2 : ComputableInPolyTime ea (id : List Bool → List Bool) L₂) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ L₁ x ++ L₂ x) :=
  (h1.prodMk h2).comp computableInPolyTime_list_append

private lemma cip_replicate {α αΓ : Type} {ea : α → List αΓ} {n : α → ℕ} {b : α → Bool}
    (hn : ComputableInPolyTime ea unaryUnit n) (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate

private def widthFn (n : ℕ) : ℕ :=
  3 * n + 4

private lemma cip_widthFn {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {n : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ widthFn (n x)) :=
  cip_add (cip_mul (cip_const_nat ea 3) hn) (cip_const_nat ea 4)

private def dpInnerStep (p : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ) (acc : List Bool) :
    List Bool :=
  let n := p.1.1.1.1
  let tbl := p.1.1.1.2
  let r := p.1.1.2
  let j := p.1.2
  let i := p.2
  let w := widthFn n
  if decide (i = 0) then acc
  else
    let accPlus := sliceBits acc 0 w
    let accMinus := sliceBits acc w w
    let baseLeftP := getSlot n w tbl 2 i (min j i)
    let leftP := if decide (i = 1) && !(decide (j = 0)) then
      addBits w baseLeftP (oneBits w) else baseLeftP
    let rightP := getSlot n w tbl 0 (r - i) (min j (r - i))
    let newPlus := addBits w accPlus (mulBits w leftP rightP)
    let baseLeftM := getSlot n w tbl 1 i (min (j + r - i) i)
    let leftM := if decide (i = 1) && !(decide (j + r - i = 0)) then
      addBits w baseLeftM (oneBits w) else baseLeftM
    let rightM := getSlot n w tbl 0 (r - i) (min ((j - i) + (i - j)) (r - i))
    let newMinus := addBits w accMinus (mulBits w leftM rightM)
    newPlus ++ newMinus

private lemma dpInnerStep_ne_zero {n : ℕ} {tbl : List Bool} {r j i : ℕ} (hi : i ≠ 0)
    (acc : List Bool) :
    dpInnerStep ((((n, tbl), r), j), i) acc =
      addBits (widthFn n) (sliceBits acc 0 (widthFn n))
        (mulBits (widthFn n)
          (if decide (i = 1) && !(decide (j = 0)) then
            addBits (widthFn n) (getSlot n (widthFn n) tbl 2 i (min j i)) (oneBits (widthFn n))
          else getSlot n (widthFn n) tbl 2 i (min j i))
          (getSlot n (widthFn n) tbl 0 (r - i) (min j (r - i)))) ++
      addBits (widthFn n) (sliceBits acc (widthFn n) (widthFn n))
        (mulBits (widthFn n)
          (if decide (i = 1) && !(decide (j + r - i = 0)) then
            addBits (widthFn n) (getSlot n (widthFn n) tbl 1 i (min (j + r - i) i))
              (oneBits (widthFn n))
          else getSlot n (widthFn n) tbl 1 i (min (j + r - i) i))
          (getSlot n (widthFn n) tbl 0 (r - i) (min ((j - i) + (i - j)) (r - i)))) := by
  dsimp only [dpInnerStep]
  rw [decide_eq_false hi]
  rfl

private def dpInner (n : ℕ) (tbl : List Bool) (r j : ℕ) : List Bool :=
  iterUnary (fun p ↦ dpInnerStep p.1 p.2)
    (fun q ↦ List.replicate (2 * widthFn q.1.1.1) false) (((n, tbl), r), j) r

private def dpColStep (p : (ℕ × ℕ) × ℕ) (tbl : List Bool) : List Bool :=
  let n := p.1.1
  let r := p.1.2
  let j := p.2
  let w := widthFn n
  if decide (r < 2) then
    let eVal := if decide (r = 1) && !(decide (j = 0)) then
      oneBits w else List.replicate w false
    let zVal := List.replicate w false
    setRowTriple n w tbl r j eVal zVal zVal
  else
    let res := dpInner n tbl r j
    let ePlus := sliceBits res 0 w
    let eMinus := sliceBits res w w
    let eTotal := addBits w ePlus eMinus
    setRowTriple n w tbl r j eTotal ePlus eMinus

private lemma dpColStep_lt {n r j : ℕ} (hr : r < 2) (tbl : List Bool) :
    dpColStep ((n, r), j) tbl =
      setRowTriple n (widthFn n) tbl r j
        (if decide (r = 1) && !(decide (j = 0)) then
          oneBits (widthFn n) else List.replicate (widthFn n) false)
        (List.replicate (widthFn n) false) (List.replicate (widthFn n) false) := by
  dsimp only [dpColStep]
  rw [decide_eq_true hr]
  rfl

private lemma dpColStep_ge {n r j : ℕ} (hr : 2 ≤ r) (tbl : List Bool) :
    dpColStep ((n, r), j) tbl =
      let res := dpInner n tbl r j
      let w := widthFn n
      setRowTriple n w tbl r j
        (addBits w (sliceBits res 0 w) (sliceBits res w w))
        (sliceBits res 0 w) (sliceBits res w w) := by
  dsimp only [dpColStep]
  rw [decide_eq_false (by omega)]
  rfl

private def dpRowStep (p : ℕ × ℕ) (tbl : List Bool) : List Bool :=
  iterUnary (fun q ↦ dpColStep (q.1.1.1, q.1.2) q.2) (fun q ↦ q.2) (p, tbl) (p.2 + 1)

private def dpTableBits (n : ℕ) : List Bool :=
  iterUnary (fun q ↦ dpRowStep q.1 q.2)
    (fun m ↦ List.replicate (tableLen m (widthFn m)) false) n (n + 1)

private def sepDerCountBits (n : ℕ) : List Bool :=
  toEncodeNatBits (getSlot n (widthFn n) (dpTableBits n) 0 n 0)

private lemma length_dpInner_iter (n : ℕ) (tbl : List Bool) (r j k : ℕ) :
    (iterUnary (fun p ↦ dpInnerStep p.1 p.2)
      (fun q ↦ List.replicate (2 * widthFn q.1.1.1) false) (((n, tbl), r), j) k).length =
      2 * widthFn n := by
  induction k with
  | zero => rw [iterUnary_zero]; simp
  | succ k ih =>
    rw [iterUnary_succ]
    dsimp only [dpInnerStep]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, length_addBits, two_mul]

private lemma length_dpColStep (p : (ℕ × ℕ) × ℕ) (tbl : List Bool) :
    (dpColStep p tbl).length = tbl.length := by
  dsimp only [dpColStep]
  split_ifs <;> exact length_setRowTriple _ _ _ _ _ _ _ _

private lemma length_iterUnary_dpColStep (n r : ℕ) (tbl : List Bool) (k : ℕ) :
    (iterUnary (fun q ↦ dpColStep (q.1.1.1, q.1.2) q.2)
      (fun q ↦ q.2) ((n, r), tbl) k).length = tbl.length := by
  induction k with
  | zero => rw [iterUnary_zero]
  | succ k ih => rw [iterUnary_succ, length_dpColStep, ih]

private lemma length_dpRowStep (p : ℕ × ℕ) (tbl : List Bool) :
    (dpRowStep p tbl).length = tbl.length :=
  length_iterUnary_dpColStep _ _ _ _

private lemma length_iterUnary_dpRowStep (n k : ℕ) :
    (iterUnary (fun q ↦ dpRowStep q.1 q.2)
      (fun m ↦ List.replicate (tableLen m (widthFn m)) false) n k).length =
      tableLen n (widthFn n) := by
  induction k with
  | zero => rw [iterUnary_zero]; simp
  | succ k ih => rw [iterUnary_succ, length_dpRowStep, ih]

private lemma cip_dpInner :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        unaryUnit) unaryUnit)
      (id : List Bool → List Bool) (fun q ↦ dpInner q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let encα := encodeProdList (encodeProdList (encodeProdList unaryUnit
    (id : List Bool → List Bool)) unaryUnit) unaryUnit
  let enc := encodeProdList (encodeProdList encα unaryUnit) (id : List Bool → List Bool)
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1.1.1) :=
    (((pfst.comp pfst).comp pfst).comp pfst).comp pfst
  have htbl : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.1.1.1.2) :=
    (((pfst.comp pfst).comp pfst).comp pfst).comp psnd
  have hr : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hj : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.2) := (pfst.comp pfst).comp psnd
  have hi : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hacc : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  have hw := cip_widthFn hn
  have haccP := cip_sliceBits hacc (cip_const_nat enc 0) hw
  have haccM := cip_sliceBits hacc hw hw
  have hbaseP := cip_getSlot hn hw htbl (cip_const_nat enc 2) hi (cip_min hj hi)
  have hleftP := ComputableInPolyTime.ite
    ((cip_eq_nat hi (cip_const_nat enc 1)).and (cip_eq_nat hj (cip_const_nat enc 0)).not)
    (cip_addBits hw hbaseP (cip_oneBits hw)) hbaseP
  have hrightP := cip_getSlot hn hw htbl (cip_const_nat enc 0) (cip_sub hr hi)
    (cip_min hj (cip_sub hr hi))
  have hnewP := cip_addBits hw haccP (cip_mulBits hw hleftP hrightP)
  have hjm := cip_sub (cip_add hj hr) hi
  have hbaseM := cip_getSlot hn hw htbl (cip_const_nat enc 1) hi (cip_min hjm hi)
  have hleftM := ComputableInPolyTime.ite
    ((cip_eq_nat hi (cip_const_nat enc 1)).and (cip_eq_nat hjm (cip_const_nat enc 0)).not)
    (cip_addBits hw hbaseM (cip_oneBits hw)) hbaseM
  have hdiff := cip_natAbsDiff hj hi
  have hrightM := cip_getSlot hn hw htbl (cip_const_nat enc 0) (cip_sub hr hi)
    (cip_min hdiff (cip_sub hr hi))
  have hnewM := cip_addBits hw haccM (cip_mulBits hw hleftM hrightM)
  have hstep : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ dpInnerStep p.1 p.2) :=
    ComputableInPolyTime.ite (cip_eq_nat hi (cip_const_nat enc 0)) hacc (cip_append hnewP hnewM)
  have hbound : ComputableInPolyTime encα unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hinit : ComputableInPolyTime encα (id : List Bool → List Bool)
      (fun q ↦ List.replicate (2 * widthFn q.1.1.1) false) :=
    cip_replicate (cip_mul (cip_const_nat encα 2) (cip_widthFn ((pfst.comp pfst).comp pfst)))
      (cip_const_bool encα false)
  exact hbound.iterate_unary hinit hstep (Polynomial.C 6 * Polynomial.X + Polynomial.C 8)
    fun q k _ ↦ by
      rw [length_dpInner_iter]
      simp only [encα, widthFn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, length_encodeProdList, length_unaryUnit, id_eq]
      change 2 * (3 * q.1.1.1 + 4) ≤ 6 * (q.1.1.1 + q.1.1.2.length + q.1.2 + q.2) + 8
      omega

private lemma cip_dpColStep :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ dpColStep q.1 q.2) := by
  let enc := encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
    (id : List Bool → List Bool)
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hr : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hj : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have htbl : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.2) := psnd
  have hw := cip_widthFn hn
  have hzVal := cip_replicate hw (cip_const_bool enc false)
  have heVal := ComputableInPolyTime.ite
    ((cip_eq_nat hr (cip_const_nat enc 1)).and (cip_eq_nat hj (cip_const_nat enc 0)).not)
    (cip_oneBits hw) hzVal
  have hbranch1 := cip_setRowTriple hn hw htbl hr hj heVal hzVal hzVal
  have hres := (((hn.prodMk htbl).prodMk hr).prodMk hj).comp cip_dpInner
  have hePlus := cip_sliceBits hres (cip_const_nat enc 0) hw
  have heMinus := cip_sliceBits hres hw hw
  have heTotal := cip_addBits hw hePlus heMinus
  have hbranch2 := cip_setRowTriple hn hw htbl hr hj heTotal hePlus heMinus
  exact (ComputableInPolyTime.ite (cip_lt_nat hr (cip_const_nat enc 2)) hbranch1 hbranch2).of_eq
    fun ⟨⟨⟨n, r⟩, j⟩, tbl⟩ ↦ by
      dsimp only [dpColStep]
      split_ifs <;> rfl

private lemma cip_dpTableBits :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) dpTableBits := by
  let encRow := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  let encCol := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  let encColIn := encodeProdList (encodeProdList encCol unaryUnit) (id : List Bool → List Bool)
  have hcolBound : ComputableInPolyTime encCol unaryUnit (fun q ↦ q.1.2 + 1) :=
    (pfst.comp psnd).comp computableInPolyTime_succ_unary
  have hcolStep : ComputableInPolyTime encColIn (id : List Bool → List Bool)
      (fun q ↦ dpColStep (q.1.1.1, q.1.2) q.2) :=
    ((((((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).prodMk psnd))).comp cip_dpColStep
  have hcol := hcolBound.iterate_unary psnd hcolStep Polynomial.X fun q k _ ↦ by
    rw [length_iterUnary_dpColStep]
    simp only [encCol, Polynomial.eval_X, length_encodeProdList, length_unaryUnit, id_eq]
    omega
  have hrowStep : ComputableInPolyTime encRow (id : List Bool → List Bool)
      (fun q ↦ dpRowStep q.1 q.2) := hcol
  have hbound : ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ n + 1) :=
    computableInPolyTime_succ_unary
  have hinit : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun m ↦ List.replicate (tableLen m (widthFn m)) false) :=
    cip_replicate (cip_tableLen (computableInPolyTime_id unaryUnit)
        (cip_widthFn (computableInPolyTime_id unaryUnit)))
      (cip_const_bool unaryUnit false)
  let S : Polynomial ℕ :=
    Polynomial.C 3 * (Polynomial.X + Polynomial.C 1) ^ 2 *
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 4)
  exact hbound.iterate_unary hinit hrowStep S fun n k _ ↦ by
    rw [length_iterUnary_dpRowStep, tableLen_def, widthFn]
    simp only [S, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, length_unaryUnit]
    nlinarith

private lemma cip_sepDerCountBits :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) sepDerCountBits :=
  let hid := computableInPolyTime_id unaryUnit
  (cip_getSlot hid (cip_widthFn hid) cip_dpTableBits (cip_const_nat unaryUnit 0) hid
    (cip_const_nat unaryUnit 0)).comp cip_toEncodeNatBits

private lemma emptySepDiagCount_clamp (r : ℕ) (k : ℤ) :
    emptySepDiagCount r k = emptySepDiagCount r (((min k.natAbs r : ℕ) : ℤ)) := by
  rcases lt_or_ge k.natAbs r with hlt | hge
  · rw [Nat.min_eq_left hlt.le]
    rcases Int.natAbs_eq k with hk | hk
    · rw [← hk]
    · conv_lhs => rw [hk]
      exact emptySepDiagCount_neg r k.natAbs
  · rw [Nat.min_eq_right hge]
    have hk1 : (r : ℤ) ≤ |k| := by simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hge
    have hk2 : (r : ℤ) ≤ |(r : ℤ)| := by rw [abs_of_nonneg (Int.natCast_nonneg r)]
    rw [emptySepDiagCount_eq_sepCount_sub, sepDiagCount_eq_zero_of_abs_ge hk1, Nat.sub_zero,
      emptySepDiagCount_eq_sepCount_sub, sepDiagCount_eq_zero_of_abs_ge hk2, Nat.sub_zero]

private lemma emptySumSepDiagCount_clamp (r : ℕ) (k : ℤ) :
    emptySumSepDiagCount r k = emptySumSepDiagCount r (((min k.natAbs r : ℕ) : ℤ)) := by
  rcases lt_or_ge k.natAbs r with hlt | hge
  · rw [Nat.min_eq_left hlt.le]
    rcases Int.natAbs_eq k with hk | hk
    · rw [← hk]
    · conv_lhs => rw [hk]
      exact emptySumSepDiagCount_neg r k.natAbs
  · rw [Nat.min_eq_right hge]
    have hk1 : (r : ℤ) ≤ |k| := by simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hge
    have hk2 : (r : ℤ) ≤ |(r : ℤ)| := by rw [abs_of_nonneg (Int.natCast_nonneg r)]
    rw [emptySumSepDiagCount_eq, sumSepDiagCount_eq_zero_of_abs_ge hk1, Nat.sub_zero,
      emptySumSepDiagCount_eq, sumSepDiagCount_eq_zero_of_abs_ge hk2, Nat.sub_zero]

private lemma emptySkewSepDiagCount_clamp (r : ℕ) (k : ℤ) :
    emptySkewSepDiagCount r k = emptySkewSepDiagCount r (((min k.natAbs r : ℕ) : ℤ)) := by
  rcases lt_or_ge k.natAbs r with hlt | hge
  · rw [Nat.min_eq_left hlt.le]
    rcases Int.natAbs_eq k with hk | hk
    · rw [← hk]
    · conv_lhs => rw [hk]
      exact emptySkewSepDiagCount_neg r k.natAbs
  · rw [Nat.min_eq_right hge]
    have hk1 : (r : ℤ) ≤ |k| := by simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hge
    have hk2 : (r : ℤ) ≤ |(r : ℤ)| := by rw [abs_of_nonneg (Int.natCast_nonneg r)]
    rw [emptySkewSepDiagCount_eq, skewSepDiagCount_eq_zero_of_abs_ge hk1, Nat.sub_zero,
      emptySkewSepDiagCount_eq, skewSepDiagCount_eq_zero_of_abs_ge hk2, Nat.sub_zero]

private lemma emptySepDiagCount_le_sepCount (r : ℕ) (k : ℤ) :
    emptySepDiagCount r k ≤ sepCount r := by
  rw [emptySepDiagCount_eq_sepCount_sub]
  exact Nat.sub_le _ _

private lemma emptySumSepDiagCount_le_sumSepCount (r : ℕ) (k : ℤ) :
    emptySumSepDiagCount r k ≤ sumSepCount r := by
  rw [emptySumSepDiagCount_eq]
  exact Nat.sub_le _ _

private lemma emptySkewSepDiagCount_le_skewSepCount (r : ℕ) (k : ℤ) :
    emptySkewSepDiagCount r k ≤ skewSepCount r := by
  rw [emptySkewSepDiagCount_eq]
  exact Nat.sub_le _ _

private lemma sumSepCount_le_sepCount_aux (i : ℕ) : sumSepCount i ≤ sepCount i := by
  rcases lt_or_ge i 2 with hi | hi
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  · rw [sepCount_eq_add hi]; exact Nat.le_add_right _ _

private lemma skewSepCount_le_sepCount_aux (i : ℕ) : skewSepCount i ≤ sepCount i := by
  rw [← sumSepCount_eq_skewSepCount]; exact sumSepCount_le_sepCount_aux i

private lemma iverson_skew_empty_le {i : ℕ} (hi : 1 ≤ i) (b : Bool) (k : ℤ) :
    (if b then 1 else 0) + emptySkewSepDiagCount i k ≤ sepCount i := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [emptySkewSepDiagCount_one, sepCount_one, add_zero]
    cases b <;> simp
  · have h0 : emptySkewSepDiagCount i k ≤ skewSepCount i :=
      emptySkewSepDiagCount_le_skewSepCount i k
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add]
    · exact h0.trans (skewSepCount_le_sepCount_aux i)
    · have : 1 ≤ sumSepCount i := by
        rw [sumSepCount_eq_skewSepCount]
        have hpos : 0 < sepCount i := by
          rw [sepCount_eq_largeSchroder_pred hi]; exact Nat.largeSchroder_pos (i - 1)
        rw [sepCount_eq_add hi2, sumSepCount_eq_skewSepCount] at hpos
        omega
      rw [sepCount_eq_add hi2]
      omega

private lemma iverson_sum_empty_le {i : ℕ} (hi : 1 ≤ i) (b : Bool) (k : ℤ) :
    (if b then 1 else 0) + emptySumSepDiagCount i k ≤ sepCount i := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [emptySumSepDiagCount_one, sepCount_one, add_zero]
    cases b <;> simp
  · have h0 : emptySumSepDiagCount i k ≤ sumSepCount i := emptySumSepDiagCount_le_sumSepCount i k
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add]
    · exact h0.trans (sumSepCount_le_sepCount_aux i)
    · have : 1 ≤ skewSepCount i := by
        rw [← sumSepCount_eq_skewSepCount]
        have hpos : 0 < sepCount i := by
          rw [sepCount_eq_largeSchroder_pred hi]; exact Nat.largeSchroder_pos (i - 1)
        rw [sepCount_eq_add hi2, ← sumSepCount_eq_skewSepCount] at hpos
        omega
      rw [sepCount_eq_add hi2]
      omega

private def TblMatchesUpTo (n : ℕ) (tbl : List Bool) (R : ℕ) : Prop :=
  tbl.length = tableLen n (widthFn n) ∧
  ∀ r < R, ∀ j ≤ r,
    bitsToNat (getSlot n (widthFn n) tbl 0 r j) = emptySepDiagCount r (j : ℤ) ∧
    bitsToNat (getSlot n (widthFn n) tbl 1 r j) = emptySumSepDiagCount r (j : ℤ) ∧
    bitsToNat (getSlot n (widthFn n) tbl 2 r j) = emptySkewSepDiagCount r (j : ℤ)

private lemma dpInner_correct
    (hpow_lt : ∀ i, sepCount i < 2 ^ (3 * i))
    (hmono : Monotone sepCount)
    (hconv_le : ∀ r, 2 ≤ r →
      ∑ i ∈ Finset.Ico 1 r, sepCount i * sepCount (r - i) ≤ sepCount r)
    {n r j : ℕ} {tbl : List Bool}
    (hr2 : 2 ≤ r) (hrn : r ≤ n) (htbl : TblMatchesUpTo n tbl r) :
    let w := widthFn n
    let res := dpInner n tbl r j
    bitsToNat (sliceBits res 0 w) = emptySumSepDiagCount r (j : ℤ) ∧
    bitsToNat (sliceBits res w w) = emptySkewSepDiagCount r (j : ℤ) := by
  set w := widthFn n
  have hw_pos : 1 ≤ w := by dsimp only [w, widthFn]; omega
  have hpow : sepCount n < 2 ^ w :=
    (hpow_lt n).trans (Nat.pow_lt_pow_right (by decide) (by dsimp only [w, widthFn]; omega))
  have hr_le_n : sepCount r ≤ sepCount n := hmono hrn
  have hconv : ∑ i ∈ Finset.Ico 1 r, sepCount i * sepCount (r - i) ≤ sepCount r := hconv_le r hr2
  let termP : ℕ → ℕ := fun i ↦
    ((if i = 1 ∧ j ≠ 0 then 1 else 0) + emptySkewSepDiagCount i (((min j i : ℕ) : ℤ))) *
      emptySepDiagCount (r - i) (((min j (r - i) : ℕ) : ℤ))
  let termM : ℕ → ℕ := fun i ↦
    ((if i = 1 ∧ j + r - i ≠ 0 then 1 else 0) +
        emptySumSepDiagCount i (((min (j + r - i) i : ℕ) : ℤ))) *
      emptySepDiagCount (r - i) (((min ((j - i) + (i - j)) (r - i) : ℕ) : ℤ))
  have htermP_le : ∀ i ∈ Finset.Ico 1 r, termP i ≤ sepCount i * sepCount (r - i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    dsimp only [termP]
    have hL : (if i = 1 ∧ j ≠ 0 then 1 else 0) +
        emptySkewSepDiagCount i (((min j i : ℕ) : ℤ)) ≤ sepCount i := by
      have hite : (if i = 1 ∧ j ≠ 0 then 1 else 0) =
          if decide (i = 1) && !(decide (j = 0)) then 1 else 0 := by
        by_cases h1 : i = 1 <;> by_cases h2 : j = 0 <;> simp [h1, h2]
      rw [hite]
      exact iverson_skew_empty_le hi.1 _ _
    exact Nat.mul_le_mul hL (emptySepDiagCount_le_sepCount _ _)
  have htermM_le : ∀ i ∈ Finset.Ico 1 r, termM i ≤ sepCount i * sepCount (r - i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    dsimp only [termM]
    have hL : (if i = 1 ∧ j + r - i ≠ 0 then 1 else 0) +
        emptySumSepDiagCount i (((min (j + r - i) i : ℕ) : ℤ)) ≤ sepCount i := by
      have hite : (if i = 1 ∧ j + r - i ≠ 0 then 1 else 0) =
          if decide (i = 1) && !(decide (j + r - i = 0)) then 1 else 0 := by
        by_cases h1 : i = 1 <;> by_cases h2 : j + r - i = 0 <;> simp [h1, h2]
      rw [hite]
      exact iverson_sum_empty_le hi.1 _ _
    exact Nat.mul_le_mul hL (emptySepDiagCount_le_sepCount _ _)
  have hinv : ∀ m ≤ r,
      let st := iterUnary (fun p ↦ dpInnerStep p.1 p.2)
        (fun q ↦ List.replicate (2 * widthFn q.1.1.1) false) (((n, tbl), r), j) m
      bitsToNat (sliceBits st 0 w) = ∑ i ∈ Finset.Ico 1 m, termP i ∧
      bitsToNat (sliceBits st w w) = ∑ i ∈ Finset.Ico 1 m, termM i := by
    intro m hm
    induction m with
    | zero =>
      dsimp only
      rw [iterUnary_zero]
      have hrep : List.replicate (2 * w) false =
          List.replicate w false ++ List.replicate w false := by
        rw [two_mul, List.replicate_add]
      rw [hrep, sliceBits_append_left (List.length_replicate),
        sliceBits_append_right (List.length_replicate) (List.length_replicate),
        bitsToNat_replicate_false]
      simp
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · dsimp only
        rw [iterUnary_succ, iterUnary_zero]
        dsimp only [dpInnerStep]
        simp only [decide_true, ↓reduceIte]
        have hrep : List.replicate (2 * w) false =
            List.replicate w false ++ List.replicate w false := by
          rw [two_mul, List.replicate_add]
        rw [hrep, sliceBits_append_left (List.length_replicate),
          sliceBits_append_right (List.length_replicate) (List.length_replicate),
          bitsToNat_replicate_false]
        simp
      · have ih' := ih (by omega)
        dsimp only at ih' ⊢
        set prev := iterUnary (fun p ↦ dpInnerStep p.1 p.2)
          (fun q ↦ List.replicate (2 * widthFn q.1.1.1) false) (((n, tbl), r), j) m
        rw [iterUnary_succ]
        change bitsToNat (sliceBits (dpInnerStep ((((n, tbl), r), j), m) prev) 0 w) = _ ∧
          bitsToNat (sliceBits (dpInnerStep ((((n, tbl), r), j), m) prev) w w) = _
        rw [dpInnerStep_ne_zero hm_pos.ne' prev]
        have hw_eq : widthFn n = w := rfl
        simp only [hw_eq]
        have hmr : m < r := by omega
        have hslotP1 := (htbl.2 m hmr (min j m) (min_le_right j m)).2.2
        have hslotP2 := (htbl.2 (r - m) (by omega) (min j (r - m)) (min_le_right j (r - m))).1
        have hslotM1 := (htbl.2 m hmr (min (j + r - m) m) (min_le_right _ m)).2.1
        have hslotM2 := (htbl.2 (r - m) (by omega) (min ((j - m) + (m - j)) (r - m))
          (min_le_right _ _)).1
        have hlen_accP : (sliceBits prev 0 w).length = w := length_sliceBits _ _ _
        have hlen_accM : (sliceBits prev w w).length = w := length_sliceBits _ _ _
        have hlen_baseP : (getSlot n w tbl 2 m (min j m)).length = w := length_getSlot _ _ _ _ _ _
        have hlen_baseM : (getSlot n w tbl 1 m (min (j + r - m) m)).length = w :=
          length_getSlot _ _ _ _ _ _
        have hlen_rP : (getSlot n w tbl 0 (r - m) (min j (r - m))).length = w :=
          length_getSlot _ _ _ _ _ _
        have hlen_rM :
            (getSlot n w tbl 0 (r - m) (min ((j - m) + (m - j)) (r - m))).length = w :=
          length_getSlot _ _ _ _ _ _
        have hval_leftP :
            bitsToNat (if decide (m = 1) && !(decide (j = 0)) then
              addBits w (getSlot n w tbl 2 m (min j m)) (oneBits w)
            else getSlot n w tbl 2 m (min j m)) =
            (if m = 1 ∧ j ≠ 0 then 1 else 0) +
              emptySkewSepDiagCount m (((min j m : ℕ) : ℤ)) := by
          by_cases hc : m = 1 ∧ j ≠ 0
          · rcases hc with ⟨rfl, hj0⟩
            have hbool : (decide ((1 : ℕ) = 1) && !(decide (j = 0))) = true := by simp [hj0]
            rw [hbool]
            simp only [↓reduceIte]
            have hsum_lt : bitsToNat (getSlot n w tbl 2 1 (min j 1)) + bitsToNat (oneBits w) <
                2 ^ w := by
              rw [hslotP1, bitsToNat_oneBits hw_pos]
              have hle : emptySkewSepDiagCount 1 (((min j 1 : ℕ) : ℤ)) + 1 ≤ sepCount 1 := by
                have := iverson_skew_empty_le (le_refl 1) true (((min j 1 : ℕ) : ℤ))
                simp only [↓reduceIte] at this; omega
              exact hle.trans_lt ((hmono hmr.le).trans_lt (hr_le_n.trans_lt hpow))
            rw [bitsToNat_addBits hlen_baseP (length_oneBits w) hsum_lt, hslotP1,
              bitsToNat_oneBits hw_pos, Nat.add_comm _ 1]
            simp [hj0]
          · have hbool : (decide (m = 1) && !(decide (j = 0))) = false := by
              by_cases h1 : m = 1
              · have h2 : j = 0 := by by_contra hne; exact hc ⟨h1, hne⟩
                simp [h1, h2]
              · simp [h1]
            rw [hbool]
            simp only [Bool.false_eq_true, ↓reduceIte, hc, zero_add]
            exact hslotP1
        have hlen_leftP :
            (if decide (m = 1) && !(decide (j = 0)) then
              addBits w (getSlot n w tbl 2 m (min j m)) (oneBits w)
            else getSlot n w tbl 2 m (min j m)).length = w := by
          split_ifs
          · exact length_addBits _ _ _
          · exact hlen_baseP
        have hval_leftM :
            bitsToNat (if decide (m = 1) && !(decide (j + r - m = 0)) then
              addBits w (getSlot n w tbl 1 m (min (j + r - m) m)) (oneBits w)
            else getSlot n w tbl 1 m (min (j + r - m) m)) =
            (if m = 1 ∧ j + r - m ≠ 0 then 1 else 0) +
              emptySumSepDiagCount m (((min (j + r - m) m : ℕ) : ℤ)) := by
          by_cases hc : m = 1 ∧ j + r - m ≠ 0
          · rcases hc with ⟨rfl, hne1⟩
            have hbool : (decide ((1 : ℕ) = 1) && !(decide (j + r - 1 = 0))) = true := by
              simp [hne1]
            rw [hbool]
            simp only [↓reduceIte]
            have hsum_lt : bitsToNat (getSlot n w tbl 1 1 (min (j + r - 1) 1)) +
                bitsToNat (oneBits w) < 2 ^ w := by
              rw [hslotM1, bitsToNat_oneBits hw_pos]
              have hle : emptySumSepDiagCount 1 (((min (j + r - 1) 1 : ℕ) : ℤ)) + 1 ≤
                  sepCount 1 := by
                have := iverson_sum_empty_le (le_refl 1) true
                  (((min (j + r - 1) 1 : ℕ) : ℤ))
                simp only [↓reduceIte] at this; omega
              exact hle.trans_lt ((hmono hmr.le).trans_lt (hr_le_n.trans_lt hpow))
            rw [bitsToNat_addBits hlen_baseM (length_oneBits w) hsum_lt, hslotM1,
              bitsToNat_oneBits hw_pos, Nat.add_comm _ 1]
            simp [hne1]
          · have hbool : (decide (m = 1) && !(decide (j + r - m = 0))) = false := by
              by_cases h1 : m = 1
              · have h2 : j + r - 1 = 0 := by
                  by_contra hne; exact hc ⟨h1, h1 ▸ hne⟩
                simp [h1, h2]
              · simp [h1]
            rw [hbool]
            simp only [Bool.false_eq_true, ↓reduceIte, hc, zero_add]
            exact hslotM1
        have hlen_leftM :
            (if decide (m = 1) && !(decide (j + r - m = 0)) then
              addBits w (getSlot n w tbl 1 m (min (j + r - m) m)) (oneBits w)
            else getSlot n w tbl 1 m (min (j + r - m) m)).length = w := by
          split_ifs
          · exact length_addBits _ _ _
          · exact hlen_baseM
        have hsub_P : Finset.Ico 1 (m + 1) ⊆ Finset.Ico 1 r := by
          intro x hx; rw [Finset.mem_Ico] at hx ⊢; omega
        have hboundP_m1 : ∑ i ∈ Finset.Ico 1 (m + 1), termP i < 2 ^ w := by
          have h1 : ∑ i ∈ Finset.Ico 1 (m + 1), termP i ≤
              ∑ i ∈ Finset.Ico 1 (m + 1), sepCount i * sepCount (r - i) :=
            Finset.sum_le_sum fun i hi ↦ htermP_le i (hsub_P hi)
          have h2 : ∑ i ∈ Finset.Ico 1 (m + 1), sepCount i * sepCount (r - i) ≤
              ∑ i ∈ Finset.Ico 1 r, sepCount i * sepCount (r - i) :=
            Finset.sum_le_sum_of_subset hsub_P
          exact (h1.trans (h2.trans (hconv.trans hr_le_n))).trans_lt hpow
        have hboundM_m1 : ∑ i ∈ Finset.Ico 1 (m + 1), termM i < 2 ^ w := by
          have h1 : ∑ i ∈ Finset.Ico 1 (m + 1), termM i ≤
              ∑ i ∈ Finset.Ico 1 (m + 1), sepCount i * sepCount (r - i) :=
            Finset.sum_le_sum fun i hi ↦ htermM_le i (hsub_P hi)
          have h2 : ∑ i ∈ Finset.Ico 1 (m + 1), sepCount i * sepCount (r - i) ≤
              ∑ i ∈ Finset.Ico 1 r, sepCount i * sepCount (r - i) :=
            Finset.sum_le_sum_of_subset hsub_P
          exact (h1.trans (h2.trans (hconv.trans hr_le_n))).trans_lt hpow
        have htermP_lt : termP m < 2 ^ w :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_Ico.mpr ⟨hm_pos, by omega⟩)).trans_lt hboundP_m1
        have htermM_lt : termM m < 2 ^ w :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_Ico.mpr ⟨hm_pos, by omega⟩)).trans_lt hboundM_m1
        have hmulP : bitsToNat (mulBits w
            (if decide (m = 1) && !(decide (j = 0)) then
              addBits w (getSlot n w tbl 2 m (min j m)) (oneBits w)
            else getSlot n w tbl 2 m (min j m))
            (getSlot n w tbl 0 (r - m) (min j (r - m)))) = termP m := by
          have h := bitsToNat_mulBits hlen_leftP hlen_rP
            (by rw [hval_leftP, hslotP2]; exact htermP_lt)
          rw [hval_leftP, hslotP2] at h
          exact h
        have hmulM : bitsToNat (mulBits w
            (if decide (m = 1) && !(decide (j + r - m = 0)) then
              addBits w (getSlot n w tbl 1 m (min (j + r - m) m)) (oneBits w)
            else getSlot n w tbl 1 m (min (j + r - m) m))
            (getSlot n w tbl 0 (r - m) (min ((j - m) + (m - j)) (r - m)))) = termM m := by
          have h := bitsToNat_mulBits hlen_leftM hlen_rM
            (by rw [hval_leftM, hslotM2]; exact htermM_lt)
          rw [hval_leftM, hslotM2] at h
          exact h
        have hsum_ico : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.Ico 1 (m + 1), f i =
            (∑ i ∈ Finset.Ico 1 m, f i) + f m := fun f ↦ Finset.sum_Ico_succ_top hm_pos f
        rw [sliceBits_append_left (length_addBits _ _ _),
          sliceBits_append_right (length_addBits _ _ _) (length_addBits _ _ _)]
        constructor
        · have h := bitsToNat_addBits hlen_accP (length_mulBits _ _ _)
            (by rw [ih'.1, hmulP, ← hsum_ico]; exact hboundP_m1)
          rw [ih'.1, hmulP, ← hsum_ico] at h
          exact h
        · have h := bitsToNat_addBits hlen_accM (length_mulBits _ _ _)
            (by rw [ih'.2, hmulM, ← hsum_ico]; exact hboundM_m1)
          rw [ih'.2, hmulM, ← hsum_ico] at h
          exact h
  have hfin := hinv r le_rfl
  dsimp only [dpInner] at hfin ⊢
  constructor
  · rw [hfin.1, emptySumSepDiagCount_rec hr2 (j : ℤ)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    dsimp only [termP]
    have hneq : ((j : ℤ) ≠ 0) ↔ j ≠ 0 := by omega
    have hj_abs : (j : ℤ).natAbs = j := Int.natAbs_natCast j
    conv_rhs =>
      rw [emptySkewSepDiagCount_clamp i (j : ℤ), emptySepDiagCount_clamp (r - i) (j : ℤ), hj_abs]
    simp [hneq]
  · rw [hfin.2, emptySkewSepDiagCount_rec hr2 (j : ℤ)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    dsimp only [termM]
    have hjri : ((j : ℤ) + (r : ℤ) - (i : ℤ)).natAbs = j + r - i := by omega
    have hji : ((j : ℤ) - (i : ℤ)).natAbs = (j - i) + (i - j) := by omega
    have hneq : ((j : ℤ) + (r : ℤ) - (i : ℤ) ≠ 0) ↔ j + r - i ≠ 0 := by omega
    conv_rhs =>
      rw [emptySumSepDiagCount_clamp i ((j : ℤ) + (r : ℤ) - (i : ℤ)),
        emptySepDiagCount_clamp (r - i) ((j : ℤ) - (i : ℤ)), hjri, hji]
    simp [hneq]

private lemma dpRowStep_correct
    (hpow_lt : ∀ i, sepCount i < 2 ^ (3 * i))
    (hmono : Monotone sepCount)
    (hconv_le : ∀ r, 2 ≤ r →
      ∑ i ∈ Finset.Ico 1 r, sepCount i * sepCount (r - i) ≤ sepCount r)
    {n r : ℕ} {tbl : List Bool} (hrn : r ≤ n)
    (htbl : TblMatchesUpTo n tbl r) :
    TblMatchesUpTo n (dpRowStep (n, r) tbl) (r + 1) := by
  have hw_pos : 1 ≤ widthFn n := by dsimp only [widthFn]; omega
  have hpow : sepCount n < 2 ^ widthFn n :=
    (hpow_lt n).trans (Nat.pow_lt_pow_right (by decide) (by dsimp only [widthFn]; omega))
  have hr_le_n : sepCount r ≤ sepCount n := hmono hrn
  have hcol : ∀ m ≤ r + 1,
      let t := iterUnary (fun q ↦ dpColStep (q.1.1.1, q.1.2) q.2) (fun q ↦ q.2) ((n, r), tbl) m
      t.length = tableLen n (widthFn n) ∧
      (∀ r₀ < r, ∀ j₀ ≤ r₀,
        bitsToNat (getSlot n (widthFn n) t 0 r₀ j₀) = emptySepDiagCount r₀ (j₀ : ℤ) ∧
        bitsToNat (getSlot n (widthFn n) t 1 r₀ j₀) = emptySumSepDiagCount r₀ (j₀ : ℤ) ∧
        bitsToNat (getSlot n (widthFn n) t 2 r₀ j₀) = emptySkewSepDiagCount r₀ (j₀ : ℤ)) ∧
      (∀ j₀ < m,
        bitsToNat (getSlot n (widthFn n) t 0 r j₀) = emptySepDiagCount r (j₀ : ℤ) ∧
        bitsToNat (getSlot n (widthFn n) t 1 r j₀) = emptySumSepDiagCount r (j₀ : ℤ) ∧
        bitsToNat (getSlot n (widthFn n) t 2 r j₀) = emptySkewSepDiagCount r (j₀ : ℤ)) := by
    intro m hm
    induction m with
    | zero =>
      dsimp only
      rw [iterUnary_zero]
      exact ⟨htbl.1, htbl.2, fun j₀ hj₀ ↦ by omega⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨hcur_len, ih_prev, ih_cur⟩
      dsimp only at hcur_len ih_prev ih_cur ⊢
      set cur := iterUnary (fun q ↦ dpColStep (q.1.1.1, q.1.2) q.2)
        (fun q ↦ q.2) ((n, r), tbl) m
      have hmn : m ≤ n := by omega
      have hcur_match : TblMatchesUpTo n cur r := ⟨hcur_len, ih_prev⟩
      rw [iterUnary_succ]
      rcases lt_or_ge r 2 with hr2 | hr2
      · rw [dpColStep_lt hr2 cur]
        set eVal := if decide (r = 1) && !(decide (m = 0)) then
          oneBits (widthFn n) else List.replicate (widthFn n) false
        set zVal := List.replicate (widthFn n) false
        have he_len : eVal.length = widthFn n := by
          dsimp only [eVal]
          split_ifs <;> simp [length_oneBits]
        have hz_len : zVal.length = widthFn n := List.length_replicate
        refine ⟨by rw [length_setRowTriple, hcur_len], fun r₀ hr₀ j₀ hj₀ ↦ ?_, fun j₀ hj₀ ↦ ?_⟩
        · rw [getSlot_setRowTriple_ne hrn hmn (by omega) (by omega) (Or.inl (by omega)),
            getSlot_setRowTriple_ne hrn hmn (by omega) (by omega) (Or.inl (by omega)),
            getSlot_setRowTriple_ne hrn hmn (by omega) (by omega) (Or.inl (by omega))]
          exact ih_prev r₀ hr₀ j₀ hj₀
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj₀) with hj_lt | rfl
          · rw [getSlot_setRowTriple_ne hrn hmn hrn (by omega) (Or.inr (by omega)),
              getSlot_setRowTriple_ne hrn hmn hrn (by omega) (Or.inr (by omega)),
              getSlot_setRowTriple_ne hrn hmn hrn (by omega) (Or.inr (by omega))]
            exact ih_cur j₀ hj_lt
          · rw [getSlot_setRowTriple_self_0 hcur_len he_len hrn hmn,
              getSlot_setRowTriple_self_1 hcur_len hz_len hrn hmn,
              getSlot_setRowTriple_self_2 hcur_len hz_len hrn hmn]
            have hz0 : bitsToNat zVal = 0 := bitsToNat_replicate_false _
            rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
            · obtain rfl : j₀ = 0 := by omega
              simp [eVal, hz0, bitsToNat_replicate_false]
            · rw [hz0]
              refine ⟨?_, by simp, by simp⟩
              by_cases hj0 : j₀ = 0
              · subst hj0
                simp [eVal, bitsToNat_replicate_false]
              · have hcond : (decide ((1 : ℕ) = 1) && !(decide (j₀ = 0))) = true := by simp [hj0]
                dsimp only [eVal]
                rw [hcond, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                  bitsToNat_oneBits hw_pos]
                simp [hj0]
      · rw [dpColStep_ge hr2 cur]
        have hd := dpInner_correct hpow_lt hmono hconv_le (j := m) hr2 hrn hcur_match
        dsimp only at hd
        set res := dpInner n cur r m
        set ePlus := sliceBits res 0 (widthFn n)
        set eMinus := sliceBits res (widthFn n) (widthFn n)
        set eTotal := addBits (widthFn n) ePlus eMinus
        have hlenP : ePlus.length = widthFn n := length_sliceBits _ _ _
        have hlenM : eMinus.length = widthFn n := length_sliceBits _ _ _
        have hlenT : eTotal.length = widthFn n := length_addBits _ _ _
        have hsum_lt : bitsToNat ePlus + bitsToNat eMinus < 2 ^ widthFn n := by
          rw [hd.1, hd.2, ← emptySepDiagCount_rec hr2 (m : ℤ)]
          exact (emptySepDiagCount_le_sepCount r (m : ℤ)).trans_lt (hr_le_n.trans_lt hpow)
        have hvalT : bitsToNat eTotal = emptySepDiagCount r (m : ℤ) := by
          rw [bitsToNat_addBits hlenP hlenM hsum_lt, hd.1, hd.2, ← emptySepDiagCount_rec hr2]
        refine ⟨by rw [length_setRowTriple, hcur_len], fun r₀ hr₀ j₀ hj₀ ↦ ?_, fun j₀ hj₀ ↦ ?_⟩
        · rw [getSlot_setRowTriple_ne hrn hmn (by omega) (by omega) (Or.inl (by omega)),
            getSlot_setRowTriple_ne hrn hmn (by omega) (by omega) (Or.inl (by omega)),
            getSlot_setRowTriple_ne hrn hmn (by omega) (by omega) (Or.inl (by omega))]
          exact ih_prev r₀ hr₀ j₀ hj₀
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj₀) with hj_lt | rfl
          · rw [getSlot_setRowTriple_ne hrn hmn hrn (by omega) (Or.inr (by omega)),
              getSlot_setRowTriple_ne hrn hmn hrn (by omega) (Or.inr (by omega)),
              getSlot_setRowTriple_ne hrn hmn hrn (by omega) (Or.inr (by omega))]
            exact ih_cur j₀ hj_lt
          · rw [getSlot_setRowTriple_self_0 hcur_len hlenT hrn hmn,
              getSlot_setRowTriple_self_1 hcur_len hlenP hrn hmn,
              getSlot_setRowTriple_self_2 hcur_len hlenM hrn hmn]
            exact ⟨hvalT, hd.1, hd.2⟩
  rcases hcol (r + 1) le_rfl with ⟨hlen, hprev, hcur⟩
  refine ⟨hlen, fun r₀ hr₀ j₀ hj₀ ↦ ?_⟩
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr₀) with hlt | rfl
  · exact hprev r₀ hlt j₀ hj₀
  · exact hcur j₀ (Nat.lt_succ_of_le hj₀)

private lemma dpTableBits_correct
    (hpow_lt : ∀ i, sepCount i < 2 ^ (3 * i))
    (hmono : Monotone sepCount)
    (hconv_le : ∀ r, 2 ≤ r →
      ∑ i ∈ Finset.Ico 1 r, sepCount i * sepCount (r - i) ≤ sepCount r)
    (n : ℕ) : TblMatchesUpTo n (dpTableBits n) (n + 1) := by
  have hinv : ∀ k ≤ n + 1,
      TblMatchesUpTo n (iterUnary (fun q ↦ dpRowStep q.1 q.2)
        (fun m ↦ List.replicate (tableLen m (widthFn m)) false) n k) k := by
    intro k hk
    induction k with
    | zero =>
      rw [iterUnary_zero]
      exact ⟨by simp, fun r hr ↦ by omega⟩
    | succ k ih =>
      rw [iterUnary_succ]
      exact dpRowStep_correct hpow_lt hmono hconv_le (by omega) (ih (by omega))
  exact hinv (n + 1) le_rfl

/-- Polynomial-time computability of `sepDerCount` under unary input encoding and canonical binary
output encoding, given the exponential, monotonicity, and convolution bounds for `sepCount`. -/
theorem sepDerCount_computableInPolyTime_of_bounds
    (hpow_lt : ∀ i, sepCount i < 2 ^ (3 * i))
    (hmono : Monotone sepCount)
    (hconv_le : ∀ r, 2 ≤ r →
      ∑ i ∈ Finset.Ico 1 r, sepCount i * sepCount (r - i) ≤ sepCount r) :
    Computability.ComputableInPolyTime Computability.unaryEncodeNat Computability.encodeNat
      sepDerCount := by
  have h_eq : ∀ n, Computability.encodeNat (sepDerCount n) = sepDerCountBits n := fun n ↦ by
    have hslot :=
      (dpTableBits_correct hpow_lt hmono hconv_le n).2 n (Nat.lt_succ_self n) 0 (Nat.zero_le n)
    rw [sepDerCountBits, toEncodeNatBits_eq_encodeNat, hslot.1, Nat.cast_zero,
      emptySepDiagCount_zero_eq_sepDerCount]
  have h_unary : Computability.ComputableInPolyTime Computability.unaryUnit
      Computability.encodeNat sepDerCount :=
    cip_reencode_target cip_sepDerCountBits h_eq
  have h_u2u : Computability.ComputableInPolyTime Computability.unaryEncodeNat
      Computability.unaryUnit id := by
    refine (Computability.computableInPolyTime_map (fun _ : Bool ↦ ())).reencode fun n ↦ ?_
    dsimp only [id_eq]
    induction n with
    | zero => rw [Computability.unaryUnit_zero]; rfl
    | succ n ih =>
      rw [Computability.unaryUnit_succ, Computability.unaryEncodeNat, List.map_cons, ih]
  exact h_u2u.comp h_unary

end Papers.arxiv_2608_27583
