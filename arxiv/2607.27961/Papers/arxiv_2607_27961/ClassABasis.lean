module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Guan, Shuai Shao, Ke Shi, "An LP
   Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism",
   arXiv:2607.27961, https://arxiv.org/abs/2607.27961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27961.GridEncoding
public import Papers.arxiv_2607_27961.QuadraticGaussSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary RREF Basis Extraction and Mod-4 Quadratic Phase Decomposition for `𝒜`

This module provides the two structural engines underlying the polynomial-time `#EO(𝒜)` evaluator:

1. **Exact `𝔽₂` RREF basis extraction (`rrefBasis`)**: given a list `V` of `r`-bit vectors
   representing a linear subspace `W ≤ (Fin r → ZMod 2)`, computes a reduced row-echelon basis
   `pivots : List (ℕ × List Bool)` of `(pivotCol, basisVec)` pairs in polynomial time.
2. **Observable mod-4 quadratic phase decomposition (`isClassA_quad_decomp`)**: for any nonzero
   signature `f ∈ 𝒜` with base point `α₀ ∈ Function.support f` and basis vectors `b_0, ..., b_{k-1}`
   of `Function.support f - α₀`, expresses `f(α₀ + ∑_t c_t b_t) / f(α₀)` as `i^{Q(c)}` where the
   linear and cross-term coefficients of `Q` are read directly from single-basis and pairwise
   function ratios `f(α₀ + b_t) / f(α₀)` and
   `f(α₀ + b_t + b_s) f(α₀) / (f(α₀ + b_t) f(α₀ + b_s))`.

## Main definitions

- `Papers.arxiv_2607_27961.xorBits`, `rrefStep`, `rrefBasis`: polynomial-time `𝔽₂` RREF.
- `Papers.arxiv_2607_27961.gaussRatToZ4`, `isNegOneGaussRat`: exact phase extraction from `ℚ[i]`.

## Main results

- `Papers.arxiv_2607_27961.rrefBasis_spec`: basis well-formedness, pivot orthogonality, and exact
  membership characterization of a linear subspace `W ≤ (Fin r → ZMod 2)`.
- `Papers.arxiv_2607_27961.isClassA_quad_decomp`: canonical observable mod-4 quadratic phase
  decomposition for any nonzero `IsClassA` signature.
- `Papers.arxiv_2607_27961.computableInPolyTime_rrefBasis`,
  `Papers.arxiv_2607_27961.computableInPolyTime_gaussRatToZ4`,
  `Papers.arxiv_2607_27961.computableInPolyTime_isNegOneGaussRat`.
-/

public section

namespace Papers.arxiv_2607_27961

open Finset Cslib Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Bitwise XOR, `𝔽₂` RREF, and `ℚ[i]` phase decoders -/

/-- Bitwise XOR of two bit lists. -/
@[expose] def xorBits (a b : List Bool) : List Bool :=
  a.zipWith Bool.xor b

/-- State `(pivots, rows)` of column-by-column `𝔽₂` RREF. -/
abbrev RrefState := List (ℕ × List Bool) × List (List Bool)

/-- Encoding of `RrefState`. -/
abbrev encRrefState : RrefState ↪ List Bool :=
  encPair (encList (encPair encUnary encBits)) (encList encBits)

/-- One RREF pivot elimination step at column `j`. -/
def rrefStep (st : RrefState) (j : ℕ) : RrefState :=
  match st.2.find? fun row ↦ row.getD j false with
  | none => st
  | some p =>
    let pivots' :=
      (st.1.map fun pb ↦ (pb.1, if pb.2.getD j false then xorBits pb.2 p else pb.2)) ++ [(j, p)]
    let rows' := st.2.map fun row ↦ if row.getD j false then xorBits row p else row
    (pivots', rows')

/-- Compute an `𝔽₂` RREF pivot basis `(pivotCol, basisVec)` for bit vectors of width `r`. -/
def rrefBasis (r : ℕ) (V : List (List Bool)) : List (ℕ × List Bool) :=
  ((List.range r).foldl rrefStep ([], V)).1

/-- Decode a Gaussian rational in `{1, i, -1, -i}` into `ZMod4Bit`. -/
def gaussRatToZ4 (q : GaussRat) : ZMod4Bit :=
  if q.1 == 1 && q.2 == 0 then (false, false)
  else if q.1 == 0 && q.2 == 1 then (true, false)
  else if q.1 == -1 && q.2 == 0 then (false, true)
  else (true, true)

/-- Test whether a Gaussian rational equals `-1`. -/
def isNegOneGaussRat (q : GaussRat) : Bool :=
  q.1 == -1 && q.2 == 0

lemma gaussRatToZ4_spec (q : GaussRat) (a : ZMod 4)
    (hq : grToComplex q = Complex.I ^ a.val) :
    z4ToZMod4 (gaussRatToZ4 q) = a := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hcheck : ∀ (r s : ℚ), grToComplex q = (r : ℂ) + (s : ℂ) * Complex.I → q = (r, s) := by
    intro r s h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [grToComplex_re] at hre
    rw [grToComplex_im] at him
    simp only [Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hre him
    exact Prod.ext (by exact_mod_cast hre) (by exact_mod_cast him)
  have ha : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases ha a with rfl | rfl | rfl | rfl
  · have hq' : q = (1, 0) := hcheck 1 0 (by
      rw [show (0 : ZMod 4).val = 0 by decide, pow_zero] at hq
      simpa using hq)
    rw [hq']; decide
  · have hq' : q = (0, 1) := hcheck 0 1 (by
      rw [show (1 : ZMod 4).val = 1 by decide, pow_one] at hq
      simpa using hq)
    rw [hq']; decide
  · have hq' : q = (-1, 0) := hcheck (-1) 0 (by
      rw [show (2 : ZMod 4).val = 2 by decide, Complex.I_sq] at hq
      simpa using hq)
    rw [hq']; decide
  · have hq' : q = (0, -1) := hcheck 0 (-1) (by
      rw [show (3 : ZMod 4).val = 3 by decide, hI3] at hq
      simpa using hq)
    rw [hq']; decide

lemma isNegOneGaussRat_spec (q : GaussRat) (b : Bool)
    (hq : grToComplex q = if b then (-1 : ℂ) else 1) :
    isNegOneGaussRat q = b := by
  have hcheck : ∀ (r s : ℚ), grToComplex q = (r : ℂ) + (s : ℂ) * Complex.I → q = (r, s) := by
    intro r s h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [grToComplex_re] at hre
    rw [grToComplex_im] at him
    simp only [Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hre him
    exact Prod.ext (by exact_mod_cast hre) (by exact_mod_cast him)
  cases b
  · have hq' : q = (1, 0) := hcheck 1 0 (by simpa using hq)
    rw [hq']; decide
  · have hq' : q = (-1, 0) := hcheck (-1) 0 (by simpa using hq)
    rw [hq']; decide

/-! ### Part 2: Exact correctness of `𝔽₂` RREF (`rrefBasis`) -/

section RrefCorrectness

lemma xorBits_length (a b : List Bool) : (xorBits a b).length = min a.length b.length := by
  simp [xorBits]

lemma xorBits_nil_left (b : List Bool) : xorBits [] b = [] := rfl

lemma xorBits_cons_cons (u v : Bool) (us vs : List Bool) :
    xorBits (u :: us) (v :: vs) = (u ^^ v) :: xorBits us vs := rfl

lemma xorBits_getElem {a b : List Bool} {i : ℕ} (hi : i < (xorBits a b).length) :
    (xorBits a b)[i] =
      (a[i]'(by rw [xorBits_length] at hi; omega) ^^
        b[i]'(by rw [xorBits_length] at hi; omega)) := by
  simp [xorBits]

lemma xorBits_getD {a b : List Bool} {r i : ℕ} (ha : a.length = r) (hb : b.length = r)
    (hi : i < r) : (xorBits a b).getD i false = (a.getD i false ^^ b.getD i false) := by
  have hi' : i < (xorBits a b).length := by rw [xorBits_length, ha, hb, min_self]; exact hi
  rw [list_getD_eq_getElem _ _ hi', list_getD_eq_getElem _ _ (by omega),
    list_getD_eq_getElem _ _ (by omega)]
  simp [xorBits]

lemma finOfBits_xorBits {r : ℕ} {a b : List Bool} (ha : a.length = r) (hb : b.length = r) :
    finOfBits r (xorBits a b) = finOfBits r a + finOfBits r b := by
  funext i
  simp only [finOfBits_apply, Pi.add_apply, xorBits_getD ha hb i.2]
  cases a.getD i.1 false <;> cases b.getD i.1 false <;> decide

lemma bitsOfFin_add {r : ℕ} (x y : Fin r → ZMod 2) :
    bitsOfFin (x + y) = xorBits (bitsOfFin x) (bitsOfFin y) := by
  apply List.ext_getElem
  · simp [bitsOfFin_length, xorBits]
  · intro i hi1 hi2
    have hir : i < r := by rw [bitsOfFin_length] at hi1; exact hi1
    simp only [bitsOfFin_getElem, xorBits, List.getElem_zipWith, Pi.add_apply]
    rcases zmod2_eq_zero_or_one (x ⟨i, hir⟩) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (y ⟨i, hir⟩) with hy | hy <;>
      simp [hx, hy, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Pivot linear combination `∑_{(c, b) ∈ pivots} x(c) • b` in `Fin r → ZMod 2`. -/
def pivotLinComb (r : ℕ) (pivots : List (ℕ × List Bool)) (x : Fin r → ZMod 2) :
    Fin r → ZMod 2 :=
  (pivots.map fun pb ↦
    if h : pb.1 < r then x ⟨pb.1, h⟩ • finOfBits r pb.2 else 0).sum

lemma pivotLinComb_nil (r : ℕ) (x : Fin r → ZMod 2) :
    pivotLinComb r [] x = 0 := by simp [pivotLinComb]

lemma pivotLinComb_cons (r : ℕ) (pb : ℕ × List Bool) (rest : List (ℕ × List Bool))
    (x : Fin r → ZMod 2) :
    pivotLinComb r (pb :: rest) x =
      (if h : pb.1 < r then x ⟨pb.1, h⟩ • finOfBits r pb.2 else 0) +
        pivotLinComb r rest x := by
  simp [pivotLinComb]

lemma pivotLinComb_eq_sum_ofFn {r : ℕ} (pivots : List (ℕ × List Bool))
    (x : Fin r → ZMod 2) :
    pivotLinComb r pivots x =
      ∑ t : Fin pivots.length,
        if h : pivots[t.1].1 < r then x ⟨pivots[t.1].1, h⟩ • finOfBits r pivots[t.1].2 else 0 := by
  unfold pivotLinComb
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ by simp

private lemma pivotLinComb_append (r : ℕ) (p₁ p₂ : List (ℕ × List Bool)) (x : Fin r → ZMod 2) :
    pivotLinComb r (p₁ ++ p₂) x = pivotLinComb r p₁ x + pivotLinComb r p₂ x := by
  simp [pivotLinComb]

private lemma pivotLinComb_singleton {r : ℕ} {c : ℕ} (hc : c < r) (b : List Bool)
    (x : Fin r → ZMod 2) :
    pivotLinComb r [(c, b)] x = x ⟨c, hc⟩ • finOfBits r b := by
  simp [pivotLinComb, hc]

private lemma pivotLinComb_mem {r : ℕ} {W : Submodule (ZMod 2) (Fin r → ZMod 2)}
    {pivots : List (ℕ × List Bool)}
    (hmem : ∀ pb ∈ pivots, finOfBits r pb.2 ∈ W) (x : Fin r → ZMod 2) :
    pivotLinComb r pivots x ∈ W := by
  induction pivots with
  | nil => exact W.zero_mem
  | cons pb rest ih =>
    simp only [pivotLinComb, List.map_cons, List.sum_cons]
    refine W.add_mem ?_ (ih fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq))
    split_ifs with h
    · exact W.smul_mem _ (hmem pb List.mem_cons_self)
    · exact W.zero_mem

private lemma pivotLinComb_elim {r : ℕ} (pivots : List (ℕ × List Bool)) (k : ℕ) (hk : k < r)
    (p : List Bool) (hp : p.length = r)
    (hlen : ∀ pb ∈ pivots, pb.2.length = r) (x : Fin r → ZMod 2) :
    pivotLinComb r
      (pivots.map fun pb ↦ (pb.1, if pb.2.getD k false then xorBits pb.2 p else pb.2)) x =
      pivotLinComb r pivots x + (pivotLinComb r pivots x ⟨k, hk⟩) • finOfBits r p := by
  induction pivots with
  | nil => simp [pivotLinComb]
  | cons pb rest ih =>
    have hpb_len : pb.2.length = r := hlen pb List.mem_cons_self
    have hrest_len : ∀ q ∈ rest, q.2.length = r := fun q hq ↦ hlen q (List.mem_cons_of_mem _ hq)
    have hih := ih hrest_len
    simp only [pivotLinComb, List.map_cons, List.sum_cons, Pi.add_apply, add_smul] at hih ⊢
    have hhead :
        (if h : pb.1 < r then
          x ⟨pb.1, h⟩ • finOfBits r (if pb.2.getD k false then xorBits pb.2 p else pb.2)
        else 0) =
        (if h : pb.1 < r then x ⟨pb.1, h⟩ • finOfBits r pb.2 else 0) +
          ((if h : pb.1 < r then x ⟨pb.1, h⟩ • finOfBits r pb.2 else 0) ⟨k, hk⟩) •
            finOfBits r p := by
      split_ifs with h hbk
      · rw [finOfBits_xorBits hpb_len hp, smul_add]
        simp only [Pi.smul_apply, finOfBits_apply, hbk, ↓reduceIte, smul_eq_mul, mul_one]
      · simp only [Pi.smul_apply, finOfBits_apply, hbk, Bool.false_eq_true, ↓reduceIte, smul_eq_mul,
          mul_zero, zero_smul, add_zero]
      · simp
    rw [hhead, hih]
    abel

private lemma pivotLinComb_eval_eq_foldl {r : ℕ} (pivots : List (ℕ × List Bool))
    (x : Fin r → ZMod 2) (q : Fin r) :
    pivotLinComb r pivots x q =
      (pivots.map fun pb ↦
        if pb.2.getD q.1 false then
          if h : pb.1 < r then x ⟨pb.1, h⟩ else 0
        else 0).sum := by
  induction pivots with
  | nil => simp [pivotLinComb]
  | cons pb rest ih =>
    rw [pivotLinComb_cons]
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
    congr 1
    split_ifs with h1 h2
    · simp only [Pi.smul_apply, finOfBits_apply, h2, ↓reduceIte, smul_eq_mul, mul_one]
    · have h2' : pb.2.getD q.1 false = false := Bool.eq_false_iff.mpr h2
      simp only [Pi.smul_apply, finOfBits_apply, h2', Bool.false_eq_true, ↓reduceIte, smul_eq_mul,
        mul_zero]
    · simp
    · simp

private lemma pivotLinComb_eval_bool {r : ℕ} (pivots : List (ℕ × List Bool))
    (x : Fin r → ZMod 2) (q : Fin r) :
    decide (pivotLinComb r pivots x q = 1) =
      pivots.foldl (fun acc pb ↦
        acc ^^ (pb.2.getD q.1 false &&
          if h : pb.1 < r then decide (x ⟨pb.1, h⟩ = 1) else false)) false := by
  have hgen : ∀ (init : Bool) (ps : List (ℕ × List Bool)),
      ps.foldl (fun acc pb ↦
        acc ^^ (pb.2.getD q.1 false &&
          if h : pb.1 < r then decide (x ⟨pb.1, h⟩ = 1) else false)) init =
      (init ^^ decide (pivotLinComb r ps x q = 1)) := by
    intro init ps
    induction ps generalizing init with
    | nil => simp [pivotLinComb]
    | cons pb rest ih =>
      simp only [List.foldl_cons, ih]
      rw [pivotLinComb_cons, Pi.add_apply]
      by_cases hpb : pb.1 < r
      · simp only [hpb, ↓reduceDIte, Pi.smul_apply, finOfBits_apply, smul_eq_mul]
        rcases zmod2_eq_zero_or_one (x ⟨pb.1, hpb⟩) with hx | hx <;>
          rcases zmod2_eq_zero_or_one (pivotLinComb r rest x q) with hr | hr <;>
          cases init <;> cases pb.2.getD q.1 false <;>
          simp [hx, hr, show (1 : ZMod 2) + 1 = 0 by decide]
      · simp [hpb]
  simpa using (hgen false pivots).symm

private def RrefInv (r : ℕ) (W : Submodule (ZMod 2) (Fin r → ZMod 2)) (k : ℕ)
    (st : RrefState) : Prop :=
  (∀ pb ∈ st.1, pb.1 < k ∧ pb.2.length = r ∧ finOfBits r pb.2 ∈ W) ∧
  (st.1.map Prod.fst).Nodup ∧
  (∀ pb₁ ∈ st.1, ∀ pb₂ ∈ st.1, pb₁.2.getD pb₂.1 false = decide (pb₁.1 = pb₂.1)) ∧
  (∀ row ∈ st.2, row.length = r ∧ finOfBits r row ∈ W ∧
    ∀ j < k, row.getD j false = false) ∧
  (∀ w ∈ W, bitsOfFin (w + pivotLinComb r st.1 w) ∈ st.2)

private lemma rrefStep_inv {r : ℕ} {W : Submodule (ZMod 2) (Fin r → ZMod 2)} {k : ℕ} (hk : k < r)
    {st : RrefState} (hinv : RrefInv r W k st) :
    RrefInv r W (k + 1) (rrefStep st k) := by
  obtain ⟨hpiv_wf, hpiv_nd, hpiv_orth, hrow_wf, hspan⟩ := hinv
  unfold rrefStep
  cases hfind : st.2.find? fun row ↦ row.getD k false with
  | none =>
    refine ⟨fun pb hpb ↦ by have h := hpiv_wf pb hpb; exact ⟨by omega, h.2.1, h.2.2⟩,
      hpiv_nd, hpiv_orth, fun row hrow ↦ ?_, hspan⟩
    obtain ⟨hlen, hmem, hzero⟩ := hrow_wf row hrow
    refine ⟨hlen, hmem, fun j hj ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk
      have hnone := List.find?_eq_none.mp hfind row hrow
      cases hbit : row.getD j false <;> simp_all
    · exact hzero j (by omega)
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp_bit : p.getD k false = true :=
      List.find?_some (p := fun row : List Bool ↦ row.getD k false) hfind
    obtain ⟨hp_len, hp_W, hp_zero⟩ := hrow_wf p hp_mem
    have hstep_piv_wf : ∀ pb ∈ (st.1.map fun pb ↦
        (pb.1, if pb.2.getD k false then xorBits pb.2 p else pb.2)) ++ [(k, p)],
        pb.1 < k + 1 ∧ pb.2.length = r ∧ finOfBits r pb.2 ∈ W := by
      intro pb hpb
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpb
      rcases hpb with ⟨pb₀, hpb₀, rfl⟩ | rfl
      · obtain ⟨hc, hlen, hW⟩ := hpiv_wf pb₀ hpb₀
        refine ⟨by omega, ?_, ?_⟩
        · split_ifs
          · rw [xorBits_length, hlen, hp_len, min_self]
          · exact hlen
        · split_ifs
          · rw [finOfBits_xorBits hlen hp_len]; exact W.add_mem hW hp_W
          · exact hW
      · exact ⟨by omega, hp_len, hp_W⟩
    have hstep_nd : (((st.1.map fun pb ↦
        (pb.1, if pb.2.getD k false then xorBits pb.2 p else pb.2)) ++ [(k, p)]).map
          Prod.fst).Nodup := by
      rw [List.map_append, List.map_map]
      have hmap_eq : (Prod.fst ∘ fun pb : ℕ × List Bool ↦
          (pb.1, if pb.2.getD k false then xorBits pb.2 p else pb.2)) = Prod.fst := rfl
      rw [hmap_eq, List.nodup_append]
      refine ⟨hpiv_nd, List.nodup_singleton _, fun c hc c' hc' ↦ ?_⟩
      simp only [List.mem_map, List.mem_singleton] at hc hc'
      obtain ⟨pb, hpb, rfl⟩ := hc
      obtain ⟨_, rfl, rfl⟩ := hc'
      have := (hpiv_wf pb hpb).1
      omega
    have hstep_orth : ∀ pb₁ ∈ (st.1.map fun pb ↦
          (pb.1, if pb.2.getD k false then xorBits pb.2 p else pb.2)) ++ [(k, p)],
        ∀ pb₂ ∈ (st.1.map fun pb ↦
          (pb.1, if pb.2.getD k false then xorBits pb.2 p else pb.2)) ++ [(k, p)],
        pb₁.2.getD pb₂.1 false = decide (pb₁.1 = pb₂.1) := by
      intro pb₁ h1 pb₂ h2
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at h1 h2
      rcases h1 with ⟨u₁, hu₁, rfl⟩ | rfl <;> rcases h2 with ⟨u₂, hu₂, rfl⟩ | rfl
      · obtain ⟨hc₁, hl₁, -⟩ := hpiv_wf u₁ hu₁
        obtain ⟨hc₂, -, -⟩ := hpiv_wf u₂ hu₂
        dsimp only
        split_ifs with hbit
        · rw [xorBits_getD hl₁ hp_len (by omega), hp_zero u₂.1 hc₂, Bool.xor_false]
          exact hpiv_orth u₁ hu₁ u₂ hu₂
        · exact hpiv_orth u₁ hu₁ u₂ hu₂
      · obtain ⟨hc₁, hl₁, -⟩ := hpiv_wf u₁ hu₁
        have hne : u₁.1 ≠ k := by omega
        dsimp only
        rw [decide_eq_false hne]
        split_ifs with hbit
        · rw [xorBits_getD hl₁ hp_len hk, hbit, hp_bit]; rfl
        · exact Bool.eq_false_iff.mpr hbit
      · obtain ⟨hc₂, -, -⟩ := hpiv_wf u₂ hu₂
        have hne : k ≠ u₂.1 := by omega
        dsimp only
        rw [decide_eq_false hne]
        exact hp_zero u₂.1 hc₂
      · rw [hp_bit]; simp
    have hstep_row_wf : ∀ row ∈ st.2.map (fun row ↦
        if row.getD k false then xorBits row p else row),
        row.length = r ∧ finOfBits r row ∈ W ∧ ∀ j < k + 1, row.getD j false = false := by
      intro row hrow
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨hl₀, hW₀, hz₀⟩ := hrow_wf r₀ hr₀
      refine ⟨?_, ?_, fun j hj ↦ ?_⟩
      · split_ifs
        · rw [xorBits_length, hl₀, hp_len, min_self]
        · exact hl₀
      · split_ifs
        · rw [finOfBits_xorBits hl₀ hp_len]; exact W.add_mem hW₀ hp_W
        · exact hW₀
      · by_cases hjk : j = k
        · subst hjk
          split_ifs with hbit
          · rw [xorBits_getD hl₀ hp_len hk, hbit, hp_bit]; rfl
          · exact Bool.eq_false_iff.mpr hbit
        · split_ifs with hbit
          · rw [xorBits_getD hl₀ hp_len (by omega), hz₀ j (by omega), hp_zero j (by omega)]; rfl
          · exact hz₀ j (by omega)
    have hstep_span : ∀ w ∈ W, bitsOfFin (w + pivotLinComb r
        ((st.1.map fun pb ↦ (pb.1, if pb.2.getD k false then xorBits pb.2 p else pb.2)) ++
          [(k, p)]) w) ∈
        st.2.map fun row ↦ if row.getD k false then xorBits row p else row := by
      intro w hw
      have hu_mem := hspan w hw
      set u := w + pivotLinComb r st.1 w
      have heq : w + pivotLinComb r
          ((st.1.map fun pb ↦ (pb.1, if pb.2.getD k false then xorBits pb.2 p else pb.2)) ++
            [(k, p)]) w =
          u + u ⟨k, hk⟩ • finOfBits r p := by
        rw [pivotLinComb_append, pivotLinComb_singleton hk,
          pivotLinComb_elim st.1 k hk p hp_len (fun pb hpb ↦ (hpiv_wf pb hpb).2.1)]
        simp only [u, Pi.add_apply, add_smul]
        abel
      rw [heq]
      refine List.mem_map.mpr ⟨bitsOfFin u, hu_mem, ?_⟩
      have hbit_u : (bitsOfFin u).getD k false = decide (u ⟨k, hk⟩ = 1) :=
        bitsOfFin_getD u ⟨k, hk⟩
      rw [hbit_u]
      rcases zmod2_eq_zero_or_one (u ⟨k, hk⟩) with huk | huk
      · simp [huk]
      · simp only [huk, decide_true, ↓reduceIte, one_smul]
        rw [bitsOfFin_add u (finOfBits r p), bitsOfFin_finOfBits hp_len]
    exact ⟨hstep_piv_wf, hstep_nd, hstep_orth, hstep_row_wf, hstep_span⟩

private lemma pivotLinComb_at_pivot {r : ℕ} {pivots : List (ℕ × List Bool)}
    (hlt : ∀ pb ∈ pivots, pb.1 < r)
    (hnd : (pivots.map Prod.fst).Nodup)
    (horth : ∀ pb₁ ∈ pivots, ∀ pb₂ ∈ pivots, pb₁.2.getD pb₂.1 false = decide (pb₁.1 = pb₂.1))
    (x : Fin r → ZMod 2) {pb₀ : ℕ × List Bool} (hpb₀ : pb₀ ∈ pivots)
    (q : Fin r) (hq : pb₀.1 = q.1) :
    pivotLinComb r pivots x q = x q := by
  induction pivots with
  | nil => simp at hpb₀
  | cons pb rest ih =>
    have hpb_lt : pb.1 < r := hlt pb List.mem_cons_self
    have hrest_lt : ∀ u ∈ rest, u.1 < r := fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hrest_orth : ∀ pb₁ ∈ rest, ∀ pb₂ ∈ rest,
        pb₁.2.getD pb₂.1 false = decide (pb₁.1 = pb₂.1) :=
      fun pb₁ h1 pb₂ h2 ↦ horth pb₁ (List.mem_cons_of_mem _ h1) pb₂ (List.mem_cons_of_mem _ h2)
    rw [pivotLinComb_cons]
    simp only [Pi.add_apply, hpb_lt, ↓reduceDIte, Pi.smul_apply, finOfBits_apply, smul_eq_mul]
    rcases List.mem_cons.mp hpb₀ with rfl | hmem
    · have hself : pb₀.2.getD q.1 false = true := by
        rw [← hq, horth pb₀ List.mem_cons_self pb₀ List.mem_cons_self]; simp
      have hfin : (⟨pb₀.1, hpb_lt⟩ : Fin r) = q := Fin.ext hq
      have hrest_zero : pivotLinComb r rest x q = 0 := by
        rw [pivotLinComb_eval_eq_foldl rest x q]
        have hall : ∀ u ∈ rest, u.2.getD q.1 false = false := fun u hu ↦ by
          rw [← hq, horth u (List.mem_cons_of_mem _ hu) pb₀ List.mem_cons_self]
          have hne : u.1 ≠ pb₀.1 := fun heq ↦
            hnd.1 (List.mem_map.mpr ⟨u, hu, heq⟩)
          exact decide_eq_false hne
        have hzero_list : (rest.map fun u ↦
            if u.2.getD q.1 false then (if h : u.1 < r then x ⟨u.1, h⟩ else 0) else 0) =
            List.replicate rest.length 0 := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_replicate]
            have hmem_i : rest[i]'(by simpa using hi1) ∈ rest := List.getElem_mem _
            rw [hall _ hmem_i]; rfl
        rw [hzero_list, List.sum_replicate, smul_zero]
      rw [hrest_zero, add_zero, hself, ite_eq_left rfl, mul_one, hfin]
    · have hne : pb.1 ≠ pb₀.1 := fun heq ↦
        hnd.1 (List.mem_map.mpr ⟨pb₀, hmem, heq.symm⟩)
      have hpb_zero : pb.2.getD q.1 false = false := by
        rw [← hq, horth pb List.mem_cons_self pb₀ (List.mem_cons_of_mem _ hmem)]
        exact decide_eq_false hne
      rw [hpb_zero]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
      exact ih hrest_lt hnd.2 hrest_orth hmem

/-- Complete correctness specification of `rrefBasis r V` on a list `V` representing a linear
subspace `W ≤ (Fin r → ZMod 2)`. -/
theorem rrefBasis_spec {r : ℕ} {V : List (List Bool)}
    {W : Submodule (ZMod 2) (Fin r → ZMod 2)}
    (hV_len : ∀ v ∈ V, v.length = r)
    (hV_mem : ∀ v : Fin r → ZMod 2, v ∈ W ↔ bitsOfFin v ∈ V) :
    let pivots := rrefBasis r V
    (∀ pb ∈ pivots, pb.1 < r ∧ pb.2.length = r ∧ finOfBits r pb.2 ∈ W) ∧
    (pivots.map Prod.fst).Nodup ∧
    (∀ pb₁ ∈ pivots, ∀ pb₂ ∈ pivots, pb₁.2.getD pb₂.1 false = decide (pb₁.1 = pb₂.1)) ∧
    (∀ w ∈ W, w = pivotLinComb r pivots w) ∧
    (∀ x : Fin r → ZMod 2, x ∈ W ↔
      ∀ q : Fin r, (pivots.all fun pb ↦ !decide (pb.1 = q.1)) = true →
        x q = pivotLinComb r pivots x q) := by
  have hfold : ∀ k ≤ r, RrefInv r W k ((List.range k).foldl rrefStep ([], V)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨by simp, by simp, by simp, fun row hrow ↦ ?_, fun w hw ↦ ?_⟩
      · have hl := hV_len row hrow
        refine ⟨hl, ?_, fun j hj ↦ by omega⟩
        rw [hV_mem, bitsOfFin_finOfBits hl]
        exact hrow
      · rw [pivotLinComb_nil, add_zero]
        exact (hV_mem w).mp hw
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact rrefStep_inv (by omega) (ih (by omega))
  have hfinal := hfold r le_rfl
  obtain ⟨hpiv_wf, hpiv_nd, hpiv_orth, hrow_wf, hspan⟩ := hfinal
  dsimp only [rrefBasis]
  set pivots := ((List.range r).foldl rrefStep ([], V)).1
  have hrec : ∀ w ∈ W, w = pivotLinComb r pivots w := by
    intro w hw
    have hrow := hspan w hw
    have hzero := (hrow_wf _ hrow).2.2
    have hadd0 : w + pivotLinComb r pivots w = 0 := by
      funext j
      have hj := hzero j.1 j.2
      rw [bitsOfFin_getD (w + pivotLinComb r pivots w) j, decide_eq_false_iff_not] at hj
      rcases zmod2_eq_zero_or_one ((w + pivotLinComb r pivots w) j) with h0 | h1
      · exact h0
      · exact absurd h1 hj
    funext j
    have hj := congrFun hadd0 j
    simp only [Pi.add_apply, Pi.zero_apply] at hj
    calc w j = w j + (w j + pivotLinComb r pivots w j) := by rw [hj, add_zero]
      _ = pivotLinComb r pivots w j := by rw [← add_assoc, zmod2_add_self, zero_add]
  refine ⟨hpiv_wf, hpiv_nd, hpiv_orth, hrec, fun x ↦ ⟨fun hx q _ ↦ congrFun (hrec x hx) q, ?_⟩⟩
  intro hq
  have hx_eq : x = pivotLinComb r pivots x := by
    funext q
    by_cases hp : ∃ pb ∈ pivots, pb.1 = q.1
    · obtain ⟨pb₀, hpb₀, hpb₀_eq⟩ := hp
      exact (pivotLinComb_at_pivot (fun pb h ↦ (hpiv_wf pb h).1) hpiv_nd hpiv_orth x hpb₀ q
        hpb₀_eq).symm
    · push Not at hp
      apply hq q
      simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact hp
  rw [hx_eq]
  exact pivotLinComb_mem (fun pb h ↦ (hpiv_wf pb h).2.2) x

end RrefCorrectness

/-! ### Part 3: Canonical mod-4 quadratic phase decomposition for `IsClassA` -/

section ClassADecomposition

/-- Convert `ZMod 2` to `Bool` (`1 ↦ true`, `0 ↦ false`). -/
@[expose] def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

private lemma z2ToBool_add (a b : ZMod 2) : z2ToBool (a + b) = (z2ToBool a ^^ z2ToBool b) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma natCast_zmod2_val_zmod4 (z : ZMod 2) :
    ((z.val : ℕ) : ZMod 4) = boolToZMod4 (z2ToBool z) := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide

private lemma two_mul_boolToZMod4_xor_eq (a b : Bool) :
    2 * boolToZMod4 (a ^^ b) = 2 * boolToZMod4 a + 2 * boolToZMod4 b := by
  cases a <;> cases b <;> decide

private lemma boolToZMod4_xor3_step (u s x : Bool) :
    boolToZMod4 (u ^^ (s ^^ x)) - boolToZMod4 u =
      (boolToZMod4 (u ^^ s) - boolToZMod4 u) + (boolToZMod4 (u ^^ x) - boolToZMod4 u) +
        2 * boolToZMod4 (s && x) := by
  cases u <;> cases s <;> cases x <;> decide

private lemma two_mul_boolToZMod4_and_sum {n : ℕ} (d : Fin n → ZMod 2) (x : Bool) :
    2 * boolToZMod4 (z2ToBool (∑ i : Fin n, d i) && x) =
      ∑ i : Fin n, 2 * boolToZMod4 (z2ToBool (d i) && x) := by
  induction n with
  | zero => simp [z2ToBool]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, z2ToBool_add]
    have hdist : ((z2ToBool (∑ i : Fin n, d i.castSucc) ^^ z2ToBool (d (Fin.last n))) && x) =
        ((z2ToBool (∑ i : Fin n, d i.castSucc) && x) ^^ (z2ToBool (d (Fin.last n)) && x)) := by
      cases z2ToBool (∑ i : Fin n, d i.castSucc) <;> cases z2ToBool (d (Fin.last n)) <;>
        cases x <;> rfl
    rw [hdist, two_mul_boolToZMod4_xor_eq, ih (fun i ↦ d i.castSucc)]

private lemma mod4_lift_fin_sum {n : ℕ} (u₀ : Bool) (d : Fin n → ZMod 2) :
    boolToZMod4 (u₀ ^^ z2ToBool (∑ i : Fin n, d i)) - boolToZMod4 u₀ =
      (∑ i : Fin n, (boolToZMod4 (u₀ ^^ z2ToBool (d i)) - boolToZMod4 u₀)) +
        ∑ i : Fin n, ∑ j : Fin n,
          if i.1 < j.1 then 2 * boolToZMod4 (z2ToBool (d i) && z2ToBool (d j)) else 0 := by
  induction n with
  | zero => simp [z2ToBool]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, z2ToBool_add, boolToZMod4_xor3_step]
    rw [ih (fun i ↦ d i.castSucc), two_mul_boolToZMod4_and_sum (fun i ↦ d i.castSucc)]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast_row : ∑ j : Fin (n + 1),
        (if (Fin.last n).1 < j.1 then
          2 * boolToZMod4 (z2ToBool (d (Fin.last n)) && z2ToBool (d j)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ n < j.1 := by omega
      simp [Fin.val_last, hnot]
    rw [hlast_row, add_zero]
    have hsplit : ∑ i : Fin n, ∑ j : Fin (n + 1),
        (if i.castSucc.1 < j.1 then
          2 * boolToZMod4 (z2ToBool (d i.castSucc) && z2ToBool (d j)) else 0) =
        (∑ i : Fin n, ∑ j : Fin n,
          if i.1 < j.1 then
            2 * boolToZMod4 (z2ToBool (d i.castSucc) && z2ToBool (d j.castSucc)) else 0) +
        ∑ i : Fin n, 2 * boolToZMod4 (z2ToBool (d i.castSucc) && z2ToBool (d (Fin.last n))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last, i.2]
    rw [hsplit]
    ring

private lemma complex_I_pow_nat_eq_zmod4 (k : ℕ) :
    Complex.I ^ k = Complex.I ^ ((k : ZMod 4)).val := by
  have h4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hmod : ((k : ZMod 4)).val = k % 4 := ZMod.val_natCast 4 k
  rw [hmod]
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, h4, one_pow, one_mul]

private lemma affineForm_eval_add {r : ℕ} (ℓ : AffineForm r) (x y : Fin r → ZMod 2) :
    ℓ.eval (x + y) = ℓ.eval x + ∑ i : Fin r, ℓ.coeffs i * y i := by
  simp only [AffineForm.eval_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma affineForm_lin_sum {r k : ℕ} (ℓ : AffineForm r) (g : Fin k → (Fin r → ZMod 2)) :
    ∑ i : Fin r, ℓ.coeffs i * (∑ t : Fin k, g t) i =
      ∑ t : Fin k, ∑ i : Fin r, ℓ.coeffs i * g t i := by
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Canonical observable mod-4 quadratic phase decomposition of any `IsClassA` signature**:
for any `f ∈ 𝒜`, base point `α₀ ∈ Function.support f`, and vectors `B : Fin k → (Fin r → ZMod 2)`
with `α₀ + B t ∈ Function.support f` for all `t`, there exist `a : Fin k → ZMod 4` and
`q : Fin k → Fin k → Bool` determined directly by the single-step and pairwise function ratios
such that on every linear combination `w = ∑ t, if c t then B t else 0`, `α₀ + w` lies in the
support of `f` and `f (α₀ + w) = f α₀ * I ^ (∑ t, a t * c_t + 2 ∑_{t < s} q_{t,s} c_t c_s)`. -/
theorem isClassA_quad_decomp {r k : ℕ} {f : (Fin r → ZMod 2) → ℂ} (hf : IsClassA f)
    {α₀ : Fin r → ZMod 2} (hα₀ : α₀ ∈ Function.support f)
    (B : Fin k → (Fin r → ZMod 2)) (hB : ∀ t : Fin k, α₀ + B t ∈ Function.support f) :
    ∃ (a : Fin k → ZMod 4) (q : Fin k → Fin k → Bool),
      (∀ t : Fin k, f (α₀ + B t) / f α₀ = Complex.I ^ (a t).val) ∧
      (∀ t s : Fin k, α₀ + B t + B s ∈ Function.support f ∧
        (f (α₀ + B t + B s) * f α₀) / (f (α₀ + B t) * f (α₀ + B s)) =
          if q t s then (-1 : ℂ) else 1) ∧
      (∀ c : Fin k → Bool,
        let w : Fin r → ZMod 2 := ∑ t : Fin k, if c t then B t else 0
        α₀ + w ∈ Function.support f ∧
        f (α₀ + w) = f α₀ * Complex.I ^
          ((∑ t : Fin k, a t * boolToZMod4 (c t)) +
            ∑ t : Fin k, ∑ s : Fin k,
              if t.1 < s.1 then 2 * boolToZMod4 (q t s && c t && c s) else 0).val) := by
  rw [isClassA_iff] at hf
  rcases hf with rfl | ⟨c₀, hc₀, mA, A, mL, ℓ, hf_eq⟩
  · simp at hα₀
  have hA0 : ∀ j : Fin mA, (A j).eval α₀ = 0 := by
    intro j
    by_contra hne
    have h0 : f α₀ = 0 := by rw [hf_eq α₀, ite_eq_right (fun h ↦ hne (h j))]
    exact hα₀ h0
  have hAB : ∀ (j : Fin mA) (t : Fin k), ∑ i : Fin r, (A j).coeffs i * B t i = 0 := by
    intro j t
    have hAt : (A j).eval (α₀ + B t) = 0 := by
      by_contra hne
      have h0 : f (α₀ + B t) = 0 := by rw [hf_eq _, ite_eq_right (fun h ↦ hne (h j))]
      exact hB t h0
    rw [affineForm_eval_add, hA0 j, zero_add] at hAt
    exact hAt
  have hAw_zero : ∀ (v : Fin r → ZMod 2),
      (∀ j : Fin mA, ∑ i : Fin r, (A j).coeffs i * v i = 0) →
      α₀ + v ∈ Function.support f ∧
      f (α₀ + v) = c₀ * Complex.I ^ (∑ m : Fin mL, (((ℓ m).eval (α₀ + v)).val : ZMod 4)).val := by
    intro v hv
    have hall : ∀ j : Fin mA, (A j).eval (α₀ + v) = 0 := fun j ↦ by
      rw [affineForm_eval_add, hA0 j, hv j, add_zero]
    have hfv : f (α₀ + v) = c₀ * Complex.I ^ (∑ m : Fin mL, ((ℓ m).eval (α₀ + v)).val) := by
      rw [hf_eq _, ite_eq_left hall]
    refine ⟨?_, ?_⟩
    · rw [Function.mem_support, hfv]
      exact mul_ne_zero hc₀ (pow_ne_zero _ Complex.I_ne_zero)
    · rw [hfv, complex_I_pow_nat_eq_zmod4, Nat.cast_sum]
  let u₀ : Fin mL → Bool := fun m ↦ z2ToBool ((ℓ m).eval α₀)
  let δ : Fin mL → Fin k → ZMod 2 := fun m t ↦ ∑ i : Fin r, (ℓ m).coeffs i * B t i
  let a : Fin k → ZMod 4 := fun t ↦
    ∑ m : Fin mL, (boolToZMod4 (u₀ m ^^ z2ToBool (δ m t)) - boolToZMod4 (u₀ m))
  let q : Fin k → Fin k → Bool := fun t s ↦
    z2ToBool (∑ m : Fin mL, if z2ToBool (δ m t) && z2ToBool (δ m s) then (1 : ZMod 2) else 0)
  have h2q : ∀ t s : Fin k,
      ∑ m : Fin mL, 2 * boolToZMod4 (z2ToBool (δ m t) && z2ToBool (δ m s)) =
        2 * boolToZMod4 (q t s) := by
    intro t s
    have hsum := two_mul_boolToZMod4_and_sum
      (fun m : Fin mL ↦ if z2ToBool (δ m t) && z2ToBool (δ m s) then (1 : ZMod 2) else 0) true
    simp only [Bool.and_true] at hsum
    dsimp only [q]
    rw [hsum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    cases z2ToBool (δ m t) && z2ToBool (δ m s) <;> decide
  have hfα₀ : f α₀ = c₀ * Complex.I ^ (∑ m : Fin mL, boolToZMod4 (u₀ m)).val := by
    have h0 := (hAw_zero 0 (by simp)).2
    simp only [add_zero, natCast_zmod2_val_zmod4] at h0
    exact h0
  have hfα₀_ne : f α₀ ≠ 0 := hα₀
  have hmain : ∀ c : Fin k → Bool,
      let w : Fin r → ZMod 2 := ∑ t : Fin k, if c t then B t else 0
      α₀ + w ∈ Function.support f ∧
      f (α₀ + w) = f α₀ * Complex.I ^
        ((∑ t : Fin k, a t * boolToZMod4 (c t)) +
          ∑ t : Fin k, ∑ s : Fin k,
            if t.1 < s.1 then 2 * boolToZMod4 (q t s && c t && c s) else 0).val := by
    intro c w
    have hAw : ∀ j : Fin mA, ∑ i : Fin r, (A j).coeffs i * w i = 0 := fun j ↦ by
      dsimp only [w]
      rw [affineForm_lin_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      cases c t <;> simp [hAB j t]
    obtain ⟨hmem, hfv⟩ := hAw_zero w hAw
    refine ⟨hmem, ?_⟩
    have hexp :
        ∑ m : Fin mL, (((ℓ m).eval (α₀ + w)).val : ZMod 4) =
          (∑ m : Fin mL, boolToZMod4 (u₀ m)) +
            ((∑ t : Fin k, a t * boolToZMod4 (c t)) +
              ∑ t : Fin k, ∑ s : Fin k,
                if t.1 < s.1 then 2 * boolToZMod4 (q t s && c t && c s) else 0) := by
      have hdiff : ∀ m : Fin mL,
          (((ℓ m).eval (α₀ + w)).val : ZMod 4) - boolToZMod4 (u₀ m) =
            (∑ t : Fin k,
              (boolToZMod4 (u₀ m ^^ z2ToBool (δ m t)) - boolToZMod4 (u₀ m)) *
                boolToZMod4 (c t)) +
            ∑ t : Fin k, ∑ s : Fin k,
              if t.1 < s.1 then
                2 * boolToZMod4 (z2ToBool (δ m t) && z2ToBool (δ m s)) *
                  boolToZMod4 (c t && c s)
              else 0 := fun m ↦ by
        rw [natCast_zmod2_val_zmod4, affineForm_eval_add, z2ToBool_add]
        have hlin : ∑ i : Fin r, (ℓ m).coeffs i * w i =
            ∑ t : Fin k, if c t then δ m t else 0 := by
          dsimp only [w, δ]
          rw [affineForm_lin_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          cases c t <;> simp
        rw [hlin, mod4_lift_fin_sum (u₀ m)]
        congr 1
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          cases c t <;> simp [z2ToBool]
        · refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hlt : t.1 < s.1
          · rw [ite_eq_left hlt, ite_eq_left hlt]
            cases c t <;> cases c s <;> simp [z2ToBool]
          · rw [ite_eq_right hlt, ite_eq_right hlt]
      have hsum_diff :
          (∑ m : Fin mL, (((ℓ m).eval (α₀ + w)).val : ZMod 4)) -
            (∑ m : Fin mL, boolToZMod4 (u₀ m)) =
          (∑ t : Fin k, a t * boolToZMod4 (c t)) +
            ∑ t : Fin k, ∑ s : Fin k,
              if t.1 < s.1 then 2 * boolToZMod4 (q t s && c t && c s) else 0 := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [hdiff]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [a]; rw [Finset.sum_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs
          · rw [← Finset.sum_mul, h2q t s]
            cases q t s <;> cases c t <;> cases c s <;> decide
          · simp
      exact eq_add_of_sub_eq' hsum_diff
    rw [hfv, hexp, complex_I_pow_zmod4_add, ← mul_assoc, ← hfα₀]
  refine ⟨a, q, ?_, ?_, hmain⟩
  · intro t
    have ht := (hmain (fun i ↦ decide (i = t))).2
    have hw_eq : (∑ i : Fin k, if decide (i = t) then B i else 0) = B t := by
      simp
    have hlin_eq : (∑ i : Fin k, a i * boolToZMod4 (decide (i = t))) = a t := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hquad_eq : (∑ i : Fin k, ∑ j : Fin k,
        if i.1 < j.1 then 2 * boolToZMod4 (q i j && decide (i = t) && decide (j = t)) else 0) =
        0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hlt
      · by_cases hi : i = t
        · subst hi
          have hj : j ≠ i := fun h ↦ by subst h; omega
          simp [hj]
        · simp [hi]
      · rfl
    rw [hw_eq, hlin_eq, hquad_eq, add_zero] at ht
    rw [ht, mul_div_cancel_left₀ _ hfα₀_ne]
  · intro t s
    have hAts : ∀ j : Fin mA, ∑ i : Fin r, (A j).coeffs i * (B t + B s) i = 0 := fun j ↦ by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hAB j t, hAB j s, add_zero]
    obtain ⟨hmem_ts, hfts⟩ := hAw_zero (B t + B s) hAts
    have hmem_ts' : α₀ + B t + B s ∈ Function.support f := by simpa [add_assoc] using hmem_ts
    refine ⟨hmem_ts', ?_⟩
    have hft := (hAw_zero (B t) (fun j ↦ hAB j t)).2
    have hfs := (hAw_zero (B s) (fun j ↦ hAB j s)).2
    have hft_ne : f (α₀ + B t) ≠ 0 := hB t
    have hfs_ne : f (α₀ + B s) ≠ 0 := hB s
    have hexp_ts :
        (∑ m : Fin mL, (((ℓ m).eval (α₀ + (B t + B s))).val : ZMod 4)) +
          (∑ m : Fin mL, boolToZMod4 (u₀ m)) =
        (∑ m : Fin mL, (((ℓ m).eval (α₀ + B t)).val : ZMod 4)) +
          (∑ m : Fin mL, (((ℓ m).eval (α₀ + B s)).val : ZMod 4)) +
          2 * boolToZMod4 (q t s) := by
      rw [← h2q t s, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hlin_ts : ∑ i : Fin r, (ℓ m).coeffs i * (B t + B s) i = δ m t + δ m s := by
        simp only [δ, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      simp only [natCast_zmod2_val_zmod4, affineForm_eval_add, hlin_ts, z2ToBool_add]
      change boolToZMod4 (u₀ m ^^ (z2ToBool (δ m t) ^^ z2ToBool (δ m s))) + boolToZMod4 (u₀ m) =
        boolToZMod4 (u₀ m ^^ z2ToBool (δ m t)) + boolToZMod4 (u₀ m ^^ z2ToBool (δ m s)) +
          2 * boolToZMod4 (z2ToBool (δ m t) && z2ToBool (δ m s))
      cases u₀ m <;> cases z2ToBool (δ m t) <;> cases z2ToBool (δ m s) <;> decide
    have hnum_eq :
        f (α₀ + B t + B s) * f α₀ =
          (f (α₀ + B t) * f (α₀ + B s)) * Complex.I ^ (2 * boolToZMod4 (q t s)).val := by
      rw [add_assoc, hfts, hfα₀, hft, hfs]
      calc (c₀ * Complex.I ^ (∑ m : Fin mL, (((ℓ m).eval (α₀ + (B t + B s))).val : ZMod 4)).val) *
            (c₀ * Complex.I ^ (∑ m : Fin mL, boolToZMod4 (u₀ m)).val)
          = c₀ * c₀ * (Complex.I ^
              (∑ m : Fin mL, (((ℓ m).eval (α₀ + (B t + B s))).val : ZMod 4)).val *
              Complex.I ^ (∑ m : Fin mL, boolToZMod4 (u₀ m)).val) := by ring
        _ = c₀ * c₀ * Complex.I ^
              ((∑ m : Fin mL, (((ℓ m).eval (α₀ + (B t + B s))).val : ZMod 4)) +
                (∑ m : Fin mL, boolToZMod4 (u₀ m))).val := by rw [← complex_I_pow_zmod4_add]
        _ = c₀ * c₀ * Complex.I ^
              (((∑ m : Fin mL, (((ℓ m).eval (α₀ + B t)).val : ZMod 4)) +
                (∑ m : Fin mL, (((ℓ m).eval (α₀ + B s)).val : ZMod 4))) +
                2 * boolToZMod4 (q t s)).val := by rw [hexp_ts]
        _ = c₀ * c₀ *
              ((Complex.I ^ (∑ m : Fin mL, (((ℓ m).eval (α₀ + B t)).val : ZMod 4)).val *
                Complex.I ^ (∑ m : Fin mL, (((ℓ m).eval (α₀ + B s)).val : ZMod 4)).val) *
                Complex.I ^ (2 * boolToZMod4 (q t s)).val) := by
              rw [complex_I_pow_zmod4_add, complex_I_pow_zmod4_add]
        _ = ((c₀ * Complex.I ^ (∑ m : Fin mL, (((ℓ m).eval (α₀ + B t)).val : ZMod 4)).val) *
              (c₀ * Complex.I ^ (∑ m : Fin mL, (((ℓ m).eval (α₀ + B s)).val : ZMod 4)).val)) *
              Complex.I ^ (2 * boolToZMod4 (q t s)).val := by ring
    rw [hnum_eq, mul_div_cancel_left₀ _ (mul_ne_zero hft_ne hfs_ne)]
    cases q t s
    · simp
    · simp [show (2 : ZMod 4).val = 2 by decide, Complex.I_sq]

end ClassADecomposition

/-! ### Part 4: Polynomial-time computability of `xorBits`, `rrefBasis`, and phase decoders -/

section PolyTimeClassABasis

/-- Bitwise XOR of two bit lists runs in polynomial time. -/
theorem computableInPolyTime_xorBits :
    ComputableInPolyTime (fun p : List Bool × List Bool ↦ xorBits p.1 p.2)
      (encPair encBits encBits) encBits := by
  have ha := fst encBits encBits
  have hb := snd encBits encBits
  have hla : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.1.length)
      (encPair encBits encBits) encUnary := (encoding_length encBits).comp ha
  have hlb : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.2.length)
      (encPair encBits encBits) encUnary := (encoding_length encBits).comp hb
  have hmin : ComputableInPolyTime (fun p : List Bool × List Bool ↦ min p.1.length p.2.length)
      (encPair encBits encBits) encUnary :=
    ((unary_le.comp (hla.prod hlb)).ite' hla hlb).of_enc_eq fun p ↦ congrArg encUnary (by
      by_cases h : p.1.length ≤ p.2.length
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)])
  have hmap : ComputableInPolyTime (fun p : List Bool × List Bool ↦
      (List.range (min p.1.length p.2.length)).map fun i ↦ p.1.getD i false ^^ p.2.getD i false)
      (encPair encBits encBits) encBits := by
    apply mapToBitsWithInput (range.comp hmin)
    have hp := fst (encPair encBits encBits) encUnary
    have hi := snd (encPair encBits encBits) encUnary
    have hbx : ComputableInPolyTime (fun q : Bool × Bool ↦ q.1 ^^ q.2)
        (encPair encBool encBool) encBool := by fun_prop
    exact hbx.comp
      ((bitsGetDWithInput (ha.comp hp) hi false).prod (bitsGetDWithInput (hb.comp hp) hi false))
  refine hmap.of_enc_eq fun p ↦ congrArg encBits ?_
  apply List.ext_getElem
  · simp [xorBits_length]
  · intro i hi1 hi2
    have hmin_lt : i < min p.1.length p.2.length := by
      rw [xorBits_length] at hi1; exact hi1
    simp only [xorBits, List.getElem_map, List.getElem_range, List.getElem_zipWith]
    rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)]

private lemma computableInPolyTime_rrefPivotsMap :
    ComputableInPolyTime (fun q : (RrefState × ℕ) × List Bool ↦
      q.1.1.1.map fun pb ↦
        (pb.1, if pb.2.getD q.1.2 false then xorBits pb.2 q.2 else pb.2))
      (encPair (encPair encRrefState encUnary) encBits)
      (encList (encPair encUnary encBits)) := by
  let encIn := encPair encRrefState encUnary
  have hq := fst encIn encBits
  have hp := snd encIn encBits
  have hpivs := (fst encRrefState encUnary).fst'.comp hq
  have hj := (snd encRrefState encUnary).comp hq
  apply mapWithInput hpivs
  have hq' := fst (encPair encIn encBits) (encPair encUnary encBits)
  have hpb := snd (encPair encIn encBits) (encPair encUnary encBits)
  have hbit := bitsGetDWithInput hpb.snd' (hj.comp hq') false
  have hxor := computableInPolyTime_xorBits.comp (hpb.snd'.prod (hp.comp hq'))
  exact hpb.fst'.prod (hbit.ite' hxor hpb.snd')

private lemma computableInPolyTime_rrefPivotsSing :
    ComputableInPolyTime (fun q : (RrefState × ℕ) × List Bool ↦ [(q.1.2, q.2)])
      (encPair (encPair encRrefState encUnary) encBits)
      (encList (encPair encUnary encBits)) := by
  let encIn := encPair encRrefState encUnary
  have hj := (snd encRrefState encUnary).comp (fst encIn encBits)
  have hp := snd encIn encBits
  exact ((ComputableInPolyTime.cons (encPair encUnary encBits)).comp
    ((hj.prod hp).prod (const (encOut := encList (encPair encUnary encBits)) []))).of_enc_eq
    fun _ ↦ rfl

private lemma computableInPolyTime_rrefPivots :
    ComputableInPolyTime (fun q : (RrefState × ℕ) × List Bool ↦
      (q.1.1.1.map fun pb ↦
        (pb.1, if pb.2.getD q.1.2 false then xorBits pb.2 q.2 else pb.2)) ++ [(q.1.2, q.2)])
      (encPair (encPair encRrefState encUnary) encBits)
      (encList (encPair encUnary encBits)) :=
  ((listAppend (encPair encUnary encBits)).comp
    (computableInPolyTime_rrefPivotsMap.prod computableInPolyTime_rrefPivotsSing)).of_enc_eq
    fun _ ↦ rfl

private lemma computableInPolyTime_rrefRows :
    ComputableInPolyTime (fun q : (RrefState × ℕ) × List Bool ↦
      q.1.1.2.map fun row ↦ if row.getD q.1.2 false then xorBits row q.2 else row)
      (encPair (encPair encRrefState encUnary) encBits) (encList encBits) := by
  let encIn := encPair encRrefState encUnary
  have hq := fst encIn encBits
  have hp := snd encIn encBits
  have hrows := (fst encRrefState encUnary).snd'.comp hq
  have hj := (snd encRrefState encUnary).comp hq
  apply mapWithInput hrows
  have hq' := fst (encPair encIn encBits) encBits
  have hrow := snd (encPair encIn encBits) encBits
  have hbit := bitsGetDWithInput hrow (hj.comp hq') false
  have hxor := computableInPolyTime_xorBits.comp (hrow.prod (hp.comp hq'))
  exact hbit.ite' hxor hrow

private lemma computableInPolyTime_rrefStep :
    ComputableInPolyTime (fun p : RrefState × ℕ ↦ rrefStep p.1 p.2)
      (encPair encRrefState encUnary) encRrefState := by
  let encIn := encPair encRrefState encUnary
  have hst := fst encRrefState encUnary
  have hj := snd encRrefState encUnary
  have hrows := hst.snd'
  have hfind : ComputableInPolyTime (fun p : RrefState × ℕ ↦
      p.1.2.find? fun row ↦ row.getD p.2 false) encIn (encOption encBits) := by
    apply findWithInput hrows
    exact bitsGetDWithInput (snd encIn encBits) (hj.comp (fst encIn encBits)) false
  have hbody := (computableInPolyTime_rrefPivots.prod computableInPolyTime_rrefRows).of_enc_eq
    fun _ ↦ rfl
  refine (optionElimWithInput hfind hst (body := fun p piv ↦
    (((p.1.1.map fun pb ↦
        (pb.1, if pb.2.getD p.2 false then xorBits pb.2 piv else pb.2)) ++ [(p.2, piv)]),
     (p.1.2.map fun row ↦ if row.getD p.2 false then xorBits row piv else row)))
    hbody).of_enc_eq fun p ↦ ?_
  exact congrArg encRrefState (by unfold rrefStep; cases h : List.find? _ _ <;> rfl)

private lemma length_encList_le_of_bound {α : Type*} (enc : α ↪ List Bool) {l : List α} {B : ℕ}
    (h : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [length_encList, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a List.mem_cons_self
    have hrest := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    rw [length_encList] at hrest
    omega

/-- `𝔽₂` RREF basis extraction `rrefBasis` runs in polynomial time. -/
theorem computableInPolyTime_rrefBasis :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ rrefBasis p.1 p.2)
      (encPair encUnary (encList encBits)) (encList (encPair encUnary encBits)) := by
  let encIn := encPair encUnary (encList encBits)
  have hr := fst encUnary (encList encBits)
  have hV := snd encUnary (encList encBits)
  have hlen := encoding_length encIn
  have hL_bounds : ∀ p : ℕ × List (List Bool),
      let L := (encIn p).length
      p.1 ≤ L ∧ p.2.length ≤ L ∧ ∀ row ∈ p.2, row.length ≤ L := fun p ↦ by
    have hL : (encIn p).length = 2 * p.1 + 1 + (encList encBits p.2).length := by
      simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]
    have hlenV : p.2.length ≤ (encList encBits p.2).length := by
      rw [length_encList]
      have h1 : ∀ l : List (List Bool), l.length ≤ (l.map fun x ↦ 2 * (encBits x).length + 1).sum :=
        fun l ↦ by
          induction l with
          | nil => simp
          | cons a as ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      exact h1 p.2
    refine ⟨by omega, by omega, fun row hrow ↦ ?_⟩
    rw [length_encList] at hL
    have hm : 2 * (encBits row).length + 1 ∈
        p.2.map fun x ↦ 2 * (encBits x).length + 1 := List.mem_map.mpr ⟨row, hrow, rfl⟩
    have hle := List.le_sum_of_mem hm
    change 2 * row.length + 1 ≤ _ at hle
    omega
  have hsize : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦
      let L := (encIn p).length
      2 * (L * (6 * L + 3)) + 1 + L * (2 * L + 1)) encIn encUnary := by
    have h6L3 := unary_add' (unary_mul' (const 6) hlen) (const 3)
    have h2L1 := unary_add' (unary_mul' (const 2) hlen) (const 1)
    exact unary_add'
      (unary_add' (unary_mul' (const 2) (unary_mul' hlen h6L3)) (const 1))
      (unary_mul' hlen h2L1)
  have hinit : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ (([], p.2) : RrefState))
      encIn encRrefState :=
    (const (encOut := encList (encPair encUnary encBits)) []).prod hV
  have hfold := (foldlWith_spec
    (par := fun _ : ℕ × List (List Bool) ↦ false)
    (list := fun p : ℕ × List (List Bool) ↦ List.range p.1)
    (init := fun p : ℕ × List (List Bool) ↦ (([], p.2) : RrefState))
    (step := fun (_ : Bool) (st : RrefState) (j : ℕ) ↦ rrefStep st j)
    (const (encOut := encBool) false) (range.comp hr) hinit
    (computableInPolyTime_rrefStep.comp (((fst _ _).snd').prod (snd _ _)))
    (fun p consumed st ↦
      let L := (encIn p).length
      st.1.length ≤ consumed.length ∧
      (∀ pb ∈ st.1, pb.1 ≤ L ∧ pb.2.length ≤ L) ∧
      st.2.length ≤ L ∧ ∀ row ∈ st.2, row.length ≤ L)
    (fun p ↦ by
      obtain ⟨-, hVl, hVr⟩ := hL_bounds p
      exact ⟨by simp, by simp, hVl, hVr⟩)
    (fun p consumed st j hpref hinv ↦ by
      obtain ⟨hpl, hpw, hrl, hrw⟩ := hinv
      have hj_mem : j ∈ List.range p.1 := hpref.subset (by simp)
      have hj_le : j ≤ (encIn p).length :=
        (List.mem_range.mp hj_mem).le.trans (hL_bounds p).1
      unfold rrefStep
      cases hf : st.2.find? fun row ↦ row.getD j false with
      | none =>
        exact ⟨hpl.trans (by simp), hpw, hrl, hrw⟩
      | some piv =>
        have hpiv_len : piv.length ≤ (encIn p).length := hrw piv (List.mem_of_find?_eq_some hf)
        refine ⟨by simp; omega, fun pb hpb ↦ ?_, by simpa using hrl, fun row hrow ↦ ?_⟩
        · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpb
          rcases hpb with ⟨u, hu, rfl⟩ | rfl
          · refine ⟨(hpw u hu).1, ?_⟩
            split_ifs
            · rw [xorBits_length]; exact (min_le_left _ _).trans (hpw u hu).2
            · exact (hpw u hu).2
          · exact ⟨hj_le, hpiv_len⟩
        · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hrow
          split_ifs
          · rw [xorBits_length]; exact (min_le_left _ _).trans (hrw r₀ hr₀)
          · exact hrw r₀ hr₀)
    (size := fun p ↦
      let L := (encIn p).length
      2 * (L * (6 * L + 3)) + 1 + L * (2 * L + 1))
    hsize.polyBounded
    (fun p consumed st hpref hinv ↦ by
      obtain ⟨hpl, hpw, hrl, hrw⟩ := hinv
      set L := (encIn p).length
      have hcons_le : consumed.length ≤ L := by
        have h1 : consumed.length ≤ (List.range p.1).length := hpref.length_le
        rw [List.length_range] at h1
        exact h1.trans (hL_bounds p).1
      have hst1_len : st.1.length ≤ L := hpl.trans hcons_le
      have h1 : (encList (encPair encUnary encBits) st.1).length ≤ L * (6 * L + 3) := by
        have h := length_encList_le_of_bound (encPair encUnary encBits) (l := st.1) (B := 3 * L + 1)
          (fun pb hpb ↦ by
            have := hpw pb hpb
            simp only [length_encPair, encUnary_apply, List.length_replicate]
            change 2 * pb.1 + 1 + pb.2.length ≤ 3 * L + 1
            omega)
        exact h.trans (by nlinarith)
      have h2 : (encList encBits st.2).length ≤ L * (2 * L + 1) := by
        have h := length_encList_le_of_bound encBits (l := st.2) (B := L) (fun r hr ↦ hrw r hr)
        exact h.trans (Nat.mul_le_mul_right _ hrl)
      simp only [encRrefState, length_encPair]
      omega)).1
  exact ((fst _ _).comp hfold).of_enc_eq fun p ↦
    congrArg (encList (encPair encUnary encBits)) (by unfold rrefBasis; rfl)

/-- `gaussRatToZ4` runs in polynomial time. -/
theorem computableInPolyTime_gaussRatToZ4 :
    ComputableInPolyTime gaussRatToZ4 encGaussRat encZ4 := by
  have hr := fst encRat encRat
  have hi := snd encRat encRat
  have h1 := bool_and' (rat_eq' hr (const 1)) (rat_eq' hi (const 0))
  have h2 := bool_and' (rat_eq' hr (const 0)) (rat_eq' hi (const 1))
  have h3 := bool_and' (rat_eq' hr (const (-1))) (rat_eq' hi (const 0))
  have h := h1.ite' (const (encOut := encZ4) (false, false))
    (h2.ite' (const (encOut := encZ4) (true, false))
      (h3.ite' (const (encOut := encZ4) (false, true))
        (const (encOut := encZ4) (true, true))))
  exact h.of_enc_eq fun q ↦ congrArg encZ4 (by
    unfold gaussRatToZ4
    by_cases h1 : q.1 = 1 <;> by_cases h2 : q.2 = 0 <;> by_cases h3 : q.1 = 0 <;>
      by_cases h4 : q.2 = 1 <;> by_cases h5 : q.1 = -1 <;>
      simp [h1, h2, h3, h4, h5])

/-- `isNegOneGaussRat` runs in polynomial time. -/
theorem computableInPolyTime_isNegOneGaussRat :
    ComputableInPolyTime isNegOneGaussRat encGaussRat encBool := by
  have hr := fst encRat encRat
  have hi := snd encRat encRat
  exact (bool_and' (rat_eq' hr (const (-1))) (rat_eq' hi (const 0))).of_enc_eq fun q ↦
    congrArg encBool (by
      unfold isNegOneGaussRat
      by_cases h1 : q.1 = -1 <;> by_cases h2 : q.2 = 0 <;> simp [h1, h2])

end PolyTimeClassABasis

end Papers.arxiv_2607_27961
