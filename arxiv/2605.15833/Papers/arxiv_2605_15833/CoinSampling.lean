module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Probabilistic
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2605_15833.GraphEncoding

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Modular Horner Coin Sampling and Las Vegas `Turing.FinTM2` Trial Lifting

Polynomial-time modular Horner bit sampling, product-tuple near-uniform sampling bounds, the fair
countable coin-stream probability space, and Las Vegas trial-repetition lifting from polynomial-time
`Turing.FinTM2` trial machines to zero-error expected-polynomial-time `Computability.ProbAlg`
algorithms for Ivan Lahtin and Viktor Zamaraev, *"Exploration of $k$-edge-deficient temporal graphs
in linear time"* (`arXiv:2605.15833v1`), proved under standard Lean axioms.

## Main declarations

* `hornerNat`, `hornerMod`, `hornerMod_eq_mod`, `hornerMod_lt`, `computableInPolyTime_hornerMod_of`,
  `hornerEquiv`, `card_filter_hornerMod_eq_ge`, `sampleTupleCoords`,
  `computableInPolyTime_sampleTupleCoords_of`, `two_mul_le_two_pow_add`, and
  `card_sampleTupleCoords_mem_ge_one_twentyFourth`.
* `CoinTape`, `CoinStream`, `coinBitMeasure`, `coinTapeMeasure`, `coinStreamMeasure`,
  `extractCoinBits`, `measurableSet_extractCoinBits`, `coinTapeMeasure_extractCoinBits`,
  `lasVegasOfPolyTimeTrial`, `lasVegasOfPolyTimeTrial_correct`, and
  `exists_lasVegasOfPolyTimeTrial`.

## Source correspondence

* `main.tex`, Section 1.1 and Section 3.1
  (`\label{subsec:efficient-given-tree}`, lines 160–173 and 552–594):
  `\label{lem:known-span-exploration}`, and
  `\label{cor:k-deficient-always-connected}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2605_15833

open Computability Turing MeasureTheory
open scoped ENNReal

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

/-! ### Section 1: Polynomial-Time Modular Horner Bit Sampling -/

/-- Unbounded binary Horner value of a Boolean bit list (most-significant bit first). -/
def hornerNat (bits : List Bool) : ℕ := bits.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0
/-- Definitional unfolding of `hornerNat`. -/
theorem hornerNat_def (bits : List Bool) :
    hornerNat bits = bits.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0 := by rfl
/-- `hornerNat` of the empty bit list is `0`. -/
@[simp] theorem hornerNat_nil : hornerNat [] = 0 := by rfl
/-- Appending a single bit shifts `hornerNat` by `2` and adds the bit. -/
@[simp] theorem hornerNat_append_singleton (bits : List Bool) (b : Bool) :
    hornerNat (bits ++ [b]) = 2 * hornerNat bits + if b then 1 else 0 := by simp [hornerNat]
/-- Modular binary Horner evaluation modulo `s` (returning `0` when `s = 0`). -/
def hornerMod (bits : List Bool) (s : ℕ) : ℕ :=
  if s = 0 then 0 else bits.foldl (fun acc b ↦ (2 * acc + if b then 1 else 0) % s) 0
/-- Definitional unfolding of `hornerMod`. -/
theorem hornerMod_def (bits : List Bool) (s : ℕ) : hornerMod bits s =
    if s = 0 then 0 else bits.foldl (fun acc b ↦ (2 * acc + if b then 1 else 0) % s) 0 := by rfl
/-- `hornerMod` modulo `0` is `0`. -/
@[simp] theorem hornerMod_zero (bits : List Bool) : hornerMod bits 0 = 0 := by rfl
/-- `hornerMod` on the empty bit list is `0`. -/
@[simp] theorem hornerMod_nil (s : ℕ) : hornerMod [] s = 0 := by simp [hornerMod]
/-- Appending a bit updates `hornerMod` by a single modular Horner step when `0 < s`. -/
theorem hornerMod_append_singleton {bits : List Bool} {s : ℕ} (hs : 0 < s) (b : Bool) :
    hornerMod (bits ++ [b]) s = (2 * hornerMod bits s + if b then 1 else 0) % s := by
  simp [hornerMod, Nat.ne_of_gt hs]
private lemma foldl_horner_mod (bits : List Bool) (s acc : ℕ) :
    bits.foldl (fun a b ↦ (2 * a + if b then 1 else 0) % s) (acc % s) =
      (bits.foldl (fun a b ↦ 2 * a + if b then 1 else 0) acc) % s := by
  induction bits generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    have hstep : (2 * (acc % s) + if b then 1 else 0) % s = (2 * acc + if b then 1 else 0) % s := by
      conv_lhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hstep, ih (2 * acc + if b then 1 else 0)]
/-- For `0 < s`, modular Horner evaluation agrees with `hornerNat bits % s`. -/
theorem hornerMod_eq_mod {bits : List Bool} {s : ℕ} (hs : 0 < s) :
    hornerMod bits s = hornerNat bits % s := by
  rw [hornerMod_def, ite_eq_right_iff.mpr fun h ↦ (Nat.ne_of_gt hs h).elim, hornerNat_def]
  simpa using foldl_horner_mod bits s 0
/-- For `0 < s`, `hornerMod bits s` is strictly less than `s`. -/
theorem hornerMod_lt {bits : List Bool} {s : ℕ} (hs : 0 < s) : hornerMod bits s < s := by
  rw [hornerMod_eq_mod hs]; exact Nat.mod_lt _ hs
/-- For every modulus `s : ℕ`, `hornerMod bits s ≤ s`. -/
theorem hornerMod_le (bits : List Bool) (s : ℕ) : hornerMod bits s ≤ s := by
  by_cases hs : s = 0 <;> [ (subst hs; simp); exact (hornerMod_lt (Nat.pos_of_ne_zero hs)).le ]
private lemma natArrayRead_natCellEncode_zero (W v : ℕ) :
    natArrayRead (natCellEncode W v) W 0 = min v W := by
  have hcongr : ∀ k ∈ List.range W,
      (natCellEncode W v).getD (0 * W + k) false = decide (k < v) := fun k hk ↦ by
    simp only [List.mem_range] at hk
    rw [Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem _ _ (by simp [hk])]
    simp [natCellEncode_def]
  have hcount : ∀ m : ℕ, ((List.range m).filter (fun k ↦ decide (k < v))).length = min v m := by
    intro m; induction m with | zero => simp | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases h : m < v <;> [ (simp [h]; omega); (simp [h]; omega) ]
  rw [natArrayRead_def, List.filter_congr hcongr, hcount]
/-- Parameterized polynomial-time combinator for `hornerMod` in unary width `fs x`. -/
theorem computableInPolyTime_hornerMod_of {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fbits : α → List Bool} {fs : α → ℕ}
    (hbits : ComputableInPolyTime ea (id : List Bool → List Bool) fbits)
    (hs : ComputableInPolyTime ea unaryUnit fs) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ hornerMod (fbits x) (fs x)) := by
  let bound : α → ℕ := fun x ↦ (fbits x).length
  let init : α → List Bool := fun x ↦ natCellEncode (fs x) 0
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦
    natCellEncode (fs p.1.1) ((2 * natArrayRead p.2 (fs p.1.1) 0 +
      if (fbits p.1.1).getD p.1.2 false then 1 else 0) % fs p.1.1)
  have hbound : ComputableInPolyTime ea unaryUnit bound :=
    hbits.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init :=
    computableInPolyTime_natCellEncode_of hs (computableInPolyTime_const ea unaryUnit 0)
  have hs_p : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)) unaryUnit
      (fun p ↦ fs p.1.1) := (pfst.comp pfst).comp hs
  have hacc := computableInPolyTime_natArrayRead_of psnd hs_p
    (computableInPolyTime_const _ unaryUnit 0)
  have hbit : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)) encodeBool
      (fun p ↦ (fbits p.1.1).getD p.1.2 false) :=
    (((pfst.comp pfst).comp hbits).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hnext := (((((computableInPolyTime_const _ unaryUnit 2).prodMk hacc).comp
    computableInPolyTime_mul_unary).prodMk (ComputableInPolyTime.ite hbit
      (computableInPolyTime_const _ unaryUnit 1) (computableInPolyTime_const _ unaryUnit 0))).comp
    computableInPolyTime_add_unary |>.prodMk hs_p).comp computableInPolyTime_mod_unary
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := computableInPolyTime_natCellEncode_of hs_p hnext
  have hlen_inv : ∀ x j, (iterUnary step init x j).length = fs x := fun x j ↦ by
    induction j with | zero => simp [init] | succ j _ => rw [iterUnary_succ]; simp [step]
  rcases hs.exists_output_length_poly with ⟨S, hS⟩
  have hiter := hbound.iterate_unary hinit hstep S fun x j _ ↦ by
    rw [hlen_inv x j]; simpa [length_unaryUnit] using hS x
  have hval_inv : ∀ x j, j ≤ (fbits x).length →
      iterUnary step init x j = natCellEncode (fs x) (hornerMod ((fbits x).take j) (fs x)) := by
    intro x j hj; induction j with
    | zero => simp [init]
    | succ j ih =>
      have hjlt : j < (fbits x).length := Nat.lt_of_succ_le hj
      rw [iterUnary_succ, ih hjlt.le]
      by_cases hs0 : fs x = 0
      · simp [step, hs0, natCellEncode_def]
      · have htake : (fbits x).take (j + 1) = (fbits x).take j ++ [(fbits x)[j]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hjlt]; rfl
        dsimp only [step]
        rw [natArrayRead_natCellEncode_zero, min_eq_left (hornerMod_le _ _),
          List.getD_eq_getElem _ false hjlt, htake,
          hornerMod_append_singleton (Nat.pos_of_ne_zero hs0)]
  refine (computableInPolyTime_natArrayRead_of hiter hs
    (computableInPolyTime_const ea unaryUnit 0)).of_eq fun x ↦ ?_
  rw [hval_inv x (fbits x).length le_rfl, List.take_length, natArrayRead_natCellEncode_zero,
    min_eq_left (hornerMod_le _ _)]
/-- Tuple polynomial-time computability of `hornerMod`. -/
theorem computableInPolyTime_hornerMod :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ hornerMod p.1 p.2) := by exact computableInPolyTime_hornerMod_of pfst psnd

/-! ### Section 2: Binary Bijection and Product-Tuple Sampling Lower Bound -/

private lemma foldl_horner_lt (bits : List Bool) (acc : ℕ) :
    bits.foldl (fun a b ↦ 2 * a + if b then 1 else 0) acc < 2 ^ bits.length * (acc + 1) := by
  induction bits generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih (2 * acc + if b then 1 else 0)).trans_le ?_
    have hbit : (2 * acc + if b then 1 else 0) + 1 ≤ 2 * (acc + 1) := by
      cases b <;> [ simp; (simp; omega) ]
    exact (Nat.mul_le_mul_left _ hbit).trans_eq (by rw [Nat.pow_succ]; ring)
/-- Every bit list `bits` satisfies `hornerNat bits < 2 ^ bits.length`. -/
theorem hornerNat_lt_two_pow (bits : List Bool) : hornerNat bits < 2 ^ bits.length := by
  simpa [hornerNat_def] using foldl_horner_lt bits 0
private lemma hornerNat_ofFn_succ {B : ℕ} (f : Fin (B + 1) → Bool) :
    hornerNat (List.ofFn f) =
      2 * hornerNat (List.ofFn (Fin.init f)) + if f (Fin.last B) then 1 else 0 := by
  have hofFn : List.ofFn f = List.ofFn (Fin.init f) ++ [f (Fin.last B)] := by
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    simp only [List.length_ofFn] at hi₁
    by_cases hiB : i < B
    · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hiB]), List.getElem_ofFn]; rfl
    · have hieq : i = B := by omega
      subst hieq; rw [List.getElem_ofFn, List.getElem_append_right (by simp)]; simp [Fin.last]
  rw [hofFn, hornerNat_append_singleton]
private lemma hornerFin_bijective (B : ℕ) :
    Function.Bijective (fun f : Fin B → Bool ↦
      (⟨hornerNat (List.ofFn f), by
        simpa using hornerNat_lt_two_pow (List.ofFn f)⟩ : Fin (2 ^ B))) := by
  induction B with
  | zero =>
    refine ⟨fun f₁ f₂ _ ↦ Subsingleton.elim f₁ f₂, fun y ↦ ⟨Fin.elim0, ?_⟩⟩
    ext; set m : ℕ := y.1; have hy : m < 2 ^ 0 := y.2; simp at hy; omega
  | succ B ih =>
    refine ⟨fun f₁ f₂ h ↦ ?_, fun y ↦ ?_⟩
    · have hval : hornerNat (List.ofFn f₁) = hornerNat (List.ofFn f₂) := congrArg Fin.val h
      rw [hornerNat_ofFn_succ, hornerNat_ofFn_succ] at hval
      have hlast : f₁ (Fin.last B) = f₂ (Fin.last B) := by
        cases h₁ : f₁ (Fin.last B) <;> cases h₂ : f₂ (Fin.last B) <;> simp_all <;> omega
      have hinit_val : hornerNat (List.ofFn (Fin.init f₁)) =
          hornerNat (List.ofFn (Fin.init f₂)) := by rw [hlast] at hval; omega
      have hinit : Fin.init f₁ = Fin.init f₂ := ih.1 (Fin.ext hinit_val)
      funext i; exact Fin.lastCases hlast (fun j ↦ congrFun hinit j) i
    · set m : ℕ := y.1
      have hdiv : m / 2 < 2 ^ B := by
        have hy : m < 2 ^ (B + 1) := y.2; rw [Nat.pow_succ] at hy; omega
      obtain ⟨g, hg⟩ := ih.2 ⟨m / 2, hdiv⟩
      have hgval : hornerNat (List.ofFn g) = m / 2 := congrArg Fin.val hg
      refine ⟨Fin.snoc (α := fun _ ↦ Bool) g (decide (m % 2 = 1)), Fin.ext ?_⟩
      dsimp only
      rw [hornerNat_ofFn_succ, Fin.init_snoc (α := fun _ ↦ Bool) (decide (m % 2 = 1)) g,
        Fin.snoc_last (α := fun _ ↦ Bool) (decide (m % 2 = 1)) g, hgval]
      by_cases hmod : m % 2 = 1 <;> [ (simp [hmod]; omega); (simp [hmod]; omega) ]
/-- Canonical binary equivalence `(Fin B → Bool) ≃ Fin (2 ^ B)` via `hornerNat ∘ List.ofFn`. -/
noncomputable def hornerEquiv (B : ℕ) : (Fin B → Bool) ≃ Fin (2 ^ B) :=
  Equiv.ofBijective _ (hornerFin_bijective B)
/-- Evaluating `hornerEquiv B f` as a natural number gives `hornerNat (List.ofFn f)`. -/
@[simp] theorem hornerEquiv_apply_val (B : ℕ) (f : Fin B → Bool) :
    ((hornerEquiv B f) : ℕ) = hornerNat (List.ofFn f) := by rfl
/-- Equidistribution fiber lower bound for `hornerMod (List.ofFn f) s = a`. -/
theorem card_filter_hornerMod_eq_ge {B s a : ℕ} (hs : 0 < s) (ha : a < s) :
    2 ^ B / s ≤
      (Finset.univ.filter (fun f : Fin B → Bool ↦ hornerMod (List.ofFn f) s = a)).card := by
  have hlt : ∀ q < 2 ^ B / s, q * s + a < 2 ^ B := fun q hq ↦
    (by rw [Nat.add_one_mul]; omega : q * s + a < (q + 1) * s).trans_le
      ((Nat.mul_le_mul_right s hq).trans (Nat.div_mul_le_self (2 ^ B) s))
  let emb : ℕ → (Fin B → Bool) := fun q ↦
    if hq : q < 2 ^ B / s then (hornerEquiv B).symm ⟨q * s + a, hlt q hq⟩ else fun _ ↦ false
  have hmaps : Set.MapsTo emb (Finset.range (2 ^ B / s))
      (Finset.univ.filter (fun f : Fin B → Bool ↦ hornerMod (List.ofFn f) s = a)) := fun q hq ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Finset.mem_range.mp hq, dite_true]
    rw [hornerMod_eq_mod hs, ← hornerEquiv_apply_val, Equiv.apply_symm_apply]
    dsimp only; rw [Nat.mul_comm q s, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  have hinj : Set.InjOn emb (Finset.range (2 ^ B / s)) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    simp only [emb, Finset.mem_range.mp hq₁, Finset.mem_range.mp hq₂, dite_true] at heq
    have hval := congrArg (fun f ↦ ((hornerEquiv B f) : ℕ)) heq
    simp only [Equiv.apply_symm_apply] at hval; exact Nat.eq_of_mul_eq_mul_right hs (by omega)
  simpa using Finset.card_le_card_of_injOn emb hmaps hinj

/-- Extract the `j`-th block of `B` consecutive coins from `coins` (padding with `false`). -/
def extractCoordCoins (coins : List Bool) (B j : ℕ) : List Bool :=
  (List.range B).map (fun b ↦ coins.getD (j * B + b) false)
/-- Definitional unfolding of `extractCoordCoins`. -/
theorem extractCoordCoins_def (coins : List Bool) (B j : ℕ) :
    extractCoordCoins coins B j = (List.range B).map (fun b ↦ coins.getD (j * B + b) false) := by
  rfl
/-- `extractCoordCoins coins B j` has length `B`. -/
@[simp] theorem length_extractCoordCoins (coins : List Bool) (B j : ℕ) :
    (extractCoordCoins coins B j).length = B := by simp [extractCoordCoins]
/-- Sample `ρ` tuple coordinates in unary width `W` via per-coordinate `hornerMod`. -/
def sampleTupleCoords (ρ B W : ℕ) (sizesBits coins : List Bool) : List Bool :=
  (List.range ρ).flatMap fun j ↦
    natCellEncode W (hornerMod (extractCoordCoins coins B j) (natArrayRead sizesBits W j))
/-- Definitional unfolding of `sampleTupleCoords`. -/
theorem sampleTupleCoords_def (ρ B W : ℕ) (sizesBits coins : List Bool) :
    sampleTupleCoords ρ B W sizesBits coins = (List.range ρ).flatMap fun j ↦
      natCellEncode W (hornerMod (extractCoordCoins coins B j) (natArrayRead sizesBits W j)) := by
  rfl
/-- Reading coordinate `j < ρ` from `sampleTupleCoords` recovers block `j`'s modular sample. -/
@[simp] theorem natArrayRead_sampleTupleCoords {ρ B W : ℕ} (sizesBits coins : List Bool)
    {j : ℕ} (hj : j < ρ) : natArrayRead (sampleTupleCoords ρ B W sizesBits coins) W j =
      hornerMod (extractCoordCoins coins B j) (natArrayRead sizesBits W j) := by
  have hrange : List.range ρ = (List.finRange ρ).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [sampleTupleCoords_def, hrange, List.flatMap_map]
  have hread := natArrayRead_flatMap_natCellEncode (M := ρ) (W := W)
    (fun i : Fin ρ ↦ hornerMod (extractCoordCoins coins B i.1) (natArrayRead sizesBits W i.1))
    ⟨j, hj⟩
  dsimp only at hread; rw [hread]
  exact min_eq_left ((hornerMod_le _ _).trans (natArrayRead_le sizesBits W j))
/-- Parameterized polynomial-time combinator for `extractCoordCoins`. -/
theorem computableInPolyTime_extractCoordCoins_of {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fcoins : α → List Bool} {fB fj : α → ℕ}
    (hcoins : ComputableInPolyTime ea (id : List Bool → List Bool) fcoins)
    (hB : ComputableInPolyTime ea unaryUnit fB) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ extractCoordCoins (fcoins x) (fB x) (fj x)) := by
  exact hB.build_bool_list (((pfst.comp hcoins).prodMk
    (((((pfst.comp hj).prodMk (pfst.comp hB)).comp computableInPolyTime_mul_unary).prodMk
      psnd).comp computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD)
/-- Parameterized polynomial-time combinator for `sampleTupleCoords`. -/
theorem computableInPolyTime_sampleTupleCoords_of {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fρ fB fW : α → ℕ} {fsizes fcoins : α → List Bool}
    (hρ : ComputableInPolyTime ea unaryUnit fρ) (hB : ComputableInPolyTime ea unaryUnit fB)
    (hW : ComputableInPolyTime ea unaryUnit fW)
    (hsizes : ComputableInPolyTime ea (id : List Bool → List Bool) fsizes)
    (hcoins : ComputableInPolyTime ea (id : List Bool → List Bool) fcoins) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ sampleTupleCoords (fρ x) (fB x) (fW x) (fsizes x) (fcoins x)) := by
  exact hρ.build_flatMap_bool (computableInPolyTime_natCellEncode_of (pfst.comp hW)
    (computableInPolyTime_hornerMod_of
      (computableInPolyTime_extractCoordCoins_of (pfst.comp hcoins) (pfst.comp hB) psnd)
      (computableInPolyTime_natArrayRead_of (pfst.comp hsizes) (pfst.comp hW) psnd)))
/-- Elementary bound `2 * ρ * W ≤ 2 ^ (ρ + W + 2)` giving a polynomial coin block length `B`. -/
theorem two_mul_le_two_pow_add (ρ W : ℕ) : 2 * ρ * W ≤ 2 ^ (ρ + W + 2) := by
  exact (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 2 ≤ 2 ^ 2) (Nat.le_of_lt ρ.lt_two_pow_self))
    (Nat.le_of_lt W.lt_two_pow_self)).trans_eq (by rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf)
/-- Product-tuple sampling hit-rate theorem: when `0 < ρ`, `0 < s j ≤ W` with `2 * ρ * W ≤ 2 ^ B`,
and `good` covers at least `1 / 12` of `∏ j, s j`, at least `1 / 24` of all `ρ * B`-bit vectors
land in `good` under `sampleTupleCoords`. -/
theorem card_sampleTupleCoords_mem_ge_one_twentyFourth {ρ B W : ℕ} {sizesBits : List Bool}
    {s : Fin ρ → ℕ} {good : Finset (Fin ρ → ℕ)} (hρ : 0 < ρ)
    (hs_pos : ∀ j : Fin ρ, 0 < s j) (hs_le : ∀ j : Fin ρ, s j ≤ W)
    (hs_read : ∀ j : Fin ρ, natArrayRead sizesBits W j.1 = s j)
    (hB : 2 * ρ * W ≤ 2 ^ B) (hgood_lt : ∀ tup ∈ good, ∀ j : Fin ρ, tup j < s j)
    (hgood_card : (∏ j : Fin ρ, s j) ≤ 12 * good.card) :
    2 ^ (ρ * B) ≤ 24 * (Finset.univ.filter (fun f : Fin (ρ * B) → Bool ↦
      (fun j : Fin ρ ↦
        natArrayRead (sampleTupleCoords ρ B W sizesBits (List.ofFn f)) W j.1) ∈ good)).card := by
  let sampleFn : (Fin (ρ * B) → Bool) → (Fin ρ → ℕ) := fun f j ↦
    natArrayRead (sampleTupleCoords ρ B W sizesBits (List.ofFn f)) W j.1
  let splitEquiv : (Fin (ρ * B) → Bool) ≃ (Fin ρ → Fin B → Bool) :=
    { toFun := fun f j b ↦ f (finProdFinEquiv (j, b))
      invFun := fun g idx ↦ g (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      left_inv := fun f ↦ funext fun idx ↦ congrArg f (finProdFinEquiv.apply_symm_apply idx)
      right_inv := fun g ↦ funext fun j ↦ funext fun b ↦ by simp }
  have hsample_eq : ∀ (f : Fin (ρ * B) → Bool) (j : Fin ρ),
      sampleFn f j = hornerMod (List.ofFn (splitEquiv f j)) (s j) := fun f j ↦ by
    dsimp only [sampleFn]
    rw [natArrayRead_sampleTupleCoords sizesBits (List.ofFn f) j.2, hs_read j]
    congr 1; rw [extractCoordCoins_def]; refine List.ext_getElem (by simp) fun b hb₁ _ ↦ ?_
    simp only [List.length_map, List.length_range] at hb₁
    have hidx := (by rw [Nat.add_one_mul]; omega : j.1 * B + b < (j.1 + 1) * B).trans_le
      (Nat.mul_le_mul_right B j.2)
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ false (by simp [hidx]),
      List.getElem_ofFn, List.getElem_ofFn]
    dsimp only [splitEquiv]; congr 1; ext; simp [finProdFinEquiv]; ring
  let fiber : (Fin ρ → ℕ) → Finset (Fin (ρ * B) → Bool) := fun tup ↦
    Finset.univ.filter (fun f ↦ sampleFn f = tup)
  have hfiber_ge : ∀ tup ∈ good, (∏ j : Fin ρ, (2 ^ B / s j)) ≤ (fiber tup).card := by
    intro tup htup
    have hcard_eq : (fiber tup).card = (Fintype.piFinset fun j : Fin ρ ↦
        Finset.univ.filter (fun g : Fin B → Bool ↦ hornerMod (List.ofFn g) (s j) = tup j)).card :=
      Finset.card_bij (fun f _ ↦ splitEquiv f)
        (fun f hf ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hsample_eq f j, (Finset.mem_filter.mp hf).2]⟩)
        (fun _ _ _ _ h ↦ splitEquiv.injective h) fun g hg ↦
        ⟨splitEquiv.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ by
          simpa [hsample_eq] using (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg j)).2⟩,
          splitEquiv.apply_symm_apply g⟩
    rw [hcard_eq, Fintype.card_piFinset]
    exact Finset.prod_le_prod fun j _ ↦ card_filter_hornerMod_eq_ge (hs_pos j) (hgood_lt tup htup j)
  have hdisj : (good : Set (Fin ρ → ℕ)).PairwiseDisjoint fiber := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦
      hne (by rw [← (Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2])
  set c := (Finset.univ.filter (fun f ↦ sampleFn f ∈ good)).card
  have hc_ge : good.card * (∏ j : Fin ρ, (2 ^ B / s j)) ≤ c := by
    have hbi : Finset.univ.filter (fun f ↦ sampleFn f ∈ good) = good.biUnion fiber := by
      ext f; simp [fiber]
    dsimp only [c]; rw [hbi, Finset.card_biUnion hdisj, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hfiber_ge
  have hρ_pos_q : (0 : ℚ) < (ρ : ℚ) := by exact_mod_cast hρ
  have hterm : ∀ j : Fin ρ,
      (2 ^ B : ℚ) * (1 - 1 / (2 * (ρ : ℚ))) ≤ ((2 ^ B / s j : ℕ) : ℚ) * (s j : ℚ) := fun j ↦ by
    have hdiv_nat : 2 ^ B ≤ (2 ^ B / s j) * s j + s j := by
      have := Nat.mod_lt (2 ^ B) (hs_pos j); have heq := Nat.div_add_mod (2 ^ B) (s j)
      rw [Nat.mul_comm] at heq; omega
    have hdiv_q : ((2 ^ B : ℕ) : ℚ) ≤ (((2 ^ B / s j) * s j + s j : ℕ) : ℚ) := by
      exact_mod_cast hdiv_nat
    push_cast at hdiv_q
    have hsB_q : 2 * (ρ : ℚ) * (s j : ℚ) ≤ (2 ^ B : ℚ) := by
      simpa using (show ((2 * ρ * s j : ℕ) : ℚ) ≤ ((2 ^ B : ℕ) : ℚ) by
        exact_mod_cast (Nat.mul_le_mul_left (2 * ρ) (hs_le j)).trans hB)
    have hs_div : (s j : ℚ) ≤ (2 ^ B : ℚ) / (2 * (ρ : ℚ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [show (2 ^ B : ℚ) * (1 - 1 / (2 * (ρ : ℚ))) =
      (2 ^ B : ℚ) - (2 ^ B : ℚ) / (2 * (ρ : ℚ)) by ring]
  have hbase_nn : (0 : ℚ) ≤ 1 - 1 / (2 * (ρ : ℚ)) := by
    have hρ1 : (1 : ℚ) ≤ (ρ : ℚ) := by exact_mod_cast hρ
    have hle : 1 / (2 * (ρ : ℚ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hprod_q : ((2 ^ (ρ * B) : ℕ) : ℚ) * (1 - 1 / (2 * (ρ : ℚ))) ^ ρ ≤
      (∏ j : Fin ρ, ((2 ^ B / s j : ℕ) : ℚ)) * (∏ j : Fin ρ, (s j : ℚ)) := by
    have hlhs_nn : (0 : ℚ) ≤ (2 ^ B : ℚ) * (1 - 1 / (2 * (ρ : ℚ))) :=
      mul_nonneg (by positivity) hbase_nn
    have hp : ∀ S : Finset (Fin ρ), (∏ _j ∈ S, ((2 ^ B : ℚ) * (1 - 1 / (2 * (ρ : ℚ))))) ≤
        ∏ j ∈ S, (((2 ^ B / s j : ℕ) : ℚ) * (s j : ℚ)) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        exact mul_le_mul (hterm j) ih (Finset.prod_nonneg fun _ _ ↦ hlhs_nn) (by positivity)
    have hpu := hp Finset.univ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
      Finset.prod_mul_distrib] at hpu
    have hpow : ((2 : ℚ) ^ B) ^ ρ = ((2 ^ (ρ * B) : ℕ) : ℚ) := by
      rw [← pow_mul, mul_comm B ρ]; norm_cast
    rwa [hpow] at hpu
  have hbern : (1 / 2 : ℚ) ≤ (1 - 1 / (2 * (ρ : ℚ))) ^ ρ := by
    have hb := one_add_mul_le_pow (a := -(1 / (2 * (ρ : ℚ)))) (by linarith [hbase_nn]) ρ
    have hlhs : 1 + (ρ : ℚ) * (-(1 / (2 * (ρ : ℚ)))) = 1 / 2 := by field_simp [hρ_pos_q.ne']; ring
    rwa [hlhs, ← sub_eq_add_neg] at hb
  have hgood_q : (∏ j : Fin ρ, (s j : ℚ)) ≤ 12 * (good.card : ℚ) := by
    simpa using (show ((∏ j : Fin ρ, s j : ℕ) : ℚ) ≤ ((12 * good.card : ℕ) : ℚ) by
      exact_mod_cast hgood_card)
  have hc_q : (good.card : ℚ) * (∏ j : Fin ρ, ((2 ^ B / s j : ℕ) : ℚ)) ≤ (c : ℚ) := by
    simpa using (show ((good.card * ∏ j : Fin ρ, (2 ^ B / s j) : ℕ) : ℚ) ≤ (c : ℚ) by
      exact_mod_cast hc_ge)
  have hprod_nn : (0 : ℚ) ≤ ∏ j : Fin ρ, ((2 ^ B / s j : ℕ) : ℚ) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have hstep3 := mul_le_mul_of_nonneg_left hgood_q hprod_nn
  exact_mod_cast (show ((2 ^ (ρ * B) : ℕ) : ℚ) ≤ 24 * (c : ℚ) by
    nlinarith [hbern, hprod_q, hstep3, hc_q])

/-! ### Section 3: Fair Coin Stream and Cylinder Measure -/

/-- Single infinite fair coin tape `ℕ → Bool`. -/
abbrev CoinTape : Type := ℕ → Bool
/-- Countable stream of independent infinite coin tapes `ℕ → CoinTape`, one per Las Vegas round. -/
abbrev CoinStream : Type := ℕ → CoinTape
/-- Uniform probability measure on a single coin bit `Bool`. -/
noncomputable def coinBitMeasure : Measure Bool :=
  Measure.uniformOfFinset (Finset.univ : Finset Bool)
/-- Definitional unfolding of `coinBitMeasure`. -/
theorem coinBitMeasure_def :
    coinBitMeasure = Measure.uniformOfFinset (Finset.univ : Finset Bool) := by rfl
/-- Singleton measure under `coinBitMeasure` is `2⁻¹`. -/
@[simp] theorem coinBitMeasure_singleton (b : Bool) : coinBitMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  simp [coinBitMeasure]
/-- `coinBitMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureCoinBit : IsProbabilityMeasure coinBitMeasure where
  measure_univ := by rw [coinBitMeasure_def, Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]
/-- Product fair-coin measure on `CoinTape = ℕ → Bool`. -/
noncomputable def coinTapeMeasure : Measure CoinTape :=
  Measure.infinitePi (fun _ : ℕ ↦ coinBitMeasure)
/-- Definitional unfolding of `coinTapeMeasure`. -/
theorem coinTapeMeasure_def :
    coinTapeMeasure = Measure.infinitePi (fun _ : ℕ ↦ coinBitMeasure) := by rfl
/-- `coinTapeMeasure` is a probability measure on `CoinTape`. -/
instance instIsProbabilityMeasureCoinTape : IsProbabilityMeasure coinTapeMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ coinBitMeasure)))
/-- Countable i.i.d. product measure on `CoinStream = ℕ → CoinTape`. -/
noncomputable def coinStreamMeasure : Measure CoinStream :=
  Measure.infinitePi (fun _ : ℕ ↦ coinTapeMeasure)
/-- Definitional unfolding of `coinStreamMeasure`. -/
theorem coinStreamMeasure_def :
    coinStreamMeasure = Measure.infinitePi (fun _ : ℕ ↦ coinTapeMeasure) := by rfl
/-- `coinStreamMeasure` is a probability measure on `CoinStream`. -/
instance instIsProbabilityMeasureCoinStream : IsProbabilityMeasure coinStreamMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ coinTapeMeasure)))
/-- Extract the first `C` bits of a single `CoinTape` as a `List Bool`. -/
def extractCoinBits (tape : CoinTape) (C : ℕ) : List Bool := (List.range C).map tape
/-- Definitional unfolding of `extractCoinBits`. -/
theorem extractCoinBits_def (tape : CoinTape) (C : ℕ) :
    extractCoinBits tape C = (List.range C).map tape := by rfl
/-- `extractCoinBits tape C` has length `C`. -/
@[simp] theorem length_extractCoinBits (tape : CoinTape) (C : ℕ) :
    (extractCoinBits tape C).length = C := by simp [extractCoinBits]
private def coinCylinder {C : ℕ} (f : Fin C → Bool) : Set CoinTape :=
  (Finset.range C : Set ℕ).pi (fun i ↦ if h : i < C then {f ⟨i, h⟩} else Set.univ)
private lemma mem_coinCylinder_iff {C : ℕ} (f : Fin C → Bool) (tape : CoinTape) :
    tape ∈ coinCylinder f ↔ extractCoinBits tape C = List.ofFn f := by
  refine ⟨fun hmem ↦ ?_, fun heq i hi ↦ ?_⟩
  · rw [extractCoinBits_def]; refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi₁
    simpa [hi₁] using hmem i (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₁))
  · have hi' : i < C := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    simp only [hi', dite_true, Set.mem_singleton_iff]
    have hget := congrArg (fun L ↦ L.getD i false) heq; rw [extractCoinBits_def] at hget
    rwa [List.getD_eq_getElem _ false (by simp [hi']),
      List.getD_eq_getElem _ false (by simp [hi']), List.getElem_map, List.getElem_range,
      List.getElem_ofFn] at hget
private lemma measurableSet_coinCylinder {C : ℕ} (f : Fin C → Bool) :
    MeasurableSet (coinCylinder f) := MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ trivial
private lemma coinTapeMeasure_coinCylinder {C : ℕ} (f : Fin C → Bool) :
    coinTapeMeasure (coinCylinder f) = ((2 : ℝ≥0∞) ^ C)⁻¹ := by
  rw [coinTapeMeasure_def, coinCylinder,
    Measure.infinitePi_pi (fun _ : ℕ ↦ coinBitMeasure) (fun _ _ ↦ trivial)]
  have hterm : ∀ i ∈ Finset.range C,
      coinBitMeasure (if h : i < C then {f ⟨i, h⟩} else Set.univ) = (2 : ℝ≥0∞)⁻¹ := fun i hi ↦ by
    simp [Finset.mem_range.mp hi]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]
private lemma setOf_extractCoinBits_eq_biUnion (C : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    {tape : CoinTape | P (extractCoinBits tape C)} =
      ⋃ f ∈ Finset.univ.filter (fun f : Fin C → Bool ↦ P (List.ofFn f)), coinCylinder f := by
  ext tape
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_coinCylinder_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hofFn : List.ofFn (fun i : Fin C ↦ tape i.1) = extractCoinBits tape C := by
    rw [extractCoinBits_def]; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  exact ⟨fun hP ↦ ⟨fun i ↦ tape i.1, hofFn.symm ▸ hP, hofFn.symm⟩, fun ⟨_, hfP, hft⟩ ↦ hft ▸ hfP⟩
/-- Any predicate depending only on the first `C` bits of a `CoinTape` defines a measurable set. -/
theorem measurableSet_extractCoinBits (C : ℕ) (P : List Bool → Prop) :
    MeasurableSet {tape : CoinTape | P (extractCoinBits tape C)} := by
  classical
  rw [setOf_extractCoinBits_eq_biUnion C P]
  exact Finset.measurableSet_biUnion _ fun f _ ↦ measurableSet_coinCylinder f
/-- Cylinder measure formula for `{tape | P (extractCoinBits tape C)}`. -/
theorem coinTapeMeasure_extractCoinBits (C : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    coinTapeMeasure {tape : CoinTape | P (extractCoinBits tape C)} =
      ((Finset.univ.filter (fun f : Fin C → Bool ↦ P (List.ofFn f))).card : ℝ≥0∞) /
        ((2 : ℝ≥0∞) ^ C) := by
  have hdisj : ((Finset.univ.filter (fun f : Fin C → Bool ↦ P (List.ofFn f)) :
      Finset (Fin C → Bool)) : Set (Fin C → Bool)).PairwiseDisjoint coinCylinder :=
    fun f₁ _ f₂ _ hne ↦ Set.disjoint_left.mpr fun tape ht₁ ht₂ ↦ hne <| funext fun i ↦ by
      have heq := ((mem_coinCylinder_iff f₁ tape).mp ht₁).symm.trans
        ((mem_coinCylinder_iff f₂ tape).mp ht₂)
      have hget := congrArg (fun L ↦ L.getD i.1 false) heq
      rwa [List.getD_eq_getElem _ false (by simp [i.2]),
        List.getD_eq_getElem _ false (by simp [i.2]), List.getElem_ofFn, List.getElem_ofFn] at hget
  rw [setOf_extractCoinBits_eq_biUnion C P,
    measure_biUnion_finset hdisj (fun f _ ↦ measurableSet_coinCylinder f)]
  simp only [coinTapeMeasure_coinCylinder, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-! ### Section 4: General Las Vegas Trial-Repetition Lifting -/

private lemma poly_nat_eval_mono (q : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p r ihp ihr => simp only [Polynomial.eval_add]; exact Nat.add_le_add ihp ihr
  | monomial n c =>
    simp only [Polynomial.eval_monomial]; exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)
private lemma tsum_twentyThree_twentyFourths : (∑' k : ℕ, ((23 : ℝ≥0∞) / 24) ^ k) = 24 := by
  rw [ENNReal.tsum_geometric]
  have hadd : (23 : ℝ≥0∞) / 24 + (24 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← one_div, ← ENNReal.add_div, (show (23 : ℝ≥0∞) + 1 = 24 by norm_num),
      ENNReal.div_self (by norm_num) (by norm_num)]
  rw [ENNReal.sub_eq_of_eq_add_rev (ENNReal.div_ne_top (by norm_num) (by norm_num)) hadd.symm,
    inv_inv]
private lemma exists_spec_of_prob {X Y : Type} {Valid : X → Prop} {Spec : X → Y → Prop}
    {coinLen : X → ℕ} {trial : X × List Bool → Option Y}
    (hsound : ∀ x, Valid x → ∀ bits : List Bool, bits.length = coinLen x →
      ∀ y, trial (x, bits) = some y → Spec x y)
    (hprob : ∀ x, Valid x → 2 ^ (coinLen x) ≤ 24 * (Finset.univ.filter
      (fun f : Fin (coinLen x) → Bool ↦ (trial (x, List.ofFn f)).isSome)).card)
    (x : {x : X // Valid x}) : ∃ y : Y, Spec x.1 y := by
  have hpos : 0 < (Finset.univ.filter (fun f : Fin (coinLen x.1) → Bool ↦
      (trial (x.1, List.ofFn f)).isSome)).card := by
    have hp := hprob x.1 x.2; have h2 : 0 < 2 ^ (coinLen x.1) := Nat.two_pow_pos _; omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hf).2
  exact ⟨y, hsound x.1 x.2 (List.ofFn f) List.length_ofFn y hy⟩
private lemma failPrefix_measure_le {X Y : Type} {Valid : X → Prop} {coinLen : X → ℕ}
    {trial : X × List Bool → Option Y}
    (hprob : ∀ x, Valid x → 2 ^ (coinLen x) ≤ 24 * (Finset.univ.filter
      (fun f : Fin (coinLen x) → Bool ↦ (trial (x, List.ofFn f)).isSome)).card)
    (x : {x : X // Valid x}) (k : ℕ) :
    MeasurableSet {ω : CoinStream | ∀ j < k,
        (trial (x.1, extractCoinBits (ω j) (coinLen x.1))).isSome = false} ∧
      coinStreamMeasure {ω : CoinStream | ∀ j < k,
        (trial (x.1, extractCoinBits (ω j) (coinLen x.1))).isSome = false} ≤
        ((23 : ℝ≥0∞) / 24) ^ k := by
  let badTape : Set CoinTape :=
    {tape : CoinTape | (trial (x.1, extractCoinBits tape (coinLen x.1))).isSome = false}
  have hbad_meas := measurableSet_extractCoinBits (coinLen x.1)
    (fun bits ↦ (trial (x.1, bits)).isSome = false)
  have hbad_le : coinTapeMeasure badTape ≤ (23 : ℝ≥0∞) / 24 := by
    rw [coinTapeMeasure_extractCoinBits (coinLen x.1)
      (fun bits ↦ (trial (x.1, bits)).isSome = false)]
    set g := (Finset.univ.filter (fun f : Fin (coinLen x.1) → Bool ↦
      (trial (x.1, List.ofFn f)).isSome = true)).card
    set b := (Finset.univ.filter (fun f : Fin (coinLen x.1) → Bool ↦
      (trial (x.1, List.ofFn f)).isSome = false)).card
    have hsum : g + b = 2 ^ (coinLen x.1) := by
      have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun f : Fin (coinLen x.1) → Bool ↦ (trial (x.1, List.ofFn f)).isSome = true)
      have heq_not : (Finset.univ.filter (fun f : Fin (coinLen x.1) → Bool ↦
          ¬ (trial (x.1, List.ofFn f)).isSome = true)) =
          Finset.univ.filter (fun f : Fin (coinLen x.1) → Bool ↦
            (trial (x.1, List.ofFn f)).isSome = false) := by ext f; simp
      rw [heq_not] at hc; simpa [g, b] using hc
    have h24 : b * 24 ≤ 2 ^ coinLen x.1 * 23 := by have hp := hprob x.1 x.2; omega
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
      mul_comm ((23 : ℝ≥0∞) / 24), ← mul_div_assoc,
      ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num), mul_comm]
    simpa [Nat.cast_pow, mul_comm] using
      (show ((b * 24 : ℕ) : ℝ≥0∞) ≤ ((2 ^ coinLen x.1 * 23 : ℕ) : ℝ≥0∞) by exact_mod_cast h24)
  have hpi : {ω : CoinStream | ∀ j < k,
      (trial (x.1, extractCoinBits (ω j) (coinLen x.1))).isSome = false} =
      (Finset.range k : Set ℕ).pi (fun _ ↦ badTape) := by ext ω; simp [badTape]
  rw [hpi]; refine ⟨MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ ↦ hbad_meas), ?_⟩
  rw [coinStreamMeasure_def,
    Measure.infinitePi_pi (fun _ : ℕ ↦ coinTapeMeasure) (fun _ _ ↦ hbad_meas),
    Finset.prod_const, Finset.card_range]
  exact pow_le_pow_left₀ zero_le hbad_le k
/-- Repeat a polynomial-time `Turing.FinTM2` randomized `trial` across independent rounds of a
`CoinStream` until the first `some y` outcome, with a zero-step valid fallback on the null set. -/
noncomputable def lasVegasOfPolyTimeTrial {X Y αΓ βΓ : Type} (ea : X → List αΓ) (eb : Y → List βΓ)
    (Valid : X → Prop) (Spec : X → Y → Prop) (coinLen : X → ℕ) (trial : X × List Bool → Option Y)
    (htrial : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      (encodeOptionList eb) trial)
    (hsound : ∀ x, Valid x → ∀ bits : List Bool, bits.length = coinLen x →
      ∀ y, trial (x, bits) = some y → Spec x y)
    (hprob : ∀ x, Valid x → 2 ^ (coinLen x) ≤ 24 * (Finset.univ.filter
      (fun f : Fin (coinLen x) → Bool ↦ (trial (x, List.ofFn f)).isSome)).card) :
    ProbAlg {x : X // Valid x} CoinStream Y := by
  classical
  let M := Classical.choice (computableInPolyTime_iff.mp htrial)
  let fb : {x : X // Valid x} → Y := fun x ↦ Classical.choose (exists_spec_of_prob hsound hprob x)
  exact {
    out := fun x ω ↦
      if h : ∃ r : ℕ, (trial (x.1, extractCoinBits (ω r) (coinLen x.1))).isSome = true then
        match trial (x.1, extractCoinBits (ω (Nat.find h)) (coinLen x.1)) with
        | some y => y | none => fb x
      else fb x
    time := fun x ω ↦
      if h : ∃ r : ℕ, (trial (x.1, extractCoinBits (ω r) (coinLen x.1))).isSome = true then
        (Nat.find h + 1) * M.time.eval (encodeProdList ea (id : List Bool → List Bool)
          (x.1, List.replicate (coinLen x.1) false)).length
      else 0 }
/-- Zero-error correctness everywhere, almost-sure finite `Turing.FinTM2` trial halting, and
expected polynomial running time for `lasVegasOfPolyTimeTrial`. -/
theorem lasVegasOfPolyTimeTrial_correct {X Y αΓ βΓ : Type} (ea : X → List αΓ) (eb : Y → List βΓ)
    (Valid : X → Prop) (Spec : X → Y → Prop) (coinLen : X → ℕ) (pCoin : Polynomial ℕ)
    (trial : X × List Bool → Option Y)
    (hcoinPoly : ComputableInPolyTime ea unaryUnit coinLen)
    (htrial : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      (encodeOptionList eb) trial)
    (hcoin : ∀ x, Valid x → coinLen x ≤ pCoin.eval (ea x).length)
    (hsound : ∀ x, Valid x → ∀ bits : List Bool, bits.length = coinLen x →
      ∀ y, trial (x, bits) = some y → Spec x y)
    (hprob : ∀ x, Valid x → 2 ^ (coinLen x) ≤ 24 * (Finset.univ.filter
      (fun f : Fin (coinLen x) → Bool ↦ (trial (x, List.ofFn f)).isSome)).card) :
    let alg := lasVegasOfPolyTimeTrial ea eb Valid Spec coinLen trial htrial hsound hprob
    ComputableInPolyTime ea unaryUnit coinLen ∧
    (∀ (x : {x : X // Valid x}) (ω : CoinStream), Spec x.1 (alg.out x ω)) ∧
    (∃ M : TM2ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
        (encodeOptionList eb) trial,
      ∀ x : {x : X // Valid x}, ∀ᵐ ω ∂coinStreamMeasure,
        ∃ r y, trial (x.1, extractCoinBits (ω r) (coinLen x.1)) = some y ∧
          (∀ j < r, trial (x.1, extractCoinBits (ω j) (coinLen x.1)) = none) ∧
          alg.out x ω = y ∧
          alg.time x ω = (r + 1) * M.time.eval (encodeProdList ea (id : List Bool → List Bool)
            (x.1, List.replicate (coinLen x.1) false)).length) ∧
    RunsInExpectedPolyTime coinStreamMeasure
      (fun x : {x : X // Valid x} ↦ (ea x.1).length) alg := by
  classical
  let M := Classical.choice (computableInPolyTime_iff.mp htrial)
  let alg := lasVegasOfPolyTimeTrial ea eb Valid Spec coinLen trial htrial hsound hprob
  refine ⟨hcoinPoly, fun x ω ↦ ?_, ⟨M, fun x ↦ ?_⟩,
    ⟨Polynomial.C 24 * M.time.comp (Polynomial.X + pCoin), fun x ↦ ?_⟩⟩
  · dsimp only [alg, lasVegasOfPolyTimeTrial]; split_ifs with h
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Nat.find_spec h)
      rw [hy]; exact hsound x.1 x.2 _ (length_extractCoinBits _ _) y hy
    · exact Classical.choose_spec (exists_spec_of_prob hsound hprob x)
  · let failAll : Set CoinStream :=
      {ω : CoinStream | ¬ ∃ r : ℕ, (trial (x.1, extractCoinBits (ω r) (coinLen x.1))).isSome = true}
    have hnull : coinStreamMeasure failAll = 0 := by
      have hle_k : ∀ k : ℕ, coinStreamMeasure failAll ≤ ((23 : ℝ≥0∞) / 24) ^ k := fun k ↦ by
        refine (measure_mono ?_).trans (failPrefix_measure_le hprob x k).2
        intro ω hω j _; exact Bool.eq_false_iff.mpr fun ht ↦ hω ⟨j, ht⟩
      by_contra hne0; have hsum_le := tsum_le_tsum hle_k
      rw [ENNReal.tsum_const, ENat.card_eq_top_of_infinite, ENat.toENNReal_top,
        ENNReal.top_mul hne0, tsum_twentyThree_twentyFourths, top_le_iff] at hsum_le
      exact (by norm_num : (24 : ℝ≥0∞) ≠ ⊤) hsum_le
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    have hhalt := not_not.mp hω
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hhalt)
    refine ⟨Nat.find hhalt, y, hy,
      fun j hj ↦ Option.not_isSome_iff_eq_none.mp (Nat.find_min hhalt hj), ?_, ?_⟩
    · dsimp only [alg, lasVegasOfPolyTimeTrial]; simp only [hhalt, dite_true]
      change (match trial (x.1, extractCoinBits (ω (Nat.find hhalt)) (coinLen x.1)) with
        | some y => y | none => _) = y; rw [hy]
    · dsimp only [alg, lasVegasOfPolyTimeTrial]; simp only [hhalt, dite_true]; rfl
  · let Tstep : ℕ := M.time.eval (encodeProdList ea (id : List Bool → List Bool)
      (x.1, List.replicate (coinLen x.1) false)).length
    let failPref : ℕ → Set CoinStream := fun k ↦
      {ω : CoinStream | ∀ j < k, (trial (x.1, extractCoinBits (ω j) (coinLen x.1))).isSome = false}
    have hpt : ∀ ω : CoinStream, (alg.time x ω : ℝ≥0∞) ≤
        ∑' k : ℕ, (failPref k).indicator (fun _ ↦ (Tstep : ℝ≥0∞)) ω := fun ω ↦ by
      dsimp only [alg, lasVegasOfPolyTimeTrial]; split_ifs with h
      · let r := Nat.find h
        have hmem : ∀ k ∈ Finset.range (r + 1), ω ∈ failPref k := fun k hk j hj ↦
          Bool.eq_false_iff.mpr
            (Nat.find_min h (Nat.lt_of_lt_of_le hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
        calc (((r + 1) * Tstep : ℕ) : ℝ≥0∞)
            = ∑ k ∈ Finset.range (r + 1), (failPref k).indicator (fun _ ↦ (Tstep : ℝ≥0∞)) ω := by
              rw [Finset.sum_congr rfl (fun k hk ↦ Set.indicator_of_mem (hmem k hk) _),
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
          _ ≤ ∑' k : ℕ, (failPref k).indicator (fun _ ↦ (Tstep : ℝ≥0∞)) ω :=
              sum_le_tsum (Finset.range (r + 1))
      · simp
    have hmeas_ind : ∀ k : ℕ,
        AEMeasurable ((failPref k).indicator (fun _ : CoinStream ↦ (Tstep : ℝ≥0∞)))
          coinStreamMeasure :=
      fun k ↦ (measurable_const.indicator (failPrefix_measure_le hprob x k).1).aemeasurable
    have hpoly_le : 24 * Tstep ≤
        (Polynomial.C 24 * M.time.comp (Polynomial.X + pCoin)).eval (ea x.1).length := by
      simp only [Tstep, length_encodeProdList, id_eq, List.length_replicate, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      exact Nat.mul_le_mul_left 24
        (poly_nat_eval_mono M.time (Nat.add_le_add_left (hcoin x.1 x.2) _))
    refine le_trans ?_ (Nat.cast_le.mpr hpoly_le)
    change ∫⁻ ω, (alg.time x ω : ℝ≥0∞) ∂coinStreamMeasure ≤ ((24 * Tstep : ℕ) : ℝ≥0∞)
    calc ∫⁻ ω, (alg.time x ω : ℝ≥0∞) ∂coinStreamMeasure
        ≤ ∫⁻ ω, (∑' k : ℕ, (failPref k).indicator (fun _ ↦ (Tstep : ℝ≥0∞)) ω) ∂coinStreamMeasure :=
          lintegral_mono hpt
      _ = ∑' k : ℕ, (Tstep : ℝ≥0∞) * coinStreamMeasure (failPref k) := by
          rw [lintegral_tsum hmeas_ind]; congr 1; ext k
          exact lintegral_indicator_const (failPrefix_measure_le hprob x k).1 (Tstep : ℝ≥0∞)
      _ ≤ ∑' k : ℕ, (Tstep : ℝ≥0∞) * ((23 : ℝ≥0∞) / 24) ^ k := tsum_le_tsum fun k ↦
          mul_le_mul_of_nonneg_left (failPrefix_measure_le hprob x k).2 zero_le
      _ = ((24 * Tstep : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_left, tsum_twentyThree_twentyFourths, mul_comm]; push_cast; rfl
/-- Bundled Las Vegas lifting theorem combining zero-error correctness everywhere, polynomial-time
computable coin count, almost-sure finite `Turing.FinTM2` trial halting, and expected polynomial
running time. -/
theorem exists_lasVegasOfPolyTimeTrial {X Y αΓ βΓ : Type}
    (ea : X → List αΓ) (eb : Y → List βΓ) (Valid : X → Prop) (Spec : X → Y → Prop)
    (coinLen : X → ℕ) (pCoin : Polynomial ℕ) (trial : X × List Bool → Option Y)
    (hcoinPoly : ComputableInPolyTime ea unaryUnit coinLen)
    (htrial : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      (encodeOptionList eb) trial)
    (hcoin : ∀ x, Valid x → coinLen x ≤ pCoin.eval (ea x).length)
    (hsound : ∀ x, Valid x → ∀ bits : List Bool, bits.length = coinLen x →
      ∀ y, trial (x, bits) = some y → Spec x y)
    (hprob : ∀ x, Valid x → 2 ^ (coinLen x) ≤ 24 * (Finset.univ.filter
      (fun f : Fin (coinLen x) → Bool ↦ (trial (x, List.ofFn f)).isSome)).card) :
    ∃ alg : ProbAlg {x : X // Valid x} CoinStream Y,
      ComputableInPolyTime ea unaryUnit coinLen ∧
      (∀ x : {x : X // Valid x}, coinLen x.1 ≤ pCoin.eval (ea x.1).length) ∧
      (∀ (x : {x : X // Valid x}) (ω : CoinStream), Spec x.1 (alg.out x ω)) ∧
      (∃ M : TM2ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
          (encodeOptionList eb) trial,
        ∀ x : {x : X // Valid x}, ∀ᵐ ω ∂coinStreamMeasure,
          ∃ r y, trial (x.1, extractCoinBits (ω r) (coinLen x.1)) = some y ∧
            (∀ j < r, trial (x.1, extractCoinBits (ω j) (coinLen x.1)) = none) ∧
            alg.out x ω = y ∧
            alg.time x ω = (r + 1) * M.time.eval (encodeProdList ea (id : List Bool → List Bool)
              (x.1, List.replicate (coinLen x.1) false)).length) ∧
      RunsInExpectedPolyTime coinStreamMeasure
        (fun x : {x : X // Valid x} ↦ (ea x.1).length) alg := by
  obtain ⟨hc, hspec, htm, hexp⟩ :=
    lasVegasOfPolyTimeTrial_correct ea eb Valid Spec coinLen pCoin trial
      hcoinPoly htrial hcoin hsound hprob
  exact ⟨lasVegasOfPolyTimeTrial ea eb Valid Spec coinLen trial htrial hsound hprob,
    hc, fun x ↦ hcoin x.1 x.2, hspec, htm, hexp⟩

end Papers.arxiv_2605_15833
