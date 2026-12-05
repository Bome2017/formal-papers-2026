module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahzad Ahmad, Stefan Rass, Zahra Seyedi,
   "Plausible Deniability in Fully Homomorphic Computation", arXiv:2605.01985v1,
   https://arxiv.org/abs/2605.01985v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fredkin Gates, Reversible Circuits, and LSB Steganography (`arXiv:2605.01985`, §3 & Appendix A.4)

Formalizes the Section 3 preliminaries and Appendix A.4 composition results of
Ahmad, Rass, and Seyedi, *"Plausible Deniability in Fully Homomorphic Computation"*
(`arXiv:2605.01985`):

- **LSB Steganography** (`main.tex:168-182`, Eqs. (1)–(2)): RGB images as
  `Fin h × Fin w × Fin 3 → BitVec 8` with `imageRead`, `imageWrite`, read-after-write and
  non-interference laws, position count `h * w * 3`, and the `± 1` pixel-perturbation bound.
- **Fredkin Gate** (`main.tex:184-222`): Lemma 1 (`lem:hamming`, Hamming weight preservation),
  reversibility (`F ∘ F = id`), `AND` gate realization (Eq. (4)), a counterexample and repair
  for the `NOT` gate typo in Eq. (3), and De Morgan `OR` realization.
- **Fredkin Circuit Composition** (`main.tex:859-875`, Lemma 2 `lem:hamming-composition`):
  Hamming weight preservation, bijectivity, and exact joint i.i.d. `Ber(p)` distribution
  preservation (including `Ber(1/2)`) under arbitrary reversible Fredkin circuits.
-/

public section

namespace Papers.arxiv_2605_01985

open scoped ENNReal unitInterval

/-! ## Hamming Weight -/

/-- Hamming weight of a Boolean vector `v : ι → Bool`, defined via Mathlib's `hammingDist`
from the all-`false` vector. -/
@[expose] def hammingWeight {ι : Type*} [Fintype ι] (v : ι → Bool) : ℕ :=
  hammingDist v (fun _ ↦ false)

/-- Hamming weight equals the cardinality of the `true` coordinates. -/
theorem hammingWeight_eq_card_filter {ι : Type*} [Fintype ι] (v : ι → Bool) :
    hammingWeight v = (Finset.univ.filter (fun i ↦ v i = true)).card := by
  classical
  simp only [hammingWeight, hammingDist, Bool.ne_false_iff]

/-- Hamming weight equals the sum of `{0, 1}` indicator values `(v i).toNat`. -/
theorem hammingWeight_eq_sum {ι : Type*} [Fintype ι] (v : ι → Bool) :
    hammingWeight v = ∑ i, (v i).toNat := by
  rw [hammingWeight_eq_card_filter]
  have hsum :
      ∑ i : ι, (v i).toNat =
        ∑ i : ι, if v i = true then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases v i <;> rfl
  rw [hsum, Finset.sum_boole, Nat.cast_id]

/-- Hamming weight never exceeds the number of coordinates. -/
theorem hammingWeight_le_card {ι : Type*} [Fintype ι] (v : ι → Bool) :
    hammingWeight v ≤ Fintype.card ι :=
  hammingDist_le_card_fintype

/-- Permuting coordinates preserves Hamming weight. -/
theorem hammingWeight_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (v : κ → Bool) :
    hammingWeight (v ∘ e) = hammingWeight v := by
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum]
  exact Equiv.sum_comp e (fun k ↦ (v k).toNat)

/-! ## Fredkin Gate (`main.tex:184-222`) -/

/-- The 3-bit reversible Fredkin (controlled-swap) gate (`main.tex:186-192`):
`F(c, x, y) = (c, x, y)` if `c = false` and `(c, y, x)` if `c = true`. -/
@[expose] def fredkinGate (inp : Bool × Bool × Bool) : Bool × Bool × Bool :=
  if inp.1 then (inp.1, inp.2.2, inp.2.1) else inp

/-- Fredkin gate on control `false` acts as the identity. -/
@[simp] theorem fredkinGate_false (x y : Bool) :
    fredkinGate (false, x, y) = (false, x, y) := rfl

/-- Fredkin gate on control `true` swaps the two data wires. -/
@[simp] theorem fredkinGate_true (x y : Bool) :
    fredkinGate (true, x, y) = (true, y, x) := rfl

/-- Vector-indexed form of the Fredkin gate `F : (Fin 3 → Bool) → (Fin 3 → Bool)`. -/
@[expose] def fredkinGateVec (v : Fin 3 → Bool) : Fin 3 → Bool :=
  fun i ↦
    match i with
    | ⟨0, _⟩ => v 0
    | ⟨1, _⟩ => if v 0 then v 2 else v 1
    | ⟨2, _⟩ => if v 0 then v 1 else v 2

/-- **Lemma 1 (Hamming Weight Preservation, `lem:hamming`, `main.tex:195-203`)**:
For any `(c, x, y) ∈ {0, 1}³`, if `(c', x', y') = F(c, x, y)`, then
`c + x + y = c' + x' + y'`. -/
theorem fredkinGate_hammingWeight (c x y : Bool) :
    c.toNat + x.toNat + y.toNat =
      (fredkinGate (c, x, y)).1.toNat +
      (fredkinGate (c, x, y)).2.1.toNat +
      (fredkinGate (c, x, y)).2.2.toNat := by
  cases c <;> cases x <;> cases y <;> rfl

/-- Vector-form Hamming weight preservation for a single Fredkin gate. -/
theorem fredkinGateVec_hammingWeight (v : Fin 3 → Bool) :
    hammingWeight (fredkinGateVec v) = hammingWeight v := by
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [fredkinGateVec]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

/-- Reversibility of the Fredkin gate (`main.tex:221`): `F(F(c, x, y)) = (c, x, y)`. -/
theorem fredkinGate_involutive : Function.Involutive fredkinGate := by
  intro ⟨c, x, y⟩
  cases c <;> rfl

/-- The Fredkin gate is a bijection on `Bool × Bool × Bool`. -/
theorem fredkinGate_bijective : Function.Bijective fredkinGate :=
  fredkinGate_involutive.bijective

/-- Reversibility of the vector-form Fredkin gate. -/
theorem fredkinGateVec_involutive : Function.Involutive fredkinGateVec := by
  intro v
  funext i
  fin_cases i
  · rfl
  · change (if v 0 = true then (if v 0 = true then v 1 else v 2)
      else (if v 0 = true then v 2 else v 1)) = v 1
    cases v 0 <;> rfl
  · change (if v 0 = true then (if v 0 = true then v 2 else v 1)
      else (if v 0 = true then v 1 else v 2)) = v 2
    cases v 0 <;> rfl

/-- The vector-form Fredkin gate is a bijection on `Fin 3 → Bool`. -/
theorem fredkinGateVec_bijective : Function.Bijective fredkinGateVec :=
  fredkinGateVec_involutive.bijective

/-- **Equation (4) (`eq:and`, `main.tex:216`)**: `F(x, y, 0)` outputs `x ∧ y` on wire 3. -/
theorem fredkinGate_and (x y : Bool) :
    (fredkinGate (x, y, false)).2.2 = (x && y) := by
  cases x <;> cases y <;> rfl

/-- **Formalization note on Equation (3) (`eq:not`, `main.tex:214`)**:
In `main.tex:214`, `F(1, x, 0) = (1, 0, x)` outputs `x` on wire 3 rather than `¬x`. -/
theorem fredkinGate_not_source_eq (x : Bool) :
    (fredkinGate (true, x, false)).2.2 = x := rfl

/-- **Counterexample to literal Equation (3) (`eq:not`, `main.tex:214`)**:
Wire 3 of `F(1, x, 0)` does not compute `¬x`. -/
theorem fredkinGate_not_source_counterexample :
    ¬ (∀ x : Bool, (fredkinGate (true, x, false)).2.2 = !x) := by
  intro h
  exact Bool.false_ne_true (h false)

/-- **Repaired Equation (3) (`eq:not`)**: `F(x, 0, 1) = (x, x, ¬x)` outputs `¬x` on wire 3. -/
theorem fredkinGate_not (x : Bool) :
    (fredkinGate (x, false, true)).2.2 = !x := by
  cases x <;> rfl

/-- Alternative `NOT` realization on wire 2: `F(x, 1, 0) = (x, ¬x, x)`. -/
theorem fredkinGate_not_snd (x : Bool) :
    (fredkinGate (x, true, false)).2.1 = !x := by
  cases x <;> rfl

/-- **De Morgan `OR` using Fredkin gates (`main.tex:219`)**:
`x ∨ y = ¬(¬x ∧ ¬y)` computed from Fredkin `NOT` and `AND` gates. -/
theorem fredkinGate_or_deMorgan (x y : Bool) :
    let nx := (fredkinGate (x, false, true)).2.2
    let ny := (fredkinGate (y, false, true)).2.2
    let nand := (fredkinGate (nx, ny, false)).2.2
    (fredkinGate (nand, false, true)).2.2 = (x || y) := by
  cases x <;> cases y <;> rfl

/-- Single-gate Fredkin realization of `OR`: `(F(x, 1, y)).2.2 = x ∨ y`. -/
theorem fredkinGate_or_direct (x y : Bool) :
    (fredkinGate (x, true, y)).2.2 = (x || y) := by
  cases x <;> cases y <;> rfl

/-! ## Reversible Fredkin Circuits (`lem:hamming-composition`, `main.tex:859-875`) -/

/-- Specification of a single Fredkin gate acting in-place on three pairwise distinct wires
of a `W`-wire Boolean register. -/
@[ext] structure FredkinGateSpec (W : ℕ) where
  /-- Control wire index. -/
  ctrl : Fin W
  /-- First data wire index. -/
  in1 : Fin W
  /-- Second data wire index. -/
  in2 : Fin W
  /-- Control wire is distinct from the first data wire. -/
  ctrl_ne_in1 : ctrl ≠ in1
  /-- Control wire is distinct from the second data wire. -/
  ctrl_ne_in2 : ctrl ≠ in2
  /-- The two data wires are distinct. -/
  in1_ne_in2 : in1 ≠ in2

/-- Apply a single Fredkin gate specification to a `W`-wire state: if the control wire is
`true`, swap wires `in1` and `in2`; otherwise leave the state unchanged. -/
@[expose] def applyFredkinGate {W : ℕ} (g : FredkinGateSpec W) (v : Fin W → Bool) :
    Fin W → Bool :=
  if v g.ctrl then v ∘ Equiv.swap g.in1 g.in2 else v

/-- The control wire is always preserved by `applyFredkinGate`. -/
@[simp] theorem applyFredkinGate_ctrl {W : ℕ} (g : FredkinGateSpec W) (v : Fin W → Bool) :
    applyFredkinGate g v g.ctrl = v g.ctrl := by
  unfold applyFredkinGate
  split_ifs with hc
  · simp only [Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne g.ctrl_ne_in1 g.ctrl_ne_in2]
  · rfl

/-- Evaluating a Fredkin gate at its three active wires matches `fredkinGate`. -/
theorem applyFredkinGate_active {W : ℕ} (g : FredkinGateSpec W) (v : Fin W → Bool) :
    (applyFredkinGate g v g.ctrl, applyFredkinGate g v g.in1, applyFredkinGate g v g.in2) =
      fredkinGate (v g.ctrl, v g.in1, v g.in2) := by
  unfold applyFredkinGate fredkinGate
  cases h : v g.ctrl
  · simp only [Bool.false_eq_true, ↓reduceIte, h]
  · simp only [↓reduceIte, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne g.ctrl_ne_in1 g.ctrl_ne_in2,
      Equiv.swap_apply_left, Equiv.swap_apply_right, h]

/-- Wires outside `{in1, in2}` are untouched by `applyFredkinGate`. -/
theorem applyFredkinGate_other {W : ℕ} (g : FredkinGateSpec W) (v : Fin W → Bool)
    {i : Fin W} (hi1 : i ≠ g.in1) (hi2 : i ≠ g.in2) :
    applyFredkinGate g v i = v i := by
  unfold applyFredkinGate
  split_ifs
  · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  · rfl

/-- Applying a single `FredkinGateSpec` is an involution. -/
theorem applyFredkinGate_involutive {W : ℕ} (g : FredkinGateSpec W) :
    Function.Involutive (applyFredkinGate g) := by
  intro v
  unfold applyFredkinGate
  cases h : v g.ctrl
  · simp only [Bool.false_eq_true, ↓reduceIte, h]
  · have hctrl : (v ∘ Equiv.swap g.in1 g.in2) g.ctrl = true := by
      simp only [Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne g.ctrl_ne_in1 g.ctrl_ne_in2, h]
    simp only [↓reduceIte, hctrl]
    funext i
    simp only [Function.comp_apply, Equiv.swap_apply_self]

/-- A single `FredkinGateSpec` preserves total Hamming weight across all `W` wires. -/
theorem applyFredkinGate_hammingWeight {W : ℕ} (g : FredkinGateSpec W) (v : Fin W → Bool) :
    hammingWeight (applyFredkinGate g v) = hammingWeight v := by
  unfold applyFredkinGate
  split_ifs
  · exact hammingWeight_comp_equiv (Equiv.swap g.in1 g.in2) v
  · rfl

/-- A sequential circuit of Fredkin gates operating on `W` wires. -/
abbrev FredkinCircuit (W : ℕ) := List (FredkinGateSpec W)

/-- Evaluate a Fredkin circuit gate-by-gate on a `W`-wire input vector. -/
@[expose] def evalFredkinCircuit {W : ℕ} (C : FredkinCircuit W) (v : Fin W → Bool) :
    Fin W → Bool :=
  C.foldl (fun state g ↦ applyFredkinGate g state) v

@[simp] theorem evalFredkinCircuit_nil {W : ℕ} (v : Fin W → Bool) :
    evalFredkinCircuit [] v = v := rfl

@[simp] theorem evalFredkinCircuit_cons {W : ℕ} (g : FredkinGateSpec W) (C : FredkinCircuit W)
    (v : Fin W → Bool) :
    evalFredkinCircuit (g :: C) v = evalFredkinCircuit C (applyFredkinGate g v) := rfl

theorem evalFredkinCircuit_append {W : ℕ} (C₁ C₂ : FredkinCircuit W) (v : Fin W → Bool) :
    evalFredkinCircuit (C₁ ++ C₂) v = evalFredkinCircuit C₂ (evalFredkinCircuit C₁ v) :=
  List.foldl_append

/-- **Lemma 2 (Hamming Weight Under Composition, `lem:hamming-composition`, `main.tex:859-875`)**:
Any circuit `C = (G₁, ..., Gₘ)` of Fredkin gates preserves the total Hamming weight of the
bit vector across all wires at every position. -/
theorem evalFredkinCircuit_hammingWeight {W : ℕ} (C : FredkinCircuit W) (v : Fin W → Bool) :
    hammingWeight (evalFredkinCircuit C v) = hammingWeight v := by
  induction C generalizing v with
  | nil => rfl
  | cons g rest ih =>
    rw [evalFredkinCircuit_cons, ih, applyFredkinGate_hammingWeight]

/-- Reversing the gate list yields the exact two-sided inverse of `evalFredkinCircuit`. -/
theorem evalFredkinCircuit_reverse_eval {W : ℕ} (C : FredkinCircuit W) (v : Fin W → Bool) :
    evalFredkinCircuit C.reverse (evalFredkinCircuit C v) = v := by
  induction C generalizing v with
  | nil => rfl
  | cons g rest ih =>
    rw [evalFredkinCircuit_cons, List.reverse_cons, evalFredkinCircuit_append, ih,
      evalFredkinCircuit_cons, evalFredkinCircuit_nil, applyFredkinGate_involutive]

/-- Every Fredkin circuit induces a bijection on `Fin W → Bool`. -/
theorem evalFredkinCircuit_bijective {W : ℕ} (C : FredkinCircuit W) :
    Function.Bijective (evalFredkinCircuit C) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨evalFredkinCircuit C.reverse, ?_, ?_⟩
  · intro v
    exact evalFredkinCircuit_reverse_eval C v
  · intro v
    have h := evalFredkinCircuit_reverse_eval C.reverse v
    rwa [List.reverse_reverse] at h

/-! ## Distribution Preservation Under Hamming-Weight-Preserving Bijections -/

/-- Product of i.i.d. `Ber(p)` distributions over a finite index type `ι`, built directly on
`Cslib.Probability.PMF.pi` and `Cslib.Probability.PMF.coin`. -/
@[expose] noncomputable def iidBernoulliPMF (ι : Type*) [Fintype ι] (p : I) :
    PMF (ι → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : ι ↦ Cslib.Probability.PMF.coin p)

/-- Point mass formula for `iidBernoulliPMF ι p` as a product of coin probabilities. -/
theorem iidBernoulliPMF_apply {ι : Type*} [Fintype ι] (p : I) (v : ι → Bool) :
    iidBernoulliPMF ι p v = ∏ i : ι, Cslib.Probability.PMF.coin p (v i) := by
  rw [iidBernoulliPMF, Cslib.Probability.PMF.pi_apply]

/-- Single-coordinate marginal of `iidBernoulliPMF ι p` is `Ber(p)`. -/
theorem iidBernoulliPMF_map_eval {ι : Type*} [Fintype ι] (p : I) (i : ι) :
    (iidBernoulliPMF ι p).map (fun v ↦ v i) = Cslib.Probability.PMF.coin p := by
  rw [iidBernoulliPMF, Cslib.Probability.PMF.pi_map_eval]

/-- The point mass of `iidBernoulliPMF ι p` at `v` depends only on `hammingWeight v`. -/
theorem iidBernoulliPMF_apply_eq_pow {ι : Type*} [Fintype ι] (p : I) (v : ι → Bool) :
    iidBernoulliPMF ι p v =
      ENNReal.ofReal (p : ℝ) ^ hammingWeight v *
        ENNReal.ofReal (1 - (p : ℝ)) ^ (Fintype.card ι - hammingWeight v) := by
  classical
  rw [iidBernoulliPMF, Cslib.Probability.PMF.pi_apply]
  have hprod :
      (∏ i : ι, Cslib.Probability.PMF.coin p (v i)) =
        (∏ i ∈ Finset.univ.filter (fun i ↦ v i = true), ENNReal.ofReal (p : ℝ)) *
        (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ (v i = true)), ENNReal.ofReal (1 - (p : ℝ))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ v i = true)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hv : v i = true := (Finset.mem_filter.mp hi).2
      simp only [hv, Cslib.Probability.PMF.coin_apply, ↓reduceIte]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hv : v i = false := by
        cases h : v i
        · rfl
        · exfalso; exact (Finset.mem_filter.mp hi).2 h
      simp only [hv, Cslib.Probability.PMF.coin_apply, Bool.false_eq_true, ↓reduceIte]
  rw [hprod, Finset.prod_const, Finset.prod_const, hammingWeight_eq_card_filter]
  congr 2
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i ↦ v i = true)
  rw [Finset.card_univ] at hpart
  omega

/-- Any Hamming-weight-preserving bijection on `ι → Bool` preserves the joint i.i.d. `Ber(p)`
distribution for every `p ∈ [0, 1]`. -/
theorem map_iidBernoulliPMF_of_bijective_hammingWeight {ι : Type*} [Fintype ι]
    (p : I) {f : (ι → Bool) → (ι → Bool)}
    (hf_bij : Function.Bijective f)
    (hf_wt : ∀ v, hammingWeight (f v) = hammingWeight v) :
    (iidBernoulliPMF ι p).map f = iidBernoulliPMF ι p := by
  ext y
  obtain ⟨x, rfl⟩ := hf_bij.2 y
  rw [PMF.map_apply, tsum_eq_single x]
  · simp only [↓reduceIte, iidBernoulliPMF_apply_eq_pow, hf_wt]
  · intro x' hx'
    have hne : f x ≠ f x' := fun h ↦ hx' (hf_bij.1 h.symm)
    simp only [hne, ↓reduceIte]

/-- A single Fredkin gate preserves the joint i.i.d. `Ber(p)` distribution on 3 wires. -/
theorem fredkinGateVec_preserves_iidBernoulli (p : I) :
    (iidBernoulliPMF (Fin 3) p).map fredkinGateVec = iidBernoulliPMF (Fin 3) p :=
  map_iidBernoulliPMF_of_bijective_hammingWeight p
    fredkinGateVec_bijective fredkinGateVec_hammingWeight

/-- **Consequence of Lemma 2 (`main.tex:874`)**: Every reversible Fredkin circuit preserves
the joint i.i.d. `Ber(p)` distribution across all `W` wires, for all `p ∈ [0, 1]`. -/
theorem evalFredkinCircuit_preserves_iidBernoulli {W : ℕ} (C : FredkinCircuit W) (p : I) :
    (iidBernoulliPMF (Fin W) p).map (evalFredkinCircuit C) =
      iidBernoulliPMF (Fin W) p :=
  map_iidBernoulliPMF_of_bijective_hammingWeight p
    (evalFredkinCircuit_bijective C) (evalFredkinCircuit_hammingWeight C)

/-- Every wire marginal after evaluating a Fredkin circuit on i.i.d. `Ber(p)` inputs
remains `Ber(p)` (`main.tex:771, 874`). -/
theorem evalFredkinCircuit_wire_marginal {W : ℕ} (C : FredkinCircuit W)
    (p : I) (w : Fin W) :
    ((iidBernoulliPMF (Fin W) p).map (evalFredkinCircuit C)).map (fun v ↦ v w) =
      Cslib.Probability.PMF.coin p := by
  rw [evalFredkinCircuit_preserves_iidBernoulli, iidBernoulliPMF,
    Cslib.Probability.PMF.pi_map_eval]

/-- The fair coin parameter `1/2 ∈ [0, 1]`. -/
@[expose] noncomputable def halfUnitInterval : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Every Boolean outcome of `coin halfUnitInterval` has probability `1 / 2`. -/
theorem coin_halfUnitInterval (b : Bool) :
    Cslib.Probability.PMF.coin halfUnitInterval b = ENNReal.ofReal (1 / 2) := by
  cases b
  · simp only [Cslib.Probability.PMF.coin_apply, halfUnitInterval, Bool.false_eq_true, ↓reduceIte]
    norm_num
  · simp only [Cslib.Probability.PMF.coin_apply, halfUnitInterval, ↓reduceIte]

/-- `iidBernoulliPMF ι (1/2)` equals `Cslib.Probability.PMF.uniformOfFintype (ι → Bool)`. -/
theorem iidBernoulliPMF_half_eq_uniformOfFintype (ι : Type*) [Fintype ι] [DecidableEq ι] :
    iidBernoulliPMF ι halfUnitInterval =
      Cslib.Probability.PMF.uniformOfFintype (ι → Bool) := by
  rw [iidBernoulliPMF]
  have h :
      (fun _ : ι ↦ Cslib.Probability.PMF.coin halfUnitInterval) =
        (fun _ : ι ↦ Cslib.Probability.PMF.uniformOfFintype Bool) := by
    funext _
    exact Cslib.Probability.PMF.coin_eq_uniformOfFintype rfl
  rw [h, Cslib.Probability.PMF.pi_uniformOfFintype]

/-- Any Fredkin circuit preserves the uniform distribution on `Fin W → Bool`. -/
theorem evalFredkinCircuit_preserves_uniform {W : ℕ} (C : FredkinCircuit W) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin W → Bool)).map (evalFredkinCircuit C) =
      Cslib.Probability.PMF.uniformOfFintype (Fin W → Bool) := by
  rw [← iidBernoulliPMF_half_eq_uniformOfFintype (Fin W)]
  exact evalFredkinCircuit_preserves_iidBernoulli C halfUnitInterval

/-! ## LSB Steganography on RGB Images (`main.tex:168-182`, Eqs. (1)–(2)) -/

/-- Addressable LSB positions `(r, c, k)` in an `h × w × 3` RGB image (`main.tex:179-182`). -/
abbrev ImagePos (h w : ℕ) := Fin h × Fin w × Fin 3

/-- An `h × w × 3` RGB image with 8-bit channel values in `{0, ..., 255}` (`main.tex:169`). -/
abbrev RgbImage (h w : ℕ) := ImagePos h w → BitVec 8

/-- Total number of addressable LSB positions is `h * w * 3` (`main.tex:180, 427`). -/
theorem imagePos_card (h w : ℕ) : Fintype.card (ImagePos h w) = h * w * 3 := by
  simp only [ImagePos, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Extract the least significant bit of an 8-bit pixel value (`eq:ext`, `main.tex:176`):
`v & 1`. -/
@[expose] def lsbReadByte (v : BitVec 8) : Bool :=
  (v &&& 1#8) != 0#8

/-- Embed a bit into the least significant bit of an 8-bit pixel value (`eq:emb`, `main.tex:173`):
`(v & ¬1) | b`. -/
@[expose] def lsbWriteByte (v : BitVec 8) (b : Bool) : BitVec 8 :=
  (v &&& ~~~1#8) ||| (if b then 1#8 else 0#8)

/-- `lsbReadByte v` equals the lowest bit `v.getLsbD 0` (i.e. `v.toNat % 2 = 1`). -/
theorem lsbReadByte_eq_getLsbD (v : BitVec 8) :
    lsbReadByte v = v.getLsbD 0 := by
  unfold lsbReadByte
  cases hv : v.getLsbD 0
  · have hzero : v &&& 1#8 = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi : i = 0
      · subst hi; rw [hv, Bool.false_and]
      · simp only [BitVec.getLsbD_one, hi, decide_false, Bool.and_false]
    rw [hzero, bne_self_eq_false]
  · have hne : v &&& 1#8 ≠ 0#8 := by
      intro h
      have h0 := congrArg (fun x : BitVec 8 ↦ x.getLsbD 0) h
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hv, BitVec.getLsbD_one] at h0
      exact Bool.noConfusion h0
    exact bne_iff_ne.mpr hne

/-- The `i`-th bit (for `i < 8`) of `lsbWriteByte v b` is `b` at `i = 0` and `v.getLsbD i`
for `i ≠ 0`. -/
theorem lsbWriteByte_getLsbD (v : BitVec 8) (b : Bool) {i : ℕ} (hi8 : i < 8) :
    (lsbWriteByte v b).getLsbD i = if i = 0 then b else v.getLsbD i := by
  unfold lsbWriteByte
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_one]
    cases b <;> cases v.getLsbD 0 <;> rfl
  · simp only [hi, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi8, decide_true, BitVec.getLsbD_one, decide_false]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
      cases v.getLsbD i <;> rfl
    · simp only [↓reduceIte, BitVec.getLsbD_one, hi, decide_false]
      cases v.getLsbD i <;> rfl

/-- Reading back an embedded LSB recovers the written bit. -/
@[simp] theorem lsbReadByte_lsbWriteByte (v : BitVec 8) (b : Bool) :
    lsbReadByte (lsbWriteByte v b) = b := by
  rw [lsbReadByte_eq_getLsbD, lsbWriteByte_getLsbD v b (by decide)]
  rfl

/-- Writing a pixel's own LSB leaves the pixel unchanged. -/
@[simp] theorem lsbWriteByte_lsbReadByte (v : BitVec 8) :
    lsbWriteByte v (lsbReadByte v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [lsbWriteByte_getLsbD v _ hi, lsbReadByte_eq_getLsbD]
  split_ifs with h0
  · subst h0; rfl
  · rfl

/-- Overwriting the LSB twice keeps only the second bit. -/
@[simp] theorem lsbWriteByte_lsbWriteByte (v : BitVec 8) (b₁ b₂ : Bool) :
    lsbWriteByte (lsbWriteByte v b₁) b₂ = lsbWriteByte v b₂ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [lsbWriteByte_getLsbD _ _ hi, lsbWriteByte_getLsbD _ _ hi, lsbWriteByte_getLsbD _ _ hi]
  split_ifs <;> rfl

/-- Exact integer value of `lsbWriteByte v b`: `2 * (v.toNat / 2) + b.toNat`. -/
theorem lsbWriteByte_toNat (v : BitVec 8) (b : Bool) :
    (lsbWriteByte v b).toNat = 2 * (v.toNat / 2) + b.toNat := by
  have hmod : 2 * (v.toNat / 2) + b.toNat < 2 ^ 8 := by
    have hv := v.isLt
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have heq : lsbWriteByte v b = BitVec.ofNat 8 (2 * (v.toNat / 2) + b.toNat) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi8
    rw [lsbWriteByte_getLsbD v b hi8, BitVec.getLsbD_ofNat]
    by_cases hi : i = 0
    · subst hi
      have h08 : decide (0 < 8) = true := rfl
      simp only [↓reduceIte, h08, Bool.true_and, Nat.testBit_zero]
      cases b
      · simp only [Bool.toNat_false, add_zero, Nat.mul_mod_right, Bool.false_eq]
        decide
      · simp only [Bool.toNat_true, Nat.mul_add_mod_self_left, Nat.one_mod]
        rfl
    · simp only [hi, ↓reduceIte, hi8, decide_true, Bool.true_and]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [Nat.testBit_succ]
      have hdiv : (2 * (v.toNat / 2) + b.toNat) / 2 = v.toNat / 2 := by
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      rw [hdiv, ← Nat.testBit_succ]
      rfl
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod]

/-- **Visual imperceptibility bound (`main.tex:491`)**:
LSB modification changes each pixel channel value by at most `± 1`. -/
theorem lsbWriteByte_diff_le_one (v : BitVec 8) (b : Bool) :
    |((lsbWriteByte v b).toNat : ℤ) - (v.toNat : ℤ)| ≤ 1 := by
  rw [lsbWriteByte_toNat, abs_le]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> constructor <;> omega

/-- Extract the LSB at position `p` of an RGB image (`eq:ext`, `main.tex:176, 429`). -/
@[expose] def imageRead {h w : ℕ} (img : RgbImage h w) (p : ImagePos h w) : Bool :=
  lsbReadByte (img p)

/-- Embed bit `b` into the LSB at position `p` of an RGB image (`eq:emb`, `main.tex:173, 431`). -/
@[expose] def imageWrite {h w : ℕ} (img : RgbImage h w) (p : ImagePos h w) (b : Bool) :
    RgbImage h w :=
  Function.update img p (lsbWriteByte (img p) b)

/-- Read-after-write at the same position returns the written bit. -/
@[simp] theorem imageRead_imageWrite_same {h w : ℕ} (img : RgbImage h w) (p : ImagePos h w)
    (b : Bool) :
    imageRead (imageWrite img p b) p = b := by
  simp only [imageRead, imageWrite, Function.update_self, lsbReadByte_lsbWriteByte]

/-- Writing at position `p` leaves all other positions `q ≠ p` unchanged. -/
@[simp] theorem imageRead_imageWrite_ne {h w : ℕ} (img : RgbImage h w) {p q : ImagePos h w}
    (hpq : q ≠ p) (b : Bool) :
    imageRead (imageWrite img p b) q = imageRead img q := by
  simp only [imageRead, imageWrite, Function.update_of_ne hpq]

/-- Pointwise LSB overwrite across all image positions reads back the written bit map. -/
theorem imageRead_lsbWriteByte_map {h w : ℕ} (img : RgbImage h w) (f : ImagePos h w → Bool)
    (p : ImagePos h w) :
    imageRead (fun q ↦ lsbWriteByte (img q) (f q)) p = f p := by
  simp only [imageRead, lsbReadByte_lsbWriteByte]

end Papers.arxiv_2605_01985

end
