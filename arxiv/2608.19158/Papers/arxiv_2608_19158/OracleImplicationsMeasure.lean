module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.BennettGill
public import Papers.arxiv_2608_19158.OracleRestrict

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.ProductMeasure

/-!
# Random-Oracle Measure, Patching, and Cylinder Boosting Machinery

This module provides the measure-theoretic and patching infrastructure for the random-oracle
implications of `oracle-implications.tex` in `arXiv:2608.19158` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. Countable enumerations of `UniformOracleCircuitFamily` and `UniformQNCOracleFamily` circuits.
2. Finite-support projection from `randomOracleMeasure` to `Fin (2 ^ (m + 1) - 1) → Bool` and
   measurability of `LayeredOracleCircuit.acceptProb`.
3. Finite-atom patching of uniform oracle circuit families (`restrictUniformFamily`,
   `restrictUniformQNCFamily`) and strict oracle PPT programs (`patchOracleProg`).
4. Generic cylinder-atom measure-1 boosting (`randomOracleMeasure_eq_one_of_cylinder_boost`) and
   finite-Markov expectation bound (`randomOracleMeasure_unifProbPred_gt_le`).

## Main definitions

* `Papers.arxiv_2608_19158.patchOfAtom`, `flipAtom`: finite cylinder-atom patch and measure-
  preserving oracle bijection.
* `Papers.arxiv_2608_19158.restrictUniformFamily`, `restrictUniformQNCFamily`,
  `patchOracleProg`: patched families and oracle PPT programs.

## Main results

* `Papers.arxiv_2608_19158.countable_uniformOracleCircuitFamily_circuits`,
  `Papers.arxiv_2608_19158.countable_uniformQNCOracleFamily_circuits`.
* `Papers.arxiv_2608_19158.randomOracleMeasure_preimage_oracleFinVec`,
  `Papers.arxiv_2608_19158.measurable_layeredOracleCircuit_acceptProb`.
* `Papers.arxiv_2608_19158.measurePreserving_flipAtom`,
  `Papers.arxiv_2608_19158.isOraclePPTOn_patchOracleProg`,
  `Papers.arxiv_2608_19158.oracleAcceptProb_patchOracleProg`.
* `Papers.arxiv_2608_19158.randomOracleMeasure_eq_one_of_cylinder_boost`,
  `Papers.arxiv_2608_19158.randomOracleMeasure_unifProbPred_gt_le`.
-/

public section

open scoped BigOperators ENNReal MeasureTheory
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open MeasureTheory ProbabilityTheory Turing Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Countable Enumeration of Uniform Quantum Oracle Circuit Families -/

private structure DetTMCode where
  k : ℕ
  q : ℕ
  q0 : Fin q
  tr : Fin q → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool (Fin q)

private def DetTMCode.toTM (code : DetTMCode) : MultiTapeTM code.k Bool (Fin code.q) :=
  MultiTapeTM.ofTr code.q0 code.tr

private instance instFiniteTuringActionFin (k q : ℕ) :
    Finite (Turing.Action k Bool (Fin q)) := by
  let g : Turing.Action k Bool (Fin q) →
      SignType × (Fin k → Option (Option Bool) × SignType) × Option Bool × Option (Fin q) :=
    fun a ↦ (a.inputTape, a.workTapes, a.output, a.state)
  have hg : Function.Injective g := by
    intro a b hab
    rcases a with ⟨it₁, wt₁, out₁, st₁⟩
    rcases b with ⟨it₂, wt₂, out₂, st₂⟩
    simp only [g, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl, rfl, rfl⟩; rfl
  exact Finite.of_injective g hg

private instance instCountableDetTMCode : Countable DetTMCode := by
  classical
  have hfin : ∀ k q : ℕ,
      Finite (Fin q ×
        ((Fin q × Option Bool × (Fin k → Option Bool)) → Turing.Action k Bool (Fin q))) := by
    intro k q
    let Dom := Fin q × Option Bool × (Fin k → Option Bool)
    have hact : Fintype (Turing.Action k Bool (Fin q)) := Fintype.ofFinite _
    have hfun : Fintype (Dom → Turing.Action k Bool (Fin q)) :=
      @Pi.instFintype Dom (fun _ ↦ Turing.Action k Bool (Fin q))
        (Classical.decEq Dom) inferInstance (fun _ ↦ hact)
    exact (@instFintypeProd (Fin q) (Dom → Turing.Action k Bool (Fin q)) inferInstance hfun).finite
  let f : DetTMCode → (k : ℕ) × (q : ℕ) ×
      (Fin q × ((Fin q × Option Bool × (Fin k → Option Bool)) → Turing.Action k Bool (Fin q))) :=
    fun c ↦ ⟨c.k, c.q, (c.q0, fun d ↦ c.tr d.1 d.2.1 d.2.2)⟩
  have hf : Function.Injective f := by
    intro a b h
    rcases a with ⟨k₁, q₁, q0₁, tr₁⟩
    rcases b with ⟨k₂, q₂, q0₂, tr₂⟩
    simp only [f, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h⟩
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h⟩
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, htr⟩
    congr 1
    funext s inp work
    exact congrFun htr (s, inp, work)
  have : ∀ k q : ℕ, Countable
      (Fin q × ((Fin q × Option Bool × (Fin k → Option Bool)) → Turing.Action k Bool (Fin q))) :=
    fun k q ↦ @Finite.to_countable _ (hfin k q)
  exact Function.Injective.countable hf

private lemma exists_detTMCode_computes {α β : Type*} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ code : DetTMCode, ∀ a, code.toTM.Computes (encIn a) (encOut (f a)) := by
  obtain ⟨_, _, _, _, k, State, hfin, tm, htm⟩ := hf
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin State
  let code : DetTMCode :=
    { k := k
      q := q
      q0 := e tm.q₀
      tr := fun s inp work ↦
        let a := tm.tr (e.symm s) inp work
        { a with state := a.state.map e } }
  refine ⟨code, fun a ↦ ?_⟩
  obtain ⟨u, hhalt, hout⟩ := (htm a).1
  have hrun : ∀ t : ℕ,
      code.toTM.runFrom (code.toTM.initCfg (encIn a)) t =
        (tm.runFrom (tm.initCfg (encIn a)) t).mapState (Option.map e) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [MultiTapeTM.runFrom, MultiTapeTM.runFrom, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      change code.toTM.step (code.toTM.runFrom (code.toTM.initCfg (encIn a)) t) =
        (tm.step (tm.runFrom (tm.initCfg (encIn a)) t)).mapState (Option.map e)
      rw [ih]
      set cfg := tm.runFrom (tm.initCfg (encIn a)) t
      cases hst : cfg.state with
      | none =>
        have hst' : (cfg.mapState (Option.map e)).state = none := by
          simp [Turing.Cfg.mapState, hst]
        rw [MultiTapeTM.step_of_halt hst, MultiTapeTM.step_of_halt hst']
      | some s =>
        have hst' : (cfg.mapState (Option.map e)).state = some (e s) := by
          simp [Turing.Cfg.mapState, hst]
        rw [MultiTapeTM.step_of_state hst, MultiTapeTM.step_of_state hst']
        have hinp : (cfg.mapState (Option.map e)).inputSymbol = cfg.inputSymbol := rfl
        have hwork : (cfg.mapState (Option.map e)).workTapeSymbols = cfg.workTapeSymbols := rfl
        rw [hinp, hwork]
        dsimp only [DetTMCode.toTM, code]
        rw [MultiTapeTM.tr_ofTr]
        simp only [e.symm_apply_apply]
        rfl
  refine ⟨u, ?_, ?_⟩
  · rw [hrun u]
    change (tm.runFrom (tm.initCfg (encIn a)) u).state.map e = none
    have hst : (tm.runFrom (tm.initCfg (encIn a)) u).state = none := hhalt
    rw [hst]; rfl
  · rw [hrun u]
    exact hout

private lemma detTMCode_computes_unique {code : DetTMCode} {inp out₁ out₂ : List Bool}
    (h1 : code.toTM.Computes inp out₁) (h2 : code.toTM.Computes inp out₂) :
    out₁ = out₂ := by
  obtain ⟨u₁, hh₁, ho₁⟩ := h1
  obtain ⟨u₂, hh₂, ho₂⟩ := h2
  rcases le_total u₁ u₂ with hle | hle
  · have heq := MultiTapeTM.runFrom_eq_of_halt code.toTM (code.toTM.initCfg inp) hle hh₁
    rw [← ho₁, ← ho₂, heq]
  · have heq := MultiTapeTM.runFrom_eq_of_halt code.toTM (code.toTM.initCfg inp) hle hh₂
    rw [← ho₁, ← ho₂, heq]

/-- The set of circuit sequences realized by polynomial-time uniform oracle circuit families is
countable. -/
theorem countable_uniformOracleCircuitFamily_circuits :
    Set.Countable
      {f : ℕ → LayeredOracleCircuit | ∃ F : UniformOracleCircuitFamily, F.circuit = f} := by
  let S := {f : ℕ → LayeredOracleCircuit | ∃ F : UniformOracleCircuitFamily, F.circuit = f}
  have hcode : ∀ x : S, ∃ code : DetTMCode,
      ∀ n, code.toTM.Computes (encUnary n) (encLayeredOracleCircuit (x.1 n)) := fun ⟨f, F, hF⟩ ↦
    exists_detTMCode_computes (hF ▸ F.computableInPolyTime_circuit)
  choose g hg using hcode
  have hginj : Function.Injective g := fun x y hxy ↦ by
    apply Subtype.ext
    funext n
    have h1 := hg x n
    rw [hxy] at h1
    exact encLayeredOracleCircuit.injective (detTMCode_computes_unique h1 (hg y n))
  exact Set.countable_coe_iff.mp (Function.Injective.countable hginj)

/-- The set of circuit sequences realized by polynomial-time uniform polylog-depth oracle circuit
families is countable. -/
theorem countable_uniformQNCOracleFamily_circuits :
    Set.Countable
      {f : ℕ → LayeredOracleCircuit | ∃ F : UniformQNCOracleFamily, F.circuit = f} :=
  countable_uniformOracleCircuitFamily_circuits.mono fun _ h ↦ by
    rcases h with ⟨F, hF⟩
    exact ⟨F.toUniformOracleCircuitFamily, hF⟩

/-! ### Part 2: Projection from `randomOracleMeasure` to `Fin (2 ^ (m + 1) - 1) → Bool` -/

private lemma card_wordsOfLenLe (m : ℕ) : (wordsOfLenLe m).card = 2 ^ (m + 1) - 1 := by
  have heq : wordsOfLenLe m = Finset.univ.image (queryWordOfFin m) := by
    ext w
    rw [mem_wordsOfLenLe_iff, Finset.mem_image]
    constructor
    · intro hw
      have h1 := encodeQueryNat_pos w
      have h2 := encodeQueryNat_lt_of_length_le hw
      refine ⟨⟨encodeQueryNat w - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hdec := decodeQueryNat_succ_eq_some m ⟨encodeQueryNat w - 1, by omega⟩
      have hval : (⟨encodeQueryNat w - 1, by omega⟩ : Fin (2 ^ (m + 1) - 1)).val + 1 =
          encodeQueryNat w := by dsimp; omega
      rw [hval, decodeQueryNat_encodeQueryNat] at hdec
      exact Option.some.inj hdec |>.symm
    · rintro ⟨i, _, rfl⟩
      exact length_queryWordOfFin_le m i
  rw [heq, Finset.card_image_of_injective _ (queryWordOfFin_injective m), Finset.card_univ,
    Fintype.card_fin]

private lemma measurable_oracleFinVec (m : ℕ) : Measurable (oracleFinVec m) := by
  rw [measurable_pi_iff]
  intro i
  have heq : (fun O : Oracle ↦ oracleFinVec m O i) = fun O : Oracle ↦ O (queryWordOfFin m i) := by
    funext O; exact oracleFinVec_apply m O i
  rw [heq]
  exact measurable_pi_apply (X := fun _ : List Bool ↦ Bool) (queryWordOfFin m i)

private lemma randomOracleMeasure_oracleFinVec_eq (m : ℕ)
    (y : Fin (2 ^ (m + 1) - 1) → Bool) :
    randomOracleMeasure {O : Oracle | oracleFinVec m O = y} =
      ((2 : ℝ≥0∞)⁻¹) ^ (2 ^ (m + 1) - 1) := by
  let v : wordsOfLenLe m → Bool := fun w ↦
    y ⟨encodeQueryNat w.1 - 1, by
      have hw : w.1.length ≤ m := mem_wordsOfLenLe_iff.mp w.2
      have h1 := encodeQueryNat_pos w.1
      have h2 := encodeQueryNat_lt_of_length_le hw
      omega⟩
  have hset : {O : Oracle | oracleFinVec m O = y} = cylinderAtom (wordsOfLenLe m) v := by
    ext O
    simp only [Set.mem_ofPred_eq, mem_cylinderAtom_iff, funext_iff]
    constructor
    · intro h ⟨w, hw⟩
      have hw' : w.length ≤ m := mem_wordsOfLenLe_iff.mp hw
      have h1 := encodeQueryNat_pos w
      have h2 := encodeQueryNat_lt_of_length_le hw'
      set i : Fin (2 ^ (m + 1) - 1) := ⟨encodeQueryNat w - 1, by omega⟩
      have hqi : queryWordOfFin m i = w := by
        have hdec := decodeQueryNat_succ_eq_some m i
        have hval : i.val + 1 = encodeQueryNat w := by dsimp only [i]; omega
        rw [hval, decodeQueryNat_encodeQueryNat] at hdec
        exact (Option.some.inj hdec).symm
      change O w = y i
      have hi := h i
      rw [oracleFinVec_apply, hqi] at hi
      exact hi
    · intro h i
      have hmem : queryWordOfFin m i ∈ wordsOfLenLe m :=
        mem_wordsOfLenLe_iff.mpr (length_queryWordOfFin_le m i)
      have hi := h ⟨queryWordOfFin m i, hmem⟩
      change O (queryWordOfFin m i) = y ⟨encodeQueryNat (queryWordOfFin m i) - 1, _⟩ at hi
      rw [oracleFinVec_apply, hi]
      congr 1; apply Fin.ext; dsimp only; rw [encodeQueryNat_queryWordOfFin]; omega
  rw [hset, randomOracleMeasure_cylinderAtom, card_wordsOfLenLe]

/-- Pushing `randomOracleMeasure` forward along `oracleFinVec m` yields the uniform distribution
on `Fin (2 ^ (m + 1) - 1) → Bool`. -/
theorem randomOracleMeasure_preimage_oracleFinVec (m : ℕ)
    (B : Set (Fin (2 ^ (m + 1) - 1) → Bool)) :
    randomOracleMeasure {O : Oracle | oracleFinVec m O ∈ B} =
      ENNReal.ofReal (unifProbPred (fun y : Fin (2 ^ (m + 1) - 1) → Bool ↦ y ∈ B)) := by
  classical
  have hpart : {O : Oracle | oracleFinVec m O ∈ B} =
      ⋃ y ∈ Finset.univ.filter (fun y : Fin (2 ^ (m + 1) - 1) → Bool ↦ y ∈ B),
        {O : Oracle | oracleFinVec m O = y} := by
    ext O; simp
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ.filter fun y : Fin (2 ^ (m + 1) - 1) → Bool ↦ y ∈ B) :
        Set (Fin (2 ^ (m + 1) - 1) → Bool))
      (fun y ↦ {O : Oracle | oracleFinVec m O = y}) := by
    intro y₁ _ y₂ _ hne
    change Disjoint {O : Oracle | oracleFinVec m O = y₁} {O : Oracle | oracleFinVec m O = y₂}
    rw [Set.disjoint_left]
    intro O h1 h2
    exact hne (h1.symm.trans h2)
  have hmeas_eq : ∀ y : Fin (2 ^ (m + 1) - 1) → Bool,
      MeasurableSet {O : Oracle | oracleFinVec m O = y} := fun y ↦
    (measurable_oracleFinVec m) (measurableSet_singleton y)
  rw [hpart, measure_biUnion_finset hdisj (fun y _ ↦ hmeas_eq y)]
  simp_rw [randomOracleMeasure_oracleFinVec_eq]
  rw [Finset.sum_const, nsmul_eq_mul, unifProbPred_eq_unifProb, unifProb_eq_card_div,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

/-- `O ↦ C.acceptProb O x` is measurable with respect to `randomOracleMeasure` for any well-formed
layered oracle circuit `C`. -/
theorem measurable_layeredOracleCircuit_acceptProb {C : LayeredOracleCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) :
    Measurable (fun O : Oracle ↦ C.acceptProb O x) := by
  have heq : (fun O : Oracle ↦ C.acceptProb O x) =
      (fun y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool ↦
        (C.toParallelQuantumAlg x).acceptProb y) ∘ oracleFinVec C.queryWidth := by
    funext O
    exact (C.toParallelQuantumAlg_acceptProb hC O x).symm
  rw [heq]
  exact (measurable_of_finite _).comp (measurable_oracleFinVec C.queryWidth)

/-! ### Part 3: Finite-Atom Patching of Uniform Families and Oracle PPT Programs -/

/-- Canonical duplicate-free restriction list encoding the finite cylinder atom `(S, v)`. -/
noncomputable def patchOfAtom (S : Finset (List Bool)) (v : S → Bool) :
    List (List Bool × Bool) :=
  S.toList.map fun w ↦ if h : w ∈ S then (w, v ⟨w, h⟩) else (w, false)

lemma nodup_patchOfAtom (S : Finset (List Bool)) (v : S → Bool) :
    ((patchOfAtom S v).map Prod.fst).Nodup := by
  have hmap : (patchOfAtom S v).map Prod.fst = S.toList := by
    unfold patchOfAtom
    rw [List.map_map]
    calc S.toList.map (Prod.fst ∘ fun w ↦ if h : w ∈ S then (w, v ⟨w, h⟩) else (w, false))
        = S.toList.map id := List.map_congr_left fun w hw ↦ by simp [Finset.mem_toList.mp hw]
      _ = S.toList := List.map_id _
  rw [hmap]
  exact S.nodup_toList

lemma restrictOracleList_patchOfAtom (S : Finset (List Bool)) (v : S → Bool)
    (O : Oracle) (w : List Bool) :
    restrictOracleList (patchOfAtom S v) O w = if h : w ∈ S then v ⟨w, h⟩ else O w := by
  simp only [restrictOracleList_apply]
  by_cases hw : w ∈ S
  · simp only [hw, ↓reduceDIte]
    have hmem : (w, v ⟨w, hw⟩) ∈ patchOfAtom S v := by
      unfold patchOfAtom
      exact List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, by simp [hw]⟩
    cases hf : (patchOfAtom S v).find? (fun p ↦ p.1 == w) with
    | none =>
      exfalso; have := List.find?_eq_none.mp hf (w, v ⟨w, hw⟩) hmem; simp at this
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hf
      have he_sat := List.find?_some hf
      have he_eq : e.1 = w := beq_iff_eq.mp he_sat
      unfold patchOfAtom at he_mem
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp he_mem
      have hw'S : w' ∈ S := Finset.mem_toList.mp hw'
      simp only [hw'S, ↓reduceDIte] at he_eq ⊢
      subst he_eq; rfl
  · simp only [hw, ↓reduceDIte]
    have hnone : (patchOfAtom S v).find? (fun p ↦ p.1 == w) = none := by
      rw [List.find?_eq_none]
      intro e he
      unfold patchOfAtom at he
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp he
      have hw'S : w' ∈ S := Finset.mem_toList.mp hw'
      simp only [hw'S, ↓reduceDIte]
      intro heq
      have hww' : w' = w := beq_iff_eq.mp heq
      subst hww'; exact hw hw'S
    rw [hnone]

/-- Measure-preserving oracle involution mapping `cylinderAtom S v` onto `cylinderAtom S u`. -/
def flipAtom (S : Finset (List Bool)) (v u : S → Bool) (O : Oracle) : Oracle :=
  fun w ↦ if h : w ∈ S then (if u ⟨w, h⟩ = v ⟨w, h⟩ then O w else !O w) else O w

lemma flipAtom_preimage_cylinderAtom (S : Finset (List Bool)) (v u : S → Bool) :
    flipAtom S v u ⁻¹' cylinderAtom S u = cylinderAtom S v := by
  ext O
  simp only [Set.mem_preimage, mem_cylinderAtom_iff, funext_iff]
  refine forall_congr' fun w ↦ ?_
  change flipAtom S v u O w.1 = u w ↔ O w.1 = v w
  simp only [flipAtom, w.2, ↓reduceDIte]
  cases hu : u w <;> cases hv : v w <;> cases hO : O w.1 <;> simp

lemma restrictOracleList_patchOfAtom_flipAtom (S : Finset (List Bool)) (v u : S → Bool)
    {O : Oracle} (hO : O ∈ cylinderAtom S v) :
    restrictOracleList (patchOfAtom S u) O = flipAtom S v u O ∧
    restrictOracleList (patchOfAtom S v) (flipAtom S v u O) = O := by
  have hOv : ∀ w : S, O w.1 = v w := fun w ↦ congrFun (mem_cylinderAtom_iff.mp hO) w
  constructor <;> funext w
  · rw [restrictOracleList_patchOfAtom]; unfold flipAtom
    split_ifs with hw huv
    · rw [hOv ⟨w, hw⟩, huv]
    · rw [hOv ⟨w, hw⟩]; cases hv : v ⟨w, hw⟩ <;> cases hu : u ⟨w, hw⟩ <;> simp_all
    · rfl
  · rw [restrictOracleList_patchOfAtom]; unfold flipAtom
    split_ifs with hw
    · exact (hOv ⟨w, hw⟩).symm
    · rfl

lemma measurePreserving_flipAtom (S : Finset (List Bool)) (v u : S → Bool) :
    MeasurePreserving (flipAtom S v u) randomOracleMeasure randomOracleMeasure := by
  classical
  let f : List Bool → Bool → Bool := fun w b ↦
    if h : w ∈ S then (if u ⟨w, h⟩ = v ⟨w, h⟩ then b else !b) else b
  have hmeas : Measurable (flipAtom S v u) := by
    rw [measurable_pi_iff]
    intro w
    exact (measurable_of_finite (f w)).comp
      (measurable_pi_apply (X := fun _ : List Bool ↦ Bool) w)
  refine ⟨hmeas, ?_⟩
  refine MeasureTheory.ext_of_generate_finite
    (measurableCylinders (fun _ : List Bool ↦ Bool))
    (generateFrom_measurableCylinders (α := fun _ : List Bool ↦ Bool)).symm
    isPiSystem_measurableCylinders (fun C hC ↦ ?_) (by simp [Measure.map_apply hmeas])
  rw [Measure.map_apply hmeas (MeasurableSet.of_mem_measurableCylinders hC)]
  obtain ⟨T, U, _, rfl⟩ := (mem_measurableCylinders C).mp hC
  let T' : Finset (List Bool) := T ∪ S
  let U' : Finset (T' → Bool) :=
    Finset.univ.filter fun w : T' → Bool ↦
      (fun t : T ↦ w ⟨t.1, Finset.mem_union_left S t.2⟩) ∈ U
  have hcyl_eq : cylinder T U = ⋃ w ∈ U', cylinderAtom T' w := by
    ext O
    simp only [cylinder, Set.mem_preimage, Set.mem_iUnion, mem_cylinderAtom_iff, U',
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hO
      exact ⟨T'.restrict O, hO, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw
  have hflip_atom : ∀ w : T' → Bool,
      flipAtom S v u ⁻¹' cylinderAtom T' w =
        cylinderAtom T' (fun t : T' ↦ f t.1 (w t)) := fun w ↦ by
    ext O
    simp only [Set.mem_preimage, mem_cylinderAtom_iff, funext_iff]
    refine forall_congr' fun t ↦ ?_
    change f t.1 (O t.1) = w t ↔ O t.1 = f t.1 (w t)
    dsimp only [f]
    split_ifs <;> cases h1 : O t.1 <;> cases h2 : w t <;> simp
  have hdisj : Set.PairwiseDisjoint (U' : Set (T' → Bool)) (cylinderAtom T') := by
    intro w₁ _ w₂ _ hne
    change Disjoint (cylinderAtom T' w₁) (cylinderAtom T' w₂)
    rw [Set.disjoint_left]
    intro O h1 h2
    exact hne ((mem_cylinderAtom_iff.mp h1).symm.trans (mem_cylinderAtom_iff.mp h2))
  have hdisj_pre : Set.PairwiseDisjoint (U' : Set (T' → Bool))
      (fun w ↦ flipAtom S v u ⁻¹' cylinderAtom T' w) := fun w₁ h1 w₂ h2 hne ↦
    (hdisj h1 h2 hne).preimage _
  rw [hcyl_eq, Set.preimage_iUnion₂,
    measure_biUnion_finset hdisj_pre
      (fun w _ ↦ hmeas (measurableSet_cylinderAtom T' w)),
    measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_cylinderAtom T' w)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hflip_atom w, randomOracleMeasure_cylinderAtom, randomOracleMeasure_cylinderAtom]

/-- Restrict every circuit in a `UniformOracleCircuitFamily` by a fixed finite oracle patch. -/
def restrictUniformFamily (F : UniformOracleCircuitFamily) (patch : List (List Bool × Bool)) :
    UniformOracleCircuitFamily where
  circuit n := restrictCircuit (F.circuit n) patch
  computableInPolyTime_circuit :=
    (computableInPolyTime_restrictCircuit.comp
      (F.computableInPolyTime_circuit.prod (ComputableInPolyTime.const patch))).of_enc_eq
      fun _ ↦ rfl
  wellFormed n := wellFormed_restrictCircuit (F.wellFormed n) patch

lemma acceptProb_restrictUniformFamily (F : UniformOracleCircuitFamily)
    {patch : List (List Bool × Bool)} (hnd : (patch.map Prod.fst).Nodup)
    (O : Oracle) (x : List Bool) :
    (restrictUniformFamily F patch).acceptProb O x =
      F.acceptProb (restrictOracleList patch O) x := by
  rw [UniformOracleCircuitFamily.acceptProb_eq, UniformOracleCircuitFamily.acceptProb_eq]
  exact acceptProb_restrictCircuit (F.wellFormed x.length) hnd O

private lemma clog2_pow_le' (a k : ℕ) : Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a := by
  rw [Nat.clog_le_iff_le_pow one_lt_two, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two a) k

/-- Restrict every circuit in a `UniformQNCOracleFamily` by a fixed finite oracle patch, preserving
polylogarithmic depth. -/
def restrictUniformQNCFamily (F : UniformQNCOracleFamily) (patch : List (List Bool × Bool)) :
    UniformQNCOracleFamily where
  toUniformOracleCircuitFamily := restrictUniformFamily F.toUniformOracleCircuitFamily patch
  polylog_depth := by
    obtain ⟨c₁, c₂, hD⟩ := F.polylog_depth
    have hq_pt : ComputableInPolyTime (fun n ↦ (F.circuit n).queryWidth) encUnary encUnary := by
      have hq : ComputableInPolyTime LayeredOracleCircuit.queryWidth encLayeredOracleCircuit
          encUnary := by fun_prop
      exact hq.comp F.computableInPolyTime_circuit
    obtain ⟨p, hp, hle⟩ := hq_pt.polyBounded_length
    obtain ⟨cm, dm, hcm⟩ := Cslib.polynomiallyBounded_iff_le.mp hp
    have hm_le : ∀ n, (F.circuit n).queryWidth ≤ cm * (n + 1) ^ dm := fun n ↦ by
      have := (hle n).trans (hcm (encUnary n).length)
      simpa [encUnary_apply, List.length_replicate] using this
    let A := cm + dm + 2
    let Ck := 6 * Nat.clog 2 (patch.length + 1) + 4 * A + 29
    refine ⟨c₁ * Ck, c₂ + 1, fun n ↦ ?_⟩
    set L := Nat.clog 2 (n + 2)
    have hL1 : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
    have hm2 : (F.circuit n).queryWidth + 2 ≤ (n + 2) ^ A := by
      have h1 : cm + 2 ≤ (n + 2) ^ (cm + 2) :=
        (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) _)
      have h2 : (n + 1) ^ dm ≤ (n + 2) ^ dm := Nat.pow_le_pow_left (by omega) dm
      have hpos : 1 ≤ (n + 2) ^ dm := Nat.one_le_pow _ _ (by omega)
      have h3 : (F.circuit n).queryWidth + 2 ≤ (cm + 2) * (n + 2) ^ dm := by
        have := hm_le n
        have hmul : cm * (n + 1) ^ dm ≤ cm * (n + 2) ^ dm := Nat.mul_le_mul_left _ h2
        nlinarith
      calc (F.circuit n).queryWidth + 2
          ≤ (cm + 2) * (n + 2) ^ dm := h3
        _ ≤ (n + 2) ^ (cm + 2) * (n + 2) ^ dm := Nat.mul_le_mul_right _ h1
        _ = (n + 2) ^ A := by rw [← pow_add]; congr 1; dsimp only [A]; omega
    have hclog_m : Nat.clog 2 ((F.circuit n).queryWidth + 2) ≤ A * L :=
      (Nat.clog_mono_right 2 hm2).trans (clog2_pow_le' (n + 2) A)
    have hqr : (F.circuit n).queryRounds ≤ (F.circuit n).depth := by
      rw [LayeredOracleCircuit.queryRounds_eq, LayeredOracleCircuit.depth_eq]
      exact List.countP_le_length
    have hstep := depth_restrictCircuit_le (F.circuit n) patch
    have hfactor : 6 * Nat.clog 2 (patch.length + 1) +
        4 * Nat.clog 2 ((F.circuit n).queryWidth + 2) + 28 + 1 ≤ Ck * L := by
      dsimp only [Ck]; nlinarith
    have hdepth : (restrictCircuit (F.circuit n) patch).depth ≤ (F.circuit n).depth * (Ck * L) := by
      calc (restrictCircuit (F.circuit n) patch).depth
          ≤ (F.circuit n).depth + (F.circuit n).depth *
              (6 * Nat.clog 2 (patch.length + 1) +
                4 * Nat.clog 2 ((F.circuit n).queryWidth + 2) + 28) :=
            hstep.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hqr) _)
        _ = (F.circuit n).depth *
              (6 * Nat.clog 2 (patch.length + 1) +
                4 * Nat.clog 2 ((F.circuit n).queryWidth + 2) + 28 + 1) := by ring
        _ ≤ (F.circuit n).depth * (Ck * L) := Nat.mul_le_mul_left _ hfactor
    calc (restrictCircuit (F.circuit n) patch).depth
        ≤ (F.circuit n).depth * (Ck * L) := hdepth
      _ ≤ (c₁ * L ^ c₂) * (Ck * L) := Nat.mul_le_mul_right _ (hD n)
      _ = c₁ * Ck * L ^ (c₂ + 1) := by rw [pow_succ]; ring

/-- Acceptance probability of `restrictUniformQNCFamily F patch` equals `F.acceptProb` on the
patched oracle `restrictOracleList patch O`. -/
lemma acceptProb_restrictUniformQNCFamily (F : UniformQNCOracleFamily)
    {patch : List (List Bool × Bool)} (hnd : (patch.map Prod.fst).Nodup) (O : Oracle)
    (x : List Bool) :
    (restrictUniformQNCFamily F patch).acceptProb O x =
      F.acceptProb (restrictOracleList patch O) x :=
  acceptProb_restrictUniformFamily F.toUniformOracleCircuitFamily hnd O x

/-- Intercept oracle queries using a fixed finite patch `patch`, forwarding misses to the external
oracle and keeping at most one reply bit. -/
noncomputable def patchOracleHandler (patch : List (List Bool × Bool)) (q : Unit × List Bool) :
    WordOracleComp Unit (List Bool) :=
  match patch.find? (fun e ↦ e.1 == q.2) with
  | some e => pure [e.2]
  | none => List.take 1 <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) q

/-- Wrap a strict oracle PPT program `M` so its oracle queries are intercepted by `patch`. -/
noncomputable def patchOracleProg (patch : List (List Bool × Bool))
    (M : List Bool → WordOracleComp Unit Bool) (x : List Bool) : WordOracleComp Unit Bool :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun n ↦ ProbOracleComp.sample (ProbComp.unifFin n))
      (patchOracleHandler patch))
    (M x)

lemma isOraclePPTOn_patchOracleProg (patch : List (List Bool × Bool))
    {M : List Bool → WordOracleComp Unit Bool}
    (hM : IsOraclePPTOn (Operation := Unit) encBits encBool M) :
    IsOraclePPTOn (Operation := Unit) encBits encBool (patchOracleProg patch M) := by
  let encH := encPair encBits (encPair encUnit encBits)
  have hq : ComputableInPolyTime (fun p : List Bool × (Unit × List Bool) ↦ p.2.2) encH encBits :=
    ComputableInPolyTime.id'.snd'.snd'
  have hfind : ComputableInPolyTime
      (fun p : List Bool × (Unit × List Bool) ↦ patch.find? (fun e ↦ e.1 == p.2.2))
      encH (encOption (encPair encBits encBool)) :=
    ComputableInPolyTime.findWithInput
      (test := fun (p : List Bool × (Unit × List Bool)) (e : List Bool × Bool) ↦ e.1 == p.2.2)
      (ComputableInPolyTime.const patch)
      (ComputableInPolyTime.beq
        (ComputableInPolyTime.id' (encIn := encPair encH (encPair encBits encBool))).snd'.fst'
        (hq.comp (ComputableInPolyTime.fst encH (encPair encBits encBool))))
  have hhit : ComputableInPolyTime
      (fun p : List Bool × (Unit × List Bool) ↦
        decide ((patch.find? (fun e ↦ e.1 == p.2.2)).isSome = true)) encH encBool := by
    have his : ComputableInPolyTime (fun o : Option (List Bool × Bool) ↦ o.isSome)
        (encOption (encPair encBits encBool)) encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsIsEmpty.comp
          (ComputableInPolyTime.of_eq (f := encOption (encPair encBits encBool)) (encOut := encBits)
            fun _ ↦ rfl))).of_enc_eq fun o ↦ by cases o <;> rfl
    exact (his.comp hfind).of_enc_eq fun p ↦ by
      simp only [Function.comp_apply]
      cases h : patch.find? (fun e ↦ e.1 == p.2.2) <;> rfl
  have hval : ComputableInPolyTime
      (fun p : List Bool × (Unit × List Bool) ↦
        [((patch.find? (fun e ↦ e.1 == p.2.2)).getD ([], false)).2]) encH encBits := by
    have hget := (ComputableInPolyTime.optionGetD (encPair encBits encBool)).comp
      (hfind.prod (ComputableInPolyTime.const (([] : List Bool), false)))
    exact hget.snd'.of_enc_eq fun _ ↦ rfl
  have hmiss : IsOraclePPTOn (Operation := Unit) encH encBits
      (fun p : List Bool × (Unit × List Bool) ↦
        List.take 1 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) p.2) :=
    (IsOraclePPTOn.query_take () hq (ComputableInPolyTime.const 1)).congr fun p _ _ _ ↦ by
      rcases p with ⟨x, ⟨⟨⟩, w⟩⟩; rfl
  have hhandler : IsOraclePPTOn (Operation := Unit) encH encBits
      (fun p : List Bool × (Unit × List Bool) ↦ patchOracleHandler patch p.2) :=
    (IsOraclePPTOn.ite hhit hval.isOraclePPTOn hmiss).congr fun p _ _ _ ↦ by
      unfold patchOracleHandler
      cases h : patch.find? (fun e ↦ e.1 == p.2.2) <;> simp
  have hbound : ∀ (_ : List Bool) (req : Unit × List Bool) (reply : List Bool),
      reply ∈ OracleComp.support (patchOracleHandler patch req) → reply.length ≤ 1 := by
    intro _ req reply hrep
    unfold patchOracleHandler at hrep
    cases h : patch.find? (fun e ↦ e.1 == req.2) with
    | some e =>
      rw [h] at hrep
      have heq := OracleComp.eq_of_mem_supportWith_pure hrep
      subst heq; simp
    | none =>
      rw [h] at hrep
      obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hrep
      exact List.length_take_le 1 r
  exact hM.interpret_preprocess_open' (operationEncoding := encUnit)
    (handler := fun _ req ↦ patchOracleHandler patch req) (prepare := id) (resources := fun _ _ ↦ 1)
    ComputableInPolyTime.id' hhandler (ComputableInPolyTime.const 1) hbound

lemma oracleAcceptProb_patchOracleProg (patch : List (List Bool × Bool))
    (M : List Bool → WordOracleComp Unit Bool) (O : Oracle) (x : List Bool) :
    oracleAcceptProb (patchOracleProg patch M) O x =
      oracleAcceptProb M (restrictOracleList patch O) x := by
  rw [oracleAcceptProb_eq, oracleAcceptProb_eq]
  unfold patchOracleProg
  rw [ProbOracleComp.runWith_interpret_sumHandler]
  have hEq : (fun q s ↦ ProbOracleComp.runWith (oracleHandler O) (patchOracleHandler patch q) s) =
      oracleHandler (restrictOracleList patch O) := by
    funext q s
    rw [oracleHandler_apply]
    simp only [patchOracleHandler, restrictOracleList_apply]
    cases h : patch.find? (fun e ↦ e.1 == q.2) with
    | some e => simp
    | none =>
      rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, oracleHandler_apply]
      simp
  rw [hEq]

/-! ### Part 4: Cylinder-Atom Measure-1 Boosting and Finite Markov Bound -/

/-- **Cylinder-atom measure-1 boosting**: if a measurable event `E` on `randomOracleMeasure` can be
transported onto every finite cylinder atom `(S, v)` from some measurable event `E_v` of measure at
least `2/3` via `flipAtom S v u`, then `randomOracleMeasure E = 1`. -/
theorem randomOracleMeasure_eq_one_of_cylinder_boost {E : Set Oracle} (hE : MeasurableSet E)
    (hboost : ∀ (S : Finset (List Bool)) (v : S → Bool),
      ∃ E_v : Set Oracle, MeasurableSet E_v ∧ (2 : ℝ≥0∞) / 3 ≤ randomOracleMeasure E_v ∧
        ∀ (u : S → Bool) (O : Oracle),
          O ∈ cylinderAtom S v → flipAtom S v u O ∈ E_v → O ∈ E) :
    randomOracleMeasure E = 1 := by
  classical
  by_contra hne
  have hcomp_add : randomOracleMeasure E + randomOracleMeasure Eᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hE.compl, Set.union_compl_self, measure_univ]
  have hpos : 0 < randomOracleMeasure Eᶜ := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0, add_zero] at hcomp_add
    exact hne hcomp_add
  obtain ⟨S, v, hdens⟩ := exists_cylinder_atom_density hE.compl hpos
    (ε := (3 : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.mpr (by simp)) (by norm_num)
  have hcyl_pos : 0 < randomOracleMeasure (cylinderAtom S v) :=
    randomOracleMeasure_cylinderAtom_pos S v
  have hcyl_ne : randomOracleMeasure (cylinderAtom S v) ≠ ⊤ := measure_ne_top _ _
  have hsplit : randomOracleMeasure (E ∩ cylinderAtom S v) +
      randomOracleMeasure (Eᶜ ∩ cylinderAtom S v) = randomOracleMeasure (cylinderAtom S v) := by
    have hd : Disjoint (E ∩ cylinderAtom S v) (Eᶜ ∩ cylinderAtom S v) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
    rw [← measure_union hd (hE.compl.inter (measurableSet_cylinderAtom S v)),
      ← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  obtain ⟨E_v, hEv_meas, hEv_ge, hEv_trans⟩ := hboost S v
  have hpart_Ev : E_v = ⋃ u : S → Bool, E_v ∩ cylinderAtom S u := by
    ext O; simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_cylinderAtom_iff]
    exact ⟨fun hO ↦ ⟨S.restrict O, hO, rfl⟩, fun ⟨_, hO, _⟩ ↦ hO⟩
  have hdisj_Ev : Pairwise (Function.onFun Disjoint fun u : S → Bool ↦ E_v ∩ cylinderAtom S u) := by
    intro u₁ u₂ hne'
    change Disjoint (E_v ∩ cylinderAtom S u₁) (E_v ∩ cylinderAtom S u₂)
    rw [Set.disjoint_left]
    intro O h1 h2
    exact hne' ((mem_cylinderAtom_iff.mp h1.2).symm.trans (mem_cylinderAtom_iff.mp h2.2))
  have hsum_Ev : randomOracleMeasure E_v =
      ∑ u : S → Bool, randomOracleMeasure (E_v ∩ cylinderAtom S u) := by
    conv_lhs => rw [hpart_Ev]
    rw [measure_iUnion hdisj_Ev (fun u ↦ hEv_meas.inter (measurableSet_cylinderAtom S u)),
      tsum_fintype]
  have hsum_cyl : (∑ u : S → Bool, randomOracleMeasure (cylinderAtom S u)) = 1 := by
    simp_rw [randomOracleMeasure_cylinderAtom]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by simp),
      one_pow]
  have h23_ne : ((2 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  have h23_toR : ((2 : ℝ≥0∞) / 3).toReal = (2 : ℝ) / 3 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  have hex_u : ∃ u : S → Bool,
      (2 : ℝ≥0∞) / 3 * randomOracleMeasure (cylinderAtom S u) ≤
        randomOracleMeasure (E_v ∩ cylinderAtom S u) := by
    by_contra hall
    push Not at hall
    have hlt_R : ∀ u : S → Bool,
        (randomOracleMeasure (E_v ∩ cylinderAtom S u)).toReal <
          ((2 : ℝ≥0∞) / 3 * randomOracleMeasure (cylinderAtom S u)).toReal := fun u ↦
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
        (ENNReal.mul_ne_top h23_ne (measure_ne_top _ _))).mpr (hall u)
    have hsum_lt : ∑ u : S → Bool, (randomOracleMeasure (E_v ∩ cylinderAtom S u)).toReal <
        ∑ u : S → Bool, ((2 : ℝ≥0∞) / 3 * randomOracleMeasure (cylinderAtom S u)).toReal :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ hlt_R u
    have hL : ∑ u : S → Bool, (randomOracleMeasure (E_v ∩ cylinderAtom S u)).toReal =
        (randomOracleMeasure E_v).toReal := by
      rw [← ENNReal.toReal_sum (fun u _ ↦ measure_ne_top _ _), ← hsum_Ev]
    have hR : ∑ u : S → Bool, ((2 : ℝ≥0∞) / 3 * randomOracleMeasure (cylinderAtom S u)).toReal =
        (2 : ℝ) / 3 := by
      rw [← ENNReal.toReal_sum (fun u _ ↦ ENNReal.mul_ne_top h23_ne (measure_ne_top _ _)),
        ← Finset.mul_sum, hsum_cyl, mul_one, h23_toR]
    have hge_R : (2 : ℝ) / 3 ≤ (randomOracleMeasure E_v).toReal := by
      rw [← h23_toR]; exact ENNReal.toReal_mono (measure_ne_top _ _) hEv_ge
    linarith
  obtain ⟨u, hu⟩ := hex_u
  have hpre_sub : flipAtom S v u ⁻¹' (E_v ∩ cylinderAtom S u) ⊆ E ∩ cylinderAtom S v := by
    intro O hO
    have hOv : O ∈ cylinderAtom S v := by
      rw [← flipAtom_preimage_cylinderAtom S v u]; exact hO.2
    exact ⟨hEv_trans u O hOv hO.1, hOv⟩
  have hmp := measurePreserving_flipAtom S v u
  have hge_v : (2 : ℝ≥0∞) / 3 * randomOracleMeasure (cylinderAtom S v) ≤
      randomOracleMeasure (E ∩ cylinderAtom S v) := by
    have hcyl_eq : randomOracleMeasure (cylinderAtom S u) =
        randomOracleMeasure (cylinderAtom S v) := by
      rw [randomOracleMeasure_cylinderAtom, randomOracleMeasure_cylinderAtom]
    calc (2 : ℝ≥0∞) / 3 * randomOracleMeasure (cylinderAtom S v)
        = (2 : ℝ≥0∞) / 3 * randomOracleMeasure (cylinderAtom S u) := by rw [hcyl_eq]
      _ ≤ randomOracleMeasure (E_v ∩ cylinderAtom S u) := hu
      _ = randomOracleMeasure (flipAtom S v u ⁻¹' (E_v ∩ cylinderAtom S u)) :=
          (hmp.measure_preimage
            (hEv_meas.inter (measurableSet_cylinderAtom S u)).nullMeasurableSet).symm
      _ ≤ randomOracleMeasure (E ∩ cylinderAtom S v) := measure_mono hpre_sub
  -- Combine in `ℝ`: `μ(E ∩ cyl) ≥ (2/3) μ(cyl)` and `μ(Eᶜ ∩ cyl) > (2/3) μ(cyl)`
  -- contradict `hsplit`.
  have hcyl_R_pos : 0 < (randomOracleMeasure (cylinderAtom S v)).toReal :=
    ENNReal.toReal_pos hcyl_pos.ne' hcyl_ne
  have hge_vR : (2 : ℝ) / 3 * (randomOracleMeasure (cylinderAtom S v)).toReal ≤
      (randomOracleMeasure (E ∩ cylinderAtom S v)).toReal := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) hge_v
    rwa [ENNReal.toReal_mul, h23_toR] at h
  have h13_toR : ((1 : ℝ≥0∞) - (3 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ) / 3 := by
    rw [ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hgt_vR : (2 : ℝ) / 3 * (randomOracleMeasure (cylinderAtom S v)).toReal <
      (randomOracleMeasure (Eᶜ ∩ cylinderAtom S v)).toReal := by
    have h := (ENNReal.toReal_lt_toReal
      (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hcyl_ne)
      (measure_ne_top _ _)).mpr hdens
    rwa [ENNReal.toReal_mul, h13_toR] at h
  have hsplit_R : (randomOracleMeasure (E ∩ cylinderAtom S v)).toReal +
      (randomOracleMeasure (Eᶜ ∩ cylinderAtom S v)).toReal =
      (randomOracleMeasure (cylinderAtom S v)).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsplit]
  linarith

/-- Finite Markov inequality for `unifProbPred` on `Fin n → Bool` under `randomOracleMeasure`. -/
theorem randomOracleMeasure_unifProbPred_gt_le {n : ℕ} {P : Oracle → (Fin n → Bool) → Prop}
    (hmeas : ∀ x : Fin n → Bool, MeasurableSet {O : Oracle | P O x})
    {p_err α : ℝ} (_hp : 0 ≤ p_err) (hα : 0 < α)
    (hbound : ∀ x : Fin n → Bool, randomOracleMeasure {O : Oracle | P O x} ≤ ENNReal.ofReal p_err) :
    randomOracleMeasure {O : Oracle | α < unifProbPred (fun x : Fin n → Bool ↦ P O x)} ≤
      ENNReal.ofReal (p_err / α) := by
  classical
  let f : Oracle → ℝ≥0∞ := fun O ↦
    ∑ x : Fin n → Bool, ({O' : Oracle | P O' x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) O
  have hf_meas : Measurable f :=
    Finset.measurable_sum _ fun x _ ↦ measurable_const.indicator (hmeas x)
  have hlint : ∫⁻ O, f O ∂randomOracleMeasure ≤
      (2 ^ n : ℝ≥0∞) * ENNReal.ofReal p_err := by
    dsimp only [f]
    rw [MeasureTheory.lintegral_finsetSum _ fun x _ ↦ measurable_const.indicator (hmeas x)]
    calc ∑ x : Fin n → Bool,
            ∫⁻ O, ({O' : Oracle | P O' x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) O ∂randomOracleMeasure
        = ∑ x : Fin n → Bool, randomOracleMeasure {O' : Oracle | P O' x} := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [lintegral_indicator_const (hmeas x), one_mul]
      _ ≤ ∑ _x : Fin n → Bool, ENNReal.ofReal p_err := Finset.sum_le_sum fun x _ ↦ hbound x
      _ = (2 ^ n : ℝ≥0∞) * ENNReal.ofReal p_err := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hsub : {O : Oracle | α < unifProbPred (fun x : Fin n → Bool ↦ P O x)} ⊆
      {O : Oracle | ENNReal.ofReal (α * (2 : ℝ) ^ n) ≤ f O} := by
    intro O hO
    simp only [Set.mem_ofPred_eq] at hO ⊢
    rw [unifProbPred_eq_unifProb, unifProb_eq_card_div, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, lt_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ))] at hO
    have hfO : f O = ((Finset.univ.filter fun x : Fin n → Bool ↦ P O x).card : ℝ≥0∞) := by
      dsimp only [f]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : P O x <;> simp [Set.indicator, hx]
    rw [hfO]
    calc ENNReal.ofReal (α * (2 : ℝ) ^ n)
        ≤ ENNReal.ofReal ((Finset.univ.filter fun x : Fin n → Bool ↦ P O x).card : ℝ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
          rw [h2] at hO
          exact hO.le
      _ = ((Finset.univ.filter fun x : Fin n → Bool ↦ P O x).card : ℝ≥0∞) :=
          ENNReal.ofReal_natCast _
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := randomOracleMeasure) hf_meas.aemeasurable
    (ENNReal.ofReal (α * (2 : ℝ) ^ n))
  have h1 : ENNReal.ofReal (α * (2 : ℝ) ^ n) *
      randomOracleMeasure {O : Oracle | α < unifProbPred (fun x : Fin n → Bool ↦ P O x)} ≤
      (2 ^ n : ℝ≥0∞) * ENNReal.ofReal p_err :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hlint)
  have hfac : ENNReal.ofReal (α * (2 : ℝ) ^ n) = ENNReal.ofReal α * (2 ^ n : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul hα.le, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [hfac, mul_assoc] at h1
  have h2ne0 : (2 ^ n : ℝ≥0∞) ≠ 0 := pow_ne_zero n (by norm_num)
  have h2top : (2 ^ n : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have hαtop : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_div_of_pos hα, ENNReal.le_div_iff_mul_le (Or.inl hα0) (Or.inl hαtop)]
  have h2 : (2 ^ n : ℝ≥0∞) *
      (randomOracleMeasure {O : Oracle | α < unifProbPred (fun x : Fin n → Bool ↦ P O x)} *
        ENNReal.ofReal α) ≤ (2 ^ n : ℝ≥0∞) * ENNReal.ofReal p_err := by
    calc (2 ^ n : ℝ≥0∞) *
            (randomOracleMeasure {O : Oracle | α < unifProbPred (fun x : Fin n → Bool ↦ P O x)} *
              ENNReal.ofReal α)
        = ENNReal.ofReal α * ((2 ^ n : ℝ≥0∞) *
            randomOracleMeasure
              {O : Oracle | α < unifProbPred (fun x : Fin n → Bool ↦ P O x)}) := by
          ring
      _ ≤ (2 ^ n : ℝ≥0∞) * ENNReal.ofReal p_err := h1
  exact (ENNReal.mul_le_mul_iff_right h2ne0 h2top).mp h2

end Papers.arxiv_2608_19158
