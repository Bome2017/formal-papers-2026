module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "Symfrog-512:
   High-Capacity Sponge-Based AEAD Cipher (1024-bit State)", arXiv:2602.17900,
   https://arxiv.org/abs/2602.17900, DOI: https://doi.org/10.5281/zenodo.18705686. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID.Distinct
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2602_17900.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capacity Collisions and the Birthday Bound (Definition 1 and Lemma 1)

This module formalizes Definition 1 (Capacity collision event) and Lemma 1 (Birthday bound) from
Victor Duarte Melo, *Symfrog-512: High-Capacity Sponge-Based AEAD Cipher (1024-bit State)*
(`arXiv:2602.17900`, Section 8.2, `main.tex:292–304`), together with shared `PMF` uniform-sampling
and birthday-algebra lemmas used in the IND-CPA and INT-CTXT security proofs.

## Main definitions

* `Papers.arxiv_2602_17900.HasCapacityCollision`: Definition 1 (`main.tex:294–296`), the event
  that two permutation inputs `S^(i), S^(j)` (`i < j`) share the same capacity component.
* `Papers.arxiv_2602_17900.sequentialCapacities`: a `q`-step adapted process generating capacity
  values sequentially.
* `Papers.arxiv_2602_17900.IsUniformUntilCollision`: the hypothesis of Lemma 1
  (`main.tex:299`) that each next capacity is uniform and independent of the history while no
  collision has yet occurred.

## Main results

* `Papers.arxiv_2602_17900.birthday_bound_iid`, `symfrog_birthday_bound_iid`: Lemma 1
  (`main.tex:298–304`) for i.i.d. uniform `c`-bit capacities (`Pr[CapCollision] ≤ q(q-1)/2^(c+1)`),
  reusing `Cslib.Probability.PMF.iid_not_injective_le_of_mass_le`.
* `Papers.arxiv_2602_17900.birthday_bound_sequential`, `symfrog_birthday_bound_sequential`:
  Lemma 1 (`main.tex:298–304`) in its full adapted "uniform and independent until the first
  collision" generality.
* `Papers.arxiv_2602_17900.uniform_state_eq_bind_output`,
  `uniform_tagFromRate_outputTransform`: exact uniform decoupling of `outputTransform` and
  `tagFromRate` on `State`.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Definition 1: Capacity collision event (`main.tex:294–296`) -/

/-- **Definition 1 (Capacity collision event, `main.tex:294–296`)**: given `q` internal sponge
states `S^(i) = (R^(i), C^(i))`, a capacity collision occurs if there exist `i < j` with
`C^(i) = C^(j)`. -/
def HasCapacityCollision {R C : Type*} {q : ℕ} (states : Fin q → R × C) : Prop :=
  ∃ i j : Fin q, i < j ∧ (states i).2 = (states j).2

/-- A capacity collision occurs if and only if the capacity projection is not injective. -/
theorem hasCapacityCollision_iff_not_injective {R C : Type*} {q : ℕ} (states : Fin q → R × C) :
    HasCapacityCollision states ↔ ¬ Function.Injective (fun i ↦ (states i).2) := by
  constructor
  · rintro ⟨i, j, hij, heq⟩ hinj
    exact ne_of_lt hij (hinj heq)
  · intro hnot
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i, j, heq, hne⟩ := hnot
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩

/-- Specialization of Definition 1 to SymFrog-512 `State = Rate × Capacity`. -/
abbrev HasSymfrogCapacityCollision {q : ℕ} (states : Fin q → State) : Prop :=
  HasCapacityCollision states

/-! ### Arithmetic identity for `q(q - 1) / 2^(c + 1)` -/

/-- For every `q c : ℕ`, `q.choose 2 / 2^c = q * (q - 1) / 2^(c + 1)` over `ℝ`. -/
theorem choose_two_mul_inv_two_pow (q c : ℕ) :
    (q.choose 2 : ℝ) * ((2 ^ c : ℕ) : ℝ)⁻¹ =
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (c + 1) := by
  rw [Nat.cast_choose_two (K := ℝ), Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  have h2 : (2 : ℝ) ^ c ≠ 0 := by positivity
  field_simp [h2]

private theorem choose_two_div_two_pow (q c : ℕ) :
    (q.choose 2 : ℝ) / (2 : ℝ) ^ c =
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (c + 1) := by
  simpa only [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat] using choose_two_mul_inv_two_pow q c

/-! ### Lemma 1: Birthday bound (`main.tex:298–304`) -/

/-- **Lemma 1 (Birthday bound, i.i.d. form, `main.tex:298–304`)**: for `q` i.i.d. uniform states in
`R × C` where `|C| = 2^c`, the capacity collision probability is at most `q(q - 1) / 2^(c + 1)`. -/
theorem birthday_bound_iid {R C : Type*} [Fintype R] [Nonempty R] [Fintype C] [Nonempty C]
    {c : ℕ} (hcard : Fintype.card C = 2 ^ c) (q : ℕ) :
    ((iid (PMF.uniformOfFintype (R × C)) q).toOuterMeasure
      {states | HasCapacityCollision states}).toReal ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (c + 1) := by
  have hmap :
      (iid (PMF.uniformOfFintype (R × C)) q).map (fun s i ↦ (s i).2) =
        iid (PMF.uniformOfFintype C) q := by
    have hproj : (PMF.uniformOfFintype (R × C)).map Prod.snd = PMF.uniformOfFintype C :=
      uniformOfFintype_prod_map_snd
    induction q with
    | zero =>
      rw [iid.eq_def, iid.eq_def]
      dsimp only
      rw [PMF.map, PMF.pure_bind]
      dsimp only [Function.comp_apply]
      congr 1
      funext i
      exact Fin.elim0 i
    | succ k ih =>
      rw [iid.eq_def, iid.eq_def]
      dsimp only
      rw [monad_bind_eq_bind, monad_bind_eq_bind, PMF.map_bind, ← hproj, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun a ↦ ?_)
      rw [PMF.map_comp, Function.comp_apply, hproj, ← ih, PMF.map_comp]
      congr 1
      funext s i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        rfl
  have hmeas :
      (iid (PMF.uniformOfFintype (R × C)) q).toOuterMeasure
        {states | HasCapacityCollision states} =
      (iid (PMF.uniformOfFintype C) q).toOuterMeasure {cs | ¬ Function.Injective cs} := by
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    congr 1
    ext states
    exact hasCapacityCollision_iff_not_injective states
  rw [hmeas, ← choose_two_mul_inv_two_pow q c]
  refine iid_not_injective_le_of_mass_le (PMF.uniformOfFintype C) q fun a ↦ ?_
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]

/-- SymFrog-512 specialization of the i.i.d. birthday bound (`c = 512`). -/
theorem symfrog_birthday_bound_iid (q : ℕ) :
    ((iid (PMF.uniformOfFintype State) q).toOuterMeasure
      {states | HasSymfrogCapacityCollision states}).toReal ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) :=
  birthday_bound_iid card_capacity q

/-- Sequential `q`-step capacity process driven by an adapted transition kernel `step k hist`. -/
noncomputable def sequentialCapacities {C : Type*} (step : ℕ → List C → PMF C) : ℕ → PMF (List C)
  | 0 => PMF.pure []
  | k + 1 => (sequentialCapacities step k).bind fun hist ↦ (step k hist).map (· :: hist)

/-- Every history produced by `sequentialCapacities step q` has length `q`. -/
theorem length_eq_of_mem_support_sequentialCapacities {C : Type*}
    (step : ℕ → List C → PMF C) (q : ℕ) {hist : List C}
    (hmem : hist ∈ (sequentialCapacities step q).support) : hist.length = q := by
  induction q generalizing hist with
  | zero =>
    simp only [sequentialCapacities, PMF.mem_support_pure_iff] at hmem
    simp [hmem]
  | succ q ih =>
    simp only [sequentialCapacities, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨prev, hprev, c, _, rfl⟩
    simp [ih hprev]

/-- Adapted hypothesis of Lemma 1 (`main.tex:299`): capacity values are uniform and independent of
prior history until the first collision occurs. -/
def IsUniformUntilCollision {C : Type*} [Fintype C] [Nonempty C]
    (step : ℕ → List C → PMF C) : Prop :=
  ∀ k (hist : List C), hist.Nodup → step k hist = PMF.uniformOfFintype C

/-- List collision event: a list of capacity values contains a duplicate entry (`¬ hist.Nodup`). -/
def HasListCollision {C : Type*} (hist : List C) : Prop := ¬ hist.Nodup

/-- `HasListCollision hist` holds iff there exist indices `i < j` with `hist[i] = hist[j]`. -/
theorem hasListCollision_iff_exists {C : Type*} (hist : List C) :
    HasListCollision hist ↔
      ∃ i j : Fin hist.length, i < j ∧ hist[i.val] = hist[j.val] := by
  rw [HasListCollision, List.nodup_iff_injective_get]
  constructor
  · intro hnot
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i, j, heq, hne⟩ := hnot
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  · rintro ⟨i, j, hij, heq⟩ hinj
    exact ne_of_lt hij (hinj heq)

private theorem toOuterMeasure_uniform_mem_list {C : Type*} [Fintype C] [Nonempty C]
    (hist : List C) :
    (PMF.uniformOfFintype C).toOuterMeasure {c | c ∈ hist} ≤
      (hist.length : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  classical
  rw [toOuterMeasure_uniformOfFintype]
  have hfilt : Finset.univ.filter (fun c : C ↦ c ∈ {x | x ∈ hist}) = hist.toFinset := by
    ext c
    simp
  rw [hfilt]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (List.toFinset_card_le hist)) zero_le

private theorem birthday_bound_sequential_ennreal {C : Type*} [Fintype C] [Nonempty C]
    (step : ℕ → List C → PMF C) (hunif : IsUniformUntilCollision step) (q : ℕ) :
    (sequentialCapacities step q).toOuterMeasure {hist | HasListCollision hist} ≤
      (q.choose 2 : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  classical
  induction q with
  | zero =>
    simp [sequentialCapacities, HasListCollision]
  | succ q ih =>
    have hfail := toOuterMeasure_bind_failure_le
      (sequentialCapacities step q)
      (fun hist ↦ (step q hist).map (· :: hist))
      {hist | hist.Nodup}
      {hist | HasListCollision hist}
      ((q : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹)
      (fun hist hsupp hnodup ↦ by
        have hnd : hist.Nodup := hnodup
        rw [hunif q hist hnd, PMF.toOuterMeasure_map_apply]
        have hlen := length_eq_of_mem_support_sequentialCapacities step q hsupp
        have hset : (· :: hist) ⁻¹' {l | HasListCollision l} = {c | c ∈ hist} := by
          ext c
          simp [HasListCollision, List.nodup_cons, hnd]
        rw [hset, ← hlen]
        exact toOuterMeasure_uniform_mem_list hist)
    have hcompl : ({hist : List C | hist.Nodup})ᶜ = {hist | HasListCollision hist} := rfl
    rw [hcompl] at hfail
    calc
      (sequentialCapacities step (q + 1)).toOuterMeasure {hist | HasListCollision hist}
        ≤ (sequentialCapacities step q).toOuterMeasure {hist | HasListCollision hist} +
            (q : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := hfail
      _ ≤ (q.choose 2 : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ +
            (q : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := add_le_add ih le_rfl
      _ = ((q + 1).choose 2 : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
          rw [← add_mul, Nat.choose_succ_succ, Nat.choose_one_right, add_comm, Nat.cast_add]

/-- **Lemma 1 (Birthday bound, adapted sequential form, `main.tex:298–304`)**: if the `c`-bit
capacity values are uniform and independent until the first collision (`IsUniformUntilCollision`),
then after `q` permutation calls,
`Pr[CapCollision] ≤ q(q - 1) / 2^(c + 1)`. -/
theorem birthday_bound_sequential {C : Type*} [Fintype C] [Nonempty C]
    {c : ℕ} (hcard : Fintype.card C = 2 ^ c)
    (step : ℕ → List C → PMF C) (hunif : IsUniformUntilCollision step) (q : ℕ) :
    ((sequentialCapacities step q).toOuterMeasure {hist | HasListCollision hist}).toReal ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (c + 1) := by
  have h := birthday_bound_sequential_ennreal step hunif q
  have hne_top : (q.choose 2 : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by
      rw [hcard]
      exact ENNReal.inv_ne_top.mpr (by positivity))
  have hreal := ENNReal.toReal_mono hne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    hcard, choose_two_mul_inv_two_pow] at hreal
  exact hreal

/-- SymFrog-512 specialization of Lemma 1 (`c = 512`, `main.tex:298–304`). -/
theorem symfrog_birthday_bound_sequential
    (step : ℕ → List Capacity → PMF Capacity) (hunif : IsUniformUntilCollision step) (q : ℕ) :
    ((sequentialCapacities step q).toOuterMeasure {hist | HasListCollision hist}).toReal ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) :=
  birthday_bound_sequential card_capacity step hunif q

/-! ### Uniform decoupling of `outputTransform` and `tagFromRate` -/

/-- Applying `outputTransformEquiv` preserves the uniform distribution on `State`. -/
theorem uniform_outputTransformEquiv_map :
    (PMF.uniformOfFintype State).map outputTransformEquiv = PMF.uniformOfFintype State :=
  uniformOfFintype_map_equiv outputTransformEquiv

/-- Sampling `s ← Unif(State)` is identically distributed to sampling `z ← Unif(Rate)` and
`cap ← Unif(Capacity)` independently and setting `s = (outputTransformInv cap z, cap)`. -/
theorem uniform_state_eq_bind_output :
    PMF.uniformOfFintype State =
      (PMF.uniformOfFintype Rate).bind fun z ↦
        (PMF.uniformOfFintype Capacity).map fun cap ↦ (outputTransformInv cap z, cap) := by
  have hfun : (fun p : Rate × Capacity ↦ (outputTransformInv p.2 p.1, p.2)) =
      outputTransformEquiv.symm := funext fun p ↦ (outputTransformEquiv_symm_apply p).symm
  rw [uniformOfFintype_bind_map, hfun, uniformOfFintype_map_equiv]

/-- For `s ← Unif(State)`, `outputTransform s` is uniformly distributed on `Rate`. -/
theorem uniform_outputTransform_map :
    (PMF.uniformOfFintype State).map outputTransform = PMF.uniformOfFintype Rate := by
  have hcomp : outputTransform = Prod.fst ∘ (outputTransformEquiv : State → State) := by
    funext s
    simp only [Function.comp_apply, outputTransformEquiv_apply]
  rw [hcomp, ← PMF.map_comp, uniform_outputTransformEquiv_map]
  exact uniformOfFintype_prod_map_fst

/-- For `r ← Unif(Rate)`, `tagFromRate r` is uniformly distributed on `Tag`. -/
theorem uniform_tagFromRate_map :
    (PMF.uniformOfFintype Rate).map tagFromRate = PMF.uniformOfFintype Tag := by
  have hcomp : tagFromRate = Prod.fst ∘ (rateEquivTagProd : Rate → Tag × FixedBytes 32) := by
    funext r
    simp only [Function.comp_apply, rateEquivTagProd_apply]
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv rateEquivTagProd]
  exact uniformOfFintype_prod_map_fst

/-- For `s ← Unif(State)`, `tagFromRate (outputTransform s)` is uniformly distributed on `Tag`. -/
theorem uniform_tagFromRate_outputTransform :
    (PMF.uniformOfFintype State).map (fun s ↦ tagFromRate (outputTransform s)) =
      PMF.uniformOfFintype Tag := by
  change (PMF.uniformOfFintype State).map (tagFromRate ∘ outputTransform) = _
  rw [← PMF.map_comp, uniform_outputTransform_map, uniform_tagFromRate_map]

/-- Singleton collision probability under `PMF.uniformOfFintype`. -/
theorem toOuterMeasure_uniform_eq_singleton {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    (PMF.uniformOfFintype α).toOuterMeasure {x | x = a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [show {x : α | x = a} = ({a} : Set α) from rfl, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]

/-- Collision probability of a bijection against a fixed target under `PMF.uniformOfFintype`. -/
theorem toOuterMeasure_uniform_bijective_eq {α β : Type*} [Fintype α] [Nonempty α]
    {f : α → β} (hf : Function.Bijective f) (b : β) :
    (PMF.uniformOfFintype α).toOuterMeasure {x | f x = b} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  obtain ⟨a, rfl⟩ := hf.2 b
  have hset : {x : α | f x = f a} = {x : α | x = a} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ hf.1 h, fun h ↦ by rw [h]⟩
  rw [hset, toOuterMeasure_uniform_eq_singleton]

/-- Collision probability of the second projection on a product against a fixed target. -/
theorem toOuterMeasure_uniform_snd_eq {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (b : β) :
    (PMF.uniformOfFintype (α × β)).toOuterMeasure {p | p.2 = b} = (Fintype.card β : ℝ≥0∞)⁻¹ := by
  have hset : {p : α × β | p.2 = b} = Prod.snd ⁻¹' {y : β | y = b} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, uniformOfFintype_prod_map_snd,
    toOuterMeasure_uniform_eq_singleton]

/-! ### Birthday-margin algebra for Theorems 1 and 2 -/

/-- For `4 ≤ q < 2^257`, saving one `Init` call's `q - 1` capacity-collision pairs absorbs up to
three `C(q, 2) / 2^1024` switching/init-collision terms with room to spare. -/
theorem birthday_margin_small {q : ℕ} (hq4 : 4 ≤ q) (hq : q < 2 ^ 257) :
    ((q - 1).choose 2 : ℝ) / (2 : ℝ) ^ 512 + 3 * (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ 513 := by
  have hq1 : (1 : ℕ) ≤ q := by omega
  have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq1, Nat.cast_one]
  rw [Nat.cast_choose_two (K := ℝ), Nat.cast_choose_two (K := ℝ), hsub]
  have hq_real : (q : ℝ) < (2 : ℝ) ^ 257 := by exact_mod_cast hq
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hpow : (2 : ℝ) ^ 1024 = (2 : ℝ) ^ 512 * (2 : ℝ) ^ 512 := by
    rw [← pow_add]
  have hpow513 : (2 : ℝ) ^ 513 = 2 * (2 : ℝ) ^ 512 := by
    rw [← pow_succ']
  have h3q : 3 * (q : ℝ) ≤ 2 * (2 : ℝ) ^ 512 := by
    have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ 256 :=
      le_trans (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2)
        (pow_le_pow_right₀ (by norm_num) (by decide))
    have h257 : (3 : ℝ) * (2 : ℝ) ^ 257 ≤ 2 * (2 : ℝ) ^ 512 :=
      calc
        (3 : ℝ) * (2 : ℝ) ^ 257 ≤ (2 : ℝ) ^ 256 * (2 : ℝ) ^ 257 := by gcongr
        _ = (2 : ℝ) ^ 513 := by rw [← pow_add]
        _ = 2 * (2 : ℝ) ^ 512 := hpow513
    have hlt : (3 : ℝ) * (q : ℝ) ≤ (3 : ℝ) * (2 : ℝ) ^ 257 := by
      exact mul_le_mul_of_nonneg_left (le_of_lt hq_real) (by norm_num)
    exact le_trans hlt h257
  rw [hpow, hpow513]
  have hA_pos : (0 : ℝ) < (2 : ℝ) ^ 512 := by positivity
  revert h3q hA_pos
  generalize (2 : ℝ) ^ 512 = A
  intro h3q hA
  have hdiff :
      (q : ℝ) * ((q : ℝ) - 1) / (2 * A) -
        (((q : ℝ) - 1) * ((q : ℝ) - 1 - 1) / 2 / A +
          3 * ((q : ℝ) * ((q : ℝ) - 1) / 2) / (A * A)) =
      ((q : ℝ) - 1) * (2 * A - 3 * (q : ℝ)) / (2 * (A * A)) := by
    field_simp
    ring
  have hnonneg : 0 ≤ ((q : ℝ) - 1) * (2 * A - 3 * (q : ℝ)) / (2 * (A * A)) := by
    apply div_nonneg
    · exact mul_nonneg (sub_nonneg.mpr hq_ge) (sub_nonneg.mpr h3q)
    · positivity
  linarith

/-- For `q ≥ 2^257`, the birthday term `q(q - 1) / 2^513` already exceeds `1`. -/
theorem one_le_birthday_bound_of_ge {q : ℕ} (hq : 2 ^ 257 ≤ q) :
    (1 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ 513 := by
  have hq_real : (2 : ℝ) ^ 257 ≤ (q : ℝ) := by exact_mod_cast hq
  have h257_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 257 := one_le_pow₀ (by norm_num)
  have h257_le : (2 : ℝ) ^ 257 ≤ (2 : ℝ) ^ 513 :=
    pow_le_pow_right₀ (by norm_num) (by decide)
  have hsq : (2 : ℝ) ^ 257 * (2 : ℝ) ^ 257 = 2 * (2 : ℝ) ^ 513 := by
    rw [← pow_add, ← pow_succ']
  have hstep : (2 : ℝ) ^ 513 ≤ (2 : ℝ) ^ 257 * ((2 : ℝ) ^ 257 - 1) := by
    rw [mul_sub, mul_one, hsq, two_mul]
    exact le_sub_iff_add_le.mpr (add_le_add le_rfl h257_le)
  have hmono : (2 : ℝ) ^ 257 * ((2 : ℝ) ^ 257 - 1) ≤ (q : ℝ) * ((q : ℝ) - 1) :=
    mul_le_mul hq_real (sub_le_sub_right hq_real 1) (sub_nonneg.mpr h257_ge1) (by positivity)
  rw [one_le_div (by positivity)]
  exact le_trans hstep hmono

end Papers.arxiv_2602_17900
