module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ousmane Touat, César Sabater, Mohamed
   Maouche, Sonia Ben Mokhtar, "Giskard : Byzantine Robust and Private Aggregation for
   Large-Scale Decentralized Learning", arXiv:2606.19129, https://arxiv.org/abs/2606.19129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Execution
public import Papers.arxiv_2606_19129.Primitives
public import Papers.arxiv_2606_19129.UCFramework
public import Papers.arxiv_2606_19129.UCSubProtocols
public import Papers.arxiv_2606_19129.UCMulReshare

import CslibFrontier.Crypto.Protocols.UC.Machine
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# UC Security of `InputShare` (Section 3.3.2 Lemma 2 & Appendix C.4)

This module formalizes Section 3.3.2 Lemma 2 (`main.tex:981-992`) and Appendix C.4
(`main.tex:1541-1642`) of Giskard (`arXiv:2606.19129`):

## Main definitions

* `Papers.arxiv_2606_19129.InputShareAdmissible`, `fInputShare`, `piInputShareHybrid`,
  `simInputShare`: ideal functionality, `(F_VSSShare, F_Multiply, F_VSSReconst)`-hybrid protocol,
  and zero-leakage simulator for `InputShare` (Protocol 1 & Appendix C.4). Note that
  `fInputShare` strictly honors Section 3.3.1's Leakage specification (`main.tex:964`) by leaking
  only corrupt aggregate shares and **never** leaking intermediate counts `σ_d`.

## Main results

* `Papers.arxiv_2606_19129.uniformOfFintype_pi_map`, `uniformOfFintype_pi_map_dep`: generic
  finite-product pushforward lemmas for uniform `PMF`s.
* `Papers.arxiv_2606_19129.inputShare_hybrid_uc_realizes`: **Section 3.3.2 Lemma 2**
  (`main.tex:981-992`) — zero-advantage UC realization of `fInputShare` by `piInputShareHybrid`.
* `Papers.arxiv_2606_19129.inputShare_subprotocol_uc_compose`: Canetti UC composition replacing
  ideal `VSS-Share` inside an `InputShare` calling wrapper by bivariate `piVSSShare`.
-/

public section

namespace Papers.arxiv_2606_19129

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.SecretSharing.Shamir
open scoped ENNReal NNReal

/-! ### 1. Generic Finite-Product Pushforward Lemma for Uniform `PMF`s -/

section UniformPiHelper

/-- Pushing a uniform distribution on `ι → α` coordinate-wise through maps `g i : α → β` that
each push `uniformOfFintype α` to `uniformOfFintype β` yields `uniformOfFintype (ι → β)`. -/
theorem uniformOfFintype_pi_map {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] [Fintype β] [Nonempty β] (g : ι → α → β)
    (hg : ∀ i : ι, (Cslib.Probability.PMF.uniformOfFintype α).map (g i) =
      Cslib.Probability.PMF.uniformOfFintype β) :
    (Cslib.Probability.PMF.uniformOfFintype (ι → α)).map (fun f i ↦ g i (f i)) =
      Cslib.Probability.PMF.uniformOfFintype (ι → β) := by
  classical
  ext y
  simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
  have hcoord : ∀ i : ι,
      ((Finset.univ.filter fun a : α ↦ g i a = y i).card : ℝ≥0∞) *
        (Fintype.card α : ℝ≥0∞)⁻¹ = (Fintype.card β : ℝ≥0∞)⁻¹ := by
    intro i
    have hi := congrArg (fun p : PMF β ↦ p (y i)) (hg i)
    simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype] at hi
    rw [← hi, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : y i = g i a
    · simp [h]
    · simp [h, Ne.symm h]
  have hfilt : (Finset.univ.filter fun f : ι → α ↦ (fun i ↦ g i (f i)) = y) =
      Fintype.piFinset (fun i : ι ↦ Finset.univ.filter fun a : α ↦ g i a = y i) := by
    ext f
    simp [Fintype.mem_piFinset, funext_iff]
  have hsum_eq : (∑ f : ι → α,
      if y = (fun i ↦ g i (f i)) then (Fintype.card (ι → α) : ℝ≥0∞)⁻¹ else 0) =
      ((Finset.univ.filter fun f : ι → α ↦ (fun i ↦ g i (f i)) = y).card : ℝ≥0∞) *
        (Fintype.card (ι → α) : ℝ≥0∞)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases h : y = (fun i ↦ g i (f i))
    · simp [h]
    · simp [h, Ne.symm h]
  have hc1 : Fintype.card (ι → α) = (Fintype.card α) ^ Fintype.card ι := Fintype.card_fun
  have hc2 : Fintype.card (ι → β) = (Fintype.card β) ^ Fintype.card ι := Fintype.card_fun
  rw [hsum_eq, hfilt, Fintype.card_piFinset, Nat.cast_prod, hc1, hc2, Nat.cast_pow, Nat.cast_pow,
    ENNReal.inv_pow, ENNReal.inv_pow]
  calc (∏ i : ι, ((Finset.univ.filter fun a : α ↦ g i a = y i).card : ℝ≥0∞)) *
        ((Fintype.card α : ℝ≥0∞)⁻¹) ^ Fintype.card ι
      = (∏ i : ι, ((Finset.univ.filter fun a : α ↦ g i a = y i).card : ℝ≥0∞)) *
        (∏ _i : ι, (Fintype.card α : ℝ≥0∞)⁻¹) := by
          rw [Finset.prod_const, Finset.card_univ]
    _ = ∏ i : ι, (((Finset.univ.filter fun a : α ↦ g i a = y i).card : ℝ≥0∞) *
          (Fintype.card α : ℝ≥0∞)⁻¹) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ _i : ι, (Fintype.card β : ℝ≥0∞)⁻¹ := Finset.prod_congr rfl fun i _ ↦ hcoord i
    _ = ((Fintype.card β : ℝ≥0∞)⁻¹) ^ Fintype.card ι := by
          rw [Finset.prod_const, Finset.card_univ]

/-- Dependent finite-product pushforward lemma: if for each `i : ι`, `g i : α i → β i` pushes
`uniformOfFintype (α i)` to `uniformOfFintype (β i)`, then the coordinate-wise map pushes
`uniformOfFintype ((i : ι) → α i)` to `uniformOfFintype ((i : ι) → β i)`. -/
theorem uniformOfFintype_pi_map_dep {ι : Type*} {α β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]
    (g : ∀ i : ι, α i → β i)
    (hg : ∀ i : ι, (Cslib.Probability.PMF.uniformOfFintype (α i)).map (g i) =
      Cslib.Probability.PMF.uniformOfFintype (β i)) :
    (Cslib.Probability.PMF.uniformOfFintype ((i : ι) → α i)).map (fun f i ↦ g i (f i)) =
      Cslib.Probability.PMF.uniformOfFintype ((i : ι) → β i) := by
  classical
  ext y
  simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
  have hcoord : ∀ i : ι,
      ((Finset.univ.filter fun a : α i ↦ g i a = y i).card : ℝ≥0∞) *
        (Fintype.card (α i) : ℝ≥0∞)⁻¹ = (Fintype.card (β i) : ℝ≥0∞)⁻¹ := by
    intro i
    have hi := congrArg (fun p : PMF (β i) ↦ p (y i)) (hg i)
    simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype] at hi
    rw [← hi, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : y i = g i a
    · simp [h]
    · simp [h, Ne.symm h]
  have hfilt : (Finset.univ.filter fun f : (i : ι) → α i ↦ (fun i ↦ g i (f i)) = y) =
      Fintype.piFinset (fun i : ι ↦ Finset.univ.filter fun a : α i ↦ g i a = y i) := by
    ext f
    simp [Fintype.mem_piFinset, funext_iff]
  have hsum_eq : (∑ f : (i : ι) → α i,
      if y = (fun i ↦ g i (f i)) then (Fintype.card ((i : ι) → α i) : ℝ≥0∞)⁻¹ else 0) =
      ((Finset.univ.filter fun f : (i : ι) → α i ↦ (fun i ↦ g i (f i)) = y).card : ℝ≥0∞) *
        (Fintype.card ((i : ι) → α i) : ℝ≥0∞)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases h : y = (fun i ↦ g i (f i))
    · simp [h]
    · simp [h, Ne.symm h]
  have hprod_inv : ∀ (c : ι → ℕ), (∀ i, c i ≠ 0) →
      (∏ i : ι, (c i : ℝ≥0∞))⁻¹ = ∏ i : ι, (c i : ℝ≥0∞)⁻¹ := by
    intro c hc
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, ENNReal.mul_inv
        (Or.inl (Nat.cast_ne_zero.mpr (hc a)))
        (Or.inl (ENNReal.natCast_ne_top _)), ih]
  rw [hsum_eq, hfilt, Fintype.card_piFinset, Nat.cast_prod, Fintype.card_pi, Fintype.card_pi,
    Nat.cast_prod, Nat.cast_prod,
    hprod_inv (fun i ↦ Fintype.card (α i)) (fun _ ↦ Fintype.card_ne_zero),
    hprod_inv (fun i ↦ Fintype.card (β i)) (fun _ ↦ Fintype.card_ne_zero),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ hcoord i

private theorem uniformOfFintype_map_single_apply {δ γ : Type*} [Fintype δ] [Nonempty δ]
    [DecidableEq γ] (k : δ → γ) (y : γ) :
    ((Cslib.Probability.PMF.uniformOfFintype δ).map k) y =
    ((Finset.univ.filter fun a : δ ↦ k a = y).card : ℝ≥0∞) *
      (Fintype.card δ : ℝ≥0∞)⁻¹ := by
  simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases heq : y = k a
  · simp [heq]
  · simp [heq, Ne.symm heq]

private theorem uniformOfFintype_map_pi_apply {ι δ γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype δ] [Nonempty δ] [DecidableEq γ] (k : ι → δ → γ) (z : ι → γ) :
    ((Cslib.Probability.PMF.uniformOfFintype (ι → δ)).map (fun x i ↦ k i (x i))) z =
    ∏ i : ι, (((Finset.univ.filter fun a : δ ↦ k i a = z i).card : ℝ≥0∞) *
      (Fintype.card δ : ℝ≥0∞)⁻¹) := by
  classical
  simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
  have hfilt : (Finset.univ.filter fun x : ι → δ ↦ (fun i ↦ k i (x i)) = z) =
      Fintype.piFinset (fun i : ι ↦ Finset.univ.filter fun a : δ ↦ k i a = z i) := by
    ext x; simp [Fintype.mem_piFinset, funext_iff]
  have hs : (∑ x : ι → δ,
      if z = (fun i ↦ k i (x i)) then (Fintype.card (ι → δ) : ℝ≥0∞)⁻¹ else 0) =
      ((Finset.univ.filter fun x : ι → δ ↦ (fun i ↦ k i (x i)) = z).card : ℝ≥0∞) *
        (Fintype.card (ι → δ) : ℝ≥0∞)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases heq : z = (fun i ↦ k i (x i))
    · simp [heq]
    · simp [heq, Ne.symm heq]
  have hcf : Fintype.card (ι → δ) = (Fintype.card δ) ^ Fintype.card ι := Fintype.card_fun
  rw [hs, hfilt, Fintype.card_piFinset, Nat.cast_prod, hcf, Nat.cast_pow, ENNReal.inv_pow,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- Coordinate-wise equality of uniform pushforwards lifts to function spaces `ι → α` / `ι → β`. -/
private theorem uniformOfFintype_pi_map_eq {ι α β γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : ι → α → γ) (g : ι → β → γ)
    (h : ∀ i : ι, (Cslib.Probability.PMF.uniformOfFintype α).map (f i) =
      (Cslib.Probability.PMF.uniformOfFintype β).map (g i)) :
    (Cslib.Probability.PMF.uniformOfFintype (ι → α)).map (fun x i ↦ f i (x i)) =
    (Cslib.Probability.PMF.uniformOfFintype (ι → β)).map (fun y i ↦ g i (y i)) := by
  classical
  ext z
  rw [uniformOfFintype_map_pi_apply f z, uniformOfFintype_map_pi_apply g z]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← uniformOfFintype_map_single_apply (f i) (z i),
    ← uniformOfFintype_map_single_apply (g i) (z i), h i]

end UniformPiHelper

/-! ### 2. `InputShare` UC Security (Section 3.3.2 Lemma 2 & Appendix C.4) -/

section InputShareUC

variable {F : Type} [Field F]

/-- Party input to `InputShare`: each party `j : Fin n` submits a `D`-dimensional vector
(honest parties clamp each entry into `{0, 1}` representing `1[x_{j,d} < p_{t,d}]`; corrupt
parties submit arbitrary `F` elements subject to the `b * (1 - b) = 0` check), or polls for its
committee aggregate share vector `Fin D → F`. -/
inductive InputShareIn (D : ℕ) (F : Type) : Type
  | submit (vals : Fin D → F)
  | poll
  deriving DecidableEq

/-- Effective submitted field value of party `j` on coordinate `d`: honest parties `j ∉ C`
always submit a genuine `{0, 1}` indicator bit; corrupt parties `j ∈ C` may submit arbitrary
field elements. -/
def effectiveLeafVal [DecidableEq F] {n D : ℕ} (C : Finset (Fin n)) (raw : Fin n → Fin D → F)
    (j : Fin n) (d : Fin D) : F :=
  if j ∈ C then raw j d else if raw j d = 0 then 0 else 1

private theorem bitDomainCheck_effectiveLeafVal_honest [DecidableEq F] {n D : ℕ}
    (C : Finset (Fin n)) (raw : Fin n → Fin D → F) {j : Fin n} (hj : j ∉ C) (d : Fin D) :
    bitDomainCheck (effectiveLeafVal C raw j d) = 0 := by
  unfold effectiveLeafVal
  simp only [hj, ↓reduceIte]
  split_ifs
  · exact bitDomainCheck_zero
  · exact bitDomainCheck_one

private theorem validatedBit_effectiveLeafVal_honest [DecidableEq F] {n D : ℕ}
    (C : Finset (Fin n)) (raw : Fin n → Fin D → F) {j : Fin n} (hj : j ∉ C) (d : Fin D) :
    validatedBit (effectiveLeafVal C raw j d) = effectiveLeafVal C raw j d :=
  validatedBit_of_check_eq_zero (bitDomainCheck_effectiveLeafVal_honest C raw hj d)

/-- Corruption admissibility for `InputShare` with base committee embedding `comm : Fin m → Fin n`
and Shamir parameters `params : Params F (Fin m)`: at most `params.threshold` committee members
are corrupted (`|I| ≤ τ`) and at least one leaf `j₀ ∉ C` is honest. -/
@[expose] def InputShareAdmissible {n m : ℕ} (comm : Fin m → Fin n) (params : Params F (Fin m))
    (C : Finset (Fin n)) : Prop :=
  (Finset.univ.filter fun i : Fin m ↦ comm i ∈ C).card ≤ params.threshold ∧
    ∃ j₀ : Fin n, j₀ ∉ C

/-- Corrupt committee subset `I ⊆ Fin m` induced by global static corruption set `C ⊆ Fin n`. -/
@[expose] def corruptCommSet {n m : ℕ} (comm : Fin m → Fin n) (C : Finset (Fin n)) :
    Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ comm i ∈ C

/-- Full adversarial view of `InputShare` in the `(F_VSSShare, F_Multiply, F_VSSReconst)`-hybrid
model (`main.tex:1553-1569`):
1. Corrupt committee members' individual VSS shares `vssShares d j k`,
2. Corrupt committee members' bit-check multiplication shares `mulShares d j k`,
3. Public bit-check openings `openChecks d j = b_{j,d} * (1 - b_{j,d})`. -/
structure InputShareView (n m D : ℕ) (F : Type) : Type where
  /-- Corrupt committee members' individual VSS shares for each coordinate and leaf. -/
  vssShares : Fin D → Fin n → Fin m → Option F
  /-- Corrupt committee members' bit-check multiplication shares for each coordinate and leaf. -/
  mulShares : Fin D → Fin n → Fin m → Option F
  /-- Publicly opened bit-domain check values `b_{j,d} * (1 - b_{j,d})`. -/
  openChecks : Fin D → Fin n → F

/-- Ideal functionality `F_InputShare` (Appendix C.4 `main.tex:1580-1607`, strictly honoring
Section 3.3.1 Leakage `main.tex:964`): collects honest `{0, 1}` bits and corrupt field values,
zeroes out any corrupt entry failing `b * (1 - b) = 0`, computes `σ_d = ∑_j validatedBit b_{j,d}`,
samples fresh uniform degree-`≤ τ` aggregate randomness `rAgg d`, delivers
`share params (rAgg d) σ_d i` to each committee member `comm i`, and leaks **ONLY** the corrupt
committee members' aggregate shares (and bit-check openings of corrupt leaves) — **ZERO leakage
of `σ_d`**. -/
noncomputable def fInputShare [Fintype F] [DecidableEq F] {n m : ℕ} (D : ℕ) (comm : Fin m → Fin n)
    (params : Params F (Fin m)) :
    IdealFunctionality n (InputShareIn D F) (Fin D → F) PUnit
      ((Fin D → Fin m → Option F) × (Fin D → Fin n → F)) where
  State := Finset (Fin n) × (Fin n → Fin D → F) × Option (Fin D → Fin m → F)
  init _ C := pure (C, fun _ _ ↦ 0, none)
  onInput p inp := fun ⟨C, raw, out⟩ ↦
    let reply : Option (Fin D → F) := by
      classical
      exact if h : ∃ i : Fin m, comm i = p then
        out.map fun sh d ↦ sh d (Classical.choose h)
      else none
    match inp with
    | .submit v => pure (reply, (C, Function.update raw p v, out))
    | .poll => pure (reply, (C, raw, out))
  onBackdoor _ := fun ⟨C, raw, out⟩ ↦
    let opens : Fin D → Fin n → F :=
      fun d j ↦ bitDomainCheck (effectiveLeafVal C raw j d)
    match out with
    | some sh =>
        pure ((fun d k ↦ if comm k ∈ C then some (sh d k) else none, opens), (C, raw, some sh))
    | none => do
        let rAgg ← ProbComp.uniform (Fin D → Randomness params)
        let sh : Fin D → Fin m → F := fun d i ↦
          let σ_d : F := ∑ j : Fin n, validatedBit (effectiveLeafVal C raw j d)
          share params (rAgg d) σ_d i
        pure ((fun d k ↦ if comm k ∈ C then some (sh d k) else none, opens), (C, raw, some sh))

/-- `InputShare` Protocol 1 (`main.tex:1451-1474`) in the `(F_VSSShare, F_Multiply,
F_VSSReconst)`-hybrid model: every leaf `j` shares each coordinate via independent uniform
degree-`≤ τ` Shamir sharing, verifies `b_{j,d} * (1 - b_{j,d}) = 0` via independent `F_Multiply`
and `F_VSSReconst`, and committee members locally sum all accepted shares. -/
noncomputable def piInputShareHybrid [Fintype F] [DecidableEq F] {n m : ℕ} (D : ℕ)
    (comm : Fin m → Fin n) (params : Params F (Fin m)) :
    Protocol n (InputShareIn D F) (Fin D → F) PUnit (InputShareView n m D F) :=
  fun _ C ↦
    { State := (Fin n → Fin D → F) × Option (InputShareView n m D F × (Fin D → Fin m → F))
      init := pure (fun _ _ ↦ 0, none)
      handle
        | .inl (p, inp) => fun ⟨raw, out⟩ ↦
            let reply : Option (Fin D → F) := by
              classical
              exact if h : ∃ i : Fin m, comm i = p then
                out.map fun pair d ↦ pair.2 d (Classical.choose h)
              else none
            match inp with
            | .submit v => pure (reply, (Function.update raw p v, out))
            | .poll => pure (reply, (raw, out))
        | .inr _ => fun ⟨raw, out⟩ ↦
            match out with
            | some pair => pure (pair.1, (raw, some pair))
            | none => do
                let rAll ← ProbOracleComp.sample
                  (ProbComp.uniform
                    ((Fin D → Fin n → Randomness params) × (Fin D → Fin n → Randomness params)))
                let rVss := rAll.1
                let rMul := rAll.2
                let b : Fin n → Fin D → F := effectiveLeafVal C raw
                let checks : Fin D → Fin n → F := fun d j ↦ bitDomainCheck (b j d)
                let vssView : Fin D → Fin n → Fin m → Option F := fun d j k ↦
                  if comm k ∈ C then some (share params (rVss d j) (b j d) k) else none
                let mulView : Fin D → Fin n → Fin m → Option F := fun d j k ↦
                  if comm k ∈ C then some (share params (rMul d j) (checks d j) k) else none
                let aggSh : Fin D → Fin m → F := fun d i ↦
                  ∑ j : Fin n, (if checks d j = 0 then (1 : F) else 0) *
                    share params (rVss d j) (b j d) i
                let view : InputShareView n m D F := ⟨vssView, mulView, checks⟩
                pure (view, (raw, some (view, aggSh))) }

/-- Zero-leakage UC simulator `S_InputShare` for `piInputShareHybrid`: receives **ONLY** the
corrupt aggregate shares `aggI` and bit-check openings from `fInputShare` (never `σ_d`!),
samples independent uniform corrupt VSS shares for `j ≠ j₀`, reconstructs `j₀`'s corrupt shares
by subtracting accepted leaves from `aggI`, and samples independent uniform bit-check shares. -/
noncomputable def simInputShare [Fintype F] [DecidableEq F] {n m : ℕ} (D : ℕ)
    (comm : Fin m → Fin n) (params : Params F (Fin m)) :
    Adversary n
      (RoutedNetQ n (InputShareIn D F) PUnit) (RoutedNetR (Fin D → F) (InputShareView n m D F))
      (RoutedNetQ n (InputShareIn D F) PUnit)
      (RoutedNetR (Fin D → F) ((Fin D → Fin m → Option F) × (Fin D → Fin n → F))) :=
  fun _ C ↦
    { State := Option (InputShareView n m D F)
      init := pure none
      handle
        | .inl (p, inp) => fun s ↦ do
            let r ← ProbOracleComp.query (.inl (p, inp))
            match r with
            | .inl o => pure (.inl o, s)
            | .inr _ => pure (.inl none, s)
        | .inr _ => fun s ↦
            match s with
            | some v => pure (.inr v, some v)
            | none => do
                let r ← ProbOracleComp.query (.inr PUnit.unit)
                let I := corruptCommSet comm C
                let resp : (Fin D → Fin m → Option F) × (Fin D → Fin n → F) :=
                  match r with
                  | .inr pair => pair
                  | .inl _ => (fun _ _ ↦ none, fun _ _ ↦ 0)
                let aggOpt := resp.1
                let checks := resp.2
                if hHon : ∃ j₀ : Fin n, j₀ ∉ C then
                  let j₀ := Classical.choose hHon
                  let coins ← ProbOracleComp.sample
                    (ProbComp.uniform
                      ((Fin D → {j : Fin n // j ≠ j₀} → I → F) ×
                       (Fin D → Fin n → Randomness params)))
                  let sO := coins.1
                  let rMul := coins.2
                  let vssView : Fin D → Fin n → Fin m → Option F := fun d j k ↦
                    if hk : k ∈ I then
                      if hj : j = j₀ then
                        some ((aggOpt d k).getD 0 -
                          ∑ j' ∈ (Finset.univ : Finset {j' : Fin n // j' ≠ j₀}),
                            (if checks d j'.1 = 0 then (1 : F) else 0) * sO d j' ⟨k, hk⟩)
                      else
                        some (sO d ⟨j, hj⟩ ⟨k, hk⟩)
                    else none
                  let mulView : Fin D → Fin n → Fin m → Option F := fun d j k ↦
                    if comm k ∈ C then some (share params (rMul d j) (checks d j) k) else none
                  let view : InputShareView n m D F := ⟨vssView, mulView, checks⟩
                  pure (.inr view, some view)
                else
                  let view : InputShareView n m D F :=
                    ⟨fun _ _ _ ↦ none, fun _ _ _ ↦ none, checks⟩
                  pure (.inr view, some view) }

private theorem simInputShare_polyBounded [Fintype F] [DecidableEq F] {n m : ℕ} (D : ℕ)
    (comm : Fin m → Fin n) (params : Params F (Fin m)) :
    (simInputShare D comm params).PolyBounded 2 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s ↦ ?_⟩
  rcases q with ⟨p, inp⟩ | _
  · simp only [simInputShare, StateT.run]
    refine ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r ↦ ?_).mono (by simp)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0
  · cases s with
    | some v => exact OracleComp.IsCostBounded.pure _ _
    | none =>
      simp only [simInputShare, StateT.run]
      refine ((OracleComp.IsCostBounded.query _).bind (m := 1) fun _ ↦ ?_).mono (by simp)
      by_cases hHon : ∃ j₀ : Fin n, j₀ ∉ C
      · simp only [hHon, ↓reduceDIte]
        exact (Machine.isQueryBounded_sample (isQueryBounded_uniform
          ((Fin D → {j : Fin n // j ≠ Classical.choose hHon} → corruptCommSet comm C → F) ×
           (Fin D → Fin n → Randomness params)))).bind (m := 0) fun _ ↦
          OracleComp.IsCostBounded.pure _ 0
      · simp only [hHon, ↓reduceDIte]
        exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Coordinate-wise lifting of `shamir_linearComb_joint_dist_eq` across `D` coordinates for
`InputShare`. -/
private theorem inputShare_joint_dist_eq [Fintype F] [DecidableEq F] {n m : ℕ} (D : ℕ)
    (comm : Fin m → Fin n) (params : Params F (Fin m)) (C : Finset (Fin n))
    (hI : (corruptCommSet comm C).card ≤ params.threshold)
    {j₀ : Fin n} (hj₀ : j₀ ∉ C) (raw : Fin n → Fin D → F) :
    let I := corruptCommSet comm C
    let b : Fin n → Fin D → F := effectiveLeafVal C raw
    let checks : Fin D → Fin n → F := fun d j ↦ bitDomainCheck (b j d)
    (Cslib.Probability.PMF.uniformOfFintype (Fin D → Fin n → Randomness params)).map
      (fun rVss ↦
        (fun d j (k : I) ↦ share params (rVss d j) (b j d) k,
         fun d (i : Fin m) ↦
           ∑ j : Fin n, (if checks d j = 0 then (1 : F) else 0) *
             share params (rVss d j) (b j d) i)) =
    (Cslib.Probability.PMF.uniformOfFintype
        ((Fin D → Randomness params) × (Fin D → {j : Fin n // j ≠ j₀} → I → F))).map
      (fun ⟨rAgg, sO⟩ ↦
        let aggSh : Fin D → Fin m → F := fun d i ↦
          share params (rAgg d) (∑ j : Fin n, validatedBit (b j d)) i
        let indiv : Fin D → Fin n → I → F := fun d j k ↦
          if hj : j = j₀ then
            aggSh d k.1 - ∑ j' ∈ (Finset.univ : Finset {j' : Fin n // j' ≠ j₀}),
              (if checks d j'.1 = 0 then (1 : F) else 0) * sO d j' k
          else sO d ⟨j, hj⟩ k
        (indiv, aggSh)) := by
  intro I b checks
  let LHS_d (d : Fin D) (r : Fin n → Randomness params) : (Fin n → I → F) × (Fin m → F) :=
    (fun j (k : I) ↦ share params (r j) (b j d) k,
     fun i : Fin m ↦
       ∑ j : Fin n, (if checks d j = 0 then (1 : F) else 0) * share params (r j) (b j d) i)
  let RHS_d (d : Fin D) (rp : Randomness params × ({j : Fin n // j ≠ j₀} → I → F)) :
      (Fin n → I → F) × (Fin m → F) :=
    let aggSh : Fin m → F := share params rp.1 (∑ j : Fin n, validatedBit (b j d))
    let indiv : Fin n → I → F := fun j k ↦
      if hj : j = j₀ then
        aggSh k.1 - ∑ j' ∈ (Finset.univ : Finset {j' : Fin n // j' ≠ j₀}),
          (if checks d j'.1 = 0 then (1 : F) else 0) * rp.2 j' k
      else rp.2 ⟨j, hj⟩ k
    (indiv, aggSh)
  have hcoord : ∀ d : Fin D,
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Randomness params)).map (LHS_d d) =
      (Cslib.Probability.PMF.uniformOfFintype
          (Randomness params × ({j : Fin n // j ≠ j₀} → I → F))).map (RHS_d d) := by
    intro d
    let coeff : Fin n → F := fun j ↦ if checks d j = 0 then 1 else 0
    have hc₀ : coeff j₀ = 1 := by
      simp [coeff, checks, b, bitDomainCheck_effectiveLeafVal_honest C raw hj₀ d]
    have hsec_eq : ∑ j : Fin n, coeff j * b j d = ∑ j : Fin n, validatedBit (b j d) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h0 : checks d j = 0
      · simp [coeff, h0, validatedBit_of_check_eq_zero h0]
      · simp [coeff, h0, validatedBit_of_check_ne_zero h0]
    have hmain := shamir_linearComb_joint_dist_eq params I hI j₀ coeff (fun j ↦ b j d)
      (by rw [hc₀]; exact one_ne_zero)
    rw [hmain, ← PMF.map_id (linearCombSimDist params I j₀ coeff (fun j ↦ b j d)),
      linearCombSimDist_map]
    have huf : ∀ (i₁ i₂ : Fintype (Randomness params × ({j : Fin n // j ≠ j₀} → I → F)))
        (h₁ h₂ : Nonempty (Randomness params × ({j : Fin n // j ≠ j₀} → I → F))),
        @Cslib.Probability.PMF.uniformOfFintype _ i₁ h₁ =
        @Cslib.Probability.PMF.uniformOfFintype _ i₂ h₂ := fun i₁ i₂ _ _ ↦ by
      cases Subsingleton.elim i₁ i₂; rfl
    refine congrArg₂ PMF.map ?_ (huf _ _ _ _)
    funext ⟨rAgg, sO⟩
    simp only [RHS_d, hsec_eq, hc₀, inv_one, one_mul, id_eq]
    rfl
  have hpi := uniformOfFintype_pi_map_eq LHS_d RHS_d hcoord
  have hzip := congrArg (PMF.map (Equiv.arrowProdEquivProdArrow _ _ _)) hpi
  rw [PMF.map_comp, PMF.map_comp] at hzip
  let zipE : (Fin D → Randomness params × ({j : Fin n // j ≠ j₀} → I → F)) ≃
      ((Fin D → Randomness params) × (Fin D → {j : Fin n // j ≠ j₀} → I → F)) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv zipE, PMF.map_comp]
  exact hzip

/-- **Section 3.3.2 Lemma 2 (`InputShare` UC Security, `main.tex:981-992`, Appendix C.4
`main.tex:1541-1642`)**: in the `(F_VSSShare, F_Multiply, F_VSSReconst)`-hybrid model,
`piInputShareHybrid` UC-realizes `fInputShare` with **zero distinguishing advantage** and **zero
leakage of intermediate counts `σ_d`** whenever `|I| ≤ τ` and at least one leaf `j₀ ∉ C` is
honest. -/
theorem inputShare_hybrid_uc_realizes [Fintype F] [DecidableEq F] {n m : ℕ} (D : ℕ)
    (comm : Fin m → Fin n) (params : Params F (Fin m)) :
    ThresholdRealizes (InputShareAdmissible comm params)
      (piInputShareHybrid D comm params) (fInputShare D comm params) := by
  refine thresholdRealizes_of_perfectCoupling _ _ _ (simInputShare D comm params) 2
    (simInputShare_polyBounded D comm params) ?_
  intro κ C ⟨hI, hHon⟩
  let I := corruptCommSet comm C
  let j₀ := Classical.choose hHon
  have hj₀ : j₀ ∉ C := Classical.choose_spec hHon
  let R : ((Fin n → Fin D → F) × Option (InputShareView n m D F × (Fin D → Fin m → F))) →
      (Option (InputShareView n m D F) ×
        (Finset (Fin n) × (Fin n → Fin D → F) × Option (Fin D → Fin m → F))) → Prop :=
    fun s₁ s₂ ↦
      s₂.2.1 = C ∧ s₁.1 = s₂.2.2.1 ∧
      ((s₁.2 = none ∧ s₂.1 = none ∧ s₂.2.2.2 = none) ∨
       ∃ vw sh, s₁.2 = some (vw, sh) ∧ s₂.1 = some vw ∧ s₂.2.2.2 = some sh)
  refine ⟨R, PMF.pure ((fun _ _ ↦ 0, none), (none, (C, fun _ _ ↦ 0, none))),
    by simp [corruptRouter, piInputShareHybrid],
    by simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, simInputShare,
      fInputShare, IdealFunctionality.toProtocol, corruptRouter], ?_, ?_⟩
  · intro p hp
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · intro q ⟨raw₁, out₁⟩ ⟨sSim, ⟨C', raw₂, out₂⟩⟩ ⟨hCeq, hraw, hmode⟩
    dsimp only at hCeq hraw hmode
    rcases hCeq.symm with rfl
    rcases hraw with rfl
    rcases q with ⟨p, inp⟩ | ⟨⟨p, inp⟩ | ⟨⟩⟩
    · erw [closeEval_corruptRouter_inl, closeEval_execMachine_ideal_inl]
      by_cases hp : p ∈ C
      · simp only [hp, ↓reduceIte]
        exact exists_coupling_pure R ⟨rfl, rfl, hmode⟩
      · simp only [hp, ↓reduceIte]
        cases inp with
        | submit v =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, sh, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval
                (((piInputShareHybrid D comm params κ C).handle (.inl (p, .submit v))).run
                  (raw₁, none)) =
                PMF.pure (none, (Function.update raw₁ p v, none)) := by
              classical
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [piInputShareHybrid, hex, StateT.run]
            have h2 : (((fInputShare D comm params).onInput p (.submit v)).run
                (C, raw₁, none)).eval.map
                (fun r ↦ (r.1, ((none : Option (InputShareView n m D F)), r.2))) =
                PMF.pure (none, (none, (C, Function.update raw₁ p v, none))) := by
              classical
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [fInputShare, hex, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · classical
            let rep : Option (Fin D → F) :=
              if h : ∃ i : Fin m, comm i = p then some fun d ↦ sh d (Classical.choose h) else none
            have h1 : Machine.closeEval
                (((piInputShareHybrid D comm params κ C).handle (.inl (p, .submit v))).run
                  (raw₁, some (vw, sh))) =
                PMF.pure (rep, (Function.update raw₁ p v, some (vw, sh))) := by
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [piInputShareHybrid, hex, rep, StateT.run]
            have h2 : (((fInputShare D comm params).onInput p (.submit v)).run
                (C, raw₁, some sh)).eval.map (fun r ↦ (r.1, (some vw, r.2))) =
                PMF.pure (rep, (some vw, (C, Function.update raw₁ p v, some sh))) := by
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [fInputShare, hex, rep, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, sh, rfl, rfl, rfl⟩⟩
        | poll =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, sh, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval
                (((piInputShareHybrid D comm params κ C).handle (.inl (p, .poll))).run
                  (raw₁, none)) =
                PMF.pure (none, (raw₁, none)) := by
              classical
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [piInputShareHybrid, hex, StateT.run]
            have h2 : (((fInputShare D comm params).onInput p .poll).run (C, raw₁, none)).eval.map
                (fun r ↦ (r.1, ((none : Option (InputShareView n m D F)), r.2))) =
                PMF.pure (none, (none, (C, raw₁, none))) := by
              classical
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [fInputShare, hex, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · classical
            let rep : Option (Fin D → F) :=
              if h : ∃ i : Fin m, comm i = p then some fun d ↦ sh d (Classical.choose h) else none
            have h1 : Machine.closeEval
                (((piInputShareHybrid D comm params κ C).handle (.inl (p, .poll))).run
                  (raw₁, some (vw, sh))) =
                PMF.pure (rep, (raw₁, some (vw, sh))) := by
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [piInputShareHybrid, hex, rep, StateT.run]
            have h2 : (((fInputShare D comm params).onInput p .poll).run
                (C, raw₁, some sh)).eval.map (fun r ↦ (r.1, (some vw, r.2))) =
                PMF.pure (rep, (some vw, (C, raw₁, some sh))) := by
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [fInputShare, hex, rep, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, sh, rfl, rfl, rfl⟩⟩
    · erw [closeEval_execMachine_ideal_inr]
      by_cases hp : p ∈ C
      · cases inp with
        | submit v =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, sh, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval
                (((corruptRouter C (piInputShareHybrid D comm params κ C)).handle
                  (.inr (.inl (p, .submit v)))).run (raw₁, none)) =
                PMF.pure (.inl none, (Function.update raw₁ p v, none)) := by
              erw [closeEval_corruptRouter_inr_inl]
              classical
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [piInputShareHybrid, hp, hex, StateT.run, PMF.map] <;> rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fInputShare D comm params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec n (InputShareIn D F) (Fin D → F))
                    (((simInputShare D comm params κ C).handle (.inl (p, .submit v))).run none))
                  (C, raw₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl none, (none, (C, Function.update raw₁ p v, none))) := by
              simp only [simInputShare, StateT.run, Machine.liftRightProgram_bind,
                Machine.liftRightProgram_query]
              erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
              classical
              by_cases hex : ∃ i : Fin m, comm i = p
              · simp only [hp, ↓reduceIte, fInputShare, hex, ↓reduceDIte, Option.map_none,
                  StateT.run, ProbOracleComp.sample_pure, map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map]; rfl
              · simp only [hp, ↓reduceIte, fInputShare, hex, ↓reduceDIte,
                  StateT.run, ProbOracleComp.sample_pure, map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map]; rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · classical
            let rep : Option (Fin D → F) :=
              if h : ∃ i : Fin m, comm i = p then some fun d ↦ sh d (Classical.choose h) else none
            have h1 : Machine.closeEval
                (((corruptRouter C (piInputShareHybrid D comm params κ C)).handle
                  (.inr (.inl (p, .submit v)))).run (raw₁, some (vw, sh))) =
                PMF.pure (.inl rep, (Function.update raw₁ p v, some (vw, sh))) := by
              erw [closeEval_corruptRouter_inr_inl]
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [piInputShareHybrid, hp, hex, rep, StateT.run, PMF.map] <;> rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fInputShare D comm params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec n (InputShareIn D F) (Fin D → F))
                    (((simInputShare D comm params κ C).handle
                      (.inl (p, .submit v))).run (some vw)))
                  (C, raw₁, some sh))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl rep, (some vw, (C, Function.update raw₁ p v, some sh))) := by
              simp only [simInputShare, StateT.run, Machine.liftRightProgram_bind,
                Machine.liftRightProgram_query]
              erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
              by_cases hex : ∃ i : Fin m, comm i = p
              · simp only [hp, ↓reduceIte, fInputShare, hex, ↓reduceDIte, Option.map_some,
                  StateT.run, ProbOracleComp.sample_pure, map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map, rep, hex]; rfl
              · simp only [hp, ↓reduceIte, fInputShare, hex, ↓reduceDIte,
                  StateT.run, ProbOracleComp.sample_pure, map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map, rep, hex]; rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, sh, rfl, rfl, rfl⟩⟩
        | poll =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, sh, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval
                (((corruptRouter C (piInputShareHybrid D comm params κ C)).handle
                  (.inr (.inl (p, .poll)))).run (raw₁, none)) =
                PMF.pure (.inl none, (raw₁, none)) := by
              erw [closeEval_corruptRouter_inr_inl]
              classical
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [piInputShareHybrid, hp, hex, StateT.run, PMF.map] <;> rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fInputShare D comm params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec n (InputShareIn D F) (Fin D → F))
                    (((simInputShare D comm params κ C).handle (.inl (p, .poll))).run none))
                  (C, raw₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl none, (none, (C, raw₁, none))) := by
              simp only [simInputShare, StateT.run, Machine.liftRightProgram_bind,
                Machine.liftRightProgram_query]
              erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
              classical
              by_cases hex : ∃ i : Fin m, comm i = p
              · simp only [hp, ↓reduceIte, fInputShare, hex, ↓reduceDIte, Option.map_none,
                  StateT.run, ProbOracleComp.sample_pure, map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map]; rfl
              · simp only [hp, ↓reduceIte, fInputShare, hex, ↓reduceDIte,
                  StateT.run, ProbOracleComp.sample_pure, map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map]; rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · classical
            let rep : Option (Fin D → F) :=
              if h : ∃ i : Fin m, comm i = p then some fun d ↦ sh d (Classical.choose h) else none
            have h1 : Machine.closeEval
                (((corruptRouter C (piInputShareHybrid D comm params κ C)).handle
                  (.inr (.inl (p, .poll)))).run (raw₁, some (vw, sh))) =
                PMF.pure (.inl rep, (raw₁, some (vw, sh))) := by
              erw [closeEval_corruptRouter_inr_inl]
              by_cases hex : ∃ i : Fin m, comm i = p <;>
                simp [piInputShareHybrid, hp, hex, rep, StateT.run, PMF.map] <;> rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fInputShare D comm params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec n (InputShareIn D F) (Fin D → F))
                    (((simInputShare D comm params κ C).handle (.inl (p, .poll))).run (some vw)))
                  (C, raw₁, some sh))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl rep, (some vw, (C, raw₁, some sh))) := by
              simp only [simInputShare, StateT.run, Machine.liftRightProgram_bind,
                Machine.liftRightProgram_query]
              erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
              by_cases hex : ∃ i : Fin m, comm i = p
              · simp only [hp, ↓reduceIte, fInputShare, hex, ↓reduceDIte, Option.map_some,
                  StateT.run, ProbOracleComp.sample_pure, map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map, rep, hex]; rfl
              · simp only [hp, ↓reduceIte, fInputShare, hex, ↓reduceDIte,
                  StateT.run, ProbOracleComp.sample_pure, map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map, rep, hex]; rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, sh, rfl, rfl, rfl⟩⟩
      · have h1 : Machine.closeEval
            (((corruptRouter C (piInputShareHybrid D comm params κ C)).handle
              (.inr (.inl (p, inp)))).run (raw₁, out₁)) =
            PMF.pure (.inl none, (raw₁, out₁)) := by
          erw [closeEval_corruptRouter_inr_inl]
          simp [hp]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fInputShare D comm params).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec n (InputShareIn D F) (Fin D → F))
                (((simInputShare D comm params κ C).handle (.inl (p, inp))).run sSim))
              (C, raw₁, out₂))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inl none, (sSim, (C, raw₁, out₂))) := by
          simp only [simInputShare, StateT.run, Machine.liftRightProgram_bind,
            Machine.liftRightProgram_query]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
          simp only [hp, ↓reduceIte]
          erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
            Machine.closeEval_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, hmode⟩
    · -- Network trigger: exact joint-distribution coupling via `inputShare_joint_dist_eq`!
      erw [closeEval_execMachine_ideal_inr]
      rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, sh, rfl, rfl, rfl⟩
      · let b : Fin n → Fin D → F := effectiveLeafVal C raw₁
        let checks : Fin D → Fin n → F := fun d j ↦ bitDomainCheck (b j d)
        let mkView : ((Fin D → Fin n → I → F) × (Fin D → Fin m → F)) ×
            (Fin D → Fin n → Randomness params) → InputShareView n m D F :=
          fun ⟨⟨indiv, _⟩, rMul⟩ ↦
            ⟨fun d j k ↦ if hk : k ∈ I then some (indiv d j ⟨k, hk⟩) else none,
             fun d j k ↦ if comm k ∈ C then some (share params (rMul d j) (checks d j) k) else none,
             checks⟩
        have hbase := inputShare_joint_dist_eq D comm params C hI hj₀ raw₁
        have hjoint :
            (Cslib.Probability.PMF.uniformOfFintype
                ((Fin D → Fin n → Randomness params) × (Fin D → Fin n → Randomness params))).map
              (fun ⟨rVss, rMul⟩ ↦
                ((fun d j (k : I) ↦ share params (rVss d j) (b j d) k,
                  fun d (i : Fin m) ↦
                    ∑ j : Fin n, (if checks d j = 0 then (1 : F) else 0) *
                      share params (rVss d j) (b j d) i), rMul)) =
            (Cslib.Probability.PMF.uniformOfFintype
                ((Fin D → Randomness params) ×
                  ((Fin D → {j : Fin n // j ≠ j₀} → I → F) ×
                    (Fin D → Fin n → Randomness params)))).map
              (fun ⟨rAgg, sO, rMul⟩ ↦
                let aggSh : Fin D → Fin m → F := fun d i ↦
                  share params (rAgg d) (∑ j : Fin n, validatedBit (b j d)) i
                let indiv : Fin D → Fin n → I → F := fun d j k ↦
                  if hj : j = j₀ then
                    aggSh d k.1 - ∑ j' ∈ (Finset.univ : Finset {j' : Fin n // j' ≠ j₀}),
                      (if checks d j'.1 = 0 then (1 : F) else 0) * sO d j' k
                  else sO d ⟨j, hj⟩ k
                ((indiv, aggSh), rMul)) := by
          let assocE : ((Fin D → Randomness params) × (Fin D → {j : Fin n // j ≠ j₀} → I → F)) ×
              (Fin D → Fin n → Randomness params) ≃
              ((Fin D → Randomness params) ×
                ((Fin D → {j : Fin n // j ≠ j₀} → I → F) × (Fin D → Fin n → Randomness params))) :=
            Equiv.prodAssoc _ _ _
          conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv assocE, PMF.map_comp]
          rw [← Cslib.Probability.PMF.uniformOfFintype_prod,
            ← Cslib.Probability.PMF.uniformOfFintype_prod,
            PMF.map_bind, PMF.map_bind]
          have hlhs :
              ((Cslib.Probability.PMF.uniformOfFintype (Fin D → Fin n → Randomness params)).bind
                fun rVss ↦
                  (Cslib.Probability.PMF.uniformOfFintype (Fin D → Fin n → Randomness params)).map
                    fun rMul ↦
                      ((fun d j (k : I) ↦ share params (rVss d j) (b j d) k,
                        fun d i ↦ ∑ j : Fin n, (if checks d j = 0 then (1 : F) else 0) *
                          share params (rVss d j) (b j d) i), rMul)) =
              ((Cslib.Probability.PMF.uniformOfFintype (Fin D → Fin n → Randomness params)).map
                fun rVss ↦
                  (fun d j (k : I) ↦ share params (rVss d j) (b j d) k,
                   fun d i ↦ ∑ j : Fin n, (if checks d j = 0 then (1 : F) else 0) *
                     share params (rVss d j) (b j d) i)).bind
                (fun pair ↦
                  (Cslib.Probability.PMF.uniformOfFintype
                    (Fin D → Fin n → Randomness params)).map fun rMul ↦ (pair, rMul)) := by
            rw [PMF.bind_map]; rfl
          have hrhs :
              ((Cslib.Probability.PMF.uniformOfFintype
                  ((Fin D → Randomness params) × (Fin D → {j : Fin n // j ≠ j₀} → I → F))).bind
                fun x ↦
                  (Cslib.Probability.PMF.uniformOfFintype (Fin D → Fin n → Randomness params)).map
                    fun rMul ↦
                      (let aggSh : Fin D → Fin m → F := fun d i ↦
                        share params (x.1 d) (∑ j : Fin n, validatedBit (b j d)) i
                       let indiv : Fin D → Fin n → I → F := fun d j k ↦
                         if hj : j = j₀ then
                           aggSh d k.1 - ∑ j' ∈ (Finset.univ : Finset {j' : Fin n // j' ≠ j₀}),
                             (if checks d j'.1 = 0 then (1 : F) else 0) * x.2 d j' k
                         else x.2 d ⟨j, hj⟩ k
                       (indiv, aggSh), rMul)) =
              ((Cslib.Probability.PMF.uniformOfFintype
                  ((Fin D → Randomness params) × (Fin D → {j : Fin n // j ≠ j₀} → I → F))).map
                fun x ↦
                  let aggSh : Fin D → Fin m → F := fun d i ↦
                    share params (x.1 d) (∑ j : Fin n, validatedBit (b j d)) i
                  let indiv : Fin D → Fin n → I → F := fun d j k ↦
                    if hj : j = j₀ then
                      aggSh d k.1 - ∑ j' ∈ (Finset.univ : Finset {j' : Fin n // j' ≠ j₀}),
                        (if checks d j'.1 = 0 then (1 : F) else 0) * x.2 d j' k
                    else x.2 d ⟨j, hj⟩ k
                  (indiv, aggSh)).bind
                (fun pair ↦
                  (Cslib.Probability.PMF.uniformOfFintype
                    (Fin D → Fin n → Randomness params)).map fun rMul ↦ (pair, rMul)) := by
            rw [PMF.bind_map]; rfl
          conv_lhs => arg 2; ext rVss; rw [PMF.map_comp]
          conv_rhs => arg 2; ext x; rw [PMF.map_comp]
          exact hlhs.trans ((congrArg (fun p ↦ p.bind fun pair ↦
            (Cslib.Probability.PMF.uniformOfFintype (Fin D → Fin n → Randomness params)).map
              fun rMul ↦ (pair, rMul)) hbase).trans hrhs.symm)
        have h1 : Machine.closeEval
            (((corruptRouter C (piInputShareHybrid D comm params κ C)).handle
              (.inr (.inr PUnit.unit))).run (raw₁, none)) =
            ((Cslib.Probability.PMF.uniformOfFintype
                ((Fin D → Fin n → Randomness params) × (Fin D → Fin n → Randomness params))).map
              (fun ⟨rVss, rMul⟩ ↦
                ((fun d j (k : I) ↦ share params (rVss d j) (b j d) k,
                  fun d (i : Fin m) ↦
                    ∑ j : Fin n, (if checks d j = 0 then (1 : F) else 0) *
                      share params (rVss d j) (b j d) i), rMul))).map
              (fun t ↦ (.inr (mkView t), (raw₁, some (mkView t, t.1.2)))) := by
          erw [closeEval_corruptRouter_inr_inr]
          rw [PMF.map_comp]
          simp only [piInputShareHybrid, StateT.run, Machine.closeEval_bind,
            Machine.closeEval_sample, Machine.closeEval_pure, ProbComp.eval_uniform,
            PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply, Prod.map_apply, id_eq]
          congr 1
          funext ⟨rVss, rMul⟩
          refine congrArg (fun v : InputShareView n m D F ↦
            PMF.pure (Sum.inr v, raw₁, some (v, fun d i ↦
              ∑ j : Fin n, (if checks d j = 0 then (1 : F) else 0) *
                share params (rVss d j) (b j d) i))) ?_
          simp only [mkView, InputShareView.mk.injEq]
          refine ⟨?_, rfl, rfl⟩
          funext d j k
          by_cases hk : comm k ∈ C
          · have hkI : k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
            simp [hk, hkI, b]
          · have hkI : k ∉ I := fun h ↦ hk (Finset.mem_filter.mp h).2
            simp [hk, hkI]
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fInputShare D comm params).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec n (InputShareIn D F) (Fin D → F))
                (((simInputShare D comm params κ C).handle (.inr PUnit.unit)).run none))
              (C, raw₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            ((Cslib.Probability.PMF.uniformOfFintype
                ((Fin D → Randomness params) ×
                  ((Fin D → {j : Fin n // j ≠ j₀} → I → F) ×
                    (Fin D → Fin n → Randomness params)))).map
              (fun ⟨rAgg, sO, rMul⟩ ↦
                let aggSh : Fin D → Fin m → F := fun d i ↦
                  share params (rAgg d) (∑ j : Fin n, validatedBit (b j d)) i
                let indiv : Fin D → Fin n → I → F := fun d j k ↦
                  if hj : j = j₀ then
                    aggSh d k.1 - ∑ j' ∈ (Finset.univ : Finset {j' : Fin n // j' ≠ j₀}),
                      (if checks d j'.1 = 0 then (1 : F) else 0) * sO d j' k
                  else sO d ⟨j, hj⟩ k
                ((indiv, aggSh), rMul))).map
              (fun t ↦ (.inr (mkView t), (some (mkView t), (C, raw₁, some t.1.2)))) := by
          simp only [simInputShare, StateT.run, hHon, ↓reduceDIte,
            Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
            Machine.liftRightProgram_sample, Machine.liftRightProgram_pure]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
          simp only [fInputShare, StateT.run, ProbOracleComp.sample_bind,
            ProbOracleComp.sample_pure, map_bind, map_pure,
            Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_pure]
          erw [Machine.closeEval_bind, Machine.closeEval_bind, Machine.closeEval_sample]
          simp only [ProbComp.eval_uniform]
          rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_comp, PMF.map_bind,
            PMF.bind_bind, PMF.map_bind]
          congr 1
          funext rAgg
          erw [Machine.closeEval_pure, PMF.pure_bind,
            Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
            ProbComp.eval_uniform]
          simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply,
            Machine.closeEval_pure, Prod.map_apply, id_eq]
          have huf : ∀ (i₁ i₂ : Fintype ((Fin D → {j : Fin n // j ≠ j₀} → I → F) ×
                (Fin D → Fin n → Randomness params)))
              (h₁ h₂ : Nonempty ((Fin D → {j : Fin n // j ≠ j₀} → I → F) ×
                (Fin D → Fin n → Randomness params))),
              @Cslib.Probability.PMF.uniformOfFintype _ i₁ h₁ =
              @Cslib.Probability.PMF.uniformOfFintype _ i₂ h₂ := fun i₁ i₂ _ _ ↦ by
            cases Subsingleton.elim i₁ i₂; rfl
          refine congrArg₂ PMF.bind (huf _ _ _ _) ?_
          funext ⟨sO, rMul⟩
          refine congrArg (fun v : InputShareView n m D F ↦
            PMF.pure (Sum.inr v, some v, C, raw₁, some fun d i ↦
              share params (rAgg d) (∑ j : Fin n, validatedBit (b j d)) i)) ?_
          simp only [mkView, InputShareView.mk.injEq]
          refine ⟨?_, rfl, rfl⟩
          funext d j k
          by_cases hk : k ∈ I
          · have hkc : comm k ∈ C := (Finset.mem_filter.mp hk).2
            by_cases hj : j = j₀ <;>
              simp only [hk, hkc, hj, ↓reduceDIte, ↓reduceIte, Option.getD_some, I, j₀, b, checks]
          · simp only [hk, ↓reduceDIte, I]
        rw [h1, h2]
        exact exists_coupling_of_pmf_eq hjoint
          (fun t ↦ Sum.inr (mkView t))
          (fun t ↦ (raw₁, some (mkView t, t.1.2)))
          (fun t ↦ (some (mkView t), (C, raw₁, some t.1.2)))
          R (fun t ↦ ⟨rfl, rfl, Or.inr ⟨mkView t, t.1.2, rfl, rfl, rfl⟩⟩)
      · have h1 : Machine.closeEval
            (((corruptRouter C (piInputShareHybrid D comm params κ C)).handle
              (.inr (.inr PUnit.unit))).run (raw₁, some (vw, sh))) =
            PMF.pure (.inr vw, (raw₁, some (vw, sh))) := by
          erw [closeEval_corruptRouter_inr_inr]
          simp [piInputShareHybrid, StateT.run, PMF.map]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fInputShare D comm params).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec n (InputShareIn D F) (Fin D → F))
                (((simInputShare D comm params κ C).handle (.inr PUnit.unit)).run (some vw)))
              (C, raw₁, some sh))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inr vw, (some vw, (C, raw₁, some sh))) := by
          simp only [simInputShare, StateT.run, Machine.liftRightProgram_pure]
          erw [Machine.runFrom_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, sh, rfl, rfl, rfl⟩⟩

/-- Canetti UC composition for `InputShare` sub-protocols: replacing ideal `fVSSSubShare` inside
any polynomially bounded `HybridProtocol` caller `ρ` (such as an `InputShare` wrapper) by
concrete bivariate `piVSSSubShare` preserves threshold UC realization. -/
theorem inputShare_subprotocol_uc_compose [Fintype F] {m : ℕ} {In Out NetQ NetR : Type}
    (params : Params F (Fin m))
    (ρ : HybridProtocol m In Out NetQ NetR (SubShareIn F) (Fin m → F))
    {pρ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) :
    ThresholdEmulates (fun C : Finset (Fin m) ↦ C.card ≤ params.threshold)
      (compose ρ (piVSSSubShare params))
      (compose ρ (fVSSSubShare params).toProtocol) :=
  ThresholdEmulates.compose hρ (vssSubShare_uc_realizes params)

end InputShareUC

end Papers.arxiv_2606_19129
