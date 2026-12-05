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

import CslibFrontier.Crypto.Protocols.UC.Machine
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# UC Security of `VSS-SubShare`, `Multiply`, `Reshare`, and `BroadcastDown` (Section 3.3.2, Lemma 1)

This module completes Section 3.3.2 Lemma (`main.tex:970-977`) and Appendices C.1–C.3 for the
remaining sub-protocols of Giskard (`arXiv:2606.19129`):

* **`VSS-SubShare`** (`fVSSSubShare`, `piVSSSubShare`, `vssSubShare_uc_realizes`,
  `vssSubShare_family_uc_emulates`): multi-sender bivariate VSS sharing and multi-session Canetti
  composition via `ThresholdEmulates.composeFamily`.
* **`Multiply`** (`fMultiply`, `piMultiplyHybrid`, `fMultiply_secret_eq_mul`,
  `multiply_hybrid_uc_realizes`, `multiply_subprotocol_uc_compose`): BGW degree-reduced
  multiplication in the `F_VSSSubShare`-hybrid model and its Canetti UC composition.
* **`Reshare`** (`fReshare`, `piReshareHybrid`, `fReshare_secret_eq`,
  `reshare_hybrid_uc_realizes`, `reshare_subprotocol_uc_compose`): Protocol 2 cross-committee
  share resharing in the `F_VSSSubShare`-hybrid model and its Canetti UC composition.
* **`BroadcastDown`** (`fBroadcastDown`, `piBroadcastDown`, `broadcastDown_uc_realizes`):
  Protocol 3 majority-vote downward broadcast under `2 * τ < m`.
-/

public section

namespace Papers.arxiv_2606_19129

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.SecretSharing.Shamir
open scoped ENNReal NNReal

/-! ### 3. `VSS-SubShare`, BGW `Multiply`, and Protocol 2 `Reshare` (Hybrid + Composed UC) -/

section SubShareMulReshareUC

variable {F : Type} [Field F]

/-- Party input for `VSS-SubShare`: party `j` submits its value `x_j` to be sub-shared, or polls
for its received vector of sub-shares `Fin m → F`. -/
inductive SubShareIn (F : Type) : Type
  | submit (x : F)
  | poll
  deriving DecidableEq

/-- Ideal `F_VSSSubShare` functionality (`main.tex:957`, Asharov–Lindell [AL17]): every sender
`j : Fin m` shares its secret `x j` via an independent uniform degree-`≤ τ` Shamir polynomial
under `params_dst`, delivering `fun j ↦ share params_dst (r j) (x j) i` to each recipient `i` and
leaking ONLY corrupt recipients' sub-shares on the backdoor. -/
noncomputable def fVSSSubShare [Fintype F] {m : ℕ} (params : Params F (Fin m)) :
    IdealFunctionality m (SubShareIn F) (Fin m → F) PUnit (Fin m → Fin m → Option F) where
  State := Finset (Fin m) × (Fin m → F) × Option (Fin m → Fin m → F)
  init _ C := pure (C, fun _ ↦ 0, none)
  onInput i inp := fun ⟨C, x, out⟩ ↦
    match inp with
    | .submit v =>
        pure (out.map (fun tbl j ↦ tbl j i), (C, Function.update x i v, out))
    | .poll =>
        pure (out.map (fun tbl j ↦ tbl j i), (C, x, out))
  onBackdoor _ := fun ⟨C, x, out⟩ ↦
    match out with
    | some tbl =>
        pure (fun j i ↦ if i ∈ C then some (tbl j i) else none, (C, x, some tbl))
    | none => do
        let r ← ProbComp.uniform (Fin m → Randomness params)
        let tbl : Fin m → Fin m → F := fun j i ↦ share params (r j) (x j) i
        pure (fun j i ↦ if i ∈ C then some (tbl j i) else none, (C, x, some tbl))

/-- Multi-session wrapper realizing `VSS-SubShare` from `m` parallel instances of `VSS-Share`:
session `j : Fin m` runs `VSS-Share` with dealer `j`. -/
def subShareMultiWrapper (m : ℕ) (F : Type) :
    MultiHybridProtocol m m (SubShareIn F) (Fin m → F) PUnit PUnit (VSSShareIn F) F :=
  fun _ _ ↦
    { State := PUnit
      init := pure PUnit.unit
      handle
        | .inl (i, .submit v) => fun _ ↦ do
            let _ ← ProbOracleComp.query (⟨i, i, .deal v⟩ : SubSessionCall m m (VSSShareIn F))
            pure (none, PUnit.unit)
        | .inl (i, .poll) => fun _ ↦ do
            let _ ← ProbOracleComp.query (⟨i, i, .poll⟩ : SubSessionCall m m (VSSShareIn F))
            pure (none, PUnit.unit)
        | .inr _ => fun _ ↦ pure (PUnit.unit, PUnit.unit) }

theorem subShareMultiWrapper_polyBounded (m : ℕ) (F : Type) :
    (subShareMultiWrapper m F).PolyBounded 1 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q _ ↦ ?_⟩
  rcases q with ⟨i, inp⟩ | _
  · cases inp with
    | submit v =>
      simp only [subShareMultiWrapper, StateT.run]
      exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ ↦
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
    | poll =>
      simp only [subShareMultiWrapper, StateT.run]
      exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ ↦
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  · exact OracleComp.IsCostBounded.pure _ _

/-- **Section 3.3.2 Lemma (`VSS-SubShare` multi-session composition, `main.tex:971`)**:
replacing all `m` ideal `fVSSShare` instances in `subShareMultiWrapper` by bivariate
`piVSSShare` is UC-indistinguishable under `C.card ≤ params.threshold` by multi-session Canetti
composition (`ThresholdEmulates.composeFamily`). -/
theorem vssSubShare_family_uc_emulates [Fintype F] {m : ℕ} (params : Params F (Fin m)) :
    ThresholdEmulates (fun C : Finset (Fin m) ↦ C.card ≤ params.threshold)
      (composeFamily (subShareMultiWrapper m F) (fun j ↦ piVSSShare params j))
      (composeFamily (subShareMultiWrapper m F) (fun j ↦ (fVSSShare params j).toProtocol)) :=
  ThresholdEmulates.composeFamily
    (subShareMultiWrapper_polyBounded m F)
    (fun j ↦ piVSSShare_polyBounded params j)
    (fun j ↦ fVSSShare_polyBounded params j)
    (fun j ↦ vssShare_uc_realizes params j)

/-- Concrete bivariate `piVSSSubShare` protocol: every sender `j : Fin m` shares `x j` via an
independent uniform bivariate polynomial, leaking corrupt bivariate views for all `m` senders. -/
noncomputable def piVSSSubShare [Fintype F] {m : ℕ} (params : Params F (Fin m)) :
    Protocol m (SubShareIn F) (Fin m → F) PUnit (Fin m → BivCorruptView F m) :=
  fun _ C ↦
    { State := (Fin m → F) × Option ((Fin m → BivCorruptView F m) × (Fin m → Fin m → F))
      init := pure (fun _ ↦ 0, none)
      handle
        | .inl (i, .submit v) => fun ⟨x, out⟩ ↦
            pure (out.map (fun p j ↦ p.2 j i), (Function.update x i v, out))
        | .inl (i, .poll) => fun ⟨x, out⟩ ↦
            pure (out.map (fun p j ↦ p.2 j i), (x, out))
        | .inr _ => fun ⟨x, out⟩ ↦
            match out with
            | some p => pure (p.1, (x, some p))
            | none => do
                let rP ← ProbOracleComp.sample
                  (ProbComp.uniform (Fin m → Randomness params × BivRows F params.threshold))
                let view : Fin m → BivCorruptView F m := fun j k ↦
                  let B := bivOfDecomp (x j) (rP j).1 (rP j).2
                  if k ∈ C then (bivRowPoly B (params.point k), bivColPoly B (params.point k))
                  else (0, 0)
                let tbl : Fin m → Fin m → F := fun j i ↦
                  bivEval (bivOfDecomp (x j) (rP j).1 (rP j).2) (params.point i) 0
                pure (view, (x, some (view, tbl))) }

/-- Simulator for `piVSSSubShare` querying `fVSSSubShare` once and simulating all `m` bivariate
views independently from the corrupt sub-shares. -/
noncomputable def simVSSSubShare [Fintype F] {m : ℕ} (params : Params F (Fin m)) :
    Adversary m
      (RoutedNetQ m (SubShareIn F) PUnit) (RoutedNetR (Fin m → F) (Fin m → BivCorruptView F m))
      (RoutedNetQ m (SubShareIn F) PUnit) (RoutedNetR (Fin m → F) (Fin m → Fin m → Option F)) :=
  fun _ C ↦
    { State := Option (Fin m → BivCorruptView F m)
      init := pure none
      handle
        | .inl (i, inp) => fun s ↦ do
            let r ← ProbOracleComp.query (.inl (i, inp))
            match r with
            | .inl o => pure (.inl o, s)
            | .inr _ => pure (.inl none, s)
        | .inr _ => fun s ↦
            match s with
            | some v => pure (.inr v, some v)
            | none => do
                let r ← ProbOracleComp.query (.inr PUnit.unit)
                let P ← ProbOracleComp.sample
                  (ProbComp.uniform (Fin m → BivRows F params.threshold))
                let tblOpt : Fin m → Fin m → Option F :=
                  match r with | .inr f => f | .inl _ => fun _ _ ↦ none
                let view : Fin m → BivCorruptView F m :=
                  if hC : C.card ≤ params.threshold then
                    fun j k ↦
                      let σC : C → F := fun c ↦ (tblOpt j c.1).getD 0
                      let rSim := interpCoeffs params C hC 0 σC
                      let B := bivOfDecomp 0 rSim (P j)
                      if k ∈ C then (bivRowPoly B (params.point k), bivColPoly B (params.point k))
                      else (0, 0)
                  else fun _ _ ↦ (0, 0)
                pure (.inr view, some view) }

private theorem simVSSSubShare_polyBounded [Fintype F] {m : ℕ} (params : Params F (Fin m)) :
    (simVSSSubShare params).PolyBounded 2 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s ↦ ?_⟩
  rcases q with ⟨i, inp⟩ | _
  · simp only [simVSSSubShare, StateT.run]
    refine ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r ↦ ?_).mono (by simp)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0
  · cases s with
    | some v => exact OracleComp.IsCostBounded.pure _ _
    | none =>
      simp only [simVSSSubShare, StateT.run]
      refine ((OracleComp.IsCostBounded.query _).bind (m := 1) fun _ ↦
        (Machine.isQueryBounded_sample
          (isQueryBounded_uniform (Fin m → BivRows F params.threshold))).bind (m := 0) fun _ ↦
            OracleComp.IsCostBounded.pure _ 0).mono (by simp)

/-- Coordinate-wise product lifting of `bivariateVss_joint_dist_eq` across `m` independent
senders. -/
private theorem pi_bivariateVss_joint_dist_eq [Fintype F] {m : ℕ} (params : Params F (Fin m))
    (C : Finset (Fin m)) (hC : C.card ≤ params.threshold) (x : Fin m → F) :
    (Cslib.Probability.PMF.uniformOfFintype
        (Fin m → Randomness params × BivRows F params.threshold)).map
      (fun rP ↦
        (fun j (k : C) ↦
          (bivRowPoly (bivOfDecomp (x j) (rP j).1 (rP j).2) (params.point k),
           bivColPoly (bivOfDecomp (x j) (rP j).1 (rP j).2) (params.point k)),
         fun j (i : Fin m) ↦
          bivEval (bivOfDecomp (x j) (rP j).1 (rP j).2) (params.point i) 0)) =
    (Cslib.Probability.PMF.uniformOfFintype
        ((Fin m → Randomness params) × (Fin m → BivRows F params.threshold))).map
      (fun ⟨r, P⟩ ↦
        (fun j (k : C) ↦
          let σC : C → F := fun c ↦ share params (r j) (x j) c
          let rSim := interpCoeffs params C hC 0 σC
          (bivRowPoly (bivOfDecomp 0 rSim (P j)) (params.point k),
           bivColPoly (bivOfDecomp 0 rSim (P j)) (params.point k)),
         fun j (i : Fin m) ↦ share params (r j) (x j) i)) := by
  let zipEquiv : (Fin m → Randomness params × BivRows F params.threshold) ≃
      ((Fin m → Randomness params) × (Fin m → BivRows F params.threshold)) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv zipEquiv, PMF.map_comp]
  -- Now compare fiber-by-fiber over `Fin m` using `bivariateVss_joint_dist_eq`!
  classical
  ext ⟨viewTgt, tblTgt⟩
  simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype,
    Function.comp_apply]
  let LHS_j (j : Fin m) (rp : Randomness params × BivRows F params.threshold) :=
    (fun k : C ↦
      (bivRowPoly (bivOfDecomp (x j) rp.1 rp.2) (params.point k),
       bivColPoly (bivOfDecomp (x j) rp.1 rp.2) (params.point k)),
     fun i : Fin m ↦ bivEval (bivOfDecomp (x j) rp.1 rp.2) (params.point i) 0)
  let RHS_j (j : Fin m) (rp : Randomness params × BivRows F params.threshold) :=
    (fun k : C ↦
      let σC : C → F := fun c ↦ share params rp.1 (x j) c
      let rSim := interpCoeffs params C hC 0 σC
      (bivRowPoly (bivOfDecomp 0 rSim rp.2) (params.point k),
       bivColPoly (bivOfDecomp 0 rSim rp.2) (params.point k)),
     fun i : Fin m ↦ share params rp.1 (x j) i)
  have hcount : ∀ j : Fin m,
      (Finset.univ.filter fun rp : Randomness params × BivRows F params.threshold ↦
          LHS_j j rp = (viewTgt j, tblTgt j)).card =
      (Finset.univ.filter fun rp : Randomness params × BivRows F params.threshold ↦
          RHS_j j rp = (viewTgt j, tblTgt j)).card := by
    intro j
    have hj := congrArg (fun p ↦ p (viewTgt j, tblTgt j))
      (bivariateVss_joint_dist_eq params C hC (x j))
    simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype] at hj
    have hsum_card : ∀ (g : Randomness params × BivRows F params.threshold → _),
        (∑ rp : Randomness params × BivRows F params.threshold,
          if (viewTgt j, tblTgt j) = g rp then
            (Fintype.card (Randomness params × BivRows F params.threshold) : ℝ≥0∞)⁻¹
          else 0) =
        ((Finset.univ.filter fun rp ↦ g rp = (viewTgt j, tblTgt j)).card : ℝ≥0∞) *
          (Fintype.card (Randomness params × BivRows F params.threshold) : ℝ≥0∞)⁻¹ := by
      intro g
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun rp _ ↦ ?_
      by_cases h : (viewTgt j, tblTgt j) = g rp
      · simp [h]
      · simp [h, Ne.symm h]
    change (∑ rp, if (viewTgt j, tblTgt j) = LHS_j j rp then _ else 0) =
      (∑ rp, if (viewTgt j, tblTgt j) = RHS_j j rp then _ else 0) at hj
    rw [hsum_card (LHS_j j), hsum_card (RHS_j j)] at hj
    have hinv_ne :
        (Fintype.card (Randomness params × BivRows F params.threshold) : ℝ≥0∞)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hinv_top :
        (Fintype.card (Randomness params × BivRows F params.threshold) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact Nat.cast_injective ((ENNReal.mul_left_inj hinv_ne hinv_top).mp hj)
  have hsum_eq : ∀ (g : (Fin m → Randomness params × BivRows F params.threshold) → _),
      (∑ rP, if (viewTgt, tblTgt) = g rP then
          (Fintype.card (Fin m → Randomness params × BivRows F params.threshold) : ℝ≥0∞)⁻¹
        else 0) =
      ((Finset.univ.filter fun rP ↦ g rP = (viewTgt, tblTgt)).card : ℝ≥0∞) *
        (Fintype.card (Fin m → Randomness params × BivRows F params.threshold) : ℝ≥0∞)⁻¹ := by
    intro g
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun rP _ ↦ ?_
    by_cases h : (viewTgt, tblTgt) = g rP
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsum_eq, hsum_eq]
  congr 1
  have hL : (Finset.univ.filter fun rP : Fin m → Randomness params × BivRows F params.threshold ↦
      (fun j k ↦ (LHS_j j (rP j)).1 k, fun j i ↦ (LHS_j j (rP j)).2 i) = (viewTgt, tblTgt)) =
      Fintype.piFinset (fun j ↦ Finset.univ.filter fun rp ↦
        LHS_j j rp = (viewTgt j, tblTgt j)) := by
    ext rP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Prod.ext_iff,
      funext_iff]
    exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  have hR : (Finset.univ.filter fun rP : Fin m → Randomness params × BivRows F params.threshold ↦
      (fun j k ↦ (RHS_j j (rP j)).1 k, fun j i ↦ (RHS_j j (rP j)).2 i) = (viewTgt, tblTgt)) =
      Fintype.piFinset (fun j ↦ Finset.univ.filter fun rp ↦
        RHS_j j rp = (viewTgt j, tblTgt j)) := by
    ext rP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Prod.ext_iff,
      funext_iff]
    exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  have heq_card :
      (Finset.univ.filter fun rP : Fin m → Randomness params × BivRows F params.threshold ↦
        (fun j k ↦ (LHS_j j (rP j)).1 k, fun j i ↦ (LHS_j j (rP j)).2 i) =
          (viewTgt, tblTgt)).card =
      (Finset.univ.filter fun rP : Fin m → Randomness params × BivRows F params.threshold ↦
        (fun j k ↦ (RHS_j j (rP j)).1 k, fun j i ↦ (RHS_j j (rP j)).2 i) =
          (viewTgt, tblTgt)).card := by
    rw [hL, hR, Fintype.card_piFinset, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun j _ ↦ hcount j
  exact congrArg (Nat.cast : ℕ → ℝ≥0∞) heq_card

/-- **Section 3.3.2 Lemma (`VSS-SubShare` standalone UC realization, `main.tex:971`)**:
`piVSSSubShare` UC-realizes `fVSSSubShare` with zero distinguishing advantage against every
static corruption set `C` with `C.card ≤ params.threshold`. -/
theorem vssSubShare_uc_realizes [Fintype F] {m : ℕ} (params : Params F (Fin m)) :
    ThresholdRealizes (fun C : Finset (Fin m) ↦ C.card ≤ params.threshold)
      (piVSSSubShare params) (fVSSSubShare params) := by
  refine thresholdRealizes_of_perfectCoupling _ _ _ (simVSSSubShare params) 2
    (simVSSSubShare_polyBounded params) ?_
  intro κ C hC
  let R : ((Fin m → F) × Option ((Fin m → BivCorruptView F m) × (Fin m → Fin m → F))) →
      (Option (Fin m → BivCorruptView F m) ×
        (Finset (Fin m) × (Fin m → F) × Option (Fin m → Fin m → F))) → Prop :=
    fun s₁ s₂ ↦
      s₂.2.1 = C ∧ s₁.1 = s₂.2.2.1 ∧
      ((s₁.2 = none ∧ s₂.1 = none ∧ s₂.2.2.2 = none) ∨
       ∃ v tbl, s₁.2 = some (v, tbl) ∧ s₂.1 = some v ∧ s₂.2.2.2 = some tbl)
  refine ⟨R, PMF.pure ((fun _ ↦ 0, none), (none, (C, fun _ ↦ 0, none))),
    by simp [corruptRouter, piVSSSubShare],
    by simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, simVSSSubShare,
      fVSSSubShare, IdealFunctionality.toProtocol, corruptRouter], ?_, ?_⟩
  · intro p hp
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · intro q ⟨x₁, out₁⟩ ⟨sSim, ⟨C', x₂, out₂⟩⟩ ⟨hCeq, hx, hmode⟩
    dsimp only at hCeq hx hmode
    rcases hCeq.symm with rfl
    rcases hx with rfl
    rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨⟩⟩
    · erw [closeEval_corruptRouter_inl, closeEval_execMachine_ideal_inl]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        exact exists_coupling_pure R ⟨rfl, rfl, hmode⟩
      · simp only [hi, ↓reduceIte]
        cases inp with
        | submit v =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, tbl, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval
                (((piVSSSubShare params κ C).handle (.inl (i, .submit v))).run (x₁, none)) =
                PMF.pure (none, (Function.update x₁ i v, none)) := by
              simp [piVSSSubShare, StateT.run]
            have h2 : (((fVSSSubShare params).onInput i (.submit v)).run (C, x₁, none)).eval.map
                (fun p ↦ (p.1, ((none : Option (Fin m → BivCorruptView F m)), p.2))) =
                PMF.pure (none, (none, (C, Function.update x₁ i v, none))) := by
              simp [fVSSSubShare, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · have h1 : Machine.closeEval
                (((piVSSSubShare params κ C).handle (.inl (i, .submit v))).run
                  (x₁, some (vw, tbl))) =
                PMF.pure (some fun j ↦ tbl j i, (Function.update x₁ i v, some (vw, tbl))) := by
              simp [piVSSSubShare, StateT.run]
            have h2 :
                (((fVSSSubShare params).onInput i (.submit v)).run (C, x₁, some tbl)).eval.map
                  (fun p ↦ (p.1, (some vw, p.2))) =
                PMF.pure (some fun j ↦ tbl j i,
                  (some vw, (C, Function.update x₁ i v, some tbl))) := by
              simp [fVSSSubShare, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, tbl, rfl, rfl, rfl⟩⟩
        | poll =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, tbl, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval
                (((piVSSSubShare params κ C).handle (.inl (i, .poll))).run (x₁, none)) =
                PMF.pure (none, (x₁, none)) := by
              simp [piVSSSubShare, StateT.run]
            have h2 : (((fVSSSubShare params).onInput i .poll).run (C, x₁, none)).eval.map
                (fun p ↦ (p.1, ((none : Option (Fin m → BivCorruptView F m)), p.2))) =
                PMF.pure (none, (none, (C, x₁, none))) := by
              simp [fVSSSubShare, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · have h1 : Machine.closeEval
                (((piVSSSubShare params κ C).handle (.inl (i, .poll))).run (x₁, some (vw, tbl))) =
                PMF.pure (some fun j ↦ tbl j i, (x₁, some (vw, tbl))) := by
              simp [piVSSSubShare, StateT.run]
            have h2 : (((fVSSSubShare params).onInput i .poll).run (C, x₁, some tbl)).eval.map
                (fun p ↦ (p.1, (some vw, p.2))) =
                PMF.pure (some fun j ↦ tbl j i, (some vw, (C, x₁, some tbl))) := by
              simp [fVSSSubShare, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, tbl, rfl, rfl, rfl⟩⟩
    · erw [closeEval_execMachine_ideal_inr]
      by_cases hi : i ∈ C
      · cases inp with
        | submit v =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, tbl, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval (((corruptRouter C (piVSSSubShare params κ C)).handle
                (.inr (.inl (i, .submit v)))).run (x₁, none)) =
                PMF.pure (.inl none, (Function.update x₁ i v, none)) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piVSSSubShare, hi, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fVSSSubShare params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (SubShareIn F) (Fin m → F))
                    (((simVSSSubShare params κ C).handle (.inl (i, .submit v))).run none))
                  (C, x₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl none, (none, (C, Function.update x₁ i v, none))) := by
              simp only [simVSSSubShare, StateT.run]
              exact closeEval_ideal_forward_corruptInput_mem (fVSSSubShare params) κ C hi
                (.submit v) none (C, x₁, none) (C, Function.update x₁ i v, none) none _ rfl rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · have h1 : Machine.closeEval (((corruptRouter C (piVSSSubShare params κ C)).handle
                (.inr (.inl (i, .submit v)))).run (x₁, some (vw, tbl))) =
                PMF.pure (.inl (some fun j ↦ tbl j i),
                  (Function.update x₁ i v, some (vw, tbl))) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piVSSSubShare, hi, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fVSSSubShare params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (SubShareIn F) (Fin m → F))
                    (((simVSSSubShare params κ C).handle (.inl (i, .submit v))).run (some vw)))
                  (C, x₁, some tbl))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl (some fun j ↦ tbl j i),
                  (some vw, (C, Function.update x₁ i v, some tbl))) := by
              simp only [simVSSSubShare, StateT.run]
              exact closeEval_ideal_forward_corruptInput_mem (fVSSSubShare params) κ C hi
                (.submit v) (some vw) (C, x₁, some tbl) (C, Function.update x₁ i v, some tbl)
                (some fun j ↦ tbl j i) _ rfl rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, tbl, rfl, rfl, rfl⟩⟩
        | poll =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, tbl, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval (((corruptRouter C (piVSSSubShare params κ C)).handle
                (.inr (.inl (i, .poll)))).run (x₁, none)) =
                PMF.pure (.inl none, (x₁, none)) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piVSSSubShare, hi, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fVSSSubShare params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (SubShareIn F) (Fin m → F))
                    (((simVSSSubShare params κ C).handle (.inl (i, .poll))).run none))
                  (C, x₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl none, (none, (C, x₁, none))) := by
              simp only [simVSSSubShare, StateT.run]
              exact closeEval_ideal_forward_corruptInput_mem (fVSSSubShare params) κ C hi .poll
                none (C, x₁, none) (C, x₁, none) none _ rfl rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · have h1 : Machine.closeEval (((corruptRouter C (piVSSSubShare params κ C)).handle
                (.inr (.inl (i, .poll)))).run (x₁, some (vw, tbl))) =
                PMF.pure (.inl (some fun j ↦ tbl j i), (x₁, some (vw, tbl))) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piVSSSubShare, hi, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fVSSSubShare params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (SubShareIn F) (Fin m → F))
                    (((simVSSSubShare params κ C).handle (.inl (i, .poll))).run (some vw)))
                  (C, x₁, some tbl))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl (some fun j ↦ tbl j i), (some vw, (C, x₁, some tbl))) := by
              simp only [simVSSSubShare, StateT.run]
              exact closeEval_ideal_forward_corruptInput_mem (fVSSSubShare params) κ C hi .poll
                (some vw) (C, x₁, some tbl) (C, x₁, some tbl) (some fun j ↦ tbl j i) _ rfl rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, tbl, rfl, rfl, rfl⟩⟩
      · have h1 : Machine.closeEval (((corruptRouter C (piVSSSubShare params κ C)).handle
            (.inr (.inl (i, inp)))).run (x₁, out₁)) =
            PMF.pure (.inl none, (x₁, out₁)) := by
          erw [closeEval_corruptRouter_inr_inl]
          simp [hi]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fVSSSubShare params).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (SubShareIn F) (Fin m → F))
                (((simVSSSubShare params κ C).handle (.inl (i, inp))).run sSim))
              (C, x₁, out₂))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inl none, (sSim, (C, x₁, out₂))) := by
          simp only [simVSSSubShare, StateT.run]
          exact closeEval_ideal_forward_corruptInput_not_mem (fVSSSubShare params) κ C hi inp sSim
            (C, x₁, out₂) _ rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, hmode⟩
    · erw [closeEval_execMachine_ideal_inr]
      rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, tbl, rfl, rfl, rfl⟩
      · let padView : (Fin m → C → _root_.Polynomial F × _root_.Polynomial F) →
            Fin m → BivCorruptView F m :=
          fun f j k ↦ if hk : k ∈ C then f j ⟨k, hk⟩ else (0, 0)
        have hjoint := pi_bivariateVss_joint_dist_eq params C hC x₁
        have h1 : Machine.closeEval (((corruptRouter C (piVSSSubShare params κ C)).handle
            (.inr (.inr PUnit.unit))).run (x₁, none)) =
            ((Cslib.Probability.PMF.uniformOfFintype
                (Fin m → Randomness params × BivRows F params.threshold)).map
              (fun rP ↦
                (fun j (k : C) ↦
                  (bivRowPoly (bivOfDecomp (x₁ j) (rP j).1 (rP j).2) (params.point k),
                   bivColPoly (bivOfDecomp (x₁ j) (rP j).1 (rP j).2) (params.point k)),
                 fun j (i : Fin m) ↦
                  bivEval (bivOfDecomp (x₁ j) (rP j).1 (rP j).2) (params.point i) 0))).map
              (fun p ↦ (.inr (padView p.1), (x₁, some (padView p.1, p.2)))) := by
          erw [closeEval_corruptRouter_inr_inr]
          rw [PMF.map_comp]
          simp only [piVSSSubShare, StateT.run, Machine.closeEval_bind, Machine.closeEval_sample,
            Machine.closeEval_pure, ProbComp.eval_uniform, PMF.map, PMF.bind_bind, PMF.pure_bind]
          congr 1
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fVSSSubShare params).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (SubShareIn F) (Fin m → F))
                (((simVSSSubShare params κ C).handle (.inr PUnit.unit)).run none))
              (C, x₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            ((Cslib.Probability.PMF.uniformOfFintype
                ((Fin m → Randomness params) × (Fin m → BivRows F params.threshold))).map
              (fun ⟨r, P⟩ ↦
                (fun j (k : C) ↦
                  let σC : C → F := fun c ↦ share params (r j) (x₁ j) c
                  let rSim := interpCoeffs params C hC 0 σC
                  (bivRowPoly (bivOfDecomp 0 rSim (P j)) (params.point k),
                   bivColPoly (bivOfDecomp 0 rSim (P j)) (params.point k)),
                 fun j (i : Fin m) ↦ share params (r j) (x₁ j) i))).map
              (fun p ↦ (.inr (padView p.1), (some (padView p.1), (C, x₁, some p.2)))) := by
          simp only [simVSSSubShare, StateT.run, Machine.liftRightProgram_bind,
            Machine.liftRightProgram_query, Machine.liftRightProgram_sample,
            Machine.liftRightProgram_pure]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
          simp only [fVSSSubShare, StateT.run, ProbOracleComp.sample_bind,
            ProbOracleComp.sample_pure, map_bind, map_pure,
            Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_pure]
          erw [Machine.closeEval_bind, Machine.closeEval_bind, Machine.closeEval_sample]
          simp only [ProbComp.eval_uniform, hC, ↓reduceDIte]
          rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_comp, PMF.map_bind,
            PMF.bind_bind, PMF.map_bind]
          congr 1
          funext r
          erw [Machine.closeEval_pure, PMF.pure_bind,
            Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
            ProbComp.eval_uniform]
          simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply,
            Machine.closeEval_pure, Prod.map_apply, id_eq]
          congr 1
          funext P
          congr 1
          simp [padView]
          rfl
        rw [h1, h2]
        exact exists_coupling_of_pmf_eq hjoint
          (fun p ↦ Sum.inr (padView p.1))
          (fun p ↦ (x₁, some (padView p.1, p.2)))
          (fun p ↦ (some (padView p.1), (C, x₁, some p.2)))
          R (fun p ↦ ⟨rfl, rfl, Or.inr ⟨padView p.1, p.2, rfl, rfl, rfl⟩⟩)
      · have h1 : Machine.closeEval (((corruptRouter C (piVSSSubShare params κ C)).handle
            (.inr (.inr PUnit.unit))).run (x₁, some (vw, tbl))) =
            PMF.pure (.inr vw, (x₁, some (vw, tbl))) := by
          erw [closeEval_corruptRouter_inr_inr]
          simp [piVSSSubShare, StateT.run, PMF.map]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fVSSSubShare params).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (SubShareIn F) (Fin m → F))
                (((simVSSSubShare params κ C).handle (.inr PUnit.unit)).run (some vw)))
              (C, x₁, some tbl))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inr vw, (some vw, (C, x₁, some tbl))) := by
          simp only [simVSSSubShare, StateT.run, Machine.liftRightProgram_pure]
          erw [Machine.runFrom_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, tbl, rfl, rfl, rfl⟩⟩

/-! #### 3.1 Generic Lagrange-Recombined Sub-Sharing (Covers BOTH `Multiply` AND `Reshare`!) -/

/-- Party input to a Lagrange-recombined linear sub-sharing functionality (instantiated to
BGW `Multiply` with `sec(j) = a_j * b_j` and Protocol 2 `Reshare` with `sec(j) = σ_j`). -/
inductive RecombIn (InVal : Type) : Type
  | input (v : InVal)
  | poll
  deriving DecidableEq

/-- Ideal functionality `F_Recomb` for Lagrange-recombined degree-`≤ τ` sharing: given party
inputs `x : Fin m → InVal`, secret extractor `extract : InVal → F`, and source Lagrange weights
`lam : Fin m → F`, samples a fresh uniform degree-`≤ τ` Shamir sharing of
`∑ j, lam j * extract (x j)` under `params`, delivering party `i`'s fresh share and leaking ONLY
corrupt parties' output shares on the backdoor. -/
noncomputable def fLagrangeRecomb [Fintype F] {m : ℕ} (InVal : Type) (defaultIn : InVal)
    (extract : InVal → F) (lam : Fin m → F) (params : Params F (Fin m)) :
    IdealFunctionality m (RecombIn InVal) F PUnit (Fin m → Option F) where
  State := Finset (Fin m) × (Fin m → InVal) × Option (Fin m → F)
  init _ C := pure (C, fun _ ↦ defaultIn, none)
  onInput i inp := fun ⟨C, x, out⟩ ↦
    match inp with
    | .input v => pure (out.map (· i), (C, Function.update x i v, out))
    | .poll => pure (out.map (· i), (C, x, out))
  onBackdoor _ := fun ⟨C, x, out⟩ ↦
    match out with
    | some sh => pure (fun i ↦ if i ∈ C then some (sh i) else none, (C, x, some sh))
    | none => do
        let r ← ProbComp.uniform (Randomness params)
        let aggSec : F := ∑ j : Fin m, lam j * extract (x j)
        let sh : Fin m → F := share params r aggSec
        pure (fun i ↦ if i ∈ C then some (sh i) else none, (C, x, some sh))

/-- Hybrid protocol calling `F_VSSSubShare`: each party `j` feeds `extract (x j)` into the
`VSS-SubShare` subroutine and locally recombines its received sub-shares with weights `lam`. -/
def piLagrangeRecombHybrid {m : ℕ} (InVal : Type) (defaultIn : InVal)
    (extract : InVal → F) (lam : Fin m → F) :
    HybridProtocol m (RecombIn InVal) F PUnit PUnit (SubShareIn F) (Fin m → F) :=
  fun _ _ ↦
    { State := Fin m → InVal
      init := pure (fun _ ↦ defaultIn)
      handle
        | .inl (i, .input v) => fun x ↦ do
            let sub ← ProbOracleComp.query (i, SubShareIn.submit (extract v))
            pure (sub.map fun s ↦ ∑ j : Fin m, lam j * s j, Function.update x i v)
        | .inl (i, .poll) => fun x ↦ do
            let sub ← ProbOracleComp.query (i, SubShareIn.poll)
            pure (sub.map fun s ↦ ∑ j : Fin m, lam j * s j, x)
        | .inr _ => fun x ↦ pure (PUnit.unit, x) }

theorem piLagrangeRecombHybrid_polyBounded {m : ℕ} (InVal : Type) (defaultIn : InVal)
    (extract : InVal → F) (lam : Fin m → F) :
    (piLagrangeRecombHybrid InVal defaultIn extract lam).PolyBounded 1 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q x ↦ ?_⟩
  rcases q with ⟨i, inp⟩ | _
  · cases inp with
    | input v =>
      simp only [piLagrangeRecombHybrid, StateT.run]
      exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ ↦
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
    | poll =>
      simp only [piLagrangeRecombHybrid, StateT.run]
      exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ ↦
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  · exact OracleComp.IsCostBounded.pure _ _

/-- **BGW `Multiply` Ideal Functionality** (`main.tex:958`, Appendix C.1): parties input share
pairs `(a_i, b_i)` and obtain fresh degree-`≤ τ` Shamir shares of `∑_j λ_j (a_j b_j)` (which
equals `a * b` by `reconstruct_mul_share_eq_mul` under `2 * τ < m`). -/
noncomputable def fMultiply [Fintype F] {m : ℕ} (params : Params F (Fin m)) :
    IdealFunctionality m (RecombIn (F × F)) F PUnit (Fin m → Option F) :=
  fLagrangeRecomb (F × F) (0, 0) (fun p ↦ p.1 * p.2)
    (Polynomial.lagrangeWeightAtZero params.point) params

/-- **BGW `Multiply` in the `F_VSSSubShare`-Hybrid Model**: calls `VSS-SubShare` on each party's
local product `a_i * b_i` and recombines via Lagrange weights at zero (`bgwDegreeReduceShare`). -/
noncomputable def piMultiplyHybrid {m : ℕ} (params : Params F (Fin m)) :
    HybridProtocol m (RecombIn (F × F)) F PUnit PUnit (SubShareIn F) (Fin m → F) :=
  piLagrangeRecombHybrid (F × F) (0, 0) (fun p ↦ p.1 * p.2)
    (Polynomial.lagrangeWeightAtZero params.point)

/-- **Protocol 2 `Reshare` Ideal Functionality** (`main.tex:960`, Protocol 2 `main.tex:1485-1495`):
given child committee shares `σ_i` under `params_ch`, produces fresh degree-`≤ τ` Shamir shares
of `∑_i λ_i σ_i = f(0)` under `params_pa`. -/
noncomputable def fReshare [Fintype F] {m : ℕ} (params_ch params_pa : Params F (Fin m)) :
    IdealFunctionality m (RecombIn F) F PUnit (Fin m → Option F) :=
  fLagrangeRecomb F 0 id (Polynomial.lagrangeWeightAtZero params_ch.point) params_pa

/-- **Protocol 2 `Reshare` in the `F_VSSSubShare`-Hybrid Model** (Eq. (3) `main.tex:897-902`):
each child party sub-shares its share `σ_i` under `params_pa` via `VSS-SubShare` and parent
parties locally compute `∑_i λ_i g_i(ω_r)`. -/
noncomputable def piReshareHybrid {m : ℕ} (params_ch : Params F (Fin m)) :
    HybridProtocol m (RecombIn F) F PUnit PUnit (SubShareIn F) (Fin m → F) :=
  piLagrangeRecombHybrid F 0 id (Polynomial.lagrangeWeightAtZero params_ch.point)

/-- **Exact Algebraic Correctness of `fMultiply`**: when input shares are degree-`≤ τ` Shamir
shares of `a` and `b` and `2 * τ < m`, the secret recombined by `fMultiply` is `a * b`. -/
theorem fMultiply_secret_eq_mul {m : ℕ} (params : Params F (Fin m))
    (h2t : 2 * params.threshold < m) (r₁ r₂ : Randomness params) (a b : F) :
    ∑ j : Fin m, Polynomial.lagrangeWeightAtZero params.point j *
      (share params r₁ a j * share params r₂ b j) = a * b := by
  simp_rw [mul_comm (Polynomial.lagrangeWeightAtZero params.point _)]
  rw [← Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero]
  exact reconstruct_mul_share_eq_mul params (by simpa [Fintype.card_fin] using h2t) r₁ r₂ a b

/-- **Exact Algebraic Correctness of `fReshare`**: when child shares are degree-`≤ τ` Shamir
shares of `s` and `params_ch.threshold < m`, the secret recombined by `fReshare` is `s`. -/
theorem fReshare_secret_eq {m : ℕ} (params_ch : Params F (Fin m))
    (r : Randomness params_ch) (s : F) :
    ∑ j : Fin m, Polynomial.lagrangeWeightAtZero params_ch.point j *
      share params_ch r s j = s := by
  simp_rw [mul_comm (Polynomial.lagrangeWeightAtZero params_ch.point _)]
  rw [← Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero]
  exact Polynomial.reconstruct_sharingPolynomial_eq_secret params_ch.point_injective
    ((Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ _ _ _).trans_le
      (by exact_mod_cast params_ch.threshold_lt_card))

/-- **Section 3.3.2 Lemma (`Multiply` & `Reshare` Hybrid-to-Concrete UC Composition,
`main.tex:971-976`)**: replacing `fVSSSubShare` by bivariate `piVSSSubShare` inside BOTH
`piMultiplyHybrid` and `piReshareHybrid` is UC-indistinguishable under `C.card ≤ τ` by Canetti's
UC composition theorem (`ThresholdEmulates.compose`). -/
theorem multiply_subprotocol_uc_compose [Fintype F] {m : ℕ} (params : Params F (Fin m)) :
    ThresholdEmulates (fun C : Finset (Fin m) ↦ C.card ≤ params.threshold)
      (compose (piMultiplyHybrid params) (piVSSSubShare params))
      (compose (piMultiplyHybrid params) (fVSSSubShare params).toProtocol) :=
  ThresholdEmulates.compose (piLagrangeRecombHybrid_polyBounded _ _ _ _)
    (vssSubShare_uc_realizes params)

theorem reshare_subprotocol_uc_compose [Fintype F] {m : ℕ}
    (params_ch params_pa : Params F (Fin m)) :
    ThresholdEmulates (fun C : Finset (Fin m) ↦ C.card ≤ params_pa.threshold)
      (compose (piReshareHybrid params_ch) (piVSSSubShare params_pa))
      (compose (piReshareHybrid params_ch) (fVSSSubShare params_pa).toProtocol) :=
  ThresholdEmulates.compose (piLagrangeRecombHybrid_polyBounded _ _ _ _)
    (vssSubShare_uc_realizes params_pa)

/-- **Standalone `F_VSSSubShare`-Hybrid Model Protocol for Lagrange Recombination**: models the
exact execution of `Multiply` / `Reshare` where the `m` senders invoke `F_VSSSubShare` on
`extract (x j)` (revealing corrupt sub-shares `share params (r j) (extract (x j))|_C`) and
recipients locally output the Lagrange combination
`∑ j, lam j * share params (r j) (extract (x j)) i`. -/
noncomputable def piLagrangeRecombDirect [Fintype F] {m : ℕ} (InVal : Type) (defaultIn : InVal)
    (extract : InVal → F) (lam : Fin m → F) (params : Params F (Fin m)) :
    Protocol m (RecombIn InVal) F PUnit (Fin m → Fin m → Option F) :=
  fun _ C ↦
    { State := (Fin m → InVal) × Option ((Fin m → Fin m → Option F) × (Fin m → F))
      init := pure (fun _ ↦ defaultIn, none)
      handle
        | .inl (i, .input v) => fun ⟨x, out⟩ ↦
            pure (out.map (fun p ↦ p.2 i), (Function.update x i v, out))
        | .inl (i, .poll) => fun ⟨x, out⟩ ↦
            pure (out.map (fun p ↦ p.2 i), (x, out))
        | .inr _ => fun ⟨x, out⟩ ↦
            match out with
            | some p => pure (p.1, (x, some p))
            | none => do
                let r ← ProbOracleComp.sample (ProbComp.uniform (Fin m → Randomness params))
                let view : Fin m → Fin m → Option F := fun j k ↦
                  if k ∈ C then some (share params (r j) (extract (x j)) k) else none
                let agg : Fin m → F := fun i ↦
                  ∑ j : Fin m, lam j * share params (r j) (extract (x j)) i
                pure (view, (x, some (view, agg))) }

/-- Simulator for `piLagrangeRecombDirect`: queries `fLagrangeRecomb` once to obtain ONLY corrupt
recombined shares `agg|_C`, samples uniform corrupt sub-shares for `j ≠ j₀`, and solves for `j₀`. -/
noncomputable def simLagrangeRecombDirect [Fintype F] {m : ℕ} (InVal : Type)
    (lam : Fin m → F) (j₀ : Fin m) :
    Adversary m
      (RoutedNetQ m (RecombIn InVal) PUnit) (RoutedNetR F (Fin m → Fin m → Option F))
      (RoutedNetQ m (RecombIn InVal) PUnit) (RoutedNetR F (Fin m → Option F)) :=
  fun _ C ↦
    { State := Option (Fin m → Fin m → Option F)
      init := pure none
      handle
        | .inl (i, inp) => fun s ↦ do
            let r ← ProbOracleComp.query (.inl (i, inp))
            match r with
            | .inl o => pure (.inl o, s)
            | .inr _ => pure (.inl none, s)
        | .inr _ => fun s ↦
            match s with
            | some v => pure (.inr v, some v)
            | none => do
                let r ← ProbOracleComp.query (.inr PUnit.unit)
                let sO ← ProbOracleComp.sample
                  (ProbComp.uniform ({j : Fin m // j ≠ j₀} → C → F))
                let aggOpt : Fin m → Option F :=
                  match r with | .inr f => f | .inl _ => fun _ ↦ none
                let view : Fin m → Fin m → Option F := fun j k ↦
                  if hk : k ∈ C then
                    if hj : j = j₀ then
                      some ((lam j₀)⁻¹ *
                        ((aggOpt k).getD 0 -
                          ∑ j' ∈ (Finset.univ : Finset {j' : Fin m // j' ≠ j₀}),
                            lam j'.1 * sO j' ⟨k, hk⟩))
                    else
                      some (sO ⟨j, hj⟩ ⟨k, hk⟩)
                  else none
                pure (.inr view, some view) }

private theorem simLagrangeRecombDirect_polyBounded [Fintype F] {m : ℕ} (InVal : Type)
    (lam : Fin m → F) (j₀ : Fin m) :
    (simLagrangeRecombDirect InVal lam j₀).PolyBounded 2 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s ↦ ?_⟩
  rcases q with ⟨i, inp⟩ | _
  · simp only [simLagrangeRecombDirect, StateT.run]
    refine ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r ↦ ?_).mono (by simp)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0
  · cases s with
    | some v => exact OracleComp.IsCostBounded.pure _ _
    | none =>
      simp only [simLagrangeRecombDirect, StateT.run]
      refine ((OracleComp.IsCostBounded.query _).bind (m := 1) fun _ ↦
        (Machine.isQueryBounded_sample
          (isQueryBounded_uniform ({j : Fin m // j ≠ j₀} → C → F))).bind (m := 0) fun _ ↦
            OracleComp.IsCostBounded.pure _ 0).mono (by simp)

/-- **Core Zero-Advantage UC Realization for Linear Sub-Share Recombination**:
whenever `lam j₀ ≠ 0`, `piLagrangeRecombDirect` UC-realizes `fLagrangeRecomb` with zero
distinguishing advantage for every `C` with `C.card ≤ params.threshold` (direct consequence of
`shamir_linearComb_joint_dist_eq`!). -/
theorem lagrangeRecomb_uc_realizes [Fintype F] {m : ℕ} (InVal : Type) (defaultIn : InVal)
    (extract : InVal → F) (lam : Fin m → F) (params : Params F (Fin m))
    (j₀ : Fin m) (hlam₀ : lam j₀ ≠ 0) :
    ThresholdRealizes (fun C : Finset (Fin m) ↦ C.card ≤ params.threshold)
      (piLagrangeRecombDirect InVal defaultIn extract lam params)
      (fLagrangeRecomb InVal defaultIn extract lam params) := by
  refine thresholdRealizes_of_perfectCoupling _ _ _
    (simLagrangeRecombDirect InVal lam j₀) 2
    (simLagrangeRecombDirect_polyBounded InVal lam j₀) ?_
  intro κ C hC
  let R : ((Fin m → InVal) × Option ((Fin m → Fin m → Option F) × (Fin m → F))) →
      (Option (Fin m → Fin m → Option F) ×
        (Finset (Fin m) × (Fin m → InVal) × Option (Fin m → F))) → Prop :=
    fun s₁ s₂ ↦
      s₂.2.1 = C ∧ s₁.1 = s₂.2.2.1 ∧
      ((s₁.2 = none ∧ s₂.1 = none ∧ s₂.2.2.2 = none) ∨
       ∃ v sh, s₁.2 = some (v, sh) ∧ s₂.1 = some v ∧ s₂.2.2.2 = some sh)
  refine ⟨R, PMF.pure ((fun _ ↦ defaultIn, none), (none, (C, fun _ ↦ defaultIn, none))),
    by simp [corruptRouter, piLagrangeRecombDirect],
    by simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, simLagrangeRecombDirect,
      fLagrangeRecomb, IdealFunctionality.toProtocol, corruptRouter], ?_, ?_⟩
  · intro p hp
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · intro q ⟨x₁, out₁⟩ ⟨sSim, ⟨C', x₂, out₂⟩⟩ ⟨hCeq, hx, hmode⟩
    dsimp only at hCeq hx hmode
    rcases hCeq.symm with rfl
    rcases hx with rfl
    rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨⟩⟩
    · erw [closeEval_corruptRouter_inl, closeEval_execMachine_ideal_inl]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        exact exists_coupling_pure R ⟨rfl, rfl, hmode⟩
      · simp only [hi, ↓reduceIte]
        cases inp with
        | input v =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, sh, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval
                (((piLagrangeRecombDirect InVal defaultIn extract lam params κ C).handle
                  (.inl (i, .input v))).run (x₁, none)) =
                PMF.pure (none, (Function.update x₁ i v, none)) := by
              simp [piLagrangeRecombDirect, StateT.run]
            have h2 :
                (((fLagrangeRecomb InVal defaultIn extract lam params).onInput i (.input v)).run
                  (C, x₁, none)).eval.map
                  (fun p ↦ (p.1, ((none : Option (Fin m → Fin m → Option F)), p.2))) =
                PMF.pure (none, (none, (C, Function.update x₁ i v, none))) := by
              simp [fLagrangeRecomb, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · have h1 : Machine.closeEval
                (((piLagrangeRecombDirect InVal defaultIn extract lam params κ C).handle
                  (.inl (i, .input v))).run (x₁, some (vw, sh))) =
                PMF.pure (some (sh i), (Function.update x₁ i v, some (vw, sh))) := by
              simp [piLagrangeRecombDirect, StateT.run]
            have h2 :
                (((fLagrangeRecomb InVal defaultIn extract lam params).onInput i (.input v)).run
                  (C, x₁, some sh)).eval.map (fun p ↦ (p.1, (some vw, p.2))) =
                PMF.pure (some (sh i), (some vw, (C, Function.update x₁ i v, some sh))) := by
              simp [fLagrangeRecomb, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, sh, rfl, rfl, rfl⟩⟩
        | poll =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, sh, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval
                (((piLagrangeRecombDirect InVal defaultIn extract lam params κ C).handle
                  (.inl (i, .poll))).run (x₁, none)) =
                PMF.pure (none, (x₁, none)) := by
              simp [piLagrangeRecombDirect, StateT.run]
            have h2 :
                (((fLagrangeRecomb InVal defaultIn extract lam params).onInput i .poll).run
                  (C, x₁, none)).eval.map
                  (fun p ↦ (p.1, ((none : Option (Fin m → Fin m → Option F)), p.2))) =
                PMF.pure (none, (none, (C, x₁, none))) := by
              simp [fLagrangeRecomb, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · have h1 : Machine.closeEval
                (((piLagrangeRecombDirect InVal defaultIn extract lam params κ C).handle
                  (.inl (i, .poll))).run (x₁, some (vw, sh))) =
                PMF.pure (some (sh i), (x₁, some (vw, sh))) := by
              simp [piLagrangeRecombDirect, StateT.run]
            have h2 :
                (((fLagrangeRecomb InVal defaultIn extract lam params).onInput i .poll).run
                  (C, x₁, some sh)).eval.map (fun p ↦ (p.1, (some vw, p.2))) =
                PMF.pure (some (sh i), (some vw, (C, x₁, some sh))) := by
              simp [fLagrangeRecomb, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, sh, rfl, rfl, rfl⟩⟩
    · erw [closeEval_execMachine_ideal_inr]
      by_cases hi : i ∈ C
      · cases inp with
        | input v =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, sh, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval
                (((corruptRouter C
                    (piLagrangeRecombDirect InVal defaultIn extract lam params κ C)).handle
                  (.inr (.inl (i, .input v)))).run (x₁, none)) =
                PMF.pure (.inl none, (Function.update x₁ i v, none)) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piLagrangeRecombDirect, hi, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C
                    ((fLagrangeRecomb InVal defaultIn extract lam params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (RecombIn InVal) F)
                    (((simLagrangeRecombDirect InVal lam j₀ κ C).handle
                      (.inl (i, .input v))).run none))
                  (C, x₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl none, (none, (C, Function.update x₁ i v, none))) := by
              simp only [simLagrangeRecombDirect, StateT.run]
              exact closeEval_ideal_forward_corruptInput_mem
                (fLagrangeRecomb InVal defaultIn extract lam params) κ C hi (.input v) none
                (C, x₁, none) (C, Function.update x₁ i v, none) none _ rfl rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · have h1 : Machine.closeEval
                (((corruptRouter C
                    (piLagrangeRecombDirect InVal defaultIn extract lam params κ C)).handle
                  (.inr (.inl (i, .input v)))).run (x₁, some (vw, sh))) =
                PMF.pure (.inl (some (sh i)), (Function.update x₁ i v, some (vw, sh))) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piLagrangeRecombDirect, hi, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C
                    ((fLagrangeRecomb InVal defaultIn extract lam params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (RecombIn InVal) F)
                    (((simLagrangeRecombDirect InVal lam j₀ κ C).handle
                      (.inl (i, .input v))).run (some vw)))
                  (C, x₁, some sh))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl (some (sh i)), (some vw, (C, Function.update x₁ i v, some sh))) := by
              simp only [simLagrangeRecombDirect, StateT.run]
              exact closeEval_ideal_forward_corruptInput_mem
                (fLagrangeRecomb InVal defaultIn extract lam params) κ C hi (.input v) (some vw)
                (C, x₁, some sh) (C, Function.update x₁ i v, some sh) (some (sh i)) _ rfl rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, sh, rfl, rfl, rfl⟩⟩
        | poll =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, sh, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval
                (((corruptRouter C
                    (piLagrangeRecombDirect InVal defaultIn extract lam params κ C)).handle
                  (.inr (.inl (i, .poll)))).run (x₁, none)) =
                PMF.pure (.inl none, (x₁, none)) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piLagrangeRecombDirect, hi, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C
                    ((fLagrangeRecomb InVal defaultIn extract lam params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (RecombIn InVal) F)
                    (((simLagrangeRecombDirect InVal lam j₀ κ C).handle
                      (.inl (i, .poll))).run none))
                  (C, x₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl none, (none, (C, x₁, none))) := by
              simp only [simLagrangeRecombDirect, StateT.run]
              exact closeEval_ideal_forward_corruptInput_mem
                (fLagrangeRecomb InVal defaultIn extract lam params) κ C hi .poll none
                (C, x₁, none) (C, x₁, none) none _ rfl rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · have h1 : Machine.closeEval
                (((corruptRouter C
                    (piLagrangeRecombDirect InVal defaultIn extract lam params κ C)).handle
                  (.inr (.inl (i, .poll)))).run (x₁, some (vw, sh))) =
                PMF.pure (.inl (some (sh i)), (x₁, some (vw, sh))) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piLagrangeRecombDirect, hi, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C
                    ((fLagrangeRecomb InVal defaultIn extract lam params).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (RecombIn InVal) F)
                    (((simLagrangeRecombDirect InVal lam j₀ κ C).handle
                      (.inl (i, .poll))).run (some vw)))
                  (C, x₁, some sh))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl (some (sh i)), (some vw, (C, x₁, some sh))) := by
              simp only [simLagrangeRecombDirect, StateT.run]
              exact closeEval_ideal_forward_corruptInput_mem
                (fLagrangeRecomb InVal defaultIn extract lam params) κ C hi .poll (some vw)
                (C, x₁, some sh) (C, x₁, some sh) (some (sh i)) _ rfl rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, sh, rfl, rfl, rfl⟩⟩
      · have h1 : Machine.closeEval
            (((corruptRouter C
                (piLagrangeRecombDirect InVal defaultIn extract lam params κ C)).handle
              (.inr (.inl (i, inp)))).run (x₁, out₁)) =
            PMF.pure (.inl none, (x₁, out₁)) := by
          erw [closeEval_corruptRouter_inr_inl]
          simp [hi]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C
                ((fLagrangeRecomb InVal defaultIn extract lam params).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (RecombIn InVal) F)
                (((simLagrangeRecombDirect InVal lam j₀ κ C).handle
                  (.inl (i, inp))).run sSim))
              (C, x₁, out₂))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inl none, (sSim, (C, x₁, out₂))) := by
          simp only [simLagrangeRecombDirect, StateT.run]
          exact closeEval_ideal_forward_corruptInput_not_mem
            (fLagrangeRecomb InVal defaultIn extract lam params) κ C hi inp sSim (C, x₁, out₂)
            _ rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, hmode⟩
    · erw [closeEval_execMachine_ideal_inr]
      rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨vw, sh, rfl, rfl, rfl⟩
      · let padSub : (Fin m → C → F) → Fin m → Fin m → Option F :=
          fun f j k ↦ if hk : k ∈ C then some (f j ⟨k, hk⟩) else none
        have hjoint := shamir_linearComb_joint_dist_eq params C hC j₀ lam
          (fun j ↦ extract (x₁ j)) hlam₀
        have h1 : Machine.closeEval
            (((corruptRouter C
                (piLagrangeRecombDirect InVal defaultIn extract lam params κ C)).handle
              (.inr (.inr PUnit.unit))).run (x₁, none)) =
            ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Randomness params)).map (fun r ↦
              (fun j (k : C) ↦ share params (r j) (extract (x₁ j)) k,
               fun i : Fin m ↦ ∑ j : Fin m, lam j * share params (r j) (extract (x₁ j)) i))).map
              (fun p ↦ (.inr (padSub p.1), (x₁, some (padSub p.1, p.2)))) := by
          erw [closeEval_corruptRouter_inr_inr]
          rw [PMF.map_comp]
          simp only [piLagrangeRecombDirect, StateT.run, Machine.closeEval_bind,
            Machine.closeEval_sample, Machine.closeEval_pure, ProbComp.eval_uniform,
            PMF.map, PMF.bind_bind, PMF.pure_bind]
          congr 1
        have h2 : (Machine.closeEval
            ((corruptRouter C
                ((fLagrangeRecomb InVal defaultIn extract lam params).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (RecombIn InVal) F)
                (((simLagrangeRecombDirect InVal lam j₀ κ C).handle
                  (.inr PUnit.unit)).run none))
              (C, x₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            (linearCombSimDist params C j₀ lam (fun j ↦ extract (x₁ j))).map
              (fun p ↦ (.inr (padSub p.1), (some (padSub p.1), (C, x₁, some p.2)))) := by
          rw [linearCombSimDist_eq_bind]
          simp only [simLagrangeRecombDirect, StateT.run, Machine.liftRightProgram_bind,
            Machine.liftRightProgram_query, Machine.liftRightProgram_sample,
            Machine.liftRightProgram_pure]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
          simp only [fLagrangeRecomb, StateT.run, ProbOracleComp.sample_bind,
            ProbOracleComp.sample_pure, map_bind, map_pure,
            Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_pure]
          erw [Machine.closeEval_bind, Machine.closeEval_bind, Machine.closeEval_sample]
          simp only [ProbComp.eval_uniform]
          rw [PMF.map_bind, PMF.bind_bind, PMF.map_bind]
          congr 1
          funext rAgg
          erw [Machine.closeEval_pure, PMF.pure_bind,
            Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
            ProbComp.eval_uniform]
          simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply,
            Machine.closeEval_pure, Prod.map_apply, id_eq]
          have huf : ∀ (i₁ i₂ : Fintype ({j : Fin m // j ≠ j₀} → C → F))
              (h₁ h₂ : Nonempty ({j : Fin m // j ≠ j₀} → C → F)),
              @Cslib.Probability.PMF.uniformOfFintype _ i₁ h₁ =
              @Cslib.Probability.PMF.uniformOfFintype _ i₂ h₂ := fun i₁ i₂ _ _ ↦ by
            cases Subsingleton.elim i₁ i₂; rfl
          refine congrArg₂ PMF.bind (huf _ _ _ _) ?_
          funext sO
          refine congrArg (fun v : Fin m → Fin m → Option F ↦
            PMF.pure (Sum.inr v, some v, C, x₁,
              some (share params rAgg (∑ x, lam x * extract (x₁ x))))) ?_
          funext j k
          by_cases hk : k ∈ C
          · by_cases hj : j = j₀ <;>
              simp only [padSub, hk, hj, ↓reduceDIte, ↓reduceIte, Option.getD_some]
          · simp only [padSub, hk, ↓reduceDIte]
        rw [h1, h2]
        exact exists_coupling_of_pmf_eq hjoint
          (fun p ↦ Sum.inr (padSub p.1))
          (fun p ↦ (x₁, some (padSub p.1, p.2)))
          (fun p ↦ (some (padSub p.1), (C, x₁, some p.2)))
          R (fun p ↦ ⟨rfl, rfl, Or.inr ⟨padSub p.1, p.2, rfl, rfl, rfl⟩⟩)
      · have h1 : Machine.closeEval
            (((corruptRouter C
                (piLagrangeRecombDirect InVal defaultIn extract lam params κ C)).handle
              (.inr (.inr PUnit.unit))).run (x₁, some (vw, sh))) =
            PMF.pure (.inr vw, (x₁, some (vw, sh))) := by
          erw [closeEval_corruptRouter_inr_inr]
          simp [piLagrangeRecombDirect, StateT.run, PMF.map]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C
                ((fLagrangeRecomb InVal defaultIn extract lam params).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (RecombIn InVal) F)
                (((simLagrangeRecombDirect InVal lam j₀ κ C).handle
                  (.inr PUnit.unit)).run (some vw)))
              (C, x₁, some sh))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inr vw, (some vw, (C, x₁, some sh))) := by
          simp only [simLagrangeRecombDirect, StateT.run, Machine.liftRightProgram_pure]
          erw [Machine.runFrom_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨vw, sh, rfl, rfl, rfl⟩⟩

/-- **Section 3.3.2 Lemma (`Multiply` part, `main.tex:971`)**: BGW multiplication in the
`F_VSSSubShare`-hybrid model UC-realizes `fMultiply` with zero distinguishing advantage for every
`C` with `C.card ≤ params.threshold` (whenever `m > 0`). -/
theorem multiply_hybrid_uc_realizes [Fintype F] {m : ℕ} [NeZero m] (params : Params F (Fin m)) :
    ThresholdRealizes (fun C : Finset (Fin m) ↦ C.card ≤ params.threshold)
      (piLagrangeRecombDirect (F × F) (0, 0) (fun p ↦ p.1 * p.2)
        (Polynomial.lagrangeWeightAtZero params.point) params)
      (fMultiply params) :=
  lagrangeRecomb_uc_realizes (F × F) (0, 0) (fun p ↦ p.1 * p.2)
    (Polynomial.lagrangeWeightAtZero params.point) params ⟨0, NeZero.pos m⟩
    (Polynomial.lagrangeWeightAtZero_ne_zero params.point_injective params.point_nonzero _)

/-- **Section 3.3.2 Lemma (`Reshare` part, `main.tex:971, 976`, Protocol 2)**: `Reshare` in the
`F_VSSSubShare`-hybrid model UC-realizes `fReshare` with zero distinguishing advantage for every
`C` with `C.card ≤ params_pa.threshold` (whenever `m > 0`). -/
theorem reshare_hybrid_uc_realizes [Fintype F] {m : ℕ} [NeZero m]
    (params_ch params_pa : Params F (Fin m)) :
    ThresholdRealizes (fun C : Finset (Fin m) ↦ C.card ≤ params_pa.threshold)
      (piLagrangeRecombDirect F 0 id (Polynomial.lagrangeWeightAtZero params_ch.point) params_pa)
      (fReshare params_ch params_pa) :=
  lagrangeRecomb_uc_realizes F 0 id
    (Polynomial.lagrangeWeightAtZero params_ch.point) params_pa ⟨0, NeZero.pos m⟩
    (Polynomial.lagrangeWeightAtZero_ne_zero params_ch.point_injective params_ch.point_nonzero _)

end SubShareMulReshareUC

/-! ### 4. Protocol 3 `BroadcastDown` UC Security (`2 * τ < m`) -/

section BroadcastDownUC

variable {m : ℕ} {Val : Type}

/-- Party input to `BroadcastDown`: honest parent supplies `v`, or party polls for the
majority-voted value. -/
inductive BroadcastDownIn (Val : Type) : Type
  | send (v : Val)
  | poll
  deriving DecidableEq

/-- Ideal `F_BroadcastDown` functionality (Protocol 3 `main.tex:1498-1510`): if all honest
parents supply the same value `v`, outputs `some v` to every party and leaks `some v` on the
backdoor. -/
noncomputable def fBroadcastDown (m : ℕ) (Val : Type) (v₀ : Val) :
    IdealFunctionality m (BroadcastDownIn Val) Val PUnit (Option Val) where
  State := Finset (Fin m) × (Fin m → Val) × Option Val
  init _ C := pure (C, fun _ ↦ v₀, none)
  onInput i inp := fun ⟨C, vals, out⟩ ↦
    match inp with
    | .send v => pure (out, (C, Function.update vals i v, out))
    | .poll => pure (out, (C, vals, out))
  onBackdoor _ := fun ⟨C, vals, out⟩ ↦
    match out with
    | some v => pure (some v, (C, vals, some v))
    | none => by
        classical
        exact if h : ∃ v : Val, ∀ r ∉ C, vals r = v then
          let v := Classical.choose h
          pure (some v, (C, vals, some v))
        else pure (none, (C, vals, none))

/-- Concrete Protocol 3 `BroadcastDown` (`main.tex:1498-1510`): adversary injects arbitrary
corrupt parent messages `corruptMsg : Fin m → Val`; recipients compute `majorityVote`
(`Primitives.lean`). -/
noncomputable def piBroadcastDown (m : ℕ) (Val : Type) (v₀ : Val) :
    Protocol m (BroadcastDownIn Val) Val (Fin m → Val) (Option Val) :=
  fun _ C ↦
    { State := (Fin m → Val) × Option Val
      init := pure (fun _ ↦ v₀, none)
      handle
        | .inl (i, .send v) => fun ⟨vals, out⟩ ↦ pure (out, (Function.update vals i v, out))
        | .inl (_, .poll) => fun ⟨vals, out⟩ ↦ pure (out, (vals, out))
        | .inr corruptMsg => fun ⟨vals, out⟩ ↦
            match out with
            | some v => pure (some v, (vals, some v))
            | none => by
                classical
                exact if _ : ∃ v : Val, ∀ r ∉ C, vals r = v then
                  let recv : Fin m → Val := fun r ↦ if r ∈ C then corruptMsg r else vals r
                  match majorityVote recv with
                  | some v => pure (some v, (vals, some v))
                  | none => pure (none, (vals, none))
                else pure (none, (vals, none)) }

/-- UC simulator for `piBroadcastDown`. -/
def simBroadcastDown (m : ℕ) (Val : Type) :
    Adversary m
      (RoutedNetQ m (BroadcastDownIn Val) (Fin m → Val)) (RoutedNetR Val (Option Val))
      (RoutedNetQ m (BroadcastDownIn Val) PUnit) (RoutedNetR Val (Option Val)) :=
  fun _ _ ↦
    { State := PUnit
      init := pure PUnit.unit
      handle
        | .inl (i, inp) => fun _ ↦ do
            let r ← ProbOracleComp.query (.inl (i, inp))
            match r with
            | .inl o => pure (.inl o, PUnit.unit)
            | .inr _ => pure (.inl none, PUnit.unit)
        | .inr _ => fun _ ↦ do
            let r ← ProbOracleComp.query (.inr PUnit.unit)
            match r with
            | .inr o => pure (.inr o, PUnit.unit)
            | .inl _ => pure (.inr none, PUnit.unit) }

private theorem simBroadcastDown_polyBounded (m : ℕ) (Val : Type) :
    (simBroadcastDown m Val).PolyBounded 1 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q _ ↦ ?_⟩
  rcases q with ⟨i, inp⟩ | _
  · simp only [simBroadcastDown, StateT.run]
    refine ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r ↦ ?_).mono (by simp)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0
  · simp only [simBroadcastDown, StateT.run]
    refine ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r ↦ ?_).mono (by simp)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0

/-- **Protocol 3 `BroadcastDown` UC Realization** (`main.tex:1498-1510`): under `2 * τ < m` (in
particular `4 * τ < m`), `piBroadcastDown` UC-realizes `fBroadcastDown` with zero distinguishing
advantage for every `C` with `C.card ≤ τ`. -/
theorem broadcastDown_uc_realizes {m τ : ℕ} (h2t : 2 * τ < m) (Val : Type) (v₀ : Val) :
    ThresholdRealizes (fun C : Finset (Fin m) ↦ C.card ≤ τ)
      (piBroadcastDown m Val v₀) (fBroadcastDown m Val v₀) := by
  refine thresholdRealizes_of_perfectCoupling _ _ _ (simBroadcastDown m Val) 1
    (simBroadcastDown_polyBounded m Val) ?_
  intro κ C hC
  let R : ((Fin m → Val) × Option Val) →
      (PUnit × (Finset (Fin m) × (Fin m → Val) × Option Val)) → Prop :=
    fun s₁ s₂ ↦ s₂.2.1 = C ∧ s₁.1 = s₂.2.2.1 ∧ s₁.2 = s₂.2.2.2
  refine ⟨R, PMF.pure ((fun _ ↦ v₀, none), (PUnit.unit, (C, fun _ ↦ v₀, none))),
    by simp [corruptRouter, piBroadcastDown],
    by simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, simBroadcastDown,
      fBroadcastDown, IdealFunctionality.toProtocol, corruptRouter], ?_, ?_⟩
  · intro p hp
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨rfl, rfl, rfl⟩
  · intro q ⟨vals₁, out₁⟩ ⟨⟨⟩, ⟨C', vals₂, out₂⟩⟩ ⟨hCeq, hvals, hout⟩
    dsimp only at hCeq hvals hout
    rcases hCeq.symm with rfl
    rcases hvals with rfl
    rcases hout with rfl
    rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | corruptMsg⟩
    · erw [closeEval_corruptRouter_inl, closeEval_execMachine_ideal_inl]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
      · simp only [hi, ↓reduceIte]
        cases inp with
        | send v =>
          have h1 : Machine.closeEval
              (((piBroadcastDown m Val v₀ κ C).handle (.inl (i, .send v))).run (vals₁, out₁)) =
              PMF.pure (out₁, (Function.update vals₁ i v, out₁)) := by
            simp [piBroadcastDown, StateT.run]
          have h2 : (((fBroadcastDown m Val v₀).onInput i (.send v)).run (C, vals₁, out₁)).eval.map
              (fun p ↦ (p.1, (PUnit.unit, p.2))) =
              PMF.pure (out₁, (PUnit.unit, (C, Function.update vals₁ i v, out₁))) := by
            simp [fBroadcastDown, StateT.run, PMF.map]
          erw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
        | poll =>
          have h1 : Machine.closeEval
              (((piBroadcastDown m Val v₀ κ C).handle (.inl (i, .poll))).run (vals₁, out₁)) =
              PMF.pure (out₁, (vals₁, out₁)) := by
            simp [piBroadcastDown, StateT.run]
          have h2 : (((fBroadcastDown m Val v₀).onInput i .poll).run (C, vals₁, out₁)).eval.map
              (fun p ↦ (p.1, (PUnit.unit, p.2))) =
              PMF.pure (out₁, (PUnit.unit, (C, vals₁, out₁))) := by
            simp [fBroadcastDown, StateT.run, PMF.map]
          erw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
    · erw [closeEval_execMachine_ideal_inr]
      by_cases hi : i ∈ C
      · cases inp with
        | send v =>
          have h1 : Machine.closeEval (((corruptRouter C (piBroadcastDown m Val v₀ κ C)).handle
              (.inr (.inl (i, .send v)))).run (vals₁, out₁)) =
              PMF.pure (.inl out₁, (Function.update vals₁ i v, out₁)) := by
            erw [closeEval_corruptRouter_inr_inl]
            simp [piBroadcastDown, hi, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fBroadcastDown m Val v₀).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec m (BroadcastDownIn Val) Val)
                  (((simBroadcastDown m Val κ C).handle (.inl (i, .send v))).run PUnit.unit))
                (C, vals₁, out₁))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inl out₁, (PUnit.unit, (C, Function.update vals₁ i v, out₁))) := by
            simp only [simBroadcastDown, StateT.run]
            exact closeEval_ideal_forward_corruptInput_mem (fBroadcastDown m Val v₀) κ C hi
              (.send v) PUnit.unit (C, vals₁, out₁) (C, Function.update vals₁ i v, out₁) out₁
              _ rfl rfl
          rw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
        | poll =>
          have h1 : Machine.closeEval (((corruptRouter C (piBroadcastDown m Val v₀ κ C)).handle
              (.inr (.inl (i, .poll)))).run (vals₁, out₁)) =
              PMF.pure (.inl out₁, (vals₁, out₁)) := by
            erw [closeEval_corruptRouter_inr_inl]
            simp [piBroadcastDown, hi, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fBroadcastDown m Val v₀).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec m (BroadcastDownIn Val) Val)
                  (((simBroadcastDown m Val κ C).handle (.inl (i, .poll))).run PUnit.unit))
                (C, vals₁, out₁))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inl out₁, (PUnit.unit, (C, vals₁, out₁))) := by
            simp only [simBroadcastDown, StateT.run]
            exact closeEval_ideal_forward_corruptInput_mem (fBroadcastDown m Val v₀) κ C hi .poll
              PUnit.unit (C, vals₁, out₁) (C, vals₁, out₁) out₁ _ rfl rfl
          rw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
      · have h1 : Machine.closeEval (((corruptRouter C (piBroadcastDown m Val v₀ κ C)).handle
            (.inr (.inl (i, inp)))).run (vals₁, out₁)) =
            PMF.pure (.inl none, (vals₁, out₁)) := by
          erw [closeEval_corruptRouter_inr_inl]
          simp [hi]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fBroadcastDown m Val v₀).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (BroadcastDownIn Val) Val)
                (((simBroadcastDown m Val κ C).handle (.inl (i, inp))).run PUnit.unit))
              (C, vals₁, out₁))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inl none, (PUnit.unit, (C, vals₁, out₁))) := by
          simp only [simBroadcastDown, StateT.run]
          exact closeEval_ideal_forward_corruptInput_not_mem (fBroadcastDown m Val v₀) κ C hi inp
            PUnit.unit (C, vals₁, out₁) _ rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
    · erw [closeEval_execMachine_ideal_inr]
      cases out₁ with
      | some v =>
        have h1 : Machine.closeEval (((corruptRouter C (piBroadcastDown m Val v₀ κ C)).handle
            (.inr (.inr corruptMsg))).run (vals₁, some v)) =
            PMF.pure (.inr (some v), (vals₁, some v)) := by
          erw [closeEval_corruptRouter_inr_inr]
          simp [piBroadcastDown, StateT.run, PMF.map]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fBroadcastDown m Val v₀).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (BroadcastDownIn Val) Val)
                (((simBroadcastDown m Val κ C).handle (.inr corruptMsg)).run PUnit.unit))
              (C, vals₁, some v))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inr (some v), (PUnit.unit, (C, vals₁, some v))) := by
          simp only [simBroadcastDown, StateT.run, Machine.liftRightProgram_bind,
            Machine.liftRightProgram_query]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
          simp only [fBroadcastDown, StateT.run, ProbOracleComp.sample_pure, map_pure,
            Prod.map_apply, id_eq]
          erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
            Machine.closeEval_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
      | none =>
        classical
        by_cases hex : ∃ v : Val, ∀ r ∉ C, vals₁ r = v
        · let v := Classical.choose hex
          have hv : ∀ r ∉ C, vals₁ r = v := Classical.choose_spec hex
          have hmaj : majorityVote (fun r ↦ if r ∈ C then corruptMsg r else vals₁ r) = some v :=
            broadcastDown_correct (by omega : 2 * C.card < m) fun r hr ↦ by simp [hr, hv r hr]
          have h1 : Machine.closeEval (((corruptRouter C (piBroadcastDown m Val v₀ κ C)).handle
              (.inr (.inr corruptMsg))).run (vals₁, none)) =
              PMF.pure (.inr (some v), (vals₁, some v)) := by
            erw [closeEval_corruptRouter_inr_inr]
            simp [piBroadcastDown, hex, hmaj, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fBroadcastDown m Val v₀).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec m (BroadcastDownIn Val) Val)
                  (((simBroadcastDown m Val κ C).handle (.inr corruptMsg)).run PUnit.unit))
                (C, vals₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inr (some v), (PUnit.unit, (C, vals₁, some v))) := by
            simp only [simBroadcastDown, StateT.run, Machine.liftRightProgram_bind,
              Machine.liftRightProgram_query]
            erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
            simp only [fBroadcastDown, hex, ↓reduceDIte, StateT.run, ProbOracleComp.sample_pure,
              map_pure, Prod.map_apply, id_eq]
            erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
              Machine.closeEval_pure]
            simp only [PMF.map, PMF.pure_bind, Function.comp_apply, v]
            rfl
          rw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
        · have h1 : Machine.closeEval (((corruptRouter C (piBroadcastDown m Val v₀ κ C)).handle
              (.inr (.inr corruptMsg))).run (vals₁, none)) =
              PMF.pure (.inr none, (vals₁, none)) := by
            erw [closeEval_corruptRouter_inr_inr]
            simp [piBroadcastDown, hex, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fBroadcastDown m Val v₀).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec m (BroadcastDownIn Val) Val)
                  (((simBroadcastDown m Val κ C).handle (.inr corruptMsg)).run PUnit.unit))
                (C, vals₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inr none, (PUnit.unit, (C, vals₁, none))) := by
            simp only [simBroadcastDown, StateT.run, Machine.liftRightProgram_bind,
              Machine.liftRightProgram_query]
            erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
            simp only [fBroadcastDown, hex, ↓reduceDIte, StateT.run, ProbOracleComp.sample_pure,
              map_pure, Prod.map_apply, id_eq]
            erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
              Machine.closeEval_pure]
            simp [PMF.map]; rfl
          rw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩

end BroadcastDownUC

end Papers.arxiv_2606_19129
