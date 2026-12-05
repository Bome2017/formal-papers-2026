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
public import Papers.arxiv_2605_01985.Fredkin

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Deniable Computation Framework & Image Instantiation (`arXiv:2605.01985`, §4 & §5.1)

Formalizes Section 4 (Framework for Deniable Outsourced Computation) and Section 5.1
(Image-Based DCM) of Ahmad, Rass, and Seyedi, *"Plausible Deniability in Fully Homomorphic
Computation"* (`arXiv:2605.01985`):

- **Definition 1 (`def:dcm`, `main.tex:232-247`)**: `DeniableComputationMedium`, modeling
  `(D, P, n, Read, Write, G)` with uniform gate application at every position `p ∈ P`, plus
  multi-gate `DCMCircuit` uniform evaluation (`applyCircuitUniform`).
- **Definition 2 (`def:suitable-dcm`, `main.tex:254-273`)**: `IsSuitableDCM` capturing formal
  Properties 1–3 (uniform processability, sufficient capacity `L * ℓ ≤ |P|`, and gate-level
  distribution preservation `PreservesBitDistribution`), together with circuit-level lifting
  (`evalCircuitAtBit_preserves_iid`). Property 4 (cover plausibility) is noted as contextual
  per the Remark at `main.tex:272-273`.
- **Definition 3 (`def:scheme`, `main.tex:278-292`)**: `OrderedLocations`, uniform `locGenPMF`
  (proving exact single-position membership probability `L * ℓ / n`), `embedBits`,
  `writeBitMap`, `extractScenario`, DCS correctness (`dcs_correct`), and post-computation
  non-secret distribution invariance (`dcs_nonsecret_preserves_dist`).
- **Section 5.1 (`sec:image-dcm`, `main.tex:418-450`)**: concrete RGB image instantiation
  `imageDCM h w`, proof that it is a suitable DCM for every Bernoulli distribution `Ber(p)`,
  and a non-degenerate standing-hypothesis witness on a `2 × 2 × 3` RGB image (`n = 12`).
-/

public section

namespace Papers.arxiv_2605_01985

open scoped ENNReal unitInterval

/-! ## Definition 1: Deniable Computation Medium (`def:dcm`, `main.tex:232-247`) -/

/-- **Definition 1 (Deniable Computation Medium, `def:dcm`, `main.tex:232-247`)**:
A tuple `(D, P, Read, Write, G)` with arity `κ`, where `Read` extracts the bit at `p ∈ P`,
`Write` updates only position `p`, and `applyGate` applies any gate `G ∈ gates` uniformly
at every position `p ∈ P`. -/
@[ext] structure DeniableComputationMedium (D P : Type*) (κ : ℕ) where
  /-- Extract the bit stored at position `p` in medium instance `m`. -/
  read : D → P → Bool
  /-- Set the bit at position `p` in medium instance `m`, leaving other positions unchanged. -/
  write : D → P → Bool → D
  /-- Reading back at the written position recovers the written bit. -/
  read_write_same : ∀ (m : D) (p : P) (b : Bool), read (write m p b) p = b
  /-- Writing at position `p` preserves bits at all positions `q ≠ p`. -/
  read_write_ne : ∀ (m : D) {p q : P}, q ≠ p → ∀ (b : Bool), read (write m p b) q = read m q
  /-- Admissible family `G` of `κ`-bit Boolean gates. -/
  gates : Set ((Fin κ → Bool) → (Fin κ → Bool))
  /-- Uniformly apply a gate `G` to `κ` medium instances across every position in `P`. -/
  applyGate : ((Fin κ → Bool) → (Fin κ → Bool)) → (Fin κ → D) → (Fin κ → D)
  /-- Uniform gate-application equation (`main.tex:243-244`): at every position `p ∈ P`,
  the output bits equal `G` applied to the input bits at `p`. -/
  read_applyGate : ∀ (G : (Fin κ → Bool) → (Fin κ → Bool)), G ∈ gates →
    ∀ (ms : Fin κ → D) (p : P) (i : Fin κ),
      read (applyGate G ms i) p = G (fun j ↦ read (ms j) p) i

/-- A single gate step inside a `W`-register circuit over a DCM `M`: selects a gate `G ∈ M.gates`
and `κ` pairwise distinct wire indices `wires : Fin κ ↪ Fin W`. -/
@[ext] structure DCMGateStep {D P : Type*} {κ : ℕ}
    (M : DeniableComputationMedium D P κ) (W : ℕ) where
  /-- The Boolean gate function applied by this step. -/
  gate : (Fin κ → Bool) → (Fin κ → Bool)
  /-- Membership of the gate in the medium's gate family `M.gates`. -/
  gate_mem : gate ∈ M.gates
  /-- Injection selecting the `κ` distinct wires on which `gate` acts. -/
  wires : Fin κ ↪ Fin W

/-- A sequential circuit over a DCM `M` acting on `W` registers (medium instances). -/
abbrev DCMCircuit {D P : Type*} {κ : ℕ}
    (M : DeniableComputationMedium D P κ) (W : ℕ) :=
  List (DCMGateStep M W)

/-- Apply one `DCMGateStep` to a `W`-bit vector at a single position. -/
@[expose] noncomputable def evalGateStepAtBit {D P : Type*} {κ W : ℕ}
    {M : DeniableComputationMedium D P κ} (step : DCMGateStep M W) (v : Fin W → Bool) :
    Fin W → Bool := by
  classical
  exact fun w ↦
    if h : ∃ i : Fin κ, step.wires i = w then
      step.gate (fun j ↦ v (step.wires j)) h.choose
    else
      v w

/-- Evaluating `evalGateStepAtBit` at an active wire `step.wires i`. -/
@[simp] theorem evalGateStepAtBit_wire {D P : Type*} {κ W : ℕ}
    {M : DeniableComputationMedium D P κ} (step : DCMGateStep M W)
    (v : Fin W → Bool) (i : Fin κ) :
    evalGateStepAtBit step v (step.wires i) = step.gate (fun j ↦ v (step.wires j)) i := by
  classical
  unfold evalGateStepAtBit
  have hex : ∃ i' : Fin κ, step.wires i' = step.wires i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  exact step.wires.injective hex.choose_spec

/-- Evaluating `evalGateStepAtBit` at a wire outside `Set.range step.wires`. -/
theorem evalGateStepAtBit_not_mem {D P : Type*} {κ W : ℕ}
    {M : DeniableComputationMedium D P κ} (step : DCMGateStep M W)
    (v : Fin W → Bool) {w : Fin W} (hw : ∀ i : Fin κ, step.wires i ≠ w) :
    evalGateStepAtBit step v w = v w := by
  classical
  unfold evalGateStepAtBit
  have hneg : ¬ ∃ i : Fin κ, step.wires i = w := by
    rintro ⟨i, hi⟩
    exact hw i hi
  simp only [hneg, ↓reduceDIte]

/-- Evaluate a `DCMCircuit` at a single bit position. -/
@[expose] noncomputable def evalCircuitAtBit {D P : Type*} {κ W : ℕ}
    {M : DeniableComputationMedium D P κ} (C : DCMCircuit M W) (v : Fin W → Bool) :
    Fin W → Bool :=
  C.foldl (fun state step ↦ evalGateStepAtBit step state) v

@[simp] theorem evalCircuitAtBit_nil {D P : Type*} {κ W : ℕ}
    {M : DeniableComputationMedium D P κ} (v : Fin W → Bool) :
    evalCircuitAtBit (M := M) [] v = v := rfl

@[simp] theorem evalCircuitAtBit_cons {D P : Type*} {κ W : ℕ}
    {M : DeniableComputationMedium D P κ} (step : DCMGateStep M W) (C : DCMCircuit M W)
    (v : Fin W → Bool) :
    evalCircuitAtBit (step :: C) v = evalCircuitAtBit C (evalGateStepAtBit step v) := rfl

/-- Apply one `DCMGateStep` uniformly across all positions of `W` medium instances. -/
@[expose] noncomputable def applyGateStepUniform {D P : Type*} {κ W : ℕ}
    (M : DeniableComputationMedium D P κ) (step : DCMGateStep M W) (ms : Fin W → D) :
    Fin W → D := by
  classical
  exact fun w ↦
    if h : ∃ i : Fin κ, step.wires i = w then
      M.applyGate step.gate (fun j ↦ ms (step.wires j)) h.choose
    else
      ms w

/-- Uniform gate step commutes with `M.read` at every position `p ∈ P`. -/
theorem read_applyGateStepUniform {D P : Type*} {κ W : ℕ}
    (M : DeniableComputationMedium D P κ) (step : DCMGateStep M W)
    (ms : Fin W → D) (p : P) (w : Fin W) :
    M.read (applyGateStepUniform M step ms w) p =
      evalGateStepAtBit step (fun j ↦ M.read (ms j) p) w := by
  classical
  unfold applyGateStepUniform evalGateStepAtBit
  split_ifs with h
  · exact M.read_applyGate step.gate step.gate_mem (fun j ↦ ms (step.wires j)) p h.choose
  · rfl

/-- Apply a full `DCMCircuit` uniformly across all positions of `W` medium instances
(`Comp`, `main.tex:286`). -/
@[expose] noncomputable def applyCircuitUniform {D P : Type*} {κ W : ℕ}
    (M : DeniableComputationMedium D P κ) (C : DCMCircuit M W) (ms : Fin W → D) :
    Fin W → D :=
  C.foldl (fun state step ↦ applyGateStepUniform M step state) ms

@[simp] theorem applyCircuitUniform_nil {D P : Type*} {κ W : ℕ}
    (M : DeniableComputationMedium D P κ) (ms : Fin W → D) :
    applyCircuitUniform M [] ms = ms := rfl

@[simp] theorem applyCircuitUniform_cons {D P : Type*} {κ W : ℕ}
    (M : DeniableComputationMedium D P κ) (step : DCMGateStep M W) (C : DCMCircuit M W)
    (ms : Fin W → D) :
    applyCircuitUniform M (step :: C) ms =
      applyCircuitUniform M C (applyGateStepUniform M step ms) := rfl

/-- **Property 1 (Uniform Processability, `main.tex:258, 286`)**:
Evaluating a circuit uniformly on medium instances applies the exact same Boolean circuit
independently at every position `p ∈ P`. -/
theorem read_applyCircuitUniform {D P : Type*} {κ W : ℕ}
    (M : DeniableComputationMedium D P κ) (C : DCMCircuit M W)
    (ms : Fin W → D) (p : P) (w : Fin W) :
    M.read (applyCircuitUniform M C ms w) p =
      evalCircuitAtBit C (fun j ↦ M.read (ms j) p) w := by
  induction C generalizing ms with
  | nil => rfl
  | cons step rest ih =>
    rw [applyCircuitUniform_cons, evalCircuitAtBit_cons, ih]
    congr 1
    funext j
    exact read_applyGateStepUniform M step ms p j

/-! ## Definition 2: Suitable DCM (`def:suitable-dcm`, `main.tex:254-273`) -/

/-- **Property 3 (Distribution Preservation, `main.tex:263-268`)**:
Every gate `G ∈ M.gates` preserves the i.i.d. `π`-distribution on `κ` bits. -/
def PreservesBitDistribution {D P : Type*} {κ : ℕ}
    (M : DeniableComputationMedium D P κ) (π : PMF Bool) : Prop :=
  ∀ G ∈ M.gates,
    (Cslib.Probability.PMF.pi (fun _ : Fin κ ↦ π)).map G =
      Cslib.Probability.PMF.pi (fun _ : Fin κ ↦ π)

/-- **Definition 2 (Suitable DCM, `def:suitable-dcm`, `main.tex:254-273`)**:
Formal suitability of a DCM `M` with respect to bit distribution `π`, `L` scenarios, and
`ℓ` bit-positions per scenario:
- Property 1 (Uniform Processability) holds structurally via `M.read_applyGate` and
  `read_applyCircuitUniform`;
- Property 2 (Sufficient Capacity): `L * ℓ ≤ |P|`;
- Property 3 (Distribution Preservation): every gate `G ∈ M.gates` preserves i.i.d. `π`.

Per the Remark (`main.tex:272-273`), Property 4 (Cover Plausibility) is contextual and
qualitative rather than a formal cryptographic predicate. -/
structure IsSuitableDCM {D P : Type*} {κ : ℕ} [Fintype P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool) (L ℓ : ℕ) : Prop where
  /-- Property 2: enough addressable positions to host `L` disjoint `ℓ`-bit scenarios. -/
  capacity : L * ℓ ≤ Fintype.card P
  /-- Property 3: every gate preserves the i.i.d. `π` bit distribution. -/
  preserves_dist : PreservesBitDistribution M π

/-- Single-step lifting: if `M` preserves i.i.d. `π` on `κ`-bit gates, then any `DCMGateStep`
acting on `κ` distinct wires of a `W`-wire register preserves i.i.d. `π` across all `W` wires. -/
theorem evalGateStepAtBit_preserves_iid {D P : Type*} {κ W : ℕ}
    {M : DeniableComputationMedium D P κ} {π : PMF Bool}
    (hpres : PreservesBitDistribution M π) (step : DCMGateStep M W) :
    (Cslib.Probability.PMF.pi (fun _ : Fin W ↦ π)).map (evalGateStepAtBit step) =
      Cslib.Probability.PMF.pi (fun _ : Fin W ↦ π) := by
  classical
  -- Split `Fin W` into active wires (`Fin κ`) and passive wires (`{w : Fin W // w ∉ range}`).
  let Passive := {w : Fin W // ∀ i : Fin κ, step.wires i ≠ w}
  let splitEquiv : (Fin W → Bool) ≃ ((Fin κ → Bool) × (Passive → Bool)) :=
    { toFun := fun v ↦ (fun i ↦ v (step.wires i), fun u ↦ v u.1)
      invFun := fun p w ↦
        if h : ∃ i : Fin κ, step.wires i = w then p.1 h.choose
        else p.2 ⟨w, fun i hi ↦ h ⟨i, hi⟩⟩
      left_inv := fun v ↦ by
        funext w
        dsimp only
        split_ifs with h
        · rw [h.choose_spec]
        · rfl
      right_inv := fun ⟨a, b⟩ ↦ by
        ext i
        · dsimp only
          have hex : ∃ j, step.wires j = step.wires i := ⟨i, rfl⟩
          simp only [hex, ↓reduceDIte]
          congr 1
          exact step.wires.injective hex.choose_spec
        · dsimp only
          have hneg : ¬ ∃ j, step.wires j = i.1 := by
            rintro ⟨j, hj⟩
            exact i.2 j hj
          simp only [hneg, ↓reduceDIte]
          rfl }
  have hpi_split :
      (Cslib.Probability.PMF.pi (fun _ : Fin W ↦ π)).map splitEquiv =
        (Cslib.Probability.PMF.pi (fun _ : Fin κ ↦ π)).bind fun a ↦
          (Cslib.Probability.PMF.pi (fun _ : Passive ↦ π)).map fun b ↦ (a, b) := by
    ext ⟨a, b⟩
    rw [PMF.map_apply, tsum_eq_single (splitEquiv.symm (a, b))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
      have hrhs :
          ((Cslib.Probability.PMF.pi (fun _ : Fin κ ↦ π)).bind fun a' ↦
              (Cslib.Probability.PMF.pi (fun _ : Passive ↦ π)).map fun b' ↦ (a', b')) (a, b) =
            Cslib.Probability.PMF.pi (fun _ : Fin κ ↦ π) a *
              Cslib.Probability.PMF.pi (fun _ : Passive ↦ π) b := by
        rw [PMF.bind_apply, tsum_eq_single a]
        · rw [PMF.map_apply, tsum_eq_single b]
          · simp only [↓reduceIte]
          · intro b' hb'
            have hne : (a, b) ≠ (a, b') := fun h ↦ hb' (Prod.mk.inj h).2.symm
            simp only [hne, ↓reduceIte]
        · intro a' ha'
          have h0 :
              ((Cslib.Probability.PMF.pi (fun _ : Passive ↦ π)).map fun b' ↦ (a', b')) (a, b) =
                0 := by
            rw [PMF.map_apply]
            refine tsum_eq_zero_iff.mpr fun b' ↦ ?_
            have hne : (a, b) ≠ (a', b') := fun h ↦ ha' (Prod.mk.inj h).1.symm
            simp only [hne, ↓reduceIte]
          rw [h0, mul_zero]
      rw [hrhs, Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun w : Fin W ↦ ∃ i : Fin κ, step.wires i = w)]
      congr 1
      · refine Finset.prod_bij (fun w hw ↦ (Finset.mem_filter.mp hw).2.choose)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro w₁ hw₁ w₂ hw₂ heq
          have h1 := (Finset.mem_filter.mp hw₁).2.choose_spec
          have h2 := (Finset.mem_filter.mp hw₂).2.choose_spec
          rw [← h1, ← h2, heq]
        · intro i _
          have hmem : step.wires i ∈ Finset.univ.filter
              (fun w : Fin W ↦ ∃ j : Fin κ, step.wires j = w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
          exact ⟨step.wires i, hmem,
            step.wires.injective (Finset.mem_filter.mp hmem).2.choose_spec⟩
        · intro w hw
          have hmem := (Finset.mem_filter.mp hw).2
          have hval : splitEquiv.symm (a, b) w = a hmem.choose := by
            simp only [splitEquiv, Equiv.coe_fn_symm_mk, hmem, ↓reduceDIte]
          rw [hval]
      · refine Finset.prod_bij
          (fun w hw ↦ ⟨w, fun i hi ↦ (Finset.mem_filter.mp hw).2 ⟨i, hi⟩⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro w₁ _ w₂ _ heq
          exact congrArg Subtype.val heq
        · intro u _
          have hmem : u.1 ∈ Finset.univ.filter
              (fun w : Fin W ↦ ¬ ∃ i : Fin κ, step.wires i = w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rintro ⟨i, hi⟩; exact u.2 i hi⟩
          exact ⟨u.1, hmem, Subtype.ext rfl⟩
        · intro w hw
          have hneg := (Finset.mem_filter.mp hw).2
          have hval : splitEquiv.symm (a, b) w =
              b ⟨w, fun i hi ↦ hneg ⟨i, hi⟩⟩ := by
            simp only [splitEquiv, Equiv.coe_fn_symm_mk, hneg, ↓reduceDIte]
          rw [hval]
    · intro x hx
      have hne : (a, b) ≠ splitEquiv x := fun h ↦
        hx (by rw [← splitEquiv.symm_apply_apply x, ← h])
      simp only [hne, ↓reduceIte]
  -- Express `evalGateStepAtBit step` as `splitEquiv.symm ∘ (Prod.map step.gate id) ∘ splitEquiv`.
  have hcomp :
      evalGateStepAtBit step =
        fun v ↦ splitEquiv.symm (step.gate (splitEquiv v).1, (splitEquiv v).2) := by
    funext v w
    by_cases h : ∃ i : Fin κ, step.wires i = w
    · obtain ⟨i, rfl⟩ := h
      rw [evalGateStepAtBit_wire]
      have hex : ∃ j : Fin κ, step.wires j = step.wires i := ⟨i, rfl⟩
      simp only [splitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hex, ↓reduceDIte]
      congr 1
      exact (step.wires.injective hex.choose_spec).symm
    · have hnot : ∀ i : Fin κ, step.wires i ≠ w := fun i hi ↦ h ⟨i, hi⟩
      rw [evalGateStepAtBit_not_mem step v hnot]
      simp only [splitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, h, ↓reduceDIte]
  rw [hcomp]
  have hstep1 :
      (Cslib.Probability.PMF.pi (fun _ : Fin W ↦ π)).map
          (fun v ↦ splitEquiv.symm (step.gate (splitEquiv v).1, (splitEquiv v).2)) =
        ((Cslib.Probability.PMF.pi (fun _ : Fin W ↦ π)).map splitEquiv).map
          (fun p ↦ splitEquiv.symm (step.gate p.1, p.2)) := by
    rw [PMF.map_comp]
    rfl
  rw [hstep1, hpi_split]
  have hpush :
      ((Cslib.Probability.PMF.pi (fun _ : Fin κ ↦ π)).bind fun a ↦
          (Cslib.Probability.PMF.pi (fun _ : Passive ↦ π)).map fun b ↦ (a, b)).map
          (fun p ↦ (step.gate p.1, p.2)) =
        (Cslib.Probability.PMF.pi (fun _ : Fin κ ↦ π)).bind fun a ↦
          (Cslib.Probability.PMF.pi (fun _ : Passive ↦ π)).map fun b ↦ (a, b) := by
    rw [PMF.map_bind]
    have hinner :
        (fun a ↦ ((Cslib.Probability.PMF.pi (fun _ : Passive ↦ π)).map fun b ↦ (a, b)).map
            (fun p ↦ (step.gate p.1, p.2))) =
          (fun a' ↦ (Cslib.Probability.PMF.pi (fun _ : Passive ↦ π)).map fun b ↦ (a', b)) ∘
            step.gate := by
      funext a
      rw [PMF.map_comp]
      rfl
    rw [hinner, ← PMF.bind_map, hpres step.gate step.gate_mem]
  have hsplit_back :
      ((Cslib.Probability.PMF.pi (fun _ : Fin κ ↦ π)).bind fun a ↦
          (Cslib.Probability.PMF.pi (fun _ : Passive ↦ π)).map fun b ↦ (a, b)).map
          splitEquiv.symm =
        Cslib.Probability.PMF.pi (fun _ : Fin W ↦ π) := by
    rw [← hpi_split, PMF.map_comp]
    have hid : splitEquiv.symm ∘ splitEquiv = id := by
      funext x
      exact splitEquiv.symm_apply_apply x
    rw [hid, PMF.map_id]
  have hfactor :
      ((Cslib.Probability.PMF.pi (fun _ : Fin κ ↦ π)).bind fun a ↦
          (Cslib.Probability.PMF.pi (fun _ : Passive ↦ π)).map fun b ↦ (a, b)).map
          (fun p ↦ splitEquiv.symm (step.gate p.1, p.2)) =
        (((Cslib.Probability.PMF.pi (fun _ : Fin κ ↦ π)).bind fun a ↦
            (Cslib.Probability.PMF.pi (fun _ : Passive ↦ π)).map fun b ↦ (a, b)).map
            (fun p ↦ (step.gate p.1, p.2))).map splitEquiv.symm := by
    rw [PMF.map_comp]
    rfl
  rw [hfactor, hpush, hsplit_back]

/-- **Circuit-level Distribution Preservation (`main.tex:263-268, 295`)**:
If every gate `G ∈ M.gates` preserves i.i.d. `π`, then any circuit `C : DCMCircuit M W`
preserves the joint i.i.d. `π` distribution across all `W` wires at every non-secret position. -/
theorem evalCircuitAtBit_preserves_iid {D P : Type*} {κ W : ℕ}
    {M : DeniableComputationMedium D P κ} {π : PMF Bool}
    (hpres : PreservesBitDistribution M π) (C : DCMCircuit M W) :
    (Cslib.Probability.PMF.pi (fun _ : Fin W ↦ π)).map (evalCircuitAtBit C) =
      Cslib.Probability.PMF.pi (fun _ : Fin W ↦ π) := by
  induction C with
  | nil =>
    have hid : evalCircuitAtBit (M := M) (W := W) [] = id := rfl
    rw [hid, PMF.map_id]
  | cons step rest ih =>
    have hcomp :
        evalCircuitAtBit (step :: rest) = evalCircuitAtBit rest ∘ evalGateStepAtBit step := by
      funext v
      exact evalCircuitAtBit_cons step rest v
    rw [hcomp, ← PMF.map_comp, evalGateStepAtBit_preserves_iid hpres step, ih]

/-! ## Definition 3: Disjoint Location Sampling & Deniable Computation Scheme (`def:scheme`) -/

/-- An indexed assignment of `L` pairwise disjoint `ℓ`-element position sets in `P`
(`LocGen`, `main.tex:282`), represented canonically as an injection `(Fin L × Fin ℓ) ↪ P`. -/
abbrev OrderedLocations (P : Type*) (L ℓ : ℕ) := (Fin L × Fin ℓ) ↪ P

/-- The `ℓ`-element position set `L_j ⊆ P` assigned to scenario `j : Fin L`. -/
@[expose] def locSet {P : Type*} {L ℓ : ℕ} (loc : OrderedLocations P L ℓ) (j : Fin L) :
    Finset P :=
  Finset.univ.map ⟨fun i : Fin ℓ ↦ loc (j, i), fun _ _ h ↦ (Prod.mk.inj (loc.injective h)).2⟩

/-- Each scenario position set `L_j` has exact cardinality `ℓ`. -/
@[simp] theorem locSet_card {P : Type*} {L ℓ : ℕ} (loc : OrderedLocations P L ℓ) (j : Fin L) :
    (locSet loc j).card = ℓ := by
  simp only [locSet, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Distinct scenarios receive pairwise disjoint position sets (`L_i ∩ L_j = ∅` for `i ≠ j`). -/
theorem locSet_disjoint {P : Type*} {L ℓ : ℕ} (loc : OrderedLocations P L ℓ) :
    Pairwise (fun j₁ j₂ ↦ Disjoint (locSet loc j₁) (locSet loc j₂)) := by
  intro j₁ j₂ hne
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [locSet, Finset.mem_map, Finset.mem_univ, true_and] at hp₁ hp₂
  obtain ⟨i₁, rfl⟩ := hp₁
  obtain ⟨i₂, h₂⟩ := hp₂
  exact hne (Prod.mk.inj (loc.injective h₂)).1.symm

/-- The union `⋃_{j=1}^L L_j` of all secret bit-positions across all `L` scenarios. -/
@[expose] def allSecretPos {P : Type*} {L ℓ : ℕ} (loc : OrderedLocations P L ℓ) : Finset P :=
  Finset.univ.map loc

/-- Membership characterization for `allSecretPos loc`. -/
theorem mem_allSecretPos_iff {P : Type*} {L ℓ : ℕ} {loc : OrderedLocations P L ℓ} {p : P} :
    p ∈ allSecretPos loc ↔ ∃ x : Fin L × Fin ℓ, loc x = p := by
  simp only [allSecretPos, Finset.mem_map, Finset.mem_univ, true_and]

/-- Reindexing a product over `allSecretPos loc` to `Fin L × Fin ℓ`. -/
theorem prod_allSecretPos {P α : Type*} [CommMonoid α] {L ℓ : ℕ}
    (loc : OrderedLocations P L ℓ) (f : P → α) :
    ∏ p ∈ allSecretPos loc, f p = ∏ x : Fin L × Fin ℓ, f (loc x) := by
  rw [allSecretPos, Finset.prod_map]

/-- Total number of secret positions is `L * ℓ`. -/
@[simp] theorem allSecretPos_card {P : Type*} {L ℓ : ℕ} (loc : OrderedLocations P L ℓ) :
    (allSecretPos loc).card = L * ℓ := by
  simp only [allSecretPos, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- `allSecretPos loc` equals the disjoint union `⋃_{j : Fin L} L_j`. -/
theorem allSecretPos_eq_biUnion {P : Type*} [DecidableEq P] {L ℓ : ℕ}
    (loc : OrderedLocations P L ℓ) :
    allSecretPos loc = Finset.univ.biUnion (locSet loc) := by
  ext p
  simp only [allSecretPos, locSet, Finset.mem_map, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Prod.exists]
  rfl

/-- Whenever `L * ℓ ≤ |P|`, `OrderedLocations P L ℓ` is nonempty. -/
theorem nonempty_orderedLocations {P : Type*} [Fintype P] {L ℓ : ℕ}
    (hcap : L * ℓ ≤ Fintype.card P) :
    Nonempty (OrderedLocations P L ℓ) := by
  have hcard : Fintype.card (Fin L × Fin ℓ) ≤ Fintype.card P := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hcap
  exact Function.Embedding.nonempty_of_card_le hcard

/-- **Uniform location generator `LocGen(P, L, ℓ)` (`main.tex:282`)**:
Samples an `L`-tuple of pairwise disjoint ordered `ℓ`-subsets uniformly at random from `P`. -/
@[expose] noncomputable def locGenPMF (P : Type*) [Fintype P]
    (L ℓ : ℕ) (hcap : L * ℓ ≤ Fintype.card P) :
    PMF (OrderedLocations P L ℓ) :=
  have _ : Nonempty (OrderedLocations P L ℓ) := nonempty_orderedLocations hcap
  Cslib.Probability.PMF.uniformOfFintype (OrderedLocations P L ℓ)

/-- Point mass of `locGenPMF` is uniform over all ordered location embeddings. -/
theorem locGenPMF_apply {P : Type*} [Fintype P] (L ℓ : ℕ) (hcap : L * ℓ ≤ Fintype.card P)
    (loc : OrderedLocations P L ℓ) :
    locGenPMF P L ℓ hcap loc = (Fintype.card (OrderedLocations P L ℓ) : ℝ≥0∞)⁻¹ := by
  have _ : Nonempty (OrderedLocations P L ℓ) := nonempty_orderedLocations hcap
  simp only [locGenPMF, Cslib.Probability.PMF.uniformOfFintype_apply]

/-- Reindexing a `bind` over `locGenPMF` by any bijection on `OrderedLocations P L ℓ`. -/
theorem locGenPMF_bind_equiv {P β : Type*} [Fintype P] {L ℓ : ℕ}
    (hcap : L * ℓ ≤ Fintype.card P)
    (e : OrderedLocations P L ℓ ≃ OrderedLocations P L ℓ)
    (f : OrderedLocations P L ℓ → PMF β) :
    (locGenPMF P L ℓ hcap).bind (fun loc ↦ f (e loc)) =
      (locGenPMF P L ℓ hcap).bind f := by
  have _ : Nonempty (OrderedLocations P L ℓ) := nonempty_orderedLocations hcap
  exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv e f

/-- Conditioning `locGenPMF` on a fiber `f loc = b` yields the uniform distribution on that
fiber. -/
theorem conditionalSnd_locGenPMF_map {P β : Type*} [Fintype P] [DecidableEq β] {L ℓ : ℕ}
    (hcap : L * ℓ ≤ Fintype.card P) (f : OrderedLocations P L ℓ → β) (b : β)
    [Nonempty {a : OrderedLocations P L ℓ // f a = b}] :
    Cslib.Probability.PMF.conditionalSnd
        ((locGenPMF P L ℓ hcap).map fun loc ↦ (f loc, loc)) b =
      (Cslib.Probability.PMF.uniformOfFintype {a : OrderedLocations P L ℓ // f a = b}).map
        Subtype.val := by
  have _ : Nonempty (OrderedLocations P L ℓ) := nonempty_orderedLocations hcap
  unfold locGenPMF
  convert Cslib.Probability.PMF.conditionalSnd_uniform_map f b

/-- Mapping any uniform distribution over a finite type along a bijection onto
`OrderedLocations P L ℓ` produces `locGenPMF P L ℓ hcap`. -/
theorem uniformOfFintype_map_equiv_locGenPMF {α P : Type*} [Fintype α] [Nonempty α] [Fintype P]
    {L ℓ : ℕ} (hcap : L * ℓ ≤ Fintype.card P) (e : α ≃ OrderedLocations P L ℓ) :
    (Cslib.Probability.PMF.uniformOfFintype α).map e = locGenPMF P L ℓ hcap := by
  have _ : Nonempty (OrderedLocations P L ℓ) := nonempty_orderedLocations hcap
  unfold locGenPMF
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e

/-- **Exact random-guessing hit probability (`main.tex:348-349`)**:
Under `LocGen(P, L, ℓ)`, any fixed position `p ∈ P` lies in `⋃_j L_j` with exact probability
`L * ℓ / |P|`. -/
theorem locGenPMF_mem_allSecretPos_prob {P : Type*} [Fintype P]
    (L ℓ : ℕ) (hcap : L * ℓ ≤ Fintype.card P) (hpos : 0 < Fintype.card P) (p : P) :
    ((locGenPMF P L ℓ hcap).toOuterMeasure {loc | p ∈ allSecretPos loc}).toReal =
      (L * ℓ : ℝ) / (Fintype.card P : ℝ) := by
  classical
  have _ : Nonempty (OrderedLocations P L ℓ) := nonempty_orderedLocations hcap
  let f : P → ℝ := fun q ↦
    ((locGenPMF P L ℓ hcap).toOuterMeasure {loc | q ∈ allSecretPos loc}).toReal
  -- Step 1: By `Equiv.swap p q` symmetry, `f q = f p` for every `q : P`.
  have hconst : ∀ q : P, f q = f p := by
    intro q
    let e : OrderedLocations P L ℓ ≃ OrderedLocations P L ℓ :=
      { toFun := fun loc ↦ loc.trans (Equiv.swap p q).toEmbedding
        invFun := fun loc ↦ loc.trans (Equiv.swap p q).toEmbedding
        left_inv := fun loc ↦ by
          ext x
          exact Equiv.swap_apply_self p q (loc x)
        right_inv := fun loc ↦ by
          ext x
          exact Equiv.swap_apply_self p q (loc x) }
    have hmem : ∀ loc, q ∈ allSecretPos (e loc) ↔ p ∈ allSecretPos loc := by
      intro loc
      simp only [e, allSecretPos, Finset.mem_map, Finset.mem_univ, true_and,
        Equiv.coe_fn_mk, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have := congrArg (Equiv.swap p q) hx
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        rw [hx, Equiv.swap_apply_left]
    simp only [f, locGenPMF]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun loc _ ↦ ?_
    simp only [Set.mem_ofPred_eq, hmem, Cslib.Probability.PMF.uniformOfFintype_apply]
  -- Step 2: Double-count `∑ q, f q = L * ℓ`.
  have hsum : ∑ q : P, f q = (L * ℓ : ℝ) := by
    have hrewrite :
        ∑ q : P, f q =
          ∑ q : P, ∑ loc : OrderedLocations P L ℓ,
            if q ∈ allSecretPos loc then (locGenPMF P L ℓ hcap loc).toReal else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [show f q = ((locGenPMF P L ℓ hcap).toOuterMeasure
        {loc | q ∈ allSecretPos loc}).toReal from rfl,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun loc _ ↦ ?_
      by_cases hq : q ∈ allSecretPos loc <;> simp [hq]
    rw [hrewrite, Finset.sum_comm]
    have hinner :
        ∀ loc : OrderedLocations P L ℓ,
          (∑ q : P, if q ∈ allSecretPos loc then (locGenPMF P L ℓ hcap loc).toReal else 0) =
            (L * ℓ : ℝ) * (locGenPMF P L ℓ hcap loc).toReal := by
      intro loc
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter (fun q : P ↦ q ∈ allSecretPos loc)) = allSecretPos loc := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilt, allSecretPos_card, Nat.cast_mul]
    calc
      ∑ loc : OrderedLocations P L ℓ,
          ∑ q : P, (if q ∈ allSecretPos loc then (locGenPMF P L ℓ hcap loc).toReal else 0)
        = ∑ loc : OrderedLocations P L ℓ, (L * ℓ : ℝ) * (locGenPMF P L ℓ hcap loc).toReal := by
            exact Finset.sum_congr rfl fun loc _ ↦ hinner loc
      _ = (L * ℓ : ℝ) * ∑ loc : OrderedLocations P L ℓ, (locGenPMF P L ℓ hcap loc).toReal := by
            rw [← Finset.mul_sum]
      _ = (L * ℓ : ℝ) := by
            rw [Cslib.Probability.PMF.sum_toReal, mul_one]
  -- Step 3: Conclude `|P| * f p = L * ℓ`.
  have hconst_sum : ∑ q : P, f q = (Fintype.card P : ℝ) * f p := by
    rw [Finset.sum_congr rfl fun q _ ↦ hconst q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  change f p = (L * ℓ : ℝ) / (Fintype.card P : ℝ)
  rw [eq_div_iff hne, mul_comm, ← hconst_sum, hsum]

/-- Write an entire bit-assignment `bits : P → Bool` into a cover medium instance `cover : D`
by folding `M.write` over a duplicate-free enumeration of `P`. -/
@[expose] noncomputable def writeBitMap {D P : Type*} {κ : ℕ} [Fintype P]
    (M : DeniableComputationMedium D P κ) (cover : D) (bits : P → Bool) : D :=
  (Finset.univ : Finset P).toList.foldl (fun acc p ↦ M.write acc p (bits p)) cover

/-- Helper: folding `M.write` over a duplicate-free list sets every position in the list
to `bits p` and leaves all other positions unchanged. -/
private theorem read_foldl_write {D P : Type*} {κ : ℕ} [DecidableEq P]
    (M : DeniableComputationMedium D P κ) (bits : P → Bool) :
    ∀ (l : List P) (_ : l.Nodup) (acc : D) (p : P),
      M.read (l.foldl (fun m q ↦ M.write m q (bits q)) acc) p =
        if p ∈ l then bits p else M.read acc p
  | [], _, acc, p => by simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte]
  | q :: rest, hnd, acc, p => by
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, read_foldl_write M bits rest hnd.2]
    by_cases hp : p ∈ rest
    · simp only [hp, List.mem_cons, or_true, ↓reduceIte]
    · by_cases hpq : p = q
      · subst hpq
        simp only [hp, List.mem_cons, true_or, ↓reduceIte, M.read_write_same]
      · simp only [hp, hpq, List.mem_cons, or_self, ↓reduceIte, M.read_write_ne acc hpq]

/-- Reading any position `p ∈ P` after `writeBitMap M cover bits` returns `bits p`. -/
@[simp] theorem read_writeBitMap {D P : Type*} {κ : ℕ} [Fintype P]
    (M : DeniableComputationMedium D P κ) (cover : D) (bits : P → Bool) (p : P) :
    M.read (writeBitMap M cover bits) p = bits p := by
  classical
  unfold writeBitMap
  rw [read_foldl_write M bits _ (Finset.nodup_toList _)]
  simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte]

/-- Combine `L` scenario input vectors `inputs : Fin L → Fin ℓ → Bool` at secret positions `loc`
with background noise `noise : P → Bool` at all non-secret positions (`Emb`, `main.tex:284`). -/
@[expose] noncomputable def embedBits {P : Type*} {L ℓ : ℕ}
    (loc : OrderedLocations P L ℓ) (inputs : Fin L → Fin ℓ → Bool) (noise : P → Bool) :
    P → Bool := by
  classical
  exact fun p ↦
    if h : ∃ x : Fin L × Fin ℓ, loc x = p then
      inputs h.choose.1 h.choose.2
    else
      noise p

/-- Reading `embedBits` at secret position `loc (j, i)` returns `inputs j i`. -/
@[simp] theorem embedBits_loc {P : Type*} {L ℓ : ℕ}
    (loc : OrderedLocations P L ℓ) (inputs : Fin L → Fin ℓ → Bool) (noise : P → Bool)
    (j : Fin L) (i : Fin ℓ) :
    embedBits loc inputs noise (loc (j, i)) = inputs j i := by
  classical
  unfold embedBits
  have hex : ∃ x : Fin L × Fin ℓ, loc x = loc (j, i) := ⟨(j, i), rfl⟩
  simp only [hex, ↓reduceDIte]
  have heq : hex.choose = (j, i) := loc.injective hex.choose_spec
  rw [heq]

/-- Reading `embedBits` at any non-secret position `p ∉ allSecretPos loc` returns `noise p`. -/
theorem embedBits_of_notMem {P : Type*} {L ℓ : ℕ}
    (loc : OrderedLocations P L ℓ) (inputs : Fin L → Fin ℓ → Bool) (noise : P → Bool)
    {p : P} (hp : p ∉ allSecretPos loc) :
    embedBits loc inputs noise p = noise p := by
  classical
  unfold embedBits
  have hneg : ¬ ∃ x : Fin L × Fin ℓ, loc x = p := by
    rintro ⟨x, rfl⟩
    exact hp (Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  simp only [hneg, ↓reduceDIte]

/-- **Definition 3 (`Emb` on `W` registers, `main.tex:284`)**:
Write embedded inputs and noise into `W` cover medium instances. -/
@[expose] noncomputable def embedMedium {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] (M : DeniableComputationMedium D P κ)
    (covers : Fin W → D) (loc : OrderedLocations P L ℓ)
    (inputs : Fin W → Fin L → Fin ℓ → Bool) (noise : Fin W → P → Bool) : Fin W → D :=
  fun w ↦ writeBitMap M (covers w) (embedBits loc (inputs w) (noise w))

/-- Register-wise evaluation of `embedMedium`. -/
theorem embedMedium_apply {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] (M : DeniableComputationMedium D P κ)
    (covers : Fin W → D) (loc : OrderedLocations P L ℓ)
    (inputs : Fin W → Fin L → Fin ℓ → Bool) (noise : Fin W → P → Bool) (w : Fin W) :
    embedMedium M covers loc inputs noise w =
      writeBitMap M (covers w) (embedBits loc (inputs w) (noise w)) := rfl

/-- **Definition 3 (`Ext`, `main.tex:288`)**:
Extract the output bits for scenario `j` at positions `L_j` across all `W` output registers. -/
@[expose] def extractScenario {D P : Type*} {κ W L ℓ : ℕ}
    (M : DeniableComputationMedium D P κ) (ms : Fin W → D)
    (loc : OrderedLocations P L ℓ) (j : Fin L) (i : Fin ℓ) (w : Fin W) : Bool :=
  M.read (ms w) (loc (j, i))

/-- **DCS Correctness (`main.tex:292`)**:
For every scenario `j : Fin L`, bit index `i : Fin ℓ`, and output register `w : Fin W`,
extracting from `Comp(C, Emb(covers, loc, inputs, noise))` returns the exact Boolean circuit
evaluation `evalCircuitAtBit C` on scenario `j`'s input bits at index `i`, completely
independent of all other scenarios and all background noise. -/
theorem dcs_correct {D P : Type*} {κ W L ℓ : ℕ} [Fintype P]
    (M : DeniableComputationMedium D P κ) (covers : Fin W → D)
    (loc : OrderedLocations P L ℓ) (inputs : Fin W → Fin L → Fin ℓ → Bool)
    (noise : Fin W → P → Bool) (C : DCMCircuit M W)
    (j : Fin L) (i : Fin ℓ) (w : Fin W) :
    extractScenario M
        (applyCircuitUniform M C (embedMedium M covers loc inputs noise)) loc j i w =
      evalCircuitAtBit C (fun r ↦ inputs r j i) w := by
  unfold extractScenario
  rw [read_applyCircuitUniform]
  congr 1
  funext r
  unfold embedMedium
  rw [read_writeBitMap, embedBits_loc]

/-- **Post-Computation Non-Secret Distribution Preservation (`main.tex:264-268, 295`)**:
At every non-secret position `p ∉ allSecretPos loc`, if background noise is i.i.d. `π` across
registers and positions and `M` preserves `π` (Property 3), then the post-computation bit
vector at `p` across all `W` registers remains distributed as i.i.d. `π`. -/
theorem dcs_nonsecret_preserves_dist {D P : Type*} {κ W L ℓ : ℕ} [Fintype P]
    (M : DeniableComputationMedium D P κ) {π : PMF Bool}
    (hpres : PreservesBitDistribution M π) (covers : Fin W → D)
    (loc : OrderedLocations P L ℓ) (inputs : Fin W → Fin L → Fin ℓ → Bool)
    (C : DCMCircuit M W) {p : P} (hp : p ∉ allSecretPos loc) :
    (Cslib.Probability.PMF.pi (fun _ : Fin W ↦ Cslib.Probability.PMF.pi (fun _ : P ↦ π))).map
        (fun noise w ↦
          M.read (applyCircuitUniform M C (embedMedium M covers loc inputs noise) w) p) =
      Cslib.Probability.PMF.pi (fun _ : Fin W ↦ π) := by
  have hfn :
      (fun noise : Fin W → P → Bool ↦ fun w : Fin W ↦
          M.read (applyCircuitUniform M C (embedMedium M covers loc inputs noise) w) p) =
        evalCircuitAtBit C ∘ (fun noise w ↦ noise w p) := by
    funext noise w
    rw [read_applyCircuitUniform]
    simp only [Function.comp_apply]
    congr 1
    funext r
    unfold embedMedium
    rw [read_writeBitMap, embedBits_of_notMem loc (inputs r) (noise r) hp]
  rw [hfn, ← PMF.map_comp]
  have heval :
      (Cslib.Probability.PMF.pi (fun _ : Fin W ↦ Cslib.Probability.PMF.pi (fun _ : P ↦ π))).map
          (fun noise w ↦ noise w p) =
        Cslib.Probability.PMF.pi (fun _ : Fin W ↦ π) := by
    have hmap := Cslib.Probability.PMF.pi_map
      (fun _ : Fin W ↦ Cslib.Probability.PMF.pi (fun _ : P ↦ π))
      (fun (_ : Fin W) (f : P → Bool) ↦ f p)
    rw [← hmap]
    congr 1
    funext _
    exact Cslib.Probability.PMF.pi_map_eval (fun _ : P ↦ π) p
  rw [heval]
  exact evalCircuitAtBit_preserves_iid hpres C

/-! ## Section 5.1: Image-Based DCM Instantiation (`sec:image-dcm`, `main.tex:418-450`) -/

/-- **Section 5.1 (`sec:image-dcm`, `main.tex:418-437`)**:
The RGB image-based Deniable Computation Medium `M_img` with data domain
`RgbImage h w = (Fin h × Fin w × Fin 3) → BitVec 8`, `n = h * w * 3` LSB positions,
LSB `imageRead`/`imageWrite`, and the Fredkin gate family `{fredkinGateVec}` (`κ = 3`). -/
@[expose] def imageDCM (h w : ℕ) :
    DeniableComputationMedium (RgbImage h w) (ImagePos h w) 3 where
  read := imageRead
  write := imageWrite
  read_write_same := imageRead_imageWrite_same
  read_write_ne := fun img _ _ hne b ↦ imageRead_imageWrite_ne img hne b
  gates := {fredkinGateVec}
  applyGate := fun G ms i p ↦ lsbWriteByte (ms i p) (G (fun j ↦ imageRead (ms j) p) i)
  read_applyGate := fun G _ ms p i ↦
    imageRead_lsbWriteByte_map (ms i) (fun q ↦ G (fun j ↦ imageRead (ms j) q) i) p

/-- The image-based DCM preserves every i.i.d. `Ber(p)` distribution (Property 3,
`main.tex:446`). -/
theorem imageDCM_preserves_bernoulli (h w : ℕ) (p : I) :
    PreservesBitDistribution (imageDCM h w) (Cslib.Probability.PMF.coin p) := by
  intro G hG
  rw [show G = fredkinGateVec from hG]
  exact fredkinGateVec_preserves_iidBernoulli p

/-- **Verification of Section 5.1 (`main.tex:439-447`)**:
`imageDCM h w` is a suitable DCM for every `Ber(p)` bit distribution whenever
`L * ℓ ≤ h * w * 3`. -/
theorem imageDCM_isSuitable (h w L ℓ : ℕ) (hcap : L * ℓ ≤ h * w * 3) (p : I) :
    IsSuitableDCM (imageDCM h w) (Cslib.Probability.PMF.coin p) L ℓ where
  capacity := by rw [imagePos_card]; exact hcap
  preserves_dist := imageDCM_preserves_bernoulli h w p

/-- **Unconditional non-degenerate standing-hypothesis witness**:
A concrete `2 × 2 × 3` RGB image (`n = 12` LSB positions) with `L = 2` scenarios of `ℓ = 2`
bits each and fair-coin noise `Ber(1/2)` jointly satisfies `IsSuitableDCM` and admits
nonempty disjoint location assignments `OrderedLocations`. -/
theorem imageDCM_standing_hypotheses_nonvacuous :
    IsSuitableDCM (imageDCM 2 2) (Cslib.Probability.PMF.coin halfUnitInterval) 2 2 ∧
      Nonempty (OrderedLocations (ImagePos 2 2) 2 2) ∧
      Fintype.card (ImagePos 2 2) = 12 := by
  have hcap : 2 * 2 ≤ Fintype.card (ImagePos 2 2) := by
    rw [imagePos_card]
    norm_num
  exact ⟨imageDCM_isSuitable 2 2 2 2 (by norm_num) halfUnitInterval,
    nonempty_orderedLocations hcap, by rw [imagePos_card]⟩

end Papers.arxiv_2605_01985

end
