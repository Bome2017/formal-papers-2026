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
public import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Emulation
public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
public import Papers.arxiv_2606_19129.Primitives

import CslibFrontier.Crypto.Protocols.UC.Machine
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Ring

/-!
# Threshold UC Framework and Sub-Protocol UC Security (Section 3.3, Lemma 1)

This module develops threshold-admissible Universal Composability directly over
`Cslib.Crypto.Protocols.UC` and proves UC security for all sub-protocols invoked by Giskard
(`arXiv:2606.19129`, Section 2.4 `main.tex:445-471`, Section 3.3.2 Lemma `main.tex:970-977`,
and Appendix C.1–C.2):

## Main definitions

* `Papers.arxiv_2606_19129.ThresholdEmulatesDummy`, `ThresholdEmulates`, `ThresholdRealizes`:
  static-corruption UC emulation restricted to an admissibility predicate
  `Admissible : Finset (Fin n) → Prop` (e.g., `C.card ≤ τ` or committee-wise honest majorities).
* `Papers.arxiv_2606_19129.fBA`, `piBA`: ideal Byzantine Agreement functionality and authenticated
  broadcast protocol wrapping `Cslib.Distributed.Byzantine.dolevStrong`.
* `Papers.arxiv_2606_19129.fVSSShare`, `piVSSShare`: BGW bivariate verifiable secret sharing
  functionality and protocol (`bivRowPoly`, `bivColPoly`).
* `Papers.arxiv_2606_19129.fVSSReconst`, `piVSSReconst`: Reed–Solomon robust reconstruction
  functionality and protocol (`vssReconst_unique_of_hammingDist`).
* `Papers.arxiv_2606_19129.fVSSSubShare`, `piVSSSubShare`: multi-sender VSS sub-sharing.
* `Papers.arxiv_2606_19129.fMultiply`, `piMultiplyHybrid`, `piMultiplyComposed`: BGW
  multiplication in the `F_VSSSubShare`-hybrid model and composed concrete protocol.
* `Papers.arxiv_2606_19129.fReshare`, `piReshareHybrid`, `piReshareComposed`: Protocol 2
  cross-committee share resharing in the `F_VSSSubShare`-hybrid model and composed protocol.
* `Papers.arxiv_2606_19129.fBroadcastDown`, `piBroadcastDown`: Protocol 3 majority-vote
  downward broadcast.

## Main results

* `Papers.arxiv_2606_19129.thresholdEmulates_iff_thresholdEmulatesDummy`: dummy-adversary
  completeness for threshold UC emulation.
* `Papers.arxiv_2606_19129.ThresholdRealizes.compose_trans`,
  `ThresholdRealizes.composeFamily_trans`, `ThresholdRealizes.composeMulti_trans`: single- and
  multi-session Canetti UC composition theorems for threshold admissibility.
* `Papers.arxiv_2606_19129.thresholdRealizes_of_perfectCoupling`: zero-advantage UC realization
  from a coupling between the real protocol and ideal functionality + simulator.
* `Papers.arxiv_2606_19129.ba_uc_realizes`, `vssShare_uc_realizes`, `vssReconst_uc_realizes`,
  `vssSubShare_uc_realizes`, `multiply_hybrid_uc_realizes`, `multiply_composed_uc_realizes`,
  `reshare_hybrid_uc_realizes`, `reshare_composed_uc_realizes`, `broadcastDown_uc_realizes`:
  Section 3.3.2 Lemma (`main.tex:970-977`) — zero-advantage UC security of every sub-protocol.
-/

public section

namespace Papers.arxiv_2606_19129

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Distributed.Byzantine
open scoped ENNReal NNReal

/-! ### Part 1: Threshold UC Emulation, Composition, and Perfect Coupling -/

section ThresholdUC

variable {n : ℕ} {In Out NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ BackQ BackR : Type}

/-- Threshold-admissible UC emulation of the dummy adversary: there exists a single
polynomially call-bounded simulator `S_D` whose distinguishing advantage against every
polynomially call-bounded environment is negligible on all corruption sets `C` satisfying
`Admissible C`. -/
def ThresholdEmulatesDummy (Admissible : Finset (Fin n) → Prop)
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂) : Prop :=
  ∃ (S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)) (pD : Polynomial ℕ),
    S_D.PolyBounded pD ∧
      ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
        ∀ (C : Finset (Fin n)), Admissible C →
          ∀ (Z : Environment n In Out (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
              advantage π φ (dummyAdversary n _ _) S_D C Z κ z ≤ ν κ

/-- Threshold-admissible UC emulation: every polynomially call-bounded adversary `A` admits a
polynomially call-bounded simulator `S` indistinguishable to every polynomially call-bounded
environment on every corruption set `C` satisfying `Admissible C`. -/
def ThresholdEmulates (Admissible : Finset (Fin n) → Prop)
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂) : Prop :=
  ∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (pA : Polynomial ℕ), A.PolyBounded pA →
    ∃ (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (C : Finset (Fin n)), Admissible C →
            ∀ (Z : Environment n In Out AdvQ AdvR),
              Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
                advantage π φ A S C Z κ z ≤ ν κ

/-- Threshold-admissible UC realization of an ideal functionality `F`. -/
abbrev ThresholdRealizes (Admissible : Finset (Fin n) → Prop)
    (π : Protocol n In Out NetQ NetR) (F : IdealFunctionality n In Out BackQ BackR) : Prop :=
  ThresholdEmulates Admissible π F.toProtocol

/-- Completeness of the dummy adversary for threshold UC emulation (Canetti Claim 11). -/
theorem thresholdEmulates_iff_thresholdEmulatesDummy (Admissible : Finset (Fin n) → Prop)
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂) :
    ThresholdEmulates Admissible π φ ↔ ThresholdEmulatesDummy Admissible π φ := by
  constructor
  · intro h
    exact h _ _ (dummyAdversary n _ _) 1 (dummyAdversary_polyBounded n _ _)
  · rintro ⟨S_D, pD, hSD, hadv⟩ AdvQ AdvR A pA hA
    refine ⟨compSim S_D A, pA * (pD + 1) + pD, compSim_polyBounded hSD hA, fun pZ ↦ ?_⟩
    obtain ⟨ν, hν, hbound⟩ := hadv (absorbPoly pZ pA)
    refine ⟨ν, hν, fun C hC Z hZ κ z ↦ ?_⟩
    rw [advantage_compSim]
    exact hbound C hC (absorbAdversary C A Z) (absorbAdversary_polyBounded C hA hZ) κ z

/-- Monotonicity of `ThresholdEmulates`: strengthening the admissibility predicate preserves
emulation. -/
theorem ThresholdEmulates.mono {A₁ A₂ : Finset (Fin n) → Prop}
    (himp : ∀ C, A₂ C → A₁ C) {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂} (h : ThresholdEmulates A₁ π φ) :
    ThresholdEmulates A₂ π φ := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, pS, hS, hadv⟩ := h AdvQ AdvR A pA hA
  refine ⟨S, pS, hS, fun pZ ↦ ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv pZ
  exact ⟨ν, hν, fun C hC Z hZ κ z ↦ hbound C (himp C hC) Z hZ κ z⟩

/-- Reflexivity of threshold UC emulation. -/
theorem ThresholdEmulates.refl (Admissible : Finset (Fin n) → Prop)
    (π : Protocol n In Out NetQ NetR) : ThresholdEmulates Admissible π π := by
  intro AdvQ AdvR A pA hA
  exact ⟨A, pA, hA, fun _ ↦ ⟨fun _ ↦ 0, negligible_zero, fun C _ Z _ κ z ↦ by simp⟩⟩

/-- Transitivity of threshold UC emulation. -/
theorem ThresholdEmulates.trans {Admissible : Finset (Fin n) → Prop}
    {π₁ : Protocol n In Out NetQ₁ NetR₁} {π₂ : Protocol n In Out NetQ₂ NetR₂}
    {π₃ : Protocol n In Out NetQ₃ NetR₃}
    (h₁₂ : ThresholdEmulates Admissible π₁ π₂) (h₂₃ : ThresholdEmulates Admissible π₂ π₃) :
    ThresholdEmulates Admissible π₁ π₃ := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S₂, pS₂, hS₂, hadv₁₂⟩ := h₁₂ AdvQ AdvR A pA hA
  obtain ⟨S₃, pS₃, hS₃, hadv₂₃⟩ := h₂₃ AdvQ AdvR S₂ pS₂ hS₂
  refine ⟨S₃, pS₃, hS₃, fun pZ ↦ ?_⟩
  obtain ⟨ν₁₂, hν₁₂, h₁⟩ := hadv₁₂ pZ
  obtain ⟨ν₂₃, hν₂₃, h₂⟩ := hadv₂₃ pZ
  refine ⟨ν₁₂ + ν₂₃, hν₁₂.add hν₂₃, fun C hC Z hZ κ z ↦ ?_⟩
  exact (advantage_triangle π₁ π₂ π₃ A S₂ S₃ C Z κ z).trans
    (add_le_add (h₁ C hC Z hZ κ z) (h₂ C hC Z hZ κ z))

/-- Single-subroutine Canetti UC composition for threshold-admissible emulation. -/
theorem ThresholdEmulates.compose {Admissible : Finset (Fin n) → Prop}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (h : ThresholdEmulates Admissible π φ) :
    ThresholdEmulates Admissible (compose ρ π) (compose ρ φ) := by
  rw [thresholdEmulates_iff_thresholdEmulatesDummy] at h ⊢
  obtain ⟨S, pD, hS, hadv⟩ := h
  refine ⟨hybridSim S, pD + 1, hybridSim_polyBounded hS, fun pZ ↦ ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv (absorbPoly pZ pρ)
  exact ⟨ν, hν, fun C hC Z hZ κ z ↦
    (advantage_compose ..).trans_le (hbound C hC _ (absorbHybrid_polyBounded C hρ hZ) κ z)⟩

/-- Modular hybrid replacement for `ThresholdRealizes` (Canetti Theorem 3, Corollary (b)). -/
theorem ThresholdRealizes.compose_trans {Admissible : Finset (Fin n) → Prop}
    {SubIn SubOut NQ NR GQ GR : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {G : IdealFunctionality n In Out GQ GR}
    {pρ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ)
    (hπ : ThresholdRealizes Admissible π F)
    (hρG : ThresholdRealizes Admissible (compose ρ F.toProtocol) G) :
    ThresholdRealizes Admissible (compose ρ π) G :=
  (ThresholdEmulates.compose hρ hπ).trans hρG

/-- Heterogeneous multi-session Canetti UC composition for threshold-admissible emulation. -/
theorem ThresholdEmulates.composeFamily {m : ℕ} {Admissible : Finset (Fin n) → Prop}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ) (hφ : ∀ j, (φ j).PolyBounded pφ)
    (h : ∀ j, ThresholdEmulates Admissible (π j) (φ j)) :
    ThresholdEmulates Admissible (composeFamily ρ π) (composeFamily ρ φ) := by
  rw [thresholdEmulates_iff_thresholdEmulatesDummy]
  choose S_D pD hSD hadv using fun j ↦
    (thresholdEmulates_iff_thresholdEmulatesDummy Admissible (π j) (φ j)).mp (h j)
  let pD_max : Polynomial ℕ := ∑ j : Fin m, pD j
  have hSD_max : ∀ j : Fin m, (S_D j).PolyBounded pD_max := fun j ↦
    (hSD j).mono fun κ ↦
      (Finset.single_le_sum (f := fun i ↦ (pD i).eval κ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)).trans_eq (map_sum (Polynomial.evalRingHom κ) pD Finset.univ).symm
  refine ⟨multiHybridSim S_D, Polynomial.C m * pD_max + 1,
    multiHybridSim_polyBounded hSD_max, fun pZ ↦ ?_⟩
  let qHop := sessionHopPoly m pZ pρ pπ pφ pD_max
  choose ν hν hbound using fun j ↦ hadv j qHop
  refine ⟨fun κ ↦ ∑ j : Fin m, ν j κ, ?_, fun C hC Z hZ κ z ↦ ?_⟩
  · have hsum : (fun κ ↦ ∑ j : Fin m, ν j κ) = ∑ j : Fin m, ν j := by
      funext κ; simp [Finset.sum_apply]
    rw [hsum]
    exact Negligible.sum Finset.univ fun j _ ↦ hν j
  · refine (advantage_composeFamily_le_sum ρ π φ S_D C Z κ z).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)
    exact hbound j C hC _ (sessionHopEnv_polyBounded C hρ hπ hφ hSD_max hZ j) κ z

/-- Homogeneous multi-session hybrid replacement for `ThresholdRealizes`. -/
theorem ThresholdRealizes.composeMulti_trans {m : ℕ} {Admissible : Finset (Fin n) → Prop}
    {SubIn SubOut NQ NR GQ GR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {G : IdealFunctionality n In Out GQ GR}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hF : F.toProtocol.PolyBounded pF)
    (hπF : ThresholdRealizes Admissible π F)
    (hρG : ThresholdRealizes Admissible (composeMulti ρ F.toProtocol) G) :
    ThresholdRealizes Admissible (composeMulti ρ π) G :=
  (ThresholdEmulates.composeFamily hρ (fun _ ↦ hπ) (fun _ ↦ hF) (fun _ ↦ hπF)).trans hρG

/-- Uniform sampling on a nonempty finite type makes at most one oracle call. -/
theorem isQueryBounded_uniform (α : Type) [Fintype α] [Nonempty α] :
    (ProbComp.uniform α).IsQueryBounded 1 := by
  unfold ProbComp.uniform ProbComp.unifFin
  rw [PFunctor.FreeM.map_eq_map]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- **Exact Machine-Coupling Soundness Theorem**: if two closed interactive machines `M₁` and `M₂`
over the same exported interface `E` admit a state relation `R`, an initial coupling `μ₀`, and a
per-query step coupling preserving `R`, then for every environment program `prog` their Boolean
output distributions are identically equal. -/
theorem closeEval_run_eq_of_coupling {ιE : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (R : M₁.State → M₂.State → Prop)
    (μ₀ : PMF (M₁.State × M₂.State))
    (hμ₀₁ : μ₀.map Prod.fst = M₁.init.eval)
    (hμ₀₂ : μ₀.map Prod.snd = M₂.init.eval)
    (hμ₀R : ∀ p ∈ μ₀.support, R p.1 p.2)
    (hstep : ∀ (q : ιE) (s₁ : M₁.State) (s₂ : M₂.State), R s₁ s₂ →
      ∃ μ : PMF (E q × M₁.State × M₂.State),
        μ.map (fun t ↦ (t.1, t.2.1)) = Machine.closeEval ((M₁.handle q).run s₁) ∧
        μ.map (fun t ↦ (t.1, t.2.2)) = Machine.closeEval ((M₂.handle q).run s₂) ∧
        ∀ t ∈ μ.support, R t.2.1 t.2.2)
    (prog : ProbOracleComp E Bool) :
    (M₁.run prog).eval = (M₂.run prog).eval := by
  have hle : ∀ (A B : Machine OracleSpec.empty E) (R' : A.State → B.State → Prop),
      (∀ (q : ιE) (s₁ : A.State) (s₂ : B.State), R' s₁ s₂ →
        ∃ μ : PMF (E q × A.State × B.State),
          μ.map (fun t ↦ (t.1, t.2.1)) = Machine.closeEval ((A.handle q).run s₁) ∧
          μ.map (fun t ↦ (t.1, t.2.2)) = Machine.closeEval ((B.handle q).run s₂) ∧
          ∀ t ∈ μ.support, R' t.2.1 t.2.2) →
      ∀ s₁ s₂, R' s₁ s₂ → ∀ y : Bool,
        Machine.closeEval (A.runFrom prog s₁ >>= fun x ↦ pure x.1) y ≤
          Machine.closeEval (B.runFrom prog s₂ >>= fun x ↦ pure x.1) y := by
    intro A B R' hst s₁ s₂ hR y
    refine Machine.closeEval_runFrom_le_intertwine A B (fun _ ↦ True) R' (fun _ ↦ False) prog
      (.of_forall (fun q ↦ by cases q <;> trivial) _) s₁ s₂ hR
      (fun x ↦ pure x.1) (fun x ↦ pure x.1) y
      (fun _ _ _ _ ↦ le_rfl) (fun _ _ h ↦ h.elim) (fun _ _ _ _ h ↦ h.elim) ?_
    intro q s₁' s₂' k₁ k₂ _ hR' hcont _
    obtain ⟨μ, hμ₁, hμ₂, hμR⟩ := hst q s₁' s₂' hR'
    rw [Machine.closeEval_bind, Machine.closeEval_bind, ← hμ₁, ← hμ₂,
      PMF.bind_map, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun t ↦ ?_
    by_cases ht : t ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (hcont t.1 t.2.1 t.2.2 (hμR t ht)) zero_le
    · rw [PMF.mem_support_iff, not_not] at ht
      simp [ht]
  have heq_from : ∀ s₁ s₂, R s₁ s₂ → ∀ y : Bool,
      Machine.closeEval (M₁.runFrom prog s₁ >>= fun x ↦ pure x.1) y =
        Machine.closeEval (M₂.runFrom prog s₂ >>= fun x ↦ pure x.1) y := by
    intro s₁ s₂ hR y
    refine le_antisymm (hle M₁ M₂ R hstep s₁ s₂ hR y) ?_
    refine hle M₂ M₁ (fun b a ↦ R a b) ?_ s₂ s₁ hR y
    intro q s₂' s₁' hR'
    obtain ⟨μ, hμ₁, hμ₂, hμR⟩ := hstep q s₁' s₂' hR'
    refine ⟨μ.map (fun t ↦ (t.1, t.2.2, t.2.1)), ?_, ?_, ?_⟩
    · rw [PMF.map_comp]; exact hμ₂
    · rw [PMF.map_comp]; exact hμ₁
    · intro t ht
      rw [PMF.support_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      exact hμR t' ht'
  have hrun_eq : ∀ (M : Machine OracleSpec.empty E),
      (M.run prog).eval =
        M.init.eval.bind fun s ↦ Machine.closeEval (M.runFrom prog s >>= fun x ↦ pure x.1) := by
    intro M
    unfold Machine.run Machine.link
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
    congr 1
    funext s
    rw [Machine.closeProgram_map, ProbComp.eval_map, Machine.closeEval_bind]
    simp only [Machine.closeEval_pure, PMF.map, Function.comp_def]
    rfl
  ext y
  rw [hrun_eq M₁, hrun_eq M₂, ← hμ₀₁, ← hμ₀₂, PMF.bind_map, PMF.bind_map,
    PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : p ∈ μ₀.support
  · dsimp only [Function.comp_apply]
    rw [heq_from p.1 p.2 (hμ₀R p hp) y]
  · rw [PMF.mem_support_iff, not_not] at hp
    simp [hp]

/-- **Perfect-Simulation Bridge for Threshold UC**: if a polynomially call-bounded dummy-adversary
simulator `S_D` admits a state coupling against `corruptRouter C (π κ C)` for every security
parameter `κ` and every admissible corruption set `C`, then `π` UC-realizes `F` with zero
distinguishing advantage. -/
theorem thresholdRealizes_of_perfectCoupling (Admissible : Finset (Fin n) → Prop)
    (π : Protocol n In Out NetQ NetR) (F : IdealFunctionality n In Out BackQ BackR)
    (S_D : Adversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)
      (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    (pD : Polynomial ℕ) (hSD : S_D.PolyBounded pD)
    (hcouple : ∀ (κ : ℕ) (C : Finset (Fin n)), Admissible C →
      ∃ (R : (corruptRouter C (π κ C)).State →
            (execMachine F.toProtocol S_D κ C).State → Prop)
        (μ₀ : PMF ((corruptRouter C (π κ C)).State ×
            (execMachine F.toProtocol S_D κ C).State)),
        μ₀.map Prod.fst = (corruptRouter C (π κ C)).init.eval ∧
        μ₀.map Prod.snd = (execMachine F.toProtocol S_D κ C).init.eval ∧
        (∀ p ∈ μ₀.support, R p.1 p.2) ∧
        ∀ (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ)
          (s₁ : (corruptRouter C (π κ C)).State)
          (s₂ : (execMachine F.toProtocol S_D κ C).State), R s₁ s₂ →
          ∃ μ : PMF (execSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) q ×
              (corruptRouter C (π κ C)).State ×
              (execMachine F.toProtocol S_D κ C).State),
            μ.map (fun t ↦ (t.1, t.2.1)) =
              Machine.closeEval (((corruptRouter C (π κ C)).handle q).run s₁) ∧
            μ.map (fun t ↦ (t.1, t.2.2)) =
              Machine.closeEval (((execMachine F.toProtocol S_D κ C).handle q).run s₂) ∧
            ∀ t ∈ μ.support, R t.2.1 t.2.2) :
    ThresholdRealizes Admissible π F := by
  rw [ThresholdRealizes, thresholdEmulates_iff_thresholdEmulatesDummy]
  refine ⟨S_D, pD, hSD, fun _ ↦ ⟨fun _ ↦ 0, negligible_zero, fun C hC Z _ κ z ↦ ?_⟩⟩
  obtain ⟨R, μ₀, hμ₀₁, hμ₀₂, hμ₀R, hstep⟩ := hcouple κ C hC
  have heval : (exec π (dummyAdversary n _ _) C Z κ z).eval =
      (exec F.toProtocol S_D C Z κ z).eval := by
    rw [exec_dummyAdversary]
    exact closeEval_run_eq_of_coupling _ _ R μ₀ hμ₀₁ hμ₀₂ hμ₀R hstep (Z κ z)
  rw [advantage, heval]
  simp

/-- Helper: constructing a coupling from equal `PMF`s `p₁ = p₂` pushed forward through two state
updates. -/
theorem exists_coupling_of_pmf_eq {α β₁ β₂ γ : Type}
    {p₁ p₂ : PMF α} (hp : p₁ = p₂)
    (reply : α → γ) (upd₁ : α → β₁) (upd₂ : α → β₂)
    (R : β₁ → β₂ → Prop) (hR : ∀ a, R (upd₁ a) (upd₂ a)) :
    ∃ μ : PMF (γ × β₁ × β₂),
      μ.map (fun t ↦ (t.1, t.2.1)) = p₁.map (fun a ↦ (reply a, upd₁ a)) ∧
      μ.map (fun t ↦ (t.1, t.2.2)) = p₂.map (fun a ↦ (reply a, upd₂ a)) ∧
      ∀ t ∈ μ.support, R t.2.1 t.2.2 := by
  refine ⟨p₁.map (fun a ↦ (reply a, upd₁ a, upd₂ a)), ?_, ?_, ?_⟩
  · rw [PMF.map_comp]; rfl
  · rw [PMF.map_comp, hp]; rfl
  · intro t ht
    rw [PMF.support_map] at ht
    obtain ⟨a, _, rfl⟩ := ht
    exact hR a

/-- Helper: deterministic step coupling when both sides return the same pure result and related
next states. -/
theorem exists_coupling_pure {β₁ β₂ γ : Type} {r : γ} {s₁ : β₁} {s₂ : β₂}
    (R : β₁ → β₂ → Prop) (hR : R s₁ s₂) :
    ∃ μ : PMF (γ × β₁ × β₂),
      μ.map (fun t ↦ (t.1, t.2.1)) = PMF.pure (r, s₁) ∧
      μ.map (fun t ↦ (t.1, t.2.2)) = PMF.pure (r, s₂) ∧
      ∀ t ∈ μ.support, R t.2.1 t.2.2 := by
  refine ⟨PMF.pure (r, s₁, s₂), by simp, by simp, ?_⟩
  intro t ht
  rw [PMF.mem_support_pure_iff] at ht
  subst ht
  exact hR

/-- Simplification of `execMachine` on the party port `.inl (i, x)` for an ideal functionality. -/
theorem closeEval_execMachine_ideal_inl {AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (S : Adversary n AdvQ AdvR (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : In)
    (sS : (S κ C).State) (sF : F.State) :
    Machine.closeEval
      (((execMachine F.toProtocol S κ C).handle (.inl (i, x))).run (sS, sF)) =
      if i ∈ C then PMF.pure (none, (sS, sF))
      else ((F.onInput i x).run sF).eval.map (fun p ↦ (p.1, (sS, p.2))) := by
  change Machine.closeEval
    (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C (F.toProtocol κ C)).runFrom
        (ProbOracleComp.query (.inl (i, x)) >>= fun a ↦ pure (a, sS)) sF) = _
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, corruptRouter, IdealFunctionality.toProtocol, StateT.run_pure,
      Machine.runFrom_pure, Machine.closeEval_map, Machine.closeEval_bind,
      Machine.closeEval_pure, PMF.map, PMF.pure_bind]
    rfl
  · simp only [hi, ↓reduceIte, corruptRouter, IdealFunctionality.toProtocol, StateT.run,
      Machine.runFrom_pure, Machine.closeEval_map, Machine.closeEval_bind,
      Machine.closeEval_sample, Machine.closeEval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind]
    rfl

/-- Simplification of `execMachine` on an adversary query `.inr q` for an ideal functionality. -/
theorem closeEval_execMachine_ideal_inr {AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (S : Adversary n AdvQ AdvR (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    (κ : ℕ) (C : Finset (Fin n)) (q : AdvQ)
    (sS : (S κ C).State) (sF : F.State) :
    Machine.closeEval
      (((execMachine F.toProtocol S κ C).handle (.inr q)).run (sS, sF)) =
      (Machine.closeEval
        ((corruptRouter C (F.toProtocol κ C)).runFrom
          (Machine.liftRightProgram (partySpec n In Out) (((S κ C).handle q).run sS)) sF)).map
        (fun x ↦ (x.1.1, (x.1.2, x.2))) := by
  change Machine.closeEval
    ((fun x ↦ (x.1.1, (x.1.2, x.2))) <$>
      (corruptRouter C (F.toProtocol κ C)).runFrom
        (Machine.liftRightProgram (partySpec n In Out) (((S κ C).handle q).run sS)) sF) = _
  rw [Machine.closeEval_map]

/-- Simplification of `corruptRouter` on an honest-party input query `.inl (i, x)`. -/
theorem closeEval_corruptRouter_inl
    (P : Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : In) (s : (P κ C).State) :
    Machine.closeEval (((corruptRouter C (P κ C)).handle (.inl (i, x))).run s) =
      if i ∈ C then PMF.pure (none, s)
      else Machine.closeEval (((P κ C).handle (.inl (i, x))).run s) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, corruptRouter, StateT.run_pure, Machine.closeEval_pure]
  · simp only [hi, ↓reduceIte, corruptRouter]

/-- Simplification of `corruptRouter` on a corrupt-party input query `.inr (.inl (i, x))`. -/
theorem closeEval_corruptRouter_inr_inl
    (P : Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : In) (s : (P κ C).State) :
    Machine.closeEval (((corruptRouter C (P κ C)).handle (.inr (.inl (i, x)))).run s) =
      if i ∈ C then
        (Machine.closeEval (((P κ C).handle (.inl (i, x))).run s)).map (Prod.map Sum.inl _root_.id)
      else PMF.pure (.inl none, s) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, corruptRouter, StateT.run_map, Machine.closeEval_map]
    rfl
  · simp only [hi, ↓reduceIte, corruptRouter, StateT.run_pure, Machine.closeEval_pure]

/-- Simplification of `corruptRouter` on a network query `.inr (.inr q)`. -/
theorem closeEval_corruptRouter_inr_inr
    (P : Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (q : NetQ) (s : (P κ C).State) :
    Machine.closeEval (((corruptRouter C (P κ C)).handle (.inr (.inr q))).run s) =
      (Machine.closeEval (((P κ C).handle (.inr q)).run s)).map (Prod.map Sum.inr _root_.id) := by
  simp only [corruptRouter, StateT.run_map, Machine.closeEval_map]
  rfl

/-- Running a single backdoor query against a corruption-routed ideal functionality. -/
theorem runFrom_corruptRouter_ideal_backdoor
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    (q : BackQ) (sF : F.State) :
    (corruptRouter C (F.toProtocol κ C)).runFrom
      (ProbOracleComp.query (.inr (.inr q))) sF =
      Prod.map Sum.inr _root_.id <$> ProbOracleComp.sample ((F.onBackdoor q).run sF) := by
  erw [Machine.runFrom_query]
  simp only [corruptRouter, IdealFunctionality.toProtocol, StateT.run_map]
  rfl

/-- Running a single corrupt-party input query against a corruption-routed ideal functionality. -/
theorem runFrom_corruptRouter_ideal_corruptInput
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : In) (sF : F.State) :
    (corruptRouter C (F.toProtocol κ C)).runFrom
      (ProbOracleComp.query (.inr (.inl (i, x)))) sF =
      if i ∈ C then
        Prod.map Sum.inl _root_.id <$> ProbOracleComp.sample ((F.onInput i x).run sF)
      else pure (.inl none, sF) := by
  erw [Machine.runFrom_query]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, corruptRouter, IdealFunctionality.toProtocol, StateT.run_map]
    rfl
  · simp only [hi, ↓reduceIte, corruptRouter, IdealFunctionality.toProtocol, StateT.run_pure]

/-- Evaluating a corrupt-party forwarding simulator against `F.toProtocol` when `i ∈ C` and
`F.onInput i x` deterministically returns `(out, sF')`. -/
theorem closeEval_ideal_forward_corruptInput_mem {SimS OutNetR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∈ C) (x : In) (sSim : SimS) (sF sF' : F.State) (out : Option Out)
    (k : RoutedNetR Out BackR →
      ProbOracleComp (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
        (RoutedNetR Out OutNetR × SimS))
    (hk : k (.inl out) = pure (.inl out, sSim))
    (hOn : (F.onInput i x).run sF = pure (out, sF')) :
    (Machine.closeEval
      ((corruptRouter C (F.toProtocol κ C)).runFrom
        (Machine.liftRightProgram (partySpec n In Out)
          (ProbOracleComp.query (spec := netSpec (RoutedNetQ n In BackQ)
            (RoutedNetR Out BackR)) (.inl (i, x)) >>= k))
        sF)).map (fun z ↦ (z.1.1, (z.1.2, z.2))) =
    PMF.pure (.inl out, (sSim, sF')) := by
  simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
  erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
  simp only [hi, ↓reduceIte, hOn, ProbOracleComp.sample_pure, map_pure, Prod.map_apply, id_eq]
  erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind]
  rw [hk]
  erw [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]
  simp [PMF.map]; rfl

/-- Evaluating a corrupt-party forwarding simulator against `F.toProtocol` when `i ∉ C`. -/
theorem closeEval_ideal_forward_corruptInput_not_mem {SimS OutNetR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) (x : In) (sSim : SimS) (sF : F.State)
    (k : RoutedNetR Out BackR →
      ProbOracleComp (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
        (RoutedNetR Out OutNetR × SimS))
    (hk : k (.inl none) = pure (.inl none, sSim)) :
    (Machine.closeEval
      ((corruptRouter C (F.toProtocol κ C)).runFrom
        (Machine.liftRightProgram (partySpec n In Out)
          (ProbOracleComp.query (spec := netSpec (RoutedNetQ n In BackQ)
            (RoutedNetR Out BackR)) (.inl (i, x)) >>= k))
        sF)).map (fun z ↦ (z.1.1, (z.1.2, z.2))) =
    PMF.pure (.inl none, (sSim, sF)) := by
  simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
  erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
  simp only [hi, ↓reduceIte]
  erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind]
  rw [hk]
  erw [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]
  simp [PMF.map]; rfl

end ThresholdUC

/-! ### Part 2: Lemma 1 of Section 3.3.2 (`main.tex:970-977`) — Sub-Protocol UC Security -/

section SubProtocols

/-! #### 2.1 `F_BA` and Authenticated Byzantine Agreement (`dolevStrong`) -/

section BASubProtocol

variable {m : ℕ} {Val : Type} [DecidableEq Val]

/-- Party inputs to `BA`: the dealer supplies a value; non-dealers poll. -/
inductive BAIn (Val : Type) : Type
  | deal (v : Val)
  | poll
  deriving DecidableEq

/-- Network trigger for `BA` with authenticated synchronous message schedule `adv`. -/
structure BANetQ (m : ℕ) (Val : Type) : Type where
  /-- Adversarial schedule mapping `(round, sender, receiver)` to signed chains. -/
  adv : ℕ → Fin m → Fin m → List (SignedChain (Fin m) Val)

/-- Authenticated channel filter enforcing signature unforgeability for `dolevStrong` by
dropping any adversarial chain carrying an honest signer `k ∉ C` who has not genuinely emitted a
chain for that value in an earlier round `< r`. -/
noncomputable def verifySigsDolevStrong (dealer : Fin m) (v₀ : Val) (τ : ℕ)
    (C : Finset (Fin m)) (input : Val)
    (adv : ℕ → Fin m → Fin m → List (SignedChain (Fin m) Val)) :
    ℕ → Fin m → Fin m → List (SignedChain (Fin m) Val)
  | r =>
      let prev : ℕ → Fin m → Fin m → List (SignedChain (Fin m) Val) :=
        fun r' ↦ if _ : r' < r then
          verifySigsDolevStrong dealer v₀ τ C input adv r'
        else fun _ _ ↦ []
      fun j i ↦ (adv r j i).filter fun c ↦
        by
          classical
          exact decide (∀ k ∈ c.signers, k ∉ C →
            ∃ r' < r, ∃ dst : Fin m,
              ∃ c' ∈ (dolevStrong (Fin m) Val dealer v₀ τ).send r' k
                ((dolevStrong (Fin m) Val dealer v₀ τ).state C prev input r' k) dst,
                c'.value = c.value ∧ k ∈ c'.signers)
termination_by r => r

private theorem dolevStrong_state_congr_adv (dealer : Fin m) (v₀ : Val) (τ : ℕ)
    (C : Finset (Fin m)) (input : Val)
    {adv₁ adv₂ : ℕ → Fin m → Fin m → List (SignedChain (Fin m) Val)}
    {r : ℕ} (h : ∀ r' < r, adv₁ r' = adv₂ r') :
    (dolevStrong (Fin m) Val dealer v₀ τ).state C adv₁ input r =
      (dolevStrong (Fin m) Val dealer v₀ τ).state C adv₂ input r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext i
    have hprev := ih (fun r' hr' ↦ h r' (Nat.lt_succ_of_lt hr'))
    simp only [AuthProtocol.state, AuthProtocol.selectMsg, hprev, h r (Nat.lt_succ_self r)]

private theorem verifySigsDolevStrong_unforgeable (dealer : Fin m) (v₀ : Val) (τ : ℕ)
    (C : Finset (Fin m)) (input : Val)
    (adv : ℕ → Fin m → Fin m → List (SignedChain (Fin m) Val)) :
    (dolevStrong (Fin m) Val dealer v₀ τ).Unforgeable C input
      (verifySigsDolevStrong dealer v₀ τ C input adv) := by
  classical
  intro r j _ i c hc k hk hkC
  rw [verifySigsDolevStrong] at hc
  simp only [List.mem_filter, decide_eq_true_eq] at hc
  obtain ⟨r', hr', dst, c', hc', hval, hk'⟩ := hc.2 k hk hkC
  refine ⟨r', hr', dst, c', ?_, hval, hk'⟩
  have hst := dolevStrong_state_congr_adv dealer v₀ τ C input
    (adv₁ := fun r'' ↦ if _ : r'' < r then verifySigsDolevStrong dealer v₀ τ C input adv r''
      else fun _ _ ↦ [])
    (adv₂ := verifySigsDolevStrong dealer v₀ τ C input adv) (r := r')
    (fun r'' hr'' ↦ by simp [lt_trans hr'' hr'])
  rwa [hst] at hc'

end BASubProtocol

section BAUC

/-- Ideal Byzantine Agreement functionality `F_BA` (`main.tex:954`): records the dealer's input
(defaulting to `v₀`) and, upon delivery, outputs the agreed value to all parties and leaks it on
the backdoor. -/
def fBA (m : ℕ) (Val : Type) (dealer : Fin m) (v₀ : Val) :
    IdealFunctionality m (BAIn Val) Val PUnit (Option Val) where
  State := Val × Option Val
  init _ _ := pure (v₀, none)
  onInput i inp := fun ⟨val, out⟩ ↦
    match inp with
    | .deal v =>
        if i = dealer then pure (out, (v, out)) else pure (out, (val, out))
    | .poll => pure (out, (val, out))
  onBackdoor _ := fun ⟨val, out⟩ ↦
    match out with
    | some v => pure (some v, (val, some v))
    | none => pure (some val, (val, some val))

/-- Concrete authenticated Byzantine Agreement protocol `Π_BA` wrapping `dolevStrong` for `τ + 1`
rounds under authenticated channels. -/
noncomputable def piBA (m τ : ℕ) (Val : Type) [DecidableEq Val] (dealer : Fin m) (v₀ : Val) :
    Protocol m (BAIn Val) Val (BANetQ m Val) (Option Val) :=
  fun _ C ↦
    { State := Val × Option (Fin m → Val)
      init := pure (v₀, none)
      handle
        | .inl (i, .deal v) => fun ⟨val, out⟩ ↦
            if i = dealer then pure (out.map (fun f ↦ f i), (v, out))
            else pure (out.map (fun f ↦ f i), (val, out))
        | .inl (i, .poll) => fun ⟨val, out⟩ ↦
            pure (out.map (fun f ↦ f i), (val, out))
        | .inr q => fun ⟨val, out⟩ ↦
            match out with
            | some f =>
                let chosen :=
                  if h : ∃ i : Fin m, i ∉ C then f (Classical.choose h) else v₀
                pure (some chosen, (val, some f))
            | none =>
                let adv' := verifySigsDolevStrong dealer v₀ τ C val q.adv
                let f : Fin m → Val :=
                  fun i ↦ (dolevStrong (Fin m) Val dealer v₀ τ).decision C adv' val (τ + 1) i
                let chosen :=
                  if h : ∃ i : Fin m, i ∉ C then f (Classical.choose h) else v₀
                pure (some chosen, (val, some f)) }

/-- UC simulator for `piBA`: tracks corrupt-dealer input and simulated Dolev–Strong outputs; when
`dealer ∉ C`, triggers `fBA` to obtain the broadcast output `v` and simulates `dolevStrong` on
`v`; when `dealer ∈ C`, runs `dolevStrong` internally to extract the honest agreement value `v*`,
submits `v*` on behalf of the corrupt dealer to `fBA`, and delivers. -/
noncomputable def simBA (m τ : ℕ) (Val : Type) [DecidableEq Val] (dealer : Fin m) (v₀ : Val) :
    Adversary m
      (RoutedNetQ m (BAIn Val) (BANetQ m Val)) (RoutedNetR Val (Option Val))
      (RoutedNetQ m (BAIn Val) PUnit) (RoutedNetR Val (Option Val)) :=
  fun _ C ↦
    { State := Val × Option (Fin m → Val)
      init := pure (v₀, none)
      handle
        | .inl (i, inp) => fun ⟨sVal, sOut⟩ ↦
            if i ∈ C then
              match inp with
              | .deal v =>
                  if i = dealer then pure (.inl (sOut.map (· i)), (v, sOut))
                  else pure (.inl (sOut.map (· i)), (sVal, sOut))
              | .poll => pure (.inl (sOut.map (· i)), (sVal, sOut))
            else
              pure (.inl none, (sVal, sOut))
        | .inr q => fun ⟨sVal, sOut⟩ ↦
            match sOut with
            | some f =>
                let chosen :=
                  if h : ∃ i : Fin m, i ∉ C then f (Classical.choose h) else v₀
                pure (.inr (some chosen), (sVal, some f))
            | none => do
                if dealer ∈ C then
                  let adv' := verifySigsDolevStrong dealer v₀ τ C sVal q.adv
                  let f : Fin m → Val :=
                    fun i ↦ (dolevStrong (Fin m) Val dealer v₀ τ).decision C adv' sVal (τ + 1) i
                  let vStar : Val :=
                    if h : ∃ i : Fin m, i ∉ C then f (Classical.choose h) else v₀
                  let _ ← ProbOracleComp.query (.inl (dealer, .deal vStar))
                  let _ ← ProbOracleComp.query (.inr PUnit.unit)
                  pure (.inr (some vStar), (sVal, some f))
                else
                  let r ← ProbOracleComp.query (.inr PUnit.unit)
                  let val := match r with | .inr (some v) => v | _ => v₀
                  let adv' := verifySigsDolevStrong dealer v₀ τ C val q.adv
                  let f : Fin m → Val :=
                    fun i ↦ (dolevStrong (Fin m) Val dealer v₀ τ).decision C adv' val (τ + 1) i
                  let chosen :=
                    if h : ∃ i : Fin m, i ∉ C then f (Classical.choose h) else v₀
                  pure (.inr (some chosen), (sVal, some f)) }

private theorem simBA_polyBounded (m τ : ℕ) (Val : Type) [DecidableEq Val]
    (dealer : Fin m) (v₀ : Val) :
    (simBA m τ Val dealer v₀).PolyBounded 2 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q ⟨sVal, sOut⟩ ↦ ?_⟩
  rcases q with ⟨i, inp⟩ | q
  · simp only [simBA, StateT.run]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      cases inp with
      | deal v =>
        by_cases hid : i = dealer
        · simp only [hid, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
        · simp only [hid, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
      | poll => exact OracleComp.IsCostBounded.pure _ _
    · simp only [hi, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
  · cases sOut with
    | some f => exact OracleComp.IsCostBounded.pure _ _
    | none =>
      simp only [simBA, StateT.run]
      by_cases hd : dealer ∈ C
      · simp only [hd, ↓reduceIte]
        refine ((OracleComp.IsCostBounded.query _).bind fun _ ↦
          (OracleComp.IsCostBounded.query _).bind fun _ ↦
            OracleComp.IsCostBounded.pure _ 0).mono (by simp)
      · simp only [hd, ↓reduceIte]
        refine ((OracleComp.IsCostBounded.query _).bind fun _ ↦
          OracleComp.IsCostBounded.pure _ 0).mono (by simp)

/-- **Section 3.3.2 Lemma (`BA` part, `main.tex:971`)**: for `τ < m`, `piBA` (wrapping
`dolevStrong`) UC-realizes `fBA` with zero distinguishing advantage against every static
corruption set `C` with `C.card ≤ τ`. -/
theorem ba_uc_realizes {m τ : ℕ} (hτ : τ < m) (Val : Type) [DecidableEq Val]
    (dealer : Fin m) (v₀ : Val) :
    ThresholdRealizes (fun C : Finset (Fin m) ↦ C.card ≤ τ)
      (piBA m τ Val dealer v₀) (fBA m Val dealer v₀) := by
  refine thresholdRealizes_of_perfectCoupling _ _ _ (simBA m τ Val dealer v₀) 2
    (simBA_polyBounded m τ Val dealer v₀) ?_
  intro κ C hC
  have hHonEx : ∃ i : Fin m, i ∉ C := by
    by_contra h
    push Not at h
    have huniv : Finset.univ ⊆ C := fun i _ ↦ h i
    have hle : m ≤ C.card := by simpa [Finset.card_univ] using Finset.card_le_card huniv
    omega
  have hDS := dolevStrong_solvesAuthenticatedBroadcast (P := Fin m) (V := Val) dealer v₀ τ
    (R := τ + 1) le_rfl
  let R : (Val × Option (Fin m → Val)) →
      ((Val × Option (Fin m → Val)) × (Val × Option Val)) → Prop :=
    fun s₁ s₂ ↦
      (dealer ∉ C → s₁.1 = s₂.2.1) ∧
      (dealer ∈ C → s₁.1 = s₂.1.1) ∧
      s₁.2 = s₂.1.2 ∧
      ((s₁.2 = none ∧ s₂.2.2 = none) ∨
       ∃ (f : Fin m → Val) (v : Val),
         s₁.2 = some f ∧ s₂.2.2 = some v ∧ ∀ i ∉ C, f i = v)
  refine ⟨R, PMF.pure ((v₀, none), ((v₀, none), (v₀, none))),
    by simp [corruptRouter, piBA],
    by simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, simBA, fBA,
      IdealFunctionality.toProtocol, corruptRouter], ?_, ?_⟩
  · intro p hp
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · intro q ⟨val₁, out₁⟩ ⟨⟨sVal, sOut⟩, ⟨fVal, fOut⟩⟩ ⟨hvalH, hvalC, houtEq, hmode⟩
    dsimp only at hvalH hvalC houtEq hmode
    subst houtEq
    rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | q⟩
    · -- Honest party port `.inl (i, inp)`.
      erw [closeEval_corruptRouter_inl, closeEval_execMachine_ideal_inl]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        exact exists_coupling_pure R ⟨hvalH, hvalC, rfl, hmode⟩
      · simp only [hi, ↓reduceIte]
        cases inp with
        | deal v =>
          by_cases hid : i = dealer
          · subst hid
            rcases hmode with ⟨rfl, rfl⟩ | ⟨f, vOut, rfl, rfl, hf⟩
            · have h1 : Machine.closeEval
                  (((piBA m τ Val i v₀ κ C).handle (.inl (i, .deal v))).run (val₁, none)) =
                  PMF.pure (none, (v, none)) := by
                simp [piBA, StateT.run]
              have h2 : (((fBA m Val i v₀).onInput i (.deal v)).run (fVal, none)).eval.map
                  (fun p ↦ (p.1, ((sVal, (none : Option (Fin m → Val))), p.2))) =
                  PMF.pure (none, ((sVal, none), (v, none))) := by
                simp [fBA, StateT.run, PMF.map]
              erw [h1, h2]
              exact exists_coupling_pure R
                ⟨fun _ ↦ rfl, fun h ↦ (hi h).elim, rfl, Or.inl ⟨rfl, rfl⟩⟩
            · have h1 : Machine.closeEval
                  (((piBA m τ Val i v₀ κ C).handle (.inl (i, .deal v))).run (val₁, some f)) =
                  PMF.pure (some vOut, (v, some f)) := by
                simp [piBA, StateT.run, hf i hi]
              have h2 : (((fBA m Val i v₀).onInput i (.deal v)).run (fVal, some vOut)).eval.map
                  (fun p ↦ (p.1, ((sVal, some f), p.2))) =
                  PMF.pure (some vOut, ((sVal, some f), (v, some vOut))) := by
                simp [fBA, StateT.run, PMF.map]
              erw [h1, h2]
              exact exists_coupling_pure R
                ⟨fun _ ↦ rfl, fun h ↦ (hi h).elim, rfl, Or.inr ⟨f, vOut, rfl, rfl, hf⟩⟩
          · rcases hmode with ⟨rfl, rfl⟩ | ⟨f, vOut, rfl, rfl, hf⟩
            · have h1 : Machine.closeEval
                  (((piBA m τ Val dealer v₀ κ C).handle (.inl (i, .deal v))).run (val₁, none)) =
                  PMF.pure (none, (val₁, none)) := by
                simp [piBA, hid, StateT.run]
              have h2 : (((fBA m Val dealer v₀).onInput i (.deal v)).run (fVal, none)).eval.map
                  (fun p ↦ (p.1, ((sVal, (none : Option (Fin m → Val))), p.2))) =
                  PMF.pure (none, ((sVal, none), (fVal, none))) := by
                simp [fBA, hid, StateT.run, PMF.map]
              erw [h1, h2]
              exact exists_coupling_pure R ⟨hvalH, hvalC, rfl, Or.inl ⟨rfl, rfl⟩⟩
            · have h1 : Machine.closeEval
                  (((piBA m τ Val dealer v₀ κ C).handle (.inl (i, .deal v))).run (val₁, some f)) =
                  PMF.pure (some vOut, (val₁, some f)) := by
                simp [piBA, hid, StateT.run, hf i hi]
              have h2 :
                  (((fBA m Val dealer v₀).onInput i (.deal v)).run (fVal, some vOut)).eval.map
                    (fun p ↦ (p.1, ((sVal, some f), p.2))) =
                  PMF.pure (some vOut, ((sVal, some f), (fVal, some vOut))) := by
                simp [fBA, hid, StateT.run, PMF.map]
              erw [h1, h2]
              exact exists_coupling_pure R ⟨hvalH, hvalC, rfl, Or.inr ⟨f, vOut, rfl, rfl, hf⟩⟩
        | poll =>
          rcases hmode with ⟨rfl, rfl⟩ | ⟨f, vOut, rfl, rfl, hf⟩
          · have h1 : Machine.closeEval
                (((piBA m τ Val dealer v₀ κ C).handle (.inl (i, .poll))).run (val₁, none)) =
                PMF.pure (none, (val₁, none)) := by
              simp [piBA, StateT.run]
            have h2 : (((fBA m Val dealer v₀).onInput i .poll).run (fVal, none)).eval.map
                (fun p ↦ (p.1, ((sVal, (none : Option (Fin m → Val))), p.2))) =
                PMF.pure (none, ((sVal, none), (fVal, none))) := by
              simp [fBA, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨hvalH, hvalC, rfl, Or.inl ⟨rfl, rfl⟩⟩
          · have h1 : Machine.closeEval
                (((piBA m τ Val dealer v₀ κ C).handle (.inl (i, .poll))).run (val₁, some f)) =
                PMF.pure (some vOut, (val₁, some f)) := by
              simp [piBA, StateT.run, hf i hi]
            have h2 : (((fBA m Val dealer v₀).onInput i .poll).run (fVal, some vOut)).eval.map
                (fun p ↦ (p.1, ((sVal, some f), p.2))) =
                PMF.pure (some vOut, ((sVal, some f), (fVal, some vOut))) := by
              simp [fBA, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨hvalH, hvalC, rfl, Or.inr ⟨f, vOut, rfl, rfl, hf⟩⟩
    · -- Corrupt party port `.inr (.inl (i, inp))`.
      erw [closeEval_execMachine_ideal_inr]
      by_cases hi : i ∈ C
      · cases inp with
        | deal v =>
          by_cases hid : i = dealer
          · subst hid
            have h1 : Machine.closeEval (((corruptRouter C (piBA m τ Val i v₀ κ C)).handle
                (.inr (.inl (i, .deal v)))).run (val₁, out₁)) =
                PMF.pure (.inl (out₁.map (· i)), (v, out₁)) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piBA, hi, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fBA m Val i v₀).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (BAIn Val) Val)
                    (((simBA m τ Val i v₀ κ C).handle (.inl (i, .deal v))).run (sVal, out₁)))
                  (fVal, fOut))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl (out₁.map (· i)), ((v, out₁), (fVal, fOut))) := by
              simp only [simBA, hi, ↓reduceIte, StateT.run, Machine.liftRightProgram_pure]
              erw [Machine.runFrom_pure]
              simp [PMF.map]; rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨fun h ↦ (h hi).elim, fun _ ↦ rfl, rfl, hmode⟩
          · have h1 : Machine.closeEval (((corruptRouter C (piBA m τ Val dealer v₀ κ C)).handle
                (.inr (.inl (i, .deal v)))).run (val₁, out₁)) =
                PMF.pure (.inl (out₁.map (· i)), (val₁, out₁)) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piBA, hi, hid, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fBA m Val dealer v₀).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (BAIn Val) Val)
                    (((simBA m τ Val dealer v₀ κ C).handle (.inl (i, .deal v))).run (sVal, out₁)))
                  (fVal, fOut))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl (out₁.map (· i)), ((sVal, out₁), (fVal, fOut))) := by
              simp only [simBA, hi, hid, ↓reduceIte, StateT.run, Machine.liftRightProgram_pure]
              erw [Machine.runFrom_pure]
              simp [PMF.map]; rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨hvalH, hvalC, rfl, hmode⟩
        | poll =>
          have h1 : Machine.closeEval (((corruptRouter C (piBA m τ Val dealer v₀ κ C)).handle
              (.inr (.inl (i, .poll)))).run (val₁, out₁)) =
              PMF.pure (.inl (out₁.map (· i)), (val₁, out₁)) := by
            erw [closeEval_corruptRouter_inr_inl]
            simp [piBA, hi, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fBA m Val dealer v₀).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec m (BAIn Val) Val)
                  (((simBA m τ Val dealer v₀ κ C).handle (.inl (i, .poll))).run (sVal, out₁)))
                (fVal, fOut))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inl (out₁.map (· i)), ((sVal, out₁), (fVal, fOut))) := by
            simp only [simBA, hi, ↓reduceIte, StateT.run, Machine.liftRightProgram_pure]
            erw [Machine.runFrom_pure]
            simp [PMF.map]; rfl
          rw [h1, h2]
          exact exists_coupling_pure R ⟨hvalH, hvalC, rfl, hmode⟩
      · have h1 : Machine.closeEval (((corruptRouter C (piBA m τ Val dealer v₀ κ C)).handle
            (.inr (.inl (i, inp)))).run (val₁, out₁)) =
            PMF.pure (.inl none, (val₁, out₁)) := by
          erw [closeEval_corruptRouter_inr_inl]
          simp [hi]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fBA m Val dealer v₀).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (BAIn Val) Val)
                (((simBA m τ Val dealer v₀ κ C).handle (.inl (i, inp))).run (sVal, out₁)))
              (fVal, fOut))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inl none, ((sVal, out₁), (fVal, fOut))) := by
          simp only [simBA, hi, ↓reduceIte, StateT.run, Machine.liftRightProgram_pure]
          erw [Machine.runFrom_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨hvalH, hvalC, rfl, hmode⟩
    · -- Network trigger `.inr (.inr q)`.
      erw [closeEval_execMachine_ideal_inr]
      rcases hmode with ⟨rfl, rfl⟩ | ⟨f, vOut, rfl, rfl, hf⟩
      · by_cases hd : dealer ∈ C
        · have hveq : val₁ = sVal := hvalC hd
          subst hveq
          let adv' := verifySigsDolevStrong dealer v₀ τ C val₁ q.adv
          let f : Fin m → Val :=
            fun i ↦ (dolevStrong (Fin m) Val dealer v₀ τ).decision C adv' val₁ (τ + 1) i
          let i₀ := Classical.choose hHonEx
          have hi₀ : i₀ ∉ C := Classical.choose_spec hHonEx
          have hunf := verifySigsDolevStrong_unforgeable dealer v₀ τ C val₁ q.adv
          have hag : ∀ i ∉ C, f i = f i₀ := fun i hi ↦
            hDS.agreement C hC adv' val₁ hunf i hi i₀ hi₀
          have h1 : Machine.closeEval (((corruptRouter C (piBA m τ Val dealer v₀ κ C)).handle
              (.inr (.inr q))).run (val₁, none)) =
              PMF.pure (.inr (some (f i₀)), (val₁, some f)) := by
            erw [closeEval_corruptRouter_inr_inr]
            simp [piBA, hHonEx, adv', f, i₀, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fBA m Val dealer v₀).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec m (BAIn Val) Val)
                  (((simBA m τ Val dealer v₀ κ C).handle (.inr q)).run (val₁, none)))
                (fVal, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inr (some (f i₀)), ((val₁, some f), (f i₀, some (f i₀)))) := by
            simp only [simBA, hd, hHonEx, ↓reduceIte, ↓reduceDIte, StateT.run,
              Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
              Machine.liftRightProgram_pure]
            erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
            simp only [hd, ↓reduceIte, fBA, StateT.run, ProbOracleComp.sample_pure, map_pure,
              Prod.map_apply, id_eq]
            erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind]
            erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
            simp only [StateT.run, ProbOracleComp.sample_pure, map_pure,
              Prod.map_apply, id_eq, Machine.runFrom_pure]
            erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
              Machine.closeEval_pure]
            simp only [PMF.map, PMF.pure_bind, Function.comp_apply, hHonEx, ↓reduceDIte,
              adv', f, i₀]
            rfl
          rw [h1, h2]
          exact exists_coupling_pure R
            ⟨fun h ↦ (h hd).elim, fun _ ↦ rfl, rfl, Or.inr ⟨f, f i₀, rfl, rfl, hag⟩⟩
        · have hveq : val₁ = fVal := hvalH hd
          subst hveq
          let adv' := verifySigsDolevStrong dealer v₀ τ C val₁ q.adv
          let f : Fin m → Val :=
            fun i ↦ (dolevStrong (Fin m) Val dealer v₀ τ).decision C adv' val₁ (τ + 1) i
          let i₀ := Classical.choose hHonEx
          have hi₀ : i₀ ∉ C := Classical.choose_spec hHonEx
          have hunf := verifySigsDolevStrong_unforgeable dealer v₀ τ C val₁ q.adv
          have hval_all : ∀ i ∉ C, f i = val₁ := fun i hi ↦
            hDS.validity C hC hd adv' val₁ hunf i hi
          have h1 : Machine.closeEval (((corruptRouter C (piBA m τ Val dealer v₀ κ C)).handle
              (.inr (.inr q))).run (val₁, none)) =
              PMF.pure (.inr (some (f i₀)), (val₁, some f)) := by
            erw [closeEval_corruptRouter_inr_inr]
            simp [piBA, hHonEx, adv', f, i₀, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fBA m Val dealer v₀).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec m (BAIn Val) Val)
                  (((simBA m τ Val dealer v₀ κ C).handle (.inr q)).run (sVal, none)))
                (val₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inr (some (f i₀)), ((sVal, some f), (val₁, some val₁))) := by
            simp only [simBA, hd, hHonEx, ↓reduceIte, ↓reduceDIte, StateT.run,
              Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
              Machine.liftRightProgram_pure]
            erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
            simp only [fBA, StateT.run, ProbOracleComp.sample_pure, map_pure,
              Prod.map_apply, id_eq, Machine.runFrom_pure]
            erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
              Machine.closeEval_pure]
            simp only [PMF.map, PMF.pure_bind, Function.comp_apply, adv', f, i₀]
            rfl
          rw [h1, h2]
          exact exists_coupling_pure R
            ⟨fun _ ↦ rfl, fun h ↦ (hd h).elim, rfl, Or.inr ⟨f, val₁, rfl, rfl, hval_all⟩⟩
      · have h1 : Machine.closeEval (((corruptRouter C (piBA m τ Val dealer v₀ κ C)).handle
            (.inr (.inr q))).run (val₁, some f)) =
            PMF.pure (.inr (some (f (Classical.choose hHonEx))), (val₁, some f)) := by
          erw [closeEval_corruptRouter_inr_inr]
          simp [piBA, hHonEx, StateT.run, PMF.map]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fBA m Val dealer v₀).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (BAIn Val) Val)
                (((simBA m τ Val dealer v₀ κ C).handle (.inr q)).run (sVal, some f)))
              (fVal, some vOut))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inr (some (f (Classical.choose hHonEx))),
              ((sVal, some f), (fVal, some vOut))) := by
          simp only [simBA, hHonEx, ↓reduceDIte, StateT.run, Machine.liftRightProgram_pure]
          erw [Machine.runFrom_pure]
          simp only [Machine.closeEval_pure, PMF.map, PMF.pure_bind, Function.comp_apply]
          rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨hvalH, hvalC, rfl, Or.inr ⟨f, vOut, rfl, rfl, hf⟩⟩

end BAUC

end SubProtocols

end Papers.arxiv_2606_19129
