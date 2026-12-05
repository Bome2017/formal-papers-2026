module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2606_18145.SquareGeometry

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Decoder (`alg:DP`, Definition 2, and Correctness)

This file formalizes Definition 2 (`main.tex:265-267`), Algorithm 1 (`alg:DP`, `main.tex:224-258`),
and its exact correctness proof (`dpTable_correct`, `dpSolve_correct`, `main.tex:284-293`).
The combinatorial cardinality bounds and asymptotic time/space complexity of Theorem `thm:DP` are
proved in `DPComplexity.lean`.

## Main definitions

* `IsValidSubproblemError`, `IsSubproblemSolution`: Definition 2 (`main.tex:265-267`).
* `rLightBoundaryConfigs`, `rLightLifts`: finite sets of `r`-light portal boundary configurations
  and their `r`-light lifts.
* `dpTable`, `dpSolve`: concrete bottom-up dynamic program implementing Algorithm 1 (`alg:DP`).

## Main results

* `dpTable_correct`, `dpSolve_correct`: Algorithm 1 returns a minimum-weight `r`-light error for
  `σ` iff one exists.
-/

public section

namespace Papers.arxiv_2606_18145

/-! ### 2. Definition 2 (Decoding Subproblem) and Algorithm 1 (`alg:DP`) -/

/-- **Definition 2 (valid candidate, `main.tex:265-267`)**: an error `e` is a valid candidate for
the decoding subproblem `(S, σ, f)` if `e` is `r`-light, supported in `squareInterior sh S`, and
satisfies `C.syndrome (e + f) (p, k) = σ (p, k)` on every plaquette `p ∈ squarePlaquettes sh S`. -/
@[expose] def IsValidSubproblemError (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) {i : ℕ} (S : Square P.toGridSpec i)
    (σ : Syndrome P.L p₀) (f e : PauliError P.L P.q) : Prop :=
  P.IsRLight sh e ∧
  errorSupport e ⊆ siteQubits P.q (squareInterior sh S) ∧
  ∀ p ∈ squarePlaquettes sh S, ∀ k : Fin p₀, C.syndrome (e + f) (p, k) = σ (p, k)

/-- **Definition 2 (optimal solution, `main.tex:265-267`)**: `e` solves the decoding subproblem
`(S, σ, f)` if it is a minimum-weight valid candidate. -/
@[expose] def IsSubproblemSolution (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) {i : ℕ} (S : Square P.toGridSpec i)
    (σ : Syndrome P.L p₀) (f e : PauliError P.L P.q) : Prop :=
  IsValidSubproblemError P C sh S σ f e ∧
  ∀ e' : PauliError P.L P.q, IsValidSubproblemError P C sh S σ f e' →
    errorWeight e ≤ errorWeight e'

/-- Set of `r`-light boundary errors `f` supported on `P.squarePortals sh S`. -/
@[expose] noncomputable def rLightBoundaryConfigs (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (S : Square P.toGridSpec i) : Finset (PauliError P.L P.q) := by
  classical
  exact Finset.univ.filter fun f : PauliError P.L P.q ↦
    P.IsRLight sh f ∧ errorSupport f ⊆ P.squarePortals sh S

/-- Membership characterization for `rLightBoundaryConfigs`. -/
theorem mem_rLightBoundaryConfigs (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (S : Square P.toGridSpec i) {f : PauliError P.L P.q} :
    f ∈ rLightBoundaryConfigs P sh S ↔
      P.IsRLight sh f ∧ errorSupport f ⊆ P.squarePortals sh S := by
  classical
  simp [rLightBoundaryConfigs]

/-- Set of `r`-light lifts `f⁺` of `f` to `subPortals P sh S` agreeing with `f` on `∂S`. -/
@[expose] noncomputable def rLightLifts (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (S : Square P.toGridSpec i) (f : PauliError P.L P.q) :
    Finset (PauliError P.L P.q) := by
  classical
  exact Finset.univ.filter fun fPlus : PauliError P.L P.q ↦
    P.IsRLight sh fPlus ∧
    errorSupport fPlus ⊆ subPortals P sh S ∧
    restrictError (siteQubits P.q (squareBoundary sh S)) fPlus = f

/-- Membership characterization for `rLightLifts`. -/
theorem mem_rLightLifts (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (S : Square P.toGridSpec i) (f : PauliError P.L P.q) {fPlus : PauliError P.L P.q} :
    fPlus ∈ rLightLifts P sh S f ↔
      P.IsRLight sh fPlus ∧
      errorSupport fPlus ⊆ subPortals P sh S ∧
      restrictError (siteQubits P.q (squareBoundary sh S)) fPlus = f := by
  classical
  simp [rLightLifts]

/-- Helper picking a minimum-weight error from a finite candidate set (or `none` if empty). -/
noncomputable def pickMinWeight {L q : ℕ} [NeZero L]
    (cands : Finset (PauliError L q)) : Option (PauliError L q) := by
  classical
  exact if h : cands.Nonempty then
    some (Finset.exists_min_image cands errorWeight h).choose
  else none

private theorem pickMinWeight_eq_none_iff {L q : ℕ} [NeZero L]
    (cands : Finset (PauliError L q)) :
    pickMinWeight cands = none ↔ cands = ∅ := by
  classical
  unfold pickMinWeight
  split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem pickMinWeight_spec {L q : ℕ} [NeZero L]
    {cands : Finset (PauliError L q)} {e : PauliError L q}
    (he : pickMinWeight cands = some e) :
    e ∈ cands ∧ ∀ e' ∈ cands, errorWeight e ≤ errorWeight e' := by
  classical
  unfold pickMinWeight at he
  split_ifs at he with h
  have hEq : (Finset.exists_min_image cands errorWeight h).choose = e := Option.some.inj he
  rw [← hEq]
  exact (Finset.exists_min_image cands errorWeight h).choose_spec

/-- Base-case solver (lines 1–5 of `alg:DP`): exhaustive search over all valid `r`-light errors
in the interior of a level-`i₀` square `S`. -/
noncomputable def baseCaseSolve (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) (S : Square P.toGridSpec P.i₀)
    (σ : Syndrome P.L p₀) (f : PauliError P.L P.q) : Option (PauliError P.L P.q) := by
  classical
  exact pickMinWeight (Finset.univ.filter fun e ↦ IsValidSubproblemError P C sh S σ f e)

/-- Recursive DP table implementing Algorithm 1 (`alg:DP`, `main.tex:224-258`) from level `i₀`
(`k = 0`) up to level `0` (`k = i₀`). -/
noncomputable def dpTable (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) (σ : Syndrome P.L p₀) :
    (k : ℕ) → k ≤ P.i₀ → Square P.toGridSpec (P.i₀ - k) → PauliError P.L P.q →
      Option (PauliError P.L P.q)
  | 0, _, S, f => baseCaseSolve P C sh S σ f
  | k + 1, hk, S, f => by
    classical
    let prev : Square P.toGridSpec (P.i₀ - k) → PauliError P.L P.q →
        Option (PauliError P.L P.q) := dpTable P C sh σ k (by omega)
    have hsucc : P.i₀ - (k + 1) + 1 = P.i₀ - k := by omega
    let subS : Fin 4 → Square P.toGridSpec (P.i₀ - k) := fun j ↦
      hsucc ▸ subsquares S j
    let lifts := rLightLifts P sh S f
    let liftValid : PauliError P.L P.q → Prop := fun fPlus ↦
      ∀ j : Fin 4,
        (prev (subS j)
          (restrictError (P.squarePortals sh (subS j)) fPlus)).isSome
    let assemble : PauliError P.L P.q → PauliError P.L P.q := fun fPlus ↦
      restrictError (subPortals P sh S \ siteQubits P.q (squareBoundary sh S)) fPlus +
      ∑ j : Fin 4,
        (prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus)).getD 0
    exact pickMinWeight ((lifts.filter liftValid).image assemble)

/-- **Algorithm 1 (`alg:DP`, `main.tex:255-256`)**: returns `e_{S_0, 0}` for the level-`0` square
`S_0` (the entire torus). -/
noncomputable def dpSolve (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) (σ : Syndrome P.L p₀) : Option (PauliError P.L P.q) :=
  let S0 : Square P.toGridSpec (P.i₀ - P.i₀) :=
    ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  dpTable P C sh σ P.i₀ le_rfl S0 0

/-- **Correctness of every table entry of Algorithm 1 (`main.tex:290-293`)**:
for every `k ≤ i₀`, level-`(i₀ - k)` square `S`, and `r`-light boundary error `f ∈
rLightBoundaryConfigs P sh S`, `dpTable` returns `some e` iff a valid solution exists, and when it
returns `some e`, `e` satisfies `IsSubproblemSolution`. -/
theorem dpTable_correct (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) (σ : Syndrome P.L p₀) :
    ∀ (k : ℕ) (hk : k ≤ P.i₀) (S : Square P.toGridSpec (P.i₀ - k))
      (f : PauliError P.L P.q), f ∈ rLightBoundaryConfigs P sh S →
      (∀ e, dpTable P C sh σ k hk S f = some e → IsSubproblemSolution P C sh S σ f e) ∧
      (dpTable P C sh σ k hk S f = none →
        ∀ e, ¬ IsValidSubproblemError P C sh S σ f e) := by
  intro k
  induction k with
  | zero =>
    intro hk S f _
    classical
    unfold dpTable baseCaseSolve
    constructor
    · intro e he
      obtain ⟨hmem, hmin⟩ := pickMinWeight_spec he
      exact ⟨(Finset.mem_filter.mp hmem).2, fun e' he' ↦
        hmin e' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩)⟩
    · intro hnone e he
      have hemp := (pickMinWeight_eq_none_iff _).mp hnone
      have hmem : e ∈ Finset.univ.filter (fun e ↦ IsValidSubproblemError P C sh S σ f e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty e hmem
  | succ k ih =>
    intro hk S f hfMem
    classical
    have hi_lt : P.i₀ - (k + 1) < P.i₀ := by omega
    have hsucc : P.i₀ - (k + 1) + 1 = P.i₀ - k := by omega
    have hfSpec : P.IsRLight sh f ∧ errorSupport f ⊆ P.squarePortals sh S := by
      simpa [rLightBoundaryConfigs] using hfMem
    -- Generalize `i = P.i₀ - (k + 1)` cleanly via equality to avoid dependent `▸` pain!
    have hsub_correct : ∀ (j : Fin 4) (fPlus : PauliError P.L P.q),
        fPlus ∈ rLightLifts P sh S f →
        let S' : Square P.toGridSpec (P.i₀ - k) := hsucc ▸ subsquares S j
        let fj := restrictError (P.squarePortals sh S') fPlus
        (∀ e, dpTable P C sh σ k (by omega) S' fj = some e →
          IsSubproblemSolution P C sh S' σ fj e) ∧
        (dpTable P C sh σ k (by omega) S' fj = none →
          ∀ e, ¬ IsValidSubproblemError P C sh S' σ fj e) := by
      intro j fPlus hfP
      refine ih (by omega) (hsucc ▸ subsquares S j) _ ?_
      simp only [rLightBoundaryConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfPL : P.IsRLight sh fPlus := by simpa [rLightLifts] using (Finset.mem_filter.mp hfP).2.1
      exact ⟨P.isRLight_restrict sh hfPL _, errorSupport_restrictError_subset _ _⟩
    -- Unfold `dpTable` at `k + 1`
    let prev := dpTable P C sh σ k (by omega)
    let subS : Fin 4 → Square P.toGridSpec (P.i₀ - k) := fun j ↦ hsucc ▸ subsquares S j
    let lifts := rLightLifts P sh S f
    let liftValid : PauliError P.L P.q → Prop := fun fPlus ↦
      ∀ j : Fin 4, (prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus)).isSome
    let assemble : PauliError P.L P.q → PauliError P.L P.q := fun fPlus ↦
      restrictError (subPortals P sh S \ siteQubits P.q (squareBoundary sh S)) fPlus +
      ∑ j : Fin 4, (prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus)).getD 0
    -- Helper: transporting `subS j` back to `subsquares S j` cleanly!
    have hcast_eq : ∀ {α : Type} (F : ∀ m, Square P.toGridSpec m → α) (j : Fin 4),
        F (P.i₀ - k) (subS j) = F (P.i₀ - (k + 1) + 1) (subsquares S j) := by
      intro α F j
      dsimp only [subS]
      have hgen : ∀ (a b : ℕ) (h : a = b) (x : Square P.toGridSpec a),
          F b (h ▸ x) = F a x := by rintro a _ rfl x; rfl
      exact hgen _ _ hsucc (subsquares S j)
    -- (1) Every assembled candidate from `fPlus ∈ lifts.filter liftValid` is valid for `(S, σ, f)`!
    have hassemble_valid : ∀ fPlus ∈ lifts.filter liftValid,
        IsValidSubproblemError P C sh S σ f (assemble fPlus) := by
      intro fPlus hfP
      obtain ⟨hfPLift, hfPVal⟩ := Finset.mem_filter.mp hfP
      have hfPSpec : P.IsRLight sh fPlus ∧ errorSupport fPlus ⊆ subPortals P sh S ∧
          restrictError (siteQubits P.q (squareBoundary sh S)) fPlus = f := by
        simpa [lifts, rLightLifts] using hfPLift
      let ej : Fin 4 → PauliError P.L P.q := fun j ↦
        (prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus)).getD 0
      have hej_sol : ∀ j : Fin 4,
          IsSubproblemSolution P C sh (subS j) σ
            (restrictError (P.squarePortals sh (subS j)) fPlus) (ej j) := by
        intro j
        rcases hsome : prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus) with
          _ | eVal
        · have hv := hfPVal j; rw [hsome] at hv; simp at hv
        · have heq : ej j = eVal := by simp [ej, hsome]
          rw [heq]
          exact (hsub_correct j fPlus hfPLift).1 eVal hsome
      have hej_supp : ∀ j : Fin 4,
          errorSupport (ej j) ⊆ siteQubits P.q (squareInterior sh (subsquares S j)) := by
        intro j
        have h1 := (hej_sol j).1.2.1
        rwa [hcast_eq (fun m X ↦ siteQubits P.q (squareInterior sh X)) j] at h1
      have hprops := squareInterior_subsquares_props sh hi_lt S
      have hplus_eq : assemble fPlus + f = fPlus + ∑ j : Fin 4, ej j := by
        have hf_decomp :
            restrictError (subPortals P sh S \ siteQubits P.q (squareBoundary sh S)) fPlus + f =
              fPlus := by
          rw [← hfPSpec.2.2]
          funext q
          simp only [Pi.add_apply]
          by_cases hB : q ∈ siteQubits P.q (squareBoundary sh S)
          · have hnot : q ∉ subPortals P sh S \ siteQubits P.q (squareBoundary sh S) :=
              fun h ↦ (Finset.mem_sdiff.mp h).2 hB
            rw [restrictError_apply_of_notMem hnot, restrictError_apply_of_mem hB, zero_add]
          · by_cases hS : q ∈ subPortals P sh S
            · have hmem : q ∈ subPortals P sh S \ siteQubits P.q (squareBoundary sh S) :=
                Finset.mem_sdiff.mpr ⟨hS, hB⟩
              rw [restrictError_apply_of_mem hmem, restrictError_apply_of_notMem hB, add_zero]
            · have hnot : q ∉ subPortals P sh S \ siteQubits P.q (squareBoundary sh S) :=
                fun h ↦ hS (Finset.mem_sdiff.mp h).1
              have hf0 : fPlus q = 0 := by
                by_contra hne; exact hS (hfPSpec.2.1 ((mem_errorSupport).mpr hne))
              rw [restrictError_apply_of_notMem hnot, restrictError_apply_of_notMem hB, hf0,
                add_zero]
        calc assemble fPlus + f
            = (restrictError (subPortals P sh S \ siteQubits P.q (squareBoundary sh S)) fPlus +
                f) + ∑ j : Fin 4, ej j := by
              simp only [assemble]; abel
          _ = fPlus + ∑ j : Fin 4, ej j := by rw [hf_decomp]
      have hglueL : P.IsRLight sh (fPlus + ∑ j : Fin 4, ej j) :=
        isRLight_gluing P sh hi_lt S hfPSpec.1 hfPSpec.2.1 (fun j ↦ (hej_sol j).1.1) hej_supp
      have hass_sub_int : errorSupport (assemble fPlus) ⊆ siteQubits P.q (squareInterior sh S) := by
        refine (errorSupport_add_subset _ _).trans (Finset.union_subset ?_ ?_)
        · rw [errorSupport_restrictError]
          refine Finset.inter_subset_right.trans fun ⟨v, b⟩ hv ↦ ?_
          rw [Finset.mem_sdiff, mem_siteQubits] at hv
          rw [mem_siteQubits]
          by_cases hi0 : P.i₀ - (k + 1) = 0
          · have hI : squareInterior sh S = Finset.univ := by
              have : ∀ (S : Square P.toGridSpec (P.i₀ - (k + 1))),
                  squareInterior sh S = Finset.univ := by
                rw [hi0]; exact squareInterior_zero sh
              exact this S
            rw [hI]
            exact Finset.mem_univ _
          · -- Any vertex of `subPortals P sh S \ squareBoundary sh S` is strictly inside `S`!
            rw [mem_subPortals] at hv
            obtain ⟨⟨j, hj⟩, hnotB⟩ := hv
            have hvB := P.squarePortalSites_subset_boundary sh (subsquares S j)
              ((mem_siteQubits (q := P.q)).mp hj)
            obtain ⟨_, side, hvSide⟩ := (mem_squareBoundary sh (subsquares S j)).mp hvB
            obtain ⟨t, ht, rfl⟩ := (mem_segSites sh _).mp hvSide
            -- Every point of `subsquares S j` has offset `(dx, dy)` in `[0, sideLen i]^2` from `S`,
            -- and since `v ∉ squareBoundary sh S`, `0 < dx, dy < sideLen i`!
            have hv_box : ∃ dx ≤ P.sideLen (P.i₀ - (k + 1)), ∃ dy ≤ P.sideLen (P.i₀ - (k + 1)),
                segPoint sh (squareSides (subsquares S j) side) t =
                  ((squareOrigin sh S).1 + (dx : ZMod P.L),
                   (squareOrigin sh S).2 + (dy : ZMod P.L)) := by
              have hs2 := P.sideLen_eq_two_mul_succ hi_lt
              have hmod_sub : ∀ (u : Fin (2 ^ (P.i₀ - (k + 1) + 1))),
                  (((u.val + 1) % 2 ^ (P.i₀ - (k + 1) + 1) *
                      P.sideLen (P.i₀ - (k + 1) + 1) : ℕ) : ZMod P.L) =
                  ((u.val * P.sideLen (P.i₀ - (k + 1) + 1) +
                      P.sideLen (P.i₀ - (k + 1) + 1) : ℕ) : ZMod P.L) := by
                intro u
                have hmulL := P.two_pow_mul_sideLen hi_lt
                by_cases hlast : u.val + 1 = 2 ^ (P.i₀ - (k + 1) + 1)
                · rw [hlast, Nat.mod_self, zero_mul, Nat.cast_zero]
                  have : u.val * P.sideLen (P.i₀ - (k + 1) + 1) +
                      P.sideLen (P.i₀ - (k + 1) + 1) = P.L := by
                    calc u.val * P.sideLen (P.i₀ - (k + 1) + 1) +
                          P.sideLen (P.i₀ - (k + 1) + 1)
                        = (u.val + 1) * P.sideLen (P.i₀ - (k + 1) + 1) := by ring
                      _ = 2 ^ (P.i₀ - (k + 1) + 1) * P.sideLen (P.i₀ - (k + 1) + 1) := by rw [hlast]
                      _ = P.L := hmulL
                  rw [this, ZMod.natCast_self]
                · rw [Nat.mod_eq_of_lt (by have := u.isLt; omega)]
                  have : (u.val + 1) * P.sideLen (P.i₀ - (k + 1) + 1) =
                      u.val * P.sideLen (P.i₀ - (k + 1) + 1) +
                        P.sideLen (P.i₀ - (k + 1) + 1) := by ring
                  rw [this]
              have horig := squareOrigin_subsquares sh hi_lt S j
              have hpt_rel : ∃ dx ≤ P.sideLen (P.i₀ - (k + 1) + 1),
                  ∃ dy ≤ P.sideLen (P.i₀ - (k + 1) + 1),
                  segPoint sh (squareSides (subsquares S j) side) t =
                    ((squareOrigin sh (subsquares S j)).1 + (dx : ZMod P.L),
                     (squareOrigin sh (subsquares S j)).2 + (dy : ZMod P.L)) := by
                fin_cases side
                · refine ⟨t, ht, 0, Nat.zero_le _, ?_⟩
                  simp only [Fin.reduceFinMk, squareSides_zero, segPoint_horiz, squareOrigin_fst,
                    squareOrigin_snd, Nat.cast_zero, add_zero]
                  congr 1; push_cast; ring
                · refine ⟨t, ht, P.sideLen (P.i₀ - (k + 1) + 1), le_rfl, ?_⟩
                  simp only [Fin.reduceFinMk, squareSides_one, segPoint_horiz, squareOrigin_fst,
                    squareOrigin_snd]
                  refine Prod.ext (by push_cast; ring) ?_
                  dsimp only
                  rw [Nat.cast_add, hmod_sub (subsquares S j).uy]; push_cast; ring
                · refine ⟨0, Nat.zero_le _, t, ht, ?_⟩
                  simp only [Fin.reduceFinMk, squareSides_two, segPoint_vert, squareOrigin_fst,
                    squareOrigin_snd, Nat.cast_zero, add_zero]
                  congr 1; push_cast; ring
                · refine ⟨P.sideLen (P.i₀ - (k + 1) + 1), le_rfl, t, ht, ?_⟩
                  simp only [Fin.reduceFinMk, squareSides_three, segPoint_vert, squareOrigin_fst,
                    squareOrigin_snd]
                  refine Prod.ext ?_ (by push_cast; ring)
                  dsimp only
                  rw [Nat.cast_add, hmod_sub (subsquares S j).ux]; push_cast; ring
              obtain ⟨dx, hdx, dy, hdy, heq⟩ := hpt_rel
              rw [heq, horig]
              fin_cases j
              · exact ⟨dx, by omega, dy, by omega, by simp⟩
              · refine ⟨P.sideLen (P.i₀ - (k + 1) + 1) + dx, by omega, dy, by omega, ?_⟩
                simp [Nat.cast_add, add_assoc]
              · refine ⟨dx, by omega, P.sideLen (P.i₀ - (k + 1) + 1) + dy, by omega, ?_⟩
                simp [Nat.cast_add, add_assoc]
              · refine ⟨P.sideLen (P.i₀ - (k + 1) + 1) + dx, by omega,
                  P.sideLen (P.i₀ - (k + 1) + 1) + dy, by omega, ?_⟩
                simp [Nat.cast_add, add_assoc]
            obtain ⟨dx, hdx, dy, hdy, hvEq⟩ := hv_box
            have hstrict : 0 < dx ∧ dx < P.sideLen (P.i₀ - (k + 1)) ∧
                0 < dy ∧ dy < P.sideLen (P.i₀ - (k + 1)) := by
              by_contra h
              apply hnotB
              rw [mem_squareBoundary]
              refine ⟨hi0, ?_⟩
              have hmodS : ∀ (u : Fin (2 ^ (P.i₀ - (k + 1)))),
                  (((u.val + 1) % 2 ^ (P.i₀ - (k + 1)) * P.sideLen (P.i₀ - (k + 1)) : ℕ) :
                      ZMod P.L) =
                  ((u.val * P.sideLen (P.i₀ - (k + 1)) + P.sideLen (P.i₀ - (k + 1)) : ℕ) :
                      ZMod P.L) := by
                intro u
                have hmulL := P.two_pow_mul_sideLen (Nat.le_of_lt hi_lt)
                by_cases hlast : u.val + 1 = 2 ^ (P.i₀ - (k + 1))
                · rw [hlast, Nat.mod_self, zero_mul, Nat.cast_zero]
                  have : u.val * P.sideLen (P.i₀ - (k + 1)) + P.sideLen (P.i₀ - (k + 1)) = P.L := by
                    calc u.val * P.sideLen (P.i₀ - (k + 1)) + P.sideLen (P.i₀ - (k + 1))
                        = (u.val + 1) * P.sideLen (P.i₀ - (k + 1)) := by ring
                      _ = 2 ^ (P.i₀ - (k + 1)) * P.sideLen (P.i₀ - (k + 1)) := by rw [hlast]
                      _ = P.L := hmulL
                  rw [this, ZMod.natCast_self]
                · rw [Nat.mod_eq_of_lt (by have := u.isLt; omega)]
                  have : (u.val + 1) * P.sideLen (P.i₀ - (k + 1)) =
                      u.val * P.sideLen (P.i₀ - (k + 1)) + P.sideLen (P.i₀ - (k + 1)) := by ring
                  rw [this]
              have hbd : dx = 0 ∨ dx = P.sideLen (P.i₀ - (k + 1)) ∨
                  dy = 0 ∨ dy = P.sideLen (P.i₀ - (k + 1)) := by omega
              rcases hbd with rfl | rfl | rfl | rfl
              · refine ⟨2, (mem_segSites sh (squareSides S 2)).mpr ⟨dy, hdy, ?_⟩⟩
                rw [hvEq]; simp only [squareSides_two, segPoint_vert, squareOrigin_fst,
                  squareOrigin_snd, Nat.cast_zero, add_zero]
                congr 1; push_cast; ring
              · refine ⟨3, (mem_segSites sh (squareSides S 3)).mpr ⟨dy, hdy, ?_⟩⟩
                rw [hvEq]; simp only [squareSides_three, segPoint_vert, squareOrigin_fst,
                  squareOrigin_snd]
                refine Prod.ext ?_ (by push_cast; ring)
                dsimp only
                rw [Nat.cast_add, hmodS S.ux]; push_cast; ring
              · refine ⟨0, (mem_segSites sh (squareSides S 0)).mpr ⟨dx, hdx, ?_⟩⟩
                rw [hvEq]; simp only [squareSides_zero, segPoint_horiz, squareOrigin_fst,
                  squareOrigin_snd, Nat.cast_zero, add_zero]
                congr 1; push_cast; ring
              · refine ⟨1, (mem_segSites sh (squareSides S 1)).mpr ⟨dx, hdx, ?_⟩⟩
                rw [hvEq]; simp only [squareSides_one, segPoint_horiz, squareOrigin_fst,
                  squareOrigin_snd]
                refine Prod.ext (by push_cast; ring) ?_
                dsimp only
                rw [Nat.cast_add, hmodS S.uy]; push_cast; ring
            exact (mem_squareInterior_of_ne_zero sh hi0 S).mpr
              ⟨dx, hstrict.1, hstrict.2.1, dy, hstrict.2.2.1, hstrict.2.2.2, hvEq⟩
        · refine (errorSupport_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun j _ ↦ ?_)
          exact (hej_supp j).trans fun ⟨v, b⟩ hv ↦
            (mem_siteQubits (q := P.q)).mpr (hprops.1 j ((mem_siteQubits (q := P.q)).mp hv))
      refine ⟨?_, hass_sub_int, ?_⟩
      · -- `assemble fPlus` equals the restriction of `assemble fPlus + f` to `squareInterior sh S`
        have heq_res : assemble fPlus =
            restrictError (siteQubits P.q (squareInterior sh S)) (assemble fPlus + f) := by
          have hf_disj : Disjoint (siteQubits P.q (squareInterior sh S))
              (siteQubits P.q (squareBoundary sh S)) := by
            by_cases hi0 : P.i₀ - (k + 1) = 0
            · rw [Finset.disjoint_left]
              intro ⟨v, b⟩ _ hB
              exact ((mem_squareBoundary sh S).mp ((mem_siteQubits (q := P.q)).mp hB)).1 hi0
            · rw [Finset.disjoint_left]
              intro ⟨v, b⟩ hI hB
              obtain ⟨dx, h1, h2, dy, h3, h4, hvEq⟩ :=
                (mem_squareInterior_of_ne_zero sh hi0 S).mp ((mem_siteQubits (q := P.q)).mp hI)
              obtain ⟨_, side, hvSide⟩ :=
                (mem_squareBoundary sh S).mp ((mem_siteQubits (q := P.q)).mp hB)
              obtain ⟨t, _, hpt⟩ := (mem_segSites sh _).mp hvSide
              have hdvd_L : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣ (P.L : ℤ) :=
                Int.ofNat_dvd.mpr (P.sideLen_dvd_L (Nat.le_of_lt hi_lt))
              have hobs : ∀ (orig u₁ u₂ d : ℕ), 0 < d → d < P.sideLen (P.i₀ - (k + 1)) →
                  (((orig + u₁ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ZMod P.L) + (d : ZMod P.L) =
                    ((orig + u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ZMod P.L)) → False := by
                intro orig u₁ u₂ d hd1 hd2 h
                have hZ : (P.L : ℤ) ∣ (((orig + u₁ * P.sideLen (P.i₀ - (k + 1)) + d : ℕ) : ℤ) -
                    ((orig + u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ)) := by
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                  push_cast at h ⊢; exact sub_eq_zero.mpr h
                have h1' : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣
                    ((u₁ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) + (d : ℤ) -
                      ((u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) := by
                  convert hdvd_L.trans hZ using 1; push_cast; ring
                have h2' : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣
                    ((u₁ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) -
                      ((u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) := by
                  push_cast; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
                have hdvd : P.sideLen (P.i₀ - (k + 1)) ∣ d :=
                  Int.ofNat_dvd.mp (by simpa using dvd_sub h1' h2')
                have := Nat.le_of_dvd hd1 hdvd; omega
              have heq := hpt.trans hvEq
              fin_cases side
              · have hy := congrArg Prod.snd heq
                simp only [Fin.reduceFinMk, squareSides_zero, segPoint_horiz, squareOrigin_snd]
                  at hy
                exact hobs sh.yOriginNat S.uy.val S.uy.val dy h3 h4 hy.symm
              · have hy := congrArg Prod.snd heq
                simp only [Fin.reduceFinMk, squareSides_one, segPoint_horiz, squareOrigin_snd]
                  at hy
                exact hobs sh.yOriginNat S.uy.val _ dy h3 h4 hy.symm
              · have hx := congrArg Prod.fst heq
                simp only [Fin.reduceFinMk, squareSides_two, segPoint_vert, squareOrigin_fst]
                  at hx
                exact hobs sh.xOriginNat S.ux.val S.ux.val dx h1 h2 hx.symm
              · have hx := congrArg Prod.fst heq
                simp only [Fin.reduceFinMk, squareSides_three, segPoint_vert, squareOrigin_fst]
                  at hx
                exact hobs sh.xOriginNat S.ux.val _ dx h1 h2 hx.symm
          funext q
          by_cases hqI : q ∈ siteQubits P.q (squareInterior sh S)
          · have hqf0 : f q = 0 := by
              by_contra hne
              have hqB : q ∈ siteQubits P.q (squareBoundary sh S) :=
                (mem_siteQubits (q := P.q)).mpr
                  (P.squarePortalSites_subset_boundary sh S
                    ((mem_siteQubits (q := P.q)).mp (hfSpec.2 ((mem_errorSupport).mpr hne))))
              exact Finset.disjoint_left.mp hf_disj hqI hqB
            rw [restrictError_apply_of_mem hqI, Pi.add_apply, hqf0, add_zero]
          · have ha0 : assemble fPlus q = 0 := by
              by_contra hne; exact hqI (hass_sub_int ((mem_errorSupport).mpr hne))
            rw [restrictError_apply_of_notMem hqI, ha0]
        rw [heq_res, hplus_eq]
        exact P.isRLight_restrict sh hglueL _
      · -- Syndrome on every `p ∈ squarePlaquettes sh S`:
        intro p hp m
        rw [(squarePlaquettes_partition sh hi_lt S).1, Finset.mem_biUnion] at hp
        obtain ⟨j₀, _, hpj₀⟩ := hp
        rw [hplus_eq]
        have hloc : ∀ v ∈ plaquetteVertices p, ∀ b : Fin P.q,
            (fPlus + ∑ j : Fin 4, ej j) (v, b) =
            (ej j₀ + restrictError (P.squarePortals sh (subS j₀)) fPlus) (v, b) := by
          intro v hv b
          have hv_sub :=
            plaquetteVertices_subset_interior_union_boundary sh hi_lt (subsquares S j₀) hpj₀ hv
          have hsum_j0 : (∑ j : Fin 4, ej j (v, b)) = ej j₀ (v, b) := by
            refine Finset.sum_eq_single j₀ (fun j _ hne ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
            by_contra hne0
            have hvj := (mem_siteQubits (q := P.q)).mp (hej_supp j ((mem_errorSupport).mpr hne0))
            rcases Finset.mem_union.mp hv_sub with hInt | hBd
            · exact Finset.disjoint_left.mp (hprops.2.1 j₀ j hne.symm) hInt hvj
            · exact Finset.disjoint_left.mp (hprops.2.2.1 j) hvj
                (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, hBd⟩)
          have hf_eq : fPlus (v, b) =
              restrictError (P.squarePortals sh (subS j₀)) fPlus (v, b) := by
            rw [hcast_eq (fun m X ↦ P.squarePortals sh X) j₀]
            by_cases hmem : (v, b) ∈ P.squarePortals sh (subsquares S j₀)
            · rw [restrictError_apply_of_mem hmem]
            · rw [restrictError_apply_of_notMem hmem]
              by_contra hne
              have hvSP := hfPSpec.2.1 ((mem_errorSupport).mpr hne)
              rcases Finset.mem_union.mp hv_sub with hInt | hBd
              · have hvSubB : v ∈ subBoundary sh S := by
                  obtain ⟨j', hj'⟩ := (mem_subPortals P sh S).mp hvSP
                  exact Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _,
                    P.squarePortalSites_subset_boundary sh (subsquares S j')
                      ((mem_siteQubits (q := P.q)).mp hj')⟩
                exact Finset.disjoint_left.mp (hprops.2.2.1 j₀) hInt hvSubB
              · exact hmem (subPortals_inter_subsquare_boundary P sh hi_lt S j₀
                  (Finset.mem_inter.mpr ⟨hvSP, (mem_siteQubits (q := P.q)).mpr hBd⟩))
          simp only [Pi.add_apply, Finset.sum_apply, hsum_j0, hf_eq]
          ring
        rw [C.syndrome_eq_of_eq_on_plaquette hloc m]
        have hpj₀' : p ∈ squarePlaquettes sh (subS j₀) := by
          rwa [hcast_eq (fun m X ↦ squarePlaquettes sh X) j₀]
        exact (hej_sol j₀).1.2.2 p hpj₀' m
    -- (2) Conversely, every valid candidate `e'` for `(S, σ, f)` produces a lift in
    -- liftValid` whose assembled solution has `errorWeight (assemble fPlus) ≤ errorWeight e'`!
    have hexists_lift : ∀ e' : PauliError P.L P.q, IsValidSubproblemError P C sh S σ f e' →
        ∃ fPlus ∈ lifts.filter liftValid, errorWeight (assemble fPlus) ≤ errorWeight e' := by
      intro e' he'
      have hprops := squareInterior_subsquares_props sh hi_lt S
      let fPlus := restrictError (subPortals P sh S) (e' + f)
      have he'f_light : P.IsRLight sh (e' + f) := by
        -- `e'` is on `squareInterior sh S` and `f` is on `squarePortals sh S ⊆ squareBoundary sh S`
        rw [isRLight_iff_interior]
        intro l hl1 hl2 T
        -- Wait: any segment `T` of level `l` has `segInterior sh T` either disjoint from
        -- `squareInterior sh S` (so `e'` vanishes on `T^\circ`) or disjoint from `∂S`
        -- (so `f` vanishes on `T^\circ`)!
        by_cases hhit : ∃ v ∈ segInterior sh T, v ∈ squareInterior sh S
        · obtain ⟨v₀, hv0T, hv0Int⟩ := hhit
          have hdisjF : ∀ v ∈ segInterior sh T, v ∉ squareBoundary sh S := by
            intro v hvT hvB
            by_cases hi0 : P.i₀ - (k + 1) = 0
            · rw [mem_squareBoundary] at hvB; exact hvB.1 hi0
            · -- `T` intersects `squareInterior sh S` at `v₀`, so `l > i` and `segInterior sh T ⊆
              -- squareInterior sh S`, which is disjoint from `squareBoundary sh S`!
              obtain ⟨dx0, h1, h2, dy0, h3, h4, hv0Eq⟩ :=
                (mem_squareInterior_of_ne_zero sh hi0 S).mp hv0Int
              have hl_gt : P.i₀ - (k + 1) < l := by
                by_contra hle; push Not at hle
                obtain ⟨r, hr⟩ := P.sideLen_dvd_sideLen hle (Nat.le_of_lt hi_lt)
                obtain ⟨t0, _, _, hv0Pt⟩ := (mem_segInterior sh T).mp hv0T
                have heq := hv0Pt.trans hv0Eq
                have hdvdL : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣ (P.L : ℤ) :=
                  Int.ofNat_dvd.mpr (P.sideLen_dvd_L (Nat.le_of_lt hi_lt))
                have hobs : ∀ (orig u₁ u₂ d : ℕ), 0 < d → d < P.sideLen (P.i₀ - (k + 1)) →
                    (((orig + u₁ * P.sideLen l : ℕ) : ZMod P.L) =
                      ((orig + u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ZMod P.L) + (d : ZMod P.L)) →
                    False := by
                  intro orig u₁ u₂ d hd1 hd2 h
                  have hZ : (P.L : ℤ) ∣ (((orig + u₁ * P.sideLen l : ℕ) : ℤ) -
                      ((orig + u₂ * P.sideLen (P.i₀ - (k + 1)) + d : ℕ) : ℤ)) := by
                    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                    push_cast at h ⊢; exact sub_eq_zero.mpr h
                  have ha : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣ ((u₁ * P.sideLen l : ℕ) : ℤ) -
                      ((u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) - (d : ℤ) := by
                    convert hdvdL.trans hZ using 1; push_cast; ring
                  have hb : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣ ((u₁ * P.sideLen l : ℕ) : ℤ) -
                      ((u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) := by
                    rw [hr]; push_cast
                    exact dvd_sub ⟨(u₁ : ℤ) * (r : ℤ), by ring⟩ ⟨(u₂ : ℤ), by ring⟩
                  have hdvd : P.sideLen (P.i₀ - (k + 1)) ∣ d :=
                    Int.ofNat_dvd.mp (by simpa using dvd_sub hb ha)
                  have := Nat.le_of_dvd hd1 hdvd; omega
                cases ho : T.orient
                · have hy := congrArg Prod.snd heq
                  rw [segPoint_of_horiz sh ho, squareOrigin_snd] at hy
                  exact hobs sh.yOriginNat T.linePos.val S.uy.val dy0 h3 h4 hy
                · have hx := congrArg Prod.fst heq
                  rw [segPoint_of_vert sh ho, squareOrigin_fst] at hx
                  exact hobs sh.xOriginNat T.linePos.val S.ux.val dx0 h1 h2 hx
              obtain ⟨_, side, hvSide⟩ := (mem_squareBoundary sh S).mp hvB
              obtain ⟨t0, _, _, hv0Pt⟩ := (mem_segInterior sh T).mp hv0T
              obtain ⟨t, ht1, ht2, hvPt⟩ := (mem_segInterior sh T).mp hvT
              obtain ⟨tS, _, hvSPt⟩ := (mem_segSites sh (squareSides S side)).mp hvSide
              obtain ⟨r, hr⟩ := P.sideLen_dvd_sideLen (Nat.le_of_lt hl_gt) hl2
              have hdvdL : (P.sideLen l : ℤ) ∣ (P.L : ℤ) := Int.ofNat_dvd.mpr (P.sideLen_dvd_L hl2)
              have hobs_t : ∀ (orig uS : ℕ),
                  (((orig + T.segPos.val * P.sideLen l + t : ℕ) : ZMod P.L) =
                    ((orig + uS * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ZMod P.L)) → False := by
                intro orig uS h
                have hZ : (P.L : ℤ) ∣ (((orig + T.segPos.val * P.sideLen l + t : ℕ) : ℤ) -
                    ((orig + uS * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ)) := by
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                  push_cast at h ⊢; exact sub_eq_zero.mpr h
                have ha : (P.sideLen l : ℤ) ∣ ((T.segPos.val * P.sideLen l : ℕ) : ℤ) + (t : ℤ) -
                    ((uS * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) := by
                  convert hdvdL.trans hZ using 1; push_cast; ring
                have hb : (P.sideLen l : ℤ) ∣ ((T.segPos.val * P.sideLen l : ℕ) : ℤ) -
                    ((uS * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) := by
                  rw [hr]; push_cast
                  exact dvd_sub ⟨(T.segPos.val : ℤ), by ring⟩ ⟨(uS : ℤ) * (r : ℤ), by ring⟩
                have hdvd : P.sideLen l ∣ t := Int.ofNat_dvd.mp (by simpa using dvd_sub ha hb)
                have := Nat.le_of_dvd ht1 hdvd; omega
              have hobs_d : ∀ (orig u₁ u₂ d : ℕ), 0 < d → d < P.sideLen (P.i₀ - (k + 1)) →
                  (((orig + u₁ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ZMod P.L) + (d : ZMod P.L) =
                    ((orig + u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ZMod P.L)) → False := by
                intro orig u₁ u₂ d hd1 hd2 h
                have hdvdS : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣ (P.L : ℤ) :=
                  Int.ofNat_dvd.mpr (P.sideLen_dvd_L (Nat.le_of_lt hi_lt))
                have hZ : (P.L : ℤ) ∣ (((orig + u₁ * P.sideLen (P.i₀ - (k + 1)) + d : ℕ) : ℤ) -
                    ((orig + u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ)) := by
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                  push_cast at h ⊢; exact sub_eq_zero.mpr h
                have ha : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣
                    ((u₁ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) + (d : ℤ) -
                      ((u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) := by
                  convert hdvdS.trans hZ using 1; push_cast; ring
                have hb : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣
                    ((u₁ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) -
                      ((u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) := by
                  push_cast; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
                have hdvd : P.sideLen (P.i₀ - (k + 1)) ∣ d :=
                  Int.ofNat_dvd.mp (by simpa using dvd_sub ha hb)
                have := Nat.le_of_dvd hd1 hdvd; omega
              have heqV := hvPt.trans hvSPt.symm
              have heq0 := hv0Pt.trans hv0Eq
              cases ho : T.orient
              · fin_cases side
                · have hy1 := congrArg Prod.snd heqV
                  have hy2 := congrArg Prod.snd heq0
                  simp only [Fin.reduceFinMk, segPoint_of_horiz sh ho, squareSides_zero,
                    segPoint_horiz, squareOrigin_snd] at hy1 hy2
                  exact hobs_d sh.yOriginNat S.uy.val _ dy0 h3 h4 (hy2.symm.trans hy1)
                · have hy1 := congrArg Prod.snd heqV
                  have hy2 := congrArg Prod.snd heq0
                  simp only [Fin.reduceFinMk, segPoint_of_horiz sh ho, squareSides_one,
                    segPoint_horiz, squareOrigin_snd] at hy1 hy2
                  exact hobs_d sh.yOriginNat S.uy.val _ dy0 h3 h4 (hy2.symm.trans hy1)
                · have hx1 := congrArg Prod.fst heqV
                  simp only [Fin.reduceFinMk, segPoint_of_horiz sh ho, squareSides_two,
                    segPoint_vert] at hx1
                  exact hobs_t sh.xOriginNat _ hx1
                · have hx1 := congrArg Prod.fst heqV
                  simp only [Fin.reduceFinMk, segPoint_of_horiz sh ho, squareSides_three,
                    segPoint_vert] at hx1
                  exact hobs_t sh.xOriginNat _ hx1
              · fin_cases side
                · have hy1 := congrArg Prod.snd heqV
                  simp only [Fin.reduceFinMk, segPoint_of_vert sh ho, squareSides_zero,
                    segPoint_horiz] at hy1
                  exact hobs_t sh.yOriginNat _ hy1
                · have hy1 := congrArg Prod.snd heqV
                  simp only [Fin.reduceFinMk, segPoint_of_vert sh ho, squareSides_one,
                    segPoint_horiz] at hy1
                  exact hobs_t sh.yOriginNat _ hy1
                · have hx1 := congrArg Prod.fst heqV
                  have hx2 := congrArg Prod.fst heq0
                  simp only [Fin.reduceFinMk, segPoint_of_vert sh ho, squareSides_two,
                    segPoint_vert, squareOrigin_fst] at hx1 hx2
                  exact hobs_d sh.xOriginNat S.ux.val _ dx0 h1 h2 (hx2.symm.trans hx1)
                · have hx1 := congrArg Prod.fst heqV
                  have hx2 := congrArg Prod.fst heq0
                  simp only [Fin.reduceFinMk, segPoint_of_vert sh ho, squareSides_three,
                    segPoint_vert, squareOrigin_fst] at hx1 hx2
                  exact hobs_d sh.xOriginNat S.ux.val _ dx0 h1 h2 (hx2.symm.trans hx1)
          have heq_on_T : errorSupport (e' + f) ∩ siteQubits P.q (segInterior sh T) =
              errorSupport e' ∩ siteQubits P.q (segInterior sh T) := by
            ext ⟨v, b⟩
            simp only [Finset.mem_inter, mem_errorSupport, Pi.add_apply]
            refine and_congr_left fun hvInt ↦ ?_
            have hf0 : f (v, b) = 0 := by
              by_contra hne
              exact hdisjF v ((mem_siteQubits (q := P.q)).mp hvInt)
                (P.squarePortalSites_subset_boundary sh S
                  ((mem_siteQubits (q := P.q)).mp (hfSpec.2 ((mem_errorSupport).mpr hne))))
            rw [hf0, add_zero]
          rw [heq_on_T]
          exact (isRLight_iff_interior P sh e').mp he'.1 l hl1 hl2 T
        · push Not at hhit
          have heq_on_T : errorSupport (e' + f) ∩ siteQubits P.q (segInterior sh T) =
              errorSupport f ∩ siteQubits P.q (segInterior sh T) := by
            ext ⟨v, b⟩
            simp only [Finset.mem_inter, mem_errorSupport, Pi.add_apply]
            refine and_congr_left fun hvInt ↦ ?_
            have he'0 : e' (v, b) = 0 := by
              by_contra hne
              exact hhit v ((mem_siteQubits (q := P.q)).mp hvInt)
                ((mem_siteQubits (q := P.q)).mp (he'.2.1 ((mem_errorSupport).mpr hne)))
            rw [he'0, zero_add]
          rw [heq_on_T]
          exact (isRLight_iff_interior P sh f).mp hfSpec.1 l hl1 hl2 T
      have hfPlus_mem : fPlus ∈ lifts := by
        simp only [lifts, rLightLifts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨P.isRLight_restrict sh he'f_light _, errorSupport_restrictError_subset _ _, ?_⟩
        funext ⟨v, b⟩
        by_cases hB : (v, b) ∈ siteQubits P.q (squareBoundary sh S)
        · have he'0 : e' (v, b) = 0 := by
            by_contra hne
            have hvI := (mem_siteQubits (q := P.q)).mp (he'.2.1 ((mem_errorSupport).mpr hne))
            have hvB := (mem_siteQubits (q := P.q)).mp hB
            by_cases hi0 : P.i₀ - (k + 1) = 0
            · exact ((mem_squareBoundary sh S).mp hvB).1 hi0
            · obtain ⟨dx, h1, h2, dy, h3, h4, hvEq⟩ :=
                (mem_squareInterior_of_ne_zero sh hi0 S).mp hvI
              obtain ⟨_, side, hvSide⟩ := (mem_squareBoundary sh S).mp hvB
              obtain ⟨t, _, hpt⟩ := (mem_segSites sh _).mp hvSide
              have hdvd_L : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣ (P.L : ℤ) :=
                Int.ofNat_dvd.mpr (P.sideLen_dvd_L (Nat.le_of_lt hi_lt))
              have hobs : ∀ (orig u₁ u₂ d : ℕ), 0 < d → d < P.sideLen (P.i₀ - (k + 1)) →
                  (((orig + u₁ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ZMod P.L) + (d : ZMod P.L) =
                    ((orig + u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ZMod P.L)) → False := by
                intro orig u₁ u₂ d hd1 hd2 h
                have hZ : (P.L : ℤ) ∣ (((orig + u₁ * P.sideLen (P.i₀ - (k + 1)) + d : ℕ) : ℤ) -
                    ((orig + u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ)) := by
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                  push_cast at h ⊢; exact sub_eq_zero.mpr h
                have ha : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣
                    ((u₁ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) + (d : ℤ) -
                      ((u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) := by
                  convert hdvd_L.trans hZ using 1; push_cast; ring
                have hb : (P.sideLen (P.i₀ - (k + 1)) : ℤ) ∣
                    ((u₁ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) -
                      ((u₂ * P.sideLen (P.i₀ - (k + 1)) : ℕ) : ℤ) := by
                  push_cast; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
                have hdvd : P.sideLen (P.i₀ - (k + 1)) ∣ d :=
                  Int.ofNat_dvd.mp (by simpa using dvd_sub ha hb)
                have := Nat.le_of_dvd hd1 hdvd; omega
              have heq := hpt.trans hvEq
              fin_cases side
              · have hy := congrArg Prod.snd heq
                simp only [Fin.reduceFinMk, squareSides_zero, segPoint_horiz, squareOrigin_snd]
                  at hy
                exact hobs sh.yOriginNat S.uy.val _ dy h3 h4 hy.symm
              · have hy := congrArg Prod.snd heq
                simp only [Fin.reduceFinMk, squareSides_one, segPoint_horiz, squareOrigin_snd]
                  at hy
                exact hobs sh.yOriginNat S.uy.val _ dy h3 h4 hy.symm
              · have hx := congrArg Prod.fst heq
                simp only [Fin.reduceFinMk, squareSides_two, segPoint_vert, squareOrigin_fst]
                  at hx
                exact hobs sh.xOriginNat S.ux.val _ dx h1 h2 hx.symm
              · have hx := congrArg Prod.fst heq
                simp only [Fin.reduceFinMk, squareSides_three, segPoint_vert, squareOrigin_fst]
                  at hx
                exact hobs sh.xOriginNat S.ux.val _ dx h1 h2 hx.symm
          by_cases hSP : (v, b) ∈ subPortals P sh S
          · simp only [fPlus, restrictError_apply_of_mem hB, restrictError_apply_of_mem hSP,
              Pi.add_apply, he'0, zero_add]
          · have hf0 : f (v, b) = 0 := by
              by_contra hne
              exact hSP (P.squarePortals_subset_biUnion_subsquares sh hi_lt S
                (hfSpec.2 ((mem_errorSupport).mpr hne)))
            simp only [fPlus, restrictError_apply_of_mem hB, restrictError_apply_of_notMem hSP, hf0]
        · have hf0 : f (v, b) = 0 := by
            by_contra hne
            exact hB ((mem_siteQubits (q := P.q)).mpr
              (P.squarePortalSites_subset_boundary sh S
                ((mem_siteQubits (q := P.q)).mp (hfSpec.2 ((mem_errorSupport).mpr hne)))))
          rw [restrictError_apply_of_notMem hB, hf0]
      -- Each restriction `e'_j` to `squareInterior sh (subS j)` is valid for `subS j`.
      let e'j : Fin 4 → PauliError P.L P.q := fun j ↦
        restrictError (siteQubits P.q (squareInterior sh (subS j))) e'
      have he'j_valid : ∀ j : Fin 4,
          IsValidSubproblemError P C sh (subS j) σ
            (restrictError (P.squarePortals sh (subS j)) fPlus) (e'j j) := by
        intro j
        refine ⟨P.isRLight_restrict sh he'.1 _, errorSupport_restrictError_subset _ _, ?_⟩
        intro p hp m
        have hp' : p ∈ squarePlaquettes sh (subsquares S j) := by
          rwa [← hcast_eq (fun m X ↦ squarePlaquettes sh X) j]
        have hpS : p ∈ squarePlaquettes sh S := by
          rw [(squarePlaquettes_partition sh hi_lt S).1]
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hp'⟩
        have hloc : ∀ v ∈ plaquetteVertices p, ∀ b : Fin P.q,
            (e'j j + restrictError (P.squarePortals sh (subS j)) fPlus) (v, b) =
              (e' + f) (v, b) := by
          intro v hv b
          have hv_sub :=
            plaquetteVertices_subset_interior_union_boundary sh hi_lt (subsquares S j) hp' hv
          rw [hcast_eq (fun m X ↦ P.squarePortals sh X) j]
          have hsub_int : siteQubits P.q (squareInterior sh (subS j)) =
              siteQubits P.q (squareInterior sh (subsquares S j)) :=
            hcast_eq (fun m X ↦ siteQubits P.q (squareInterior sh X)) j
          simp only [Pi.add_apply, e'j, hsub_int, fPlus]
          rcases Finset.mem_union.mp hv_sub with hInt | hBd
          · have hqI : (v, b) ∈ siteQubits P.q (squareInterior sh (subsquares S j)) :=
              (mem_siteQubits (q := P.q)).mpr hInt
            have hqNotP : (v, b) ∉ P.squarePortals sh (subsquares S j) := fun hP ↦
              Finset.disjoint_left.mp (hprops.2.2.1 j) hInt
                (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
                  P.squarePortalSites_subset_boundary sh (subsquares S j)
                    ((mem_siteQubits (q := P.q)).mp hP)⟩)
            have hf0 : f (v, b) = 0 := by
              by_contra hne
              have hP := P.squarePortals_subset_biUnion_subsquares sh hi_lt S
                (hfSpec.2 ((mem_errorSupport).mpr hne))
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hP
              obtain ⟨j', hj'⟩ := hP
              exact Finset.disjoint_left.mp (hprops.2.2.1 j) hInt
                (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _,
                  P.squarePortalSites_subset_boundary sh (subsquares S j')
                    ((mem_siteQubits (q := P.q)).mp hj')⟩)
            simp [hqI, hqNotP, hf0]
          · have hqNotI : (v, b) ∉ siteQubits P.q (squareInterior sh (subsquares S j)) := fun hI ↦
              Finset.disjoint_left.mp (hprops.2.2.1 j) ((mem_siteQubits (q := P.q)).mp hI)
                (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hBd⟩)
            by_cases hqP : (v, b) ∈ P.squarePortals sh (subsquares S j)
            · have hqSP : (v, b) ∈ subPortals P sh S :=
                Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hqP⟩
              simp [hqNotI, hqP, hqSP]
            · -- `v ∈ squareBoundary sh (subsquares S j)`, not a portal of `S_j`, and `e' + f` is
              -- `r`-light, so `(e' + f) (v, b) = 0`!
              have hzero : (e' + f) (v, b) = 0 := by
                by_contra hne
                obtain ⟨_, side, hvSide⟩ := (mem_squareBoundary sh (subsquares S j)).mp hBd
                have hPside := (he'f_light (P.i₀ - (k + 1) + 1) (by omega) hi_lt
                  (squareSides (subsquares S j) side)).1
                  (Finset.mem_inter.mpr ⟨(mem_errorSupport).mpr hne,
                    (mem_siteQubits (q := P.q)).mpr hvSide⟩)
                apply hqP
                simp only [PortalSpec.squarePortals_eq_siteQubits, mem_siteQubits,
                  P.squarePortalSites_of_ne_zero sh (Nat.succ_ne_zero _), Finset.mem_biUnion,
                  Finset.mem_univ, true_and]
                exact ⟨side, (PortalSpec.mem_segPortals P sh _).mp hPside⟩
              rw [restrictError_apply_of_notMem hqNotI, restrictError_apply_of_notMem hqP,
                add_zero]
              exact hzero.symm
        rw [C.syndrome_eq_of_eq_on_plaquette hloc m]
        exact he'.2.2 p hpS m
      have hfPlus_val : liftValid fPlus := by
        intro j
        rcases hopt : prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus) with
          _ | eVal
        · exact ((hsub_correct j fPlus hfPlus_mem).2 hopt (e'j j) (he'j_valid j)).elim
        · simp
      refine ⟨fPlus, Finset.mem_filter.mpr ⟨hfPlus_mem, hfPlus_val⟩, ?_⟩
      -- Compare weights: `e'` decomposes into disjoint parts on
      -- `(subPortals S \ ∂S)` and the 4 `squareInterior S_j`!
      let midSet := subPortals P sh S \ siteQubits P.q (squareBoundary sh S)
      have hmid_eq : restrictError midSet fPlus = restrictError midSet e' := by
        funext q
        by_cases hSP : q ∈ subPortals P sh S <;>
          by_cases hB : q ∈ siteQubits P.q (squareBoundary sh S)
        · have hnot : q ∉ midSet := fun h ↦ (Finset.mem_sdiff.mp h).2 hB
          simp [hnot]
        · have hmem : q ∈ midSet := Finset.mem_sdiff.mpr ⟨hSP, hB⟩
          have hf0 : f q = 0 := by
            by_contra hne
            exact hB ((mem_siteQubits (q := P.q)).mpr
              (P.squarePortalSites_subset_boundary sh S
                ((mem_siteQubits (q := P.q)).mp (hfSpec.2 ((mem_errorSupport).mpr hne)))))
          simp [fPlus, hmem, hSP, hf0]
        · have hnot : q ∉ midSet := fun h ↦ hSP (Finset.mem_sdiff.mp h).1
          simp [hnot]
        · have hnot : q ∉ midSet := fun h ↦ hSP (Finset.mem_sdiff.mp h).1
          simp [hnot]
      have he'_wt_ge : errorWeight (restrictError midSet e') + ∑ j : Fin 4, errorWeight (e'j j) ≤
          errorWeight e' := by
        have hdisj_mid : ∀ j : Fin 4,
            Disjoint (errorSupport (restrictError midSet e')) (errorSupport (e'j j)) := by
          intro j
          rw [errorSupport_restrictError, errorSupport_restrictError, Finset.disjoint_left]
          intro ⟨v, b⟩ h1 h2
          have hvSP := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1
          have hvI := (mem_siteQubits (q := P.q)).mp (Finset.mem_inter.mp h2).2
          rw [hcast_eq (fun m X ↦ squareInterior sh X) j] at hvI
          obtain ⟨j', hj'⟩ := (mem_subPortals P sh S).mp hvSP
          exact Finset.disjoint_left.mp (hprops.2.2.1 j) hvI
            (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _,
              P.squarePortalSites_subset_boundary sh (subsquares S j')
                ((mem_siteQubits (q := P.q)).mp hj')⟩)
        have hpw : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
            (fun j ↦ errorSupport (e'j j)) := by
          intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [errorSupport_restrictError, errorSupport_restrictError, Finset.disjoint_left]
          intro ⟨v, b⟩ h1 h2
          have hv1 := (mem_siteQubits (q := P.q)).mp (Finset.mem_inter.mp h1).2
          have hv2 := (mem_siteQubits (q := P.q)).mp (Finset.mem_inter.mp h2).2
          rw [hcast_eq (fun m X ↦ squareInterior sh X) j₁] at hv1
          rw [hcast_eq (fun m X ↦ squareInterior sh X) j₂] at hv2
          exact Finset.disjoint_left.mp (hprops.2.1 j₁ j₂ hne) hv1 hv2
        have hdisj_u : Disjoint (errorSupport (restrictError midSet e'))
            (Finset.univ.biUnion fun j : Fin 4 ↦ errorSupport (e'j j)) := by
          rw [Finset.disjoint_left]
          intro q h1 h2
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
          exact Finset.disjoint_left.mp (hdisj_mid j) h1 hj
        have hsub_u : errorSupport (restrictError midSet e') ∪
            (Finset.univ.biUnion fun j : Fin 4 ↦ errorSupport (e'j j)) ⊆ errorSupport e' := by
          refine Finset.union_subset ?_ (Finset.biUnion_subset.mpr fun j _ ↦ ?_)
          · rw [errorSupport_restrictError]; exact Finset.inter_subset_left
          · rw [errorSupport_restrictError]; exact Finset.inter_subset_left
        calc errorWeight (restrictError midSet e') + ∑ j : Fin 4, errorWeight (e'j j)
            = (errorSupport (restrictError midSet e')).card +
                ∑ j : Fin 4, (errorSupport (e'j j)).card := by
              simp only [card_errorSupport]
          _ = (errorSupport (restrictError midSet e')).card +
                (Finset.univ.biUnion fun j : Fin 4 ↦ errorSupport (e'j j)).card := by
              rw [Finset.card_biUnion hpw]
          _ = (errorSupport (restrictError midSet e') ∪
                (Finset.univ.biUnion fun j : Fin 4 ↦ errorSupport (e'j j))).card :=
              (Finset.card_union_of_disjoint hdisj_u).symm
          _ ≤ (errorSupport e').card := Finset.card_le_card hsub_u
          _ = errorWeight e' := card_errorSupport e'
      have hsum_le : errorWeight (∑ j : Fin 4,
            (prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus)).getD 0) ≤
          ∑ j : Fin 4, errorWeight (e'j j) := by
        calc errorWeight (∑ j : Fin 4,
              (prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus)).getD 0)
            = (errorSupport _).card := (card_errorSupport _).symm
          _ ≤ (Finset.univ.biUnion fun j : Fin 4 ↦ errorSupport
                ((prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus)).getD 0)).card
              :=
              Finset.card_le_card (errorSupport_sum_subset _ _)
          _ ≤ ∑ j : Fin 4, (errorSupport
                ((prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus)).getD 0)).card
              :=
              Finset.card_biUnion_le
          _ = ∑ j : Fin 4, errorWeight
                ((prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus)).getD 0) :=
              Finset.sum_congr rfl fun j _ ↦ card_errorSupport _
          _ ≤ ∑ j : Fin 4, errorWeight (e'j j) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rcases hopt : prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus) with
                _ | eVal
              · have hv := hfPlus_val j; rw [hopt] at hv; simp at hv
              · simp only [Option.getD_some]
                exact ((hsub_correct j fPlus hfPlus_mem).1 eVal hopt).2 (e'j j) (he'j_valid j)
      calc errorWeight (assemble fPlus)
          ≤ errorWeight (restrictError midSet fPlus) +
              errorWeight (∑ j : Fin 4,
                (prev (subS j) (restrictError (P.squarePortals sh (subS j)) fPlus)).getD 0) :=
            errorWeight_add_le _ _
        _ ≤ errorWeight (restrictError midSet e') + ∑ j : Fin 4, errorWeight (e'j j) := by
            rw [hmid_eq]; exact Nat.add_le_add_left hsum_le _
        _ ≤ errorWeight e' := he'_wt_ge
    -- Combine (1) and (2) to prove both branches of `dpTable (k + 1)`!
    change (∀ e, pickMinWeight ((lifts.filter liftValid).image assemble) = some e →
        IsSubproblemSolution P C sh S σ f e) ∧
      (pickMinWeight ((lifts.filter liftValid).image assemble) = none →
        ∀ e, ¬ IsValidSubproblemError P C sh S σ f e)
    constructor
    · intro e he
      obtain ⟨hmem, hmin⟩ := pickMinWeight_spec he
      obtain ⟨fPlus, hfP, rfl⟩ := Finset.mem_image.mp hmem
      refine ⟨hassemble_valid fPlus hfP, fun e' he' ↦ ?_⟩
      obtain ⟨fPlus', hfP', hwt'⟩ := hexists_lift e' he'
      exact (hmin _ (Finset.mem_image.mpr ⟨fPlus', hfP', rfl⟩)).trans hwt'
    · intro hnone e' he'
      have hemp := (pickMinWeight_eq_none_iff _).mp hnone
      obtain ⟨fPlus', hfP', _⟩ := hexists_lift e' he'
      have hmem : assemble fPlus' ∈ (lifts.filter liftValid).image assemble :=
        Finset.mem_image.mpr ⟨fPlus', hfP', rfl⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem

/-- **Correctness of Algorithm 1 (`thm:DP`, Part 1, `main.tex:286`)**: `dpSolve P C sh σ` finds a
minimum-weight `r`-light error with syndrome `σ` whenever one exists, and returns `none` iff no
`r`-light error has syndrome `σ`. -/
theorem dpSolve_correct (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) (σ : Syndrome P.L p₀) :
    (∀ e, dpSolve P C sh σ = some e →
      P.IsRLight sh e ∧ C.syndrome e = σ ∧
      ∀ e', P.IsRLight sh e' → C.syndrome e' = σ → errorWeight e ≤ errorWeight e') ∧
    (dpSolve P C sh σ = none → ∀ e, P.IsRLight sh e → C.syndrome e ≠ σ) := by
  let S0 : Square P.toGridSpec (P.i₀ - P.i₀) := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hsub0 : P.i₀ - P.i₀ = 0 := Nat.sub_self P.i₀
  have h0mem : (0 : PauliError P.L P.q) ∈ rLightBoundaryConfigs P sh S0 := by
    simp [rLightBoundaryConfigs, P.isRLight_zero]
  have hvalid_iff : ∀ e : PauliError P.L P.q,
      IsValidSubproblemError P C sh S0 σ 0 e ↔ P.IsRLight sh e ∧ C.syndrome e = σ := by
    intro e
    have hI : squareInterior sh S0 = Finset.univ := by
      have : ∀ (S : Square P.toGridSpec (P.i₀ - P.i₀)), squareInterior sh S = Finset.univ := by
        rw [hsub0]; exact squareInterior_zero sh
      exact this S0
    have hP : squarePlaquettes sh S0 = Finset.univ := by
      have : ∀ (S : Square P.toGridSpec (P.i₀ - P.i₀)), squarePlaquettes sh S = Finset.univ := by
        rw [hsub0]; exact squarePlaquettes_zero sh
      exact this S0
    constructor
    · rintro ⟨hL, _, hsyn⟩
      refine ⟨hL, ?_⟩
      funext ⟨p, k⟩
      simpa using hsyn p (hP.symm ▸ Finset.mem_univ p) k
    · rintro ⟨hL, hsyn⟩
      refine ⟨hL, ?_, fun p _ k ↦ by simp [hsyn]⟩
      rw [hI]; intro q _; exact (mem_siteQubits (q := P.q)).mpr (Finset.mem_univ _)
  obtain ⟨hsome, hnone⟩ := dpTable_correct P C sh σ P.i₀ le_rfl S0 0 h0mem
  constructor
  · intro e he
    obtain ⟨hval, hmin⟩ := hsome e he
    obtain ⟨hL, hsyn⟩ := (hvalid_iff e).mp hval
    exact ⟨hL, hsyn, fun e' hL' hsyn' ↦ hmin e' ((hvalid_iff e').mpr ⟨hL', hsyn'⟩)⟩
  · intro hn e hL hsyn
    exact hnone hn e ((hvalid_iff e).mpr ⟨hL, hsyn⟩)


end Papers.arxiv_2606_18145
