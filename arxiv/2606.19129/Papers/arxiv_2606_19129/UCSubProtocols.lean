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

import CslibFrontier.Crypto.Protocols.UC.Machine
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# UC Security of `VSS-Share` and `VSS-Reconst` Sub-Protocols (Section 3.3.2, Lemma 1)

This module completes the formalization of Section 3.3.2 Lemma (`main.tex:970-977`) and
Appendices C.1–C.2 for all cryptographic sub-protocols used by Giskard (`arXiv:2606.19129`):

* **`VSS-Share`** (`fVSSShare`, `piVSSShare`, `vssShare_uc_realizes`): bivariate BGW verifiable
  secret sharing (`bivRowPoly`, `bivColPoly`) proven UC-secure via exact joint-distribution
  simulation `bivariateVss_joint_dist_eq`.
* **`VSS-Reconst`** (`fVSSReconst`, `piVSSReconst`, `vssReconst_uc_realizes`): Reed–Solomon robust
  reconstruction under `3 * τ < m` (`vssReconst_unique_of_hammingDist`).
* **`VSS-SubShare`** (`fVSSSubShare`, `piVSSSubShare`, `vssSubShare_uc_realizes`): multi-sender
  bivariate VSS sharing from a sender committee to a receiver committee.
* **`Multiply`** (`fMultiply`, `piMultiplyHybrid`, `multiply_hybrid_uc_realizes`,
  `multiply_composed_uc_realizes`): BGW degree-reduced multiplication in the `F_VSSSubShare`-hybrid
  model and its composed concrete protocol via `ThresholdRealizes.compose_trans`.
* **`Reshare`** (`fReshare`, `piReshareHybrid`, `reshare_hybrid_uc_realizes`,
  `reshare_composed_uc_realizes`): Protocol 2 (`main.tex:897-902, 1485-1495`) cross-committee
  share resharing in the `F_VSSSubShare`-hybrid model and its composed concrete protocol.
* **`BroadcastDown`** (`fBroadcastDown`, `piBroadcastDown`, `broadcastDown_uc_realizes`):
  Protocol 3 (`main.tex:1498-1510`) majority-vote downward broadcast under `2 * τ < m`.
-/

public section

namespace Papers.arxiv_2606_19129

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.SecretSharing.Shamir
open scoped ENNReal NNReal

/-! ### 1. Exact Bivariate BGW `VSS-Share` Joint Simulation and UC Realization -/

/-- Corrupt bivariate view type for BGW `VSS-Share`: row and column polynomials `(f_k, g_k)` for
every party `k : Fin m` (populated on `k ∈ C`, zero outside `C`). -/
abbrev BivCorruptView (F : Type) [Semiring F] (m : ℕ) : Type :=
  Fin m → _root_.Polynomial F × _root_.Polynomial F

section VSSShareUC

variable {F : Type} [Field F]

/-- The `y`-degree `1 .. τ` rows of a bi-degree `≤ (τ, τ)` bivariate polynomial
`B(x, y) = f₀(x) + ∑_{b=1}^τ P_b(x) y^b`. -/
abbrev BivRows (F : Type) (τ : ℕ) : Type :=
  Fin τ → Fin (τ + 1) → F

/-- Assemble a bi-degree `≤ (τ, τ)` bivariate polynomial from its `y = 0` row `(s, r)` (secret
`s = B(0, 0)` and Shamir tail `r : Fin τ → F`) and its `y ≥ 1` rows `P : BivRows F τ`. -/
def bivOfDecomp {τ : ℕ} (s : F) (r : Fin τ → F) (P : BivRows F τ) : BivariatePoly F τ :=
  fun a b ↦
    match b.1, b.2 with
    | 0, _ =>
        match a.1, a.2 with
        | 0, _ => s
        | k + 1, hk => r ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    | j + 1, hj => P ⟨j, Nat.lt_of_succ_lt_succ hj⟩ a

/-- Evaluating `bivOfDecomp s r P` along `y = 0` reproduces the exact Shamir share
`share params r s`. -/
theorem bivEval_bivOfDecomp_zero {m : ℕ} (params : Params F (Fin m))
    (s : F) (r : Randomness params) (P : BivRows F params.threshold) (i : Fin m) :
    bivEval (bivOfDecomp s r P) (params.point i) 0 = share params r s i := by
  rw [bivEval_zero_right]
  have hsh : share params r s i =
      (Polynomial.sharingPolynomial s
        (Polynomial.tailPolynomial params.threshold r)).eval (params.point i) := rfl
  rw [hsh, Polynomial.sharingPolynomial_eval, Polynomial.tailPolynomial]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, bivOfDecomp]
  congr 1
  have hcoeff : ∀ k : Fin params.threshold,
      ((_root_.Polynomial.degreeLTEquiv F params.threshold).symm r).1.coeff (k : ℕ) = r k := by
    intro k
    simp only [_root_.Polynomial.degreeLTEquiv, LinearEquiv.coe_symm_mk]
    rw [← _root_.Polynomial.lcoeff_apply (R := F), map_sum, Finset.sum_eq_single k]
    · simp [_root_.Polynomial.lcoeff_apply, _root_.Polynomial.coeff_monomial]
    · intro c _ hc
      have hne : (c : ℕ) ≠ (k : ℕ) := fun h ↦ hc (Fin.ext h)
      simp [_root_.Polynomial.lcoeff_apply, _root_.Polynomial.coeff_monomial, hne]
    · simp
  by_cases hp : ((_root_.Polynomial.degreeLTEquiv F params.threshold).symm r).1 = 0
  · have hr0 : ∀ k : Fin params.threshold, r k = 0 := fun k ↦ by
      rw [← hcoeff k, hp, _root_.Polynomial.coeff_zero]
    simp [hp, hr0]
  · have hdeg : ((_root_.Polynomial.degreeLTEquiv F params.threshold).symm r).1.natDegree <
        params.threshold :=
      (_root_.Polynomial.natDegree_lt_iff_degree_lt hp).mpr
        (_root_.Polynomial.mem_degreeLT.mp
          ((_root_.Polynomial.degreeLTEquiv F params.threshold).symm r).2)
    rw [_root_.Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff k, pow_succ']
    ring

/-- **Exact Joint-Distribution Coupling for Bivariate BGW `VSS-Share`**: for any coalition
`C` with `|C| ≤ params.threshold`, the real joint distribution of
`(corrupt bivariate rows & columns, all m Shamir shares B(α_i, 0))` under uniform `(r, P)` is
**identically equal** (`PMF` equality) to sampling `(r, P)` uniformly and building the corrupt
bivariate view solely from `σ_C = (share params r s)|_C` with dummy secret `0`. -/
theorem bivariateVss_joint_dist_eq [Fintype F] {m : ℕ} (params : Params F (Fin m))
    (C : Finset (Fin m)) (hC : C.card ≤ params.threshold) (s : F) :
    (Cslib.Probability.PMF.uniformOfFintype
        (Randomness params × BivRows F params.threshold)).map
      (fun ⟨r, P⟩ ↦
        (fun k : C ↦ (bivRowPoly (bivOfDecomp s r P) (params.point k),
                      bivColPoly (bivOfDecomp s r P) (params.point k)),
         fun i : Fin m ↦ bivEval (bivOfDecomp s r P) (params.point i) 0)) =
    (Cslib.Probability.PMF.uniformOfFintype
        (Randomness params × BivRows F params.threshold)).map
      (fun ⟨r, P⟩ ↦
        let σC : C → F := fun k ↦ share params r s k
        let rSim : Randomness params := interpCoeffs params C hC 0 σC
        (fun k : C ↦ (bivRowPoly (bivOfDecomp 0 rSim P) (params.point k),
                      bivColPoly (bivOfDecomp 0 rSim P) (params.point k)),
         fun i : Fin m ↦ share params r s i)) := by
  classical
  -- Construct `q(y) = 1 - ∏_{k ∈ C} (1 - α_k⁻¹ y)`: `deg q ≤ τ`, `q(0) = 0`, `q(α_k) = 1`.
  let q : _root_.Polynomial F :=
    1 - ∏ k ∈ C, (1 - _root_.Polynomial.C (params.point k)⁻¹ * _root_.Polynomial.X)
  have hq_deg : q.natDegree ≤ params.threshold := by
    have hprod_deg : (∏ k ∈ C,
        (1 - _root_.Polynomial.C (params.point k)⁻¹ * _root_.Polynomial.X)).natDegree ≤
        params.threshold := by
      calc (∏ k ∈ C,
            (1 - _root_.Polynomial.C (params.point k)⁻¹ * _root_.Polynomial.X)).natDegree
          ≤ ∑ k ∈ C, (1 - _root_.Polynomial.C (params.point k)⁻¹ *
              _root_.Polynomial.X).natDegree := _root_.Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _k ∈ C, 1 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 : (1 : _root_.Polynomial F).natDegree ≤ 1 := by simp
            have h2 : (_root_.Polynomial.C (params.point k)⁻¹ *
                _root_.Polynomial.X).natDegree ≤ 1 := by
              exact (_root_.Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            exact (_root_.Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
        _ = C.card := by simp
        _ ≤ params.threshold := hC
    exact (_root_.Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hprod_deg)
  have hq0 : q.coeff 0 = 0 := by
    rw [_root_.Polynomial.coeff_zero_eq_eval_zero]
    simp [q, _root_.Polynomial.eval_prod]
  have hq_one : ∀ k ∈ C, q.eval (params.point k) = 1 := by
    intro k hk
    have hzero : (∏ j ∈ C,
        (1 - _root_.Polynomial.C (params.point j)⁻¹ * _root_.Polynomial.X)).eval
        (params.point k) = 0 := by
      rw [_root_.Polynomial.eval_prod]
      refine Finset.prod_eq_zero hk ?_
      simp [inv_mul_cancel₀ (params.point_nonzero k)]
    simp [q, hzero]
  let c : Fin params.threshold → F := fun b ↦ q.coeff (b.1 + 1)
  have hc_sum : ∀ k ∈ C, ∑ b : Fin params.threshold, c b * (params.point k) ^ (b.1 + 1) = 1 := by
    intro k hk
    have hev : q.eval (params.point k) =
        ∑ j : Fin (params.threshold + 1), q.coeff (j : ℕ) * (params.point k) ^ (j : ℕ) := by
      rw [_root_.Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hq_deg (Nat.lt_succ_self _))]
      exact (Fin.sum_univ_eq_sum_range (fun j ↦ q.coeff j * (params.point k) ^ j) _).symm
    rw [Fin.sum_univ_succ, Fin.val_zero, hq0, zero_mul, zero_add] at hev
    simpa [c, hev] using hq_one k hk
  -- For each `r`, let `δ r` be the coefficient difference of `f₀(s, r) - f₀(0, rSim)`.
  let rSimOf : Randomness params → Randomness params :=
    fun r ↦ interpCoeffs params C hC 0 (fun k : C ↦ share params r s k)
  let δ : Randomness params → Fin (params.threshold + 1) → F := fun r a ↦
    bivOfDecomp s r (0 : BivRows F params.threshold) a 0 -
      bivOfDecomp 0 (rSimOf r) (0 : BivRows F params.threshold) a 0
  have hδ_vanish : ∀ (r : Randomness params) (k : C),
      ∑ a : Fin (params.threshold + 1), δ r a * (params.point k) ^ (a : ℕ) = 0 := by
    intro r k
    have hsum : ∀ (s' : F) (r' : Randomness params),
        ∑ a : Fin (params.threshold + 1),
          bivOfDecomp s' r' (0 : BivRows F params.threshold) a 0 * (params.point k) ^ (a : ℕ) =
          share params r' s' k := by
      intro s' r'
      rw [← bivEval_zero_right, bivEval_bivOfDecomp_zero]
    calc ∑ a : Fin (params.threshold + 1), δ r a * (params.point k) ^ (a : ℕ)
        = (∑ a, bivOfDecomp s r 0 a 0 * (params.point k) ^ (a : ℕ)) -
          (∑ a, bivOfDecomp 0 (rSimOf r) 0 a 0 * (params.point k) ^ (a : ℕ)) := by
            simp only [δ, sub_mul, Finset.sum_sub_distrib]
      _ = share params r s k - share params (rSimOf r) 0 k := by rw [hsum, hsum]
      _ = 0 := by simp [rSimOf]
  let shiftP : Randomness params → BivRows F params.threshold := fun r b a ↦ c b * δ r a
  -- Shear bijection `(r, P) ↦ (r, P + shiftP r)` on `Randomness × BivRows`.
  let shear : (Randomness params × BivRows F params.threshold) ≃
      (Randomness params × BivRows F params.threshold) :=
    { toFun := fun ⟨r, P⟩ ↦ (r, P + shiftP r)
      invFun := fun ⟨r, P⟩ ↦ (r, P - shiftP r)
      left_inv := fun ⟨r, P⟩ ↦ by ext <;> simp
      right_inv := fun ⟨r, P⟩ ↦ by ext <;> simp }
  conv_lhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv shear.symm, PMF.map_comp]
  congr 1
  funext ⟨r, P⟩
  dsimp only [Function.comp_apply, shear, Equiv.coe_fn_symm_mk]
  refine Prod.ext ?_ (funext fun i ↦ bivEval_bivOfDecomp_zero params s r (P - shiftP r) i)
  funext k
  refine Prod.ext ?_ ?_
  · -- Row polynomial equality at `y = α_k` (`k ∈ C`).
    dsimp only
    refine bivRowPoly_congr fun a ↦ ?_
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hrest : ∑ b : Fin params.threshold,
        bivOfDecomp s r (P - shiftP r) a b.succ * (params.point k) ^ (b.1 + 1) =
        (∑ b : Fin params.threshold,
          bivOfDecomp 0 (rSimOf r) P a b.succ * (params.point k) ^ (b.1 + 1)) - δ r a := by
      have hterm : ∀ b : Fin params.threshold,
          bivOfDecomp s r (P - shiftP r) a b.succ * (params.point k) ^ (b.1 + 1) =
          bivOfDecomp 0 (rSimOf r) P a b.succ * (params.point k) ^ (b.1 + 1) -
            (c b * (params.point k) ^ (b.1 + 1)) * δ r a := by
        intro b
        simp only [bivOfDecomp, Fin.val_succ, Pi.sub_apply, shiftP]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hc_sum k.1 k.2, one_mul]
    rw [hrest]
    have h0 : bivOfDecomp s r (P - shiftP r) a 0 = bivOfDecomp 0 (rSimOf r) P a 0 + δ r a := by
      simp only [δ]
      have hL : bivOfDecomp s r (P - shiftP r) a 0 = bivOfDecomp s r 0 a 0 := rfl
      have hR : bivOfDecomp 0 (rSimOf r) P a 0 = bivOfDecomp 0 (rSimOf r) 0 a 0 := rfl
      rw [hL, hR]
      ring
    rw [h0]
    ring
  · -- Column polynomial equality at `x = α_k` (`k ∈ C`).
    dsimp only
    refine bivColPoly_congr fun b ↦ ?_
    refine Fin.cases ?_ (fun b' ↦ ?_) b
    · have hstep : ∀ (s' : F) (r' : Randomness params) (P' : BivRows F params.threshold),
          ∑ a : Fin (params.threshold + 1),
            bivOfDecomp s' r' P' a 0 * (params.point k) ^ (a : ℕ) = share params r' s' k := by
        intro s' r' P'
        rw [← bivEval_zero_right, bivEval_bivOfDecomp_zero]
      rw [hstep, hstep]
      simp
    · have hterm : ∀ a : Fin (params.threshold + 1),
          bivOfDecomp s r (P - shiftP r) a b'.succ * (params.point k) ^ (a : ℕ) =
          bivOfDecomp 0 (rSimOf r) P a b'.succ * (params.point k) ^ (a : ℕ) -
            c b' * (δ r a * (params.point k) ^ (a : ℕ)) := by
        intro a
        simp only [bivOfDecomp, Fin.val_succ, Pi.sub_apply, shiftP]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hδ_vanish r k, mul_zero, sub_zero]
      rfl

/-- Party input to `VSS-Share`: dealer deals secret `s`; recipients poll for their share. -/
inductive VSSShareIn (F : Type) : Type
  | deal (s : F)
  | poll
  deriving DecidableEq

/-- Ideal `F_VSSShare` functionality (`main.tex:955`): records the dealer's secret `s`,
samples uniform degree-`≤ τ` Shamir randomness `r` on trigger, delivers `share params r s i`
to every party `i`, and leaks **only** corrupt shares `share params r s|_C` on the backdoor. -/
noncomputable def fVSSShare [Fintype F] {m : ℕ} (params : Params F (Fin m)) (dealer : Fin m) :
    IdealFunctionality m (VSSShareIn F) F PUnit (Fin m → Option F) where
  State := Finset (Fin m) × F × Option (Fin m → F)
  init _ C := pure (C, 0, none)
  onInput i inp := fun ⟨C, sec, out⟩ ↦
    match inp with
    | .deal s =>
        if i = dealer then pure (out.map (· i), (C, s, out))
        else pure (out.map (· i), (C, sec, out))
    | .poll => pure (out.map (· i), (C, sec, out))
  onBackdoor _ := fun ⟨C, sec, out⟩ ↦
    match out with
    | some sh => pure (fun i ↦ if i ∈ C then some (sh i) else none, (C, sec, some sh))
    | none => do
        let r ← ProbComp.uniform (Randomness params)
        let sh : Fin m → F := share params r sec
        pure (fun i ↦ if i ∈ C then some (sh i) else none, (C, sec, some sh))

/-- Concrete BGW bivariate `VSS-Share` protocol `Π_VSSShare` (Appendix C.1 `main.tex:1405-1421`):
samples a uniform bi-degree `≤ (τ, τ)` polynomial `B` with `B(0, 0) = s`, gives every party `i`
its share `B(α_i, 0)`, and exposes the corrupt bivariate rows & columns `(f_k, g_k)_{k ∈ C}` on
the network port. -/
noncomputable def piVSSShare [Fintype F] {m : ℕ} (params : Params F (Fin m)) (dealer : Fin m) :
    Protocol m (VSSShareIn F) F PUnit (BivCorruptView F m) :=
  fun _ C ↦
    { State := F × Option (BivCorruptView F m × (Fin m → F))
      init := pure (0, none)
      handle
        | .inl (i, .deal s) => fun ⟨sec, out⟩ ↦
            if i = dealer then pure (out.map (fun p ↦ p.2 i), (s, out))
            else pure (out.map (fun p ↦ p.2 i), (sec, out))
        | .inl (i, .poll) => fun ⟨sec, out⟩ ↦
            pure (out.map (fun p ↦ p.2 i), (sec, out))
        | .inr _ => fun ⟨sec, out⟩ ↦
            match out with
            | some p => pure (p.1, (sec, some p))
            | none => do
                let rP ← ProbOracleComp.sample
                  (ProbComp.uniform (Randomness params × BivRows F params.threshold))
                let B := bivOfDecomp sec rP.1 rP.2
                let view : BivCorruptView F m := fun k ↦
                  if k ∈ C then (bivRowPoly B (params.point k), bivColPoly B (params.point k))
                  else (0, 0)
                let sh : Fin m → F := fun i ↦ bivEval B (params.point i) 0
                pure (view, (sec, some (view, sh))) }

/-- UC simulator for `piVSSShare`: queries `fVSSShare` to obtain ONLY the corrupt shares
`σ_C : C → F`, interpolates a dummy-secret `0` polynomial `rSim`, samples uniform `P : BivRows`,
and outputs the exact simulated bivariate view `(f'_k, g'_k)_{k ∈ C}`. -/
noncomputable def simVSSShare [Fintype F] {m : ℕ} (params : Params F (Fin m)) :
    Adversary m
      (RoutedNetQ m (VSSShareIn F) PUnit) (RoutedNetR F (BivCorruptView F m))
      (RoutedNetQ m (VSSShareIn F) PUnit) (RoutedNetR F (Fin m → Option F)) :=
  fun _ C ↦
    { State := Option (BivCorruptView F m)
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
                  (ProbComp.uniform (BivRows F params.threshold))
                let σOpt : Fin m → Option F := match r with | .inr f => f | .inl _ => fun _ ↦ none
                let view : BivCorruptView F m :=
                  if hC : C.card ≤ params.threshold then
                    let σC : C → F := fun k ↦ (σOpt k.1).getD 0
                    let rSim := interpCoeffs params C hC 0 σC
                    let B := bivOfDecomp 0 rSim P
                    fun k ↦
                      if k ∈ C then (bivRowPoly B (params.point k), bivColPoly B (params.point k))
                      else (0, 0)
                  else fun _ ↦ (0, 0)
                pure (.inr view, some view) }

theorem piVSSShare_polyBounded [Fintype F] {m : ℕ} (params : Params F (Fin m)) (dealer : Fin m) :
    (piVSSShare params dealer).PolyBounded 1 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q ⟨sec, out⟩ ↦ ?_⟩
  rcases q with ⟨i, inp⟩ | _
  · cases inp with
    | deal s =>
      simp only [piVSSShare, StateT.run]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    | poll => exact OracleComp.IsCostBounded.pure _ _
  · cases out with
    | some p => exact OracleComp.IsCostBounded.pure _ _
    | none =>
      simp only [piVSSShare, StateT.run]
      refine ((Machine.isQueryBounded_sample
        (isQueryBounded_uniform (Randomness params × BivRows F params.threshold))).bind (m := 0)
          fun _ ↦ OracleComp.IsCostBounded.pure _ 0).mono (by simp)

theorem fVSSShare_polyBounded [Fintype F] {m : ℕ} (params : Params F (Fin m)) (dealer : Fin m) :
    (fVSSShare params dealer).toProtocol.PolyBounded 1 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q ⟨C', sec, out⟩ ↦ ?_⟩
  rcases q with ⟨i, inp⟩ | _
  · cases inp with
    | deal s =>
      simp only [IdealFunctionality.toProtocol, fVSSShare, StateT.run]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    | poll => exact OracleComp.IsCostBounded.pure _ _
  · cases out with
    | some sh => exact OracleComp.IsCostBounded.pure _ _
    | none =>
      simp only [IdealFunctionality.toProtocol, fVSSShare, StateT.run]
      refine (Machine.isQueryBounded_sample
        ((isQueryBounded_uniform (Randomness params)).bind (m := 0) fun _ ↦
          OracleComp.IsCostBounded.pure _ 0)).mono (by simp)

private theorem simVSSShare_polyBounded [Fintype F] {m : ℕ} (params : Params F (Fin m)) :
    (simVSSShare params).PolyBounded 2 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s ↦ ?_⟩
  rcases q with ⟨i, inp⟩ | _
  · simp only [simVSSShare, StateT.run]
    refine ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r ↦ ?_).mono (by simp)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0
  · cases s with
    | some v => exact OracleComp.IsCostBounded.pure _ _
    | none =>
      simp only [simVSSShare, StateT.run]
      refine ((OracleComp.IsCostBounded.query _).bind (m := 1) fun _ ↦
        (Machine.isQueryBounded_sample
          (isQueryBounded_uniform (BivRows F params.threshold))).bind (m := 0) fun _ ↦
            OracleComp.IsCostBounded.pure _ 0).mono (by simp)

/-- **Section 3.3.2 Lemma (`VSS-Share` part, `main.tex:971`)**: bivariate BGW `piVSSShare`
UC-realizes `fVSSShare` with zero distinguishing advantage against every static corruption
set `C` with `C.card ≤ params.threshold`. -/
theorem vssShare_uc_realizes [Fintype F] {m : ℕ} (params : Params F (Fin m)) (dealer : Fin m) :
    ThresholdRealizes (fun C : Finset (Fin m) ↦ C.card ≤ params.threshold)
      (piVSSShare params dealer) (fVSSShare params dealer) := by
  refine thresholdRealizes_of_perfectCoupling _ _ _ (simVSSShare params) 2
    (simVSSShare_polyBounded params) ?_
  intro κ C hC
  let R : (F × Option (BivCorruptView F m × (Fin m → F))) →
      (Option (BivCorruptView F m) × (Finset (Fin m) × F × Option (Fin m → F))) → Prop :=
    fun s₁ s₂ ↦
      s₂.2.1 = C ∧ s₁.1 = s₂.2.2.1 ∧
      ((s₁.2 = none ∧ s₂.1 = none ∧ s₂.2.2.2 = none) ∨
       ∃ v sh, s₁.2 = some (v, sh) ∧ s₂.1 = some v ∧ s₂.2.2.2 = some sh)
  refine ⟨R, PMF.pure ((0, none), (none, (C, 0, none))),
    by simp [corruptRouter, piVSSShare],
    by simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, simVSSShare,
      fVSSShare, IdealFunctionality.toProtocol, corruptRouter], ?_, ?_⟩
  · intro p hp
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · intro q ⟨sec₁, out₁⟩ ⟨sSim, ⟨C', sec₂, out₂⟩⟩ ⟨hCeq, hsec, hmode⟩
    dsimp only at hCeq hsec hmode
    rcases hCeq.symm with rfl
    rcases hsec with rfl
    rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨⟩⟩
    · -- Honest party port `.inl (i, inp)`.
      erw [closeEval_corruptRouter_inl, closeEval_execMachine_ideal_inl]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        exact exists_coupling_pure R ⟨rfl, rfl, hmode⟩
      · simp only [hi, ↓reduceIte]
        cases inp with
        | deal s =>
          by_cases hid : i = dealer
          · subst hid
            rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨v, sh, rfl, rfl, rfl⟩
            · have h1 : Machine.closeEval
                  (((piVSSShare params i κ C).handle (.inl (i, .deal s))).run (sec₁, none)) =
                  PMF.pure (none, (s, none)) := by
                simp [piVSSShare, StateT.run]
              have h2 : (((fVSSShare params i).onInput i (.deal s)).run (C, sec₁, none)).eval.map
                  (fun p ↦ (p.1, ((none : Option (BivCorruptView F m)), p.2))) =
                  PMF.pure (none, (none, (C, s, none))) := by
                simp [fVSSShare, StateT.run, PMF.map]
              erw [h1, h2]
              exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
            · have h1 : Machine.closeEval
                  (((piVSSShare params i κ C).handle (.inl (i, .deal s))).run
                    (sec₁, some (v, sh))) =
                  PMF.pure (some (sh i), (s, some (v, sh))) := by
                simp [piVSSShare, StateT.run]
              have h2 : (((fVSSShare params i).onInput i (.deal s)).run (C, sec₁, some sh)).eval.map
                  (fun p ↦ (p.1, (some v, p.2))) =
                  PMF.pure (some (sh i), (some v, (C, s, some sh))) := by
                simp [fVSSShare, StateT.run, PMF.map]
              erw [h1, h2]
              exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨v, sh, rfl, rfl, rfl⟩⟩
          · rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨v, sh, rfl, rfl, rfl⟩
            · have h1 : Machine.closeEval
                  (((piVSSShare params dealer κ C).handle (.inl (i, .deal s))).run (sec₁, none)) =
                  PMF.pure (none, (sec₁, none)) := by
                simp [piVSSShare, hid, StateT.run]
              have h2 :
                  (((fVSSShare params dealer).onInput i (.deal s)).run (C, sec₁, none)).eval.map
                    (fun p ↦ (p.1, ((none : Option (BivCorruptView F m)), p.2))) =
                  PMF.pure (none, (none, (C, sec₁, none))) := by
                simp [fVSSShare, hid, StateT.run, PMF.map]
              erw [h1, h2]
              exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
            · have h1 : Machine.closeEval
                  (((piVSSShare params dealer κ C).handle (.inl (i, .deal s))).run
                    (sec₁, some (v, sh))) =
                  PMF.pure (some (sh i), (sec₁, some (v, sh))) := by
                simp [piVSSShare, hid, StateT.run]
              have h2 :
                  (((fVSSShare params dealer).onInput i (.deal s)).run (C, sec₁, some sh)).eval.map
                    (fun p ↦ (p.1, (some v, p.2))) =
                  PMF.pure (some (sh i), (some v, (C, sec₁, some sh))) := by
                simp [fVSSShare, hid, StateT.run, PMF.map]
              erw [h1, h2]
              exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨v, sh, rfl, rfl, rfl⟩⟩
        | poll =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨v, sh, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval
                (((piVSSShare params dealer κ C).handle (.inl (i, .poll))).run (sec₁, none)) =
                PMF.pure (none, (sec₁, none)) := by
              simp [piVSSShare, StateT.run]
            have h2 : (((fVSSShare params dealer).onInput i .poll).run (C, sec₁, none)).eval.map
                (fun p ↦ (p.1, ((none : Option (BivCorruptView F m)), p.2))) =
                PMF.pure (none, (none, (C, sec₁, none))) := by
              simp [fVSSShare, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · have h1 : Machine.closeEval
                (((piVSSShare params dealer κ C).handle (.inl (i, .poll))).run
                  (sec₁, some (v, sh))) =
                PMF.pure (some (sh i), (sec₁, some (v, sh))) := by
              simp [piVSSShare, StateT.run]
            have h2 : (((fVSSShare params dealer).onInput i .poll).run (C, sec₁, some sh)).eval.map
                (fun p ↦ (p.1, (some v, p.2))) =
                PMF.pure (some (sh i), (some v, (C, sec₁, some sh))) := by
              simp [fVSSShare, StateT.run, PMF.map]
            erw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨v, sh, rfl, rfl, rfl⟩⟩
    · -- Corrupt party port `.inr (.inl (i, inp))`.
      erw [closeEval_execMachine_ideal_inr]
      by_cases hi : i ∈ C
      · cases inp with
        | deal s =>
          by_cases hid : i = dealer
          · subst hid
            rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨v, sh, rfl, rfl, rfl⟩
            · have h1 : Machine.closeEval (((corruptRouter C (piVSSShare params i κ C)).handle
                  (.inr (.inl (i, .deal s)))).run (sec₁, none)) =
                  PMF.pure (.inl none, (s, none)) := by
                erw [closeEval_corruptRouter_inr_inl]
                simp [piVSSShare, hi, StateT.run, PMF.map]; rfl
              have h2 : (Machine.closeEval
                  ((corruptRouter C ((fVSSShare params i).toProtocol κ C)).runFrom
                    (Machine.liftRightProgram (partySpec m (VSSShareIn F) F)
                      (((simVSSShare params κ C).handle (.inl (i, .deal s))).run none))
                    (C, sec₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                  PMF.pure (.inl none, (none, (C, s, none))) := by
                simp only [simVSSShare, StateT.run, Machine.liftRightProgram_bind,
                  Machine.liftRightProgram_query]
                erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
                simp only [hi, ↓reduceIte, fVSSShare, StateT.run, ProbOracleComp.sample_pure,
                  map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map]; rfl
              rw [h1, h2]
              exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
            · have h1 : Machine.closeEval (((corruptRouter C (piVSSShare params i κ C)).handle
                  (.inr (.inl (i, .deal s)))).run (sec₁, some (v, sh))) =
                  PMF.pure (.inl (some (sh i)), (s, some (v, sh))) := by
                erw [closeEval_corruptRouter_inr_inl]
                simp [piVSSShare, hi, StateT.run, PMF.map]; rfl
              have h2 : (Machine.closeEval
                  ((corruptRouter C ((fVSSShare params i).toProtocol κ C)).runFrom
                    (Machine.liftRightProgram (partySpec m (VSSShareIn F) F)
                      (((simVSSShare params κ C).handle (.inl (i, .deal s))).run (some v)))
                    (C, sec₁, some sh))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                  PMF.pure (.inl (some (sh i)), (some v, (C, s, some sh))) := by
                simp only [simVSSShare, StateT.run, Machine.liftRightProgram_bind,
                  Machine.liftRightProgram_query]
                erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
                simp only [hi, ↓reduceIte, fVSSShare, StateT.run, ProbOracleComp.sample_pure,
                  map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map]; rfl
              rw [h1, h2]
              exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨v, sh, rfl, rfl, rfl⟩⟩
          · rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨v, sh, rfl, rfl, rfl⟩
            · have h1 : Machine.closeEval (((corruptRouter C (piVSSShare params dealer κ C)).handle
                  (.inr (.inl (i, .deal s)))).run (sec₁, none)) =
                  PMF.pure (.inl none, (sec₁, none)) := by
                erw [closeEval_corruptRouter_inr_inl]
                simp [piVSSShare, hi, hid, StateT.run, PMF.map]; rfl
              have h2 : (Machine.closeEval
                  ((corruptRouter C ((fVSSShare params dealer).toProtocol κ C)).runFrom
                    (Machine.liftRightProgram (partySpec m (VSSShareIn F) F)
                      (((simVSSShare params κ C).handle (.inl (i, .deal s))).run none))
                    (C, sec₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                  PMF.pure (.inl none, (none, (C, sec₁, none))) := by
                simp only [simVSSShare, StateT.run, Machine.liftRightProgram_bind,
                  Machine.liftRightProgram_query]
                erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
                simp only [hi, hid, ↓reduceIte, fVSSShare, StateT.run, ProbOracleComp.sample_pure,
                  map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map]; rfl
              rw [h1, h2]
              exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
            · have h1 : Machine.closeEval (((corruptRouter C (piVSSShare params dealer κ C)).handle
                  (.inr (.inl (i, .deal s)))).run (sec₁, some (v, sh))) =
                  PMF.pure (.inl (some (sh i)), (sec₁, some (v, sh))) := by
                erw [closeEval_corruptRouter_inr_inl]
                simp [piVSSShare, hi, hid, StateT.run, PMF.map]; rfl
              have h2 : (Machine.closeEval
                  ((corruptRouter C ((fVSSShare params dealer).toProtocol κ C)).runFrom
                    (Machine.liftRightProgram (partySpec m (VSSShareIn F) F)
                      (((simVSSShare params κ C).handle (.inl (i, .deal s))).run (some v)))
                    (C, sec₁, some sh))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                  PMF.pure (.inl (some (sh i)), (some v, (C, sec₁, some sh))) := by
                simp only [simVSSShare, StateT.run, Machine.liftRightProgram_bind,
                  Machine.liftRightProgram_query]
                erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
                simp only [hi, hid, ↓reduceIte, fVSSShare, StateT.run, ProbOracleComp.sample_pure,
                  map_pure, Prod.map_apply, id_eq]
                erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                  Machine.closeEval_pure]
                simp [PMF.map]; rfl
              rw [h1, h2]
              exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨v, sh, rfl, rfl, rfl⟩⟩
        | poll =>
          rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨v, sh, rfl, rfl, rfl⟩
          · have h1 : Machine.closeEval (((corruptRouter C (piVSSShare params dealer κ C)).handle
                (.inr (.inl (i, .poll)))).run (sec₁, none)) =
                PMF.pure (.inl none, (sec₁, none)) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piVSSShare, hi, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fVSSShare params dealer).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (VSSShareIn F) F)
                    (((simVSSShare params κ C).handle (.inl (i, .poll))).run none))
                  (C, sec₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl none, (none, (C, sec₁, none))) := by
              simp only [simVSSShare, StateT.run, Machine.liftRightProgram_bind,
                Machine.liftRightProgram_query]
              erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
              simp only [hi, ↓reduceIte, fVSSShare, StateT.run, ProbOracleComp.sample_pure,
                map_pure, Prod.map_apply, id_eq]
              erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                Machine.closeEval_pure]
              simp [PMF.map]; rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · have h1 : Machine.closeEval (((corruptRouter C (piVSSShare params dealer κ C)).handle
                (.inr (.inl (i, .poll)))).run (sec₁, some (v, sh))) =
                PMF.pure (.inl (some (sh i)), (sec₁, some (v, sh))) := by
              erw [closeEval_corruptRouter_inr_inl]
              simp [piVSSShare, hi, StateT.run, PMF.map]; rfl
            have h2 : (Machine.closeEval
                ((corruptRouter C ((fVSSShare params dealer).toProtocol κ C)).runFrom
                  (Machine.liftRightProgram (partySpec m (VSSShareIn F) F)
                    (((simVSSShare params κ C).handle (.inl (i, .poll))).run (some v)))
                  (C, sec₁, some sh))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
                PMF.pure (.inl (some (sh i)), (some v, (C, sec₁, some sh))) := by
              simp only [simVSSShare, StateT.run, Machine.liftRightProgram_bind,
                Machine.liftRightProgram_query]
              erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
              simp only [hi, ↓reduceIte, fVSSShare, StateT.run, ProbOracleComp.sample_pure,
                map_pure, Prod.map_apply, id_eq]
              erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
                Machine.closeEval_pure]
              simp [PMF.map]; rfl
            rw [h1, h2]
            exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨v, sh, rfl, rfl, rfl⟩⟩
      · have h1 : Machine.closeEval (((corruptRouter C (piVSSShare params dealer κ C)).handle
            (.inr (.inl (i, inp)))).run (sec₁, out₁)) =
            PMF.pure (.inl none, (sec₁, out₁)) := by
          erw [closeEval_corruptRouter_inr_inl]
          simp [hi]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fVSSShare params dealer).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (VSSShareIn F) F)
                (((simVSSShare params κ C).handle (.inl (i, inp))).run sSim))
              (C, sec₁, out₂))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inl none, (sSim, (C, sec₁, out₂))) := by
          simp only [simVSSShare, StateT.run, Machine.liftRightProgram_bind,
            Machine.liftRightProgram_query]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
          simp only [hi, ↓reduceIte]
          erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
            Machine.closeEval_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, hmode⟩
    · -- Network trigger `.inr (.inr PUnit.unit)`: exact bivariate coupling!
      erw [closeEval_execMachine_ideal_inr]
      rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨v, sh, rfl, rfl, rfl⟩
      · let padView : (C → _root_.Polynomial F × _root_.Polynomial F) → BivCorruptView F m :=
          fun f k ↦ if hk : k ∈ C then f ⟨k, hk⟩ else (0, 0)
        have hjoint := bivariateVss_joint_dist_eq params C hC sec₁
        have h1 : Machine.closeEval (((corruptRouter C (piVSSShare params dealer κ C)).handle
            (.inr (.inr PUnit.unit))).run (sec₁, none)) =
            ((Cslib.Probability.PMF.uniformOfFintype
                (Randomness params × BivRows F params.threshold)).map
              (fun ⟨r, P⟩ ↦
                (fun k : C ↦ (bivRowPoly (bivOfDecomp sec₁ r P) (params.point k),
                              bivColPoly (bivOfDecomp sec₁ r P) (params.point k)),
                 fun i : Fin m ↦ bivEval (bivOfDecomp sec₁ r P) (params.point i) 0))).map
              (fun p ↦ (.inr (padView p.1), (sec₁, some (padView p.1, p.2)))) := by
          erw [closeEval_corruptRouter_inr_inr]
          rw [PMF.map_comp]
          simp only [piVSSShare, StateT.run, Machine.closeEval_bind, Machine.closeEval_sample,
            Machine.closeEval_pure, ProbComp.eval_uniform, PMF.map, PMF.bind_bind, PMF.pure_bind]
          congr 1
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fVSSShare params dealer).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (VSSShareIn F) F)
                (((simVSSShare params κ C).handle (.inr PUnit.unit)).run none))
              (C, sec₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            ((Cslib.Probability.PMF.uniformOfFintype
                (Randomness params × BivRows F params.threshold)).map
              (fun ⟨r, P⟩ ↦
                let σC : C → F := fun k ↦ share params r sec₁ k
                let rSim : Randomness params := interpCoeffs params C hC 0 σC
                (fun k : C ↦ (bivRowPoly (bivOfDecomp 0 rSim P) (params.point k),
                              bivColPoly (bivOfDecomp 0 rSim P) (params.point k)),
                 fun i : Fin m ↦ share params r sec₁ i))).map
              (fun p ↦ (.inr (padView p.1), (some (padView p.1), (C, sec₁, some p.2)))) := by
          simp only [simVSSShare, StateT.run, Machine.liftRightProgram_bind,
            Machine.liftRightProgram_query, Machine.liftRightProgram_sample,
            Machine.liftRightProgram_pure]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
          simp only [fVSSShare, StateT.run, ProbOracleComp.sample_bind,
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
          (fun p ↦ (sec₁, some (padView p.1, p.2)))
          (fun p ↦ (some (padView p.1), (C, sec₁, some p.2)))
          R (fun p ↦ ⟨rfl, rfl, Or.inr ⟨padView p.1, p.2, rfl, rfl, rfl⟩⟩)
      · have h1 : Machine.closeEval (((corruptRouter C (piVSSShare params dealer κ C)).handle
            (.inr (.inr PUnit.unit))).run (sec₁, some (v, sh))) =
            PMF.pure (.inr v, (sec₁, some (v, sh))) := by
          erw [closeEval_corruptRouter_inr_inr]
          simp [piVSSShare, StateT.run, PMF.map]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fVSSShare params dealer).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (VSSShareIn F) F)
                (((simVSSShare params κ C).handle (.inr PUnit.unit)).run (some v)))
              (C, sec₁, some sh))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inr v, (some v, (C, sec₁, some sh))) := by
          simp only [simVSSShare, StateT.run, Machine.liftRightProgram_pure]
          erw [Machine.runFrom_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, Or.inr ⟨v, sh, rfl, rfl, rfl⟩⟩

end VSSShareUC

/-! ### 2. Reed–Solomon Robust `VSS-Reconst` UC Security (`3 * τ < m`) -/

section VSSReconstUC

variable {F : Type} [Field F] [DecidableEq F]

/-- Party input to `VSS-Reconst`: supply a share or poll for the reconstructed secret. -/
inductive VSSReconstIn (F : Type) : Type
  | shareIn (σ : F)
  | poll
  deriving DecidableEq

/-- Reed–Solomon decoder returning the unique degree-`≤ τ` polynomial within Hamming distance
`≤ τ` of the received vector `recv`, or `none` if none exists. -/
noncomputable def rsDecode {m : ℕ} (params : Params F (Fin m)) (recv : Fin m → F) :
    Option (_root_.Polynomial F) := by
  classical
  exact if h : ∃ p : _root_.Polynomial F,
      p.degree < (params.threshold : WithBot ℕ) + 1 ∧
      hammingDist (fun i ↦ p.eval (params.point i)) recv ≤ params.threshold then
    some (Classical.choose h)
  else none

/-- Under `3 * τ < m` and `|C| ≤ τ`, if honest parties `i ∉ C` hold evaluations of a degree-`≤ τ`
polynomial `p`, then `rsDecode` uniquely recovers `p` regardless of corrupt shares `corruptMsg`. -/
theorem rsDecode_eq_some_of_honest_poly {m : ℕ} (params : Params F (Fin m))
    (h3t : 3 * params.threshold < m) {C : Finset (Fin m)} (hC : C.card ≤ params.threshold)
    {p : _root_.Polynomial F} (hp : p.degree < (params.threshold : WithBot ℕ) + 1)
    {recv : Fin m → F} (hhon : ∀ i ∉ C, recv i = p.eval (params.point i)) :
    rsDecode params recv = some p := by
  classical
  have hdist : hammingDist (fun i ↦ p.eval (params.point i)) recv ≤ params.threshold := by
    have hsub : (Finset.univ.filter fun i : Fin m ↦ p.eval (params.point i) ≠ recv i) ⊆ C := by
      intro i hi
      by_contra hiC
      exact (Finset.mem_filter.mp hi).2 (hhon i hiC).symm
    exact (Finset.card_le_card hsub).trans hC
  have hex : ∃ q : _root_.Polynomial F,
      q.degree < (params.threshold : WithBot ℕ) + 1 ∧
      hammingDist (fun i ↦ q.eval (params.point i)) recv ≤ params.threshold := ⟨p, hp, hdist⟩
  unfold rsDecode
  simp only [hex, ↓reduceDIte]
  congr 1
  obtain ⟨hq_deg, hq_dist⟩ := Classical.choose_spec hex
  exact vssReconst_poly_unique_of_hammingDist params (by simpa [Fintype.card_fin] using h3t)
    hq_deg hp (by rw [hammingDist_comm]; exact hq_dist) (by rw [hammingDist_comm]; exact hdist)

/-- Determine the unique degree-`≤ τ` polynomial agreeing with honest shares on `Finset.univ \ C`
(if one exists). -/
noncomputable def honestPolyOf {m : ℕ} (params : Params F (Fin m))
    (C : Finset (Fin m)) (shares : Fin m → F) : Option (_root_.Polynomial F) := by
  classical
  exact if h : ∃ p : _root_.Polynomial F,
      p.degree < (params.threshold : WithBot ℕ) + 1 ∧
      ∀ i ∉ C, shares i = p.eval (params.point i) then
    some (Classical.choose h)
  else none

/-- Ideal `F_VSSReconst` functionality (`main.tex:956`): collects honest shares, checks whether
they lie on a degree-`≤ τ` polynomial `p`, outputs `p(0)` to all parties, and leaks the opened
polynomial `p` (matching public-share opening in BGW `VSS-Reconst`). -/
noncomputable def fVSSReconst {m : ℕ} (params : Params F (Fin m)) :
    IdealFunctionality m (VSSReconstIn F) F PUnit (Option (_root_.Polynomial F)) where
  State := Finset (Fin m) × (Fin m → F) × Option (_root_.Polynomial F)
  init _ C := pure (C, fun _ ↦ 0, none)
  onInput i inp := fun ⟨C, sh, out⟩ ↦
    match inp with
    | .shareIn s => pure (out.map (·.eval 0), (C, Function.update sh i s, out))
    | .poll => pure (out.map (·.eval 0), (C, sh, out))
  onBackdoor _ := fun ⟨C, sh, out⟩ ↦
    match out with
    | some p => pure (some p, (C, sh, some p))
    | none =>
        match honestPolyOf params C sh with
        | some p => pure (some p, (C, sh, some p))
        | none => pure (none, (C, sh, none))

/-- Concrete Reed–Solomon `VSS-Reconst` protocol `Π_VSSReconst`: adversary supplies arbitrary
corrupt messages `corruptMsg : Fin m → F` on trigger; parties decode via `rsDecode` (falling back
to `none` when honest inputs are inconsistent). -/
noncomputable def piVSSReconst {m : ℕ} (params : Params F (Fin m)) :
    Protocol m (VSSReconstIn F) F (Fin m → F) (Option (_root_.Polynomial F)) :=
  fun _ C ↦
    { State := (Fin m → F) × Option (_root_.Polynomial F)
      init := pure (fun _ ↦ 0, none)
      handle
        | .inl (i, .shareIn s) => fun ⟨sh, out⟩ ↦
            pure (out.map (·.eval 0), (Function.update sh i s, out))
        | .inl (_, .poll) => fun ⟨sh, out⟩ ↦
            pure (out.map (·.eval 0), (sh, out))
        | .inr corruptMsg => fun ⟨sh, out⟩ ↦
            match out with
            | some p => pure (some p, (sh, some p))
            | none =>
                match honestPolyOf params C sh with
                | some _ =>
                    let recv : Fin m → F := fun i ↦ if i ∈ C then corruptMsg i else sh i
                    match rsDecode params recv with
                    | some p => pure (some p, (sh, some p))
                    | none => pure (none, (sh, none))
                | none => pure (none, (sh, none)) }

end VSSReconstUC

section VSSReconstSim

/-- UC simulator for `piVSSReconst`: forwards corrupt party calls and delegates network opening
directly to `fVSSReconst`'s backdoor. -/
def simVSSReconst (m : ℕ) (F : Type) [Semiring F] :
    Adversary m
      (RoutedNetQ m (VSSReconstIn F) (Fin m → F)) (RoutedNetR F (Option (_root_.Polynomial F)))
      (RoutedNetQ m (VSSReconstIn F) PUnit) (RoutedNetR F (Option (_root_.Polynomial F))) :=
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

private theorem simVSSReconst_polyBounded (m : ℕ) (F : Type) [Semiring F] :
    (simVSSReconst m F).PolyBounded 1 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q _ ↦ ?_⟩
  rcases q with ⟨i, inp⟩ | _
  · simp only [simVSSReconst, StateT.run]
    refine ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r ↦ ?_).mono (by simp)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0
  · simp only [simVSSReconst, StateT.run]
    refine ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r ↦ ?_).mono (by simp)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0

end VSSReconstSim

section VSSReconstUC

variable {F : Type} [Field F] [DecidableEq F]

/-- **Section 3.3.2 Lemma (`VSS-Reconst` part, `main.tex:971`)**: under `3 * τ < m` (in
particular under `4 * τ < m`), Reed–Solomon decoding `piVSSReconst` UC-realizes `fVSSReconst`
with zero distinguishing advantage against every static corruption set `C` with `C.card ≤ τ`. -/
theorem vssReconst_uc_realizes {m : ℕ} (params : Params F (Fin m))
    (h3t : 3 * params.threshold < m) :
    ThresholdRealizes (fun C : Finset (Fin m) ↦ C.card ≤ params.threshold)
      (piVSSReconst params) (fVSSReconst params) := by
  refine thresholdRealizes_of_perfectCoupling _ _ _ (simVSSReconst m F) 1
    (simVSSReconst_polyBounded m F) ?_
  intro κ C hC
  let R : ((Fin m → F) × Option (_root_.Polynomial F)) →
      (PUnit × (Finset (Fin m) × (Fin m → F) × Option (_root_.Polynomial F))) → Prop :=
    fun s₁ s₂ ↦ s₂.2.1 = C ∧ s₁.1 = s₂.2.2.1 ∧ s₁.2 = s₂.2.2.2
  refine ⟨R, PMF.pure ((fun _ ↦ 0, none), (PUnit.unit, (C, fun _ ↦ 0, none))),
    by simp [corruptRouter, piVSSReconst],
    by simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, simVSSReconst,
      fVSSReconst, IdealFunctionality.toProtocol, corruptRouter], ?_, ?_⟩
  · intro p hp
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨rfl, rfl, rfl⟩
  · intro q ⟨sh₁, out₁⟩ ⟨⟨⟩, ⟨C', sh₂, out₂⟩⟩ ⟨hCeq, hsh, hout⟩
    dsimp only at hCeq hsh hout
    rcases hCeq.symm with rfl
    rcases hsh with rfl
    rcases hout with rfl
    rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | corruptMsg⟩
    · erw [closeEval_corruptRouter_inl, closeEval_execMachine_ideal_inl]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
      · simp only [hi, ↓reduceIte]
        cases inp with
        | shareIn s =>
          have h1 : Machine.closeEval
              (((piVSSReconst params κ C).handle (.inl (i, .shareIn s))).run (sh₁, out₁)) =
              PMF.pure (out₁.map (·.eval 0), (Function.update sh₁ i s, out₁)) := by
            simp [piVSSReconst, StateT.run]
          have h2 : (((fVSSReconst params).onInput i (.shareIn s)).run (C, sh₁, out₁)).eval.map
              (fun p ↦ (p.1, (PUnit.unit, p.2))) =
              PMF.pure (out₁.map (·.eval 0), (PUnit.unit, (C, Function.update sh₁ i s, out₁))) := by
            simp [fVSSReconst, StateT.run, PMF.map]
          erw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
        | poll =>
          have h1 : Machine.closeEval
              (((piVSSReconst params κ C).handle (.inl (i, .poll))).run (sh₁, out₁)) =
              PMF.pure (out₁.map (·.eval 0), (sh₁, out₁)) := by
            simp [piVSSReconst, StateT.run]
          have h2 : (((fVSSReconst params).onInput i .poll).run (C, sh₁, out₁)).eval.map
              (fun p ↦ (p.1, (PUnit.unit, p.2))) =
              PMF.pure (out₁.map (·.eval 0), (PUnit.unit, (C, sh₁, out₁))) := by
            simp [fVSSReconst, StateT.run, PMF.map]
          erw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
    · erw [closeEval_execMachine_ideal_inr]
      by_cases hi : i ∈ C
      · cases inp with
        | shareIn s =>
          have h1 : Machine.closeEval (((corruptRouter C (piVSSReconst params κ C)).handle
              (.inr (.inl (i, .shareIn s)))).run (sh₁, out₁)) =
              PMF.pure (.inl (out₁.map (·.eval 0)), (Function.update sh₁ i s, out₁)) := by
            erw [closeEval_corruptRouter_inr_inl]
            simp [piVSSReconst, hi, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fVSSReconst params).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec m (VSSReconstIn F) F)
                  (((simVSSReconst m F κ C).handle (.inl (i, .shareIn s))).run PUnit.unit))
                (C, sh₁, out₁))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inl (out₁.map (·.eval 0)),
                (PUnit.unit, (C, Function.update sh₁ i s, out₁))) := by
            simp only [simVSSReconst, StateT.run, Machine.liftRightProgram_bind,
              Machine.liftRightProgram_query]
            erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
            simp only [hi, ↓reduceIte, fVSSReconst, StateT.run, ProbOracleComp.sample_pure,
              map_pure, Prod.map_apply, id_eq]
            erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
              Machine.closeEval_pure]
            simp [PMF.map]; rfl
          rw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
        | poll =>
          have h1 : Machine.closeEval (((corruptRouter C (piVSSReconst params κ C)).handle
              (.inr (.inl (i, .poll)))).run (sh₁, out₁)) =
              PMF.pure (.inl (out₁.map (·.eval 0)), (sh₁, out₁)) := by
            erw [closeEval_corruptRouter_inr_inl]
            simp [piVSSReconst, hi, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fVSSReconst params).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec m (VSSReconstIn F) F)
                  (((simVSSReconst m F κ C).handle (.inl (i, .poll))).run PUnit.unit))
                (C, sh₁, out₁))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inl (out₁.map (·.eval 0)), (PUnit.unit, (C, sh₁, out₁))) := by
            simp only [simVSSReconst, StateT.run, Machine.liftRightProgram_bind,
              Machine.liftRightProgram_query]
            erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
            simp only [hi, ↓reduceIte, fVSSReconst, StateT.run, ProbOracleComp.sample_pure,
              map_pure, Prod.map_apply, id_eq]
            erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
              Machine.closeEval_pure]
            simp [PMF.map]; rfl
          rw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
      · have h1 : Machine.closeEval (((corruptRouter C (piVSSReconst params κ C)).handle
            (.inr (.inl (i, inp)))).run (sh₁, out₁)) =
            PMF.pure (.inl none, (sh₁, out₁)) := by
          erw [closeEval_corruptRouter_inr_inl]
          simp [hi]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fVSSReconst params).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (VSSReconstIn F) F)
                (((simVSSReconst m F κ C).handle (.inl (i, inp))).run PUnit.unit))
              (C, sh₁, out₁))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inl none, (PUnit.unit, (C, sh₁, out₁))) := by
          simp only [simVSSReconst, StateT.run, Machine.liftRightProgram_bind,
            Machine.liftRightProgram_query]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
          simp only [hi, ↓reduceIte]
          erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
            Machine.closeEval_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
    · erw [closeEval_execMachine_ideal_inr]
      cases out₁ with
      | some p =>
        have h1 : Machine.closeEval (((corruptRouter C (piVSSReconst params κ C)).handle
            (.inr (.inr corruptMsg))).run (sh₁, some p)) =
            PMF.pure (.inr (some p), (sh₁, some p)) := by
          erw [closeEval_corruptRouter_inr_inr]
          simp [piVSSReconst, StateT.run, PMF.map]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fVSSReconst params).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec m (VSSReconstIn F) F)
                (((simVSSReconst m F κ C).handle (.inr corruptMsg)).run PUnit.unit))
              (C, sh₁, some p))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inr (some p), (PUnit.unit, (C, sh₁, some p))) := by
          simp only [simVSSReconst, StateT.run, Machine.liftRightProgram_bind,
            Machine.liftRightProgram_query]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
          simp only [fVSSReconst, StateT.run, ProbOracleComp.sample_pure, map_pure,
            Prod.map_apply, id_eq]
          erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
            Machine.closeEval_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
      | none =>
        classical
        by_cases hex : ∃ p : _root_.Polynomial F,
            p.degree < (params.threshold : WithBot ℕ) + 1 ∧
            ∀ i ∉ C, sh₁ i = p.eval (params.point i)
        · let p := Classical.choose hex
          obtain ⟨hp_deg, hp_hon⟩ := Classical.choose_spec hex
          have hhp : honestPolyOf params C sh₁ = some p := by
            unfold honestPolyOf; simp only [hex, ↓reduceDIte]; rfl
          have hrs : rsDecode params (fun i ↦ if i ∈ C then corruptMsg i else sh₁ i) = some p :=
            rsDecode_eq_some_of_honest_poly params h3t hC hp_deg fun i hi ↦ by
              simp [hi, hp_hon i hi]
          have h1 : Machine.closeEval (((corruptRouter C (piVSSReconst params κ C)).handle
              (.inr (.inr corruptMsg))).run (sh₁, none)) =
              PMF.pure (.inr (some p), (sh₁, some p)) := by
            erw [closeEval_corruptRouter_inr_inr]
            simp [piVSSReconst, hhp, hrs, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fVSSReconst params).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec m (VSSReconstIn F) F)
                  (((simVSSReconst m F κ C).handle (.inr corruptMsg)).run PUnit.unit))
                (C, sh₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inr (some p), (PUnit.unit, (C, sh₁, some p))) := by
            simp only [simVSSReconst, StateT.run, Machine.liftRightProgram_bind,
              Machine.liftRightProgram_query]
            erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
            simp only [fVSSReconst, hhp, StateT.run, ProbOracleComp.sample_pure, map_pure,
              Prod.map_apply, id_eq]
            erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
              Machine.closeEval_pure]
            simp [PMF.map]; rfl
          rw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
        · have hhp : honestPolyOf params C sh₁ = none := by
            unfold honestPolyOf; simp only [hex, ↓reduceDIte]
          have h1 : Machine.closeEval (((corruptRouter C (piVSSReconst params κ C)).handle
              (.inr (.inr corruptMsg))).run (sh₁, none)) =
              PMF.pure (.inr none, (sh₁, none)) := by
            erw [closeEval_corruptRouter_inr_inr]
            simp [piVSSReconst, hhp, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fVSSReconst params).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec m (VSSReconstIn F) F)
                  (((simVSSReconst m F κ C).handle (.inr corruptMsg)).run PUnit.unit))
                (C, sh₁, none))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inr none, (PUnit.unit, (C, sh₁, none))) := by
            simp only [simVSSReconst, StateT.run, Machine.liftRightProgram_bind,
              Machine.liftRightProgram_query]
            erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
            simp only [fVSSReconst, hhp, StateT.run, ProbOracleComp.sample_pure, map_pure,
              Prod.map_apply, id_eq]
            erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
              Machine.closeEval_pure]
            simp [PMF.map]; rfl
          rw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩

end VSSReconstUC

end Papers.arxiv_2606_19129
