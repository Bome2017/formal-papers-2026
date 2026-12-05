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
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.MPC.BGW
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Foundations.Data.Code.ReedSolomon

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# BGW, Shamir, Reshare, Bit-Domain Check, and Broadcast-Down Primitives

This module formalizes the algebraic, coding-theoretic, and information-theoretic sub-protocol
primitives used by Giskard (`arXiv:2606.19129`, Section 2.6 Theorem 2, Sections 3.2.2–3.2.3,
Eq. (3), and Appendices C.1–C.2):

## Main definitions

* `Papers.arxiv_2606_19129.BivariatePoly`, `bivEval`, `bivRowPoly`, `bivColPoly`:
  bi-degree `≤ (τ, τ)` bivariate polynomials for BGW `VSS-Share` (App. C.1 `main.tex:1405-1421`).
* `Papers.arxiv_2606_19129.bitDomainCheck`, `validatedBit`: degree-2 domain proof
  `b * (1 - b) = 0` for `InputShare` (Protocol 1 `main.tex:1461-1463`).
* `Papers.arxiv_2606_19129.resharePoly`, `reshareEval`: Lagrange recombination polynomial
  `f'(X) = ∑_i λ_i g_i(X)` for `Reshare` (Protocol 2, Eq. (3) `main.tex:897-902, 1489-1494`).
* `Papers.arxiv_2606_19129.majorityVote`, `treeBroadcastStep`: majority-vote downward broadcast
  (Protocol 3 `main.tex:1498-1510`).

## Main results

* `Papers.arxiv_2606_19129.shamir_linearComb_joint_dist_eq`: exact joint-distribution coupling
  for any non-degenerate linear combination of independent Shamir sharings — proves perfect
  information-theoretic privacy and exact simulation for `InputShare`, `Reshare`, `Multiply`,
  and multi-level `Giskard` aggregation.
* `Papers.arxiv_2606_19129.bivariateVss_viewDist_eq`,
  `Papers.arxiv_2606_19129.bivariateVss_binding`: perfect secrecy for `|I| ≤ τ` and unique
  bivariate binding for `3 * τ < m` of BGW `VSS-Share` (Theorem 2 `\label{thm:bgw}`).
* `Papers.arxiv_2606_19129.vssReconst_unique_of_hammingDist`: Reed–Solomon unique decoding of
  BGW `VSS-Reconst` against up to `τ < m / 3` malicious shares via
  `Cslib.Code.eq_of_hammingDist_le_reedSolomon`.
* `Papers.arxiv_2606_19129.bgwMultiply_correct`, `bgwMultiply_private`: direct recall of
  BGW degree-reduction correctness and coalition privacy from `Cslib.Crypto.Protocols.MPC.BGW`.
* `Papers.arxiv_2606_19129.bitDomainCheck_eq_zero_iff`, `validatedBit_count_le`: bit-domain
  soundness bounding Byzantine contributions `C_B ≤ f`.
* `Papers.arxiv_2606_19129.resharePoly_eval_zero`, `resharePoly_degree_lt`,
  `reshare_joint_dist_eq`: correctness, degree bound, and fresh uniform distribution of `Reshare`.
* `Papers.arxiv_2606_19129.broadcastDown_correct`, `treeBroadcastDown_correct`: unanimous
  honest delivery across a depth-`L` committee tree under `τ < m / 4`.
-/

public section

namespace Papers.arxiv_2606_19129

open Finset
open scoped ENNReal
open Cslib.Crypto.Protocols.SecretSharing.Shamir

/-! ### Exact Joint-Distribution Coupling for Linear Combinations of Shamir Sharings -/

section ShamirCoupling

variable {F Party J : Type*} [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
  [Fintype J] [DecidableEq J]

/-- Simulated joint distribution of `(corrupt individual shares, all aggregate shares)` for a
linear combination `∑ j, coeff j • share(r j, sec j)` where index `j₀` carries nonzero weight
`coeff j₀ ≠ 0`: sample fresh aggregate randomness `rAgg` and independent uniform corrupt shares
`simOther` for `j ≠ j₀`, and reconstruct `j₀`'s corrupt shares by subtracting the others from
the aggregate shares on `I`. -/
@[expose] noncomputable def linearCombSimDist (params : Params F Party) (I : Finset Party)
    (j₀ : J) (coeff sec : J → F) : PMF ((J → I → F) × (Party → F)) :=
  (Cslib.Probability.PMF.uniformOfFintype
    (Randomness params × ({j : J // j ≠ j₀} → I → F))).map fun ⟨rAgg, sO⟩ ↦
    let aggSec : F := ∑ k : J, coeff k * sec k
    let aggShare : Party → F := share params rAgg aggSec
    let indiv : J → I → F := fun j i ↦
      if h : j = j₀ then
        (coeff j₀)⁻¹ *
          (aggShare i - ∑ k ∈ (Finset.univ : Finset {k : J // k ≠ j₀}),
            coeff k.1 * sO k i)
      else
        sO ⟨j, h⟩ i
    (indiv, aggShare)

/-- Sequential `PMF.bind` characterization of `linearCombSimDist`: sample fresh aggregate
randomness `rAgg` first, then sample independent uniform corrupt sub-shares `sO` for `j ≠ j₀`. -/
theorem linearCombSimDist_eq_bind (params : Params F Party) (I : Finset Party)
    (j₀ : J) (coeff sec : J → F) :
    linearCombSimDist params I j₀ coeff sec =
    (Cslib.Probability.PMF.uniformOfFintype (Randomness params)).bind fun rAgg ↦
      (Cslib.Probability.PMF.uniformOfFintype ({j : J // j ≠ j₀} → I → F)).map fun sO ↦
        let aggSec : F := ∑ k : J, coeff k * sec k
        let aggShare : Party → F := share params rAgg aggSec
        let indiv : J → I → F := fun j i ↦
          if h : j = j₀ then
            (coeff j₀)⁻¹ *
              (aggShare i - ∑ k ∈ (Finset.univ : Finset {k : J // k ≠ j₀}),
                coeff k.1 * sO k i)
          else
            sO ⟨j, h⟩ i
        (indiv, aggShare) := by
  unfold linearCombSimDist
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  congr 1
  funext rAgg
  rw [PMF.map_comp]
  rfl

/-- Mapping a function over `linearCombSimDist` equals pushing the product uniform distribution
through the composed map. -/
theorem linearCombSimDist_map {α : Type*} (params : Params F Party) (I : Finset Party)
    (j₀ : J) (coeff sec : J → F) (g : ((J → I → F) × (Party → F)) → α) :
    (linearCombSimDist params I j₀ coeff sec).map g =
    (Cslib.Probability.PMF.uniformOfFintype
      (Randomness params × ({j : J // j ≠ j₀} → I → F))).map fun ⟨rAgg, sO⟩ ↦
      g (fun j i ↦ if h : j = j₀ then (coeff j₀)⁻¹ *
            (share params rAgg (∑ k : J, coeff k * sec k) i -
              ∑ k ∈ (Finset.univ : Finset {k : J // k ≠ j₀}), coeff k.1 * sO k i)
          else sO ⟨j, h⟩ i,
        share params rAgg (∑ k : J, coeff k * sec k)) := by
  unfold linearCombSimDist
  rw [PMF.map_comp]
  rfl

/-- Exact joint-distribution identity for linear combinations of independent Shamir sharings:
whenever `I.card ≤ params.threshold` and `coeff j₀ ≠ 0`, the real joint distribution of
`(all individual shares on I, full aggregate share vector across Party)` is **identically equal**
(`PMF` equality) to `linearCombSimDist`, which depends on the secrets **only** through the total
aggregate secret `∑ k, coeff k * sec k`. -/
theorem shamir_linearComb_joint_dist_eq (params : Params F Party) (I : Finset Party)
    (hI : I.card ≤ params.threshold) (j₀ : J) (coeff sec : J → F) (hc₀ : coeff j₀ ≠ 0) :
    (Cslib.Probability.PMF.uniformOfFintype (J → Randomness params)).map (fun r ↦
      (fun j (i : I) ↦ share params (r j) (sec j) i,
       fun p : Party ↦ ∑ j : J, coeff j * share params (r j) (sec j) p)) =
      linearCombSimDist params I j₀ coeff sec := by
  -- Change variables `r ↦ (uAgg, uOther)` via a bijection on `J → Randomness params`.
  let e : (J → Randomness params) ≃ (Randomness params × ({j : J // j ≠ j₀} → Randomness params)) :=
    { toFun := fun r ↦ (∑ k : J, coeff k • r k, fun k ↦ r k.1)
      invFun := fun ⟨uAgg, uOther⟩ j ↦
        if h : j = j₀ then
          (coeff j₀)⁻¹ •
            (uAgg - ∑ k ∈ (Finset.univ : Finset {k : J // k ≠ j₀}), coeff k.1 • uOther k)
        else
          uOther ⟨j, h⟩
      left_inv := fun r ↦ by
        funext j
        by_cases hj : j = j₀
        · subst hj
          simp only [↓reduceDIte]
          have hsplit : ∑ k : J, coeff k • r k =
              coeff j • r j + ∑ k ∈ (Finset.univ : Finset {k : J // k ≠ j}), coeff k.1 • r k.1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            congr 1
            refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hsplit, add_sub_cancel_right, inv_smul_smul₀ hc₀]
        · simp [hj]
      right_inv := fun ⟨uAgg, uOther⟩ ↦ by
        ext1
        · dsimp only
          have hsplit : ∑ k : J, coeff k •
              (if h : k = j₀ then
                (coeff j₀)⁻¹ •
                  (uAgg - ∑ m ∈ (Finset.univ : Finset {m : J // m ≠ j₀}), coeff m.1 • uOther m)
              else uOther ⟨k, h⟩) =
              coeff j₀ • ((coeff j₀)⁻¹ •
                (uAgg - ∑ m ∈ (Finset.univ : Finset {m : J // m ≠ j₀}), coeff m.1 • uOther m)) +
              ∑ m ∈ (Finset.univ : Finset {m : J // m ≠ j₀}), coeff m.1 • uOther m := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), dite_eq_left rfl]
            congr 1
            refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
              (fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1])
          rw [hsplit, smul_inv_smul₀ hc₀, sub_add_cancel]
        · funext k
          simp [k.2] }
  let aggSec : F := ∑ k : J, coeff k * sec k
  -- Rewrite the LHS via `e.symm` applied to uniform `(rAgg, rOther)`.
  have hreparam :
      (Cslib.Probability.PMF.uniformOfFintype (J → Randomness params)).map (fun r ↦
        (fun j (i : I) ↦ share params (r j) (sec j) i,
         fun p : Party ↦ ∑ j : J, coeff j * share params (r j) (sec j) p)) =
      (Cslib.Probability.PMF.uniformOfFintype
        (Randomness params × ({j : J // j ≠ j₀} → Randomness params))).map
        (fun ⟨rAgg, rOther⟩ ↦
          let sO : {j : J // j ≠ j₀} → I → F := fun k i ↦ share params (rOther k) (sec k.1) i
          let aggShare : Party → F := share params rAgg aggSec
          let indiv : J → I → F := fun j i ↦
            if h : j = j₀ then
              (coeff j₀)⁻¹ *
                (aggShare i - ∑ k ∈ (Finset.univ : Finset {k : J // k ≠ j₀}),
                  coeff k.1 * sO k i)
            else
              sO ⟨j, h⟩ i
          (indiv, aggShare)) := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e.symm, PMF.map_comp]
    congr 1
    funext ⟨rAgg, rOther⟩
    dsimp only [Function.comp_apply]
    have hsum_r : ∑ j : J, coeff j • e.symm (rAgg, rOther) j = rAgg := by
      have h := congrArg Prod.fst (e.apply_symm_apply (rAgg, rOther))
      exact h
    have hagg_eq : ∀ p : Party,
        ∑ j : J, coeff j * share params (e.symm (rAgg, rOther) j) (sec j) p =
          share params rAgg aggSec p := by
      intro p
      calc ∑ j : J, coeff j * share params (e.symm (rAgg, rOther) j) (sec j) p
          = ∑ j : J, share params (coeff j • e.symm (rAgg, rOther) j) (coeff j * sec j) p := by
              refine Finset.sum_congr rfl fun j _ ↦ (share_smul params _ _ _ _).symm
        _ = share params (∑ j : J, coeff j • e.symm (rAgg, rOther) j)
              (∑ j : J, coeff j * sec j) p := (share_sum Finset.univ params _ _ p).symm
        _ = share params rAgg aggSec p := by rw [hsum_r]
    refine Prod.ext ?_ (funext hagg_eq)
    funext j i
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceDIte]
      have htot := hagg_eq i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at htot
      have herase : ∑ k ∈ Finset.univ.erase j,
          coeff k * share params (e.symm (rAgg, rOther) k) (sec k) i =
          ∑ k ∈ (Finset.univ : Finset {k : J // k ≠ j}),
            coeff k.1 * share params (rOther k) (sec k.1) i := by
        refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
          (fun _ _ ↦ by simp)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
          (fun k hk ↦ by simp [e, (Finset.mem_erase.mp hk).1])
      rw [herase] at htot
      have hmul : coeff j * share params (e.symm (rAgg, rOther) j) (sec j) i =
          share params rAgg aggSec i -
            ∑ k ∈ (Finset.univ : Finset {k : J // k ≠ j}),
              coeff k.1 * share params (rOther k) (sec k.1) i := by
        exact eq_sub_of_add_eq htot
      rw [← hmul, inv_mul_cancel_left₀ hc₀]
    · simp [e, hj]
  rw [hreparam]
  -- Now map the second coordinate `rOther ↦ sO` using Shamir marginal uniformity on each `k ≠ j₀`.
  classical
  let mapOther : ({j : J // j ≠ j₀} → Randomness params) → ({j : J // j ≠ j₀} → I → F) :=
    fun rOther k i ↦ share params (rOther k) (sec k.1) i
  have hmapOther :
      (Cslib.Probability.PMF.uniformOfFintype ({j : J // j ≠ j₀} → Randomness params)).map
          mapOther =
        Cslib.Probability.PMF.uniformOfFintype ({j : J // j ≠ j₀} → I → F) := by
    ext sO
    simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
    have hcoord : ∀ k : {j : J // j ≠ j₀},
        ((Finset.univ.filter fun r : Randomness params ↦
            (fun i : I ↦ share params r (sec k.1) i) = sO k).card : ℝ≥0∞) *
          (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹ =
        (Fintype.card (I → F) : ℝ≥0∞)⁻¹ := by
      intro k
      have hk := congrArg (fun p : PMF (I → F) ↦ p (sO k))
        (uniformOfFintype_map_restrict_share params I hI (sec k.1))
      simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype] at hk
      rw [← hk]
      calc ((Finset.univ.filter fun r : Randomness params ↦
              (fun i : I ↦ share params r (sec k.1) i) = sO k).card : ℝ≥0∞) *
            (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹
          = ∑ _r ∈ Finset.univ.filter (fun r : Randomness params ↦
              (fun i : I ↦ share params r (sec k.1) i) = sO k),
              (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ r : Randomness params,
              if sO k = (fun i : I ↦ share params r (sec k.1) i) then
                (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹
              else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              by_cases h : sO k = (fun i : I ↦ share params r (sec k.1) i)
              · simp [h]
              · simp [h, Ne.symm h]
    rw [tsum_fintype]
    have hfilt : (Finset.univ.filter fun rO : {j : J // j ≠ j₀} → Randomness params ↦
        mapOther rO = sO) =
        Fintype.piFinset (fun k : {j : J // j ≠ j₀} ↦
          Finset.univ.filter fun r : Randomness params ↦
            (fun i : I ↦ share params r (sec k.1) i) = sO k) := by
      ext rO
      simp [mapOther, Fintype.mem_piFinset, funext_iff]
    have hsum_eq : (∑ rO : {j : J // j ≠ j₀} → Randomness params,
        if sO = mapOther rO then
          (Fintype.card ({j : J // j ≠ j₀} → Randomness params) : ℝ≥0∞)⁻¹
        else 0) =
        ((Finset.univ.filter fun rO : {j : J // j ≠ j₀} → Randomness params ↦
            mapOther rO = sO).card : ℝ≥0∞) *
          (Fintype.card ({j : J // j ≠ j₀} → Randomness params) : ℝ≥0∞)⁻¹ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun rO _ ↦ ?_
      by_cases h : sO = mapOther rO
      · simp [h]
      · simp [h, Ne.symm h]
    have hcard1 : Fintype.card ({j : J // j ≠ j₀} → Randomness params) =
        (Fintype.card (Randomness params)) ^ Fintype.card {j : J // j ≠ j₀} := Fintype.card_fun
    have hcard2 : Fintype.card ({j : J // j ≠ j₀} → I → F) =
        (Fintype.card (I → F)) ^ Fintype.card {j : J // j ≠ j₀} := Fintype.card_fun
    rw [hsum_eq, hfilt, Fintype.card_piFinset, Nat.cast_prod, hcard1, hcard2,
      Nat.cast_pow, Nat.cast_pow, ENNReal.inv_pow, ENNReal.inv_pow]
    calc (∏ k : {j : J // j ≠ j₀},
            ((Finset.univ.filter fun r : Randomness params ↦
              (fun i : I ↦ share params r (sec k.1) i) = sO k).card : ℝ≥0∞)) *
          ((Fintype.card (Randomness params) : ℝ≥0∞)⁻¹) ^ Fintype.card {j : J // j ≠ j₀}
        = (∏ k : {j : J // j ≠ j₀},
            ((Finset.univ.filter fun r : Randomness params ↦
              (fun i : I ↦ share params r (sec k.1) i) = sO k).card : ℝ≥0∞)) *
          (∏ _k : {j : J // j ≠ j₀}, (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹) := by
            rw [Finset.prod_const, Finset.card_univ]
      _ = ∏ k : {j : J // j ≠ j₀},
            (((Finset.univ.filter fun r : Randomness params ↦
              (fun i : I ↦ share params r (sec k.1) i) = sO k).card : ℝ≥0∞) *
              (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹) := by
            rw [← Finset.prod_mul_distrib]
      _ = ∏ _k : {j : J // j ≠ j₀}, (Fintype.card (I → F) : ℝ≥0∞)⁻¹ :=
            Finset.prod_congr rfl fun k _ ↦ hcoord k
      _ = ((Fintype.card (I → F) : ℝ≥0∞)⁻¹) ^ Fintype.card {j : J // j ≠ j₀} := by
            rw [Finset.prod_const, Finset.card_univ]
  have hpair :
      (Cslib.Probability.PMF.uniformOfFintype
        (Randomness params × ({j : J // j ≠ j₀} → Randomness params))).map
        (Prod.map _root_.id mapOther) =
      Cslib.Probability.PMF.uniformOfFintype
        (Randomness params × ({j : J // j ≠ j₀} → I → F)) := by
    ext ⟨rAgg, sO⟩
    simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
    have h1 := congrArg (fun p : PMF ({j : J // j ≠ j₀} → I → F) ↦ p sO) hmapOther
    simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply] at h1
    rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp))
      (Or.inl (ENNReal.natCast_ne_top _)), Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp))
      (Or.inl (ENNReal.natCast_ne_top _))]
    rw [tsum_prod' (f := fun p : Randomness params × ({j : J // j ≠ j₀} → Randomness params) ↦
        if (rAgg, sO) = Prod.map _root_.id mapOther p then
          (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹ *
            (Fintype.card ({j : J // j ≠ j₀} → Randomness params) : ℝ≥0∞)⁻¹
        else 0)]
    simp only [Prod.map_apply, id_eq]
    have hinner : ∀ a : Randomness params,
        (∑' b : {j : J // j ≠ j₀} → Randomness params,
          if (rAgg, sO) = (a, mapOther b) then
            (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹ *
              (Fintype.card ({j : J // j ≠ j₀} → Randomness params) : ℝ≥0∞)⁻¹
          else 0) =
        if rAgg = a then
          (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹ *
            (Fintype.card ({j : J // j ≠ j₀} → I → F) : ℝ≥0∞)⁻¹
        else 0 := by
      intro a
      by_cases ha : rAgg = a
      · subst ha
        simp only [Prod.mk.injEq, true_and, ↓reduceIte]
        calc (∑' b, if sO = mapOther b then
                (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹ *
                  (Fintype.card ({j : J // j ≠ j₀} → Randomness params) : ℝ≥0∞)⁻¹
              else 0)
            = (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹ *
                (∑' b, if sO = mapOther b then
                  (Fintype.card ({j : J // j ≠ j₀} → Randomness params) : ℝ≥0∞)⁻¹
                else 0) := by
                rw [← ENNReal.tsum_mul_left]
                congr 1
                funext b
                split_ifs <;> simp
          _ = (Fintype.card (Randomness params) : ℝ≥0∞)⁻¹ *
                (Fintype.card ({j : J // j ≠ j₀} → I → F) : ℝ≥0∞)⁻¹ := by rw [h1]
      · simp [ha]
    simp_rw [hinner]
    simp
  unfold linearCombSimDist
  rw [← hpair, PMF.map_comp]
  rfl

end ShamirCoupling

/-! ### Bivariate BGW `VSS-Share`, `VSS-Reconst`, and `Multiply` (Theorem 2, Appendix C.1) -/

section BGWPrimitives

variable {F Party : Type*} [Field F] [Fintype Party]

/-- A bivariate polynomial `B(x, y) = ∑_{a, b ≤ τ} B_{a,b} x^a y^b` of bi-degree `≤ (τ, τ)`
used in BGW `VSS-Share` (Appendix C.1 `main.tex:1407-1421`). -/
abbrev BivariatePoly (F : Type*) (τ : ℕ) : Type _ :=
  Fin (τ + 1) → Fin (τ + 1) → F

/-- Evaluation of a bivariate polynomial `B(x, y)`. -/
@[expose] def bivEval {τ : ℕ} (B : BivariatePoly F τ) (x y : F) : F :=
  ∑ a : Fin (τ + 1), ∑ b : Fin (τ + 1), B a b * x ^ (a : ℕ) * y ^ (b : ℕ)

/-- Row univariate polynomial `f_{y₀}(x) = B(x, y₀)` of degree `≤ τ`. -/
@[expose] noncomputable def bivRowPoly {τ : ℕ} (B : BivariatePoly F τ) (y₀ : F) :
    _root_.Polynomial F :=
  ∑ a : Fin (τ + 1), _root_.Polynomial.C (∑ b : Fin (τ + 1), B a b * y₀ ^ (b : ℕ)) *
    _root_.Polynomial.X ^ (a : ℕ)

/-- Column univariate polynomial `g_{x₀}(y) = B(x₀, y)` of degree `≤ τ`. -/
@[expose] noncomputable def bivColPoly {τ : ℕ} (B : BivariatePoly F τ) (x₀ : F) :
    _root_.Polynomial F :=
  ∑ b : Fin (τ + 1), _root_.Polynomial.C (∑ a : Fin (τ + 1), B a b * x₀ ^ (a : ℕ)) *
    _root_.Polynomial.X ^ (b : ℕ)

theorem bivEval_zero_zero {τ : ℕ} (B : BivariatePoly F τ) :
    bivEval B 0 0 = B 0 0 := by
  unfold bivEval
  rw [Finset.sum_eq_single (0 : Fin (τ + 1))]
  · rw [Finset.sum_eq_single (0 : Fin (τ + 1))]
    · simp
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [zero_pow hb0]
    · simp
  · intro a _ ha
    have ha0 : (a : ℕ) ≠ 0 := fun h ↦ ha (Fin.ext h)
    simp [zero_pow ha0]
  · simp

/-- Evaluating a bivariate polynomial `B(x, 0)` collapses to the `y = 0` row sum
`∑_a B_{a,0} x^a`. -/
theorem bivEval_zero_right {τ : ℕ} (B : BivariatePoly F τ) (x : F) :
    bivEval B x 0 = ∑ a : Fin (τ + 1), B a 0 * x ^ (a : ℕ) := by
  unfold bivEval
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin (τ + 1))]
  · simp
  · intro b _ hb
    rw [zero_pow (fun h0 ↦ hb (Fin.ext h0)), mul_zero]
  · simp

/-- Two bivariate polynomials have identical `y₀`-row polynomials whenever their `x^a` row
coefficients agree for every `a ≤ τ`. -/
theorem bivRowPoly_congr {τ : ℕ} {B₁ B₂ : BivariatePoly F τ} {y₀ : F}
    (h : ∀ a : Fin (τ + 1),
      ∑ b : Fin (τ + 1), B₁ a b * y₀ ^ (b : ℕ) =
      ∑ b : Fin (τ + 1), B₂ a b * y₀ ^ (b : ℕ)) :
    bivRowPoly B₁ y₀ = bivRowPoly B₂ y₀ := by
  unfold bivRowPoly
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h a]

/-- Two bivariate polynomials have identical `x₀`-column polynomials whenever their `y^b` column
coefficients agree for every `b ≤ τ`. -/
theorem bivColPoly_congr {τ : ℕ} {B₁ B₂ : BivariatePoly F τ} {x₀ : F}
    (h : ∀ b : Fin (τ + 1),
      ∑ a : Fin (τ + 1), B₁ a b * x₀ ^ (a : ℕ) =
      ∑ a : Fin (τ + 1), B₂ a b * x₀ ^ (a : ℕ)) :
    bivColPoly B₁ x₀ = bivColPoly B₂ x₀ := by
  unfold bivColPoly
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [h b]

theorem bivRowPoly_eval {τ : ℕ} (B : BivariatePoly F τ) (x y₀ : F) :
    (bivRowPoly B y₀).eval x = bivEval B x y₀ := by
  unfold bivRowPoly bivEval
  rw [← _root_.Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [_root_.Polynomial.coe_evalRingHom, _root_.Polynomial.eval_mul,
    _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

theorem bivColPoly_eval {τ : ℕ} (B : BivariatePoly F τ) (x₀ y : F) :
    (bivColPoly B x₀).eval y = bivEval B x₀ y := by
  unfold bivColPoly bivEval
  rw [← _root_.Polynomial.coe_evalRingHom, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [_root_.Polynomial.coe_evalRingHom, _root_.Polynomial.eval_mul,
    _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
    Finset.sum_mul]

/-- Pairwise consistency of BGW bivariate shares: `f_i(α_j) = g_j(α_i)` (`main.tex:1415`). -/
theorem bivRowPoly_eval_eq_bivColPoly_eval {τ : ℕ} (B : BivariatePoly F τ) (x y : F) :
    (bivRowPoly B y).eval x = (bivColPoly B x).eval y := by
  rw [bivRowPoly_eval, bivColPoly_eval]

theorem bivRowPoly_add {τ : ℕ} (B₁ B₂ : BivariatePoly F τ) (y₀ : F) :
    bivRowPoly (B₁ + B₂) y₀ = bivRowPoly B₁ y₀ + bivRowPoly B₂ y₀ := by
  unfold bivRowPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hinner : ∑ b : Fin (τ + 1), (B₁ + B₂) a b * y₀ ^ (b : ℕ) =
      (∑ b : Fin (τ + 1), B₁ a b * y₀ ^ (b : ℕ)) + ∑ b : Fin (τ + 1), B₂ a b * y₀ ^ (b : ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by simp [Pi.add_apply, add_mul]
  rw [hinner, map_add, add_mul]

theorem bivColPoly_add {τ : ℕ} (B₁ B₂ : BivariatePoly F τ) (x₀ : F) :
    bivColPoly (B₁ + B₂) x₀ = bivColPoly B₁ x₀ + bivColPoly B₂ x₀ := by
  unfold bivColPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hinner : ∑ a : Fin (τ + 1), (B₁ + B₂) a b * x₀ ^ (a : ℕ) =
      (∑ a : Fin (τ + 1), B₁ a b * x₀ ^ (a : ℕ)) + ∑ a : Fin (τ + 1), B₂ a b * x₀ ^ (a : ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by simp [Pi.add_apply, add_mul]
  rw [hinner, map_add, add_mul]

/-- Bivariate tail randomness (all `(a, b) ≠ (0, 0)` coefficients of `B`). -/
abbrev BivariateTail (F : Type*) (τ : ℕ) : Type _ :=
  {p : Fin (τ + 1) × Fin (τ + 1) // p ≠ (0, 0)} → F

/-- Assemble a bi-degree `≤ (τ, τ)` bivariate polynomial with secret `s = B(0, 0)` and tail `t`. -/
def mkBivariatePoly {τ : ℕ} (s : F) (t : BivariateTail F τ) : BivariatePoly F τ :=
  fun a b ↦ if h : (a, b) = (0, 0) then s else t ⟨(a, b), h⟩

/-- **Perfect Secrecy of BGW Bivariate `VSS-Share`** (Theorem 2 `\label{thm:bgw}`, Appendix C.1
`main.tex:1405-1421`): for any coalition `I` with `I.card ≤ params.threshold` and any two secrets
`s₀, s₁ : F`, the corrupt view `{(f_k, g_k)}_{k ∈ I}` of rows and columns of a uniform bivariate
polynomial with `B(0, 0) = s` is identically distributed for `s₀` and `s₁`. -/
theorem bivariateVss_viewDist_eq [Fintype F]
    (params : Params F Party) (I : Finset Party) (hI : I.card ≤ params.threshold)
    (s₀ s₁ : F) :
    (Cslib.Probability.PMF.uniformOfFintype (BivariateTail F params.threshold)).map
      (fun t (k : I) ↦
        (bivRowPoly (mkBivariatePoly s₀ t) (params.point k),
         bivColPoly (mkBivariatePoly s₀ t) (params.point k))) =
    (Cslib.Probability.PMF.uniformOfFintype (BivariateTail F params.threshold)).map
      (fun t (k : I) ↦
        (bivRowPoly (mkBivariatePoly s₁ t) (params.point k),
         bivColPoly (mkBivariatePoly s₁ t) (params.point k))) := by
  -- Annihilator polynomial `q(x) = ∏_{k ∈ I} (x - α_k)`: `deg q ≤ τ`, `q(0) ≠ 0`, `q(α_k) = 0`.
  let q : _root_.Polynomial F :=
    ∏ k ∈ I, (_root_.Polynomial.X - _root_.Polynomial.C (params.point k))
  have hq_deg : q.natDegree ≤ params.threshold := by
    calc q.natDegree
        ≤ ∑ k ∈ I, (_root_.Polynomial.X - _root_.Polynomial.C (params.point k)).natDegree :=
          _root_.Polynomial.natDegree_prod_le _ _
      _ = ∑ _k ∈ I, 1 := Finset.sum_congr rfl fun _ _ ↦ _root_.Polynomial.natDegree_X_sub_C _
      _ = I.card := by simp
      _ ≤ params.threshold := hI
  have hq0_ne : q.eval 0 ≠ 0 := by
    simp only [q, _root_.Polynomial.eval_prod, _root_.Polynomial.eval_sub,
      _root_.Polynomial.eval_X, _root_.Polynomial.eval_C, zero_sub]
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact neg_ne_zero.mpr (params.point_nonzero k)
  have hq_vanish : ∀ k ∈ I, q.eval (params.point k) = 0 := by
    intro k hk
    simp only [q, _root_.Polynomial.eval_prod, _root_.Polynomial.eval_sub,
      _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
    exact Finset.prod_eq_zero hk (sub_self _)
  have hq_repr : ∀ x : F,
      ∑ a : Fin (params.threshold + 1), q.coeff (a : ℕ) * x ^ (a : ℕ) = q.eval x := by
    intro x
    rw [_root_.Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hq_deg (Nat.lt_succ_self _))]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ q.coeff i * x ^ i) _
  -- Define bivariate shift `Δ_{a,b} = (s₀ - s₁) * q(0)⁻² * q_a * q_b`.
  let c : F := (s₀ - s₁) * (q.eval 0)⁻¹ * (q.eval 0)⁻¹
  let Δ : BivariatePoly F params.threshold := fun a b ↦ c * q.coeff (a : ℕ) * q.coeff (b : ℕ)
  have hΔ00 : Δ 0 0 = s₀ - s₁ := by
    have hcoeff0 : q.coeff 0 = q.eval 0 := _root_.Polynomial.coeff_zero_eq_eval_zero q
    simp only [Δ, c, Fin.val_zero, hcoeff0]
    field_simp [hq0_ne]
  have hΔ_row_zero : ∀ k ∈ I, bivRowPoly Δ (params.point k) = 0 := by
    intro k hk
    unfold bivRowPoly
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hinner : ∑ b : Fin (params.threshold + 1), Δ a b * (params.point k) ^ (b : ℕ) = 0 := by
      calc ∑ b : Fin (params.threshold + 1), Δ a b * (params.point k) ^ (b : ℕ)
          = (c * q.coeff (a : ℕ)) *
              ∑ b : Fin (params.threshold + 1), q.coeff (b : ℕ) * (params.point k) ^ (b : ℕ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ by simp [Δ]; ring
        _ = (c * q.coeff (a : ℕ)) * q.eval (params.point k) := by rw [hq_repr]
        _ = 0 := by rw [hq_vanish k hk, mul_zero]
    simp [hinner]
  have hΔ_col_zero : ∀ k ∈ I, bivColPoly Δ (params.point k) = 0 := by
    intro k hk
    unfold bivColPoly
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hinner : ∑ a : Fin (params.threshold + 1), Δ a b * (params.point k) ^ (a : ℕ) = 0 := by
      calc ∑ a : Fin (params.threshold + 1), Δ a b * (params.point k) ^ (a : ℕ)
          = (c * q.coeff (b : ℕ)) *
              ∑ a : Fin (params.threshold + 1), q.coeff (a : ℕ) * (params.point k) ^ (a : ℕ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ by simp [Δ]; ring
        _ = (c * q.coeff (b : ℕ)) * q.eval (params.point k) := by rw [hq_repr]
        _ = 0 := by rw [hq_vanish k hk, mul_zero]
    simp [hinner]
  let δ : BivariateTail F params.threshold := fun p ↦ -Δ p.1.1 p.1.2
  have hshift : ∀ t : BivariateTail F params.threshold,
      mkBivariatePoly s₀ t = mkBivariatePoly s₁ (t + δ) + Δ := by
    intro t
    funext a b
    by_cases h : (a, b) = (0, 0)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp only [mkBivariatePoly, ↓reduceDIte, Pi.add_apply, hΔ00]
      ring
    · simp only [mkBivariatePoly, h, ↓reduceDIte, Pi.add_apply, δ]
      ring
  have hview_eq : ∀ t : BivariateTail F params.threshold,
      (fun k : I ↦
        (bivRowPoly (mkBivariatePoly s₀ t) (params.point k),
         bivColPoly (mkBivariatePoly s₀ t) (params.point k))) =
      (fun k : I ↦
        (bivRowPoly (mkBivariatePoly s₁ (t + δ)) (params.point k),
         bivColPoly (mkBivariatePoly s₁ (t + δ)) (params.point k))) := by
    intro t
    funext k
    rw [hshift t, bivRowPoly_add, bivColPoly_add, hΔ_row_zero k.1 k.2, hΔ_col_zero k.1 k.2,
      add_zero, add_zero]
  calc (Cslib.Probability.PMF.uniformOfFintype (BivariateTail F params.threshold)).map
        (fun t (k : I) ↦
          (bivRowPoly (mkBivariatePoly s₀ t) (params.point k),
           bivColPoly (mkBivariatePoly s₀ t) (params.point k)))
      = (Cslib.Probability.PMF.uniformOfFintype (BivariateTail F params.threshold)).map
          (fun t (k : I) ↦
            (bivRowPoly (mkBivariatePoly s₁ (t + δ)) (params.point k),
             bivColPoly (mkBivariatePoly s₁ (t + δ)) (params.point k))) := by
          congr 1
          exact funext hview_eq
    _ = ((Cslib.Probability.PMF.uniformOfFintype (BivariateTail F params.threshold)).map
          (Equiv.addRight δ)).map
          (fun t (k : I) ↦
            (bivRowPoly (mkBivariatePoly s₁ t) (params.point k),
             bivColPoly (mkBivariatePoly s₁ t) (params.point k))) := by
          rw [PMF.map_comp]
          rfl
    _ = _ := by rw [Cslib.Probability.PMF.uniformOfFintype_map_equiv]

private theorem natDegree_le_of_degree_lt_succ {p : _root_.Polynomial F} {t : ℕ}
    (h : p.degree < t + 1) : p.natDegree ≤ t := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hlt : p.natDegree < t + 1 :=
      (_root_.Polynomial.natDegree_lt_iff_degree_lt hp).mpr (by exact_mod_cast h)
    omega

/-- **Bivariate Binding / Verifiability of BGW `VSS-Share`** (Appendix C.1 `main.tex:1413-1421`):
if a set `H` of at least `τ + 1` consistent parties holds degree-`≤ τ` row/column polynomial pairs
`(f_i, g_i)` satisfying pairwise consistency `f_i(α_j) = g_j(α_i)` and `g_i(α_j) = f_j(α_i)` for
all `i, j ∈ H`, then there exists a **unique** bivariate polynomial `B` of bi-degree `≤ (τ, τ)`
matching every honest party's `(f_i, g_i)`, and the honest shares `f_i(0)` lie on the single
degree-`≤ τ` univariate sharing polynomial `bivColPoly B 0` with constant term `B 0 0`. -/
theorem bivariateVss_binding (params : Params F Party)
    {H : Finset Party} (hH : params.threshold + 1 ≤ H.card)
    (f g : Party → _root_.Polynomial F)
    (hf_deg : ∀ i ∈ H, (f i).degree < params.threshold + 1)
    (hg_deg : ∀ i ∈ H, (g i).degree < params.threshold + 1)
    (hcons : ∀ i ∈ H, ∀ j ∈ H,
      (f i).eval (params.point j) = (g j).eval (params.point i) ∧
      (g i).eval (params.point j) = (f j).eval (params.point i)) :
    ∃! B : BivariatePoly F params.threshold,
      ∀ i ∈ H, bivRowPoly B (params.point i) = f i ∧ bivColPoly B (params.point i) = g i := by
  classical
  -- Choose a subset `S ⊆ H` of exact size `τ + 1`.
  obtain ⟨S, hSH, hScard⟩ := Finset.exists_subset_card_eq hH
  have hSinj : Set.InjOn params.point (S : Set Party) := fun a _ b _ h ↦ params.point_injective h
  -- For each `a : Fin (τ + 1)`, interpolate the `x^a`-coefficient of `f_i` across `i ∈ S`.
  let colA : Fin (params.threshold + 1) → _root_.Polynomial F := fun a ↦
    Lagrange.interpolate S params.point (fun i ↦ (f i).coeff (a : ℕ))
  have hcolA_deg : ∀ a : Fin (params.threshold + 1),
      (colA a).degree < params.threshold + 1 := fun a ↦ by
    have hlt := Lagrange.degree_interpolate_lt (fun i ↦ (f i).coeff (a : ℕ)) hSinj
    rw [hScard] at hlt
    exact hlt
  have hcolA_natDeg : ∀ a : Fin (params.threshold + 1), (colA a).natDegree ≤ params.threshold :=
    fun a ↦ natDegree_le_of_degree_lt_succ (hcolA_deg a)
  let B : BivariatePoly F params.threshold := fun a b ↦ (colA a).coeff (b : ℕ)
  have hrow_deg : ∀ (B' : BivariatePoly F params.threshold) (y : F),
      (bivRowPoly B' y).degree < params.threshold + 1 := by
    intro B' y
    refine (_root_.Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro a _
    calc (_root_.Polynomial.C (∑ b, B' a b * y ^ (b : ℕ)) *
            _root_.Polynomial.X ^ (a : ℕ)).degree
        ≤ (_root_.Polynomial.C (∑ b, B' a b * y ^ (b : ℕ))).degree +
            (_root_.Polynomial.X ^ (a : ℕ)).degree := _root_.Polynomial.degree_mul_le _ _
      _ ≤ 0 + (a : ℕ) := by
            rw [_root_.Polynomial.degree_X_pow]
            exact add_le_add_left _root_.Polynomial.degree_C_le _
      _ < params.threshold + 1 := by
            rw [zero_add]
            exact_mod_cast a.2
  have hcol_deg : ∀ (B' : BivariatePoly F params.threshold) (x : F),
      (bivColPoly B' x).degree < params.threshold + 1 := by
    intro B' x
    refine (_root_.Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro b _
    calc (_root_.Polynomial.C (∑ a, B' a b * x ^ (a : ℕ)) *
            _root_.Polynomial.X ^ (b : ℕ)).degree
        ≤ (_root_.Polynomial.C (∑ a, B' a b * x ^ (a : ℕ))).degree +
            (_root_.Polynomial.X ^ (b : ℕ)).degree := _root_.Polynomial.degree_mul_le _ _
      _ ≤ 0 + (b : ℕ) := by
            rw [_root_.Polynomial.degree_X_pow]
            exact add_le_add_left _root_.Polynomial.degree_C_le _
      _ < params.threshold + 1 := by
            rw [zero_add]
            exact_mod_cast b.2
  have hpoly_eq_of_eval : ∀ {p q : _root_.Polynomial F},
      p.degree < params.threshold + 1 → q.degree < params.threshold + 1 →
      (∀ i ∈ S, p.eval (params.point i) = q.eval (params.point i)) → p = q := by
    intro p q hp hq hev
    have hdiff : (p - q).degree < params.threshold + 1 :=
      (_root_.Polynomial.degree_sub_le p q).trans_lt (max_lt hp hq)
    by_contra hne
    have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
    have hroots : S.image params.point ⊆ (p - q).roots.toFinset := by
      intro y hy
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, _root_.Polynomial.mem_roots hsub_ne, _root_.Polynomial.IsRoot.def,
        _root_.Polynomial.eval_sub, hev i hiS, sub_self]
    have hcard_le : (S.image params.point).card ≤ (p - q).natDegree := by
      calc (S.image params.point).card
          ≤ (p - q).roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
        _ ≤ (p - q).natDegree := _root_.Polynomial.card_roots' _
    rw [Finset.card_image_of_injOn hSinj, hScard] at hcard_le
    have hnat_lt : (p - q).natDegree < params.threshold + 1 :=
      _root_.Polynomial.natDegree_lt_iff_degree_lt hsub_ne |>.mpr (by exact_mod_cast hdiff)
    omega
  -- Step 1: On `i ∈ S`, `bivRowPoly B (α_i) = f_i`.
  have hrow_S : ∀ i ∈ S, bivRowPoly B (params.point i) = f i := by
    intro i hiS
    have hf_nat : (f i).natDegree ≤ params.threshold :=
      natDegree_le_of_degree_lt_succ (hf_deg i (hSH hiS))
    ext d
    by_cases hd : d < params.threshold + 1
    · let a : Fin (params.threshold + 1) := ⟨d, hd⟩
      have hcoeff_row : (bivRowPoly B (params.point i)).coeff d =
          ∑ b : Fin (params.threshold + 1), B a b * (params.point i) ^ (b : ℕ) := by
        unfold bivRowPoly
        rw [← _root_.Polynomial.lcoeff_apply (R := F), map_sum]
        rw [Finset.sum_eq_single a]
        · rw [_root_.Polynomial.lcoeff_apply, _root_.Polynomial.coeff_C_mul_X_pow]
          simp [a]
        · intro a' _ ha'
          rw [_root_.Polynomial.lcoeff_apply, _root_.Polynomial.coeff_C_mul_X_pow]
          have : d ≠ (a' : ℕ) := fun h ↦ ha' (Fin.ext h.symm)
          simp [this]
        · simp
      rw [hcoeff_row]
      have hev_colA : ∑ b : Fin (params.threshold + 1), B a b * (params.point i) ^ (b : ℕ) =
          (colA a).eval (params.point i) := by
        rw [_root_.Polynomial.eval_eq_sum_range'
          (lt_of_le_of_lt (hcolA_natDeg a) (Nat.lt_succ_self _))]
        exact Fin.sum_univ_eq_sum_range (fun j ↦ (colA a).coeff j * (params.point i) ^ j) _
      rw [hev_colA]
      exact Lagrange.eval_interpolate_at_node (fun j ↦ (f j).coeff (a : ℕ)) hSinj hiS
    · have h1 : (bivRowPoly B (params.point i)).coeff d = 0 := by
        apply _root_.Polynomial.coeff_eq_zero_of_degree_lt
        exact (hrow_deg B (params.point i)).trans_le (by exact_mod_cast Nat.le_of_not_lt hd)
      have h2 : (f i).coeff d = 0 :=
        _root_.Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h2]
  -- Step 2: For every `j ∈ H`, `bivColPoly B (α_j) = g_j` (agrees with `g_j` on all `i ∈ S`).
  have hcol_H : ∀ j ∈ H, bivColPoly B (params.point j) = g j := by
    intro j hjH
    apply hpoly_eq_of_eval (hcol_deg B _) (hg_deg j hjH)
    intro i hiS
    rw [← bivRowPoly_eval_eq_bivColPoly_eval, hrow_S i hiS, (hcons i (hSH hiS) j hjH).1]
  -- Step 3: For every `i ∈ H`, `bivRowPoly B (α_i) = f_i` (agrees with `f_i` on all `j ∈ S`).
  have hrow_H : ∀ i ∈ H, bivRowPoly B (params.point i) = f i := by
    intro i hiH
    apply hpoly_eq_of_eval (hrow_deg B _) (hf_deg i hiH)
    intro j hjS
    rw [bivRowPoly_eval_eq_bivColPoly_eval, hcol_H j (hSH hjS), (hcons i hiH j (hSH hjS)).1.symm]
  -- Step 4: Uniqueness of `B`.
  refine ⟨B, fun i hiH ↦ ⟨hrow_H i hiH, hcol_H i hiH⟩, ?_⟩
  intro B' hB'
  have hrow_eq : ∀ i ∈ S, bivRowPoly B' (params.point i) = bivRowPoly B (params.point i) :=
    fun i hiS ↦ (hB' i (hSH hiS)).1.trans (hrow_H i (hSH hiS)).symm
  funext a b
  have hpoly_a :
      (∑ b' : Fin (params.threshold + 1), _root_.Polynomial.C (B' a b') *
          _root_.Polynomial.X ^ (b' : ℕ)) =
      (∑ b' : Fin (params.threshold + 1), _root_.Polynomial.C (B a b') *
          _root_.Polynomial.X ^ (b' : ℕ)) := by
    have hdeg_p : ∀ M : BivariatePoly F params.threshold,
        (∑ b' : Fin (params.threshold + 1), _root_.Polynomial.C (M a b') *
          _root_.Polynomial.X ^ (b' : ℕ)).degree < (params.threshold : WithBot ℕ) + 1 := by
      intro M
      refine (_root_.Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro b' _
      calc (_root_.Polynomial.C (M a b') * _root_.Polynomial.X ^ (b' : ℕ)).degree
          ≤ (_root_.Polynomial.C (M a b')).degree + (_root_.Polynomial.X ^ (b' : ℕ)).degree :=
            _root_.Polynomial.degree_mul_le _ _
        _ ≤ 0 + (b' : ℕ) := by
            rw [_root_.Polynomial.degree_X_pow]
            exact add_le_add_left _root_.Polynomial.degree_C_le _
        _ < (params.threshold : WithBot ℕ) + 1 := by
            rw [zero_add]
            exact_mod_cast b'.2
    apply hpoly_eq_of_eval (hdeg_p B') (hdeg_p B)
    intro i hiS
    have hcoeff := congrArg (fun p : _root_.Polynomial F ↦ p.coeff (a : ℕ)) (hrow_eq i hiS)
    have hrow_coeff : ∀ M : BivariatePoly F params.threshold,
        (bivRowPoly M (params.point i)).coeff (a : ℕ) =
          (∑ b' : Fin (params.threshold + 1), _root_.Polynomial.C (M a b') *
            _root_.Polynomial.X ^ (b' : ℕ)).eval (params.point i) := by
      intro M
      rw [← _root_.Polynomial.coe_evalRingHom, map_sum]
      simp only [_root_.Polynomial.coe_evalRingHom, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X]
      unfold bivRowPoly
      rw [← _root_.Polynomial.lcoeff_apply (R := F), map_sum, Finset.sum_eq_single a]
      · rw [_root_.Polynomial.lcoeff_apply, _root_.Polynomial.coeff_C_mul_X_pow]
        simp
      · intro a' _ ha'
        rw [_root_.Polynomial.lcoeff_apply, _root_.Polynomial.coeff_C_mul_X_pow]
        have : (a : ℕ) ≠ (a' : ℕ) := fun h ↦ ha' (Fin.ext h.symm)
        simp [this]
      · simp
    rw [← hrow_coeff B', ← hrow_coeff B]
    exact hcoeff
  have hcb := congrArg (fun p : _root_.Polynomial F ↦ p.coeff (b : ℕ)) hpoly_a
  have hsum_coeff : ∀ M : BivariatePoly F params.threshold,
      (∑ b' : Fin (params.threshold + 1), _root_.Polynomial.C (M a b') *
        _root_.Polynomial.X ^ (b' : ℕ)).coeff (b : ℕ) = M a b := by
    intro M
    rw [← _root_.Polynomial.lcoeff_apply (R := F), map_sum, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      rw [_root_.Polynomial.lcoeff_apply, _root_.Polynomial.coeff_C_mul_X_pow]
      have : (b : ℕ) ≠ (b' : ℕ) := fun h ↦ hb' (Fin.ext h.symm)
      simp [this]
    · simp
  rwa [hsum_coeff B', hsum_coeff B] at hcb

/-- **Reed–Solomon polynomial uniqueness for BGW `VSS-Reconst`** (`main.tex:540-543`, Theorem 2):
whenever `3 * params.threshold < Fintype.card Party`, any received share vector `received` within
Hamming distance `≤ τ` of two degree-`≤ τ` polynomials forces `p₁ = p₂`. -/
theorem vssReconst_poly_unique_of_hammingDist [DecidableEq F]
    (params : Params F Party) (h3t : 3 * params.threshold < Fintype.card Party)
    {received : Party → F} {p₁ p₂ : _root_.Polynomial F}
    (hp₁ : p₁.degree < params.threshold + 1) (hp₂ : p₂.degree < params.threshold + 1)
    (hd₁ : hammingDist received (fun i ↦ p₁.eval (params.point i)) ≤ params.threshold)
    (hd₂ : hammingDist received (fun i ↦ p₂.eval (params.point i)) ≤ params.threshold) :
    p₁ = p₂ := by
  classical
  have heq_cw : (fun i ↦ p₁.eval (params.point i)) = (fun i ↦ p₂.eval (params.point i)) :=
    Cslib.Code.eq_of_hammingDist_le_reedSolomon params.point_injective
      (e := params.threshold) (k := params.threshold + 1) (by omega)
      (Cslib.Code.eval_mem_reedSolomon params.point hp₁)
      (Cslib.Code.eval_mem_reedSolomon params.point hp₂) hd₁ hd₂
  by_contra hne
  have hsub_ne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (p₁ - p₂).degree < (params.threshold : WithBot ℕ) + 1 :=
    (_root_.Polynomial.degree_sub_le p₁ p₂).trans_lt (max_lt hp₁ hp₂)
  have hnat_le : (p₁ - p₂).natDegree ≤ params.threshold := by
    have hlt : ((p₁ - p₂).natDegree : WithBot ℕ) < (params.threshold + 1 : ℕ) := by
      simpa [_root_.Polynomial.degree_eq_natDegree hsub_ne] using hsub_deg
    have hlt' : (p₁ - p₂).natDegree < params.threshold + 1 := by exact_mod_cast hlt
    omega
  have hpts_sub : Finset.univ.image params.point ⊆ (p₁ - p₂).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, _root_.Polynomial.mem_roots hsub_ne, _root_.Polynomial.IsRoot,
      _root_.Polynomial.eval_sub, congrFun heq_cw i, sub_self]
  have hcard : Fintype.card Party ≤ (p₁ - p₂).natDegree := by
    calc Fintype.card Party
        = (Finset.univ.image params.point).card := by
            rw [Finset.card_image_of_injective _ params.point_injective, Finset.card_univ]
      _ ≤ (p₁ - p₂).roots.toFinset.card := Finset.card_le_card hpts_sub
      _ ≤ (p₁ - p₂).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p₁ - p₂).natDegree := _root_.Polynomial.card_roots' _
  omega

/-- **Reed–Solomon unique decoding for BGW `VSS-Reconst`** (`main.tex:540-543`, Theorem 2):
whenever `3 * params.threshold < Fintype.card Party` (`m ≥ 3 τ + 1`), any received share vector
`received : Party → F` agreeing with a degree-`≤ τ` sharing polynomial `p` outside a corrupt set
of size `≤ τ` uniquely determines `p` (and hence the secret `p.eval 0`). Directly invokes
`Cslib.Code.eq_of_hammingDist_le_reedSolomon`. -/
theorem vssReconst_unique_of_hammingDist [DecidableEq F]
    (params : Params F Party) (h3t : 3 * params.threshold < Fintype.card Party)
    {received : Party → F} {p₁ p₂ : _root_.Polynomial F}
    (hp₁ : p₁.degree < params.threshold + 1) (hp₂ : p₂.degree < params.threshold + 1)
    (hd₁ : hammingDist received (fun i ↦ p₁.eval (params.point i)) ≤ params.threshold)
    (hd₂ : hammingDist received (fun i ↦ p₂.eval (params.point i)) ≤ params.threshold) :
    p₁.eval 0 = p₂.eval 0 :=
  congrArg (·.eval 0) (vssReconst_poly_unique_of_hammingDist params h3t hp₁ hp₂ hd₁ hd₂)

end BGWPrimitives

section BGWMultiplication

/-- Direct bridge to `Cslib.Crypto.Protocols.MPC.BGW`: BGW multiplication / degree reduction
correctly recovers `a * b` under `2 * params.threshold < m` (in particular under `4 * τ < m`). -/
theorem bgwMultiply_correct {F : Type} [Field F] [Fintype F] {m : ℕ} (params : Params F (Fin m))
    (h2t : 2 * params.threshold < m) (r₁ r₂ : Randomness params) (a b : F)
    {res} (hres : res ∈ ((Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReductionProtocol params).evalWith
      Cslib.Crypto.Protocols.MPC.noOracleWorld
      (fun i ↦ (share params r₁ a i, share params r₂ b i))).support)
    {s : Finset (Fin m)} (hs : authorized params s) :
    reconstruct params s (fun i : s ↦ res.2 i) = a * b :=
  Cslib.Crypto.Protocols.MPC.BGW.reconstruct_output_bgwDegreeReductionProtocol_eq_mul
    params h2t r₁ r₂ a b hres hs

/-- Direct bridge to `Cslib.Crypto.Protocols.MPC.BGW`: BGW degree reduction is perfectly private
against any coalition `I` of size `I.card ≤ params.threshold`. -/
theorem bgwMultiply_private {F : Type} [Field F] [Fintype F] {m : ℕ} (params : Params F (Fin m))
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold) (uv : Fin m → F × F) :
    ((Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReductionProtocol params).evalWith
      Cslib.Crypto.Protocols.MPC.noOracleWorld uv).map (fun r ↦ I.restrict r.1) =
    (Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReductionViewSim params I (I.restrict uv)).eval :=
  Cslib.Crypto.Protocols.MPC.BGW.map_restrict_evalWith_bgwDegreeReductionProtocol params I hI uv

end BGWMultiplication

/-! ### Protocol 1 Bit-Domain Check, Protocol 2 `Reshare`, and Protocol 3 `BroadcastDown` -/

section GiskardSubprotocols

variable {F : Type*} [Field F]

/-- Degree-2 bit-domain check polynomial `b * (1 - b)` evaluated in `InputShare`
(Protocol 1 step 3, `main.tex:882, 1462`). -/
@[expose] def bitDomainCheck (b : F) : F := b * (1 - b)

theorem bitDomainCheck_eq_zero_iff (b : F) :
    bitDomainCheck b = 0 ↔ b = 0 ∨ b = 1 := by
  unfold bitDomainCheck
  rw [mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.imp id Eq.symm, fun h ↦ h.imp id Eq.symm⟩

theorem bitDomainCheck_zero : bitDomainCheck (0 : F) = 0 :=
  (bitDomainCheck_eq_zero_iff (0 : F)).mpr (Or.inl rfl)

theorem bitDomainCheck_one : bitDomainCheck (1 : F) = 0 :=
  (bitDomainCheck_eq_zero_iff (1 : F)).mpr (Or.inr rfl)

/-- Validated bit after Protocol 1 step 3 (`main.tex:1462-1463`): accepted if `b * (1 - b) = 0`,
otherwise replaced with `0`. -/
@[expose] noncomputable def validatedBit (b : F) : F :=
  by
    classical
    exact if bitDomainCheck b = 0 then b else 0

theorem validatedBit_of_check_eq_zero {b : F} (h : bitDomainCheck b = 0) :
    validatedBit b = b := by
  classical
  unfold validatedBit
  simp [h]

theorem validatedBit_of_check_ne_zero {b : F} (h : bitDomainCheck b ≠ 0) :
    validatedBit b = 0 := by
  classical
  unfold validatedBit
  simp [h]

/-- Natural-number value `{0, 1}` represented by a validated bit. -/
noncomputable def validatedBitNat (b : F) : ℕ :=
  by
    classical
    exact if b = 1 then 1 else 0

theorem validatedBit_eq_zero_or_one (b : F) :
    validatedBit b = 0 ∨ validatedBit b = 1 := by
  classical
  unfold validatedBit
  split_ifs with h
  · exact (bitDomainCheck_eq_zero_iff b).mp h
  · exact Or.inl rfl

theorem validatedBit_cast_eq (b : F) :
    (validatedBitNat (validatedBit b) : F) = validatedBit b := by
  classical
  rcases validatedBit_eq_zero_or_one b with h | h
  · rw [h, validatedBitNat]
    simp
  · rw [h, validatedBitNat]
    simp

/-- Soundness of the bit-domain check (`main.tex:884`): the natural-number Byzantine count
`C_B = ∑_{j ∈ A} validatedBitNat (validatedBit (b_j))` contributed by any corrupt leaf set `A`
of size `A.card ≤ f` satisfies `C_B ≤ f`. -/
theorem validatedBit_count_le {n f : ℕ} {A : Finset (Fin n)} (hA : A.card ≤ f) (b : Fin n → F) :
    ∑ j ∈ A, validatedBitNat (validatedBit (b j)) ≤ f := by
  classical
  calc ∑ j ∈ A, validatedBitNat (validatedBit (b j))
      ≤ ∑ _j ∈ A, 1 := Finset.sum_le_sum fun j _ ↦ by
          unfold validatedBitNat
          split_ifs <;> omega
    _ = A.card := by simp
    _ ≤ f := hA

/-- Protocol 2 (`\label{alg:reshare-bgw}`, Eq. (3) `main.tex:897-902, 1474-1496`):
recombined parent polynomial `f'(X) = ∑_{i ∈ C_ch} λ_i · g_i(X)` where `λ_i` are the Lagrange
weights at `0` for child committee `params_ch` and `g_i` is child `i`'s degree-`≤ τ` sub-sharing
polynomial. -/
noncomputable def resharePoly {Child : Type*} [Fintype Child]
    (params_ch : Params F Child) (g : Child → _root_.Polynomial F) : _root_.Polynomial F :=
  ∑ i : Child, _root_.Polynomial.C (Polynomial.lagrangeWeightAtZero params_ch.point i) * g i

/-- Eq. `\eqref{eq:reshare-recombine}` (`main.tex:898, 1493`): evaluating `resharePoly` at parent
party `r`'s point `ω_r` equals the local linear combination `∑_i λ_i · g_i(ω_r)`. -/
theorem resharePoly_eval {Child : Type*} [Fintype Child]
    (params_ch : Params F Child) (g : Child → _root_.Polynomial F) (ω : F) :
    (resharePoly params_ch g).eval ω =
      ∑ i : Child, Polynomial.lagrangeWeightAtZero params_ch.point i * (g i).eval ω := by
  unfold resharePoly
  rw [← _root_.Polynomial.coe_evalRingHom, map_sum]
  simp [_root_.Polynomial.coe_evalRingHom]

/-- Degree preservation of `Reshare`: if each child sub-sharing polynomial `g_i` has degree
`< τ + 1`, then the recombined parent polynomial `f'` has degree `< τ + 1`. -/
theorem resharePoly_degree_lt {Child : Type*} [Fintype Child] {τ : ℕ}
    (params_ch : Params F Child) (g : Child → _root_.Polynomial F)
    (hg : ∀ i, (g i).degree < (τ : WithBot ℕ) + 1) :
    (resharePoly params_ch g).degree < (τ : WithBot ℕ) + 1 := by
  refine (_root_.Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  calc (_root_.Polynomial.C (Polynomial.lagrangeWeightAtZero params_ch.point i) * g i).degree
      ≤ (_root_.Polynomial.C (Polynomial.lagrangeWeightAtZero params_ch.point i)).degree +
          (g i).degree := _root_.Polynomial.degree_mul_le _ _
    _ ≤ 0 + (g i).degree := add_le_add_left _root_.Polynomial.degree_C_le _
    _ < (τ : WithBot ℕ) + 1 := by rw [zero_add]; exact hg i

/-- Secret preservation of `Reshare` (`main.tex:902, 1481`): if `f` has degree `< |Child|` and
each `g_i(0) = f(α_i)`, then `f'(0) = f(0)`. -/
theorem resharePoly_eval_zero {Child : Type*} [Fintype Child]
    (params_ch : Params F Child) (f : _root_.Polynomial F)
    (hf : f.degree < Fintype.card Child) (g : Child → _root_.Polynomial F)
    (hg0 : ∀ i, (g i).eval 0 = f.eval (params_ch.point i)) :
    (resharePoly params_ch g).eval 0 = f.eval 0 := by
  rw [resharePoly_eval]
  simp_rw [hg0, mul_comm (Polynomial.lagrangeWeightAtZero params_ch.point _)]
  rw [← Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero,
    Polynomial.reconstruct_eq_constantCoeff_of_eval_eq params_ch.point_injective hf,
    _root_.Polynomial.constantCoeff_apply, _root_.Polynomial.coeff_zero_eq_eval_zero]

/-- Freshness & perfect simulation of `Reshare`: for any child committee `params_ch`, parent
committee `params_pa`, corrupt parent subset `I_pa` with `I_pa.card ≤ params_pa.threshold`, and
any honest child `i₀ : Child`, the joint distribution of `(corrupt parent sub-shares, all
recombined parent shares)` depends **only** on the secret `f(0)` (and is fresh and uniform). -/
theorem reshare_joint_dist_eq [Fintype F] {Child Parent : Type*}
    [Fintype Child] [DecidableEq Child] [Fintype Parent] [DecidableEq Parent]
    (params_ch : Params F Child) (params_pa : Params F Parent)
    (I_pa : Finset Parent) (hI : I_pa.card ≤ params_pa.threshold)
    (i₀ : Child) (r_ch : Randomness params_ch) (secret : F) :
    let σ : Child → F := share params_ch r_ch secret
    let lam : Child → F := Polynomial.lagrangeWeightAtZero params_ch.point
    (Cslib.Probability.PMF.uniformOfFintype (Child → Randomness params_pa)).map (fun r_sub ↦
      (fun i (p : I_pa) ↦ share params_pa (r_sub i) (σ i) p,
       fun p : Parent ↦ ∑ i : Child, lam i * share params_pa (r_sub i) (σ i) p)) =
      linearCombSimDist params_pa I_pa i₀ lam σ := by
  intro σ lam
  have hlam₀ : lam i₀ ≠ 0 :=
    Polynomial.lagrangeWeightAtZero_ne_zero params_ch.point_injective params_ch.point_nonzero i₀
  exact shamir_linearComb_joint_dist_eq params_pa I_pa hI i₀ lam σ hlam₀

/-- Protocol 3 (`\label{alg:downward-broadcast}`, `main.tex:1498-1510`): majority vote over `m`
received parent messages, returning `some v` if `v` appears with multiplicity `> m / 2` and
`none` otherwise. -/
noncomputable def majorityVote {α : Type*} {m : ℕ} (vals : Fin m → α) : Option α :=
  by
    classical
    exact if h : ∃ v : α, m / 2 < (Finset.univ.filter fun r : Fin m ↦ vals r = v).card then
      some (Classical.choose h)
    else
      none

/-- Uniqueness & correctness of Protocol 3 (`Broadcast Down`, `main.tex:1498-1510`): if fewer than
`m / 2` parents are corrupt (`2 * F_pa.card < m`, in particular under `4 * F_pa.card < m`) and
every honest parent sends `v`, then `majorityVote` uniquely outputs `some v`. -/
theorem broadcastDown_correct {α : Type*} {m : ℕ} {F_pa : Finset (Fin m)}
    (hF : 2 * F_pa.card < m) {v : α} {vals : Fin m → α}
    (hhon : ∀ r ∉ F_pa, vals r = v) :
    majorityVote vals = some v := by
  classical
  have hv_count : m / 2 < (Finset.univ.filter fun r : Fin m ↦ vals r = v).card := by
    have hsub : Finset.univ \ F_pa ⊆ Finset.univ.filter fun r : Fin m ↦ vals r = v := by
      intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hhon r (Finset.mem_sdiff.mp hr).2⟩
    have hcard : m - F_pa.card ≤ (Finset.univ.filter fun r : Fin m ↦ vals r = v).card := by
      calc m - F_pa.card
          = (Finset.univ \ F_pa).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin]
        _ ≤ _ := Finset.card_le_card hsub
    omega
  have hex : ∃ w : α, m / 2 < (Finset.univ.filter fun r : Fin m ↦ vals r = w).card := ⟨v, hv_count⟩
  unfold majorityVote
  rw [dite_eq_left hex]
  congr 1
  set w := Classical.choose hex
  have hw_count : m / 2 < (Finset.univ.filter fun r : Fin m ↦ vals r = w).card :=
    Classical.choose_spec hex
  by_contra hne
  have hdisj : Disjoint (Finset.univ.filter fun r : Fin m ↦ vals r = w)
      (Finset.univ.filter fun r : Fin m ↦ vals r = v) := by
    rw [Finset.disjoint_filter]
    intro r _ h1 h2
    exact hne (h1.symm.trans h2)
  have hsum_le : (Finset.univ.filter fun r : Fin m ↦ vals r = w).card +
      (Finset.univ.filter fun r : Fin m ↦ vals r = v).card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa only [Fintype.card_fin] using Finset.card_le_univ
      ((Finset.univ.filter fun r : Fin m ↦ vals r = w) ∪
        Finset.univ.filter fun r : Fin m ↦ vals r = v)
  omega

/-- Multi-level tree downward broadcast along a root-to-leaf path of length `L`: every honest party
at every level along a path of committees with `< m / 2` corruptions receives the exact root
value `v`. -/
theorem treeBroadcastDown_correct {α : Type*} {m L : ℕ}
    (corrupt : Fin (L + 1) → Finset (Fin m))
    (hF : ∀ ℓ, 2 * (corrupt ℓ).card < m)
    (v : α)
    (state : Fin (L + 1) → Fin m → α)
    (hroot : ∀ r ∉ corrupt 0, state 0 r = v)
    (hstep : ∀ (ℓ : Fin L) (msg : Fin m → Fin m → α),
      (∀ src ∉ corrupt ℓ.castSucc, ∀ dst, msg src dst = state ℓ.castSucc src) →
      ∀ dst ∉ corrupt ℓ.succ, majorityVote (fun src ↦ msg src dst) = some (state ℓ.succ dst))
    (msgs : (ℓ : Fin L) → Fin m → Fin m → α)
    (hmsgs : ∀ (ℓ : Fin L) (src : Fin m), src ∉ corrupt ℓ.castSucc →
      ∀ dst, msgs ℓ src dst = state ℓ.castSucc src) :
    ∀ (ℓ : Fin (L + 1)) (r : Fin m), r ∉ corrupt ℓ → state ℓ r = v := by
  intro ℓ
  induction ℓ using Fin.induction with
  | zero => exact hroot
  | succ ℓ ih =>
    intro r hr
    have hmaj : majorityVote (fun src ↦ msgs ℓ src r) = some v :=
      broadcastDown_correct (hF ℓ.castSucc) fun src hsrc ↦
        (hmsgs ℓ src hsrc r).trans (ih src hsrc)
    have hrec := hstep ℓ (msgs ℓ) (hmsgs ℓ) r hr
    rw [hmaj] at hrec
    exact (Option.some.inj hrec).symm

end GiskardSubprotocols

end Papers.arxiv_2606_19129

