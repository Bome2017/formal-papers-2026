module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "An $Ω((\log n/\log\log
   n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures", arXiv:2603.25914,
   https://arxiv.org/abs/2603.25914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25914.InfoTheory
public import Papers.arxiv_2603_25914.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2.5-Round Multiphase Communication Lower Bound and Main Theorem (Section 3.2 of arXiv:2603.25914)

Formalizes Section 3.2 (`main.tex` lines 988–1288) and the Main Theorem (`thm:main_informal`,
lines 293–296 and 807–810):

* `claim_advantage` (`cl:advantage`): lower-bounds `𝔼_Z[|𝔼_{(S_Q, X)|Z}[f(S_Q, X)]|]` by the
  protocol advantage.
* `claim_mutual_info_s_q` (`cl:mutual_info_s_I`): direct-sum bound
  `I(S_Q; Φ(U), A_{Q_all}, S_{<Q}, Q) ≤ |Φ(U)|/m + |A_q|`.
* `lemma_min_entropy_s_q` (`lem:min_entropy_s_i`): extraction of good events `E_Q^1, E_Q^2`
  yielding `H_∞(S_Q | W, E_Q = 1) ≥ H_∞(S) - 2 B / α²` with `Pr[E_Q = 1] ≥ (1 - α)²`.
* `lemma_min_entropy_x` (`lem:min_entropy_x`): lower bound
  `H̃_∞(X | Z, E_Q = 1) ≥ n - |Φ(U)| - 10 α - 1`.
* `lemma_correlation` (`lem:correlation`): upper bound
  `I(S_Q; X | Z, E_Q = 1) ≤ (1 / (1 - α)²) · (|U| / m)`.
* `lemma_comm_lb_nonasymptotic` / `lemma_comm_lb` (`lem:comm_lb`): non-existence of 2.5-round
  protocols with the Corollary 3.3 parameters.
* `thm_main_informal` (`thm:main_informal`): `Ω((log n / log log n)²)` cell-probe lower bound
  for the Multiphase Problem with Inner Product over `𝔽₂`.
-/

public section

namespace Papers.arxiv_2603_25914

open Cslib Cslib.BitString Cslib.Probability.PMF PaperLib.InformationTheory
open scoped BigOperators ENNReal

/-! ### Helper: Telescoping direct-sum chain rule for i.i.d. `vecS` -/

/-- Exact product mass of `fullJoint`: `fullJoint (vecS, X, q, rPhi, rA, rB)` is the product of
the independent coordinate masses. -/
theorem fullJoint_apply {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) (o : P.FullOutcome m n) :
    P.fullJoint μS o =
      (pi fun _ : Fin m => μS) o.1 *
      (uniformOfFintype (BitString n) o.2.1 *
      (uniformOfFintype (Fin m) o.2.2.1 *
      (P.randPhiDist o.2.2.2.1 *
      (P.randADist o.2.2.2.2.1 * P.randBDist o.2.2.2.2.2)))) := by
  rcases o with ⟨vecS, o'⟩
  rw [P.fullJoint_apply_eq_mul_fixedJoint μS vecS o', P.fixedJoint_apply o']

/-- Marginal of `vecS` under `fullJoint` is the i.i.d. product distribution `pi (fun _ => μS)`. -/
private theorem fullJoint_map_fst {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) :
    (P.fullJoint μS).map Prod.fst = pi fun _ : Fin m => μS := by
  classical
  ext vecS
  rw [PMF.map_apply, tsum_fintype]
  simp only [Fintype.sum_prod_type]
  simp_rw [fullJoint_apply]
  rw [Finset.sum_eq_single vecS]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hs := (uniformOfFintype (BitString n)).tsum_coe
    have hq := (uniformOfFintype (Fin m)).tsum_coe
    have hp := P.randPhiDist.tsum_coe
    have ha := P.randADist.tsum_coe
    have hb := P.randBDist.tsum_coe
    simp only [tsum_fintype] at hs hq hp ha hb
    simp only [hb, mul_one, ha, hp, hq, hs]
  · intro vecS' _ hne
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ vecS) h

/-- **Claim 3.4 (`cl:advantage`)**: The expected absolute conditional correlation under `Z` is
at least the protocol advantage `P.advantage f μS`. -/
theorem claim_advantage {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) (f : BitString n → BitString n → Bool) :
    P.advantage f μS ≤
      ∑ z : P.VarZType m n, (((P.fullJoint μS).map P.varZ) z).toReal *
        |∑ sx : BitString n × BitString n,
          (conditionalSnd ((P.fullJoint μS).map fun o =>
            (P.varZ o, (P.varSQ o, P.varX o))) z sx).toReal *
            signVal (f sx.1 sx.2)| := by
  classical
  set ν := P.fullJoint μS
  set J := ν.map fun o => (P.varZ o, (P.varSQ o, P.varX o))
  have hJfst : J.map Prod.fst = ν.map P.varZ := by rw [PMF.map_comp]; rfl
  have hadv_eq : P.advantage f μS =
      ∑ o : P.FullOutcome m n, (ν o).toReal *
        (signVal (P.varZ o).2 * signVal (f (P.varSQ o) (P.varX o))) := by
    rfl
  rw [hadv_eq]
  have hpush : ∑ o : P.FullOutcome m n, (ν o).toReal *
        (signVal (P.varZ o).2 * signVal (f (P.varSQ o) (P.varX o))) =
      ∑ pair : P.VarZType m n × (BitString n × BitString n), (J pair).toReal *
        (signVal pair.1.2 * signVal (f pair.2.1 pair.2.2)) :=
    (sum_map_mul ν (fun o => (P.varZ o, (P.varSQ o, P.varX o)))
      (fun pair => signVal pair.1.2 * signVal (f pair.2.1 pair.2.2))).symm
  rw [hpush, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun z _ => ?_
  have hrow : ∑ sx : BitString n × BitString n,
        (J (z, sx)).toReal * (signVal z.2 * signVal (f sx.1 sx.2)) =
      ((ν.map P.varZ) z).toReal * (signVal z.2 *
        ∑ sx : BitString n × BitString n,
          (conditionalSnd J z sx).toReal * signVal (f sx.1 sx.2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun sx _ => ?_
    rw [← hJfst, ← marginal_mul_conditionalSnd J z sx, ENNReal.toReal_mul]
    ring
  rw [hrow]
  exact mul_le_mul_of_nonneg_left (signVal_mul_le_abs z.2 _) ENNReal.toReal_nonneg

/-! ### Direct-sum mutual information helper -/

/-- Telescoping direct-sum identity for conditional mutual information: for any `ν : PMF Ω`
whose `vecS : Ω → Fin m → BitString n` and `T : Ω → τ` are such that `Q` is uniform on `Fin m`
and independent of `(vecS, T)`, we have
`I(S_Q; T | S_{<Q}, Q) = (1 / m) * I(vecS; T)`. -/
theorem direct_sum_condMutualInfo {m n : ℕ} [NeZero m] {Ω τ : Type*} [Finite τ]
    (ν : PMF Ω) (vecS : Ω → Fin m → BitString n) (Q : Ω → Fin m) (T : Ω → τ)
    (hQ : ∀ _ : Fin m,
      (ν.map fun ω => (Q ω, (vecS ω, T ω))) =
        (uniformOfFintype (Fin m)).bind fun q' =>
          (ν.map fun ω => (vecS ω, T ω)).map (q', ·)) :
    condMutualInfo (ν.map fun ω =>
      ((MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω), T ω)) =
      mutualInfo (ν.map fun ω => (vecS ω, T ω)) / (m : ℝ) := by
  classical
  let _ := Fintype.ofFinite τ
  -- Step 1: Rewrite LHS as `(1/m) * ∑ q, I(S_q; T | S_{<q})`.
  -- Step 2: Telescope `∑ q : Fin m, I(S_q; T | S_{<q}) = I(vecS; T)` by induction on `k ≤ m`.
  have hQ_indep : (ν.map fun ω => (Q ω, (vecS ω, T ω))) =
      (uniformOfFintype (Fin m)).bind fun q' =>
        (ν.map fun ω => (vecS ω, T ω)).map (q', ·) :=
    hQ ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  -- For each `q : Fin m`, conditioning on `Q = q` recovers `ν.map (vecS, T)`.
  let μST := ν.map fun ω => (vecS ω, T ω)
  have hcond_eq : condMutualInfo (ν.map fun ω =>
      ((MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω), T ω)) =
      ∑ q : Fin m, ((uniformOfFintype (Fin m)) q).toReal *
        condMutualInfo (μST.map fun st =>
          (MultiphaseProtocol25.prefixVecS st.1 q, st.1 q, st.2)) := by
    -- Express via `condMutualInfo_eq_sum_mutualInfo` after swapping `Q` to the outer conditioning.
    have hreenc : condMutualInfo (ν.map fun ω =>
        ((MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω), T ω)) =
        condMutualInfo ((ν.map fun ω => (Q ω, (vecS ω, T ω))).map fun t =>
          ((t.1, MultiphaseProtocol25.prefixVecS t.2.1 t.1), t.2.1 t.1, t.2.2)) := by
      rw [PMF.map_comp]
      exact (condMutualInfo_map_congr_cond ν _ _ (e := Prod.swap) Prod.swap_injective
        (fun _ _ => rfl)).symm
    rw [hreenc, hQ_indep]
    set J := (uniformOfFintype (Fin m)).bind fun q' => μST.map (q', ·)
    -- Use `condMutualInfo_map` + `entropy_map_prodMk_eq_add_sum` on `J` conditioning on `Prod.fst`.
    rw [condMutualInfo_map]
    have he1 : entropy (J.map fun t => (t.1, MultiphaseProtocol25.prefixVecS t.2.1 t.1)) =
        entropy (uniformOfFintype (Fin m)) + ∑ q : Fin m, ((uniformOfFintype (Fin m)) q).toReal *
          entropy (μST.map fun st => MultiphaseProtocol25.prefixVecS st.1 q) := by
      have hJlaw : (J.map fun t => (t.1, MultiphaseProtocol25.prefixVecS t.2.1 t.1)) =
          (uniformOfFintype (Fin m)).bind fun q =>
            (μST.map fun st => MultiphaseProtocol25.prefixVecS st.1 q).map (q, ·) := by
        simp only [J, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [hJlaw, entropy_bind_pair]
    have he2 : entropy (J.map fun t =>
          (t.1, (MultiphaseProtocol25.prefixVecS t.2.1 t.1, t.2.1 t.1))) =
        entropy (uniformOfFintype (Fin m)) + ∑ q : Fin m, ((uniformOfFintype (Fin m)) q).toReal *
          entropy (μST.map fun st => (MultiphaseProtocol25.prefixVecS st.1 q, st.1 q)) := by
      have hJlaw : (J.map fun t =>
            (t.1, (MultiphaseProtocol25.prefixVecS t.2.1 t.1, t.2.1 t.1))) =
          (uniformOfFintype (Fin m)).bind fun q =>
            (μST.map fun st => (MultiphaseProtocol25.prefixVecS st.1 q, st.1 q)).map (q, ·) := by
        simp only [J, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [hJlaw, entropy_bind_pair]
    have he3 : entropy (J.map fun t =>
          (t.1, (MultiphaseProtocol25.prefixVecS t.2.1 t.1, t.2.2))) =
        entropy (uniformOfFintype (Fin m)) + ∑ q : Fin m, ((uniformOfFintype (Fin m)) q).toReal *
          entropy (μST.map fun st => (MultiphaseProtocol25.prefixVecS st.1 q, st.2)) := by
      have hJlaw : (J.map fun t =>
            (t.1, (MultiphaseProtocol25.prefixVecS t.2.1 t.1, t.2.2))) =
          (uniformOfFintype (Fin m)).bind fun q =>
            (μST.map fun st => (MultiphaseProtocol25.prefixVecS st.1 q, st.2)).map (q, ·) := by
        simp only [J, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [hJlaw, entropy_bind_pair]
    have he4 : entropy (J.map fun t =>
          (t.1, (MultiphaseProtocol25.prefixVecS t.2.1 t.1, t.2.1 t.1, t.2.2))) =
        entropy (uniformOfFintype (Fin m)) + ∑ q : Fin m, ((uniformOfFintype (Fin m)) q).toReal *
          entropy (μST.map fun st =>
            (MultiphaseProtocol25.prefixVecS st.1 q, st.1 q, st.2)) := by
      have hJlaw : (J.map fun t =>
            (t.1, (MultiphaseProtocol25.prefixVecS t.2.1 t.1, t.2.1 t.1, t.2.2))) =
          (uniformOfFintype (Fin m)).bind fun q =>
            (μST.map fun st =>
              (MultiphaseProtocol25.prefixVecS st.1 q, st.1 q, st.2)).map (q, ·) := by
        simp only [J, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [hJlaw, entropy_bind_pair]
    -- Match the `entropy` terms of `condMutualInfo_map` with `he1..he4`.
    have hm1 : entropy (J.map fun t =>
        ((t.1, MultiphaseProtocol25.prefixVecS t.2.1 t.1), t.2.1 t.1)) =
        entropy (J.map fun t => (t.1, (MultiphaseProtocol25.prefixVecS t.2.1 t.1, t.2.1 t.1))) := by
      have h := entropy_map_of_injective
        (J.map fun t => ((t.1, MultiphaseProtocol25.prefixVecS t.2.1 t.1), t.2.1 t.1))
        (f := fun x => (x.1.1, (x.1.2, x.2)))
        (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl)
      rw [PMF.map_comp] at h
      exact h.symm
    have hm2 : entropy (J.map fun t => ((t.1, MultiphaseProtocol25.prefixVecS t.2.1 t.1), t.2.2)) =
        entropy (J.map fun t => (t.1, (MultiphaseProtocol25.prefixVecS t.2.1 t.1, t.2.2))) := by
      have h := entropy_map_of_injective
        (J.map fun t => ((t.1, MultiphaseProtocol25.prefixVecS t.2.1 t.1), t.2.2))
        (f := fun x => (x.1.1, (x.1.2, x.2)))
        (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl)
      rw [PMF.map_comp] at h
      exact h.symm
    have hm3 : entropy (J.map fun t =>
        ((t.1, MultiphaseProtocol25.prefixVecS t.2.1 t.1), t.2.1 t.1, t.2.2)) =
        entropy (J.map fun t =>
          (t.1, (MultiphaseProtocol25.prefixVecS t.2.1 t.1, t.2.1 t.1, t.2.2))) := by
      have h := entropy_map_of_injective
        (J.map fun t => ((t.1, MultiphaseProtocol25.prefixVecS t.2.1 t.1), t.2.1 t.1, t.2.2))
        (f := fun x => (x.1.1, (x.1.2, x.2.1, x.2.2)))
        (fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ h => by cases h; rfl)
      rw [PMF.map_comp] at h
      exact h.symm
    rw [hm1, hm2, hm3, he1, he2, he3, he4]
    simp_rw [condMutualInfo_map, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hcond_eq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hunif : ∀ q : Fin m, ((uniformOfFintype (Fin m)) q).toReal = (m : ℝ)⁻¹ := by
    intro q; simp [uniformOfFintype_apply]
  simp_rw [hunif, ← Finset.mul_sum, inv_mul_eq_div]
  congr 1
  -- Telescope: `∑ q : Fin m, I(S_q; T | S_{<q}) = I(vecS; T)`.
  let prefOf (k : ℕ) (s : Fin m → BitString n) : Fin m → Option (BitString n) :=
    fun j => if j.1 < k then some (s j) else none
  have htelescope : ∀ k : ℕ, k ≤ m →
      ∑ q ∈ Finset.univ.filter (fun q : Fin m => q.1 < k),
        condMutualInfo (μST.map fun st =>
          (MultiphaseProtocol25.prefixVecS st.1 q, st.1 q, st.2)) =
      mutualInfo (μST.map fun st => (prefOf k st.1, st.2)) := by
    intro k hk
    induction k with
    | zero =>
      have hempty : Finset.univ.filter (fun q : Fin m => q.1 < 0) = ∅ := by
        ext q; simp
      rw [hempty, Finset.sum_empty]
      have hconst : (μST.map fun st => (prefOf 0 st.1, st.2)) =
          (PMF.pure (fun _ : Fin m => (none : Option (BitString n)))).bind fun a =>
            (μST.map Prod.snd).map (a, ·) := by
        simp only [PMF.pure_bind, PMF.map_comp, Function.comp_def, prefOf, Nat.not_lt_zero,
          ↓reduceIte]
      rw [hconst, mutualInfo_bind_map_prodMk]
    | succ k ih =>
      have hsplit_fin : Finset.univ.filter (fun q : Fin m => q.1 < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun q : Fin m => q.1 < k)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter (fun q : Fin m => q.1 < k) := by
        simp
      rw [hsplit_fin, Finset.sum_insert hnotmem, ih (by omega)]
      have hpref_eq : MultiphaseProtocol25.prefixVecS (m := m) (n := n) =
          fun s q => prefOf q.1 s := rfl
      -- Apply chain rule: `I((prefOf k, S_k); T) = I(prefOf k; T) + I(S_k; T | prefOf k)`.
      have hchain := mutualInfo_map_prodMk_eq_add μST
        (fun st => prefOf k st.1) (fun st => st.1 ⟨k, hk⟩) (fun st => st.2)
      -- Show `(prefOf k st.1, st.1 ⟨k, hk⟩)` is in bijection with `prefOf (k + 1) st.1`!
      let enc : (Fin m → Option (BitString n)) × BitString n → (Fin m → Option (BitString n)) :=
        fun p j => if j.1 = k then some p.2 else p.1 j
      have henc_inj :
          Set.InjOn enc ((μST.map fun st => (prefOf k st.1, st.1 ⟨k, hk⟩)).support) := by
        intro ⟨p₁, x₁⟩ h₁ ⟨p₂, x₂⟩ h₂ heq
        have hp₁ := (PMF.mem_support_map_iff _ _ _).mp h₁
        have hp₂ := (PMF.mem_support_map_iff _ _ _).mp h₂
        obtain ⟨st₁, _, hst₁⟩ := hp₁
        obtain ⟨st₂, _, hst₂⟩ := hp₂
        rcases Prod.mk.inj hst₁ with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hst₂ with ⟨rfl, rfl⟩
        have hx : st₁.1 ⟨k, hk⟩ = st₂.1 ⟨k, hk⟩ := by
          have := congrFun heq ⟨k, hk⟩
          simpa [enc] using this
        have hp : prefOf k st₁.1 = prefOf k st₂.1 := by
          funext j
          by_cases hjk : j.1 = k
          · simp [prefOf, hjk]
          · have := congrFun heq j
            simpa [enc, hjk] using this
        exact Prod.ext hp hx
      have henc_eq : ∀ st : (Fin m → BitString n) × τ,
          prefOf (k + 1) st.1 = enc (prefOf k st.1, st.1 ⟨k, hk⟩) := by
        intro st; funext j
        by_cases hjk : j.1 = k
        · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
          subst hj; simp [prefOf, enc]
        · simp only [prefOf, enc, hjk, ↓reduceIte]
          by_cases hlt : j.1 < k
          · simp [hlt, show j.1 < k + 1 by omega]
          · simp [hlt, show ¬(j.1 < k + 1) by omega]
      -- Use `entropy_map_of_injOn` to match `I(prefOf (k+1); T) = I((prefOf k, S_k); T)`.
      have hmi_eq : mutualInfo (μST.map fun st => (prefOf (k + 1) st.1, st.2)) =
          mutualInfo (μST.map fun st => ((prefOf k st.1, st.1 ⟨k, hk⟩), st.2)) := by
        rw [mutualInfo_map, mutualInfo_map]
        have h1 : entropy (μST.map fun st => prefOf (k + 1) st.1) =
            entropy (μST.map fun st => (prefOf k st.1, st.1 ⟨k, hk⟩)) := by
          have hcomp : (μST.map fun st => prefOf (k + 1) st.1) =
              (μST.map fun st => (prefOf k st.1, st.1 ⟨k, hk⟩)).map enc := by
            ext y; simp only [PMF.map_apply, PMF.map_comp, Function.comp_def, henc_eq]
          rw [hcomp, entropy_map_of_injOn _ henc_inj]
        have h2 : entropy (μST.map fun st => (prefOf (k + 1) st.1, st.2)) =
            entropy (μST.map fun st => ((prefOf k st.1, st.1 ⟨k, hk⟩), st.2)) := by
          have hcomp : (μST.map fun st => (prefOf (k + 1) st.1, st.2)) =
              (μST.map fun st => ((prefOf k st.1, st.1 ⟨k, hk⟩), st.2)).map (Prod.map enc id) := by
            ext y; simp only [PMF.map_apply, PMF.map_comp, Function.comp_def, Prod.map, id_eq,
              henc_eq]
          rw [hcomp]
          refine entropy_map_of_injOn _ ?_
          intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
          have ha₁ : a₁ ∈ (μST.map fun st => (prefOf k st.1, st.1 ⟨k, hk⟩)).support := by
            obtain ⟨st₁, hst₁, hst1eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h₁
            exact (PMF.mem_support_map_iff _ _ _).mpr ⟨st₁, hst₁, (Prod.mk.inj hst1eq).1⟩
          have ha₂ : a₂ ∈ (μST.map fun st => (prefOf k st.1, st.1 ⟨k, hk⟩)).support := by
            obtain ⟨st₂, hst₂, hst2eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h₂
            exact (PMF.mem_support_map_iff _ _ _).mpr ⟨st₂, hst₂, (Prod.mk.inj hst2eq).1⟩
          exact Prod.ext (henc_inj ha₁ ha₂ (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
        rw [h1, h2]
      rw [hmi_eq, hchain]
      simp only [hpref_eq, add_comm]
  have hfull := htelescope m le_rfl
  have hall : Finset.univ.filter (fun q : Fin m => q.1 < m) = Finset.univ := by
    ext q; simp
  rw [hall] at hfull
  rw [hfull]
  -- Finally, `prefOf m s = fun j => some (s j)` is injective!
  have hinj : Function.Injective (prefOf m) := by
    intro s₁ s₂ h
    funext j
    have := congrFun h j
    simpa [prefOf, j.2] using this
  rw [mutualInfo_map, mutualInfo_map]
  have he1 := entropy_map_of_injective (μST.map Prod.fst) hinj
  rw [PMF.map_comp] at he1
  have he2 := entropy_map_of_injective μST (hinj.prodMap Function.injective_id)
  have hfst : μST.map Prod.fst = ν.map vecS := by rw [PMF.map_comp]; rfl
  have hsnd : μST.map Prod.snd = ν.map T := by rw [PMF.map_comp]; rfl
  rw [← hfst, ← hsnd,
    show (μST.map fun st => prefOf m st.1) = μST.map (prefOf m ∘ Prod.fst) from rfl, he1,
    show (μST.map fun st => (prefOf m st.1, st.2)) = μST.map (Prod.map (prefOf m) id) from rfl,
    he2]

/-! ### Conditional-mutual-information event-filtering & conditional direct-sum helpers -/

/-- Filtering a joint law by an event `E : Ω → Bool` scales conditional mutual information by at
most `1 / Pr[E = true]` when `E` is included in the conditioning variable:
`Pr[E = true] * I(A; B | C, E = true) ≤ I(A; B | C, E)`. -/
theorem condMutualInfo_filter_le {Ω γ α β : Type*} [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (E : Ω → Bool) (hE : ∃ ω ∈ {ω | E ω = true}, ω ∈ ν.support)
    (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    (ν.toOuterMeasure {ω | E ω = true}).toReal *
      condMutualInfo ((ν.filter {ω | E ω = true} hE).map fun ω => (C ω, A ω, B ω)) ≤
    condMutualInfo (ν.map fun ω => ((C ω, E ω), A ω, B ω)) := by
  classical
  let _ := Fintype.ofFinite γ
  set ev : Set Ω := {ω | E ω = true}
  set μE : PMF Ω := ν.filter ev hE
  have hpE_pos : 0 < (ν.toOuterMeasure ev).toReal :=
    (toOuterMeasure_toReal_pos_iff ν ev).mpr hE
  have hpE_ne0 : ν.toOuterMeasure ev ≠ 0 := by
    intro h0; rw [h0, ENNReal.toReal_zero] at hpE_pos; exact lt_irrefl 0 hpE_pos
  have hpE_ne_top : ν.toOuterMeasure ev ≠ ⊤ := toOuterMeasure_ne_top ν ev
  -- Exact identity for each `c`: `(μE.map C) c * Pr[E] = (ν.map (C, E)) (c, true)`.
  have hmarg : ∀ c : γ, (μE.map C) c = (ν.map fun ω => (C ω, E ω)) (c, true) /
      ν.toOuterMeasure ev := by
    intro c
    rw [PMF.map_apply, PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω => ?_
    rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply]
    by_cases h1 : c = C ω <;> by_cases h2 : E ω = true <;> simp [ev, h1, h2]
  -- Exact conditional identity for each supported `c`:
  have hcond_eq : ∀ c : γ, (ν.map fun ω => (C ω, E ω)) (c, true) ≠ 0 →
      conditionalSnd (μE.map fun ω => (C ω, ω)) c =
        conditionalSnd (ν.map fun ω => ((C ω, E ω), ω)) (c, true) := by
    intro c hc
    have hcE : (μE.map C) c ≠ 0 := by
      rw [hmarg c]; exact ENNReal.div_ne_zero.mpr ⟨hc, hpE_ne_top⟩
    ext ω
    rw [conditionalSnd_map_prodMk_apply μE C hcE,
      conditionalSnd_map_prodMk_apply ν (fun ω => (C ω, E ω)) hc, hmarg c]
    by_cases hC : C ω = c
    · simp only [hC, ↓reduceIte, Prod.mk.injEq, true_and]
      rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, ← div_eq_mul_inv]
      by_cases hEw : E ω = true
      · simp only [ev, hEw, ↓reduceIte, Set.indicator_of_mem, Set.mem_ofPred_eq]
        rw [div_eq_mul_inv ((ν.map fun ω => (C ω, E ω)) (c, true)),
          div_eq_mul_inv (ν ω / ν.toOuterMeasure ev),
          div_eq_mul_inv (ν ω),
          ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hpE_ne0))
            (Or.inr (ENNReal.inv_ne_zero.mpr hpE_ne_top)),
          inv_inv, mul_comm ((ν.map fun ω => (C ω, E ω)) (c, true))⁻¹,
          mul_assoc, ← mul_assoc (ν.toOuterMeasure ev)⁻¹,
          ENNReal.inv_mul_cancel hpE_ne0 hpE_ne_top, one_mul, ← div_eq_mul_inv]
      · simp [ev, hEw]
    · simp [hC]
  rw [condMutualInfo_eq_sum_mutualInfo μE C A B,
    condMutualInfo_eq_sum_mutualInfo ν (fun ω => (C ω, E ω)) A B, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  calc ∑ c : γ, (ν.toOuterMeasure ev).toReal * (((μE.map C) c).toReal *
          mutualInfo ((conditionalSnd (μE.map fun ω => (C ω, ω)) c).map
            fun ω => (A ω, B ω)))
      = ∑ c : γ, ((ν.map fun ω => (C ω, E ω)) (c, true)).toReal *
          mutualInfo ((conditionalSnd (ν.map fun ω => ((C ω, E ω), ω)) (c, true)).map
            fun ω => (A ω, B ω)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : (ν.map fun ω => (C ω, E ω)) (c, true) = 0
        · have hcE : (μE.map C) c = 0 := by rw [hmarg c, hc, ENNReal.zero_div]
          simp [hc, hcE]
        · rw [hcond_eq c hc, ← mul_assoc, ← ENNReal.toReal_mul, hmarg c,
            ENNReal.mul_div_cancel hpE_ne0 hpE_ne_top]
    _ ≤ ∑ c : γ, ∑ b : Bool, ((ν.map fun ω => (C ω, E ω)) (c, b)).toReal *
          mutualInfo ((conditionalSnd (ν.map fun ω => ((C ω, E ω), ω)) (c, b)).map
            fun ω => (A ω, B ω)) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Fintype.sum_bool]
        have hnonneg : 0 ≤ ((ν.map fun ω => (C ω, E ω)) (c, false)).toReal *
            mutualInfo ((conditionalSnd (ν.map fun ω => ((C ω, E ω), ω)) (c, false)).map
              fun ω => (A ω, B ω)) :=
          mul_nonneg ENNReal.toReal_nonneg (mutualInfo_nonneg _)
        linarith

/-- Conditional direct-sum identity: if `Q` is uniform on `Fin m` and independent of `(K, vecS, T)`,
then `I(S_Q; T | K, S_{<Q}, Q) = (1 / m) * I(vecS; T | K)`. -/
theorem direct_sum_condMutualInfo_cond {m n : ℕ} [NeZero m] {Ω κ τ : Type*}
    [Finite κ] [Finite τ]
    (ν : PMF Ω) (K : Ω → κ) (vecS : Ω → Fin m → BitString n) (Q : Ω → Fin m) (T : Ω → τ)
    (hQ : ∀ k ∈ (ν.map K).support,
      let νk := conditionalSnd (ν.map fun ω => (K ω, ω)) k
      (νk.map fun ω => (Q ω, (vecS ω, T ω))) =
        (uniformOfFintype (Fin m)).bind fun q' =>
          (νk.map fun ω => (vecS ω, T ω)).map (q', ·)) :
    condMutualInfo (ν.map fun ω =>
      ((K ω, MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω), T ω)) =
      condMutualInfo (ν.map fun ω => (K ω, vecS ω, T ω)) / (m : ℝ) := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite τ
  -- Re-encode `((K, (S_{<Q}, Q)), S_Q, T)` conditioning on `K`:
  have hlhs : condMutualInfo (ν.map fun ω =>
        ((K ω, MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω), T ω)) =
      ∑ k : κ, ((ν.map K) k).toReal *
        condMutualInfo ((conditionalSnd (ν.map fun ω => (K ω, ω)) k).map fun ω =>
          ((MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω), T ω)) := by
    rw [condMutualInfo_map]
    have h1 := entropy_map_prodMk_eq_add_sum ν K
      (fun ω => (MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω))
    have h2 := entropy_map_prodMk_eq_add_sum ν K
      (fun ω => ((MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω)))
    have h3 := entropy_map_prodMk_eq_add_sum ν K
      (fun ω => ((MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), T ω))
    have h4 := entropy_map_prodMk_eq_add_sum ν K
      (fun ω => ((MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω), T ω))
    have hm1 : entropy (ν.map fun ω =>
        ((K ω, MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω))) =
        entropy (ν.map fun ω =>
          (K ω, (MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω))) := by
      have h := entropy_map_of_injective
        (ν.map fun ω =>
          ((K ω, (MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω)), vecS ω (Q ω)))
        (f := fun x => (x.1.1, (x.1.2, x.2)))
        (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl)
      rw [PMF.map_comp] at h
      exact h.symm
    have hm2 : entropy (ν.map fun ω =>
        ((K ω, MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), T ω)) =
        entropy (ν.map fun ω =>
          (K ω, (MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), T ω)) := by
      have h := entropy_map_of_injective
        (ν.map fun ω => ((K ω, (MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω)), T ω))
        (f := fun x => (x.1.1, (x.1.2, x.2)))
        (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl)
      rw [PMF.map_comp] at h
      exact h.symm
    have hm3 : entropy (ν.map fun ω =>
        ((K ω, MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω), T ω)) =
        entropy (ν.map fun ω =>
          (K ω, (MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω), vecS ω (Q ω), T ω)) := by
      have h := entropy_map_of_injective
        (ν.map fun ω =>
          ((K ω, (MultiphaseProtocol25.prefixVecS (vecS ω) (Q ω), Q ω)), vecS ω (Q ω), T ω))
        (f := fun x => (x.1.1, (x.1.2, x.2.1, x.2.2)))
        (fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ h => by cases h; rfl)
      rw [PMF.map_comp] at h
      exact h.symm
    rw [hm1, hm2, hm3, h1, h2, h3, h4]
    simp_rw [condMutualInfo_map, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hlhs, condMutualInfo_eq_sum_mutualInfo ν K vecS T, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : (ν.map K) k = 0
  · simp [hk]
  · rw [mul_div_assoc]
    congr 1
    exact direct_sum_condMutualInfo _ vecS Q T (fun _ => hQ k hk)

/-- Pointwise min-entropy lower bound implies average min-entropy lower bound. -/
theorem avgMinEntropy_ge_of_forall_minEntropy_ge {α β : Type*} [Finite β]
    (joint : PMF (β × α)) {k : ℝ}
    (h : ∀ b ∈ (joint.map Prod.fst).support, k ≤ minEntropy (conditionalSnd joint b)) :
    k ≤ avgMinEntropy joint :=
  avgMinEntropy_le_of_le joint h

/-! ### Independence & marginal helpers for `fullJoint` -/

/-- Under `fullJoint`, `Q` is uniform on `Fin m` and independent of `(vecS, X, rPhi, rA, rB)`. -/
theorem fullJoint_Q_indep {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) {τ : Type*}
    (T : P.FullOutcome m n → τ)
    (hT : ∀ o₁ o₂ : P.FullOutcome m n,
      o₁.1 = o₂.1 → o₁.2.1 = o₂.2.1 → o₁.2.2.2 = o₂.2.2.2 → T o₁ = T o₂) :
    ((P.fullJoint μS).map fun o => (o.2.2.1, T o)) =
      (uniformOfFintype (Fin m)).bind fun q => ((P.fullJoint μS).map T).map (q, ·) := by
  classical
  ext ⟨q, t⟩
  rw [PMF.map_apply, PMF.bind_apply]
  have hsingle : ∀ q' : Fin m,
      (uniformOfFintype (Fin m)) q' * (((P.fullJoint μS).map T).map (q', ·)) (q, t) =
        if q' = q then (uniformOfFintype (Fin m)) q * ((P.fullJoint μS).map T) t else 0 := by
    intro q'
    rw [PMF.map_apply]
    by_cases hq : q' = q
    · subst hq
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      congr 1
      rw [tsum_eq_single t]
      · simp
      · intro t' ht'; simp [Ne.symm ht']
    · simp [hq, Ne.symm hq]
  simp_rw [hsingle]
  rw [tsum_eq_single q (fun q' hq' => by simp [hq'])]
  simp only [↓reduceIte]
  rw [PMF.map_apply]
  -- Expand both sides via `fullJoint_apply` and `tsum_fintype`.
  simp only [tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  -- Swap `q'` into the inner sum on the RHS:
  symm
  refine Finset.sum_congr rfl fun vecS _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  -- For fixed `(vecS, X)`, `T (vecS, X, q', rPhi, rA, rB)` does not depend on `q'`!
  have hq_ind : ∀ (q₁ q₂ : Fin m) rPhi rA rB,
      T (vecS, X, q₁, rPhi, rA, rB) = T (vecS, X, q₂, rPhi, rA, rB) :=
    fun _ _ _ _ _ => hT _ _ rfl rfl rfl
  have hunif_sum : (∑ q' : Fin m, (uniformOfFintype (Fin m)) q') = 1 := by
    have := (uniformOfFintype (Fin m)).tsum_coe; rwa [tsum_fintype] at this
  -- Factor `uniformOfFintype (Fin m) q'` out of the LHS and pick out `q' = q` on the RHS:
  have hfactor : ∀ q' : Fin m,
      (∑ rPhi : P.RandPhi, ∑ rA : P.RandA, ∑ rB : P.RandB,
        if t = T (vecS, X, q', rPhi, rA, rB) then
          P.fullJoint μS (vecS, X, q', rPhi, rA, rB) else 0) =
      (uniformOfFintype (Fin m)) q' *
        (∑ rPhi : P.RandPhi, ∑ rA : P.RandA, ∑ rB : P.RandB,
          if t = T (vecS, X, q, rPhi, rA, rB) then
            (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
              (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB))) else 0) := by
    intro q'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rPhi _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rA _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rB _ => ?_
    rw [hq_ind q' q rPhi rA rB, fullJoint_apply]
    split_ifs
    · ring
    · simp
  simp_rw [hfactor]
  rw [← Finset.sum_mul, hunif_sum, one_mul]
  symm
  rw [Finset.sum_eq_single q]
  · simp only [Prod.mk.injEq, true_and]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rPhi _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rA _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rB _ => ?_
    rw [fullJoint_apply]
    split_ifs
    · ring
    · simp
  · intro q' _ hne
    refine Finset.sum_eq_zero fun rPhi _ => Finset.sum_eq_zero fun rA _ =>
      Finset.sum_eq_zero fun rB _ => by simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ q) h

/-- For i.i.d. `vecS ~ pi (fun _ => μS)` and any fixed `q : Fin m`, the coordinate `vecS q` is
independent of the prefix `prefixVecS vecS q`, with marginal `μS`. -/
private theorem pi_coord_prefix_law {m n : ℕ} (μS : PMF (BitString n)) (q : Fin m) :
    ((pi fun _ : Fin m => μS).map fun vecS => (vecS q, MultiphaseProtocol25.prefixVecS vecS q)) =
      μS.bind fun s => ((pi fun _ : Fin m => μS).map fun vecS =>
        MultiphaseProtocol25.prefixVecS vecS q).map (s, ·) := by
  classical
  ext ⟨s, pref⟩
  -- Compute both sides using `Fintype.prod_sum`!
  have hterm : ∀ vecS : Fin m → BitString n,
      (if (s, pref) = (vecS q, MultiphaseProtocol25.prefixVecS vecS q) then
          (pi fun _ : Fin m => μS) vecS else 0) =
        ∏ j : Fin m, μS (vecS j) *
          (if (j = q → vecS j = s) ∧ (j < q → some (vecS j) = pref j) ∧
              (¬(j < q) → pref j = none) then (1 : ℝ≥0∞) else 0) := by
    intro vecS
    rw [Finset.prod_mul_distrib, ← pi_apply]
    by_cases h : (s, pref) = (vecS q, MultiphaseProtocol25.prefixVecS vecS q)
    · obtain ⟨hs, hp⟩ := Prod.mk.inj h
      have h1 : ∏ j : Fin m, (if (j = q → vecS j = s) ∧ (j < q → some (vecS j) = pref j) ∧
          (¬(j < q) → pref j = none) then (1 : ℝ≥0∞) else 0) = 1 :=
        Finset.prod_eq_one fun j _ => by
          split_ifs with hc
          · rfl
          · exfalso; apply hc
            refine ⟨fun hj => hj ▸ hs.symm, fun hlt => ?_, fun hge => ?_⟩
            · have := congrFun hp j; rw [MultiphaseProtocol25.prefixVecS_of_lt _ _ _ hlt] at this
              exact this.symm
            · have := congrFun hp j
              rwa [MultiphaseProtocol25.prefixVecS_of_not_lt _ _ _ hge] at this
      rw [h1, mul_one]; simp only [h, ↓reduceIte]
    · have hex : ∃ j : Fin m, ¬((j = q → vecS j = s) ∧ (j < q → some (vecS j) = pref j) ∧
          (¬(j < q) → pref j = none)) := by
        by_contra hall; push Not at hall
        apply h; refine Prod.ext ((hall q).1 rfl).symm ?_
        funext j; dsimp only; by_cases hlt : j < q
        · rw [MultiphaseProtocol25.prefixVecS_of_lt _ _ _ hlt]; exact ((hall j).2.1 hlt).symm
        · rw [MultiphaseProtocol25.prefixVecS_of_not_lt _ _ _ hlt]
          exact (hall j).2.2 (not_lt.mp hlt)
      obtain ⟨j₀, hj₀⟩ := hex
      have h0 : ∏ j : Fin m, (if (j = q → vecS j = s) ∧ (j < q → some (vecS j) = pref j) ∧
          (¬(j < q) → pref j = none) then (1 : ℝ≥0∞) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun hc => absurd hc hj₀)
      rw [h0, mul_zero]; simp only [h, ↓reduceIte]
  -- Similarly factor the marginal of `prefixVecS`:
  have hterm_pref : ∀ vecS : Fin m → BitString n,
      (if pref = MultiphaseProtocol25.prefixVecS vecS q then
          (pi fun _ : Fin m => μS) vecS else 0) =
        ∏ j : Fin m, μS (vecS j) *
          (if (j < q → some (vecS j) = pref j) ∧ (¬(j < q) → pref j = none) then
            (1 : ℝ≥0∞) else 0) := by
    intro vecS
    rw [Finset.prod_mul_distrib, ← pi_apply]
    by_cases h : pref = MultiphaseProtocol25.prefixVecS vecS q
    · have h1 : ∏ j : Fin m, (if (j < q → some (vecS j) = pref j) ∧
          (¬(j < q) → pref j = none) then (1 : ℝ≥0∞) else 0) = 1 :=
        Finset.prod_eq_one fun j _ => by
          split_ifs with hc
          · rfl
          · exfalso; apply hc
            refine ⟨fun hlt => ?_, fun hge => ?_⟩
            · have := congrFun h j; rw [MultiphaseProtocol25.prefixVecS_of_lt _ _ _ hlt] at this
              exact this.symm
            · have := congrFun h j
              rwa [MultiphaseProtocol25.prefixVecS_of_not_lt _ _ _ hge] at this
      rw [h1, mul_one]; simp only [h, ↓reduceIte]
    · have hex : ∃ j : Fin m, ¬((j < q → some (vecS j) = pref j) ∧
          (¬(j < q) → pref j = none)) := by
        by_contra hall; push Not at hall
        apply h; funext j; by_cases hlt : j < q
        · rw [MultiphaseProtocol25.prefixVecS_of_lt _ _ _ hlt]; exact ((hall j).1 hlt).symm
        · rw [MultiphaseProtocol25.prefixVecS_of_not_lt _ _ _ hlt]
          exact (hall j).2 (not_lt.mp hlt)
      obtain ⟨j₀, hj₀⟩ := hex
      have h0 : ∏ j : Fin m, (if (j < q → some (vecS j) = pref j) ∧
          (¬(j < q) → pref j = none) then (1 : ℝ≥0∞) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun hc => absurd hc hj₀)
      rw [h0, mul_zero]; simp only [h, ↓reduceIte]
  rw [PMF.map_apply, bind_map_prodMk_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  dsimp only
  trans (∑ vecS : Fin m → BitString n, ∏ j : Fin m, μS (vecS j) *
      (if (j = q → vecS j = s) ∧ (j < q → some (vecS j) = pref j) ∧
        (¬(j < q) → pref j = none) then (1 : ℝ≥0∞) else 0))
  · exact Finset.sum_congr rfl fun vecS _ => by convert hterm vecS
  symm
  trans (μS s * ∑ vecS : Fin m → BitString n, ∏ j : Fin m, μS (vecS j) *
      (if (j < q → some (vecS j) = pref j) ∧ (¬(j < q) → pref j = none) then
        (1 : ℝ≥0∞) else 0))
  · exact congrArg (μS s * ·) (Finset.sum_congr rfl fun vecS _ => by convert hterm_pref vecS)
  symm
  rw [← Fintype.prod_sum (fun (j : Fin m) (x : BitString n) => μS x *
    (if (j = q → x = s) ∧ (j < q → some x = pref j) ∧ (¬(j < q) → pref j = none) then
      (1 : ℝ≥0∞) else 0)),
    ← Fintype.prod_sum (fun (j : Fin m) (x : BitString n) => μS x *
    (if (j < q → some x = pref j) ∧ (¬(j < q) → pref j = none) then (1 : ℝ≥0∞) else 0))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  have hq_lhs : (∑ x : BitString n, μS x *
      (if (q = q → x = s) ∧ (q < q → some x = pref q) ∧ (¬(q < q) → pref q = none) then
        (1 : ℝ≥0∞) else 0)) =
      μS s * (if pref q = none then 1 else 0) := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hq_rhs : (∑ x : BitString n, μS x *
      (if (q < q → some x = pref q) ∧ (¬(q < q) → pref q = none) then (1 : ℝ≥0∞) else 0)) =
      if pref q = none then 1 else 0 := by
    by_cases hp : pref q = none
    · simp only [lt_irrefl, false_implies, true_and, hp, not_false_eq_true, forall_const,
        ↓reduceIte, mul_one]
      have := μS.tsum_coe; rwa [tsum_fintype] at this
    · simp [hp]
  have herase : ∏ j ∈ Finset.univ.erase q, (∑ x : BitString n, μS x *
        (if (j = q → x = s) ∧ (j < q → some x = pref j) ∧ (¬(j < q) → pref j = none) then
          (1 : ℝ≥0∞) else 0)) =
      ∏ j ∈ Finset.univ.erase q, (∑ x : BitString n, μS x *
        (if (j < q → some x = pref j) ∧ (¬(j < q) → pref j = none) then (1 : ℝ≥0∞) else 0)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ q := (Finset.mem_erase.mp hj).1
    simp [hne]
  rw [hq_lhs, hq_rhs, herase]
  by_cases hp : pref q = none <;> simp [hp]

/-- **Claim 3.5 (`cl:mutual_info_s_I`)**:
`I(S_Q; Φ(U), A_{Q_all}, S_{<Q}, Q) ≤ |Φ(U)| / m + |A_q|`. -/
theorem claim_mutual_info_s_q {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) {bPhi bA : ℝ}
    (hPhi : P.HasMsgPhiBound bPhi) (hA : P.HasMsgABound bA) :
    mutualInfo ((P.fullJoint μS).map fun o => (P.varSQ o, P.varW o)) ≤
      bPhi / (m : ℝ) + bA := by
  classical
  set ν := P.fullJoint μS
  -- Re-encode `varW o` to `((prefixVecS, Q), (varPhi, varAAll))`:
  let eW : P.VarWType m n →
      ((Fin m → Option (BitString n)) × Fin m) × (P.MsgPhi × (Fin m → P.MsgA)) :=
    fun w => ((w.2.2.1, w.2.2.2), (w.1, w.2.1))
  have heW_inj : Function.Injective eW := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
    simp only [eW, Prod.mk.injEq] at h
    exact Prod.ext h.2.1 (Prod.ext h.2.2 (Prod.ext h.1.1 h.1.2))
  rw [← mutualInfo_map_congr ν P.varSQ heW_inj (fun _ _ => rfl),
    ← mutualInfo_map_swap (ν.map fun o => (P.varSQ o, eW (P.varW o))),
    PMF.map_comp,
    show Prod.swap ∘ (fun o => (P.varSQ o, eW (P.varW o))) =
      fun o => (((MultiphaseProtocol25.prefixVecS o.1 o.2.2.1, o.2.2.1),
        (P.varPhi o, P.varAAll o)), P.varSQ o) from rfl,
    mutualInfo_map_prodMk_eq_add ν (fun o => (MultiphaseProtocol25.prefixVecS o.1 o.2.2.1, o.2.2.1))
      (fun o => (P.varPhi o, P.varAAll o)) P.varSQ]
  -- Part 1: `I((S_{<Q}, Q); S_Q) = 0` because `vecS` is i.i.d. and `Q` is independent of `vecS`.
  have hzero : mutualInfo (ν.map fun o =>
      ((MultiphaseProtocol25.prefixVecS o.1 o.2.2.1, o.2.2.1), P.varSQ o)) = 0 := by
    rw [mutualInfo_map_swap_left, mutualInfo_map_prodMk_eq_add]
    -- `I(Q; S_Q) = 0` and `I(S_{<Q}; S_Q | Q) = 0`:
    have h1 : mutualInfo (ν.map fun o => (o.2.2.1, P.varSQ o)) = 0 := by
      have hlaw : (ν.map fun o => (o.2.2.1, P.varSQ o)) =
          (uniformOfFintype (Fin m)).bind fun q => μS.map (q, ·) := by
        have hmarg_S : ν.map Prod.fst = pi fun _ : Fin m => μS := fullJoint_map_fst P μS
        have hQvecS := fullJoint_Q_indep P μS Prod.fst (fun _ _ h _ _ => h)
        have hcomp : (ν.map fun o => (o.2.2.1, P.varSQ o)) =
            (ν.map fun o => (o.2.2.1, o.1)).map fun p => (p.1, p.2 p.1) := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, hQvecS, hmarg_S, PMF.map_bind]
        refine congrArg (uniformOfFintype (Fin m)).bind (funext fun q => ?_)
        rw [PMF.map_comp, show (fun p : Fin m × (Fin m → BitString n) => (p.1, p.2 p.1)) ∘ (q, ·) =
            (fun s => (q, s)) ∘ (fun vecS : Fin m → BitString n => vecS q) from rfl,
          ← PMF.map_comp]
        congr 1
        have hcp := congrArg (PMF.map Prod.fst) (pi_coord_prefix_law μS q)
        rw [PMF.map_comp, PMF.map_bind] at hcp
        simp only [PMF.map_comp, Function.comp_def] at hcp
        have hconst : ∀ s : BitString n,
            (pi fun _ : Fin m => μS).map (fun _ => s) = PMF.pure s := fun s => PMF.map_const _ s
        simp_rw [hconst, PMF.bind_pure] at hcp
        exact hcp
      rw [hlaw, mutualInfo_bind_map_prodMk]
    have h2 : condMutualInfo (ν.map fun o =>
        (o.2.2.1, MultiphaseProtocol25.prefixVecS o.1 o.2.2.1, P.varSQ o)) = 0 := by
      have hQvecS := fullJoint_Q_indep P μS Prod.fst (fun _ _ h _ _ => h)
      have hmarg_S : ν.map Prod.fst = pi fun _ : Fin m => μS := fullJoint_map_fst P μS
      have hlaw : (ν.map fun o =>
            (o.2.2.1, MultiphaseProtocol25.prefixVecS o.1 o.2.2.1, P.varSQ o)) =
          (uniformOfFintype (Fin m)).bind fun q =>
            ((pi fun _ : Fin m => μS).map fun vecS =>
              (MultiphaseProtocol25.prefixVecS vecS q, vecS q)).map (q, ·) := by
        have hcomp : (ν.map fun o =>
            (o.2.2.1, MultiphaseProtocol25.prefixVecS o.1 o.2.2.1, P.varSQ o)) =
            (ν.map fun o => (o.2.2.1, o.1)).map fun p =>
              (p.1, MultiphaseProtocol25.prefixVecS p.2 p.1, p.2 p.1) := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, hQvecS, hmarg_S, PMF.map_bind]
        refine congrArg (uniformOfFintype (Fin m)).bind (funext fun q => ?_)
        rw [PMF.map_comp, PMF.map_comp]; rfl
      rw [hlaw]
      refine condMutualInfo_eq_zero_of_apply_eq_mul _
        (fun q pref => (uniformOfFintype (Fin m)) q *
          ((pi fun _ : Fin m => μS).map fun vecS =>
            MultiphaseProtocol25.prefixVecS vecS q) pref)
        (fun _ s => μS s) fun q pref s => ?_
      rw [PMF.bind_apply, tsum_eq_single q]
      · rw [PMF.map_apply, tsum_eq_single (pref, s)]
        · simp only [↓reduceIte]
          have hcp := pi_coord_prefix_law μS q
          have hswap : ((pi fun _ : Fin m => μS).map fun vecS =>
              (MultiphaseProtocol25.prefixVecS vecS q, vecS q)) (pref, s) =
              ((pi fun _ : Fin m => μS).map fun vecS =>
                (vecS q, MultiphaseProtocol25.prefixVecS vecS q)) (s, pref) := by
            rw [PMF.map_apply, PMF.map_apply]
            exact tsum_congr fun vecS => by simp [Prod.mk.injEq, and_comm]
          rw [hswap, hcp, bind_map_prodMk_apply]
          ring
        · intro ps hne; simp [Ne.symm hne]
      · intro q' hne
        exact mul_eq_zero.mpr (Or.inr (by
          rw [PMF.map_apply]
          exact tsum_eq_zero_iff.mpr fun ps => by simp [Ne.symm hne]))
    rw [h1, h2, add_zero]
  rw [hzero, zero_add, condMutualInfo_map_swap]
  -- Part 2: `I(S_Q; (Φ, A) | S_{<Q}, Q) = I(vecS; (Φ, A)) / m` by `direct_sum_condMutualInfo`:
  have hds := direct_sum_condMutualInfo ν Prod.fst (fun o => o.2.2.1)
    (fun o => (P.varPhi o, P.varAAll o))
    (fun _ => fullJoint_Q_indep P μS (fun o => (o.1, P.varPhi o, P.varAAll o))
      (fun o₁ o₂ h1 h2 h3 => by
        have hrPhi : o₁.2.2.2.1 = o₂.2.2.2.1 := congrArg Prod.fst h3
        have hrA : o₁.2.2.2.2.1 = o₂.2.2.2.2.1 := congrArg (fun x => x.2.1) h3
        exact Prod.ext h1
          (Prod.ext (P.varPhi_congr h1 h2 hrPhi) (P.varAAll_congr h1 h2 hrPhi hrA))))
  have hsq : P.varSQ = fun o => o.1 o.2.2.1 := funext fun ⟨a, b, c, d, e, f⟩ =>
    P.varSQ_mk a b c d e f
  rw [hsq, hds]
  -- Part 3: `I(vecS; (Φ, A)) ≤ H(Φ, A) ≤ log₂ |MsgPhi × (Fin m → MsgA)| ≤ bPhi + m * bA`.
  have hmi_le : mutualInfo (ν.map fun o => (o.1, P.varPhi o, P.varAAll o)) ≤
      bPhi + (m : ℝ) * bA := by
    have h1 := mutualInfo_le_entropy_map_snd (ν.map fun o => (o.1, P.varPhi o, P.varAAll o))
    have h2 : entropy ((ν.map fun o => (o.1, P.varPhi o, P.varAAll o)).map Prod.snd) ≤
        Real.logb 2 (Fintype.card (P.MsgPhi × (Fin m → P.MsgA))) :=
      entropy_le_log_card _
    have hcard : Real.logb 2 (Fintype.card (P.MsgPhi × (Fin m → P.MsgA))) =
        Real.logb 2 (Fintype.card P.MsgPhi) + (m : ℝ) * Real.logb 2 (Fintype.card P.MsgA) := by
      simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
      have hcp : (0 : ℝ) < (Fintype.card P.MsgPhi : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hca : (0 : ℝ) < (Fintype.card P.MsgA : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [Real.logb_mul hcp.ne' (by positivity), Real.logb_pow]
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hle_b : Real.logb 2 (Fintype.card P.MsgPhi) +
        (m : ℝ) * Real.logb 2 (Fintype.card P.MsgA) ≤ bPhi + (m : ℝ) * bA := by
      have := mul_le_mul_of_nonneg_left hA.le hm_nonneg
      linarith [hPhi.le]
    exact h1.trans (h2.trans (hcard ▸ hle_b))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  calc mutualInfo (ν.map fun o => (o.1, P.varPhi o, P.varAAll o)) / (m : ℝ)
      ≤ (bPhi + (m : ℝ) * bA) / (m : ℝ) := div_le_div_of_nonneg_right hmi_le hm_pos.le
    _ = bPhi / (m : ℝ) + bA := by field_simp

/-! ### Section 3.2: Min-Entropy of `S_Q` and `X` -/

/-- Exact marginal of `P.varSQ` under `P.fullJoint μS` is `μS`. -/
theorem fullJoint_map_varSQ {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) :
    (P.fullJoint μS).map P.varSQ = μS := by
  classical
  set ν := P.fullJoint μS
  have hmarg_S : ν.map Prod.fst = pi fun _ : Fin m => μS := fullJoint_map_fst P μS
  have hQvecS := fullJoint_Q_indep P μS Prod.fst (fun _ _ h _ _ => h)
  have hcomp : ν.map P.varSQ = ((ν.map fun o => (o.2.2.1, o.1)).map fun p => p.2 p.1) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, hQvecS, hmarg_S, PMF.map_bind]
  have hcoord : ∀ q : Fin m, ((pi fun _ : Fin m => μS).map fun vecS => vecS q) = μS := by
    intro q
    have hcp := congrArg (PMF.map Prod.fst) (pi_coord_prefix_law μS q)
    rw [PMF.map_comp, PMF.map_bind] at hcp
    simp only [PMF.map_comp, Function.comp_def] at hcp
    have hconst : ∀ s : BitString n,
        (pi fun _ : Fin m => μS).map (fun _ => s) = PMF.pure s := fun s => PMF.map_const _ s
    simp_rw [hconst, PMF.bind_pure] at hcp
    exact hcp
  simp_rw [PMF.map_comp, Function.comp_def, hcoord]
  exact PMF.bind_const _ _

/-- **Lemma 3.6 (`lem:min_entropy_s_i`)**:
Extracting good events `E_Q^1` (a deterministic function of `W`) and `E_Q^2` (a deterministic
function of `(W, S_Q)`) such that `Pr[E_Q^1] ≥ 1 - α`, `Pr[E_Q^2 | W = w] ≥ 1 - α` for every
good `w`, `Pr[E_Q] ≥ (1 - α)^2`, and
`H̃_∞(S_Q | W, E_Q = 1) ≥ H_∞(μS) - 2 B / α²` and
`H̃_∞(S_Q | Z, E_Q = 1) ≥ H_∞(μS) - 2 B / α² - 1`. -/
theorem lemma_min_entropy_s_q {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) {bPhi bA B α : ℝ}
    (hPhi : P.HasMsgPhiBound bPhi) (hA : P.HasMsgABound bA)
    (hB_ge : bPhi / (m : ℝ) + bA ≤ B) (hα0 : 0 < α) (hα1 : α < 1 / 10) (hB : α < B) :
    ∃ (E1 : P.VarWType m n → Bool) (E2 : P.VarWType m n × BitString n → Bool),
      let ν := P.fullJoint μS
      let ev1 : Set (P.FullOutcome m n) := {o | E1 (P.varW o) = true}
      let evQ : Set (P.FullOutcome m n) :=
        {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true}
      1 - α ≤ (ν.toOuterMeasure ev1).toReal ∧
      (∀ w, E1 w = true → w ∈ (ν.map P.varW).support →
        let condW := conditionalSnd (ν.map fun o => (P.varW o, P.varSQ o)) w
        ∃ hE2 : ∃ s ∈ {s | E2 (w, s) = true}, s ∈ condW.support,
          1 - α ≤ (condW.toOuterMeasure {s | E2 (w, s) = true}).toReal ∧
          minEntropy μS - 2 * B / α ^ 2 ≤
            minEntropy (condW.filter {s | E2 (w, s) = true} hE2)) ∧
      ∃ hEQ : ∃ o ∈ evQ, o ∈ ν.support,
        (1 - α) ^ 2 ≤ (ν.toOuterMeasure evQ).toReal ∧
        minEntropy μS - 2 * B / α ^ 2 ≤
          avgMinEntropy ((ν.filter evQ hEQ).map fun o => (P.varW o, P.varSQ o)) ∧
        minEntropy μS - 2 * B / α ^ 2 - 1 ≤
          avgMinEntropy ((ν.filter evQ hEQ).map fun o => (P.varZ o, P.varSQ o)) := by
  classical
  set ν := P.fullJoint μS
  set J := ν.map fun o => (P.varW o, P.varSQ o)
  have hJfst : J.map Prod.fst = ν.map P.varW := by rw [PMF.map_comp]; rfl
  have hJsnd : J.map Prod.snd = μS := by
    rw [PMF.map_comp]
    exact fullJoint_map_varSQ P μS
  -- Define `E1 w := decide (klDivBits (conditionalSnd J w) μS ≤ B / α)`:
  let E1 : P.VarWType m n → Bool := fun w => decide (klDivBits (conditionalSnd J w) μS ≤ B / α)
  -- Check `Pr[E1 = true] ≥ 1 - α` by Markov's inequality on `I(S_Q; W) = 𝔼_w[D_2(S_Q|_w ‖ μS)]`:
  have hMI : ∑ w : P.VarWType m n, ((ν.map P.varW) w).toReal *
      klDivBits (conditionalSnd J w) μS ≤ B := by
    have h1 := (claim_mutual_info_s_q P μS hPhi hA).trans hB_ge
    rwa [mutualInfo_eq_sum_klDivBits ν P.varSQ P.varW, fullJoint_map_varSQ P μS] at h1
  have hsupp_cond : ∀ w ∈ (ν.map P.varW).support, (conditionalSnd J w).support ⊆ μS.support := by
    intro w hw s hs
    have hwJ : w ∈ (J.map Prod.fst).support := by rwa [hJfst]
    rw [mem_support_conditionalSnd_iff J w hwJ] at hs
    rw [← hJsnd]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(w, s), hs, rfl⟩
  have hE1_prob : 1 - α ≤ (ν.toOuterMeasure {o | E1 (P.varW o) = true}).toReal := by
    have hbad : (ν.toOuterMeasure {o | E1 (P.varW o) = false}).toReal * (B / α) ≤ B := by
      have hbad_eq : (ν.toOuterMeasure {o | E1 (P.varW o) = false}).toReal =
          ∑ w : P.VarWType m n, if E1 w = false then ((ν.map P.varW) w).toReal else 0 := by
        have hmap := PMF.toOuterMeasure_map_apply P.varW ν {w | E1 w = false}
        rw [show P.varW ⁻¹' {w | E1 w = false} = {o | E1 (P.varW o) = false} from rfl] at hmap
        rw [← hmap, toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun w _ => by by_cases h : E1 w = false <;> simp [h]
      rw [hbad_eq, Finset.sum_mul]
      refine (Finset.sum_le_sum fun w _ => ?_).trans hMI
      by_cases h1 : E1 w = false
      · have hgt : B / α < klDivBits (conditionalSnd J w) μS := by
          dsimp [E1] at h1; simpa using h1
        simp only [h1, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left hgt.le ENNReal.toReal_nonneg
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1), zero_mul]
        by_cases hw : w ∈ (ν.map P.varW).support
        · exact mul_nonneg ENNReal.toReal_nonneg (klDivBits_nonneg (hsupp_cond w hw))
        · simp [(PMF.apply_eq_zero_iff (ν.map P.varW) w).mpr hw]
    have hB_pos : 0 < B := lt_trans hα0 hB
    have hbad_le : (ν.toOuterMeasure {o | E1 (P.varW o) = false}).toReal ≤ α := by
      have hdiv_pos : 0 < B / α := div_pos hB_pos hα0
      have h1 := (le_div_iff₀ hdiv_pos).mpr hbad
      have h2 : B / (B / α) = α := by field_simp
      linarith
    have hpart : (ν.toOuterMeasure {o | E1 (P.varW o) = true}).toReal +
        (ν.toOuterMeasure {o | E1 (P.varW o) = false}).toReal = 1 := by
      have := toOuterMeasure_toReal_add_compl ν {o | E1 (P.varW o) = true}
      have hcompl : ({o : P.FullOutcome m n | E1 (P.varW o) = true})ᶜ =
          {o | E1 (P.varW o) = false} := by
        ext o; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true]
      rwa [hcompl] at this
    linarith
  -- For each good `w`, apply `exists_event_minEntropy_of_klDivBits_le` to extract `E_w`:
  have hperW : ∀ w : P.VarWType m n, E1 w = true → w ∈ (ν.map P.varW).support →
      ∃ Eset : Set (BitString n), ∃ hE : ∃ s ∈ Eset, s ∈ (conditionalSnd J w).support,
        1 - α ≤ ((conditionalSnd J w).toOuterMeasure Eset).toReal ∧
        minEntropy μS - 2 * B / α ^ 2 ≤ minEntropy ((conditionalSnd J w).filter Eset hE) := by
    intro w hE1w hw
    have hkl : klDivBits (conditionalSnd J w) μS ≤ B / α := by
      dsimp [E1] at hE1w; exact of_decide_eq_true hE1w
    have ht : 1 < B / α := (one_lt_div hα0).mpr hB
    have hα' : 2 < 1 / α := by
      rw [lt_div_iff₀ hα0]; linarith
    obtain ⟨Eset, hE, hprob, hmin⟩ := exists_event_minEntropy_of_klDivBits_le
      (conditionalSnd J w) μS ht hα' (hsupp_cond w hw) hkl
    refine ⟨Eset, hE, ?_, ?_⟩
    · simp only [one_div, inv_inv] at hprob; exact hprob
    · have h2 : 2 * (1 / α) * (B / α) = 2 * B / α ^ 2 := by field_simp
      rwa [h2] at hmin
  let E2 : P.VarWType m n × BitString n → Bool := fun p =>
    if h : E1 p.1 = true ∧ p.1 ∈ (ν.map P.varW).support then
      decide (p.2 ∈ (hperW p.1 h.1 h.2).choose)
    else false
  have hE2_spec : ∀ w, E1 w = true → w ∈ (ν.map P.varW).support →
      ∃ hE2 : ∃ s ∈ {s | E2 (w, s) = true}, s ∈ (conditionalSnd J w).support,
        1 - α ≤ ((conditionalSnd J w).toOuterMeasure {s | E2 (w, s) = true}).toReal ∧
        minEntropy μS - 2 * B / α ^ 2 ≤
          minEntropy ((conditionalSnd J w).filter {s | E2 (w, s) = true} hE2) := by
    intro w hE1w hw
    have hset : {s : BitString n | E2 (w, s) = true} = (hperW w hE1w hw).choose := by
      ext s; simp only [E2, Set.mem_ofPred_eq, hE1w, hw, and_self, ↓reduceDIte, decide_eq_true_eq]
    rw [hset]
    exact (hperW w hE1w hw).choose_spec
  -- Now establish `Pr[evQ] ≥ (1 - α)^2` and both average min-entropy bounds:
  let evQ : Set (P.FullOutcome m n) :=
    {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true}
  have hprob_evQ : (1 - α) ^ 2 ≤ (ν.toOuterMeasure evQ).toReal := by
    have hevQ_eq : (ν.toOuterMeasure evQ).toReal =
        ∑ w : P.VarWType m n, if E1 w = true then
          ((ν.map P.varW) w).toReal *
            ((conditionalSnd J w).toOuterMeasure {s | E2 (w, s) = true}).toReal
        else 0 := by
      have hmap := PMF.toOuterMeasure_map_apply (fun o => (P.varW o, P.varSQ o)) ν
        {p : P.VarWType m n × BitString n | E1 p.1 = true ∧ E2 p = true}
      have hpre : (fun o => (P.varW o, P.varSQ o)) ⁻¹'
          {p | E1 p.1 = true ∧ E2 p = true} = evQ := rfl
      rw [hpre] at hmap
      rw [← hmap, toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : E1 w = true
      · rw [ite_eq_left_iff.mpr (fun hc => absurd h1 hc), toOuterMeasure_apply_toReal,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h2 : E2 (w, s) = true
        · have hmem : (w, s) ∈ {p : P.VarWType m n × BitString n | E1 p.1 = true ∧ E2 p = true} :=
            ⟨h1, h2⟩
          split_ifs with hc
          · rw [← ENNReal.toReal_mul, ← hJfst, marginal_mul_conditionalSnd]
          · exact absurd h2 hc
        · have hmem : (w, s) ∉ {p : P.VarWType m n × BitString n | E1 p.1 = true ∧ E2 p = true} :=
            fun hm => h2 hm.2
          split_ifs with hc
          · exact absurd hc h2
          · simp
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1)]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hmem : (w, s) ∉ {p : P.VarWType m n × BitString n | E1 p.1 = true ∧ E2 p = true} :=
          fun hm => h1 hm.1
        split_ifs
        rfl
    rw [hevQ_eq]
    have hE1_sum : (ν.toOuterMeasure {o | E1 (P.varW o) = true}).toReal =
        ∑ w : P.VarWType m n, if E1 w = true then ((ν.map P.varW) w).toReal else 0 := by
      have hmap := PMF.toOuterMeasure_map_apply P.varW ν {w | E1 w = true}
      rw [show P.varW ⁻¹' {w | E1 w = true} = {o | E1 (P.varW o) = true} from rfl] at hmap
      rw [← hmap, toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun w _ => by by_cases h : E1 w = true <;> simp [h]
    calc (1 - α) ^ 2
        = (1 - α) * (1 - α) := sq (1 - α)
      _ ≤ (ν.toOuterMeasure {o | E1 (P.varW o) = true}).toReal * (1 - α) :=
          mul_le_mul_of_nonneg_right hE1_prob (by linarith)
      _ = ∑ w : P.VarWType m n,
            (if E1 w = true then ((ν.map P.varW) w).toReal else 0) * (1 - α) := by
          rw [hE1_sum, Finset.sum_mul]
      _ ≤ ∑ w : P.VarWType m n, if E1 w = true then
            ((ν.map P.varW) w).toReal *
              ((conditionalSnd J w).toOuterMeasure {s | E2 (w, s) = true}).toReal
          else 0 := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases h1 : E1 w = true
          · simp only [h1, ↓reduceIte]
            by_cases hw : w ∈ (ν.map P.varW).support
            · exact mul_le_mul_of_nonneg_left (hE2_spec w h1 hw).choose_spec.1
                ENNReal.toReal_nonneg
            · simp [(PMF.apply_eq_zero_iff (ν.map P.varW) w).mpr hw]
          · simp [h1]
  have hEQ : ∃ o ∈ evQ, o ∈ ν.support :=
    (toOuterMeasure_toReal_pos_iff ν evQ).mp (lt_of_lt_of_le (by nlinarith) hprob_evQ)
  -- Identify the conditional distribution of `S_Q | (W = w, E_Q = 1)`:
  have havgW : minEntropy μS - 2 * B / α ^ 2 ≤
      avgMinEntropy ((ν.filter evQ hEQ).map fun o => (P.varW o, P.varSQ o)) := by
    refine avgMinEntropy_ge_of_forall_minEntropy_ge _ fun w hw => ?_
    set JW := (ν.filter evQ hEQ).map fun o => (P.varW o, P.varSQ o)
    have hJWfst : JW.map Prod.fst = (ν.filter evQ hEQ).map P.varW := by rw [PMF.map_comp]; rfl
    have hwf : ((ν.filter evQ hEQ).map P.varW) w ≠ 0 := by rwa [← hJWfst]
    obtain ⟨o₀, ho₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hwf
    rw [PMF.mem_support_filter_iff] at ho₀
    have hE1w : E1 (P.varW o₀) = true := ho₀.1.1
    have hw_supp : P.varW o₀ ∈ (ν.map P.varW).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨o₀, ho₀.2, rfl⟩
    obtain ⟨hE2, _, hmin⟩ := hE2_spec (P.varW o₀) hE1w hw_supp
    have hcond_eq : conditionalSnd JW (P.varW o₀) =
        (conditionalSnd J (P.varW o₀)).filter {s | E2 (P.varW o₀, s) = true} hE2 := by
      have hpE_ne0 : ν.toOuterMeasure evQ ≠ 0 :=
        (ENNReal.toReal_pos_iff.mp ((toOuterMeasure_toReal_pos_iff ν evQ).mpr hEQ)).1.ne'
      have hpE_ne_top : ν.toOuterMeasure evQ ≠ ⊤ := toOuterMeasure_ne_top ν evQ
      have hJw_ne0 : (ν.map P.varW) (P.varW o₀) ≠ 0 := hw_supp
      have hJw_ne_top : (ν.map P.varW) (P.varW o₀) ≠ ⊤ := PMF.apply_ne_top _ _
      have hce_ne0 : (conditionalSnd J (P.varW o₀)).toOuterMeasure
          {s | E2 (P.varW o₀, s) = true} ≠ 0 :=
        (ENNReal.toReal_pos_iff.mp ((toOuterMeasure_toReal_pos_iff _ _).mpr hE2)).1.ne'
      have hce_ne_top : (conditionalSnd J (P.varW o₀)).toOuterMeasure
          {s | E2 (P.varW o₀, s) = true} ≠ ⊤ := toOuterMeasure_ne_top _ _
      -- Check equality pointwise on `s : BitString n`:
      have hnum : ∀ s : BitString n,
          JW (P.varW o₀, s) =
            (if E2 (P.varW o₀, s) = true then J (P.varW o₀, s) else 0) /
              ν.toOuterMeasure evQ := by
        intro s
        rw [PMF.map_apply, PMF.map_apply]
        by_cases h2 : E2 (P.varW o₀, s) = true
        · rw [ite_eq_left_iff.mpr (fun hc => absurd h2 hc), div_eq_mul_inv,
            ← ENNReal.tsum_mul_right]
          refine tsum_congr fun o => ?_
          rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply]
          by_cases h1 : (P.varW o₀, s) = (P.varW o, P.varSQ o)
          · obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
            have ho_mem : o ∈ evQ := ⟨h1a ▸ hE1w, by rw [← h1a, ← h1b]; exact h2⟩
            split_ifs
            rw [Set.indicator_of_mem ho_mem]
          · simp [h1]
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h2), ENNReal.zero_div]
          refine tsum_eq_zero_iff.mpr fun o => ?_
          by_cases h1 : (P.varW o₀, s) = (P.varW o, P.varSQ o)
          · obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
            rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply]
            have ho_nmem : o ∉ evQ := fun hm => h2 (by rw [h1a, h1b]; exact hm.2)
            split_ifs
            rw [Set.indicator_of_notMem ho_nmem, zero_mul]
          · simp [h1]
      have hden : (JW.map Prod.fst) (P.varW o₀) =
          (ν.map P.varW) (P.varW o₀) *
            (conditionalSnd J (P.varW o₀)).toOuterMeasure {s | E2 (P.varW o₀, s) = true} /
              ν.toOuterMeasure evQ := by
        rw [map_fst_apply, tsum_fintype]
        simp_rw [hnum, ← ENNReal.sum_div]
        congr 1
        rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h2 : E2 (P.varW o₀, s) = true
        · simp only [h2, ↓reduceIte, Set.mem_ofPred_eq, Set.indicator_of_mem, ← hJfst,
            marginal_mul_conditionalSnd]
        · simp [h2]
      ext s
      rw [conditionalSnd_apply JW (P.varW o₀) hw, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
        ← div_eq_mul_inv, hnum s, hden]
      set m0 := (ν.map P.varW) (P.varW o₀) *
        (conditionalSnd J (P.varW o₀)).toOuterMeasure {s | E2 (P.varW o₀, s) = true}
      rw [div_eq_mul_inv m0,
        div_eq_mul_inv ((if E2 (P.varW o₀, s) = true then J (P.varW o₀, s) else 0) /
          ν.toOuterMeasure evQ),
        div_eq_mul_inv (if E2 (P.varW o₀, s) = true then J (P.varW o₀, s) else 0),
        ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hpE_ne0))
          (Or.inr (ENNReal.inv_ne_zero.mpr hpE_ne_top)),
        inv_inv, mul_comm m0⁻¹, mul_assoc, ← mul_assoc (ν.toOuterMeasure evQ)⁻¹,
        ENNReal.inv_mul_cancel hpE_ne0 hpE_ne_top, one_mul, ← div_eq_mul_inv]
      by_cases h2 : E2 (P.varW o₀, s) = true
      · simp only [h2, ↓reduceIte, Set.mem_ofPred_eq, Set.indicator_of_mem, m0]
        rw [conditionalSnd_apply J (P.varW o₀) (by rwa [hJfst]), hJfst,
          div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl hJw_ne0) (Or.inl hJw_ne_top), mul_assoc]
      · simp [h2]
    rw [hcond_eq]
    exact hmin
  -- Apply `lemma_dors` adding `B_Q : Bool` (`log₂ 2 = 1`):
  have havgZ : minEntropy μS - 2 * B / α ^ 2 - 1 ≤
      avgMinEntropy ((ν.filter evQ hEQ).map fun o => (P.varZ o, P.varSQ o)) := by
    have hdors := (lemma_dors ((ν.filter evQ hEQ).map fun o =>
      ((P.varBQ o, P.varW o), P.varSQ o))).2
    have hdors1 := (lemma_dors ((ν.filter evQ hEQ).map fun o =>
      ((P.varBQ o, P.varW o), P.varSQ o))).1
    have hle := hdors1.trans hdors
    simp only [PMF.map_comp, Function.comp_def, Fintype.card_bool, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hle
    have heq := avgMinEntropy_map_fst_of_injective
      ((ν.filter evQ hEQ).map fun o => ((P.varBQ o, P.varW o), P.varSQ o)) Prod.swap_injective
    rw [PMF.map_comp] at heq
    change avgMinEntropy ((ν.filter evQ hEQ).map fun o => (P.varZ o, P.varSQ o)) = _ at heq
    linarith
  exact ⟨E1, E2, hE1_prob, hE2_spec, hEQ, hprob_evQ, havgW, havgZ⟩

/-- **Lemma 3.7 (`lem:min_entropy_x`)**:
For any deterministic events `E1(W)` and `E2(W, S_Q)` whose conjunction `E_Q` has
`Pr[E_Q] ≥ (1 - α)^2` with `0 < α < 1/10`, and `|Φ(U)| ≤ bPhi`, we have
`H̃_∞(X | Z, E_Q = 1) ≥ n - bPhi - 10 α - 1`. -/
theorem lemma_min_entropy_x {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) {bPhi α : ℝ} (hPhi : P.HasMsgPhiBound bPhi)
    (hα0 : 0 < α) (hα1 : α < 1 / 10)
    (E1 : P.VarWType m n → Bool) (E2 : P.VarWType m n × BitString n → Bool)
    (hEQ : ∃ o ∈ {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true},
      o ∈ (P.fullJoint μS).support)
    (hprob : (1 - α) ^ 2 ≤
      ((P.fullJoint μS).toOuterMeasure
        {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true}).toReal) :
    (n : ℝ) - bPhi - 10 * α - 1 ≤
      avgMinEntropy (((P.fullJoint μS).filter
        {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true} hEQ).map
        fun o => (P.varZ o, P.varX o)) := by
  classical
  set ν := P.fullJoint μS
  set evQ : Set (P.FullOutcome m n) :=
    {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true}
  -- Step 1: `H̃_∞(X | vecS, Q, rA) ≥ n` since `X` is uniform and independent of `(vecS, Q, rA)`.
  let K : P.FullOutcome m n → (Fin m → BitString n) × Fin m × P.RandA :=
    fun o => (o.1, o.2.2.1, o.2.2.2.2.1)
  have hX_base : (n : ℝ) ≤ avgMinEntropy (ν.map fun o => (K o, P.varX o)) := by
    refine avgMinEntropy_ge_of_forall_minEntropy_ge _ fun k hk => ?_
    have hcond_eq : conditionalSnd (ν.map fun o => (K o, P.varX o)) k =
        uniformOfFintype (BitString n) := by
      rcases k with ⟨ks, kq, kr⟩
      -- For fixed `k = (ks, kq, kr)`, `ν.map (K, X)` at `(k, x)` is `Unif(x) * (ν.map K) k`:
      have hprod : ∀ x : BitString n,
          (ν.map fun o => (K o, P.varX o)) ((ks, kq, kr), x) =
            ((ν.map fun o => (K o, P.varX o)).map Prod.fst) (ks, kq, kr) *
              uniformOfFintype (BitString n) x := by
        -- Compute `(ν.map (K, X)) (k, x)` directly using `fullJoint_apply`:
        have hkx : ∀ x : BitString n,
            (ν.map fun o => (K o, P.varX o)) ((ks, kq, kr), x) =
              uniformOfFintype (BitString n) x *
                ((pi fun _ : Fin m => μS) ks *
                  ((uniformOfFintype (Fin m)) kq * P.randADist kr)) := by
          intro x
          rw [PMF.map_apply, tsum_fintype]
          simp only [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single ks]
          · rw [Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single kq]
              · dsimp only [ν]
                simp_rw [fullJoint_apply]
                have hinner : ∀ rPhi : P.RandPhi, ∀ rA : P.RandA, ∀ rB : P.RandB,
                    (if ((ks, kq, kr), x) = (K (ks, x, kq, rPhi, rA, rB),
                        P.varX (ks, x, kq, rPhi, rA, rB)) then
                      (pi fun _ : Fin m => μS) ks * (uniformOfFintype (BitString n) x *
                        (uniformOfFintype (Fin m) kq *
                          (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB))))
                    else 0) =
                    (if rA = kr then
                      (pi fun _ : Fin m => μS) ks * (uniformOfFintype (BitString n) x *
                        (uniformOfFintype (Fin m) kq *
                          (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB))))
                    else 0) := by
                  intro rPhi rA rB
                  by_cases hr : rA = kr
                  · subst hr; simp [K, P.varX_mk]
                  · simp [K, P.varX_mk, hr, Ne.symm hr]
                simp_rw [hinner]
                have hp := P.randPhiDist.tsum_coe
                have hb := P.randBDist.tsum_coe
                simp only [tsum_fintype] at hp hb
                have hsum_rA : ∀ rPhi : P.RandPhi,
                    ∑ rA : P.RandA, ∑ rB : P.RandB,
                      (if rA = kr then
                        (pi fun _ : Fin m => μS) ks * (uniformOfFintype (BitString n) x *
                          (uniformOfFintype (Fin m) kq *
                            (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB))))
                      else 0) =
                    P.randPhiDist rPhi * (uniformOfFintype (BitString n) x *
                      ((pi fun _ : Fin m => μS) ks *
                        ((uniformOfFintype (Fin m)) kq * P.randADist kr))) := by
                  intro rPhi
                  rw [Finset.sum_eq_single kr]
                  · simp only [↓reduceIte, ← Finset.mul_sum, hb, mul_one]; ring
                  · intro rA _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp_rw [hsum_rA, ← Finset.sum_mul, hp, one_mul]
              · intro q _ hne
                refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => by simp [K, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hne
              refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                  simp [P.varX_mk, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro s' _ hne
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [K, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        intro x
        rw [map_fst_apply, tsum_fintype]
        simp_rw [hkx]
        rw [← Finset.sum_mul]
        have hx := (uniformOfFintype (BitString n)).tsum_coe
        rw [tsum_fintype] at hx
        rw [hx, one_mul, mul_comm]
      ext x
      rw [conditionalSnd_apply _ _ hk, hprod x, mul_comm,
        ENNReal.mul_div_cancel_right hk (PMF.apply_ne_top _ _)]
    rw [hcond_eq, minEntropy_uniformOfFintype, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  -- Step 2: Apply `lemma_dors` adding `P.varPhi o : P.MsgPhi` (`|MsgPhi| ≤ 2^bPhi`):
  have hX_phi : (n : ℝ) - bPhi ≤
      avgMinEntropy (ν.map fun o => ((P.varPhi o, K o), P.varX o)) := by
    have hdors := (lemma_dors (ν.map fun o => ((P.varPhi o, K o), P.varX o))).1.trans
      (lemma_dors (ν.map fun o => ((P.varPhi o, K o), P.varX o))).2
    simp only [PMF.map_comp, Function.comp_def] at hdors
    linarith [hX_base, hPhi.le]
  -- Step 3: Append deterministic `E_Q` indicator and condition on `E_Q = true`:
  let eqBool : P.FullOutcome m n → Bool :=
    fun o => E1 (P.varW o) && E2 (P.varW o, P.varSQ o)
  have hdet_eq : ∀ o : P.FullOutcome m n,
      let k := (P.varPhi o, K o)
      let w : P.VarWType m n := (k.1, P.alice k.2.1 k.1 k.2.2.2,
        MultiphaseProtocol25.prefixVecS k.2.1 k.2.2.1, k.2.2.1)
      P.varW o = w ∧ P.varSQ o = k.2.1 k.2.2.1 := fun _ => ⟨rfl, rfl⟩
  let detEQ : P.MsgPhi × ((Fin m → BitString n) × Fin m × P.RandA) → Bool := fun k =>
    let w : P.VarWType m n := (k.1, P.alice k.2.1 k.1 k.2.2.2,
      MultiphaseProtocol25.prefixVecS k.2.1 k.2.2.1, k.2.2.1)
    E1 w && E2 (w, k.2.1 k.2.2.1)
  have hadd_eq : avgMinEntropy (ν.map fun o => ((eqBool o, (P.varPhi o, K o)), P.varX o)) =
      avgMinEntropy (ν.map fun o => ((P.varPhi o, K o), P.varX o)) := by
    have hinj : Function.Injective
        (fun k : P.MsgPhi × ((Fin m → BitString n) × Fin m × P.RandA) => (detEQ k, k)) :=
      fun _ _ h => congrArg Prod.snd h
    have h := avgMinEntropy_map_fst_of_injective
      (ν.map fun o => ((P.varPhi o, K o), P.varX o)) hinj
    rw [PMF.map_comp] at h
    exact h
  have hcond_eq : avgMinEntropy ((ν.filter evQ hEQ).map fun o => ((P.varPhi o, K o), P.varX o)) ≥
      Real.logb 2 ((ν.toOuterMeasure evQ).toReal) +
        avgMinEntropy (ν.map fun o => ((eqBool o, (P.varPhi o, K o)), P.varX o)) := by
    set J0 := ν.map fun o => ((eqBool o, (P.varPhi o, K o)), P.varX o)
    have htrue : true ∈ (J0.map fun t => t.1.1).support := by
      rw [PMF.map_comp]
      obtain ⟨o, ho, hsupp⟩ := hEQ
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨o, hsupp, Bool.and_eq_true_iff.mpr ho⟩
    have h := avgMinEntropy_cond_true_ge J0 htrue
    have hmarg_true : ((J0.map fun t => t.1.1) true).toReal = (ν.toOuterMeasure evQ).toReal := by
      congr 1
      rw [PMF.map_comp, PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun o => ?_
      by_cases ho : o ∈ evQ
      · have heqT : eqBool o = true := Bool.and_eq_true_iff.mpr ho
        rw [Set.indicator_of_mem ho]
        simp [heqT]
      · have heqF : eqBool o = false := by
          cases h : eqBool o
          · rfl
          · exfalso; apply ho; exact Bool.and_eq_true_iff.mp h
        rw [Set.indicator_of_notMem ho]
        simp [heqF]
    have hcond_law : conditionalSnd (J0.map fun t => (t.1.1, (t.1.2, t.2))) true =
        (ν.filter evQ hEQ).map fun o => ((P.varPhi o, K o), P.varX o) := by
      have hfst : (J0.map fun t => (t.1.1, (t.1.2, t.2))).map Prod.fst = J0.map fun t => t.1.1 := by
        rw [PMF.map_comp]; rfl
      have htrue' : true ∈ ((J0.map fun t => (t.1.1, (t.1.2, t.2))).map Prod.fst).support := by
        rwa [hfst]
      have hmap_eq : (J0.map fun t => (t.1.1, (t.1.2, t.2))) =
          ν.map fun o => (eqBool o, ((P.varPhi o, K o), P.varX o)) := by
        rw [PMF.map_comp]; rfl
      have hmap_fst : (J0.map fun t => t.1.1) = ν.map eqBool := by
        rw [PMF.map_comp]; rfl
      have hdenom : (ν.map eqBool) true = ν.toOuterMeasure evQ := by
        rw [PMF.map_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun o => ?_
        by_cases ho : o ∈ evQ
        · have heqT : eqBool o = true := Bool.and_eq_true_iff.mpr ho
          rw [Set.indicator_of_mem ho]
          simp [heqT]
        · have heqF : eqBool o = false := by
            cases h : eqBool o
            · rfl
            · exfalso; apply ho; exact Bool.and_eq_true_iff.mp h
          rw [Set.indicator_of_notMem ho]
          simp [heqF]
      ext y
      rw [conditionalSnd_apply _ _ htrue', hfst, hmap_eq, hmap_fst, hdenom,
        PMF.map_apply, PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun o => ?_
      rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply]
      by_cases ho : o ∈ evQ <;> by_cases hy : y = ((P.varPhi o, K o), P.varX o)
      · have heqT : eqBool o = true := Bool.and_eq_true_iff.mpr ho
        simp [ho, hy, heqT]
      · simp [hy]
      · have heqF : eqBool o = false := by
          cases h : eqBool o
          · rfl
          · exfalso; apply ho; exact Bool.and_eq_true_iff.mp h
        simp [ho, hy, heqF]
      · simp [hy]
    rw [hmarg_true, hcond_law] at h
    exact h
  -- Bound `log₂ Pr[evQ] ≥ log₂((1 - α)^2) ≥ -10 α` for `0 < α < 1/10`:
  have hlog_ge : -(10 : ℝ) * α ≤ Real.logb 2 ((ν.toOuterMeasure evQ).toReal) := by
    have h1mα : (0 : ℝ) < 1 - α := by linarith
    have hsq_pos : (0 : ℝ) < (1 - α) ^ 2 := by positivity
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsq_pos hprob
    have hlog_inv : Real.log ((1 - α)⁻¹) ≤ 2 * α := by
      have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mα)
      have hfrac : (1 - α)⁻¹ - 1 = α / (1 - α) := by field_simp; ring
      rw [hfrac] at hle
      have hdiv : α / (1 - α) ≤ 2 * α := by
        rw [div_le_iff₀ h1mα]; nlinarith
      exact hle.trans hdiv
    have hlog_1mα : -(2 * α) ≤ Real.log (1 - α) := by
      rw [Real.log_inv] at hlog_inv; linarith
    have hlogb_sq : Real.logb 2 ((1 - α) ^ 2) = 2 * Real.log (1 - α) / Real.log 2 := by
      rw [Real.logb_pow, Real.logb]; ring
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hln2_gt : (69 / 100 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hstep : -(10 : ℝ) * α ≤ 2 * Real.log (1 - α) / Real.log 2 := by
      rw [le_div_iff₀ hln2_pos]
      nlinarith
    linarith [h1, hlogb_sq]
  -- Step 4: Drop `(vecS, rA)` keeping `P.varW o` via `claim_conditioning_infty`:
  have hdrop : avgMinEntropy ((ν.filter evQ hEQ).map fun o => ((P.varPhi o, K o), P.varX o)) ≤
      avgMinEntropy ((ν.filter evQ hEQ).map fun o => (P.varW o, P.varX o)) := by
    let eDrop : P.MsgPhi × ((Fin m → BitString n) × Fin m × P.RandA) →
        P.VarWType m n × ((Fin m → BitString n) × P.RandA) :=
      fun k => ((k.1, P.alice k.2.1 k.1 k.2.2.2,
        MultiphaseProtocol25.prefixVecS k.2.1 k.2.2.1, k.2.2.1), (k.2.1, k.2.2.2))
    have heDrop_inj : Function.Injective eDrop := by
      rintro ⟨p₁, s₁, q₁, r₁⟩ ⟨p₂, s₂, q₂, r₂⟩ h
      simp only [eDrop, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, _, _, rfl⟩, rfl, rfl⟩ := h
      rfl
    have heq := avgMinEntropy_map_fst_of_injective
      ((ν.filter evQ hEQ).map fun o => ((P.varPhi o, K o), P.varX o)) heDrop_inj
    have hle := claim_conditioning_infty
      ((ν.filter evQ hEQ).map fun o => ((P.varW o, (o.1, o.2.2.2.2.1)), P.varX o))
    simp only [PMF.map_comp, Function.comp_def] at heq hle
    exact heq.symm.le.trans hle
  -- Step 5: Apply `lemma_dors` adding `P.varBQ o : Bool` (`log₂ 2 = 1`):
  have hdorsZ : avgMinEntropy ((ν.filter evQ hEQ).map fun o => (P.varW o, P.varX o)) - 1 ≤
      avgMinEntropy ((ν.filter evQ hEQ).map fun o => (P.varZ o, P.varX o)) := by
    have hdors := (lemma_dors ((ν.filter evQ hEQ).map fun o =>
      ((P.varBQ o, P.varW o), P.varX o))).1.trans
      (lemma_dors ((ν.filter evQ hEQ).map fun o =>
        ((P.varBQ o, P.varW o), P.varX o))).2
    simp only [PMF.map_comp, Function.comp_def, Fintype.card_bool, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hdors
    have heq := avgMinEntropy_map_fst_of_injective
      ((ν.filter evQ hEQ).map fun o => ((P.varBQ o, P.varW o), P.varX o)) Prod.swap_injective
    rw [PMF.map_comp] at heq
    change avgMinEntropy ((ν.filter evQ hEQ).map fun o => (P.varZ o, P.varX o)) = _ at heq
    linarith
  linarith

end Papers.arxiv_2603_25914
