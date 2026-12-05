module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.HashFamily.Collisions
public import CslibFrontier.Probability.KWiseIndependent.DoubleTabulation
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Hashing, Simple Tabulation Core, and `𝔽₂` Max-Load Bound (Section 2.3)

This module provides the core hashing definitions and `𝔽₂`-linear-algebraic machinery for
Section 2.3 of Hutton and Melrod, *High Probability Work Efficient Parallel Algorithms*
(`arXiv:2603.00898`, `main.tex:347-380`):

* **2-universal hashing (`main.tex:352-354`)**: collision probability `≤ 1/2` into `[m_b^K]`
  (`K ≥ 3`) via `Cslib.Probability.IsTwoUniversal`, and explicit Carter–Wegman construction
  `h_{a,b}(x) = ((ax + b) mod p) mod m`.
* **Simple tabulation hashing (`main.tex:355-364`)**: reuses `Cslib.Probability.simpleTabEval`
  and establishes the `𝔽₂`-rank small-set max-load bound (`simpleTab_smallSet_maxLoad`).
* **Sharp Chernoff rate function `Φ(μ, t)`**: monotonicity, quadratic lower bound, and scaling
  properties used in the inductive proof of Pătraşcu–Thorup.

## Main definitions

* `Papers.arxiv_2603_00898.SimpleTabSeed`: `c` lookup tables `Fin c → α → Fin (2 ^ w)`.
* `Papers.arxiv_2603_00898.simpleTabHash`: simple tabulation hash via
  `Cslib.Probability.simpleTabEval`.
* `Papers.arxiv_2603_00898.simpleTabLoad`, `queryLoad`, `tabProb`.
* `Papers.arxiv_2603_00898.chernoffPhi`: `Φ(μ, t) = (μ + t) log(1 + t / μ) - t`.

## Main results

* `Papers.arxiv_2603_00898.twoUniversal_collision_prob_le_half`.
* `Papers.arxiv_2603_00898.exists_twoUniversalHash_fin`.
* `Papers.arxiv_2603_00898.simpleTab_smallSet_maxLoad`.
-/

public section

namespace Papers.arxiv_2603_00898

open Cslib.Probability Cslib.BitString MeasureTheory
open scoped BigOperators ENNReal

/-! ### Section 2.3.1: 2-Universal Hashing (`main.tex:352-354`) -/

/-- **Collision probability bound for local semisorting** (`main.tex:484-485, 734-741`):
if `hash` is 2-universal into `Fin (m_b ^ K)` with `K ≥ 3` and `m_b ≥ 1`, then on any set `S`
of `D ≤ m_b` distinct keys, a collision occurs with probability at most `1 / 2`.
Directly applies `Cslib.Probability.IsTwoUniversal.toOuterMeasure_not_injOn_le`. -/
theorem twoUniversal_collision_prob_le_half {Seed U : Type*} {m_b K : ℕ}
    (hm : 1 ≤ m_b) (hK : 3 ≤ K) {seed : PMF Seed} {hash : Seed → U → Fin (m_b ^ K)}
    (hh : IsTwoUniversal seed hash) (S : Finset U) (hS : S.card ≤ m_b) :
    seed.toOuterMeasure {i | ¬Set.InjOn (hash i) S} ≤ (2 : ℝ≥0∞)⁻¹ := by
  refine hh.toOuterMeasure_not_injOn_le S ?_
  rw [Fintype.card_fin]
  calc S.card ^ 2 ≤ m_b ^ 2 := Nat.pow_le_pow_left hS 2
    _ ≤ m_b ^ K := Nat.pow_le_pow_right hm (by omega)

/-- Concrete Carter–Wegman 2-universal hash family `h_{a,b}(x) = ((ax + b) mod p) mod m`
(`main.tex:353`): for every finite universe `Fin U` and range `Fin m` (`m ≥ 1`), there exists a
finite seed space with uniform distribution and a 2-universal hash family `Fin U → Fin m`. -/
theorem exists_twoUniversalHash_fin (U m : ℕ) (hm : 1 ≤ m) :
    ∃ (Seed : Type) (_ : Fintype Seed) (_ : Nonempty Seed) (hash : Seed → Fin U → Fin m),
      IsTwoUniversal (PMF.uniformOfFintype Seed) hash := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max U (max m 2))
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hp_ge_U : U ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp_ge_2 : 2 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp_ge
  have hm_pos : 0 < m := hm
  let Seed := (ZMod p)ˣ × ZMod p
  let hash : Seed → Fin U → Fin m := fun s x =>
    ⟨((s.1 : ZMod p) * (x.val : ZMod p) + s.2).val % m, Nat.mod_lt _ hm_pos⟩
  refine ⟨Seed, inferInstance, ⟨(1, 0)⟩, hash, ?_⟩
  have hcard_seed : Fintype.card Seed = (p - 1) * p := by
    simp only [Seed, Fintype.card_prod, Fintype.card_units, ZMod.card]
  refine (IsUniversalHash.of_card_le (c := p * ((p - 1) / m)) ?_).mono ?_
  · intro x y hxy
    have hxy_z : ((x.val : ZMod p) - (y.val : ZMod p)) ≠ 0 := by
      intro hsub
      have heq : (x.val : ZMod p) = (y.val : ZMod p) := sub_eq_zero.mp hsub
      have hval : x.val = y.val := by
        have hxlt : x.val < p := lt_of_lt_of_le x.isLt hp_ge_U
        have hylt : y.val < p := lt_of_lt_of_le y.isLt hp_ge_U
        have := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at this
      exact hxy (Fin.ext hval)
    let phi : Seed → ZMod p × ZMod p := fun s =>
      ((s.1 : ZMod p) * (x.val : ZMod p) + s.2, (s.1 : ZMod p) * (y.val : ZMod p) + s.2)
    have hphi_inj : Function.Injective phi := by
      intro s₁ s₂ heq
      have h1 : (s₁.1 : ZMod p) * (x.val : ZMod p) + s₁.2 =
          (s₂.1 : ZMod p) * (x.val : ZMod p) + s₂.2 := congrArg Prod.fst heq
      have h2 : (s₁.1 : ZMod p) * (y.val : ZMod p) + s₁.2 =
          (s₂.1 : ZMod p) * (y.val : ZMod p) + s₂.2 := congrArg Prod.snd heq
      have hdiff : ((s₁.1 : ZMod p) - (s₂.1 : ZMod p)) *
          ((x.val : ZMod p) - (y.val : ZMod p)) = 0 := by
        have hsub : (s₁.1 : ZMod p) * (x.val : ZMod p) - (s₁.1 : ZMod p) * (y.val : ZMod p) =
            (s₂.1 : ZMod p) * (x.val : ZMod p) - (s₂.1 : ZMod p) * (y.val : ZMod p) := by
          have := congrArg₂ (· - ·) h1 h2
          simpa [add_sub_add_right_eq_sub] using this
        calc ((s₁.1 : ZMod p) - (s₂.1 : ZMod p)) * ((x.val : ZMod p) - (y.val : ZMod p))
            = ((s₁.1 : ZMod p) * (x.val : ZMod p) - (s₁.1 : ZMod p) * (y.val : ZMod p)) -
              ((s₂.1 : ZMod p) * (x.val : ZMod p) - (s₂.1 : ZMod p) * (y.val : ZMod p)) := by ring
          _ = 0 := sub_eq_zero.mpr hsub
      have ha_eq : (s₁.1 : ZMod p) = (s₂.1 : ZMod p) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hxy_z)
      have hb_eq : s₁.2 = s₂.2 := by
        rw [ha_eq] at h1
        exact add_left_cancel h1
      exact Prod.ext (Units.ext ha_eq) hb_eq
    have hphi_ne : ∀ s : Seed, (phi s).1 ≠ (phi s).2 := by
      intro s heq
      have h0 : (s.1 : ZMod p) * ((x.val : ZMod p) - (y.val : ZMod p)) = 0 := by
        have hsub : (s.1 : ZMod p) * (x.val : ZMod p) - (s.1 : ZMod p) * (y.val : ZMod p) = 0 :=
          sub_eq_zero.mpr (add_right_cancel heq)
        rwa [mul_sub]
      exact s.1.ne_zero ((mul_eq_zero.mp h0).resolve_right hxy_z)
    let T : Finset (ZMod p × ZMod p) :=
      Finset.univ.filter fun uv => uv.1 ≠ uv.2 ∧ uv.1.val % m = uv.2.val % m
    have hmap_sub : (Finset.univ.filter fun s : Seed => hash s x = hash s y).image phi ⊆ T := by
      intro uv huv
      rcases Finset.mem_image.mp huv with ⟨s, hs, rfl⟩
      rw [Finset.mem_filter] at hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hphi_ne s, ?_⟩
      exact congrArg Fin.val hs.2
    have hcard_le : (Finset.univ.filter fun s : Seed => hash s x = hash s y).card ≤ T.card := by
      rw [← Finset.card_image_of_injective _ hphi_inj]
      exact Finset.card_le_card hmap_sub
    have hT_le : T.card ≤ p * ((p - 1) / m) := by
      have hfiber : T.card = ∑ u : ZMod p,
          (Finset.univ.filter fun v : ZMod p => u ≠ v ∧ u.val % m = v.val % m).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun uv _ => ⟨uv.1, uv.2⟩) ?_ ?_ ?_
        · intro uv huv
          rw [Finset.mem_filter] at huv
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.2⟩⟩
        · intro uv₁ _ uv₂ _ h
          rcases uv₁ with ⟨u₁, v₁⟩
          rcases uv₂ with ⟨u₂, v₂⟩
          cases h
          rfl
        · intro ⟨u, v⟩ h
          rw [Finset.mem_sigma, Finset.mem_filter] at h
          exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2⟩, rfl⟩
      rw [hfiber]
      have heach : ∀ u : ZMod p,
          (Finset.univ.filter fun v : ZMod p => u ≠ v ∧ u.val % m = v.val % m).card ≤
            (p - 1) / m := by
        intro u
        let S_u := Finset.univ.filter fun v : ZMod p => u ≠ v ∧ u.val % m = v.val % m
        let q : ZMod p → ℕ := fun v => v.val / m
        have hq_inj : Set.InjOn q S_u := by
          intro v₁ hv₁ v₂ hv₂ hq
          rw [Finset.mem_coe, Finset.mem_filter] at hv₁ hv₂
          have hv12 : v₁.val = v₂.val := by
            have h1 := (Nat.div_add_mod v₁.val m).symm
            have h2 := (Nat.div_add_mod v₂.val m).symm
            have hmod : v₁.val % m = v₂.val % m := hv₁.2.2.symm.trans hv₂.2.2
            have hq' : v₁.val / m = v₂.val / m := hq
            rw [hq', hmod] at h1
            omega
          exact ZMod.val_injective p hv12
        have hq_range : S_u.image q ⊆ (Finset.range ((p - 1) / m + 1)).erase (u.val / m) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
          rw [Finset.mem_filter] at hv
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr ?_⟩
          · intro hqeq
            have hv_eq : v.val = u.val := by
              have h1 := (Nat.div_add_mod v.val m).symm
              have h2 := (Nat.div_add_mod u.val m).symm
              have hq' : v.val / m = u.val / m := hqeq
              have hmod : v.val % m = u.val % m := hv.2.2.symm
              rw [hq', hmod] at h1
              omega
            exact hv.2.1 (ZMod.val_injective p hv_eq).symm
          · have hv_le : v.val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt v)
            exact Nat.lt_succ_of_le (Nat.div_le_div_right hv_le)
        have hu_mem : u.val / m ∈ Finset.range ((p - 1) / m + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
            (Nat.le_sub_one_of_lt (ZMod.val_lt u))))
        calc S_u.card = (S_u.image q).card := (Finset.card_image_of_injOn hq_inj).symm
          _ ≤ ((Finset.range ((p - 1) / m + 1)).erase (u.val / m)).card :=
              Finset.card_le_card hq_range
          _ = (p - 1) / m := by
              rw [Finset.card_erase_of_mem hu_mem, Finset.card_range, Nat.add_sub_cancel]
      calc ∑ u : ZMod p,
              (Finset.univ.filter fun v : ZMod p => u ≠ v ∧ u.val % m = v.val % m).card
          ≤ ∑ _u : ZMod p, ((p - 1) / m) := Finset.sum_le_sum fun u _ => heach u
        _ = p * ((p - 1) / m) := by simp [ZMod.card]
    exact hcard_le.trans hT_le
  · rw [hcard_seed, Fintype.card_fin]
    have hmul : (p * ((p - 1) / m)) * m ≤ (p - 1) * p := by
      have h1 : ((p - 1) / m) * m ≤ p - 1 := Nat.div_mul_le_self (p - 1) m
      calc (p * ((p - 1) / m)) * m = p * (((p - 1) / m) * m) := by ring
        _ ≤ p * (p - 1) := Nat.mul_le_mul_left p h1
        _ = (p - 1) * p := by ring
    have hden_pos : (0 : ℝ≥0∞) < ((p - 1) * p : ℕ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have hden_ne_top : (((p - 1) * p : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hm_ne_zero : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm_pos.ne'
    have hm_ne_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.div_le_iff hden_pos.ne' hden_ne_top, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl hm_ne_zero) (Or.inl hm_ne_top)]
    exact_mod_cast hmul

/-! ### Section 2.3.2: Simple Tabulation Hashing & `𝔽₂` Rank Bound (`main.tex:355-364`) -/

/-- Seed (random lookup tables) for `c`-character simple tabulation hashing from `Fin c → α`
into `Fin (2 ^ w)` (`main.tex:357-362`). -/
abbrev SimpleTabSeed (c : ℕ) (α : Type*) (w : ℕ) : Type _ :=
  Fin c → α → Fin (2 ^ w)

/-- Simple tabulation hash `h(x) = T_1[x_1] ⊕ ⋯ ⊕ T_c[x_c]` (`main.tex:361`), directly reusing
`Cslib.Probability.simpleTabEval`. -/
@[expose] def simpleTabHash {c w : ℕ} {α : Type*} (T : SimpleTabSeed c α w) (x : Fin c → α) :
    Fin (2 ^ w) :=
  Cslib.Probability.simpleTabEval T x

/-- `simpleTabHash` agrees with `Cslib.Probability.simpleTabEval`. -/
theorem simpleTabHash_eq_eval {c w : ℕ} {α : Type*} (T : SimpleTabSeed c α w) (x : Fin c → α) :
    simpleTabHash T x = Cslib.Probability.simpleTabEval T x := rfl

/-- Number of balls in `S` hashing to bin `b` under simple tabulation table `T`. -/
@[expose] def simpleTabLoad {c w : ℕ} {α : Type*} (T : SimpleTabSeed c α w)
    (S : Finset (Fin c → α)) (b : Fin (2 ^ w)) : ℕ :=
  (S.filter fun x => simpleTabHash T x = b).card

/-- Characterization of `simpleTabLoad` as the filtered fiber cardinality. -/
theorem simpleTabLoad_eq_card_filter {c w : ℕ} {α : Type*} (T : SimpleTabSeed c α w)
    (S : Finset (Fin c → α)) (b : Fin (2 ^ w)) :
    simpleTabLoad T S b = (S.filter fun x => simpleTabHash T x = b).card := rfl

/-- Summing `simpleTabLoad` across all bins equals `S.card`. -/
theorem sum_simpleTabLoad {c w : ℕ} {α : Type*} (T : SimpleTabSeed c α w)
    (S : Finset (Fin c → α)) :
    ∑ b : Fin (2 ^ w), simpleTabLoad T S b = S.card :=
  (Finset.card_eq_sum_card_fiberwise (f := simpleTabHash T)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

/-- `simpleTabLoad` on the empty set is `0`. -/
@[simp]
theorem simpleTabLoad_empty {c w : ℕ} {α : Type*} (T : SimpleTabSeed c α w) (b : Fin (2 ^ w)) :
    simpleTabLoad T ∅ b = 0 := by
  simp [simpleTabLoad]

/-- Query-determined bin load `X_q` from Theorem 2.5 (`thm:tab-chernoff`, `main.tex:369`):
number of balls in `S` hashing to `binOf (h(q))`. -/
@[expose] def queryLoad {c w : ℕ} {α : Type*} (T : SimpleTabSeed c α w)
    (S : Finset (Fin c → α)) (q : Fin c → α) (binOf : Fin (2 ^ w) → Fin (2 ^ w)) : ℕ :=
  simpleTabLoad T S (binOf (simpleTabHash T q))

/-- `queryLoad` evaluates `simpleTabLoad` at `binOf (simpleTabHash T q)`. -/
theorem queryLoad_eq_simpleTabLoad {c w : ℕ} {α : Type*} (T : SimpleTabSeed c α w)
    (S : Finset (Fin c → α)) (q : Fin c → α) (binOf : Fin (2 ^ w) → Fin (2 ^ w)) :
    queryLoad T S q binOf = simpleTabLoad T S (binOf (simpleTabHash T q)) := rfl

/-- `queryLoad` on the empty set is `0`. -/
@[simp]
theorem queryLoad_empty {c w : ℕ} {α : Type*} (T : SimpleTabSeed c α w) (q : Fin c → α)
    (binOf : Fin (2 ^ w) → Fin (2 ^ w)) :
    queryLoad T ∅ q binOf = 0 := by
  simp [queryLoad]

/-- Uniform distribution on `SimpleTabSeed c α w` without requiring `[DecidableEq α]`. -/
private noncomputable def tabSeedPMF (c w : ℕ) (α : Type*) [Fintype α] :
    PMF (SimpleTabSeed c α w) :=
  @PMF.uniformOfFintype (SimpleTabSeed c α w) (Fintype.ofFinite _) inferInstance

/-- Exact probability of an event under the uniform distribution on `SimpleTabSeed c α w`. -/
noncomputable def tabProb {c w : ℕ} {α : Type*} [Fintype α]
    (E : Set (SimpleTabSeed c α w)) : ℝ :=
  ((tabSeedPMF c w α).toOuterMeasure E).toReal

/-- `tabProb` equals the fraction of seeds in `E`. -/
theorem tabProb_eq_card_div {c w : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : SimpleTabSeed c α w → Prop) [DecidablePred P] :
    tabProb {T | P T} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (SimpleTabSeed c α w) : ℝ) := by
  unfold tabProb tabSeedPMF
  rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_indicator_eq_sum_filter]
  have hfilt : Finset.univ.filter (· ∈ {T | P T}) = Finset.univ.filter P := by
    ext T; simp
  rw [hfilt]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
  have hcard : ∀ (f₁ f₂ : Fintype (SimpleTabSeed c α w)),
      (@Fintype.card _ f₁ : ℝ) = (@Fintype.card _ f₂ : ℝ) := fun f₁ f₂ => by
    cases Subsingleton.elim f₁ f₂; rfl
  congr 2
  exact hcard _ _

/-- `tabProb` is monotone with respect to event inclusion. -/
theorem tabProb_mono {c w : ℕ} {α : Type*} [Fintype α]
    {E₁ E₂ : Set (SimpleTabSeed c α w)} (h : E₁ ⊆ E₂) :
    tabProb E₁ ≤ tabProb E₂ := by
  unfold tabProb
  have hne : (tabSeedPMF c w α).toOuterMeasure E₂ ≠ ⊤ :=
    PMF.toOuterMeasure_ne_top _ _
  exact ENNReal.toReal_mono hne (OuterMeasure.mono _ h)

/-- `tabProb` is at most `1`. -/
theorem tabProb_le_one {c w : ℕ} {α : Type*} [Fintype α]
    (E : Set (SimpleTabSeed c α w)) : tabProb E ≤ 1 := by
  unfold tabProb
  have hle : (tabSeedPMF c w α).toOuterMeasure E ≤ 1 :=
    (OuterMeasure.mono _ (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
  simpa using (ENNReal.toReal_le_toReal (PMF.toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).mpr hle

/-- `tabProb` is nonnegative. -/
theorem tabProb_nonneg {c w : ℕ} {α : Type*} [Fintype α]
    (E : Set (SimpleTabSeed c α w)) : 0 ≤ tabProb E := by
  unfold tabProb
  exact ENNReal.toReal_nonneg

/-- Finite union bound for `tabProb`. -/
theorem tabProb_biUnion_le {c w : ℕ} {α ι : Type*} [Fintype α]
    (s : Finset ι) (E : ι → Set (SimpleTabSeed c α w)) :
    tabProb (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, tabProb (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    unfold tabProb
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hunion : (⋃ j ∈ insert i s, E j) = E i ∪ ⋃ j ∈ s, E j := by
      ext T; simp
    rw [hunion]
    let μ := tabSeedPMF c w α
    have hsub : μ.toOuterMeasure (E i ∪ ⋃ j ∈ s, E j) ≤
        μ.toOuterMeasure (E i) + μ.toOuterMeasure (⋃ j ∈ s, E j) :=
      measure_union_le _ _
    have hne1 : μ.toOuterMeasure (E i) ≠ ⊤ := PMF.toOuterMeasure_ne_top _ _
    have hne2 : μ.toOuterMeasure (⋃ j ∈ s, E j) ≠ ⊤ := PMF.toOuterMeasure_ne_top _ _
    have h1 : tabProb (E i ∪ ⋃ j ∈ s, E j) ≤ tabProb (E i) + tabProb (⋃ j ∈ s, E j) := by
      unfold tabProb
      change (μ.toOuterMeasure (E i ∪ ⋃ j ∈ s, E j)).toReal ≤
        (μ.toOuterMeasure (E i)).toReal + (μ.toOuterMeasure (⋃ j ∈ s, E j)).toReal
      rw [← ENNReal.toReal_add hne1 hne2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hsub
    linarith

/-! ### `𝔽₂`-Linear Algebra Bridge & Lemma A (Small-Set Max Load) -/

/-- Additive group equivalence between `Bool` (XOR) and `ZMod 2`. -/
private def boolEquivZMod2 : Bool ≃+ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := z == 1
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl
  map_add' a b := by cases a <;> cases b <;> rfl

/-- Equivalence between `Fin (2 ^ w)` and `Fin w → ZMod 2` identifying bitwise XOR with
vector addition over `ZMod 2`. -/
private def finPow2EquivZMod2 (w : ℕ) : Fin (2 ^ w) ≃ (Fin w → ZMod 2) :=
  (equivFin w).symm.trans (Equiv.piCongrRight fun _ => boolEquivZMod2.toEquiv)

private theorem simpleTabHash_equiv_zmod2 {c w : ℕ} {α : Type*}
    (T : SimpleTabSeed c α w) (x : Fin c → α) (k : Fin w) :
    finPow2EquivZMod2 w (simpleTabHash T x) k =
      ∑ j : Fin c, finPow2EquivZMod2 w (T j (x j)) k := by
  simp only [simpleTabHash, Cslib.Probability.simpleTabEval, finPow2EquivZMod2,
    Equiv.trans_apply, Equiv.piCongrRight_apply, Equiv.symm_apply_apply, Pi.map_apply]
  change boolEquivZMod2 ((∑ j : Fin c, (equivFin w).symm (T j (x j))) k) =
    ∑ j : Fin c, boolEquivZMod2 ((equivFin w).symm (T j (x j)) k)
  rw [Finset.sum_apply, map_sum]

/-- Indicator vector of a key `x : Fin c → α` in `𝔽₂^{Fin c × α}`. -/
private def keyVec {c : ℕ} {α : Type*} [DecidableEq α] (x : Fin c → α) :
    Fin c × α → ZMod 2 :=
  fun p => if x p.1 = p.2 then 1 else 0

private theorem sum_keyVec_mul {c : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin c → α) (u : Fin c × α → ZMod 2) :
    ∑ p : Fin c × α, keyVec x p * u p = ∑ j : Fin c, u (j, x j) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ∀ a : α, keyVec x (j, a) * u (j, a) = if a = x j then u (j, a) else 0 := by
    intro a
    by_cases h : a = x j
    · subst h; simp [keyVec]
    · have h' : x j ≠ a := Ne.symm h
      simp [keyVec, h, h']
  simp [this]

/-- Surjectivity of evaluation on `r` linearly independent vectors over `ZMod 2`. -/
private theorem surjective_dot_of_linearIndependent {β : Type*} [Fintype β]
    {r : ℕ} {v : Fin r → (β → ZMod 2)} (hv : LinearIndependent (ZMod 2) v) :
    Function.Surjective (fun u : β → ZMod 2 => fun t : Fin r => ∑ p : β, v t p * u p) := by
  classical
  let f : (Fin r → ZMod 2) →ₗ[ZMod 2] (β → ZMod 2) :=
    Fintype.linearCombination (ZMod 2) v
  have hf_inj : Function.Injective f := by
    rw [Fintype.linearIndependent_iff] at hv
    intro c₁ c₂ heq
    have h0 : f (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
    have hzero : ∀ t, (c₁ - c₂) t = 0 := hv (c₁ - c₂) h0
    funext t
    exact sub_eq_zero.mp (hzero t)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf_inj)
  intro y
  refine ⟨fun p => ∑ t : Fin r, y t * g (Pi.single p 1) t, funext fun s => ?_⟩
  have hv_expand : v s = ∑ p : β, v s p • Pi.single p (1 : ZMod 2) := by
    funext q
    simp [Finset.sum_apply, Pi.single_apply]
  have hgv : g (v s) = Pi.single s 1 := by
    have h1 : f (Pi.single s 1) = v s := by
      simp [f, Fintype.linearCombination_apply]
    have h2 : (g.comp f) (Pi.single s 1) = Pi.single s 1 := by
      rw [hg]; rfl
    simpa [LinearMap.comp_apply, h1] using h2
  calc ∑ p : β, v s p * ∑ t : Fin r, y t * g (Pi.single p 1) t
      = ∑ t : Fin r, y t * ∑ p : β, v s p * g (Pi.single p 1) t := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ t : Fin r, y t * (g (∑ p : β, v s p • Pi.single p (1 : ZMod 2))) t := by
        refine Finset.sum_congr rfl fun t _ => congrArg (y t * ·) ?_
        rw [map_sum]
        simp [Finset.sum_apply, map_smul]
    _ = ∑ t : Fin r, y t * (Pi.single (M := fun _ => ZMod 2) s (1 : ZMod 2)) t := by
        rw [← hv_expand, hgv]
    _ = y s := by simp [Pi.single_apply]

/-- For `r` linearly independent difference vectors over `𝔽₂`, the probability that all `r`
differences hash to `0` under uniform simple tabulation is exactly `(2 ^ w)⁻¹ ^ r`. -/
private theorem tabProb_eval_zero_of_linearIndependent {c w r : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {x₀ : Fin c → α} {b : Fin r → Fin c → α}
    (hind : LinearIndependent (ZMod 2) (fun t : Fin r => keyVec (b t) - keyVec x₀)) :
    tabProb {T : SimpleTabSeed c α w | ∀ t : Fin r, simpleTabHash T (b t) = simpleTabHash T x₀} =
      ((2 ^ w : ℝ)⁻¹) ^ r := by
  rw [tabProb_eq_card_div]
  let eSeed : SimpleTabSeed c α w ≃ (Fin w → (Fin c × α → ZMod 2)) :=
    { toFun := fun T k p => finPow2EquivZMod2 w (T p.1 p.2) k
      invFun := fun U j a => (finPow2EquivZMod2 w).symm (fun k => U k (j, a))
      left_inv := fun T => by
        funext j a
        apply (finPow2EquivZMod2 w).injective
        funext k
        simp
      right_inv := fun U => by
        funext k p
        simp }
  let L : (Fin c × α → ZMod 2) →+ (Fin r → ZMod 2) :=
    { toFun := fun u t => ∑ p : Fin c × α, (keyVec (b t) - keyVec x₀) p * u p
      map_zero' := by funext t; simp
      map_add' := fun u₁ u₂ => by
        funext t
        simp [mul_add, Finset.sum_add_distrib] }
  have hL_surj : Function.Surjective L := surjective_dot_of_linearIndependent hind
  have hker_card : (Finset.univ.filter fun u : Fin c × α → ZMod 2 => L u = 0).card * 2 ^ r =
      Fintype.card (Fin c × α → ZMod 2) := by
    have hfiber : ∀ y : Fin r → ZMod 2,
        (Finset.univ.filter fun u => L u = y).card =
        (Finset.univ.filter fun u => L u = 0).card := by
      intro y
      obtain ⟨u₀, hu₀⟩ := hL_surj y
      refine Finset.card_bij (fun u _ => u - u₀) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_sub, hu.2, hu₀, sub_self]
      · intro u₁ _ u₂ _ heq
        exact sub_left_inj.mp heq
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨v + u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right v u₀⟩
        rw [map_add, hv.2, hu₀, zero_add]
    have hpart : Fintype.card (Fin c × α → ZMod 2) =
        ∑ y : Fin r → ZMod 2, (Finset.univ.filter fun u => L u = y).card := by
      rw [← Finset.card_univ, ← Finset.card_eq_sum_card_fiberwise (f := L)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
      Finset.prod_const, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hiff : ∀ T : SimpleTabSeed c α w,
      (∀ t : Fin r, simpleTabHash T (b t) = simpleTabHash T x₀) ↔
      (∀ k : Fin w, L (eSeed T k) = 0) := by
    intro T
    constructor
    · intro h k
      funext t
      have ht := congrArg (fun z => finPow2EquivZMod2 w z k) (h t)
      rw [simpleTabHash_equiv_zmod2, simpleTabHash_equiv_zmod2] at ht
      change ∑ p : Fin c × α, (keyVec (b t) p - keyVec x₀ p) * eSeed T k p = 0
      simp only [sub_mul, Finset.sum_sub_distrib, sum_keyVec_mul]
      exact sub_eq_zero.mpr ht
    · intro h t
      apply (finPow2EquivZMod2 w).injective
      funext k
      rw [simpleTabHash_equiv_zmod2, simpleTabHash_equiv_zmod2]
      have hk := congrFun (h k) t
      change ∑ p : Fin c × α, (keyVec (b t) p - keyVec x₀ p) * eSeed T k p = 0 at hk
      simp only [sub_mul, Finset.sum_sub_distrib, sum_keyVec_mul] at hk
      exact sub_eq_zero.mp hk
  have hcard_filt :
      (Finset.univ.filter fun T : SimpleTabSeed c α w =>
        ∀ t : Fin r, simpleTabHash T (b t) = simpleTabHash T x₀).card =
      (Finset.univ.filter fun u : Fin c × α → ZMod 2 => L u = 0).card ^ w := by
    have h1 : (Finset.univ.filter fun T : SimpleTabSeed c α w =>
        ∀ t : Fin r, simpleTabHash T (b t) = simpleTabHash T x₀).card =
      (Finset.univ.filter fun U : Fin w → (Fin c × α → ZMod 2) => ∀ k, L (U k) = 0).card := by
      refine Finset.card_bij (fun T _ => eSeed T) ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter] at hT ⊢
        exact ⟨Finset.mem_univ _, (hiff T).mp hT.2⟩
      · intro T₁ _ T₂ _ h; exact eSeed.injective h
      · intro U hU
        rw [Finset.mem_filter] at hU
        refine ⟨eSeed.symm U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr ?_⟩,
          eSeed.apply_symm_apply U⟩
        simpa using hU.2
    rw [h1]
    have h2 : (Finset.univ.filter fun U : Fin w → (Fin c × α → ZMod 2) => ∀ k, L (U k) = 0) =
        Fintype.piFinset (fun _ : Fin w => Finset.univ.filter fun u => L u = 0) := by
      ext U; simp [Fintype.mem_piFinset]
    rw [h2, Fintype.card_piFinset]
    simp
  have hcard_tot : Fintype.card (SimpleTabSeed c α w) =
      (Fintype.card (Fin c × α → ZMod 2)) ^ w := by
    rw [Fintype.card_congr eSeed, Fintype.card_pi]
    simp
  rw [hcard_filt, hcard_tot]
  have hden_pos : (0 : ℝ) < (Fintype.card (Fin c × α → ZMod 2) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin c × α → ZMod 2)
  have hker_real :
      ((Finset.univ.filter fun u : Fin c × α → ZMod 2 => L u = 0).card : ℝ) * (2 : ℝ) ^ r =
      (Fintype.card (Fin c × α → ZMod 2) : ℝ) := by
    exact_mod_cast hker_card
  have hratio :
      ((Finset.univ.filter fun u : Fin c × α → ZMod 2 => L u = 0).card : ℝ) /
      (Fintype.card (Fin c × α → ZMod 2) : ℝ) = ((2 : ℝ) ^ r)⁻¹ := by
    rw [div_eq_iff hden_pos.ne', ← hker_real]
    have h2 : ((2 : ℝ) ^ r) ≠ 0 := by positivity
    field_simp
  push_cast
  rw [← div_pow, hratio, inv_pow, ← pow_mul, mul_comm r w, pow_mul, inv_pow]

/-- **Affine-span cardinality lemma over `𝔽₂`**: if a set `K ⊆ (Fin c → α)` has cardinality
strictly greater than `r ^ c`, then `K` contains `x₀` and an `r`-tuple `b : Fin r → K` whose
`𝔽₂` indicator differences `keyVec (b t) - keyVec x₀` are linearly independent. -/
private theorem exists_affine_linearIndependent_of_card_gt {c r : ℕ} {α : Type*}
    [DecidableEq α] {K : Finset (Fin c → α)} (hK : r ^ c < K.card) :
    ∃ x₀ ∈ K, ∃ b : Fin r → Fin c → α,
      (∀ t, b t ∈ K) ∧ LinearIndependent (ZMod 2) (fun t => keyVec (b t) - keyVec x₀) := by
  classical
  have hKne : K.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hK)
  obtain ⟨x₀, hx₀⟩ := hKne
  by_contra hno
  push Not at hno
  let S_diff : Set (Fin c × α → ZMod 2) := (K.image fun x => keyVec x - keyVec x₀ : Finset _)
  obtain ⟨B, hBS, hspan, hBind⟩ := exists_linearIndependent (ZMod 2) S_diff
  have hB_fin : B.Finite := (Finset.finite_toSet _).subset hBS
  let Bf : Finset (Fin c × α → ZMod 2) := hB_fin.toFinset
  have hBf_lt : Bf.card < r := by
    by_contra hge
    have hr_le : r ≤ Bf.card := Nat.not_lt.mp hge
    let e := Bf.equivFin
    let pickV : Fin r → (Fin c × α → ZMod 2) := fun t =>
      (e.symm ⟨t.val, lt_of_lt_of_le t.isLt hr_le⟩).val
    have hpick_mem : ∀ t, pickV t ∈ S_diff := fun t =>
      hBS (hB_fin.mem_toFinset.mp (e.symm ⟨t.val, lt_of_lt_of_le t.isLt hr_le⟩).property)
    choose b hbK hbeq using fun t => Finset.mem_image.mp (Finset.mem_coe.mp (hpick_mem t))
    have hind_b : LinearIndependent (ZMod 2) (fun t => keyVec (b t) - keyVec x₀) := by
      have hfun : (fun t => keyVec (b t) - keyVec x₀) =
          (fun v : B => (v : Fin c × α → ZMod 2)) ∘
            (fun t : Fin r =>
              ⟨pickV t, hB_fin.mem_toFinset.mp
                (e.symm ⟨t.val, lt_of_lt_of_le t.isLt hr_le⟩).property⟩) := by
        funext t; exact hbeq t
      rw [hfun]
      refine hBind.comp _ ?_
      intro t₁ t₂ heq
      have hval : pickV t₁ = pickV t₂ := congrArg (fun x : B => x.val) heq
      have h1 : e.symm ⟨t₁.val, lt_of_lt_of_le t₁.isLt hr_le⟩ =
          e.symm ⟨t₂.val, lt_of_lt_of_le t₂.isLt hr_le⟩ := Subtype.ext hval
      have h2 : (⟨t₁.val, lt_of_lt_of_le t₁.isLt hr_le⟩ : Fin Bf.card) =
          ⟨t₂.val, lt_of_lt_of_le t₂.isLt hr_le⟩ := e.symm.injective h1
      exact Fin.ext (congrArg (Fin.val : Fin Bf.card → ℕ) h2)
    exact hno x₀ hx₀ b hbK hind_b
  have hpre : ∀ v ∈ Bf, ∃ x ∈ K, keyVec x - keyVec x₀ = v := fun v hv =>
    Finset.mem_image.mp (Finset.mem_coe.mp (hBS (hB_fin.mem_toFinset.mp hv)))
  choose pre hpreK hpre_eq using hpre
  let Bkeys : Finset (Fin c → α) := insert x₀ (Bf.attach.image fun v => pre v.1 v.2)
  have hBkeys_card : Bkeys.card ≤ r := by
    calc Bkeys.card ≤ (Bf.attach.image fun v => pre v.1 v.2).card + 1 := Finset.card_insert_le _ _
      _ ≤ Bf.attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = Bf.card + 1 := by rw [Finset.card_attach]
      _ ≤ r := hBf_lt
  have hK_sub : K ⊆ Fintype.piFinset (fun j : Fin c => Bkeys.image (· j)) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro j
    have hmem_span : keyVec x - keyVec x₀ ∈ Submodule.span (ZMod 2) B := by
      rw [hspan]
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    rw [Finsupp.mem_span_iff_linearCombination] at hmem_span
    obtain ⟨l, hl⟩ := hmem_span
    have heval := congrFun hl (j, x j)
    by_contra hnot
    have hx_ne_x0 : x₀ j ≠ x j := fun h =>
      hnot (Finset.mem_image.mpr ⟨x₀, Finset.mem_insert_self _ _, h⟩)
    have hxv : (keyVec x - keyVec x₀) (j, x j) = 1 := by
      simp [keyVec, hx_ne_x0]
    have hlhs : (Finsupp.linearCombination (ZMod 2) (Subtype.val : B → _) l) (j, x j) = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hvBf : v.1 ∈ Bf := hB_fin.mem_toFinset.mpr v.2
      have hne_pre : pre v.1 hvBf j ≠ x j := fun h =>
        hnot (Finset.mem_image.mpr ⟨pre v.1 hvBf,
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨v.1, hvBf⟩, Finset.mem_attach _ _, rfl⟩),
          h⟩)
      have hv_zero : v.1 (j, x j) = 0 := by
        rw [← hpre_eq v.1 hvBf]
        simp [keyVec, hne_pre, hx_ne_x0]
      simp [hv_zero]
    rw [hlhs, hxv] at heval
    exact zero_ne_one heval
  have hcard_le : K.card ≤ r ^ c := by
    calc K.card ≤ (Fintype.piFinset fun j : Fin c => Bkeys.image (· j)).card :=
          Finset.card_le_card hK_sub
      _ = ∏ j : Fin c, (Bkeys.image (· j)).card := Fintype.card_piFinset _
      _ ≤ ∏ _j : Fin c, r := Finset.prod_le_prod fun j _ =>
          Finset.card_image_le.trans hBkeys_card
      _ = r ^ c := by simp
  omega

/-- **Lemma A (`𝔽₂`-rank small-set max-load bound)**:
if `A ⊆ (Fin c → α)` has `|A| ≤ (2 ^ w) ^ (1 - ε)` with `0 < ε`, then for any `γ > 0`,
with `r = ⌈(γ + 1) / ε⌉`, every bin receives at most `r ^ c` keys from `A` with probability
at least `1 - (2 ^ w) ^ (-γ)`. -/
theorem simpleTab_smallSet_maxLoad {c w : ℕ} {α : Type*} [Fintype α]
    {ε γ : ℝ} (hε : 0 < ε)
    {A : Finset (Fin c → α)} (hA : (A.card : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ (1 - ε)) :
    let r := Nat.ceil ((γ + 1) / ε)
    tabProb {T : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w), r ^ c < simpleTabLoad T A b} ≤
      ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
  classical
  intro r
  rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
  · have hA_empty : A = ∅ := Finset.card_eq_zero.mp hA0
    subst hA_empty
    have hempty : {T : SimpleTabSeed c α w |
        ∃ b : Fin (2 ^ w), r ^ c < simpleTabLoad T ∅ b} = ∅ := by
      ext T; simp [simpleTabLoad]
    rw [hempty]
    have hzero : tabProb (c := c) (w := w) (α := α) ∅ = 0 := by
      unfold tabProb; simp
    rw [hzero]
    positivity
  let GoodTuples : Finset ((Fin c → α) × (Fin r → Fin c → α)) :=
    (A ×ˢ Fintype.piFinset fun _ : Fin r => A).filter fun p =>
      LinearIndependent (ZMod 2) (fun t => keyVec (p.2 t) - keyVec p.1)
  have hcover : {T : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w), r ^ c < simpleTabLoad T A b} ⊆
      ⋃ p ∈ GoodTuples,
        {T : SimpleTabSeed c α w | ∀ t : Fin r, simpleTabHash T (p.2 t) = simpleTabHash T p.1} := by
    intro T hT
    rcases hT with ⟨bin, hbin⟩
    let K := A.filter fun x => simpleTabHash T x = bin
    obtain ⟨x₀, hx₀, b, hbK, hind⟩ := exists_affine_linearIndependent_of_card_gt hbin
    refine Set.mem_iUnion₂.mpr ⟨(x₀, b), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx₀).1,
        Fintype.mem_piFinset.mpr fun t => (Finset.mem_filter.mp (hbK t)).1⟩, hind⟩
    · intro t
      rw [(Finset.mem_filter.mp (hbK t)).2, (Finset.mem_filter.mp hx₀).2]
  have hunion := (tabProb_mono hcover).trans (tabProb_biUnion_le GoodTuples _)
  have heach : ∀ p ∈ GoodTuples,
      tabProb {T : SimpleTabSeed c α w |
        ∀ t : Fin r, simpleTabHash T (p.2 t) = simpleTabHash T p.1} =
      (((2 ^ w : ℕ) : ℝ)⁻¹) ^ r := by
    intro p hp
    have hind := (Finset.mem_filter.mp hp).2
    simpa [Nat.cast_pow] using tabProb_eval_zero_of_linearIndependent (w := w) hind
  have hcard_good : (GoodTuples.card : ℝ) ≤ (A.card : ℝ) ^ (r + 1) := by
    have hle : GoodTuples.card ≤ (A ×ˢ Fintype.piFinset fun _ : Fin r => A).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_product, Fintype.card_piFinset] at hle
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    have hle' : GoodTuples.card ≤ A.card ^ (r + 1) := by
      simpa [pow_succ'] using hle
    exact_mod_cast hle'
  have hm_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
  have hm_ge_one : (1 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hsum_le : ∑ p ∈ GoodTuples,
      tabProb {T : SimpleTabSeed c α w |
        ∀ t : Fin r, simpleTabHash T (p.2 t) = simpleTabHash T p.1} ≤
      ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    calc (GoodTuples.card : ℝ) * (((2 ^ w : ℕ) : ℝ)⁻¹) ^ r
        ≤ (A.card : ℝ) ^ (r + 1) * (((2 ^ w : ℕ) : ℝ)⁻¹) ^ r :=
          mul_le_mul_of_nonneg_right hcard_good (by positivity)
      _ ≤ (((2 ^ w : ℕ) : ℝ) ^ (1 - ε)) ^ (r + 1) * (((2 ^ w : ℕ) : ℝ)⁻¹) ^ r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hA _) (by positivity)
      _ = ((2 ^ w : ℕ) : ℝ) ^ ((1 - ε) * ((r + 1 : ℕ) : ℝ) - (r : ℝ)) := by
          rw [← Real.rpow_natCast (((2 ^ w : ℕ) : ℝ) ^ (1 - ε)),
            ← Real.rpow_mul hm_pos.le, inv_pow, ← Real.rpow_natCast ((2 ^ w : ℕ) : ℝ),
            ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]
          congr 1
      _ ≤ ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
          refine Real.rpow_le_rpow_of_exponent_le hm_ge_one ?_
          have hr_ge : (γ + 1) / ε ≤ (r : ℝ) := Nat.le_ceil _
          have hr_mul : γ + 1 ≤ ε * (r : ℝ) := by
            have := mul_le_mul_of_nonneg_left hr_ge hε.le
            rwa [mul_div_cancel₀ _ hε.ne'] at this
          push_cast
          nlinarith
  exact hunion.trans hsum_le

/-! ### Sharp Chernoff Rate Function `Φ(μ, t)` -/

/-- Sharp Chernoff rate function `Φ(μ, t) = (μ + t) log(1 + t / μ) - t` for `μ > 0, t ≥ 0`. -/
@[expose] noncomputable def chernoffPhi (μ t : ℝ) : ℝ :=
  (μ + t) * Real.log (1 + t / μ) - t

/-- Explicit formula for `chernoffPhi`. -/
theorem chernoffPhi_eq (μ t : ℝ) :
    chernoffPhi μ t = (μ + t) * Real.log (1 + t / μ) - t := rfl

/-- `chernoffPhi μ 0 = 0`. -/
@[simp]
theorem chernoffPhi_zero (μ : ℝ) : chernoffPhi μ 0 = 0 := by
  simp [chernoffPhi]

/-- `chernoffPhi μ t ≥ 0` for `μ > 0, t ≥ 0`. -/
theorem chernoffPhi_nonneg {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    0 ≤ chernoffPhi μ t := by
  have hδ : 0 ≤ t / μ := div_nonneg ht hμ.le
  have hlog := Real.le_log_one_add_of_nonneg hδ
  have h1 : 0 ≤ μ * ((1 + t / μ) * (2 * (t / μ) / (t / μ + 2)) - t / μ) := by
    have hnum : (1 + t / μ) * (2 * (t / μ) / (t / μ + 2)) - t / μ =
        (t / μ) ^ 2 / (t / μ + 2) := by
      have : 0 < t / μ + 2 := by linarith
      field_simp; ring
    rw [hnum]; positivity
  have h2 : μ * ((1 + t / μ) * Real.log (1 + t / μ) - t / μ) = chernoffPhi μ t := by
    unfold chernoffPhi; field_simp
  rw [← h2]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hlog (by linarith)) _) hμ.le)

/-- Quadratic lower bound `t^2 / (2 μ + t) ≤ chernoffPhi μ t` for `μ > 0, t ≥ 0`. -/
theorem sq_div_two_mul_add_le_chernoffPhi {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    t ^ 2 / (2 * μ + t) ≤ chernoffPhi μ t := by
  have hδ : 0 ≤ t / μ := div_nonneg ht hμ.le
  have hlog := Real.le_log_one_add_of_nonneg hδ
  have h2 : μ * ((1 + t / μ) * Real.log (1 + t / μ) - t / μ) = chernoffPhi μ t := by
    unfold chernoffPhi; field_simp
  rw [← h2]
  have hstep : t ^ 2 / (2 * μ + t) =
      μ * ((1 + t / μ) * (2 * (t / μ) / (t / μ + 2)) - t / μ) := by
    have hden1 : (0 : ℝ) < 2 * μ + t := by linarith
    have hden2 : (0 : ℝ) < t / μ + 2 := by linarith
    field_simp; ring
  rw [hstep]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hlog (by linarith)) _) hμ.le

/-- `chernoffPhi μ t` is antitone in `μ > 0`: smaller mean gives a sharper tail rate. -/
theorem chernoffPhi_anti_left {μ₁ μ₂ t : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) (ht : 0 ≤ t) :
    chernoffPhi μ₂ t ≤ chernoffPhi μ₁ t := by
  let g : ℝ → ℝ := fun x => (x + t) * Real.log (1 + t / x) - t
  have hanti : AntitoneOn g (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · refine ((continuousOn_id.add continuousOn_const).mul
        (Real.continuousOn_log.comp (continuousOn_const.add (continuousOn_const.div continuousOn_id
          fun x hx => ne_of_gt (Set.mem_Ioi.mp hx))) fun x hx => by
            have hx0 : 0 < x := Set.mem_Ioi.mp hx
            have htx : 0 ≤ t / x := div_nonneg ht hx0.le
            simp only [Pi.add_apply, Pi.div_apply, id_eq]
            exact ne_of_gt (by linarith))).sub continuousOn_const
    · intro x hx
      have hx_pos : 0 < x := Set.mem_Ioi.mp (interior_subset hx)
      have harg_pos : 0 < 1 + t / x := by
        have : 0 ≤ t / x := div_nonneg ht hx_pos.le; linarith
      have h1 : DifferentiableAt ℝ (fun y => 1 + t / y) x :=
        (differentiableAt_const 1).add
          ((differentiableAt_const t).div differentiableAt_id hx_pos.ne')
      exact (((differentiableAt_id.add (differentiableAt_const t)).mul
        (h1.log harg_pos.ne')).sub (differentiableAt_const t)).differentiableWithinAt
    · intro x hx
      have hx_pos : 0 < x := Set.mem_Ioi.mp (interior_subset hx)
      have harg_pos : 0 < 1 + t / x := by
        have : 0 ≤ t / x := div_nonneg ht hx_pos.le; linarith
      have hderiv : HasDerivAt g (Real.log (1 + t / x) - t / x) x := by
        have hdiv : HasDerivAt (fun y : ℝ => t / y) (-t / x ^ 2) x := by
          have h := (hasDerivAt_inv hx_pos.ne').const_mul t
          have hfn : (fun y : ℝ => t / y) = (fun y : ℝ => t * y⁻¹) := by
            funext y; rw [div_eq_mul_inv]
          rw [hfn]
          convert h using 1
          ring
        have harg : HasDerivAt (fun y : ℝ => 1 + t / y) (-t / x ^ 2) x :=
          hdiv.const_add (1 : ℝ)
        have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + t / y))
            ((-t / x ^ 2) / (1 + t / x)) x := harg.log harg_pos.ne'
        have hlin : HasDerivAt (fun y : ℝ => y + t) 1 x :=
          (hasDerivAt_id x).add_const t
        have hprod := (hlin.mul hlog).sub (hasDerivAt_const x t)
        convert hprod using 1
        have hxt : (x + t : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      rw [hderiv.deriv]
      linarith [Real.log_le_sub_one_of_pos harg_pos]
  exact hanti hμ₁ (lt_of_lt_of_le hμ₁ hμ) hμ

/-- Scaling inequality `chernoffPhi μ t / L^2 ≤ chernoffPhi μ (t / L)` for all `L ≥ 1`. -/
theorem chernoffPhi_div_ge {μ t L : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) (hL : 1 ≤ L) :
    chernoffPhi μ t / L ^ 2 ≤ chernoffPhi μ (t / L) := by
  have hL_pos : 0 < L := by linarith
  let u : ℝ := L⁻¹
  have hu0 : 0 < u := inv_pos.mpr hL_pos
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hL
  let x : ℝ := t / μ
  have hx0 : 0 ≤ x := div_nonneg ht hμ.le
  let g : ℝ → ℝ := fun y =>
    ((1 + u * y) * Real.log (1 + u * y) - u * y) - u ^ 2 * ((1 + y) * Real.log (1 + y) - y)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
        (Real.continuousOn_log.comp
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          fun y hy => by
            have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
            simp only [Pi.add_apply, Pi.mul_apply, id_eq]
            exact ne_of_gt (by nlinarith))).sub
        (continuousOn_const.mul continuousOn_id)).sub
        (continuousOn_const.mul (((continuousOn_const.add continuousOn_id).mul
          (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
            fun y hy => by
              have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
              simp only [Pi.add_apply, id_eq]
              exact ne_of_gt (by linarith))).sub
          continuousOn_id))
    · intro y hy
      have hy0 : 0 ≤ y := Set.mem_Ici.mp (interior_subset hy)
      have h1 : 0 < 1 + u * y := by nlinarith
      have h2 : 0 < 1 + y := by linarith
      have hd1 : DifferentiableAt ℝ (fun z => 1 + u * z) y :=
        (differentiableAt_const 1).add ((differentiableAt_const u).mul differentiableAt_id)
      have hd2 : DifferentiableAt ℝ (fun z => 1 + z) y :=
        (differentiableAt_const 1).add differentiableAt_id
      exact (((hd1.mul (hd1.log h1.ne')).sub
        ((differentiableAt_const u).mul differentiableAt_id)).sub
        ((differentiableAt_const (u ^ 2)).mul
          ((hd2.mul (hd2.log h2.ne')).sub differentiableAt_id))).differentiableWithinAt
    · intro y hy
      have hy0 : 0 ≤ y := Set.mem_Ici.mp (interior_subset hy)
      have h1 : 0 < 1 + u * y := by nlinarith
      have h2 : 0 < 1 + y := by linarith
      have hderiv : HasDerivAt g (u * (Real.log (1 + u * y) - u * Real.log (1 + y))) y := by
        have hd1 : HasDerivAt (fun z : ℝ => 1 + u * z) u y := by
          simpa using ((hasDerivAt_id y).const_mul u).const_add (1 : ℝ)
        have hd1_log : HasDerivAt (fun z : ℝ => (1 + u * z) * Real.log (1 + u * z) - u * z)
            (u * Real.log (1 + u * y)) y := by
          have hp := (hd1.mul (hd1.log h1.ne')).sub ((hasDerivAt_id y).const_mul u)
          have hval : u * Real.log (1 + u * y) + (1 + u * y) * (u / (1 + u * y)) - u * 1 =
              u * Real.log (1 + u * y) := by field_simp; ring
          rw [hval] at hp
          exact hp
        have hd2 : HasDerivAt (fun z : ℝ => 1 + z) 1 y :=
          (hasDerivAt_id y).const_add (1 : ℝ)
        have hd2_log : HasDerivAt (fun z : ℝ => (1 + z) * Real.log (1 + z) - z)
            (Real.log (1 + y)) y := by
          have hp := (hd2.mul (hd2.log h2.ne')).sub (hasDerivAt_id y)
          have hval : 1 * Real.log (1 + y) + (1 + y) * (1 / (1 + y)) - 1 =
              Real.log (1 + y) := by field_simp; ring
          rw [hval] at hp
          exact hp
        have hall := hd1_log.sub (hd2_log.const_mul (u ^ 2))
        convert hall using 1
        ring
      rw [hderiv.deriv]
      have hconc : u * Real.log (1 + y) ≤ Real.log (1 + u * y) := by
        have hc := strictConcaveOn_log_Ioi.concaveOn.2
          (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr h2) (sub_nonneg.mpr hu1) hu0.le
          (sub_add_cancel 1 u)
        simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hc
        have harg : (1 - u) * 1 + u * (1 + y) = 1 + u * y := by ring
        rw [harg] at hc
        exact hc
      exact mul_nonneg hu0.le (sub_nonneg.mpr hconc)
  have hg0 : g 0 = 0 := by simp [g]
  have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have hgx : 0 ≤ g x := by simpa [hg0] using hmono hmem0 hx0 hx0
  have hmul : 0 ≤ μ * g x := mul_nonneg hμ.le hgx
  have hlhs : μ * ((1 + u * x) * Real.log (1 + u * x) - u * x) = chernoffPhi μ (t / L) := by
    unfold chernoffPhi
    have hux : u * x = (t / L) / μ := by dsimp only [u, x]; field_simp
    rw [hux]; field_simp
  have hrhs : μ * (u ^ 2 * ((1 + x) * Real.log (1 + x) - x)) = chernoffPhi μ t / L ^ 2 := by
    unfold chernoffPhi
    dsimp only [u, x]; field_simp
  dsimp only [g] at hmul
  rw [mul_sub, hlhs, hrhs] at hmul
  linarith

/-- Lower bound for `chernoffPhi μ (δ * μ)` when `δ ≥ δ₀ > 0`:
`(δ₀ / (2 + 2 δ₀)) * ((1 + δ) * μ * log(1 + δ)) ≤ chernoffPhi μ (δ * μ)`. -/
theorem chernoffPhi_ge_mul_log {μ δ δ₀ : ℝ} (hμ : 0 < μ) (hδ₀ : 0 < δ₀) (hδ : δ₀ ≤ δ) :
    (δ₀ / (2 + 2 * δ₀)) * ((1 + δ) * μ * Real.log (1 + δ)) ≤ chernoffPhi μ (δ * μ) := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ₀ hδ
  have hlog_ge : 2 * δ / (δ + 2) ≤ Real.log (1 + δ) := Real.le_log_one_add_of_nonneg hδ_pos.le
  have h1 : δ ≤ (1 - δ₀ / (2 + 2 * δ₀)) * ((1 + δ) * Real.log (1 + δ)) := by
    have hcoeff : (2 + δ) / (2 + 2 * δ) ≤ 1 - δ₀ / (2 + 2 * δ₀) := by
      have heq1 : 1 - δ₀ / (2 + 2 * δ₀) = (2 + δ₀) / (2 + 2 * δ₀) := by
        have : (0 : ℝ) < 2 + 2 * δ₀ := by linarith
        field_simp; ring
      rw [heq1, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hprod : δ = ((2 + δ) / (2 + 2 * δ)) * ((1 + δ) * (2 * δ / (δ + 2))) := by
      have : (0 : ℝ) < 2 + 2 * δ := by linarith
      have : (0 : ℝ) < δ + 2 := by linarith
      field_simp; ring
    calc δ = ((2 + δ) / (2 + 2 * δ)) * ((1 + δ) * (2 * δ / (δ + 2))) := hprod
      _ ≤ ((2 + δ) / (2 + 2 * δ)) * ((1 + δ) * Real.log (1 + δ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_ge (by linarith)) (by positivity)
      _ ≤ (1 - δ₀ / (2 + 2 * δ₀)) * ((1 + δ) * Real.log (1 + δ)) := by
          have hlog0 : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
          exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by linarith) hlog0)
  unfold chernoffPhi
  rw [mul_div_cancel_right₀ δ hμ.ne']
  have hmul : μ + δ * μ = (1 + δ) * μ := by ring
  rw [hmul]
  nlinarith

end Papers.arxiv_2603_00898
