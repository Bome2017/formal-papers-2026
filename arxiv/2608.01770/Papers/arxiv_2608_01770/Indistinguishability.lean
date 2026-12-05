module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01770.MomentTwins
public import Papers.arxiv_2608_01770.SchurBayes
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# Indistinguishability via Cauchy Cancellation and Long-Cycle Bounds (Section 3.3)

This module formalizes Section 3.3 of *Fidelity Estimation to a Known Quantum State Is Nearly
Quadratic in the Smaller Rank* (`arXiv:2608.01770`, Gye Jin Lee and Sunghyeon Jo).

## Main definitions

* `powerSum`: power-sum `u_{b, k} = ∑_i (a_i)^k`.
* `cauchySum`, `permWeightSum`, `permWeight`, `weightedPermProb`, `permCycleCount`: the Cauchy
  normalization `C_{bc}^{(m)}`, permutation sum `Z_{bc}^{(m)} = m! C_{bc}^{(m)}`, cycle-weighted
  permutation law on `S_m`, and `k`-cycle count `N_k(π)`.

## Main results

* `permWeightSum_eq_sum_permWeight`: `Z_{bc}^{(m)} = ∑_{π ∈ S_m} ∏_d u_{b,|d|} u_{c,|d|}`
  (`eq:permutation-sum`).
* `expected_cycle_count_eq`, `expected_long_cycles`: exact `𝔼_b N_k` (`eq:exact-ENk`) and
  long-cycle tail bound (`lem:long-cycles`).
* `cauchy_cancellation_bound`: trace-distance bound under `K`-moment matching
  (`prop:cauchy-cancel`).
* `base_indistinguishability_package`, `base_indistinguishability`: base copy count choice and
  `o(1)` trace distance at `m ≥ r² / (log r)^{C₂}` (`cor:base-indist`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2608_01770

section CauchyAndCycles

/-- Power sum `p_k(a) = ∑ i, (a i)^k`. -/
def powerSum {r : ℕ} (a : Fin r → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin r, (a i) ^ k

/-- Definitional unfolding of `powerSum`. -/
theorem powerSum_eq {r : ℕ} (a : Fin r → ℝ) (k : ℕ) :
    powerSum a k = ∑ i : Fin r, (a i) ^ k := by
  unfold powerSum; rfl

/-- Cauchy sum `C_{a,b}^{(m)} = ∑_{μ ⊢ m} s_μ(a) s_μ(b)` (`eq:Cbc`). -/
noncomputable def cauchySum (r m : ℕ) (a b : Fin r → ℝ) : ℝ :=
  ∑ μ : m.Partition,
    MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ) *
      MvPolynomial.aeval b (TauCeti.schurPoly (Fin r) ℝ μ)

/-- Permutation partition function `Z_{a,b}^{(m)} = m! C_{a,b}^{(m)}` (`eq:Cbc`). -/
noncomputable def permWeightSum (r m : ℕ) (a b : Fin r → ℝ) : ℝ :=
  (m.factorial : ℝ) * cauchySum r m a b

/-- Cycle-product weight `∏_{d ∈ Cycles(π)} p_{|d|}(a) p_{|d|}(b)` (`eq:permutation-sum`). -/
def permWeight {r m : ℕ} (a b : Fin r → ℝ) (π : Equiv.Perm (Fin m)) : ℝ :=
  (π.partition.parts.map fun d ↦ powerSum a d * powerSum b d).prod

/-- Normalized permutation probability law `Pr_a(π) = w_a(π) / Z_{aa}^{(m)}`
(`eq:weighted-perm-law`). -/
noncomputable def weightedPermProb (r m : ℕ) (a : Fin r → ℝ) (π : Equiv.Perm (Fin m)) : ℝ :=
  permWeight a a π / permWeightSum r m a a

/-- Number `N_k(π)` of cycles of length `k` in `π ∈ S_m` (including fixed points when `k = 1`). -/
def permCycleCount {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) : ℕ :=
  π.partition.parts.count k

theorem cauchySum_eq (r m : ℕ) (a b : Fin r → ℝ) :
    cauchySum r m a b =
      ∑ μ : m.Partition,
        MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ) *
          MvPolynomial.aeval b (TauCeti.schurPoly (Fin r) ℝ μ) := by
  unfold cauchySum; rfl

theorem permWeightSum_eq (r m : ℕ) (a b : Fin r → ℝ) :
    permWeightSum r m a b = (m.factorial : ℝ) * cauchySum r m a b := by
  unfold permWeightSum; rfl

theorem permWeight_eq {r m : ℕ} (a b : Fin r → ℝ) (π : Equiv.Perm (Fin m)) :
    permWeight a b π = (π.partition.parts.map fun d ↦ powerSum a d * powerSum b d).prod := by
  unfold permWeight; rfl

private lemma semiconj_minimalPeriod_eq {α β : Type*} {f : α → α} {g : β → β} {h : α → β}
    (hinj : Function.Injective h) (hcomm : Function.Semiconj h f g) (x : α) :
    Function.minimalPeriod g (h x) = Function.minimalPeriod f x := by
  classical
  have hper (n : ℕ) : Function.IsPeriodicPt g n (h x) ↔ Function.IsPeriodicPt f n x := by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← (hcomm.iterate_right n).eq]
    exact hinj.eq_iff
  have hmem : h x ∈ Function.periodicPts g ↔ x ∈ Function.periodicPts f := by
    simp only [Function.mem_periodicPts, hper]
  simp only [Function.minimalPeriod]
  split_ifs with h1 h2 h2
  · apply le_antisymm
    · exact Nat.find_min' h1 ⟨(Nat.find_spec h2).1, (hper _).mpr (Nat.find_spec h2).2⟩
    · exact Nat.find_min' h2 ⟨(Nat.find_spec h1).1, (hper _).mp (Nat.find_spec h1).2⟩
  · exact absurd (hmem.mp h1) h2
  · exact absurd (hmem.mpr h2) h1
  · rfl

theorem powerSum_nonneg {r : ℕ} {a : Fin r → ℝ} (ha : ∀ i, 0 ≤ a i) (k : ℕ) :
    0 ≤ powerSum a k :=
  Finset.sum_nonneg fun i _ ↦ pow_nonneg (ha i) k

theorem powerSum_le_pow {r : ℕ} {a : Fin r → ℝ} {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) (hle : ∀ i, a i ≤ M)
    {k : ℕ} (hk : 1 ≤ k) :
    powerSum a k ≤ M ^ (k - 1) := by
  have hM : 0 ≤ M := by
    by_cases hr : 0 < r
    · exact (ha ⟨0, hr⟩).trans (hle ⟨0, hr⟩)
    · have : r = 0 := Nat.eq_zero_of_not_pos hr
      subst this
      simp at hsum
  calc
    powerSum a k = ∑ i : Fin r, (a i) ^ (k - 1) * a i := by
      unfold powerSum
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_succ, Nat.sub_add_cancel hk]
    _ ≤ ∑ i : Fin r, M ^ (k - 1) * a i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i) (hle i) _) (ha i)
    _ = M ^ (k - 1) * ∑ i : Fin r, a i := (Finset.mul_sum _ _ _).symm
    _ = M ^ (k - 1) := by rw [hsum, mul_one]

theorem permWeight_nonneg {r m : ℕ} {a b : Fin r → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (π : Equiv.Perm (Fin m)) :
    0 ≤ permWeight a b π := by
  unfold permWeight
  refine Multiset.prod_nonneg fun x hx ↦ ?_
  rcases Multiset.mem_map.mp hx with ⟨d, _, rfl⟩
  exact mul_nonneg (powerSum_nonneg ha d) (powerSum_nonneg hb d)

theorem permWeightSum_pos {r m : ℕ} {a : Fin r → ℝ} (hsum : ∑ i, a i = 1) :
    0 < permWeightSum r m a a := by
  unfold permWeightSum cauchySum
  have hsq : ∑ μ : m.Partition,
      MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ) *
        MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ) =
      ∑ μ : m.Partition, (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ)) ^ 2 :=
    Finset.sum_congr rfl fun μ _ ↦ (sq _).symm
  rw [hsq]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (sum_schurPoly_sq_pos hsum)

/-- **Permutation sum identity (`eq:permutation-sum`)**:
`Z_{a,b}^{(m)} = m! ∑_{μ ⊢ m} s_μ(a) s_μ(b) =
  ∑_{π ∈ S_m} ∏_{d ∈ Cycles(π)} p_{|d|}(a) p_{|d|}(b)`. -/
theorem permWeightSum_eq_sum_permWeight (r m : ℕ) (a b : Fin r → ℝ) :
    permWeightSum r m a b = ∑ π : Equiv.Perm (Fin m), permWeight a b π := by
  unfold permWeightSum cauchySum
  rw [TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly (σ := Fin r) (τ := Fin r) (R := ℝ) a b m]
  have hps := TauCeti.sum_card_smul_psumPart_partition (σ := Fin r × Fin r) (R := ℝ)
    (ι := Unit) (α := Fin m) (fun _ ↦ m) (by simp)
  have hcard (π : Equiv.Perm (Fin m)) :
      (Finset.univ.filter fun c : Fin m → Unit ↦
        c ∘ π = c ∧ ∀ i : Unit, (Finset.univ.filter fun x : Fin m ↦ c x = i).card = m).card =
          1 := by
    have huniq : (Finset.univ.filter fun c : Fin m → Unit ↦
        c ∘ π = c ∧ ∀ i : Unit, (Finset.univ.filter fun x : Fin m ↦ c x = i).card = m) =
        Finset.univ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨funext fun _ ↦ rfl, fun _ ↦ by simp⟩
    rw [huniq, Finset.card_univ, Fintype.card_fun, Fintype.card_unique, one_pow]
  have hps' :
      ∑ π : Equiv.Perm (Fin m), MvPolynomial.psumPart (Fin r × Fin r) ℝ π.partition =
      (Fintype.card (Fin m)).factorial • MvPolynomial.hsymm (Fin r × Fin r) ℝ m := by
    rw [← Fintype.prod_unique (fun _ : Unit ↦ MvPolynomial.hsymm (Fin r × Fin r) ℝ m), ← hps]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [hcard π, one_smul]
  have heval := congrArg (MvPolynomial.aeval (fun p : Fin r × Fin r ↦ a p.1 * b p.2)) hps'
  rw [map_sum, map_nsmul, nsmul_eq_mul,
    show (Fintype.card (Fin m)).factorial = m.factorial by rw [Fintype.card_fin]] at heval
  rw [← heval]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  unfold permWeight MvPolynomial.psumPart
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun d _ ↦ ?_
  simp only [Function.comp_apply, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X,
    Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, powerSum]

/-- `Z_{aa}^{(m-k)} ≤ Z_{aa}^{(m)}` when `u_{a,1} = 1`, by adjoining `k` fixed points. -/
theorem permWeightSum_le_of_le {r k m : ℕ} (hkm : k ≤ m) {a : Fin r → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    permWeightSum r (m - k) a a ≤ permWeightSum r m a a := by
  rw [permWeightSum_eq_sum_permWeight, permWeightSum_eq_sum_permWeight]
  let e : Fin (m - k) ⊕ Fin k ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hkm))
  let inj : Equiv.Perm (Fin (m - k)) → Equiv.Perm (Fin m) :=
    fun σ ↦ e.permCongr (Equiv.Perm.sumCongr σ (1 : Equiv.Perm (Fin k)))
  have hinj : Function.Injective inj := by
    intro σ₁ σ₂ h
    have h1 : Equiv.Perm.sumCongr σ₁ (1 : Equiv.Perm (Fin k)) =
        Equiv.Perm.sumCongr σ₂ (1 : Equiv.Perm (Fin k)) := e.permCongr.injective h
    refine Equiv.ext fun x ↦ ?_
    have hx := congrArg (fun p : Equiv.Perm (Fin (m - k) ⊕ Fin k) ↦ p (Sum.inl x)) h1
    simpa [Equiv.Perm.sumCongr_apply] using hx
  have hwt (σ : Equiv.Perm (Fin (m - k))) : permWeight a a (inj σ) = permWeight a a σ := by
    unfold permWeight inj
    rw [Equiv.Perm.parts_partition_permCongr, Equiv.Perm.parts_partition_sumCongr,
      Multiset.map_add, Multiset.prod_add]
    have h1_parts : (1 : Equiv.Perm (Fin k)).partition.parts = Multiset.replicate k 1 := by
      have hct : (1 : Equiv.Perm (Fin k)).cycleType = 0 := Equiv.Perm.cycleType_one
      have hcnt1 := Equiv.Perm.count_one_parts_partition (1 : Equiv.Perm (Fin k))
      simp only [Equiv.Perm.support_one, Finset.card_empty, Fintype.card_fin, Nat.sub_zero] at hcnt1
      ext n
      rw [Multiset.count_replicate]
      by_cases hn : n = 1
      · subst hn; simp
      · rw [Equiv.Perm.count_parts_partition_of_ne_one _ hn, hct, Multiset.count_zero]
        simp [Ne.symm hn]
    rw [h1_parts, Multiset.map_replicate, Multiset.prod_replicate]
    have hu1 : powerSum a 1 = 1 := by simp [powerSum, hsum]
    rw [hu1, mul_one, one_pow, mul_one]
  calc
    ∑ σ : Equiv.Perm (Fin (m - k)), permWeight a a σ
      = ∑ σ : Equiv.Perm (Fin (m - k)), permWeight a a (inj σ) :=
        Finset.sum_congr rfl fun σ _ ↦ (hwt σ).symm
    _ = ∑ π ∈ Finset.univ.image inj, permWeight a a π :=
        (Finset.sum_image fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ ∑ π : Equiv.Perm (Fin m), permWeight a a π :=
        Finset.sum_le_univ_sum_of_nonneg fun π ↦ permWeight_nonneg ha ha π

/-- For `k ≥ 1`, `finRotate k` has full cycle partition `{k}`. -/
private theorem parts_partition_finRotate {k : ℕ} (hk : 1 ≤ k) :
    (finRotate k).partition.parts = {k} := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [finRotate_one]
    ext n
    by_cases hn : n = 1
    · subst hn; simp
    · rw [Equiv.Perm.count_parts_partition_of_ne_one _ hn, ← Equiv.Perm.one_def,
        Equiv.Perm.cycleType_one, Multiset.count_zero, Multiset.count_singleton]
      simp [hn]
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    have hsupp : (finRotate (n + 1)).support = Finset.univ := by
      ext i
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      by_cases hi : i = Fin.last n
      · subst hi
        rw [finRotate_last]
        intro h
        have hval := congrArg Fin.val h
        simp at hval
        omega
      · have hlt : (i : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
          (fun heq ↦ hi (Fin.ext heq))
        have hrot : finRotate (n + 1) i = ⟨i.1 + 1, Nat.succ_lt_succ hlt⟩ := by
          simpa using finRotate_of_lt hlt
        rw [hrot]
        intro h
        have hval := congrArg Fin.val h
        simp at hval
    have hcyc : (finRotate (n + 1)).IsCycle := by
      refine ⟨0, by rw [← Equiv.Perm.mem_support, hsupp]; exact Finset.mem_univ _, fun y _ ↦ ?_⟩
      refine ⟨(y : ℕ), ?_⟩
      have hit (j : ℕ) (hj : j ≤ n) : ((finRotate (n + 1)) ^ j) 0 = ⟨j, Nat.lt_succ_of_le hj⟩ := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le hj)]
          exact finRotate_of_lt (Nat.lt_of_succ_le hj)
      simpa [zpow_natCast] using hit y.1 (Nat.lt_succ_iff.mp y.isLt)
    have hct : (finRotate (n + 1)).cycleType = {n + 1} :=
      Equiv.Perm.cycleType_eq_singleton_iff.mpr ⟨hcyc, by simp [hsupp]⟩
    rw [← Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_eq_cycleType hsupp, hct]

/-- For every `π ∈ S_m` and `k ≥ 1`, `k * N_k(π)` equals the number of elements `x : Fin m` of
minimal period `k` under `π`. -/
private theorem mul_permCycleCount_eq_card_minimalPeriod {m k : ℕ} (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin m)) :
    k * permCycleCount π k =
      (Finset.univ.filter fun x : Fin m ↦ Function.minimalPeriod π x = k).card := by
  classical
  unfold permCycleCount
  by_cases hk1 : k = 1
  · subst hk1
    rw [one_mul, Equiv.Perm.count_one_parts_partition, Fintype.card_fin]
    have hcard_fix := Equiv.Perm.card_subtype_apply_eq (σ := π)
    rw [Fintype.card_fin, Fintype.card_subtype] at hcard_fix
    rw [← hcard_fix]
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    exact Function.minimalPeriod_eq_one_iff_isFixedPt.symm
  · have hk2 : 2 ≤ k := by omega
    rw [Equiv.Perm.count_parts_partition_of_ne_one π hk1]
    -- Every `x` with `minimalPeriod π x = k` lies in `π.support`, and its cycle `π.cycleOf x`
    -- is in `π.cycleFactorsFinset` with support card `k`.
    have hper_iff (x : Fin m) :
        Function.minimalPeriod π x = k ↔
        x ∈ π.support ∧ (π.cycleOf x).support.card = k := by
      have hcard_orb : Function.minimalPeriod π x =
          Fintype.card (MulAction.orbit (Subgroup.zpowers π) x) := by
        simpa [Equiv.Perm.smul_def] using
          (MulAction.minimalPeriod_eq_card (a := π) (b := x))
      constructor
      · intro hper
        have hne : π x ≠ x := by
          intro hfix
          have := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
          omega
        have hx : x ∈ π.support := Equiv.Perm.mem_support.mpr hne
        refine ⟨hx, ?_⟩
        have hcoe := Equiv.Perm.coe_support_cycleOf_eq_orbit_zpowers (σ := π) hx
        have hcard_eq : (π.cycleOf x).support.card =
            Fintype.card (MulAction.orbit (Subgroup.zpowers π) x) := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            (Equiv.subtypeEquivRight fun y ↦ by rw [← Finset.mem_coe, hcoe])
        omega
      · rintro ⟨hx, hcs⟩
        have hcoe := Equiv.Perm.coe_support_cycleOf_eq_orbit_zpowers (σ := π) hx
        have hcard_eq : (π.cycleOf x).support.card =
            Fintype.card (MulAction.orbit (Subgroup.zpowers π) x) := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            (Equiv.subtypeEquivRight fun y ↦ by rw [← Finset.mem_coe, hcoe])
        omega
    have hfilt_eq :
        (Finset.univ.filter fun x : Fin m ↦ Function.minimalPeriod π x = k) =
        (π.cycleFactorsFinset.filter fun c ↦ c.support.card = k).biUnion
          (fun c ↦ c.support) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hper_iff]
      constructor
      · rintro ⟨hx, hcs⟩
        exact ⟨π.cycleOf x, ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx, hcs⟩,
          Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hx⟩⟩
      · rintro ⟨c, ⟨hc_mem, hcs⟩, hxc⟩
        have hx : x ∈ π.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc_mem hxc
        have hc_eq : c = π.cycleOf x := by
          by_contra hne
          have hdisj := π.cycleFactorsFinset_pairwise_disjoint hc_mem
            (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx) hne
          have hxc' : x ∈ (π.cycleOf x).support :=
            Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hx⟩
          rcases hdisj x with h1 | h2
          · exact Equiv.Perm.mem_support.mp hxc h1
          · exact Equiv.Perm.mem_support.mp hxc' h2
        exact ⟨hx, by rw [← hc_eq, hcs]⟩
    rw [hfilt_eq, Finset.card_biUnion]
    · have hsum_const :
          ∑ c ∈ π.cycleFactorsFinset.filter (fun c ↦ c.support.card = k), c.support.card =
          ∑ _c ∈ π.cycleFactorsFinset.filter (fun c ↦ c.support.card = k), k :=
        Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
      rw [hsum_const, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      rw [Equiv.Perm.cycleType_def, Multiset.count_map, ← Finset.filter_val,
        Finset.card_def]
      congr 1
      ext c
      simp [eq_comm]
    · intro c₁ hc₁ c₂ hc₂ hne
      have h1 := (Finset.mem_filter.mp hc₁).1
      have h2 := (Finset.mem_filter.mp hc₂).1
      exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π h1 h2 hne).disjoint_support

/-- **Exact expected `k`-cycle count (`eq:exact-ENk`)**:
`𝔼_a[N_k] = ((m)_k / k) * u_{a,k}^2 * Z_{aa}^{(m-k)} / Z_{aa}^{(m)}`. -/
theorem expected_cycle_count_eq {r m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {a : Fin r → ℝ} (hsum : ∑ i, a i = 1) :
    ∑ π : Equiv.Perm (Fin m), (permCycleCount π k : ℝ) * weightedPermProb r m a π =
      ((m.descFactorial k : ℝ) / (k : ℝ)) * (powerSum a k) ^ 2 *
        (permWeightSum r (m - k) a a / permWeightSum r m a a) := by
  classical
  have hZpos : 0 < permWeightSum r m a a := permWeightSum_pos hsum
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold weightedPermProb
  suffices hnum :
      (k : ℝ) * ∑ π : Equiv.Perm (Fin m), (permCycleCount π k : ℝ) * permWeight a a π =
      (m.descFactorial k : ℝ) * (powerSum a k) ^ 2 * permWeightSum r (m - k) a a by
    have hrew :
        ∑ π : Equiv.Perm (Fin m),
          (permCycleCount π k : ℝ) * (permWeight a a π / permWeightSum r m a a) =
        (∑ π : Equiv.Perm (Fin m), (permCycleCount π k : ℝ) * permWeight a a π) /
          permWeightSum r m a a := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun π _ ↦ by ring
    rw [hrew]
    have hZne : permWeightSum r m a a ≠ 0 := ne_of_gt hZpos
    field_simp [hk_ne, hZne] at hnum ⊢
    linarith
  rw [Finset.mul_sum]
  have hlhs :
      ∑ π : Equiv.Perm (Fin m), (k : ℝ) * ((permCycleCount π k : ℝ) * permWeight a a π) =
      ∑ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin m) × Fin m)).filter
          (fun p ↦ Function.minimalPeriod p.1 p.2 = k), permWeight a a p.1 := by
    have hterm (π : Equiv.Perm (Fin m)) :
        (k : ℝ) * ((permCycleCount π k : ℝ) * permWeight a a π) =
        ∑ _x ∈ Finset.univ.filter (fun x : Fin m ↦ Function.minimalPeriod π x = k),
          permWeight a a π := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      congr 1
      exact_mod_cast mul_permCycleCount_eq_card_minimalPeriod hk π
    simp_rw [hterm]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    dsimp only
    exact Finset.sum_filter (p := fun y : Fin m ↦ Function.minimalPeriod π y = k)
      (f := fun _ ↦ permWeight a a π)
  rw [hlhs, permWeightSum_eq_sum_permWeight]
  -- Biject `{(π, x) | minimalPeriod π x = k}` with `(Fin k ↪ Fin m) × Equiv.Perm (Fin (m - k))`!
  have hcomp_card (f : Fin k ↪ Fin m) :
      Fintype.card {i : Fin m // i ∉ Set.range f} = m - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hrange : Fintype.card {i : Fin m // i ∈ Set.range f} = k :=
      (Fintype.card_congr (Equiv.ofInjective f f.injective).symm).trans (Fintype.card_fin k)
    omega
  let compEquiv (f : Fin k ↪ Fin m) : {i : Fin m // i ∉ Set.range f} ≃ Fin (m - k) :=
    Fintype.equivFinOfCardEq (hcomp_card f)
  let splitEquiv (f : Fin k ↪ Fin m) : Fin k ⊕ Fin (m - k) ≃ Fin m :=
    { toFun := Sum.elim f (fun j ↦ ((compEquiv f).symm j).1)
      invFun := fun i ↦ if hi : i ∈ Set.range f then Sum.inl hi.choose
        else Sum.inr (compEquiv f ⟨i, hi⟩)
      left_inv := fun s ↦ by
        rcases s with a | b
        · simp only [Sum.elim_inl]
          have ha : f a ∈ Set.range f := ⟨a, rfl⟩
          simp only [ha, ↓reduceDIte]
          congr 1
          exact f.injective ha.choose_spec
        · simp only [Sum.elim_inr]
          have hb : ((compEquiv f).symm b).1 ∉ Set.range f := ((compEquiv f).symm b).2
          simp only [hb, ↓reduceDIte]
          simp
      right_inv := fun i ↦ by
        by_cases hi : i ∈ Set.range f
        · simp [hi, hi.choose_spec]
        · simp [hi] }
  let toPair : (Fin k ↪ Fin m) × Equiv.Perm (Fin (m - k)) → Equiv.Perm (Fin m) × Fin m :=
    fun q ↦ ((splitEquiv q.1).permCongr (Equiv.Perm.sumCongr (finRotate k) q.2), q.1 ⟨0, hk⟩)
  have htoPair_mem (q : (Fin k ↪ Fin m) × Equiv.Perm (Fin (m - k))) :
      Function.minimalPeriod (toPair q).1 (toPair q).2 = k := by
    have hconj_per :
        Function.minimalPeriod ((splitEquiv q.1).permCongr (Equiv.Perm.sumCongr (finRotate k) q.2))
          (splitEquiv q.1 (Sum.inl ⟨0, hk⟩)) =
        Function.minimalPeriod (Equiv.Perm.sumCongr (finRotate k) q.2) (Sum.inl ⟨0, hk⟩) := by
      have hcomm : Function.Semiconj (splitEquiv q.1)
          (Equiv.Perm.sumCongr (finRotate k) q.2)
          ((splitEquiv q.1).permCongr (Equiv.Perm.sumCongr (finRotate k) q.2)) := by
        intro x; simp [Equiv.permCongr_apply]
      exact semiconj_minimalPeriod_eq (splitEquiv q.1).injective hcomm (Sum.inl ⟨0, hk⟩)
    have hsum_per :
        Function.minimalPeriod (Equiv.Perm.sumCongr (finRotate k) q.2) (Sum.inl ⟨0, hk⟩) =
        Function.minimalPeriod (finRotate k) ⟨0, hk⟩ := by
      have hcomm : Function.Semiconj (Sum.inl : Fin k → Fin k ⊕ Fin (m - k))
          (finRotate k) (Equiv.Perm.sumCongr (finRotate k) q.2) := by
        intro x; rfl
      exact semiconj_minimalPeriod_eq Sum.inl_injective hcomm ⟨0, hk⟩
    have hrot_per : Function.minimalPeriod (finRotate k) ⟨0, hk⟩ = k := by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      change Function.minimalPeriod (finRotate (n + 1)) 0 = n + 1
      have hit (j : ℕ) (hj : j ≤ n) : ((finRotate (n + 1))^[j]) 0 = ⟨j, Nat.lt_succ_of_le hj⟩ := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
          exact finRotate_of_lt (Nat.lt_of_succ_le hj)
      have hper : Function.IsPeriodicPt (finRotate (n + 1)) (n + 1) 0 := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
          hit n le_rfl]
        exact finRotate_last
      have hle := hper.minimalPeriod_le (Nat.succ_pos n)
      have hpos := hper.minimalPeriod_pos (Nat.succ_pos n)
      by_contra hne
      have hlt : Function.minimalPeriod (finRotate (n + 1)) 0 ≤ n := by omega
      have hfix := Function.iterate_minimalPeriod (f := finRotate (n + 1)) (x := (0 : Fin (n + 1)))
      rw [hit _ hlt] at hfix
      have hval := congrArg Fin.val hfix
      simp at hval
      omega
    exact hconj_per.trans (hsum_per.trans hrot_per)
  have htoPair_wt (q : (Fin k ↪ Fin m) × Equiv.Perm (Fin (m - k))) :
      permWeight a a (toPair q).1 = (powerSum a k) ^ 2 * permWeight a a q.2 := by
    unfold permWeight toPair
    rw [Equiv.Perm.parts_partition_permCongr, Equiv.Perm.parts_partition_sumCongr,
      parts_partition_finRotate hk, Multiset.map_add, Multiset.prod_add,
      Multiset.map_singleton, Multiset.prod_singleton, sq]
  have htoPair_inj : Function.Injective toPair := by
    rintro ⟨f₁, σ₁⟩ ⟨f₂, σ₂⟩ heq
    have hπ := congrArg Prod.fst heq
    have hx := congrArg Prod.snd heq
    dsimp only [toPair] at hπ hx
    have hiter (f : Fin k ↪ Fin m) (σ : Equiv.Perm (Fin (m - k))) (j : Fin k) :
        ((splitEquiv f).permCongr (Equiv.Perm.sumCongr (finRotate k) σ))^[j.1] (f ⟨0, hk⟩) =
          f j := by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      have hcomm : Function.Semiconj (splitEquiv f)
          (Equiv.Perm.sumCongr (finRotate (n + 1)) σ)
          ((splitEquiv f).permCongr (Equiv.Perm.sumCongr (finRotate (n + 1)) σ)) := by
        intro x; simp [Equiv.permCongr_apply]
      have hcomm2 : Function.Semiconj (Sum.inl : Fin (n + 1) → Fin (n + 1) ⊕ Fin (m - (n + 1)))
          (finRotate (n + 1)) (Equiv.Perm.sumCongr (finRotate (n + 1)) σ) := fun _ ↦ rfl
      have hit (t : ℕ) (ht : t ≤ n) : ((finRotate (n + 1))^[t]) 0 = ⟨t, Nat.lt_succ_of_le ht⟩ := by
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
          exact finRotate_of_lt (Nat.lt_of_succ_le ht)
      change ((splitEquiv f).permCongr (Equiv.Perm.sumCongr (finRotate (n + 1)) σ))^[j.1]
          (splitEquiv f (Sum.inl 0)) = splitEquiv f (Sum.inl j)
      rw [← (hcomm.iterate_right j.1).eq, ← (hcomm2.iterate_right j.1).eq,
        hit j.1 (Nat.lt_succ_iff.mp j.isLt)]
    have hf : f₁ = f₂ := by
      refine DFunLike.ext _ _ fun j ↦ ?_
      rw [← hiter f₁ σ₁ j, ← hiter f₂ σ₂ j, hπ, hx]
    subst hf
    have hsum_eq : Equiv.Perm.sumCongr (finRotate k) σ₁ = Equiv.Perm.sumCongr (finRotate k) σ₂ :=
      (splitEquiv f₁).permCongr.injective hπ
    have hσ : σ₁ = σ₂ := by
      refine Equiv.ext fun j ↦ ?_
      have hj := congrArg (fun p : Equiv.Perm (Fin k ⊕ Fin (m - k)) ↦ p (Sum.inr j)) hsum_eq
      simpa [Equiv.Perm.sumCongr_apply] using hj
    subst hσ; rfl
  have htoPair_surj : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin m) × Fin m)).filter
      (fun p ↦ Function.minimalPeriod p.1 p.2 = k),
      ∃ q : (Fin k ↪ Fin m) × Equiv.Perm (Fin (m - k)), toPair q = p := by
    rintro ⟨π, x⟩ hp
    have hper : Function.minimalPeriod π x = k := (Finset.mem_filter.mp hp).2
    let f : Fin k ↪ Fin m :=
      ⟨fun j ↦ (π^[j.1]) x, fun i j hij ↦ by
        have hlt_i : i.1 < Function.minimalPeriod π x := hper ▸ i.isLt
        have hlt_j : j.1 < Function.minimalPeriod π x := hper ▸ j.isLt
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod hlt_i hlt_j hij)⟩
    have hf_apply (j : Fin k) : f j = (π^[j.1]) x := rfl
    have hinv_range (y : Fin m) : π y ∈ Set.range f ↔ y ∈ Set.range f := by
      constructor
      · rintro ⟨j, hj⟩
        by_cases hj0 : j.1 = 0
        · have hy : π y = x := by
            have : j = ⟨0, hk⟩ := Fin.ext hj0
            subst this; simpa [hf_apply] using hj.symm
          refine ⟨⟨k - 1, Nat.sub_lt hk one_pos⟩, ?_⟩
          apply π.injective
          rw [hf_apply, ← Function.iterate_succ_apply' π (k - 1) x, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hk, ← hper, Function.iterate_minimalPeriod, hy]
        · refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
          apply π.injective
          rw [hf_apply, ← Function.iterate_succ_apply' π (j.1 - 1) x, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega)]
          exact hj
      · rintro ⟨j, rfl⟩
        by_cases hj : j.1 + 1 < k
        · refine ⟨⟨j.1 + 1, hj⟩, ?_⟩
          rw [hf_apply, hf_apply, Function.iterate_succ_apply']
        · have hjk : j.1 + 1 = k := by omega
          refine ⟨⟨0, hk⟩, ?_⟩
          rw [hf_apply, hf_apply, ← Function.iterate_succ_apply' π j.1 x, Nat.succ_eq_add_one, hjk]
          change (π^[0]) x = (π^[k]) x
          rw [← hper, Function.iterate_minimalPeriod]
          rfl
    let σ_sub : Equiv.Perm {i : Fin m // i ∉ Set.range f} :=
      π.subtypePerm fun i ↦ not_congr (hinv_range i)
    let σ : Equiv.Perm (Fin (m - k)) := (compEquiv f).permCongr σ_sub
    refine ⟨(f, σ), Prod.ext ?_ rfl⟩
    refine Equiv.ext fun i ↦ ?_
    by_cases hi : i ∈ Set.range f
    · rcases hi with ⟨j, rfl⟩
      have harg : (splitEquiv f).symm (f j) = Sum.inl j :=
        (splitEquiv f).symm_apply_apply (Sum.inl j)
      simp only [toPair, Equiv.permCongr_apply, harg, Equiv.Perm.sumCongr_apply, Sum.map_inl]
      change f (finRotate k j) = π (f j)
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      by_cases hj : j.1 < n
      · have hrot : finRotate (n + 1) j = ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ := by
          simpa using finRotate_of_lt hj
        rw [hrot, hf_apply, hf_apply, Function.iterate_succ_apply']
      · have hjlast : j = Fin.last n :=
          Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
        subst hjlast
        rw [finRotate_last, hf_apply, hf_apply, Fin.val_zero, Fin.val_last,
          ← Function.iterate_succ_apply' π n x, Nat.succ_eq_add_one, ← hper,
          Function.iterate_minimalPeriod]
        rfl
    · have harg : (splitEquiv f).symm i = Sum.inr (compEquiv f ⟨i, hi⟩) := by
        simp only [splitEquiv, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]
      simp only [toPair, Equiv.permCongr_apply, harg, Equiv.Perm.sumCongr_apply, Sum.map_inr,
        σ, σ_sub, Equiv.symm_apply_apply]
      simp [splitEquiv]
  have hsum_bij :
      ∑ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin m) × Fin m)).filter
          (fun p ↦ Function.minimalPeriod p.1 p.2 = k), permWeight a a p.1 =
      ∑ q : (Fin k ↪ Fin m) × Equiv.Perm (Fin (m - k)),
        (powerSum a k) ^ 2 * permWeight a a q.2 := by
    symm
    refine Finset.sum_bij (fun q _ ↦ toPair q)
      (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoPair_mem q⟩)
      (fun q₁ _ q₂ _ h ↦ htoPair_inj h)
      (fun p hp ↦ by obtain ⟨q, hq⟩ := htoPair_surj p hp; exact ⟨q, Finset.mem_univ q, hq⟩)
      (fun q _ ↦ (htoPair_wt q).symm)
  rw [hsum_bij, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin]
  ring

/-- **Lemma 3.8 (Expected long cycles, `lem:long-cycles`)**: if `a ≥ 0` sums to `1` and
`max_i a_i ≤ B / r`, then for every `1 ≤ k ≤ m`,
`𝔼_a[N_k] ≤ (m^k / k) (B / r)^{2k - 2}`, and if `θ = m B^2 / r^2 < 1`, then the probability
that `π` has some cycle of length `> K` is at most `m θ^K / ((K + 1)(1 - θ))`. -/
theorem expected_long_cycles {r m : ℕ} {a : Fin r → ℝ} {B : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) (hle : ∀ i, a i ≤ B / (r : ℝ)) :
    (∀ k, 1 ≤ k → k ≤ m →
      ∑ π : Equiv.Perm (Fin m), (permCycleCount π k : ℝ) * weightedPermProb r m a π ≤
        ((m : ℝ) ^ k / (k : ℝ)) * (B / (r : ℝ)) ^ (2 * k - 2)) ∧
    (∀ K : ℕ,
      let θ : ℝ := (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2
      θ < 1 →
      ∑ π ∈ Finset.univ.filter
          (fun π : Equiv.Perm (Fin m) ↦ ∃ d ∈ π.partition.parts.toFinset, K < d),
          weightedPermProb r m a π ≤
        (m : ℝ) * θ ^ K / (((K : ℝ) + 1) * (1 - θ))) := by
  have hENk (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
      ∑ π : Equiv.Perm (Fin m), (permCycleCount π k : ℝ) * weightedPermProb r m a π ≤
        ((m : ℝ) ^ k / (k : ℝ)) * (B / (r : ℝ)) ^ (2 * k - 2) := by
    rw [expected_cycle_count_eq hk hkm hsum]
    have hZpos : 0 < permWeightSum r m a a := permWeightSum_pos hsum
    have hratio : permWeightSum r (m - k) a a / permWeightSum r m a a ≤ 1 :=
      (div_le_one hZpos).mpr (permWeightSum_le_of_le hkm ha hsum)
    have hdesc : (m.descFactorial k : ℝ) ≤ (m : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_le_pow m k
    have hu : powerSum a k ≤ (B / (r : ℝ)) ^ (k - 1) := powerSum_le_pow ha hsum hle hk
    have hu_sq : (powerSum a k) ^ 2 ≤ (B / (r : ℝ)) ^ (2 * k - 2) := by
      have h1 : (powerSum a k) ^ 2 ≤ ((B / (r : ℝ)) ^ (k - 1)) ^ 2 :=
        pow_le_pow_left₀ (powerSum_nonneg ha k) hu 2
      have hexp : (k - 1) * 2 = 2 * k - 2 := by omega
      rwa [← pow_mul, hexp] at h1
    have h1 : ((m.descFactorial k : ℝ) / (k : ℝ)) * (powerSum a k) ^ 2 ≤
        ((m : ℝ) ^ k / (k : ℝ)) * (B / (r : ℝ)) ^ (2 * k - 2) := by
      refine mul_le_mul (div_le_div_of_nonneg_right hdesc (Nat.cast_nonneg k)) hu_sq
        (sq_nonneg _) (by positivity)
    calc
      ((m.descFactorial k : ℝ) / (k : ℝ)) * (powerSum a k) ^ 2 *
          (permWeightSum r (m - k) a a / permWeightSum r m a a)
        ≤ ((m.descFactorial k : ℝ) / (k : ℝ)) * (powerSum a k) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ((m.descFactorial k : ℝ) / (k : ℝ)) * (powerSum a k) ^ 2 := mul_one _
      _ ≤ ((m : ℝ) ^ k / (k : ℝ)) * (B / (r : ℝ)) ^ (2 * k - 2) := h1
  refine ⟨hENk, fun K hθ ↦ ?_⟩
  set θ : ℝ := (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2
  have hZpos : 0 < permWeightSum r m a a := permWeightSum_pos hsum
  have hw_nonneg (π : Equiv.Perm (Fin m)) : 0 ≤ weightedPermProb r m a π :=
    div_nonneg (permWeight_nonneg ha ha π) hZpos.le
  -- Union bound over `k ∈ Icc (K + 1) m`.
  have hunion :
      ∑ π ∈ Finset.univ.filter
          (fun π : Equiv.Perm (Fin m) ↦ ∃ d ∈ π.partition.parts.toFinset, K < d),
        weightedPermProb r m a π ≤
      ∑ k ∈ Finset.Icc (K + 1) m,
        ∑ π : Equiv.Perm (Fin m), (permCycleCount π k : ℝ) * weightedPermProb r m a π := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_le_sum fun π _ ↦ ?_
    split_ifs with h
    · rcases h with ⟨d, hd_mem_fs, hd_gt⟩
      have hd_mem : d ∈ π.partition.parts := Multiset.mem_toFinset.mp hd_mem_fs
      have hd_le : d ≤ m := by
        have := Multiset.le_sum_of_mem hd_mem
        rwa [π.partition.parts_sum, Fintype.card_fin] at this
      have hcnt : (1 : ℝ) ≤ (permCycleCount π d : ℝ) := by
        exact_mod_cast Multiset.one_le_count_iff_mem.mpr hd_mem
      have hmem_Icc : d ∈ Finset.Icc (K + 1) m := Finset.mem_Icc.mpr ⟨by omega, hd_le⟩
      calc
        weightedPermProb r m a π = 1 * weightedPermProb r m a π := (one_mul _).symm
        _ ≤ (permCycleCount π d : ℝ) * weightedPermProb r m a π :=
            mul_le_mul_of_nonneg_right hcnt (hw_nonneg π)
        _ ≤ ∑ k ∈ Finset.Icc (K + 1) m, (permCycleCount π k : ℝ) * weightedPermProb r m a π :=
            Finset.single_le_sum (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw_nonneg π)) hmem_Icc
    · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw_nonneg π)
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc (K + 1) m) :
      ((m : ℝ) ^ k / (k : ℝ)) * (B / (r : ℝ)) ^ (2 * k - 2) ≤
        ((m : ℝ) / ((K : ℝ) + 1)) * θ ^ (k - 1) := by
    have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkK : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hpow_eq : (m : ℝ) ^ k * (B / (r : ℝ)) ^ (2 * k - 2) = (m : ℝ) * θ ^ (k - 1) := by
      have hexp : 2 * k - 2 = 2 * (k - 1) := by omega
      rw [hexp, pow_mul, div_pow, show (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hk1], mul_assoc, ← mul_pow]
      congr 2
      dsimp [θ]
      ring
    calc
      ((m : ℝ) ^ k / (k : ℝ)) * (B / (r : ℝ)) ^ (2 * k - 2)
        = (m : ℝ) * θ ^ (k - 1) / (k : ℝ) := by rw [← hpow_eq]; ring
      _ ≤ (m : ℝ) * θ ^ (k - 1) / ((K : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hkK
      _ = ((m : ℝ) / ((K : ℝ) + 1)) * θ ^ (k - 1) := by ring
  have hgeom : ∑ k ∈ Finset.Icc (K + 1) m, θ ^ (k - 1) ≤ θ ^ K / (1 - θ) := by
    by_cases hKm : m < K + 1
    · have : Finset.Icc (K + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]
      exact div_nonneg (pow_nonneg hθ_nonneg K) (by linarith)
    · have hshift : ∑ k ∈ Finset.Icc (K + 1) m, θ ^ (k - 1) =
          θ ^ K * ∑ j ∈ Finset.range (m - K), θ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - (K + 1))
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
          (fun j hj ↦ ⟨j + K + 1, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun k hk ↦ by
            rw [← pow_add]
            congr 1
            have := Finset.mem_Icc.mp hk; omega)
      rw [hshift, geom_sum_eq (ne_of_lt hθ)]
      have h1 : (θ ^ (m - K) - 1) / (θ - 1) = (1 - θ ^ (m - K)) / (1 - θ) := by
        have hne : 1 - θ ≠ 0 := by linarith
        have hne' : θ - 1 ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [h1]
      have hle1 : (1 - θ ^ (m - K)) / (1 - θ) ≤ 1 / (1 - θ) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ_nonneg (m - K)]) (by linarith)
      calc
        θ ^ K * ((1 - θ ^ (m - K)) / (1 - θ)) ≤ θ ^ K * (1 / (1 - θ)) :=
          mul_le_mul_of_nonneg_left hle1 (pow_nonneg hθ_nonneg K)
        _ = θ ^ K / (1 - θ) := by ring
  calc
    ∑ π ∈ Finset.univ.filter
        (fun π : Equiv.Perm (Fin m) ↦ ∃ d ∈ π.partition.parts.toFinset, K < d),
        weightedPermProb r m a π
      ≤ ∑ k ∈ Finset.Icc (K + 1) m,
          ∑ π : Equiv.Perm (Fin m), (permCycleCount π k : ℝ) * weightedPermProb r m a π := hunion
    _ ≤ ∑ k ∈ Finset.Icc (K + 1) m, ((m : ℝ) ^ k / (k : ℝ)) * (B / (r : ℝ)) ^ (2 * k - 2) :=
        Finset.sum_le_sum fun k hk ↦
          hENk k (by have := (Finset.mem_Icc.mp hk).1; omega) (Finset.mem_Icc.mp hk).2
    _ ≤ ∑ k ∈ Finset.Icc (K + 1) m, ((m : ℝ) / ((K : ℝ) + 1)) * θ ^ (k - 1) :=
        Finset.sum_le_sum hterm
    _ = ((m : ℝ) / ((K : ℝ) + 1)) * ∑ k ∈ Finset.Icc (K + 1) m, θ ^ (k - 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((m : ℝ) / ((K : ℝ) + 1)) * (θ ^ K / (1 - θ)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (m : ℝ) * θ ^ K / (((K : ℝ) + 1) * (1 - θ)) := by
        rw [div_mul_div_comm]

/-- **Proposition 3.9 (Cauchy cancellation bound, `prop:cauchy-cancel`)**:
if `a₀, a₁ ≥ 0` sum to `1`, share power sums `1 ≤ k ≤ K`, and satisfy `max_{b,i} a_i^{(b)} ≤ B/r`
with `θ = m B^2 / r^2 < 1`, then
`d_tr(Ψ̄_0^{(m)}, Ψ̄_1^{(m)}) ≤ √(2 m θ^K / ((K + 1)(1 - θ)))`. -/
theorem cauchy_cancellation_bound {r m K : ℕ} {a₀ a₁ : Fin r → ℝ} {B : ℝ}
    (ha₀ : ∀ i, 0 ≤ a₀ i) (ha₁ : ∀ i, 0 ≤ a₁ i)
    (hsum₀ : ∑ i, a₀ i = 1) (hsum₁ : ∑ i, a₁ i = 1)
    (hmom : ∀ k, 1 ≤ k → k ≤ K → powerSum a₀ k = powerSum a₁ k)
    (hle₀ : ∀ i, a₀ i ≤ B / (r : ℝ)) (hle₁ : ∀ i, a₁ i ≤ B / (r : ℝ))
    (hθ : (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2 < 1) :
    traceDistance (sizeBiasedAvgPureState r m a₀) (sizeBiasedAvgPureState r m a₁) ≤
      Real.sqrt (2 * (m : ℝ) * ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) ^ K /
        (((K : ℝ) + 1) * (1 - (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2))) := by
  classical
  rw [traceDistance_sizeBiasedAvgPureState_eq_tv ha₀ ha₁ hsum₀ hsum₁]
  have hC₀_pos : 0 < cauchySum r m a₀ a₀ := by
    have hZ := permWeightSum_pos (m := m) hsum₀
    unfold permWeightSum at hZ
    exact pos_of_mul_pos_right hZ (Nat.cast_nonneg _)
  have hC₁_pos : 0 < cauchySum r m a₁ a₁ := by
    have hZ := permWeightSum_pos (m := m) hsum₁
    unfold permWeightSum at hZ
    exact pos_of_mul_pos_right hZ (Nat.cast_nonneg _)
  have hP0_nn (μ : m.Partition) : 0 ≤ schurLaw r m a₀ μ := by
    rw [schurLaw_eq]; exact div_nonneg (sq_nonneg _) (sum_schurPoly_sq_pos hsum₀).le
  have hP1_nn (μ : m.Partition) : 0 ≤ schurLaw r m a₁ μ := by
    rw [schurLaw_eq]; exact div_nonneg (sq_nonneg _) (sum_schurPoly_sq_pos hsum₁).le
  have hP0_sum : ∑ μ : m.Partition, schurLaw r m a₀ μ = 1 := by
    simp_rw [schurLaw_eq]
    rw [← Finset.sum_div, div_self (ne_of_gt (sum_schurPoly_sq_pos hsum₀))]
  have hP1_sum : ∑ μ : m.Partition, schurLaw r m a₁ μ = 1 := by
    simp_rw [schurLaw_eq]
    rw [← Finset.sum_div, div_self (ne_of_gt (sum_schurPoly_sq_pos hsum₁))]
  -- Hellinger affinity lower bound: `A_m ≥ C_{01} / √(C_{00} C_{11}) = Z_{01} / √(Z_{00} Z_{11})`.
  have hZ0_pos : 0 < permWeightSum r m a₀ a₀ := permWeightSum_pos hsum₀
  have hZ1_pos : 0 < permWeightSum r m a₁ a₁ := permWeightSum_pos hsum₁
  have hA_ge :
      permWeightSum r m a₀ a₁ / Real.sqrt (permWeightSum r m a₀ a₀ * permWeightSum r m a₁ a₁) ≤
        hellingerAffinity (schurLaw r m a₀) (schurLaw r m a₁) := by
    have hCeq (a : Fin r → ℝ) :
        ∑ ν : m.Partition, (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ ν)) ^ 2 =
          cauchySum r m a a :=
      Finset.sum_congr rfl fun ν _ ↦ sq _
    have hC01_le :
        cauchySum r m a₀ a₁ / Real.sqrt (cauchySum r m a₀ a₀ * cauchySum r m a₁ a₁) ≤
          hellingerAffinity (schurLaw r m a₀) (schurLaw r m a₁) := by
      rw [hellingerAffinity_eq, cauchySum_eq, Finset.sum_div]
      refine Finset.sum_le_sum fun μ _ ↦ ?_
      rw [schurLaw_eq, schurLaw_eq, hCeq a₀, hCeq a₁]
      have hprod :
          (MvPolynomial.aeval a₀ (TauCeti.schurPoly (Fin r) ℝ μ)) ^ 2 / cauchySum r m a₀ a₀ *
            ((MvPolynomial.aeval a₁ (TauCeti.schurPoly (Fin r) ℝ μ)) ^ 2 / cauchySum r m a₁ a₁) =
          (MvPolynomial.aeval a₀ (TauCeti.schurPoly (Fin r) ℝ μ) *
            MvPolynomial.aeval a₁ (TauCeti.schurPoly (Fin r) ℝ μ)) ^ 2 /
            (cauchySum r m a₀ a₀ * cauchySum r m a₁ a₁) := by ring
      rw [hprod, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
      exact div_le_div_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
    have hZratio :
        permWeightSum r m a₀ a₁ / Real.sqrt (permWeightSum r m a₀ a₀ * permWeightSum r m a₁ a₁) =
        cauchySum r m a₀ a₁ / Real.sqrt (cauchySum r m a₀ a₀ * cauchySum r m a₁ a₁) := by
      unfold permWeightSum
      have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hmul : (m.factorial : ℝ) * cauchySum r m a₀ a₀ *
            ((m.factorial : ℝ) * cauchySum r m a₁ a₁) =
          (m.factorial : ℝ) ^ 2 * (cauchySum r m a₀ a₀ * cauchySum r m a₁ a₁) := by ring
      rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm_pos.le]
      field_simp [ne_of_gt hm_pos]
    rwa [hZratio]
  -- Partition `S_m` into short-cycle permutations (`∀ d ∈ parts, d ≤ K`) and long-cycle ones.
  let Sshort := Finset.univ.filter
    (fun π : Equiv.Perm (Fin m) ↦ ∀ d ∈ π.partition.parts.toFinset, d ≤ K)
  let Slong := Finset.univ.filter
    (fun π : Equiv.Perm (Fin m) ↦ ∃ d ∈ π.partition.parts.toFinset, K < d)
  have hshort_eq (π : Equiv.Perm (Fin m)) (hπ : π ∈ Sshort) :
      permWeight a₀ a₁ π = permWeight a₀ a₀ π ∧ permWeight a₀ a₁ π = permWeight a₁ a₁ π := by
    have hall : ∀ d ∈ π.partition.parts, d ≤ K := fun d hd ↦
      (Finset.mem_filter.mp hπ).2 d (Multiset.mem_toFinset.mpr hd)
    have hpos : ∀ d ∈ π.partition.parts, 1 ≤ d := fun d hd ↦
      Nat.succ_le_of_lt (π.partition.parts_pos hd)
    constructor <;> (
      unfold permWeight
      congr 1
      refine Multiset.map_congr rfl fun d hd ↦ ?_
      rw [hmom d (hpos d hd) (hall d hd)])
  let Zstar : ℝ := ∑ π ∈ Sshort, permWeight a₀ a₁ π
  let δ₀ : ℝ := ∑ π ∈ Slong, weightedPermProb r m a₀ π
  let δ₁ : ℝ := ∑ π ∈ Slong, weightedPermProb r m a₁ π
  have hZstar_ge : Zstar ≤ permWeightSum r m a₀ a₁ := by
    rw [permWeightSum_eq_sum_permWeight]
    exact Finset.sum_le_univ_sum_of_nonneg fun π ↦ permWeight_nonneg ha₀ ha₁ π
  have hZstar_eq0 : Zstar = (1 - δ₀) * permWeightSum r m a₀ a₀ := by
    have hcomp :
        (∑ π ∈ Sshort, permWeight a₀ a₀ π) + (∑ π ∈ Slong, permWeight a₀ a₀ π) =
          permWeightSum r m a₀ a₀ := by
      rw [permWeightSum_eq_sum_permWeight, ← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext π
        simp only [Sshort, Slong, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        by_cases h : ∃ d ∈ π.partition.parts.toFinset, K < d
        · exact Or.inr h
        · push Not at h; exact Or.inl h
      · rw [Finset.disjoint_left]
        intro π h1 h2
        rcases (Finset.mem_filter.mp h2).2 with ⟨d, hd, hgt⟩
        have hle := (Finset.mem_filter.mp h1).2 d hd
        omega
    have hZstar0 : Zstar = ∑ π ∈ Sshort, permWeight a₀ a₀ π :=
      Finset.sum_congr rfl fun π hπ ↦ (hshort_eq π hπ).1
    have hδ0 : δ₀ * permWeightSum r m a₀ a₀ = ∑ π ∈ Slong, permWeight a₀ a₀ π := by
      dsimp [δ₀]; unfold weightedPermProb
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun π _ ↦ div_mul_cancel₀ _ (ne_of_gt hZ0_pos)
    linarith
  have hZstar_eq1 : Zstar = (1 - δ₁) * permWeightSum r m a₁ a₁ := by
    have hcomp :
        (∑ π ∈ Sshort, permWeight a₁ a₁ π) + (∑ π ∈ Slong, permWeight a₁ a₁ π) =
          permWeightSum r m a₁ a₁ := by
      rw [permWeightSum_eq_sum_permWeight, ← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext π
        simp only [Sshort, Slong, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        by_cases h : ∃ d ∈ π.partition.parts.toFinset, K < d
        · exact Or.inr h
        · push Not at h; exact Or.inl h
      · rw [Finset.disjoint_left]
        intro π h1 h2
        rcases (Finset.mem_filter.mp h2).2 with ⟨d, hd, hgt⟩
        have hle := (Finset.mem_filter.mp h1).2 d hd
        omega
    have hZstar1 : Zstar = ∑ π ∈ Sshort, permWeight a₁ a₁ π :=
      Finset.sum_congr rfl fun π hπ ↦ (hshort_eq π hπ).2
    have hδ1 : δ₁ * permWeightSum r m a₁ a₁ = ∑ π ∈ Slong, permWeight a₁ a₁ π := by
      dsimp [δ₁]; unfold weightedPermProb
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun π _ ↦ div_mul_cancel₀ _ (ne_of_gt hZ1_pos)
    linarith
  have hZstar_nn : 0 ≤ Zstar :=
    Finset.sum_nonneg fun π _ ↦ permWeight_nonneg ha₀ ha₁ π
  have h1mδ0_nn : 0 ≤ 1 - δ₀ := by nlinarith
  have h1mδ1_nn : 0 ≤ 1 - δ₁ := by nlinarith
  have hδ0_nn : 0 ≤ δ₀ :=
    Finset.sum_nonneg fun π _ ↦ div_nonneg (permWeight_nonneg ha₀ ha₀ π) hZ0_pos.le
  have hδ1_nn : 0 ≤ δ₁ :=
    Finset.sum_nonneg fun π _ ↦ div_nonneg (permWeight_nonneg ha₁ ha₁ π) hZ1_pos.le
  have hA_sq_ge : (1 - δ₀) * (1 - δ₁) ≤
    hellingerAffinity (schurLaw r m a₀) (schurLaw r m a₁) ^ 2 := by
    have hsqrt_le : Real.sqrt ((1 - δ₀) * (1 - δ₁)) ≤
        permWeightSum r m a₀ a₁ / Real.sqrt (permWeightSum r m a₀ a₀ * permWeightSum r m a₁ a₁)
          := by
      have hZsq : Zstar ^ 2 = (1 - δ₀) * (1 - δ₁) *
          (permWeightSum r m a₀ a₀ * permWeightSum r m a₁ a₁) := by
        calc Zstar ^ 2 = Zstar * Zstar := sq Zstar
          _ = ((1 - δ₀) * permWeightSum r m a₀ a₀) * ((1 - δ₁) * permWeightSum r m a₁ a₁) := by
              rw [← hZstar_eq0, ← hZstar_eq1]
          _ = _ := by ring
      have hZstar_ratio :
          Zstar / Real.sqrt (permWeightSum r m a₀ a₀ * permWeightSum r m a₁ a₁) =
            Real.sqrt ((1 - δ₀) * (1 - δ₁)) := by
        rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hZ0_pos hZ1_pos)))]
        rw [← Real.sqrt_mul (mul_nonneg h1mδ0_nn h1mδ1_nn), ← hZsq, Real.sqrt_sq hZstar_nn]
      rw [← hZstar_ratio]
      exact div_le_div_of_nonneg_right hZstar_ge (Real.sqrt_nonneg _)
    have hcomb := hsqrt_le.trans hA_ge
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcomb 2
    rwa [Real.sq_sqrt (mul_nonneg h1mδ0_nn h1mδ1_nn)] at hsq
  have hδ0_le := (expected_long_cycles ha₀ hsum₀ hle₀).2 K hθ
  have hδ1_le := (expected_long_cycles ha₁ hsum₁ hle₁).2 K hθ
  have htv := tvDist_le_sqrt_one_sub_hellingerAffinity_sq hP0_nn hP1_nn hP0_sum hP1_sum
  refine htv.trans (Real.sqrt_le_sqrt ?_)
  have h1m : 1 - hellingerAffinity (schurLaw r m a₀) (schurLaw r m a₁) ^ 2 ≤ δ₀ + δ₁ := by
    nlinarith [mul_nonneg hδ0_nn hδ1_nn]
  have hsum_δ : δ₀ + δ₁ ≤
      2 * (m : ℝ) * ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) ^ K /
        (((K : ℝ) + 1) * (1 - (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2)) := by
    have : (m : ℝ) * ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) ^ K /
          (((K : ℝ) + 1) * (1 - (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2)) +
        (m : ℝ) * ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) ^ K /
          (((K : ℝ) + 1) * (1 - (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2)) =
        2 * (m : ℝ) * ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) ^ K /
          (((K : ℝ) + 1) * (1 - (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2)) := by ring
    linarith
  exact h1m.trans hsum_δ

end CauchyAndCycles

/-! ### Choosing the base copy count (`cor:base-indist`) -/

section BaseIndistinguishability

/-- Elementary asymptotic bound: for every `D > 0` and `c > 0`, eventually `c * log x ≥ D` and
`log (log x) ≤ log x / 2` and `x^c ≥ (log x)^D`. -/
private theorem exists_nat_rpow_ge_log_rpow (D : ℝ) :
    ∃ r₀ : ℕ, 16 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → (Real.log r) ^ D ≤ (r : ℝ) := by
  have hlim : Tendsto (fun x : ℝ ↦ (Real.log x) ^ D / x) atTop (𝓝 0) := by
    have h1 := isLittleO_log_rpow_rpow_atTop D (s := 1) one_pos
    simpa [Real.rpow_one] using h1.tendsto_div_nhds_zero
  have hev := hlim.eventually (gt_mem_nhds one_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  refine ⟨max 16 (Nat.ceil R + 1), le_max_left _ _, fun r hr ↦ ?_⟩
  have hrR : R ≤ (r : ℝ) := by
    have h1 : Nat.ceil R + 1 ≤ r := (le_max_right _ _).trans hr
    have h2 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have h3 : (Nat.ceil R : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
    linarith
  have hpos : (0 : ℝ) < (r : ℝ) := by
    have : 16 ≤ r := (le_max_left _ _).trans hr
    exact_mod_cast (by omega : 0 < r)
  have hlt := hR (r : ℝ) hrR
  exact (div_le_one hpos).mp hlt.le

/-- **Corollary 3.10 (Base indistinguishability package, `cor:base-indist`)**: for every
prescribed support fraction `α_* > 0`, there exist universal constants `C₂ > 0` and `r₀ ≥ 16`,
together with spectra `a₀, a₁ : Fin r → ℝ`, entry bound `B ≥ 1`, and copy count `m` for every
`r ≥ r₀`, satisfying:
1. `a₀, a₁ ≥ 0` sum to `1`, `#{i | a₀ i > 0} ≤ α_* r`, and
   `#{i | (1/4)/r ≤ a₁ i ≤ 4/r} ≥ (1/2) r`;
2. `a_b i ≤ B / r` with `m B^2 / r^2 ≤ (log r)^{-2}` and `r^2 / (log r)^{C₂} ≤ m ≤ r^2`;
3. `d_tr(Ψ̄_0^{(m)}, Ψ̄_1^{(m)}) ≤ 1 / r` (in particular, `o(1)` as `r → ∞`). -/
theorem base_indistinguishability_package (α_star : ℝ) (hα : 0 < α_star) :
    ∃ (C₂ : ℝ) (r₀ : ℕ), 2 ≤ C₂ ∧ 16 ≤ r₀ ∧
      ∀ r : ℕ, r₀ ≤ r →
        ∃ (m : ℕ) (B : ℝ) (a₀ a₁ : Fin r → ℝ),
          1 ≤ m ∧ 1 ≤ B ∧
          (∀ i, 0 ≤ a₀ i) ∧ (∀ i, 0 ≤ a₁ i) ∧
          (∑ i, a₀ i = 1) ∧ (∑ i, a₁ i = 1) ∧
          (∀ i, a₀ i ≤ B / (r : ℝ)) ∧ (∀ i, a₁ i ≤ B / (r : ℝ)) ∧
          (((Finset.univ.filter fun i : Fin r ↦ 0 < a₀ i).card : ℝ) ≤ α_star * (r : ℝ)) ∧
          ((1 / 2 : ℝ) * (r : ℝ) ≤
            ((Finset.univ.filter fun i : Fin r ↦
              (1 / 4 : ℝ) / (r : ℝ) ≤ a₁ i ∧ a₁ i ≤ 4 / (r : ℝ)).card : ℝ)) ∧
          ((r : ℝ) ^ 2 / (Real.log r) ^ C₂ ≤ (m : ℝ)) ∧
          ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2 ≤ (Real.log r) ^ (-2 : ℝ)) ∧
          traceDistance (sizeBiasedAvgPureState r m a₀) (sizeBiasedAvgPureState r m a₁) ≤
            (r : ℝ)⁻¹ := by
  obtain ⟨M_star, C₀, C₁, r₁, hM_star, hC₀, hC₁, hr₁, hmt⟩ := exact_moment_twins α_star hα
  -- Choose `c_K = C₀ / 2`, `A = max 2 (20 / c_K)`, and `C₂ = 2 * M_star + A + 4`.
  let cK : ℝ := C₀ / 2
  have hcK : 0 < cK := by positivity
  let A : ℝ := max 2 (20 / cK)
  have hA2 : 2 ≤ A := le_max_left _ _
  have hAcK : 20 ≤ A * cK := by
    have : 20 / cK ≤ A := le_max_right _ _
    have := mul_le_mul_of_nonneg_right this hcK.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hcK)] at this
  let C₂ : ℝ := 2 * (M_star : ℝ) + A + 4
  have hC₂ : 2 ≤ C₂ := by dsimp [C₂]; linarith
  -- Threshold `r₀` large enough for all log/polylog comparisons.
  have hlim_ratio : Tendsto (fun x : ℝ ↦ Real.log x / Real.log (Real.log x)) atTop atTop := by
    have h1 := isLittleO_log_rpow_atTop (r := 1) one_pos
    have h2 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using h1.tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
      h2.comp Real.tendsto_log_atTop
    have hpos_ev : ∀ᶠ x : ℝ in atTop, 0 < Real.log (Real.log x) / Real.log x := by
      filter_upwards [Filter.eventually_gt_atTop (Real.exp (Real.exp 1))] with x hx
      have hlog : Real.exp 1 < Real.log x := by
        rw [← Real.log_exp (Real.exp 1)]
        exact Real.log_lt_log (Real.exp_pos _) hx
      have hll : 1 < Real.log (Real.log x) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos _) hlog
      exact div_pos (by linarith) (by linarith [Real.exp_pos 1])
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h3 hpos_ev)
    exact hinv.congr fun x ↦ by simp [Pi.inv_apply, inv_div]
  -- Find `R₁` so `cK * (log r / log log r) ≥ 4`, `log r ≥ max 4 (max C₁ 2 + 2)`, and
  -- `2 * (log r)^C₂ ≤ r^2` and `r ≥ r₁`.
  have hev_all : ∀ᶠ x : ℝ in atTop,
      4 ≤ cK * (Real.log x / Real.log (Real.log x)) ∧
      4 ≤ Real.log x ∧
      cK ≤ Real.log (Real.log x) ∧
      max C₁ 1 * (3 * Real.log x) ^ M_star ≤ (Real.log x) ^ ((M_star : ℝ) + 1) ∧
      2 * (Real.log x) ^ C₂ ≤ x ^ 2 ∧
      (Real.log x) ^ 2 ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, 4 ≤ cK * (Real.log x / Real.log (Real.log x)) := by
      filter_upwards [hlim_ratio.eventually_ge_atTop (4 / cK)] with x hx
      have := mul_le_mul_of_nonneg_left hx hcK.le
      rwa [mul_div_cancel₀ _ (ne_of_gt hcK)] at this
    have h2 : ∀ᶠ x : ℝ in atTop, 4 ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually_ge_atTop 4
    have h2b : ∀ᶠ x : ℝ in atTop, cK ≤ Real.log (Real.log x) :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop cK
    have h3 : ∀ᶠ x : ℝ in atTop,
        max C₁ 1 * (3 * Real.log x) ^ M_star ≤ (Real.log x) ^ ((M_star : ℝ) + 1) := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
        (max 2 (max C₁ 1 * (3 : ℝ) ^ M_star))] with x hx
      have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
      have hconst : max C₁ 1 * (3 : ℝ) ^ M_star ≤ Real.log x := (le_max_right _ _).trans hx
      rw [Real.rpow_add hlog_pos, Real.rpow_natCast, Real.rpow_one, mul_pow]
      calc
        max C₁ 1 * ((3 : ℝ) ^ M_star * (Real.log x) ^ M_star)
          = (max C₁ 1 * (3 : ℝ) ^ M_star) * (Real.log x) ^ M_star := by ring
        _ ≤ Real.log x * (Real.log x) ^ M_star :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = (Real.log x) ^ M_star * Real.log x := mul_comm _ _
    have h4 : ∀ᶠ x : ℝ in atTop, 2 * (Real.log x) ^ C₂ ≤ x ^ 2 := by
      have hlim :=
        (isLittleO_log_rpow_rpow_atTop C₂ (s := 2) (by norm_num)).tendsto_div_nhds_zero
      filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hsq_pos : 0 < x ^ 2 := by positivity
      have h1 : (Real.log x) ^ C₂ / x ^ 2 < 1 / 2 := by simpa [Real.rpow_two] using hx
      have h2 := (div_lt_iff₀ hsq_pos).mp h1
      linarith
    have h5 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 2 ≤ x := by
      have hlim :=
        (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) one_pos).tendsto_div_nhds_zero
      filter_upwards [hlim.eventually (gt_mem_nhds one_pos),
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have h1 : (Real.log x) ^ 2 / x < 1 := by simpa [Real.rpow_two, Real.rpow_one] using hx
      exact ((div_lt_one (by linarith)).mp h1).le
    exact h1.and (h2.and (h2b.and (h3.and (h4.and h5))))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨R, hR⟩ := hev_all
  let r₀ : ℕ := max (max 16 r₁) (Nat.ceil R + 1)
  refine ⟨C₂, r₀, hC₂, le_trans (le_max_left _ _) (le_max_left _ _), fun r hr ↦ ?_⟩
  have hr16 : 16 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hrr₁ : r₁ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hrR : R ≤ (r : ℝ) := by
    have h1 : Nat.ceil R + 1 ≤ r := le_trans (le_max_right _ _) hr
    have h2 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have h3 : (Nat.ceil R : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨hK_big, hlog4, hcK_le_ll, hB_poly, hr_dom, hlog2_le⟩ := hR (r : ℝ) hrR
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlog_pos : 0 < Real.log r := by linarith
  have hll_pos : 0 < Real.log (Real.log r) := Real.log_pos (by linarith)
  -- Define `K`, `B`, `L`, `m`.
  let K : ℕ := Nat.floor (cK * (Real.log r / Real.log (Real.log r)))
  have hK_ge3 : 3 ≤ K := by
    have h1 : (3 : ℝ) ≤ (K : ℝ) := by
      have := Nat.lt_floor_add_one (cK * (Real.log r / Real.log (Real.log r)))
      linarith
    exact_mod_cast h1
  have hK_le : (K : ℝ) ≤ C₀ * (Real.log r / Real.log (Real.log r)) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ cK * (Real.log r / Real.log (Real.log r)))
    have : cK ≤ C₀ := by dsimp [cK]; linarith
    calc (K : ℝ) ≤ cK * (Real.log r / Real.log (Real.log r)) := hfl
      _ ≤ C₀ * (Real.log r / Real.log (Real.log r)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
  have hK_ge_half : (cK / 2) * (Real.log r / Real.log (Real.log r)) ≤ (K : ℝ) := by
    have hfl := Nat.lt_floor_add_one (cK * (Real.log r / Real.log (Real.log r)))
    linarith
  obtain ⟨a₀, a₁, ha₀, ha₁, hsum₀, hsum₁, hmom_raw, hbd₀, hbd₁, hsupp₀, hmod₁⟩ :=
    hmt r K hrr₁ (by omega) hK_le
  let B : ℝ := max 1 (C₁ * ((K + 2 : ℕ) : ℝ) ^ M_star)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_le : B ≤ (Real.log r) ^ ((M_star : ℝ) + 1) := by
    have hK_le_log : (K : ℝ) ≤ Real.log r := by
      have hfl := Nat.floor_le (by positivity : 0 ≤ cK * (Real.log r / Real.log (Real.log r)))
      have hratio : cK / Real.log (Real.log r) ≤ 1 := (div_le_one hll_pos).mpr hcK_le_ll
      calc (K : ℝ) ≤ cK * (Real.log r / Real.log (Real.log r)) := hfl
        _ = (cK / Real.log (Real.log r)) * Real.log r := by ring
        _ ≤ 1 * Real.log r := mul_le_mul_of_nonneg_right hratio hlog_pos.le
        _ = Real.log r := one_mul _
    have hK2 : ((K + 2 : ℕ) : ℝ) ≤ 3 * Real.log r := by push_cast; linarith
    have hpow : C₁ * ((K + 2 : ℕ) : ℝ) ^ M_star ≤ (Real.log r) ^ ((M_star : ℝ) + 1) := by
      calc C₁ * ((K + 2 : ℕ) : ℝ) ^ M_star
          ≤ max C₁ 1 * (3 * Real.log r) ^ M_star :=
            mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hK2 _)
              (by positivity) (by positivity)
        _ ≤ (Real.log r) ^ ((M_star : ℝ) + 1) := hB_poly
    have h1_le : (1 : ℝ) ≤ (Real.log r) ^ ((M_star : ℝ) + 1) :=
      Real.one_le_rpow (by linarith) (by positivity)
    exact max_le h1_le hpow
  let L : ℝ := (Real.log r) ^ A
  have hL_ge : (Real.log r) ^ (2 : ℝ) ≤ L :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hA2
  have hL_ge2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ (Real.log r) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    linarith
  have hL_pos : 0 < L := by linarith
  have hB2L_le : B ^ 2 * L ≤ (Real.log r) ^ C₂ := by
    have hB2 : B ^ 2 ≤ (Real.log r) ^ (2 * ((M_star : ℝ) + 1)) := by
      have h1 := pow_le_pow_left₀ (by linarith) hB_le 2
      rwa [← Real.rpow_natCast ((Real.log r) ^ _), ← Real.rpow_mul hlog_pos.le,
        Nat.cast_ofNat, mul_comm] at h1
    calc
      B ^ 2 * L ≤ (Real.log r) ^ (2 * ((M_star : ℝ) + 1)) * (Real.log r) ^ A :=
        mul_le_mul_of_nonneg_right hB2 hL_pos.le
      _ = (Real.log r) ^ (2 * ((M_star : ℝ) + 1) + A) := (Real.rpow_add hlog_pos _ _).symm
      _ ≤ (Real.log r) ^ C₂ := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        dsimp [C₂]; linarith
  let m : ℕ := Nat.floor ((r : ℝ) ^ 2 / (B ^ 2 * L))
  have hm_ge_real : (r : ℝ) ^ 2 / (Real.log r) ^ C₂ ≤ (m : ℝ) := by
    have hdiv_ge2 : 2 ≤ (r : ℝ) ^ 2 / (B ^ 2 * L) := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * (B ^ 2 * L) ≤ 2 * (Real.log r) ^ C₂ := by linarith
        _ ≤ (r : ℝ) ^ 2 := hr_dom
    have hfl := Nat.lt_floor_add_one ((r : ℝ) ^ 2 / (B ^ 2 * L))
    have hhalf : (r : ℝ) ^ 2 / (2 * (B ^ 2 * L)) ≤ (m : ℝ) := by
      have : (r : ℝ) ^ 2 / (B ^ 2 * L) - 1 ≥ (r : ℝ) ^ 2 / (2 * (B ^ 2 * L)) := by
        have hpos' : 0 < B ^ 2 * L := by positivity
        have : (r : ℝ) ^ 2 / (B ^ 2 * L) - (r : ℝ) ^ 2 / (2 * (B ^ 2 * L)) =
            (r : ℝ) ^ 2 / (2 * (B ^ 2 * L)) := by field_simp [ne_of_gt hpos']; ring
        linarith
      linarith
    have h2B2L : 2 * (B ^ 2 * L) ≤ (Real.log r) ^ C₂ := by
      -- Since `2 * (M_star + 1) + A + 2 = C₂` and `2 ≤ (log r)^2`:
      have hB2 : B ^ 2 ≤ (Real.log r) ^ (2 * ((M_star : ℝ) + 1)) := by
        have h1 := pow_le_pow_left₀ (by linarith) hB_le 2
        rwa [← Real.rpow_natCast ((Real.log r) ^ _), ← Real.rpow_mul hlog_pos.le,
          Nat.cast_ofNat, mul_comm] at h1
      have h2_le : (2 : ℝ) ≤ (Real.log r) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
      calc 2 * (B ^ 2 * L)
          ≤ (Real.log r) ^ (2 : ℝ) * ((Real.log r) ^ (2 * ((M_star : ℝ) + 1)) * (Real.log r) ^ A) :=
            mul_le_mul h2_le (mul_le_mul_of_nonneg_right hB2 hL_pos.le) (by positivity)
              (by positivity)
        _ = (Real.log r) ^ (2 + (2 * ((M_star : ℝ) + 1) + A)) := by
            rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]
        _ = (Real.log r) ^ C₂ := by congr 1; dsimp [C₂]; ring
    exact hhalf.trans' (div_le_div_of_nonneg_left (by positivity) (by positivity) h2B2L)
  have hm_ge1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by
      have h2 : (2 : ℝ) ≤ (r : ℝ) ^ 2 / (Real.log r) ^ C₂ := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    exact_mod_cast h1
  have hm_le : (m : ℝ) ≤ (r : ℝ) ^ 2 / (B ^ 2 * L) := Nat.floor_le (by positivity)
  have hm_le_r2 : (m : ℝ) ≤ (r : ℝ) ^ 2 := by
    have h1 : 1 ≤ B ^ 2 * L := by nlinarith
    calc (m : ℝ) ≤ (r : ℝ) ^ 2 / (B ^ 2 * L) := hm_le
      _ ≤ (r : ℝ) ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) one_pos h1
      _ = (r : ℝ) ^ 2 := div_one _
  have hθ_le : (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2 ≤ L⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ (by positivity : 0 < B ^ 2 * L)).mp hm_le
    calc (m : ℝ) * B ^ 2 = ((m : ℝ) * (B ^ 2 * L)) * L⁻¹ := by field_simp [ne_of_gt hL_pos]
      _ ≤ (r : ℝ) ^ 2 * L⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = L⁻¹ * (r : ℝ) ^ 2 := mul_comm _ _
  have hθ_lt1 : (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2 < 1 := by
    have : L⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left one_pos.le (by positivity) hL_ge2
    linarith
  have hθ_log2 : (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2 ≤ (Real.log r) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hlog_pos.le]
    exact hθ_le.trans (inv_anti₀ (by positivity) hL_ge)
  -- Bound `d_tr ≤ 1 / r` via `cauchy_cancellation_bound`!
  have ha₀_le : ∀ i, a₀ i ≤ B / (r : ℝ) := fun i ↦
    (hbd₀ i).trans (div_le_div_of_nonneg_right (le_max_right _ _) hr_pos.le)
  have ha₁_le : ∀ i, a₁ i ≤ B / (r : ℝ) := fun i ↦
    (hbd₁ i).trans (div_le_div_of_nonneg_right (le_max_right _ _) hr_pos.le)
  have hdt := cauchy_cancellation_bound ha₀ ha₁ hsum₀ hsum₁ hmom_raw ha₀_le ha₁_le hθ_lt1
  have hL_pow : L⁻¹ ^ K ≤ (r : ℝ) ^ (-4 : ℝ) := by
    have hKlog : 4 * Real.log r ≤ (K : ℝ) * Real.log L := by
      have hlogL : Real.log L = A * Real.log (Real.log r) := Real.log_rpow hlog_pos A
      rw [hlogL]
      calc
        4 * Real.log r ≤ (A * cK / 2) * Real.log r :=
            mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
        _ = ((cK / 2) * (Real.log r / Real.log (Real.log r))) * (A * Real.log (Real.log r)) := by
            field_simp [ne_of_gt hll_pos]
        _ ≤ (K : ℝ) * (A * Real.log (Real.log r)) :=
            mul_le_mul_of_nonneg_right hK_ge_half (by positivity)
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hL_pos.le,
      Real.rpow_def_of_pos hL_pos, Real.rpow_def_of_pos hr_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hKlog])
  have hdt_le : traceDistance (sizeBiasedAvgPureState r m a₀) (sizeBiasedAvgPureState r m a₁) ≤
      (r : ℝ)⁻¹ := by
    refine hdt.trans ?_
    rw [show (r : ℝ)⁻¹ = Real.sqrt ((r : ℝ) ^ (-2 : ℝ)) by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_two, Real.sqrt_inv, Real.sqrt_sq hr_pos.le]]
    refine Real.sqrt_le_sqrt ?_
    have hden : 2 ≤ ((K : ℝ) + 1) * (1 - (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) := by
      have h1m : 1 / 2 ≤ 1 - (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2 := by
        have hLinv : L⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_left one_pos.le (by positivity) hL_ge2
        linarith only [hθ_le, hLinv]
      have hK4 : (4 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ K + 1)
      nlinarith only [h1m, hK4]
    have hθpow : ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) ^ K ≤ (r : ℝ) ^ (-4 : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hθ_le K).trans hL_pow
    have hnum_nn : 0 ≤ 2 * (m : ℝ) * ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) ^ K := by positivity
    have hθpow_nn : 0 ≤ ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) ^ K := by positivity
    have hr2_nn : 0 ≤ (r : ℝ) ^ 2 := by positivity
    calc
      2 * (m : ℝ) * ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) ^ K /
          (((K : ℝ) + 1) * (1 - (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2))
        ≤ 2 * (m : ℝ) * ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) ^ K / 2 :=
          div_le_div_of_nonneg_left hnum_nn two_pos hden
      _ = (m : ℝ) * ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) ^ K := by ring
      _ ≤ (r : ℝ) ^ 2 * (r : ℝ) ^ (-4 : ℝ) :=
          mul_le_mul hm_le_r2 hθpow hθpow_nn hr2_nn
      _ = (r : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_add hr_pos]
          norm_num
  exact ⟨m, B, a₀, a₁, hm_ge1, hB1, ha₀, ha₁, hsum₀, hsum₁, ha₀_le, ha₁_le, hsupp₀, hmod₁,
    hm_ge_real, hθ_log2, hdt_le⟩

/-- **Corollary 3.10 (Base indistinguishability, `cor:base-indist`)**:
for any prescribed `α_* > 0`, there exist `C₂ > 0`, `r₀ ≥ 16`, and priors `Π_b^{(m_r)}` with
`m_r ≥ r² / (log r)^{C₂}` whose `m_r`-copy average pure states satisfy
`d_tr(Ψ̄_0^{(m_r)}, Ψ̄_1^{(m_r)}) → 0` as `r → ∞`. -/
theorem base_indistinguishability (α_star : ℝ) (hα : 0 < α_star) :
    ∃ (C₂ : ℝ) (r₀ : ℕ) (m : ℕ → ℕ) (a₀ a₁ : ∀ r, Fin r → ℝ),
      0 < C₂ ∧ 16 ≤ r₀ ∧
      (∀ r, r₀ ≤ r →
        (∀ i, 0 ≤ a₀ r i) ∧ (∀ i, 0 ≤ a₁ r i) ∧
        (∑ i, a₀ r i = 1) ∧ (∑ i, a₁ r i = 1) ∧
        (r : ℝ) ^ 2 / (Real.log r) ^ C₂ ≤ (m r : ℝ)) ∧
      Tendsto (fun r ↦ traceDistance (sizeBiasedAvgPureState r (m r) (a₀ r))
        (sizeBiasedAvgPureState r (m r) (a₁ r))) atTop (𝓝 0) := by
  obtain ⟨C₂, r₀, hC₂, hr₀, hpkg⟩ := base_indistinguishability_package α_star hα
  choose m B a₀ a₁ hspec using fun r (hr : r₀ ≤ r) ↦ hpkg r hr
  let m' : ℕ → ℕ := fun r ↦ if hr : r₀ ≤ r then m r hr else 0
  let a₀' : ∀ r, Fin r → ℝ := fun r ↦ if hr : r₀ ≤ r then a₀ r hr else fun _ ↦ 0
  let a₁' : ∀ r, Fin r → ℝ := fun r ↦ if hr : r₀ ≤ r then a₁ r hr else fun _ ↦ 0
  refine ⟨C₂, r₀, m', a₀', a₁', by linarith, hr₀, ?_, ?_⟩
  · intro r hr
    simp only [m', a₀', a₁', hr, ↓reduceDIte]
    obtain ⟨_, _, ha₀, ha₁, hs₀, hs₁, _, _, _, _, hm_ge, _, _⟩ := hspec r hr
    exact ⟨ha₀, ha₁, hs₀, hs₁, hm_ge⟩
  · refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop r₀] with r hr
    have hm' : m' r = m r hr := by simp [m', hr]
    have ha₀' : a₀' r = a₀ r hr := by simp [a₀', hr]
    have ha₁' : a₁' r = a₁ r hr := by simp [a₁', hr]
    simp only [Function.comp_apply]
    rw [hm', ha₀', ha₁', Real.norm_of_nonneg (traceDistance_nonneg _ _)]
    exact (hspec r hr).2.2.2.2.2.2.2.2.2.2.2.2

end BaseIndistinguishability

end Papers.arxiv_2608_01770
