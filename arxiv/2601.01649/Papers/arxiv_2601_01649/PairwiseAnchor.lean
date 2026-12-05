module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vangapally, Wenhan Wu, Chen Chen,
   Zhishuai Guo, "Communication-Efficient Federated AUC Maximization with Cyclic Client
   Participation", arXiv:2601.01649, https://arxiv.org/abs/2601.01649. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01649.PairwiseDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delayed Active-Passive Anchor Estimators, Unbiasedness, and Slot Variance for OSFP

This module defines the delayed active-passive anchor estimators `osfpAnchorG1`, `osfpAnchorG2`,
`osfpAnchorGrad`, and delayed reference model `osfpRefModel` for Algorithm 3 (OSFP), proves
two-epoch prefix invariance and coordinate disintegration, proves exact unbiasedness
`𝔼[G₀(w)] = ∇ F(w)` for all `1 ≤ M ≤ G₀`, and proves the slot-averaged variance bounds `≤ σ²`.
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF

section PairwiseVarianceHelpers

/-- Two-coordinate disintegration for a homogeneous finite product PMF via repeated
`Function.update`. -/
theorem pmfExp_pi_cond_update_pair {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (i j : ι) (f : (ι → α) → ℝ) :
    pmfExp (Cslib.Probability.PMF.pi p) f =
      pmfExp (Cslib.Probability.PMF.pi p) fun ω =>
        pmfExp (p i) fun x =>
          pmfExp (p j) fun y =>
            f (Function.update (Function.update ω i x) j y) := by
  rw [pmfExp_pi_cond_update p j f]
  exact pmfExp_pi_cond_update p i (fun ω => pmfExp (p j) fun y => f (Function.update ω j y))

/-- Average over a finite set minimizes mean squared distance: `∑ ‖x i - x̄‖² ≤ ∑ ‖x i - c‖²`. -/
theorem sum_norm_sub_avg_sq_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : ι → E) (c : E) :
    let n : ℝ := Fintype.card ι
    let xbar : E := n⁻¹ • ∑ i : ι, x i
    ∑ i : ι, ‖x i - xbar‖ ^ 2 ≤ ∑ i : ι, ‖x i - c‖ ^ 2 := by
  intro n xbar
  have hnpos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum0 : ∑ i : ι, (x i - xbar) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, xbar, smul_smul]
    change ∑ i : ι, x i - (n * n⁻¹) • ∑ i : ι, x i = 0
    rw [mul_inv_cancel₀ hnpos.ne', one_smul, sub_self]
  have hexp : ∀ i : ι,
      ‖x i - c‖ ^ 2 = ‖x i - xbar‖ ^ 2 + 2 * ⟪x i - xbar, xbar - c⟫ + ‖xbar - c‖ ^ 2 := fun i => by
    have hsplit : x i - c = (x i - xbar) + (xbar - c) := by abel
    rw [hsplit, norm_add_sq_real]
  simp_rw [hexp, Finset.sum_add_distrib]
  have hcross : ∑ i : ι, 2 * ⟪x i - xbar, xbar - c⟫ = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, hsum0, inner_zero_left, mul_zero]
  have hnn : 0 ≤ ∑ _i : ι, ‖xbar - c‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Vector mean minimizes expected squared distance under a finite PMF:
`𝔼 ‖X - 𝔼[X]‖² ≤ 𝔼 ‖X - c‖²`. -/
theorem pmfExp_norm_sub_mean_sq_le {Ω E : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : PMF Ω) (X : Ω → E) (c : E) :
    pmfExp p (fun ω => ‖X ω - pmfExpVec p X‖ ^ 2) ≤ pmfExp p (fun ω => ‖X ω - c‖ ^ 2) := by
  set μ := pmfExpVec p X
  have hexp : ∀ ω, ‖X ω - c‖ ^ 2 = ‖X ω - μ‖ ^ 2 + 2 * ⟪X ω - μ, μ - c⟫ + ‖μ - c‖ ^ 2 :=
    fun ω => by
      have hsplit : X ω - c = (X ω - μ) + (μ - c) := by abel
      rw [hsplit, norm_add_sq_real]
  simp_rw [hexp, pmfExp_add, pmfExp_const_mul, pmfExp_const]
  have hcross : pmfExp p (fun ω => ⟪X ω - μ, μ - c⟫) = 0 := by
    rw [← inner_pmfExpVec_left, pmfExpVec_sub, pmfExpVec_const, sub_self, inner_zero_left]
  nlinarith [sq_nonneg ‖μ - c‖]

/-- Jensen's inequality for vector expectations under a finite PMF: `‖𝔼[X]‖² ≤ 𝔼 ‖X‖²`. -/
theorem norm_pmfExpVec_sq_le {Ω E : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : PMF Ω) (X : Ω → E) :
    ‖pmfExpVec p X‖ ^ 2 ≤ pmfExp p (fun ω => ‖X ω‖ ^ 2) := by
  have h := pmfExp_norm_sub_mean_sq_le p X 0
  have h0 : pmfExp p (fun ω => ‖X ω - pmfExpVec p X‖ ^ 2) =
      pmfExp p (fun ω => ‖X ω‖ ^ 2) - ‖pmfExpVec p X‖ ^ 2 := by
    have hexp : ∀ ω, ‖X ω - pmfExpVec p X‖ ^ 2 =
        ‖X ω‖ ^ 2 - 2 * ⟪X ω, pmfExpVec p X⟫ + ‖pmfExpVec p X‖ ^ 2 := fun ω => norm_sub_sq_real _ _
    simp_rw [hexp, pmfExp_add, pmfExp_sub, pmfExp_const_mul, pmfExp_const]
    rw [← inner_pmfExpVec_left, real_inner_self_eq_norm_sq]
    ring
  have hnn : 0 ≤ pmfExp p (fun ω => ‖X ω - pmfExpVec p X‖ ^ 2) :=
    pmfExp_nonneg p fun _ => sq_nonneg _
  linarith

/-- Norm bound for a vector expectation under a finite PMF. -/
theorem norm_pmfExpVec_le_of_bdd {Ω E : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : PMF Ω) (X : Ω → E) {B : ℝ}
    (hB : ∀ ω, ‖X ω‖ ≤ B) : ‖pmfExpVec p X‖ ≤ B := by
  rw [pmfExpVec_eq_sum]
  have hsum1 : ∑ ω : Ω, (p ω).toReal = 1 := by
    simpa only [pmfExp_eq_sum, mul_one] using pmfExp_const p (1 : ℝ)
  calc ‖∑ ω : Ω, (p ω).toReal • X ω‖
      ≤ ∑ ω : Ω, ‖(p ω).toReal • X ω‖ := norm_sum_le _ _
    _ ≤ ∑ ω : Ω, (p ω).toReal * B := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hB ω) ENNReal.toReal_nonneg
    _ = B := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- Factor a sum over `OsfpSlot K M I` into nested sums over `k, j, t`. -/
theorem sum_osfpSlot_eq {E : Type*} [AddCommMonoid E] {K M I : ℕ}
    (f : OsfpSlot K M I → E) :
    ∑ slot : OsfpSlot K M I, f slot =
      ∑ k : Fin K, ∑ j : Fin M, ∑ t : Fin I, f (k, j, t) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _

/-- Cardinality of `OsfpSlot K M I` as a real number equals `K * M * I`. -/
theorem card_osfpSlot_real (K M I : ℕ) :
    (Fintype.card (OsfpSlot K M I) : ℝ) = (K : ℝ) * (M : ℝ) * (I : ℝ) := by
  change (Fintype.card (Fin K × Fin M × Fin I) : ℝ) = (K : ℝ) * (M : ℝ) * (I : ℝ)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]

/-- Real expectation of a uniform random-permutation average equals the grand double average. -/
theorem pmfExp_uniformPerm_avg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a : ι → ι → ℝ) :
    pmfExp (uniformOfFintype (Equiv.Perm ι))
      (fun π => ((Fintype.card ι : ℝ)⁻¹) * ∑ r : ι, a r (π r)) =
      (((Fintype.card ι : ℝ) ^ 2)⁻¹) * ∑ r : ι, ∑ s : ι, a r s := by
  have h := pmfExpVec_uniformPerm_avg (E := ℝ) a
  simpa only [pmfExpVec_eq_sum, pmfExp_eq_sum, smul_eq_mul] using h

/-- Coordinate evaluation for a 3-level independent product PMF (vector version). -/
theorem pmfExpVec_triple_pi_eval {Z E : Type*} [Fintype Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K G₀ I : ℕ} (q : Fin K → Fin G₀ → PMF Z)
    (k : Fin K) (m : Fin G₀) (t : Fin I) (f : Z → E) :
    pmfExpVec (Cslib.Probability.PMF.pi fun k' : Fin K =>
        Cslib.Probability.PMF.pi fun m' : Fin G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => q k' m')
      (fun z => f (z k m t)) = pmfExpVec (q k m) f := by
  have h1 := pmfExpVec_pi_eval (fun k' : Fin K =>
    Cslib.Probability.PMF.pi fun m' : Fin G₀ =>
      Cslib.Probability.PMF.pi fun _ : Fin I => q k' m') k (fun zk => f (zk m t))
  have h2 := pmfExpVec_pi_eval (fun m' : Fin G₀ =>
    Cslib.Probability.PMF.pi fun _ : Fin I => q k m') m (fun zkm => f (zkm t))
  have h3 := pmfExpVec_pi_eval (fun _ : Fin I => q k m) t f
  rw [h1, h2, h3]

/-- Coordinate evaluation for a 3-level independent product PMF (real version). -/
theorem pmfExp_triple_pi_eval {Z : Type*} [Fintype Z] {K G₀ I : ℕ}
    (q : Fin K → Fin G₀ → PMF Z) (k : Fin K) (m : Fin G₀) (t : Fin I) (f : Z → ℝ) :
    pmfExp (Cslib.Probability.PMF.pi fun k' : Fin K =>
        Cslib.Probability.PMF.pi fun m' : Fin G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => q k' m')
      (fun z => f (z k m t)) = pmfExp (q k m) f := by
  have h1 := pmfExp_pi_eval (fun k' : Fin K =>
    Cslib.Probability.PMF.pi fun m' : Fin G₀ =>
      Cslib.Probability.PMF.pi fun _ : Fin I => q k' m') k (fun zk => f (zk m t))
  have h2 := pmfExp_pi_eval (fun m' : Fin G₀ =>
    Cslib.Probability.PMF.pi fun _ : Fin I => q k m') m (fun zkm => f (zkm t))
  have h3 := pmfExp_pi_eval (fun _ : Fin I => q k m) t f
  rw [h1, h2, h3]

/-- Averaging a slot sum over independent without-replacement group subsets `S`. -/
theorem pmfExp_subset_slot_avg {K G₀ M I : ℕ} (hM1 : 1 ≤ M) (hMG : M ≤ G₀)
    (f : Fin K → Fin G₀ → ℝ) :
    pmfExp (Cslib.Probability.PMF.pi fun _ : Fin K => uniformSubsetPMF G₀ M hMG)
      (fun S => ∑ slot : OsfpSlot K M I, f slot.1 (subsetEnum (S slot.1) slot.2.1)) =
      (I : ℝ) * ((M : ℝ) * (G₀ : ℝ)⁻¹) * ∑ k : Fin K, ∑ m : Fin G₀, f k m := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hrew : ∀ S : Fin K → SubsetCard G₀ M,
      ∑ slot : OsfpSlot K M I, f slot.1 (subsetEnum (S slot.1) slot.2.1) =
        (I : ℝ) * (M : ℝ) * ∑ k : Fin K, ((M : ℝ)⁻¹) * ∑ m ∈ (S k).1, f k m := fun S => by
    rw [sum_osfpSlot_eq]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, sum_subsetEnum_eq]
    rw [← mul_assoc]
    congr 1
    field_simp [hMpos.ne']
  simp_rw [hrew, pmfExp_const_mul, pmfExp_sum]
  have hk : ∀ k : Fin K,
      pmfExp (Cslib.Probability.PMF.pi fun _ : Fin K => uniformSubsetPMF G₀ M hMG)
        (fun S => ((M : ℝ)⁻¹) * ∑ m ∈ (S k).1, f k m) =
      ((G₀ : ℝ)⁻¹) * ∑ m : Fin G₀, f k m := fun k => by
    have h1 := pmfExp_pi_eval (fun _ : Fin K => uniformSubsetPMF G₀ M hMG) k
      (fun Sk => ((M : ℝ)⁻¹) * ∑ m ∈ Sk.1, f k m)
    rw [h1]
    have h2 := pmfExpVec_uniformSubset_avg hM1 hMG (f k)
    simpa only [pmfExpVec_eq_sum, pmfExp_eq_sum, smul_eq_mul] using h2
  simp_rw [hk, ← Finset.mul_sum]
  ring

/-- Independent sum of squared norms over active slots `(k, m ∈ S k, t)` for zero-mean summands. -/
theorem pmfExp_triple_indep_sum_sq {Z E : Type*} [Fintype Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K G₀ M I : ℕ} (q : Fin K → Fin G₀ → PMF Z)
    (S : Fin K → SubsetCard G₀ M) (g : Fin K → Fin G₀ → Z → E)
    (hzero : ∀ k m, pmfExpVec (q k m) (g k m) = 0) :
    pmfExp (Cslib.Probability.PMF.pi fun k : Fin K =>
        Cslib.Probability.PMF.pi fun m : Fin G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => q k m)
      (fun z => ‖∑ k : Fin K, ∑ m ∈ (S k).1, ∑ t : Fin I, g k m (z k m t)‖ ^ 2) =
      ∑ k : Fin K, ∑ m ∈ (S k).1, ∑ _t : Fin I,
        pmfExp (q k m) (fun z0 => ‖g k m z0‖ ^ 2) := by
  have hz_k : ∀ k : Fin K,
      pmfExpVec (Cslib.Probability.PMF.pi fun m : Fin G₀ =>
        Cslib.Probability.PMF.pi fun _ : Fin I => q k m)
        (fun zk => ∑ m ∈ (S k).1, ∑ t : Fin I, g k m (zk m t)) = 0 := fun k => by
    simp only [pmfExpVec_sum]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun t _ => ?_
    rw [pmfExpVec_pi_eval (fun m' : Fin G₀ =>
        Cslib.Probability.PMF.pi fun _ : Fin I => q k m') m (fun zkm => g k m (zkm t)),
      pmfExpVec_pi_eval (fun _ : Fin I => q k m) t (g k m), hzero k m]
  rw [pmfExp_pi_norm_sum_sq _ _ hz_k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hind : ∀ zk : Fin G₀ → Fin I → Z,
      ∑ m ∈ (S k).1, ∑ t : Fin I, g k m (zk m t) =
      ∑ m : Fin G₀, if m ∈ (S k).1 then ∑ t : Fin I, g k m (zk m t) else 0 := fun zk => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [hind]
  have hz_m : ∀ m : Fin G₀,
      pmfExpVec (Cslib.Probability.PMF.pi fun _ : Fin I => q k m)
        (fun zkm => if m ∈ (S k).1 then ∑ t : Fin I, g k m (zkm t) else 0) = 0 := fun m => by
    split_ifs
    · simp only [pmfExpVec_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [pmfExpVec_pi_eval (fun _ : Fin I => q k m) t (g k m), hzero k m]
    · exact pmfExpVec_const _ 0
  rw [pmfExp_pi_norm_sum_sq _ _ hz_m]
  have hm_eq : ∀ m : Fin G₀,
      pmfExp (Cslib.Probability.PMF.pi fun _ : Fin I => q k m)
        (fun zkm => ‖if m ∈ (S k).1 then ∑ t : Fin I, g k m (zkm t) else 0‖ ^ 2) =
      if m ∈ (S k).1 then ∑ _t : Fin I, pmfExp (q k m) (fun z0 => ‖g k m z0‖ ^ 2) else 0 :=
    fun m => by
      split_ifs
      · exact pmfExp_pi_norm_sum_sq _ _ (fun _ => hzero k m)
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          pmfExp_const]
  simp_rw [hm_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Group-averaged without-replacement subset sampling variance bound for uniformly `B`-bounded
client vectors. -/
theorem pmfExp_group_subset_var_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K G₀ M : ℕ} (hK : 1 ≤ K) (hM1 : 1 ≤ M) (hMG : M ≤ G₀) {B : ℝ}
    (x : Fin K → Fin G₀ → E) (hx : ∀ k m, ‖x k m‖ ≤ B) :
    pmfExp (Cslib.Probability.PMF.pi fun _ : Fin K => uniformSubsetPMF G₀ M hMG)
      (fun S => ‖((K : ℝ)⁻¹) • ∑ k : Fin K,
        (((M : ℝ)⁻¹) • ∑ m ∈ (S k).1, x k m - ((G₀ : ℝ)⁻¹) • ∑ m : Fin G₀, x k m)‖ ^ 2) ≤
      4 * finPopFactor G₀ M * B ^ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hGpos : (0 : ℝ) < G₀ := Nat.cast_pos.mpr (le_trans hM1 hMG)
  have hrew : ∀ S : Fin K → SubsetCard G₀ M,
      ‖((K : ℝ)⁻¹) • ∑ k : Fin K,
          (((M : ℝ)⁻¹) • ∑ m ∈ (S k).1, x k m - ((G₀ : ℝ)⁻¹) • ∑ m : Fin G₀, x k m)‖ ^ 2 =
        ((K : ℝ)⁻¹) ^ 2 * ‖∑ k : Fin K,
          (((M : ℝ)⁻¹) • ∑ m ∈ (S k).1, x k m - ((G₀ : ℝ)⁻¹) • ∑ m : Fin G₀, x k m)‖ ^ 2 :=
    fun S => by simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le), mul_pow]
  simp_rw [hrew, pmfExp_const_mul]
  have hzero : ∀ k : Fin K,
      pmfExpVec (uniformSubsetPMF G₀ M hMG)
        (fun Sk => ((M : ℝ)⁻¹) • ∑ m ∈ Sk.1, x k m - ((G₀ : ℝ)⁻¹) • ∑ m : Fin G₀, x k m) = 0 :=
    fun k => by rw [pmfExpVec_sub, pmfExpVec_const, pmfExpVec_uniformSubset_avg hM1 hMG, sub_self]
  rw [pmfExp_pi_norm_sum_sq _ _ hzero]
  have hgrp_bdd : ∀ k : Fin K, ‖((G₀ : ℝ)⁻¹) • ∑ m : Fin G₀, x k m‖ ≤ B := fun k => by
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hGpos.le)]
    calc ((G₀ : ℝ)⁻¹) * ‖∑ m : Fin G₀, x k m‖
        ≤ ((G₀ : ℝ)⁻¹) * ∑ _m : Fin G₀, B :=
          mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _)
            (Finset.sum_le_sum fun m _ => hx k m)) (inv_nonneg.mpr hGpos.le)
      _ = B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hGpos.ne']
  have hk_le : ∀ k : Fin K,
      pmfExp (uniformSubsetPMF G₀ M hMG)
        (fun Sk => ‖((M : ℝ)⁻¹) • ∑ m ∈ Sk.1, x k m - ((G₀ : ℝ)⁻¹) • ∑ m : Fin G₀, x k m‖ ^ 2) ≤
      finPopFactor G₀ M * (2 * B) ^ 2 := fun k =>
    pmfExp_uniformSubset_var_le hM1 hMG (x k) fun m => by
      have h1 : ‖x k m - ((G₀ : ℝ)⁻¹) • ∑ m' : Fin G₀, x k m'‖ ≤ 2 * B := by
        calc ‖x k m - ((G₀ : ℝ)⁻¹) • ∑ m' : Fin G₀, x k m'‖
            ≤ ‖x k m‖ + ‖((G₀ : ℝ)⁻¹) • ∑ m' : Fin G₀, x k m'‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hx k m) (hgrp_bdd k)
          _ = 2 * B := by ring
      nlinarith [norm_nonneg (x k m - ((G₀ : ℝ)⁻¹) • ∑ m' : Fin G₀, x k m')]
  calc ((K : ℝ)⁻¹) ^ 2 * ∑ k : Fin K, _
      ≤ ((K : ℝ)⁻¹) ^ 2 * ∑ _k : Fin K, (finPopFactor G₀ M * (2 * B) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk_le k) (sq_nonneg _)
    _ = 4 * finPopFactor G₀ M * B ^ 2 / (K : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKpos.ne']
        ring

end PairwiseVarianceHelpers

section AnchorDefsAndPrefix

variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Fintype Z]

/-- Active-positive / passive-negative epoch-averaged anchor estimator `G_{0,1}(w)` formed from
active positive samples in `ωCurr` paired with passive negative samples in `ωPrev` via `ωCurr.π₁`.
-/
noncomputable def FederatedPairwiseObj.osfpAnchorG1 (P : FederatedPairwiseObj W Z) {I : ℕ}
    (ωPrev ωCurr : OsfpEpochSample P.K P.G₀ P.M I Z) (w : W) : W :=
  (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
    ∑ slot : OsfpSlot P.K P.M I,
      let z1 := ωCurr.z₁ slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2
      let pslot := ωCurr.π₁ slot
      let z2 := ωPrev.z₂ pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2
      P.G1 w z1 w z2

/-- Passive-positive / active-negative epoch-averaged anchor estimator `G_{0,2}(w)` formed from
passive positive samples in `ωPrev` via `ωCurr.π₂` paired with active negative samples in `ωCurr`.
-/
noncomputable def FederatedPairwiseObj.osfpAnchorG2 (P : FederatedPairwiseObj W Z) {I : ℕ}
    (ωPrev ωCurr : OsfpEpochSample P.K P.G₀ P.M I Z) (w : W) : W :=
  (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
    ∑ slot : OsfpSlot P.K P.M I,
      let pslot := ωCurr.π₂ slot
      let z1 := ωPrev.z₁ pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2
      let z2 := ωCurr.z₂ slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2
      P.G2 w z1 w z2

/-- Combined delayed epoch-averaged anchor gradient estimator `G₀(w) = G_{0,1}(w) + G_{0,2}(w)`. -/
noncomputable def FederatedPairwiseObj.osfpAnchorGrad (P : FederatedPairwiseObj W Z) {I : ℕ}
    (ωPrev ωCurr : OsfpEpochSample P.K P.G₀ P.M I Z) (w : W) : W :=
  P.osfpAnchorG1 ωPrev ωCurr w + P.osfpAnchorG2 ωPrev ωCurr w

/-- Delayed reference iterate `w^{e - 1, 0}` (`w₀` when `e = 0`), which depends only on epochs
strictly preceding both `ω e` (passive buffer source) and `ω (e + 1)` (active epoch). -/
noncomputable def FederatedPairwiseObj.osfpRefModel (P : FederatedPairwiseObj W Z)
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (e : Fin E) : W :=
  P.osfpEpochIter η ω w₀ (e.1 - 1)

/-- Defining equation for `osfpAnchorG1`. -/
theorem FederatedPairwiseObj.osfpAnchorG1_eq (P : FederatedPairwiseObj W Z) {I : ℕ}
    (ωPrev ωCurr : OsfpEpochSample P.K P.G₀ P.M I Z) (w : W) :
    P.osfpAnchorG1 ωPrev ωCurr w =
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        ∑ slot : OsfpSlot P.K P.M I,
          let z1 := ωCurr.z₁ slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2
          let pslot := ωCurr.π₁ slot
          let z2 := ωPrev.z₂ pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2
          P.G1 w z1 w z2 := by rfl

/-- Defining equation for `osfpAnchorG2`. -/
theorem FederatedPairwiseObj.osfpAnchorG2_eq (P : FederatedPairwiseObj W Z) {I : ℕ}
    (ωPrev ωCurr : OsfpEpochSample P.K P.G₀ P.M I Z) (w : W) :
    P.osfpAnchorG2 ωPrev ωCurr w =
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        ∑ slot : OsfpSlot P.K P.M I,
          let pslot := ωCurr.π₂ slot
          let z1 := ωPrev.z₁ pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2
          let z2 := ωCurr.z₂ slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2
          P.G2 w z1 w z2 := by rfl

/-- Defining equation for `osfpAnchorGrad`. -/
theorem FederatedPairwiseObj.osfpAnchorGrad_eq (P : FederatedPairwiseObj W Z) {I : ℕ}
    (ωPrev ωCurr : OsfpEpochSample P.K P.G₀ P.M I Z) (w : W) :
    P.osfpAnchorGrad ωPrev ωCurr w =
      P.osfpAnchorG1 ωPrev ωCurr w + P.osfpAnchorG2 ωPrev ωCurr w := by rfl

/-- Defining equation for `osfpRefModel`. -/
theorem FederatedPairwiseObj.osfpRefModel_eq (P : FederatedPairwiseObj W Z)
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (e : Fin E) :
    P.osfpRefModel η ω w₀ e = P.osfpEpochIter η ω w₀ (e.1 - 1) := by rfl

/-- `osfpEpochState` at index `r` is invariant under updating noise coordinate `j` with `r < j`. -/
theorem osfpEpochState_update_of_lt {P : FederatedPairwiseObj W Z}
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (j : Fin (E + 1)) (x : OsfpEpochSample P.K P.G₀ P.M I Z) :
    ∀ r : ℕ, r < j.1 →
      P.osfpEpochState η (Function.update ω j x) w₀ r = P.osfpEpochState η ω w₀ r := by
  intro r
  induction r with
  | zero =>
    intro h0
    rw [P.osfpEpochState_zero, P.osfpEpochState_zero]
    have hne : (0 : Fin (E + 1)) ≠ j := fun h => by
      have hv : (0 : ℕ) = j.1 := congrArg Fin.val h
      omega
    rw [Function.update_of_ne hne]
  | succ q ih =>
    intro hq1
    have hqE : q < E := by omega
    rw [P.osfpEpochState_succ_of_lt η _ w₀ hqE, P.osfpEpochState_succ_of_lt η _ w₀ hqE]
    have hih := ih (Nat.lt_of_succ_lt hq1)
    have hne : (⟨q + 1, Nat.succ_lt_succ hqE⟩ : Fin (E + 1)) ≠ j := fun h => by
      have hv : q + 1 = j.1 := congrArg Fin.val h
      omega
    rw [hih, Function.update_of_ne hne]

/-- `osfpEpochIter` at index `r` is invariant under updating noise coordinate `j` with `r < j`. -/
theorem osfpEpochIter_update_of_lt {P : FederatedPairwiseObj W Z}
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (j : Fin (E + 1)) (x : OsfpEpochSample P.K P.G₀ P.M I Z) {r : ℕ} (hr : r < j.1) :
    P.osfpEpochIter η (Function.update ω j x) w₀ r = P.osfpEpochIter η ω w₀ r := by
  rw [P.osfpEpochIter_eq, P.osfpEpochIter_eq, osfpEpochState_update_of_lt η ω w₀ j x r hr]

/-- `osfpRefModel` at epoch `e` is invariant under updating coordinate `e` (passive buffer draw)
and coordinate `e + 1` (active epoch draw). -/
theorem osfpRefModel_update_pair {P : FederatedPairwiseObj W Z}
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (e : Fin E) (x y : OsfpEpochSample P.K P.G₀ P.M I Z) :
    P.osfpRefModel η
        (Function.update (Function.update ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩ x)
          ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩ y) w₀ e =
      P.osfpRefModel η ω w₀ e := by
  rw [P.osfpRefModel_eq, P.osfpRefModel_eq]
  by_cases he0 : e.1 = 0
  · simp only [he0, Nat.zero_sub, P.osfpEpochIter_eq, P.osfpEpochState_zero]
  · have hlt1 : e.1 - 1 < (⟨e.1 + 1, Nat.succ_lt_succ e.2⟩ : Fin (E + 1)).1 := by
      dsimp only; omega
    have hlt2 : e.1 - 1 < (⟨e.1, Nat.lt_succ_of_lt e.2⟩ : Fin (E + 1)).1 := by
      dsimp only; omega
    rw [osfpEpochIter_update_of_lt η _ w₀ _ y hlt1, osfpEpochIter_update_of_lt η _ w₀ _ x hlt2]

end AnchorDefsAndPrefix

section GenericDelayedActivePassive

variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype Z]

omit [InnerProductSpace ℝ W] in
/-- Generic double-average pairwise variance bound `≤ σ²` over independent active/passive subset
and sample draws. -/
theorem pmfExp_pair_avg_var_le {K G₀ M I : ℕ} (hK : 1 ≤ K) (hM1 : 1 ≤ M) (hMG : M ≤ G₀)
    (hI : 1 ≤ I) {σ : ℝ} (A : Z → Z → W) (pAct pPas : Fin K → Fin G₀ → PMF Z)
    (aAct : Fin K → Fin G₀ → W)
    (hvar : ∀ k₁ m₁, pmfExp (pAct k₁ m₁) (fun z₁ =>
      (((K : ℝ) * (G₀ : ℝ))⁻¹) * ∑ k₂ : Fin K, ∑ m₂ : Fin G₀,
        pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2)) ≤ σ ^ 2) :
    let pS := Cslib.Probability.PMF.pi fun _ : Fin K => uniformSubsetPMF G₀ M hMG
    let pZAct := Cslib.Probability.PMF.pi fun k : Fin K =>
      Cslib.Probability.PMF.pi fun m : Fin G₀ => Cslib.Probability.PMF.pi fun _ : Fin I => pAct k m
    let pZPas := Cslib.Probability.PMF.pi fun k : Fin K =>
      Cslib.Probability.PMF.pi fun m : Fin G₀ => Cslib.Probability.PMF.pi fun _ : Fin I => pPas k m
    let n : ℝ := (K : ℝ) * (M : ℝ) * (I : ℝ)
    pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas =>
      pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
        (n ^ 2)⁻¹ * ∑ r : OsfpSlot K M I, ∑ s : OsfpSlot K M I,
          ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
              (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
            aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)))) ≤ σ ^ 2 := by
  intro pS pZAct pZPas n
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hGpos : (0 : ℝ) < G₀ := Nat.cast_pos.mpr (le_trans hM1 hMG)
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hact : ∀ (SPrev : Fin K → SubsetCard G₀ M) (zPas : Fin K → Fin G₀ → Fin I → Z)
      (SCurr : Fin K → SubsetCard G₀ M),
      pmfExp pZAct (fun zAct =>
        (n ^ 2)⁻¹ * ∑ r : OsfpSlot K M I, ∑ s : OsfpSlot K M I,
          ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
              (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
            aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2) =
      (n ^ 2)⁻¹ * ∑ r : OsfpSlot K M I, ∑ s : OsfpSlot K M I,
        pmfExp (pAct r.1 (subsetEnum (SCurr r.1) r.2.1)) (fun z₁ =>
          ‖A z₁ (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
            aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2) := fun SPrev zPas SCurr => by
    simp only [pmfExp_const_mul, pmfExp_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      pmfExp_triple_pi_eval pAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2
        (fun z₁ => ‖A z₁ (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
          aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)
  simp_rw [hact, pmfExp_const_mul]
  have hSC : ∀ (SPrev : Fin K → SubsetCard G₀ M) (zPas : Fin K → Fin G₀ → Fin I → Z),
      pmfExp pS (fun SCurr => ∑ r : OsfpSlot K M I, ∑ s : OsfpSlot K M I,
        pmfExp (pAct r.1 (subsetEnum (SCurr r.1) r.2.1)) (fun z₁ =>
          ‖A z₁ (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
            aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)) =
      (I : ℝ) * ((M : ℝ) * (G₀ : ℝ)⁻¹) * ∑ k₁ : Fin K, ∑ m₁ : Fin G₀,
        ∑ s : OsfpSlot K M I, pmfExp (pAct k₁ m₁) (fun z₁ =>
          ‖A z₁ (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) - aAct k₁ m₁‖ ^ 2) :=
    fun SPrev zPas => pmfExp_subset_slot_avg (I := I) hM1 hMG (fun k₁ m₁ =>
      ∑ s : OsfpSlot K M I, pmfExp (pAct k₁ m₁) (fun z₁ =>
        ‖A z₁ (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) - aAct k₁ m₁‖ ^ 2))
  simp_rw [hSC, pmfExp_const_mul]
  have hpas_all : ∀ (SPrev : Fin K → SubsetCard G₀ M),
      pmfExp pZPas (fun zPas => ∑ k₁ : Fin K, ∑ m₁ : Fin G₀, ∑ s : OsfpSlot K M I,
        pmfExp (pAct k₁ m₁) (fun z₁ =>
          ‖A z₁ (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) - aAct k₁ m₁‖ ^ 2)) =
      ∑ k₁ : Fin K, ∑ m₁ : Fin G₀, ∑ s : OsfpSlot K M I,
        pmfExp (pAct k₁ m₁) (fun z₁ => pmfExp (pPas s.1 (subsetEnum (SPrev s.1) s.2.1)) (fun z₂ =>
          ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2)) := fun SPrev => by
    simp only [pmfExp_sum]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun m₁ _ =>
      Finset.sum_congr rfl fun s _ => ?_
    have hsw : pmfExp pZPas (fun zPas => pmfExp (pAct k₁ m₁) (fun z₁ =>
          ‖A z₁ (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) - aAct k₁ m₁‖ ^ 2)) =
        pmfExp (pAct k₁ m₁) (fun z₁ => pmfExp pZPas (fun zPas =>
          ‖A z₁ (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) - aAct k₁ m₁‖ ^ 2)) := by
      simp only [pmfExp_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsw]
    refine congrArg (pmfExp (pAct k₁ m₁)) (funext fun z₁ => ?_)
    exact pmfExp_triple_pi_eval pPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2
      (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2)
  simp_rw [hpas_all]
  have hSP : ∀ (k₁ : Fin K) (m₁ : Fin G₀),
      pmfExp pS (fun SPrev => ∑ s : OsfpSlot K M I,
        pmfExp (pAct k₁ m₁) (fun z₁ => pmfExp (pPas s.1 (subsetEnum (SPrev s.1) s.2.1)) (fun z₂ =>
          ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2))) =
      (I : ℝ) * ((M : ℝ) * (G₀ : ℝ)⁻¹) * pmfExp (pAct k₁ m₁) (fun z₁ =>
        ∑ k₂ : Fin K, ∑ m₂ : Fin G₀,
          pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2)) := fun k₁ m₁ => by
    rw [pmfExp_subset_slot_avg (I := I) hM1 hMG (fun k₂ m₂ =>
      pmfExp (pAct k₁ m₁) (fun z₁ => pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2)))]
    simp only [← pmfExp_sum]
  rw [pmfExp_sum]
  have hSP_k : ∀ k₁ : Fin K,
      pmfExp pS (fun SPrev => ∑ m₁ : Fin G₀, ∑ s : OsfpSlot K M I,
        pmfExp (pAct k₁ m₁) (fun z₁ => pmfExp (pPas s.1 (subsetEnum (SPrev s.1) s.2.1)) (fun z₂ =>
          ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2))) =
      ∑ m₁ : Fin G₀, (I : ℝ) * ((M : ℝ) * (G₀ : ℝ)⁻¹) * pmfExp (pAct k₁ m₁) (fun z₁ =>
        ∑ k₂ : Fin K, ∑ m₂ : Fin G₀,
          pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2)) := fun k₁ => by
    rw [pmfExp_sum]
    exact Finset.sum_congr rfl fun m₁ _ => hSP k₁ m₁
  simp_rw [hSP_k, ← Finset.mul_sum]
  have hvar_sum : ∑ k₁ : Fin K, ∑ m₁ : Fin G₀,
        pmfExp (pAct k₁ m₁) (fun z₁ => ∑ k₂ : Fin K, ∑ m₂ : Fin G₀,
          pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2)) ≤
      ((K : ℝ) * (G₀ : ℝ)) ^ 2 * σ ^ 2 := by
    have h1 : ∀ k₁ m₁,
        pmfExp (pAct k₁ m₁) (fun z₁ => ∑ k₂ : Fin K, ∑ m₂ : Fin G₀,
          pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2)) ≤
        ((K : ℝ) * (G₀ : ℝ)) * σ ^ 2 := fun k₁ m₁ => by
      have hv := hvar k₁ m₁
      simp only [pmfExp_const_mul] at hv
      have hkg : (0 : ℝ) < (K : ℝ) * (G₀ : ℝ) := mul_pos hKpos hGpos
      have := mul_le_mul_of_nonneg_left hv hkg.le
      rwa [← mul_assoc, mul_inv_cancel₀ hkg.ne', one_mul] at this
    calc ∑ k₁ : Fin K, ∑ m₁ : Fin G₀, _
        ≤ ∑ _k₁ : Fin K, ∑ _m₁ : Fin G₀, (((K : ℝ) * (G₀ : ℝ)) * σ ^ 2) :=
          Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun m₁ _ => h1 k₁ m₁
      _ = ((K : ℝ) * (G₀ : ℝ)) ^ 2 * σ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hcoef : (n ^ 2)⁻¹ * ((I : ℝ) * ((M : ℝ) * (G₀ : ℝ)⁻¹) *
        ((I : ℝ) * ((M : ℝ) * (G₀ : ℝ)⁻¹))) * (((K : ℝ) * (G₀ : ℝ)) ^ 2 * σ ^ 2) = σ ^ 2 := by
    simp only [n]
    field_simp [hKpos.ne', hMpos.ne', hIpos.ne', hGpos.ne']
  have hfac_eq : (n ^ 2)⁻¹ * ((I : ℝ) * ((M : ℝ) * (G₀ : ℝ)⁻¹) *
        ((I : ℝ) * ((M : ℝ) * (G₀ : ℝ)⁻¹) * ∑ k₁ : Fin K, ∑ m₁ : Fin G₀,
          pmfExp (pAct k₁ m₁) (fun z₁ => ∑ k₂ : Fin K, ∑ m₂ : Fin G₀,
            pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2)))) =
      ((n ^ 2)⁻¹ * ((I : ℝ) * ((M : ℝ) * (G₀ : ℝ)⁻¹) * ((I : ℝ) * ((M : ℝ) * (G₀ : ℝ)⁻¹)))) *
        ∑ k₁ : Fin K, ∑ m₁ : Fin G₀,
          pmfExp (pAct k₁ m₁) (fun z₁ => ∑ k₂ : Fin K, ∑ m₂ : Fin G₀,
            pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2)) := by ring
  rw [hfac_eq, ← hcoef]
  exact mul_le_mul_of_nonneg_left hvar_sum (by positivity)

/-- Generic Hilbert-space unbiasedness for a delayed active-passive random-permutation estimator
over two independent OSFP epoch draws `(ωPrev, ωCurr)`, valid for all `1 ≤ M ≤ G₀`. -/
private theorem osfp_pair_unbiased_gen {P : FederatedPairwiseObj W Z}
    (hK : 1 ≤ P.K) (hM1 : 1 ≤ P.M) (hMG : P.M ≤ P.G₀) {I : ℕ} (hI : 1 ≤ I)
    (A : Z → Z → W)
    (pAct pPas : Fin P.K → Fin P.G₀ → PMF Z)
    (selAct selPas : OsfpEpochSample P.K P.G₀ P.M I Z → Fin P.K → Fin P.G₀ → Fin I → Z)
    (selPerm : OsfpEpochSample P.K P.G₀ P.M I Z → Equiv.Perm (OsfpSlot P.K P.M I))
    (hdist : ∀ (g : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) →
        Equiv.Perm (OsfpSlot P.K P.M I) → ℝ),
      pmfExp (P.osfpEpochDist I hMG) (fun ω => g ω.S (selAct ω) (selPerm ω)) =
        pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG) fun S =>
        pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
          Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
            Cslib.Probability.PMF.pi fun _ : Fin I => pAct k m) fun z =>
        pmfExp (uniformOfFintype (Equiv.Perm (OsfpSlot P.K P.M I))) fun π => g S z π)
    (hdistPas : ∀ (g : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) → ℝ),
      pmfExp (P.osfpEpochDist I hMG) (fun ω => g ω.S (selPas ω)) =
        pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG) fun S =>
        pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
          Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
            Cslib.Probability.PMF.pi fun _ : Fin I => pPas k m) fun z => g S z) :
    pmfExpVec (P.osfpEpochDist I hMG) (fun ωPrev =>
      pmfExpVec (P.osfpEpochDist I hMG) (fun ωCurr =>
        (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
          ∑ slot : OsfpSlot P.K P.M I,
            let zAct := selAct ωCurr slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2
            let pslot := selPerm ωCurr slot
            let zPas := selPas ωPrev pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2
            A zAct zPas)) =
      (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
        pmfExpVec (pAct k₁ m₁) (fun z₁ =>
          (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
            pmfExpVec (pPas k₂ m₂) (fun z₂ => A z₁ z₂)) := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have hGpos : (0 : ℝ) < P.G₀ := Nat.cast_pos.mpr (le_trans hM1 hMG)
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have : Nonempty (OsfpSlot P.K P.M I) := ⟨(⟨0, hK⟩, ⟨0, hM1⟩, ⟨0, hI⟩)⟩
  let pS := Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG
  let pZAct := Cslib.Probability.PMF.pi fun k : Fin P.K =>
    Cslib.Probability.PMF.pi fun m : Fin P.G₀ => Cslib.Probability.PMF.pi fun _ : Fin I => pAct k m
  let pZPas := Cslib.Probability.PMF.pi fun k : Fin P.K =>
    Cslib.Probability.PMF.pi fun m : Fin P.G₀ => Cslib.Probability.PMF.pi fun _ : Fin I => pPas k m
  let pPerm := uniformOfFintype (Equiv.Perm (OsfpSlot P.K P.M I))
  apply ext_inner_right ℝ
  intro u
  rw [inner_pmfExpVec_left]
  simp_rw [inner_pmfExpVec_left]
  -- Evaluate inner real expectation over `ωCurr`, then outer real expectation over `ωPrev`.
  have hcurr : ∀ ωPrev : OsfpEpochSample P.K P.G₀ P.M I Z,
      pmfExp (P.osfpEpochDist I hMG) (fun ωCurr =>
        ⟪(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
          ∑ slot : OsfpSlot P.K P.M I,
            A (selAct ωCurr slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2)
              (selPas ωPrev (selPerm ωCurr slot).1
                (subsetEnum (ωPrev.S (selPerm ωCurr slot).1) (selPerm ωCurr slot).2.1)
                (selPerm ωCurr slot).2.2), u⟫) =
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ∑ pslot : OsfpSlot P.K P.M I,
        (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
          pmfExp (pAct k₁ m₁) (fun z₁ =>
            ⟪A z₁ (selPas ωPrev pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2),
              u⟫) := fun ωPrev => by
    have hf := hdist (fun S z π =>
      ⟪(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        ∑ slot : OsfpSlot P.K P.M I,
          A (z slot.1 (subsetEnum (S slot.1) slot.2.1) slot.2.2)
            (selPas ωPrev (π slot).1
              (subsetEnum (ωPrev.S (π slot).1) (π slot).2.1) (π slot).2.2), u⟫)
    rw [hf]
    have hperm : ∀ (S : Fin P.K → SubsetCard P.G₀ P.M) (z : Fin P.K → Fin P.G₀ → Fin I → Z),
        pmfExp pPerm (fun π =>
          ⟪(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
            ∑ slot : OsfpSlot P.K P.M I,
              A (z slot.1 (subsetEnum (S slot.1) slot.2.1) slot.2.2)
                (selPas ωPrev (π slot).1
                  (subsetEnum (ωPrev.S (π slot).1) (π slot).2.1) (π slot).2.2), u⟫) =
        ((((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) ^ 2)⁻¹) *
          ∑ slot : OsfpSlot P.K P.M I, ∑ pslot : OsfpSlot P.K P.M I,
            ⟪A (z slot.1 (subsetEnum (S slot.1) slot.2.1) slot.2.2)
              (selPas ωPrev pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2), u⟫ :=
      fun S z => by
        simp_rw [real_inner_smul_left, sum_inner]
        simpa only [card_osfpSlot_real] using pmfExp_uniformPerm_avg
          (fun slot pslot : OsfpSlot P.K P.M I =>
            ⟪A (z slot.1 (subsetEnum (S slot.1) slot.2.1) slot.2.2)
              (selPas ωPrev pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2), u⟫)
    change pmfExp pS (fun S => pmfExp pZAct (fun z => pmfExp pPerm (fun π => _))) = _
    simp_rw [hperm, pmfExp_const_mul]
    have hz_all : ∀ (S : Fin P.K → SubsetCard P.G₀ P.M),
        pmfExp pZAct (fun z => ∑ slot : OsfpSlot P.K P.M I, ∑ pslot : OsfpSlot P.K P.M I,
          ⟪A (z slot.1 (subsetEnum (S slot.1) slot.2.1) slot.2.2)
            (selPas ωPrev pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2), u⟫) =
        ∑ slot : OsfpSlot P.K P.M I, ∑ pslot : OsfpSlot P.K P.M I,
          pmfExp (pAct slot.1 (subsetEnum (S slot.1) slot.2.1)) (fun z₁ =>
            ⟪A z₁ (selPas ωPrev pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2), u⟫) :=
      fun S => by
        simp only [pmfExp_sum]
        refine Finset.sum_congr rfl fun slot _ => Finset.sum_congr rfl fun pslot _ =>
          pmfExp_triple_pi_eval pAct slot.1 (subsetEnum (S slot.1) slot.2.1) slot.2.2
            (fun z₁ => ⟪A z₁ (selPas ωPrev pslot.1
              (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2), u⟫)
    simp_rw [hz_all]
    rw [pmfExp_subset_slot_avg (I := I) hM1 hMG (fun k₁ m₁ =>
      ∑ pslot : OsfpSlot P.K P.M I, pmfExp (pAct k₁ m₁) (fun z₁ =>
        ⟪A z₁ (selPas ωPrev pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2), u⟫))]
    have hsw : ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ pslot : OsfpSlot P.K P.M I,
          pmfExp (pAct k₁ m₁) (fun z₁ =>
            ⟪A z₁ (selPas ωPrev pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2), u⟫) =
        ∑ pslot : OsfpSlot P.K P.M I, ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
          pmfExp (pAct k₁ m₁) (fun z₁ =>
            ⟪A z₁ (selPas ωPrev pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2),
              u⟫) := by
      calc ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ pslot : OsfpSlot P.K P.M I, _
          = ∑ k₁ : Fin P.K, ∑ pslot : OsfpSlot P.K P.M I, ∑ m₁ : Fin P.G₀, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ pslot : OsfpSlot P.K P.M I, ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, _ := Finset.sum_comm
    rw [hsw]
    simp_rw [← Finset.mul_sum]
    have hc : (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) ^ 2)⁻¹ * ((I : ℝ) * ((P.M : ℝ) * (P.G₀ : ℝ)⁻¹)) =
        (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) := by
      field_simp [hKpos.ne', hMpos.ne', hIpos.ne', hGpos.ne']
    rw [← mul_assoc, hc, mul_assoc]
  simp_rw [hcurr]
  rw [hdistPas (fun S z => (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ∑ pslot : OsfpSlot P.K P.M I,
    (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
      pmfExp (pAct k₁ m₁) (fun z₁ => ⟪A z₁ (z pslot.1 (subsetEnum (S pslot.1) pslot.2.1) pslot.2.2),
        u⟫))]
  change pmfExp pS (fun S => pmfExp pZPas (fun z => _)) = _
  have hz2_all : ∀ (S : Fin P.K → SubsetCard P.G₀ P.M),
      pmfExp pZPas (fun z => (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) *
        ∑ pslot : OsfpSlot P.K P.M I, (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) *
          ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, pmfExp (pAct k₁ m₁) (fun z₁ =>
            ⟪A z₁ (z pslot.1 (subsetEnum (S pslot.1) pslot.2.1) pslot.2.2), u⟫)) =
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ∑ pslot : OsfpSlot P.K P.M I,
        (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
          pmfExp (pAct k₁ m₁) (fun z₁ => pmfExp (pPas pslot.1 (subsetEnum (S pslot.1) pslot.2.1))
            (fun z₂ => ⟪A z₁ z₂, u⟫)) := fun S => by
    simp only [pmfExp_const_mul, pmfExp_sum]
    congr 1
    refine Finset.sum_congr rfl fun pslot _ => congrArg _ (Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun m₁ _ => ?_)
    have hsw : pmfExp pZPas (fun z => pmfExp (pAct k₁ m₁) (fun z₁ =>
          ⟪A z₁ (z pslot.1 (subsetEnum (S pslot.1) pslot.2.1) pslot.2.2), u⟫)) =
        pmfExp (pAct k₁ m₁) (fun z₁ => pmfExp pZPas (fun z =>
          ⟪A z₁ (z pslot.1 (subsetEnum (S pslot.1) pslot.2.1) pslot.2.2), u⟫)) := by
      simp only [pmfExp_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsw]
    refine congrArg (pmfExp (pAct k₁ m₁)) (funext fun z₁ => ?_)
    exact pmfExp_triple_pi_eval pPas pslot.1 (subsetEnum (S pslot.1) pslot.2.1) pslot.2.2
      (fun z₂ => ⟪A z₁ z₂, u⟫)
  simp_rw [hz2_all, pmfExp_const_mul]
  rw [pmfExp_subset_slot_avg (I := I) hM1 hMG (fun k₂ m₂ =>
    (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
      pmfExp (pAct k₁ m₁) (fun z₁ => pmfExp (pPas k₂ m₂) (fun z₂ => ⟪A z₁ z₂, u⟫)))]
  simp only [real_inner_smul_left, sum_inner, inner_pmfExpVec_left, pmfExp_const_mul, pmfExp_sum,
    ← Finset.mul_sum]
  have hsw2 : ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
        pmfExp (pAct k₁ m₁) (fun z₁ => pmfExp (pPas k₂ m₂) (fun z₂ => ⟪A z₁ z₂, u⟫)) =
      ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
        pmfExp (pAct k₁ m₁) (fun z₁ => pmfExp (pPas k₂ m₂) (fun z₂ => ⟪A z₁ z₂, u⟫)) := by
    calc ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, _
        = ∑ k₂ : Fin P.K, ∑ k₁ : Fin P.K, ∑ m₂ : Fin P.G₀, ∑ m₁ : Fin P.G₀, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k₁ : Fin P.K, ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, ∑ m₁ : Fin P.G₀, _ := Finset.sum_comm
      _ = ∑ k₁ : Fin P.K, ∑ k₂ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ m₂ : Fin P.G₀, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hsw2]
  have hc : (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ((I : ℝ) * ((P.M : ℝ) * (P.G₀ : ℝ)⁻¹)) *
        (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) =
      (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) := by
    field_simp [hKpos.ne', hMpos.ne', hIpos.ne', hGpos.ne']
  rw [← mul_assoc, ← mul_assoc, hc, mul_assoc]

omit [InnerProductSpace ℝ W] in
/-- Generic slot-averaged pairwise variance bound `≤ σ²` over two independent OSFP epochs
`(ωPrev, ωCurr)`, valid for all `1 ≤ M ≤ G₀` and used in OSFP client-drift analysis. -/
private theorem osfp_slot_pair_var_le_gen {P : FederatedPairwiseObj W Z}
    (hK : 1 ≤ P.K) (hM1 : 1 ≤ P.M) (hMG : P.M ≤ P.G₀) {I : ℕ} (hI : 1 ≤ I) {σ : ℝ}
    (A : Z → Z → W)
    (pAct pPas : Fin P.K → Fin P.G₀ → PMF Z)
    (aAct : Fin P.K → Fin P.G₀ → W)
    (selAct selPas : OsfpEpochSample P.K P.G₀ P.M I Z → Fin P.K → Fin P.G₀ → Fin I → Z)
    (selPerm : OsfpEpochSample P.K P.G₀ P.M I Z → Equiv.Perm (OsfpSlot P.K P.M I))
    (hdist : ∀ (g : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) →
        Equiv.Perm (OsfpSlot P.K P.M I) → ℝ),
      pmfExp (P.osfpEpochDist I hMG) (fun ω => g ω.S (selAct ω) (selPerm ω)) =
        pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG) fun S =>
        pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
          Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
            Cslib.Probability.PMF.pi fun _ : Fin I => pAct k m) fun z =>
        pmfExp (uniformOfFintype (Equiv.Perm (OsfpSlot P.K P.M I))) fun π => g S z π)
    (hdistPas : ∀ (g : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) → ℝ),
      pmfExp (P.osfpEpochDist I hMG) (fun ω => g ω.S (selPas ω)) =
        pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG) fun S =>
        pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
          Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
            Cslib.Probability.PMF.pi fun _ : Fin I => pPas k m) fun z => g S z)
    (hvar : ∀ k₁ m₁, pmfExp (pAct k₁ m₁) (fun z₁ =>
      (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
        pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2)) ≤ σ ^ 2) :
    pmfExp (P.osfpEpochDist I hMG) (fun ωPrev =>
      pmfExp (P.osfpEpochDist I hMG) (fun ωCurr =>
        (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ∑ slot : OsfpSlot P.K P.M I,
          let m₁ := subsetEnum (ωCurr.S slot.1) slot.2.1
          let zAct := selAct ωCurr slot.1 m₁ slot.2.2
          let pslot := selPerm ωCurr slot
          let zPas := selPas ωPrev pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2
          ‖A zAct zPas - aAct slot.1 m₁‖ ^ 2)) ≤ σ ^ 2 := by
  have : Nonempty (OsfpSlot P.K P.M I) := ⟨(⟨0, hK⟩, ⟨0, hM1⟩, ⟨0, hI⟩)⟩
  have hinner : ∀ ωPrev : OsfpEpochSample P.K P.G₀ P.M I Z,
      pmfExp (P.osfpEpochDist I hMG) (fun ωCurr =>
        (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ∑ slot : OsfpSlot P.K P.M I,
          ‖A (selAct ωCurr slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2)
              (selPas ωPrev (selPerm ωCurr slot).1
                (subsetEnum (ωPrev.S (selPerm ωCurr slot).1) (selPerm ωCurr slot).2.1)
                (selPerm ωCurr slot).2.2) -
            aAct slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1)‖ ^ 2) =
      pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG)
        (fun SCurr => pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
          Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
            Cslib.Probability.PMF.pi fun _ : Fin I => pAct k m) (fun zAct =>
          ((((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) ^ 2)⁻¹) *
            ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
              ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
                  (selPas ωPrev s.1 (subsetEnum (ωPrev.S s.1) s.2.1) s.2.2) -
                aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)) := fun ωPrev => by
    rw [hdist (fun SCurr zAct π =>
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ∑ slot : OsfpSlot P.K P.M I,
        ‖A (zAct slot.1 (subsetEnum (SCurr slot.1) slot.2.1) slot.2.2)
            (selPas ωPrev (π slot).1 (subsetEnum (ωPrev.S (π slot).1) (π slot).2.1) (π slot).2.2) -
          aAct slot.1 (subsetEnum (SCurr slot.1) slot.2.1)‖ ^ 2)]
    refine congrArg (pmfExp _) (funext fun SCurr => congrArg (pmfExp _) (funext fun zAct => ?_))
    simpa only [card_osfpSlot_real] using pmfExp_uniformPerm_avg
      (fun r s : OsfpSlot P.K P.M I =>
        ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
            (selPas ωPrev s.1 (subsetEnum (ωPrev.S s.1) s.2.1) s.2.2) -
          aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)
  simp_rw [hinner]
  rw [hdistPas (fun SPrev zPas =>
    pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG)
      (fun SCurr => pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
        Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => pAct k m) (fun zAct =>
        ((((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) ^ 2)⁻¹) *
          ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
            ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
                (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
              aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)))]
  exact pmfExp_pair_avg_var_le (I := I) hK hM1 hMG hI A pAct pPas aAct hvar

end GenericDelayedActivePassive


section PublicAnchorStats

variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Fintype Z]

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Marginal factorization of `osfpEpochDist` for active positive samples and `π₁`. -/
theorem pmfExp_osfpEpochDist_G1_act {P : FederatedPairwiseObj W Z} {I : ℕ}
    (hM : P.M ≤ P.G₀)
    (g : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) →
      Equiv.Perm (OsfpSlot P.K P.M I) → ℝ) :
    pmfExp (P.osfpEpochDist I hM) (fun ω => g ω.S ω.z₁ ω.π₁) =
      pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hM) fun S =>
      pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
        Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => P.posDist k m) fun z₁ =>
      pmfExp (uniformOfFintype (Equiv.Perm (OsfpSlot P.K P.M I))) fun π₁ => g S z₁ π₁ := by
  rw [P.pmfExp_osfpEpochDist hM]
  simp only [pmfExp_const]

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Marginal factorization of `osfpEpochDist` for passive negative samples. -/
theorem pmfExp_osfpEpochDist_G1_pas {P : FederatedPairwiseObj W Z} {I : ℕ}
    (hM : P.M ≤ P.G₀)
    (g : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) → ℝ) :
    pmfExp (P.osfpEpochDist I hM) (fun ω => g ω.S ω.z₂) =
      pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hM) fun S =>
      pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
        Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => P.negDist k m) fun z₂ => g S z₂ := by
  rw [P.pmfExp_osfpEpochDist hM]
  simp only [pmfExp_const]

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Marginal factorization of `osfpEpochDist` for active negative samples and `π₂`. -/
theorem pmfExp_osfpEpochDist_G2_act {P : FederatedPairwiseObj W Z} {I : ℕ}
    (hM : P.M ≤ P.G₀)
    (g : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) →
      Equiv.Perm (OsfpSlot P.K P.M I) → ℝ) :
    pmfExp (P.osfpEpochDist I hM) (fun ω => g ω.S ω.z₂ ω.π₂) =
      pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hM) fun S =>
      pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
        Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => P.negDist k m) fun z₂ =>
      pmfExp (uniformOfFintype (Equiv.Perm (OsfpSlot P.K P.M I))) fun π₂ => g S z₂ π₂ := by
  rw [P.pmfExp_osfpEpochDist hM]
  simp only [pmfExp_const]

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Marginal factorization of `osfpEpochDist` for passive positive samples. -/
theorem pmfExp_osfpEpochDist_G2_pas {P : FederatedPairwiseObj W Z} {I : ℕ}
    (hM : P.M ≤ P.G₀)
    (g : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) → ℝ) :
    pmfExp (P.osfpEpochDist I hM) (fun ω => g ω.S ω.z₁) =
      pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hM) fun S =>
      pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
        Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => P.posDist k m) fun z₁ => g S z₁ := by
  rw [P.pmfExp_osfpEpochDist hM]
  simp only [pmfExp_const]

/-- Exact unbiasedness of the delayed `G₁` anchor estimator for all `1 ≤ M ≤ G₀`. -/
theorem osfp_anchorG1_unbiased {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) {I : ℕ} (hI : 1 ≤ I) (w : W) :
    pmfExpVec (P.osfpEpochDist I hA.hMG) (fun ωPrev =>
      pmfExpVec (P.osfpEpochDist I hA.hMG) (fun ωCurr => P.osfpAnchorG1 ωPrev ωCurr w)) =
      P.globalDelta1 w := by
  rw [P.globalDelta1_eq]
  simp_rw [P.osfpAnchorG1_eq, P.delta1_eq]
  exact osfp_pair_unbiased_gen hA.hK hA.hM1 hA.hMG hI (fun z₁ z₂ => P.G1 w z₁ w z₂)
    P.posDist P.negDist OsfpEpochSample.z₁ OsfpEpochSample.z₂ OsfpEpochSample.π₁
    (pmfExp_osfpEpochDist_G1_act hA.hMG) (pmfExp_osfpEpochDist_G1_pas hA.hMG)

/-- Exact unbiasedness of the delayed `G₂` anchor estimator for all `1 ≤ M ≤ G₀`. -/
theorem osfp_anchorG2_unbiased {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) {I : ℕ} (hI : 1 ≤ I) (w : W) :
    pmfExpVec (P.osfpEpochDist I hA.hMG) (fun ωPrev =>
      pmfExpVec (P.osfpEpochDist I hA.hMG) (fun ωCurr => P.osfpAnchorG2 ωPrev ωCurr w)) =
      P.globalDelta2 w := by
  rw [P.globalDelta2_eq]
  simp_rw [P.osfpAnchorG2_eq, P.delta2_eq]
  exact osfp_pair_unbiased_gen hA.hK hA.hM1 hA.hMG hI (fun z₂ z₁ => P.G2 w z₁ w z₂)
    P.negDist P.posDist OsfpEpochSample.z₂ OsfpEpochSample.z₁ OsfpEpochSample.π₂
    (pmfExp_osfpEpochDist_G2_act hA.hMG) (pmfExp_osfpEpochDist_G2_pas hA.hMG)

/-- Exact unbiasedness of the combined delayed anchor gradient estimator `𝔼[G₀(w)] = ∇ F(w)` for
all `1 ≤ M ≤ G₀`. -/
theorem osfp_anchorGrad_unbiased {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) {I : ℕ} (hI : 1 ≤ I) (w : W) :
    pmfExpVec (P.osfpEpochDist I hA.hMG) (fun ωPrev =>
      pmfExpVec (P.osfpEpochDist I hA.hMG) (fun ωCurr => P.osfpAnchorGrad ωPrev ωCurr w)) =
      gradient P.globalObj w := by
  have hgrad := (P.hasGradientAt_globalObj hA.hK hA.hG0 hA.ψ_diff hA.h_diff w).gradient
  rw [hgrad]
  simp_rw [P.osfpAnchorGrad_eq, pmfExpVec_add]
  rw [osfp_anchorG1_unbiased hA hI w, osfp_anchorG2_unbiased hA hI w]

/-- Norm bound `‖G₁(w₁, z₁, w₂, z₂)‖ ≤ C_ψ C_h` from Assumption 2(i)-(ii). -/
theorem norm_G1_le {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D)
    (w₁ w₂ : W) (z₁ z₂ : Z) :
    ‖P.G1 w₁ z₁ w₂ z₂‖ ≤ Cψ * Ch := by
  rw [P.G1_eq, P.G1Score_eq, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hA.ψGrad1_bdd _ _) (hA.hGrad_bdd _ _) (norm_nonneg _) hA.hCψ_nonneg

/-- Norm bound `‖G₂(w₁, z₁, w₂, z₂)‖ ≤ C_ψ C_h` from Assumption 2(i)-(ii). -/
theorem norm_G2_le {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D)
    (w₁ w₂ : W) (z₁ z₂ : Z) :
    ‖P.G2 w₁ z₁ w₂ z₂‖ ≤ Cψ * Ch := by
  rw [P.G2_eq, P.G2Score_eq, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hA.ψGrad2_bdd _ _) (hA.hGrad_bdd _ _) (norm_nonneg _) hA.hCψ_nonneg

/-- Slot-averaged variance bound `≤ σ²` for `G₁` over two independent OSFP epoch draws. -/
theorem osfp_slot_G1_var_le {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) {I : ℕ} (hI : 1 ≤ I) (w : W) :
    pmfExp (P.osfpEpochDist I hA.hMG) (fun ωPrev =>
      pmfExp (P.osfpEpochDist I hA.hMG) (fun ωCurr =>
        (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ∑ slot : OsfpSlot P.K P.M I,
          let m₁ := subsetEnum (ωCurr.S slot.1) slot.2.1
          let z1 := ωCurr.z₁ slot.1 m₁ slot.2.2
          let pslot := ωCurr.π₁ slot
          let z2 := ωPrev.z₂ pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2
          ‖P.G1 w z1 w z2 - P.delta1 slot.1 m₁ w‖ ^ 2)) ≤ σ ^ 2 :=
  osfp_slot_pair_var_le_gen hA.hK hA.hM1 hA.hMG hI (fun z₁ z₂ => P.G1 w z₁ w z₂)
    P.posDist P.negDist (fun k m => P.delta1 k m w)
    OsfpEpochSample.z₁ OsfpEpochSample.z₂ OsfpEpochSample.π₁
    (pmfExp_osfpEpochDist_G1_act hA.hMG) (pmfExp_osfpEpochDist_G1_pas hA.hMG)
    (fun k₁ m₁ => hA.var_G1 k₁ m₁ w)

/-- Slot-averaged variance bound `≤ σ²` for `G₂` over two independent OSFP epoch draws. -/
theorem osfp_slot_G2_var_le {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) {I : ℕ} (hI : 1 ≤ I) (w : W) :
    pmfExp (P.osfpEpochDist I hA.hMG) (fun ωPrev =>
      pmfExp (P.osfpEpochDist I hA.hMG) (fun ωCurr =>
        (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ∑ slot : OsfpSlot P.K P.M I,
          let m₂ := subsetEnum (ωCurr.S slot.1) slot.2.1
          let pslot := ωCurr.π₂ slot
          let z1 := ωPrev.z₁ pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2
          let z2 := ωCurr.z₂ slot.1 m₂ slot.2.2
          ‖P.G2 w z1 w z2 - P.delta2 slot.1 m₂ w‖ ^ 2)) ≤ σ ^ 2 :=
  osfp_slot_pair_var_le_gen hA.hK hA.hM1 hA.hMG hI (fun z₂ z₁ => P.G2 w z₁ w z₂)
    P.negDist P.posDist (fun k m => P.delta2 k m w)
    OsfpEpochSample.z₂ OsfpEpochSample.z₁ OsfpEpochSample.π₂
    (pmfExp_osfpEpochDist_G2_act hA.hMG) (pmfExp_osfpEpochDist_G2_pas hA.hMG)
    (fun k₂ m₂ => hA.var_G2 k₂ m₂ w)

end PublicAnchorStats

end Papers.arxiv_2601_01649
