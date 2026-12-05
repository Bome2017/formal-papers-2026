module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Mukherjee, Sagnik Chatterjee, Alhad
   Sethi, "Perfect Secret Key Generation for a class of Hypergraphical Sources",
   arXiv:2601.10697 (v3), https://arxiv.org/abs/2601.10697. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Coding.SeparableCode.RateBounds
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.FieldTheory.Finiteness
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multiterminal Source Model and Secret Key Capacity Preliminaries

This module formalizes Section II-A of Manuj Mukherjee, Sagnik Chatterjee, and Alhad Sethi,
*"Perfect Secret Key Generation for a Class of Hypergraphical Sources"* (`arXiv:2601.10697v3`).

## Main declarations

* `pmfEntropyBits`, `rvEntropyBits`, `rvMutualInfoBits`: base-2 discrete Shannon entropy and
  mutual information on finite probability mass functions.
* `DMMS`, `dmmsBlockPMF`, `dmmsPartyObs`, `dmmsSubsetObs`: discrete memoryless multiterminal
  source model and party/coalition observations.
* `IsInteractiveTranscript`, `IsInteractiveComm`: universe-polymorphic interactive public
  communication generated round by round from parties' local observations and prior messages,
  with closure combinators `comp_obs`, `comp_equiv`, `pair`, `piFin`, and `of_list`.
* `SKProtocol`, `SKProtocol.recoverabilityProb`, `SKProtocol.jointRecoverabilityProb`,
  `SKProtocol.keyRate`: multiterminal secret key protocols with interactive public communication.
* `IsEpsStrongSKProtocol`, `IsAchievableStrongSKRate`, `strongSKCapacity`: Definition 1
  $(n, \epsilon)$-strong secret key conditions, achievable rates, and strong secret key capacity.
* `dmmsPartitionInfo`, `chanZhengCapacity`, `singletonFinpartition`, `dmmsSingletonInfo`,
  `IsTypeSDMMS`: Chan–Zheng multipartite partition information (Equations (1)–(2)), singleton
  partition $\mathcal{S}$, and Type-$\mathcal{S}$ sources.
* `IsPerfectSKProtocol`, `IsCapacityAchievingPerfectSK`,
  `isPerfectSKProtocol_recoverability_iff_jointProb_eq_one`,
  `not_exists_pos_perfect_sk_two_indep_bits`, `isCapacityAchievingPerfectSK_shared_bit_witness`:
  perfect secret key protocols, joint recoverability equivalence, two-party interactive soundness,
  and shared-bit capacity-achieving witness.

## Source correspondence

* Section II-A, Definition 1 & Equations (1)–(2) (`main.tex`)
  $\leftrightarrow$ `DMMS`, `IsInteractiveComm`, `SKProtocol`, `IsEpsStrongSKProtocol`,
  `IsAchievableStrongSKRate`, `strongSKCapacity`, `dmmsPartitionInfo`, `chanZhengCapacity`,
  `singletonFinpartition`, `IsTypeSDMMS`, `IsPerfectSKProtocol`, `IsCapacityAchievingPerfectSK`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_10697

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

/-! ### 1. Base-2 Discrete Shannon Entropy and Mutual Information on `PMF` -/

section Base2Entropy

universe u v
variable {Ω : Type*} {α : Type u} {β : Type v}

/-- Base-2 discrete Shannon entropy $H(p) = H_e(p) / \ln 2$ (in bits) of `p : PMF α`. -/
def pmfEntropyBits [Fintype α] (p : PMF α) : ℝ := pmfShannonEntropyReal p / Real.log 2
/-- Definitional unfolding of `pmfEntropyBits`. -/
theorem pmfEntropyBits_def [Fintype α] (p : PMF α) :
    pmfEntropyBits p = pmfShannonEntropyReal p / Real.log 2 := by rw [pmfEntropyBits]
/-- Explicit base-2 sum representation $H(p) = -\sum_{x \in \alpha} p(x) \log_2 p(x)$. -/
theorem pmfEntropyBits_eq_sum [Fintype α] (p : PMF α) :
    pmfEntropyBits p = -∑ x : α, (p x).toReal * Real.logb 2 (p x).toReal := by
  rw [pmfEntropyBits_def, pmfShannonEntropyReal_def, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Real.negMulLog, Real.logb]; ring
/-- Base-2 Shannon entropy of a Dirac `PMF` `PMF.pure a` equals `0`. -/
@[simp]
theorem pmfEntropyBits_pure [Fintype α] (a : α) : pmfEntropyBits (PMF.pure a) = 0 := by
  rw [pmfEntropyBits_def, pmfShannonEntropyReal_pure, zero_div]
/-- Base-2 Shannon entropy of a `PMF` on a finite type is nonnegative. -/
theorem pmfEntropyBits_nonneg [Fintype α] (p : PMF α) : 0 ≤ pmfEntropyBits p :=
  div_nonneg (pmfShannonEntropyReal_nonneg p) (Real.log_pos (by norm_num)).le
/-- Base-2 Shannon entropy of a `PMF` on a finite type $\alpha$ is at most $\log_2 |\alpha|$. -/
theorem pmfEntropyBits_le_logb_card [Fintype α] (p : PMF α) :
    pmfEntropyBits p ≤ Real.logb 2 (Fintype.card α) := by
  rw [pmfEntropyBits_def, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p)
    (Real.log_pos (by norm_num)).le
/-- Base-2 Shannon entropy of `PMF.uniformFintype α` equals $\log_2 |\alpha|$. -/
@[simp, grind =]
theorem pmfEntropyBits_uniformOfFintype (α : Type*) [Fintype α] [Nonempty α] :
    pmfEntropyBits (PMF.uniformFintype α) = Real.logb 2 (Fintype.card α) := by
  rw [pmfEntropyBits_def, Real.logb,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype α)).mpr rfl]
/-- Base-2 Shannon entropy attains $\log_2 |\alpha|$ iff `p = PMF.uniformFintype α`. -/
theorem pmfEntropyBits_eq_logb_card_iff [Fintype α] [Nonempty α] (p : PMF α) :
    pmfEntropyBits p = Real.logb 2 (Fintype.card α) ↔ p = PMF.uniformFintype α := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfEntropyBits_def, Real.logb, div_left_inj₀ hlog2, pmfShannonEntropyReal_eq_log_card_iff]
/-- A `PMF` on a finite nonempty type `γ` assigning equal mass to all points is uniform. -/
theorem pmf_eq_uniformOfFintype_of_const {γ : Type*} [Fintype γ] [Nonempty γ] (μ : PMF γ)
    (hconst : ∀ x y : γ, μ x = μ y) : μ = PMF.uniformFintype γ := by
  ext x
  have hsum : ∑ y : γ, μ y = 1 := (tsum_fintype _).symm.trans μ.tsum_coe
  simp_rw [hconst _ x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard_ne : (Fintype.card γ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_top : (Fintype.card γ : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [PMF.uniformFintype_apply]
  calc μ x = (Fintype.card γ : ℝ≥0∞)⁻¹ * ((Fintype.card γ : ℝ≥0∞) * μ x) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne hcard_top, one_mul]
    _ = (Fintype.card γ : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]
/-- Base-2 Shannon entropy is preserved under pushforward along an injective map. -/
theorem pmfEntropyBits_map_of_injective [Fintype α] [Fintype β] (p : PMF α) {f : α → β}
    (hf : Function.Injective f) : pmfEntropyBits (p.map f) = pmfEntropyBits p := by
  rw [pmfEntropyBits_def, pmfEntropyBits_def, pmfShannonEntropyReal_map_of_injective p hf]
/-- Base-2 Shannon entropy is preserved under pushforward along an equivalence. -/
theorem pmfEntropyBits_map_equiv [Fintype α] [Fintype β] (p : PMF α) (e : α ≃ β) :
    pmfEntropyBits (p.map e) = pmfEntropyBits p := pmfEntropyBits_map_of_injective p e.injective
private lemma pmfShannonEntropyReal_pi_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (p : PMF (∀ i : ι, X i)) :
    pmfShannonEntropyReal p ≤ ∑ i : ι, pmfShannonEntropyReal (p.map fun z ↦ z i) := by
  classical
  let m : ∀ i : ι, PMF (X i) := fun i ↦ p.map (fun z ↦ z i)
  let q : PMF (∀ i : ι, X i) := PMF.ofFintype (fun z ↦ ∏ i : ι, m i (z i)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype _).symm.trans (m i).tsum_coe)
  have hsub : p.support ⊆ q.support := by
    intro z hz
    rw [PMF.mem_support_iff] at hz ⊢
    change (∏ i : ι, m i (z i)) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro i _
    have hmi : z i ∈ (m i).support :=
      (PMF.mem_support_map_iff (fun w : ∀ j : ι, X j ↦ w i) p (z i)).mpr ⟨z, hz, rfl⟩
    exact (PMF.mem_support_iff _ _).mp hmi
  have hsum_eq :
      (∑ z : ∀ i : ι, X i, -(p z).toReal * Real.log (q z).toReal) =
        ∑ i : ι, pmfShannonEntropyReal (m i) := by
    have hterm : ∀ z : ∀ i : ι, X i,
        -(p z).toReal * Real.log (q z).toReal =
          ∑ i : ι, -(p z).toReal * Real.log (m i (z i)).toReal := fun z ↦ by
      by_cases hz : p z = 0
      · simp [hz]
      · have hq_real : (q z).toReal = ∏ i : ι, (m i (z i)).toReal := by
          change (∏ i : ι, m i (z i)).toReal = _
          exact ENNReal.toReal_prod Finset.univ (fun i ↦ m i (z i))
        rw [hq_real, Real.log_prod, Finset.mul_sum]
        intro i _
        have hmi : z i ∈ (m i).support :=
          (PMF.mem_support_map_iff (fun w : ∀ j : ι, X j ↦ w i) p (z i)).mpr ⟨z, hz, rfl⟩
        exact (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmi)
          ((m i).apply_ne_top _)).ne'
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pmfShannonEntropyReal_def]
    have hfib :
        (∑ z : ∀ j : ι, X j, -(p z).toReal * Real.log (m i (z i)).toReal) =
          ∑ x : X i, ∑ z ∈ Finset.univ.filter (fun z : ∀ j : ι, X j ↦ z i = x),
            -(p z).toReal * Real.log (m i (z i)).toReal := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp
    rw [hfib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hconst :
        (∑ z ∈ Finset.univ.filter (fun z : ∀ j : ι, X j ↦ z i = x),
            -(p z).toReal * Real.log (m i (z i)).toReal) =
          (∑ z ∈ Finset.univ.filter (fun z : ∀ j : ι, X j ↦ z i = x), -(p z).toReal) *
            Real.log (m i x).toReal := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [(Finset.mem_filter.mp hz).2]
    rw [hconst, Finset.sum_neg_distrib, neg_mul]
    have hm_val : (m i x).toReal =
        ∑ z ∈ Finset.univ.filter (fun z : ∀ j : ι, X j ↦ z i = x), (p z).toReal := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun z _ ↦ by
        split_ifs <;> [exact p.apply_ne_top z; exact ENNReal.zero_ne_top]), Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hzx : z i = x
      · simp [hzx]
      · have hxz : ¬x = z i := fun h ↦ hzx h.symm
        simp [hzx, hxz]
    rw [← hm_val, Real.negMulLog]
    ring
  have hle : ENNReal.ofReal (pmfShannonEntropyReal p) ≤
      ENNReal.ofReal (∑ i : ι, pmfShannonEntropyReal (m i)) := by
    rw [← hsum_eq, ← pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p,
      ← pmfCrossEntropy_fintype hsub]
    exact pmfShannonEntropy_le_pmfCrossEntropy p q
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun i _ ↦ pmfShannonEntropyReal_nonneg (m i))).mp hle

/-- Coordinate-tuple subadditivity of base-2 Shannon entropy. -/
theorem pmfEntropyBits_pi_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : ι, X i)) :
    pmfEntropyBits p ≤ ∑ i : ι, pmfEntropyBits (p.map fun z ↦ z i) := by
  simp only [pmfEntropyBits_def, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_pi_le_sum p)
    (Real.log_pos (by norm_num)).le
/-- Equality in coordinate-tuple base-2 entropy subadditivity iff `p` is a product of marginals. -/
theorem pmfEntropyBits_pi_eq_sum_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : ι, X i)) :
    pmfEntropyBits p = (∑ i : ι, pmfEntropyBits (p.map fun z ↦ z i)) ↔
      ∀ z : ∀ i : ι, X i, p z = ∏ i : ι, p.map (fun w ↦ w i) (z i) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [pmfEntropyBits_def, ← Finset.sum_div, div_left_inj₀ hlog2,
    PaperLib.InformationTheory.pmfShannonEntropyReal_pi_eq_sum_iff]
/-- Base-2 Shannon entropy $H(X) = H(X_\# p)$ (in bits) of $X : \Omega \to \alpha$. -/
def rvEntropyBits [Fintype α] (p : PMF Ω) (X : Ω → α) : ℝ := pmfEntropyBits (p.map X)
/-- Definitional unfolding of `rvEntropyBits`. -/
theorem rvEntropyBits_def [Fintype α] (p : PMF Ω) (X : Ω → α) :
    rvEntropyBits p X = pmfEntropyBits (p.map X) := by rw [rvEntropyBits]
/-- Base-2 Shannon entropy of a constant random variable equals `0`. -/
@[simp]
theorem rvEntropyBits_const [Fintype α] (p : PMF Ω) (c : α) :
    rvEntropyBits p (fun _ ↦ c) = 0 := by
  rw [rvEntropyBits_def]
  change pmfEntropyBits (p.map (Function.const Ω c)) = 0
  rw [PMF.map_const, pmfEntropyBits_pure]
/-- Random-variable base-2 Shannon entropy is nonnegative. -/
theorem rvEntropyBits_nonneg [Fintype α] (p : PMF Ω) (X : Ω → α) : 0 ≤ rvEntropyBits p X :=
  pmfEntropyBits_nonneg (p.map X)
/-- Random-variable base-2 Shannon entropy is at most $\log_2 |\alpha|$. -/
theorem rvEntropyBits_le_logb_card [Fintype α] (p : PMF Ω) (X : Ω → α) :
    rvEntropyBits p X ≤ Real.logb 2 (Fintype.card α) := pmfEntropyBits_le_logb_card (p.map X)
/-- Random-variable base-2 Shannon entropy equals $\log_2 |\alpha|$ iff $X_\# p$ is uniform. -/
theorem rvEntropyBits_eq_logb_card_iff [Fintype α] [Nonempty α] (p : PMF Ω) (X : Ω → α) :
    rvEntropyBits p X = Real.logb 2 (Fintype.card α) ↔ p.map X = PMF.uniformFintype α :=
  pmfEntropyBits_eq_logb_card_iff (p.map X)
/-- Post-composing a random variable with an injective map preserves base-2 Shannon entropy. -/
theorem rvEntropyBits_comp_of_injective [Fintype α] [Fintype β] (p : PMF Ω) (X : Ω → α) {f : α → β}
    (hf : Function.Injective f) : rvEntropyBits p (fun ω ↦ f (X ω)) = rvEntropyBits p X := by
  change pmfEntropyBits (p.map (f ∘ X)) = pmfEntropyBits (p.map X)
  rw [← PMF.map_comp, pmfEntropyBits_map_of_injective (p.map X) hf]
/-- Post-composing a random variable with an equivalence preserves base-2 Shannon entropy. -/
theorem rvEntropyBits_comp_equiv [Fintype α] [Fintype β] (p : PMF Ω) (X : Ω → α) (e : α ≃ β) :
    rvEntropyBits p (fun ω ↦ e (X ω)) = rvEntropyBits p X :=
  rvEntropyBits_comp_of_injective p X e.injective
/-- If `X` is constant on the `p.support`-fibers of `Y`, then `H(X, Y) = H(Y)`. -/
theorem rvEntropyBits_pair_eq_snd_of_fiber_const [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (hconst : ∀ x y, x ∈ p.support → y ∈ p.support → Y x = Y y → X x = X y) :
    rvEntropyBits p (fun ω ↦ (X ω, Y ω)) = rvEntropyBits p Y := by
  have hinj : Set.InjOn Prod.snd (p.map fun ω ↦ (X ω, Y ω)).support := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (hy : y₁ = y₂)
    obtain ⟨ω₁, hω₁, h₁eq⟩ := (PMF.mem_support_map_iff _ p _).mp h₁
    obtain ⟨ω₂, hω₂, h₂eq⟩ := (PMF.mem_support_map_iff _ p _).mp h₂
    have hx₁ : X ω₁ = x₁ := congrArg Prod.fst h₁eq
    have hy₁ : Y ω₁ = y₁ := congrArg Prod.snd h₁eq
    have hx₂ : X ω₂ = x₂ := congrArg Prod.fst h₂eq
    have hy₂ : Y ω₂ = y₂ := congrArg Prod.snd h₂eq
    exact Prod.ext
      (hx₁.symm.trans ((hconst ω₁ ω₂ hω₁ hω₂ (hy₁.trans (hy.trans hy₂.symm))).trans hx₂)) hy
  have hmap : p.map Y = (p.map fun ω ↦ (X ω, Y ω)).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  rw [rvEntropyBits_def, rvEntropyBits_def, hmap, pmfEntropyBits_def, pmfEntropyBits_def,
    (pmfShannonEntropyReal_map_eq_iff _ Prod.snd).mpr hinj]
/-- Base-2 mutual information $I(X; Y) = H(X) + H(Y) - H(X, Y)$ (in bits). -/
def rvMutualInfoBits [Fintype α] [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  rvEntropyBits p X + rvEntropyBits p Y - rvEntropyBits p (fun ω ↦ (X ω, Y ω))
/-- Definitional unfolding of `rvMutualInfoBits`. -/
theorem rvMutualInfoBits_def [Fintype α] [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    rvMutualInfoBits p X Y =
      rvEntropyBits p X + rvEntropyBits p Y - rvEntropyBits p (fun ω ↦ (X ω, Y ω)) := by
  rw [rvMutualInfoBits]
/-- Symmetry of base-2 mutual information: $I(X; Y) = I(Y; X)$. -/
theorem rvMutualInfoBits_comm [Fintype α] [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    rvMutualInfoBits p X Y = rvMutualInfoBits p Y X := by
  rw [rvMutualInfoBits_def, rvMutualInfoBits_def, add_comm (rvEntropyBits p X),
    ← rvEntropyBits_comp_equiv p (fun ω ↦ (X ω, Y ω)) (Equiv.prodComm α β)]; rfl
/-- Post-composing the left argument of `rvMutualInfoBits` with an equivalence preserves it. -/
theorem rvMutualInfoBits_comp_equiv_left {α' : Type*} [Fintype α] [Fintype α'] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (e : α ≃ α') :
    rvMutualInfoBits p (fun ω ↦ e (X ω)) Y = rvMutualInfoBits p X Y := by
  have hprod : rvEntropyBits p (fun ω ↦ (e (X ω), Y ω)) = rvEntropyBits p (fun ω ↦ (X ω, Y ω)) :=
    rvEntropyBits_comp_equiv p (fun ω ↦ (X ω, Y ω)) (e.prodCongr (Equiv.refl β))
  rw [rvMutualInfoBits_def, rvMutualInfoBits_def, rvEntropyBits_comp_equiv, hprod]
/-- Post-composing the right argument of `rvMutualInfoBits` with an equivalence preserves it. -/
theorem rvMutualInfoBits_comp_equiv_right {β' : Type*} [Fintype α] [Fintype β] [Fintype β']
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (e : β ≃ β') :
    rvMutualInfoBits p X (fun ω ↦ e (Y ω)) = rvMutualInfoBits p X Y := by
  rw [rvMutualInfoBits_comm, rvMutualInfoBits_comp_equiv_left, rvMutualInfoBits_comm]
/-- Pointwise factorization of `PMF.uniformFintype` on a finite dependent product type. -/
theorem uniformOfFintype_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (ω : ∀ i : ι, Ω i) :
    PMF.uniformFintype (∀ i : ι, Ω i) ω = ∏ i : ι, PMF.uniformFintype (Ω i) (ω i) := by
  simp only [PMF.uniformFintype_apply, Fintype.card_pi, Nat.cast_prod]
  refine Finset.induction_on (Finset.univ : Finset ι) (by simp) fun a s ha ih ↦ ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), ih]
/-- Coordinate marginal of `PMF.uniformFintype (∀ i : ι, Ω i)` at `i` is uniform on `Ω i`. -/
theorem map_eval_uniformOfFintype_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (i : ι) :
    (PMF.uniformFintype (∀ j : ι, Ω j)).map (fun ω ↦ ω i) = PMF.uniformFintype (Ω i) := by
  classical
  refine pmf_eq_uniformOfFintype_of_const _ fun x y ↦ ?_
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  let swapAt : (∀ j : ι, Ω j) ≃ (∀ j : ι, Ω j) :=
    { toFun := fun ω ↦ Function.update ω i (Equiv.swap x y (ω i))
      invFun := fun ω ↦ Function.update ω i (Equiv.swap x y (ω i))
      left_inv := fun ω ↦ by ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
      right_inv := fun ω ↦ by ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*] }
  conv_rhs => rw [← Equiv.sum_comp swapAt]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hval : swapAt ω i = Equiv.swap x y (ω i) := by simp [swapAt]
  have hiff : y = swapAt ω i ↔ x = ω i := by
    rw [hval]
    exact ⟨fun h ↦ ((Equiv.swap_apply_right x y).symm.trans (congrArg (Equiv.swap x y) h)).trans
      (by simp), fun h ↦ by simp [← h]⟩
  by_cases hx : x = ω i
  · simp only [hx, hiff.mpr hx, ↓reduceIte, PMF.uniformFintype_apply]
  · simp only [hx, mt hiff.mp hx, ↓reduceIte]
/-- Pushforward of `PMF.uniformFintype (∀ i, Ω i)` along componentwise maps factors. -/
theorem map_pi_uniformOfFintype_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω α : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (g : ∀ i : ι, Ω i → α i) (z : ∀ i : ι, α i) :
    (PMF.uniformFintype (∀ i : ι, Ω i)).map (fun ω i ↦ g i (ω i)) z =
      ∏ i : ι, (PMF.uniformFintype (Ω i)).map (g i) (z i) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [uniformOfFintype_pi_apply, PMF.map_apply, tsum_fintype]
  have hpoint : ∀ ω : ∀ i : ι, Ω i,
      (if z = fun i ↦ g i (ω i) then ∏ i : ι, PMF.uniformFintype (Ω i) (ω i) else 0) =
        ∏ i : ι, (if z i = g i (ω i) then PMF.uniformFintype (Ω i) (ω i) else 0) := fun ω ↦ by
    by_cases h : z = fun i ↦ g i (ω i)
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ : ∃ i, z i ≠ g i (ω i) := by
        by_contra h'; push Not at h'; exact h (funext h')
      symm; refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_; simp only [hi₀, ↓reduceIte]
  simp_rw [hpoint]
  exact (Fintype.prod_sum fun i a ↦
    if z i = g i a then (PMF.uniformFintype (Ω i)) a else 0).symm
/-- Joint entropy of componentwise maps on `PMF.uniformFintype (∀ i, Ω i)` is the sum. -/
theorem rvEntropyBits_uniformOfFintype_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω α : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Fintype (α i)]
    (g : ∀ i : ι, Ω i → α i) :
    rvEntropyBits (PMF.uniformFintype (∀ i : ι, Ω i)) (fun ω i ↦ g i (ω i)) =
      ∑ i : ι, rvEntropyBits (PMF.uniformFintype (Ω i)) (g i) := by
  classical
  have hcoord : ∀ i : ι,
      ((PMF.uniformFintype (∀ j : ι, Ω j)).map (fun ω j ↦ g j (ω j))).map (fun z ↦ z i) =
        (PMF.uniformFintype (Ω i)).map (g i) := fun i ↦ by
    rw [PMF.map_comp, ← map_eval_uniformOfFintype_pi (Ω := Ω) i, PMF.map_comp]; rfl
  rw [rvEntropyBits_def]; simp_rw [rvEntropyBits_def, ← hcoord]
  rw [pmfEntropyBits_pi_eq_sum_iff]; intro z; rw [map_pi_uniformOfFintype_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hcoord i]
/-- Mutual information of componentwise pairs on `PMF.uniformFintype (∀ i, Ω i)` is the sum. -/
theorem rvMutualInfoBits_uniformOfFintype_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω α β : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Fintype (α i)]
    [∀ i, Fintype (β i)] (g₁ : ∀ i : ι, Ω i → α i) (g₂ : ∀ i : ι, Ω i → β i) :
    rvMutualInfoBits (PMF.uniformFintype (∀ i : ι, Ω i))
      (fun ω i ↦ g₁ i (ω i)) (fun ω i ↦ g₂ i (ω i)) =
      ∑ i : ι, rvMutualInfoBits (PMF.uniformFintype (Ω i)) (g₁ i) (g₂ i) := by
  rw [rvMutualInfoBits_def, rvEntropyBits_uniformOfFintype_pi g₁,
    rvEntropyBits_uniformOfFintype_pi g₂]
  let e : ((∀ i : ι, α i) × (∀ i : ι, β i)) ≃ (∀ i : ι, α i × β i) :=
    { toFun := fun ab i ↦ (ab.1 i, ab.2 i), invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hjoint : rvEntropyBits (PMF.uniformFintype (∀ i : ι, Ω i))
      (fun ω ↦ (fun i ↦ g₁ i (ω i), fun i ↦ g₂ i (ω i))) =
      ∑ i : ι, rvEntropyBits (PMF.uniformFintype (Ω i)) (fun x ↦ (g₁ i x, g₂ i x)) := by
    rw [← rvEntropyBits_comp_equiv _ _ e]
    exact rvEntropyBits_uniformOfFintype_pi (fun i x ↦ (g₁ i x, g₂ i x))
  rw [hjoint, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; rfl

end Base2Entropy

/-! ### 2. Interactive Public Communication Model -/

section InteractiveCommunication

universe u v w w₁ w₂

/-- Interactive public communication transcript generated round by round relative to party
observations `partyObs : (i : M) → Ω → Obs i`: each round's message depends only on the
sender's local observation and prior transcript. -/
inductive IsInteractiveTranscript {M : Type*} {Ω : Type*} {Obs : M → Type*}
    (partyObs : (i : M) → Ω → Obs i) : ∀ {F₀ : Type w}, (Ω → F₀) → Prop where
  | nil : IsInteractiveTranscript partyObs (fun _ : Ω ↦ (PUnit.unit : PUnit.{w + 1}))
  | round {Fprev Msg : Type w} {commPrev : Ω → Fprev}
      (hprev : IsInteractiveTranscript partyObs commPrev) (sender : M)
      (send : Obs sender → Fprev → Msg) :
      IsInteractiveTranscript partyObs
        (fun ω ↦ (commPrev ω, send (partyObs sender ω) (commPrev ω)))

/-- A public communication map `comm : Ω → F` is *interactive* relative to party observations
`partyObs` if it is equivalent (up to a bijection `F₀ ≃ F` on transcript codomains) to an
`IsInteractiveTranscript`. -/
def IsInteractiveComm {M : Type*} {Ω : Type*} {Obs : M → Type*}
    (partyObs : (i : M) → Ω → Obs i) {F : Type w} (comm : Ω → F) : Prop :=
  ∃ (F₀ : Type w) (comm₀ : Ω → F₀) (e : F₀ ≃ F),
    IsInteractiveTranscript partyObs comm₀ ∧ comm = e ∘ comm₀

/-- Definitional unfolding of `IsInteractiveComm`. -/
theorem isInteractiveComm_def {M : Type*} {Ω : Type*} {Obs : M → Type*}
    (partyObs : (i : M) → Ω → Obs i) {F : Type w} (comm : Ω → F) :
    IsInteractiveComm partyObs comm =
      ∃ (F₀ : Type w) (comm₀ : Ω → F₀) (e : F₀ ≃ F),
        IsInteractiveTranscript partyObs comm₀ ∧ comm = e ∘ comm₀ := by rw [IsInteractiveComm]

/-- Any `IsInteractiveTranscript` defines an `IsInteractiveComm` map. -/
theorem IsInteractiveComm.of_transcript {M : Type*} {Ω : Type*} {Obs : M → Type*}
    {partyObs : (i : M) → Ω → Obs i} {F₀ : Type w} {comm₀ : Ω → F₀}
    (h : IsInteractiveTranscript partyObs comm₀) :
    IsInteractiveComm partyObs comm₀ :=
  ⟨F₀, comm₀, Equiv.refl F₀, h, rfl⟩

/-- The trivial `PUnit` communication map is interactive. -/
theorem IsInteractiveComm.nil {M : Type*} {Ω : Type*} {Obs : M → Type*}
    (partyObs : (i : M) → Ω → Obs i) :
    IsInteractiveComm partyObs (fun _ : Ω ↦ (PUnit.unit : PUnit.{w + 1})) :=
  .of_transcript .nil

/-- Post-composing an interactive communication map with an equivalence preserves interactivity. -/
theorem IsInteractiveComm.comp_equiv {M : Type*} {Ω : Type*} {Obs : M → Type*}
    {partyObs : (i : M) → Ω → Obs i} {F F' : Type w} {comm : Ω → F}
    (h : IsInteractiveComm partyObs comm) (e' : F ≃ F') :
    IsInteractiveComm partyObs (e' ∘ comm) := by
  rcases h with ⟨F₀, comm₀, e, htr, rfl⟩
  exact ⟨F₀, comm₀, e.trans e', htr, rfl⟩

/-- Any communication map into a `Unique` type is interactive. -/
theorem IsInteractiveComm.of_unique {M : Type*} {Ω : Type*} {Obs : M → Type*}
    (partyObs : (i : M) → Ω → Obs i) {F : Type w} [Unique F] (comm : Ω → F) :
    IsInteractiveComm partyObs comm := by
  let e : PUnit.{w + 1} ≃ F :=
    { toFun := fun _ ↦ default
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ (Unique.eq_default x).symm }
  have hnil : IsInteractiveComm partyObs (fun _ : Ω ↦ (PUnit.unit : PUnit.{w + 1})) :=
    IsInteractiveComm.nil partyObs
  have h := hnil.comp_equiv e
  have heq : (e ∘ fun _ : Ω ↦ (PUnit.unit : PUnit.{w + 1})) = comm :=
    funext fun ω ↦ (Unique.eq_default (comm ω)).symm
  rwa [heq] at h

/-- Appending an interactive communication round to an `IsInteractiveComm` map preserves
interactivity. -/
theorem IsInteractiveComm.round {M : Type*} {Ω : Type*} {Obs : M → Type*}
    {partyObs : (i : M) → Ω → Obs i} {Fprev Msg : Type w} {commPrev : Ω → Fprev}
    (hprev : IsInteractiveComm partyObs commPrev) (sender : M)
    (send : Obs sender → Fprev → Msg) :
    IsInteractiveComm partyObs
      (fun ω ↦ (commPrev ω, send (partyObs sender ω) (commPrev ω))) := by
  rcases hprev with ⟨F₀, comm₀, e₀, htr₀, rfl⟩
  let send' : Obs sender → F₀ → Msg := fun o f₀ ↦ send o (e₀ f₀)
  exact (IsInteractiveComm.of_transcript (.round htr₀ sender send')).comp_equiv
    (e₀.prodCongr (Equiv.refl Msg))

/-- A single-party local function `ω ↦ f (partyObs sender ω)` is interactive. -/
theorem IsInteractiveComm.of_party {M : Type*} {Ω : Type*} {Obs : M → Type*}
    (partyObs : (i : M) → Ω → Obs i) (sender : M) {F : Type w} (f : Obs sender → F) :
    IsInteractiveComm partyObs (fun ω ↦ f (partyObs sender ω)) := by
  have hnil : IsInteractiveComm partyObs (fun _ : Ω ↦ (PUnit.unit : PUnit.{w + 1})) :=
    IsInteractiveComm.nil partyObs
  have h := hnil.round sender (fun o _ ↦ f o)
  let e : PUnit.{w + 1} × F ≃ F :=
    { toFun := fun p ↦ p.2
      invFun := fun y ↦ (PUnit.unit, y)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact h.comp_equiv e

/-- When `M` is nonempty, any constant communication map is interactive. -/
theorem IsInteractiveComm.const {M : Type*} [Nonempty M] {Ω : Type*} {Obs : M → Type*}
    (partyObs : (i : M) → Ω → Obs i) {F : Type w} (c : F) :
    IsInteractiveComm partyObs (fun _ : Ω ↦ c) := by
  obtain ⟨i₀⟩ := ‹Nonempty M›
  exact IsInteractiveComm.of_party partyObs i₀ (fun _ ↦ c)

/-- Pullback of an interactive transcript along `φ : Ω₂ → Ω₁` factoring through party
observations `partyObs₁ i (φ ω₂) = ψ i (partyObs₂ i ω₂)`. -/
theorem IsInteractiveTranscript.comp_obs {M : Type*} {Ω₁ Ω₂ : Type*}
    {Obs₁ Obs₂ : M → Type*} {partyObs₁ : (i : M) → Ω₁ → Obs₁ i}
    {partyObs₂ : (i : M) → Ω₂ → Obs₂ i} {φ : Ω₂ → Ω₁} {ψ : ∀ i : M, Obs₂ i → Obs₁ i}
    (hobs : ∀ (i : M) (ω₂ : Ω₂), partyObs₁ i (φ ω₂) = ψ i (partyObs₂ i ω₂))
    {F₀ : Type w} {comm₀ : Ω₁ → F₀} (h : IsInteractiveTranscript partyObs₁ comm₀) :
    IsInteractiveTranscript partyObs₂ (comm₀ ∘ φ) := by
  induction h with
  | nil => exact .nil
  | @round Fprev Msg commPrev _ sender send ih =>
      have heq :
          ((fun ω₁ ↦ (commPrev ω₁, send (partyObs₁ sender ω₁) (commPrev ω₁))) ∘ φ) =
            fun ω₂ ↦
              ((commPrev ∘ φ) ω₂,
                (fun o₂ f ↦ send (ψ sender o₂) f) (partyObs₂ sender ω₂) ((commPrev ∘ φ) ω₂)) := by
        funext ω₂
        simp only [Function.comp_apply, hobs sender ω₂]
      rw [heq]
      exact .round ih sender (fun o₂ f ↦ send (ψ sender o₂) f)

/-- Pullback of an interactive communication map along `φ : Ω₂ → Ω₁` factoring through party
observations `partyObs₁ i (φ ω₂) = ψ i (partyObs₂ i ω₂)`. -/
theorem IsInteractiveComm.comp_obs {M : Type*} {Ω₁ Ω₂ : Type*}
    {Obs₁ Obs₂ : M → Type*} {partyObs₁ : (i : M) → Ω₁ → Obs₁ i}
    {partyObs₂ : (i : M) → Ω₂ → Obs₂ i} {φ : Ω₂ → Ω₁} {ψ : ∀ i : M, Obs₂ i → Obs₁ i}
    (hobs : ∀ (i : M) (ω₂ : Ω₂), partyObs₁ i (φ ω₂) = ψ i (partyObs₂ i ω₂))
    {F : Type w} {comm : Ω₁ → F} (h : IsInteractiveComm partyObs₁ comm) :
    IsInteractiveComm partyObs₂ (comm ∘ φ) := by
  rcases h with ⟨F₀, comm₀, e, htr, rfl⟩
  exact ⟨F₀, comm₀ ∘ φ, e, htr.comp_obs hobs, rfl⟩

/-- Pullback of an interactive communication map along `φ : Ω₂ → Ω₁` preserving party
observations `partyObs₁ i (φ ω₂) = partyObs₂ i ω₂`. -/
theorem IsInteractiveComm.comp_obs_id {M : Type*} {Ω₁ Ω₂ : Type*}
    {Obs : M → Type*} {partyObs₁ : (i : M) → Ω₁ → Obs i}
    {partyObs₂ : (i : M) → Ω₂ → Obs i} {φ : Ω₂ → Ω₁}
    (hobs : ∀ (i : M) (ω₂ : Ω₂), partyObs₁ i (φ ω₂) = partyObs₂ i ω₂)
    {F : Type w} {comm : Ω₁ → F} (h : IsInteractiveComm partyObs₁ comm) :
    IsInteractiveComm partyObs₂ (comm ∘ φ) :=
  h.comp_obs (ψ := fun _ ↦ id) hobs

/-- Any interactive transcript in `Type w` is equivalent to an interactive transcript in
`Type (max w w₁)`. -/
theorem IsInteractiveTranscript.exists_ulift {M : Type*} {Ω : Type*} {Obs : M → Type*}
    {partyObs : (i : M) → Ω → Obs i} {F₀ : Type w} {comm₀ : Ω → F₀}
    (h : IsInteractiveTranscript partyObs comm₀) :
    ∃ (F₀' : Type (max w w₁)) (comm₀' : Ω → F₀') (e : F₀' ≃ F₀),
      IsInteractiveTranscript partyObs comm₀' ∧ comm₀ = e ∘ comm₀' := by
  induction h with
  | nil =>
      let e : PUnit.{max w w₁ + 1} ≃ PUnit.{w + 1} :=
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ ↦ PUnit.unit
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact ⟨PUnit.{max w w₁ + 1}, fun _ ↦ PUnit.unit, e, .nil, rfl⟩
  | @round Fprev Msg commPrev _ sender send ih =>
      rcases ih with ⟨Fprev', commPrev', ePrev, hprev', hcomp⟩
      let send' : Obs sender → Fprev' → ULift.{w₁} Msg := fun o f' ↦ ULift.up (send o (ePrev f'))
      let e : Fprev' × ULift.{w₁} Msg ≃ Fprev × Msg := ePrev.prodCongr Equiv.ulift
      refine ⟨Fprev' × ULift.{w₁} Msg,
        fun ω ↦ (commPrev' ω, send' (partyObs sender ω) (commPrev' ω)),
        e, .round hprev' sender send', ?_⟩
      funext ω
      have hprev_eq : ePrev (commPrev' ω) = commPrev ω := (congrFun hcomp ω).symm
      change (commPrev ω, send (partyObs sender ω) (commPrev ω)) =
        (ePrev (commPrev' ω), send (partyObs sender ω) (ePrev (commPrev' ω)))
      rw [hprev_eq]

/-- Appending two interactive transcripts in `Type w` yields an interactive communication map for
their product. -/
theorem IsInteractiveTranscript.append {M : Type*} {Ω : Type*} {Obs : M → Type*}
    {partyObs : (i : M) → Ω → Obs i} {F₁ F₂ : Type w}
    {comm₁ : Ω → F₁} {comm₂ : Ω → F₂}
    (h₁ : IsInteractiveTranscript partyObs comm₁)
    (h₂ : IsInteractiveTranscript partyObs comm₂) :
    IsInteractiveComm partyObs (fun ω ↦ (comm₁ ω, comm₂ ω)) := by
  induction h₂ with
  | nil =>
      let e : F₁ ≃ F₁ × PUnit.{w + 1} :=
        { toFun := fun x ↦ (x, PUnit.unit)
          invFun := fun p ↦ p.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      exact ⟨F₁, comm₁, e, h₁, rfl⟩
  | @round Fprev Msg commPrev _ sender send ih =>
      rcases ih with ⟨F₀, comm₀, e₀, htr₀, hcomp⟩
      let send' : Obs sender → F₀ → Msg := fun o f₀ ↦ send o (e₀ f₀).2
      have htr : IsInteractiveTranscript partyObs
          (fun ω ↦ (comm₀ ω, send' (partyObs sender ω) (comm₀ ω))) :=
        .round htr₀ sender send'
      let e : F₀ × Msg ≃ F₁ × (Fprev × Msg) :=
        (e₀.prodCongr (Equiv.refl Msg)).trans (Equiv.prodAssoc F₁ Fprev Msg)
      refine ⟨F₀ × Msg, fun ω ↦ (comm₀ ω, send' (partyObs sender ω) (comm₀ ω)), e, htr, ?_⟩
      funext ω
      have hpair : e₀ (comm₀ ω) = (comm₁ ω, commPrev ω) := (congrFun hcomp ω).symm
      change (comm₁ ω, (commPrev ω, send (partyObs sender ω) (commPrev ω))) =
        ((e₀ (comm₀ ω)).1, ((e₀ (comm₀ ω)).2, send (partyObs sender ω) (e₀ (comm₀ ω)).2))
      rw [hpair]

/-- Combining two interactive communication maps gives an interactive communication map for their
pair. -/
theorem IsInteractiveComm.pair {M : Type*} {Ω : Type*} {Obs : M → Type*}
    {partyObs : (i : M) → Ω → Obs i} {F₁ : Type w₁} {F₂ : Type w₂}
    {commA : Ω → F₁} {commB : Ω → F₂}
    (hA : IsInteractiveComm partyObs commA) (hB : IsInteractiveComm partyObs commB) :
    IsInteractiveComm partyObs (fun ω ↦ (commA ω, commB ω)) := by
  rcases hA with ⟨F₀₁, comm₀₁, e₁, htr₁, rfl⟩
  rcases hB with ⟨F₀₂, comm₀₂, e₂, htr₂, rfl⟩
  obtain ⟨F₀₁', comm₀₁', u₁, htr₁', hu₁⟩ :=
    (htr₁.exists_ulift : ∃ (F₀' : Type (max w₁ w₂)) (comm₀' : Ω → F₀') (e : F₀' ≃ F₀₁),
      IsInteractiveTranscript partyObs comm₀' ∧ comm₀₁ = e ∘ comm₀')
  obtain ⟨F₀₂', comm₀₂', u₂, htr₂', hu₂⟩ :=
    (htr₂.exists_ulift : ∃ (F₀' : Type (max w₁ w₂)) (comm₀' : Ω → F₀') (e : F₀' ≃ F₀₂),
      IsInteractiveTranscript partyObs comm₀' ∧ comm₀₂ = e ∘ comm₀')
  have happ := htr₁'.append htr₂'
  have hcomp := happ.comp_equiv ((u₁.trans e₁).prodCongr (u₂.trans e₂))
  have heq : (((u₁.trans e₁).prodCongr (u₂.trans e₂)) ∘
      (fun ω ↦ (comm₀₁' ω, comm₀₂' ω))) =
      fun ω ↦ ((e₁ ∘ comm₀₁) ω, (e₂ ∘ comm₀₂) ω) := by
    funext ω
    simp [hu₁, hu₂]
  rwa [heq] at hcomp

/-- Combining a finite `Fin s`-indexed family of interactive communication maps yields an
interactive communication map for the dependent tuple. -/
theorem IsInteractiveComm.piFin {M : Type*} {Ω : Type*} {Obs : M → Type*}
    {partyObs : (i : M) → Ω → Obs i} :
    ∀ {s : ℕ} {F : Fin s → Type w} {comm : ∀ l : Fin s, Ω → F l},
      (∀ l : Fin s, IsInteractiveComm partyObs (comm l)) →
      IsInteractiveComm partyObs (fun ω l ↦ comm l ω)
  | 0, F, comm, _ => by
      let e : PUnit.{w + 1} ≃ (∀ l : Fin 0, F l) :=
        { toFun := fun _ l ↦ Fin.elim0 l
          invFun := fun _ ↦ PUnit.unit
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ funext fun l ↦ Fin.elim0 l }
      have hnil : IsInteractiveComm partyObs (fun _ : Ω ↦ (PUnit.unit : PUnit.{w + 1})) :=
        IsInteractiveComm.nil partyObs
      have h := hnil.comp_equiv e
      have heq : (e ∘ fun _ : Ω ↦ (PUnit.unit : PUnit.{w + 1})) = fun ω l ↦ comm l ω :=
        funext fun _ ↦ funext fun l ↦ Fin.elim0 l
      rwa [heq] at h
  | s + 1, F, comm, h => by
      have hinit : IsInteractiveComm partyObs (fun ω (l : Fin s) ↦ comm l.castSucc ω) :=
        IsInteractiveComm.piFin (F := fun l ↦ F l.castSucc) (comm := fun l ↦ comm l.castSucc)
          fun l ↦ h l.castSucc
      have hpair := hinit.pair (h (Fin.last s))
      let e : ((∀ l : Fin s, F l.castSucc) × F (Fin.last s)) ≃ (∀ l : Fin (s + 1), F l) :=
        { toFun := fun p l ↦ Fin.lastCases p.2 p.1 l
          invFun := fun f ↦ (fun l : Fin s ↦ f l.castSucc, f (Fin.last s))
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun l ↦ by simp) (by simp)
          right_inv := fun f ↦ by
            ext l
            refine Fin.lastCases ?_ ?_ l <;> simp }
      have hcomp := hpair.comp_equiv e
      have heq : (e ∘ fun ω ↦ (fun l : Fin s ↦ comm l.castSucc ω, comm (Fin.last s) ω)) =
          fun ω l ↦ comm l ω := by
        funext ω l
        refine Fin.lastCases ?_ ?_ l <;> simp [e]
      rwa [heq] at hcomp

private def listProdType {M : Type u} (G : M → Type v) : List M → Type (max u v)
  | [] => PUnit.{max u v + 1}
  | i :: l => ULift.{u} (G i) × listProdType G l

private def listProdMap {M : Type u} {Ω : Type*} {Obs : M → Type*}
    (partyObs : (i : M) → Ω → Obs i) {G : M → Type v} (f : ∀ i : M, Obs i → G i) :
    (l : List M) → Ω → listProdType G l
  | [], _ => PUnit.unit
  | i :: l, ω => (ULift.up (f i (partyObs i ω)), listProdMap partyObs f l ω)

private lemma isInteractiveComm_listProdMap {M : Type u} {Ω : Type*} {Obs : M → Type*}
    (partyObs : (i : M) → Ω → Obs i) {G : M → Type v} (f : ∀ i : M, Obs i → G i) :
    ∀ l : List M, IsInteractiveComm partyObs (listProdMap partyObs f l)
  | [] =>
      (IsInteractiveComm.nil partyObs :
        IsInteractiveComm partyObs (fun _ : Ω ↦ (PUnit.unit : PUnit.{max u v + 1})))
  | i :: l =>
      (IsInteractiveComm.of_party partyObs i (fun o ↦ ULift.up.{u} (f i o))).pair
        (isInteractiveComm_listProdMap partyObs f l)

private def listProdEquiv {M : Type u} [DecidableEq M] (G : M → Type v) :
    ∀ (l : List M), l.Nodup → listProdType G l ≃ (∀ i : M, i ∈ l → G i)
  | [], _ =>
      { toFun := fun _ _ hi ↦ False.elim (List.not_mem_nil hi)
        invFun := fun _ ↦ PUnit.unit
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ funext fun _ ↦ funext fun hi ↦ False.elim (List.not_mem_nil hi) }
  | a :: l, hnd =>
      let ih := listProdEquiv G l (List.nodup_cons.mp hnd).2
      { toFun := fun p i hi ↦
          if h : i = a then h ▸ p.1.down
          else ih.toFun p.2 i ((List.mem_cons.mp hi).resolve_left h)
        invFun := fun g ↦
          (ULift.up (g a List.mem_cons_self),
            ih.invFun fun i hi ↦ g i (List.mem_cons_of_mem a hi))
        left_inv := fun p ↦ by
          rcases p with ⟨⟨x⟩, q⟩
          refine Prod.ext (by simp) ?_
          change ih.invFun (fun i hi ↦
              if h : i = a then h ▸ x
              else ih.toFun q i ((List.mem_cons.mp (List.mem_cons_of_mem a hi)).resolve_left h)) =
            q
          have hsub : (fun i (hi : i ∈ l) ↦
              if h : i = a then h ▸ x
              else ih.toFun q i ((List.mem_cons.mp (List.mem_cons_of_mem a hi)).resolve_left h)) =
              ih.toFun q := by
            funext i hi
            have hne : i ≠ a := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hi)
            simp [hne]
          rw [hsub]
          exact ih.left_inv q
        right_inv := fun g ↦ by
          funext i hi
          change (if h : i = a then h ▸ g a List.mem_cons_self
            else ih.toFun (ih.invFun fun j hj ↦ g j (List.mem_cons_of_mem a hj)) i
              ((List.mem_cons.mp hi).resolve_left h)) = g i hi
          split_ifs with h
          · subst h; rfl
          · exact congrFun (congrFun (ih.right_inv fun j hj ↦
              g j (List.mem_cons_of_mem a hj)) i) ((List.mem_cons.mp hi).resolve_left h) }

private lemma listProdEquiv_listProdMap {M : Type u} [DecidableEq M] {Ω : Type*}
    {Obs : M → Type*} (partyObs : (i : M) → Ω → Obs i) {G : M → Type v}
    (f : ∀ i : M, Obs i → G i) :
    ∀ (l : List M) (hnd : l.Nodup) (ω : Ω) (i : M) (hi : i ∈ l),
      listProdEquiv G l hnd (listProdMap partyObs f l ω) i hi = f i (partyObs i ω)
  | [], _, _, _, hi => False.elim (List.not_mem_nil hi)
  | a :: l, hnd, ω, i, hi => by
      change (if h : i = a then h ▸ f a (partyObs a ω)
        else listProdEquiv G l (List.nodup_cons.mp hnd).2 (listProdMap partyObs f l ω) i
          ((List.mem_cons.mp hi).resolve_left h)) = f i (partyObs i ω)
      split_ifs with h
      · subst h; rfl
      · exact listProdEquiv_listProdMap partyObs f l (List.nodup_cons.mp hnd).2 ω i
          ((List.mem_cons.mp hi).resolve_left h)

/-- Combining simultaneous single-round local messages from all parties in a finite party set `M`
yields an interactive communication map for the dependent product `(i : M) → G i`. -/
theorem IsInteractiveComm.of_list {M : Type u} [Finite M] {Ω : Type*}
    {Obs : M → Type*} (partyObs : (i : M) → Ω → Obs i) {G : M → Type v}
    (f : ∀ i : M, Obs i → G i) :
    IsInteractiveComm partyObs (fun ω (i : M) ↦ f i (partyObs i ω)) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let l : List M := (Finset.univ : Finset M).toList
  have hnd : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ i : M, i ∈ l := fun i ↦ Finset.mem_toList.mpr (Finset.mem_univ i)
  let e_mem : (∀ i : M, i ∈ l → G i) ≃ (∀ i : M, G i) :=
    { toFun := fun g i ↦ g i (hmem i)
      invFun := fun g i _ ↦ g i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : listProdType G l ≃ (∀ i : M, G i) := (listProdEquiv G l hnd).trans e_mem
  have hcomp := (isInteractiveComm_listProdMap partyObs f l).comp_equiv e
  have heq : (e ∘ listProdMap partyObs f l) = fun ω i ↦ f i (partyObs i ω) := by
    funext ω i
    exact listProdEquiv_listProdMap partyObs f l hnd ω i (hmem i)
  rwa [heq] at hcomp

end InteractiveCommunication

/-! ### 3. Section II-A: Multiterminal Source Model, Secret Key Capacity, and Perfect Secret Keys -/

section MultiterminalModel

variable {M : Type*} {α : M → Type*}

/-- A Discrete Memoryless Multiterminal Source (`DMMS M α`, Section II-A). -/
abbrev DMMS (M : Type*) (α : M → Type*) : Type _ := PMF (∀ i : M, α i)
/-- The blocklength-$n$ i.i.d. product distribution $P_{X_{\mathcal{M}}^n}$ of a DMMS `p`. -/
def dmmsBlockPMF [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) (n : ℕ) : PMF (Fin n → ∀ i : M, α i) :=
  PMF.ofFintype (fun x ↦ ∏ t : Fin n, p (x t)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun t _ ↦ (tsum_fintype _).symm.trans p.tsum_coe)
/-- Definitional unfolding of `dmmsBlockPMF`. -/
theorem dmmsBlockPMF_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) (n : ℕ) :
    dmmsBlockPMF p n = PMF.ofFintype (fun x ↦ ∏ t : Fin n, p (x t)) (by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun t _ ↦ (tsum_fintype _).symm.trans p.tsum_coe) := by
  rw [dmmsBlockPMF]
/-- Pointwise evaluation of `dmmsBlockPMF p n` at a block trajectory `x`. -/
@[simp, grind =]
theorem dmmsBlockPMF_apply [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) (n : ℕ) (x : Fin n → ∀ i : M, α i) :
    dmmsBlockPMF p n x = ∏ t : Fin n, p (x t) := by
  rw [dmmsBlockPMF]; rfl
/-- Party $i$'s length-$n$ local observation vector $X_i^n = (X_{i,t} : t \in \mathrm{Fin}\,n)$. -/
@[expose] def dmmsPartyObs {n : ℕ} (i : M) (x : Fin n → ∀ j : M, α j) : Fin n → α i :=
  fun t ↦ x t i
/-- Definitional unfolding of `dmmsPartyObs`. -/
theorem dmmsPartyObs_def {n : ℕ} (i : M) (x : Fin n → ∀ j : M, α j) :
    dmmsPartyObs i x = fun t ↦ x t i := rfl
/-- Pointwise evaluation of `dmmsPartyObs`. -/
@[simp, grind =]
theorem dmmsPartyObs_apply {n : ℕ} (i : M) (x : Fin n → ∀ j : M, α j) (t : Fin n) :
    dmmsPartyObs i x t = x t i := rfl
/-- Single-letter observation $X_A = (X_i : i \in A)$ of a coalition $A \subseteq M$. -/
@[expose] def dmmsSubsetObs (A : Finset M) (x : ∀ j : M, α j) : ∀ j : A, α j :=
  fun j : A ↦ x j.1
/-- Definitional unfolding of `dmmsSubsetObs`. -/
theorem dmmsSubsetObs_def (A : Finset M) (x : ∀ j : M, α j) :
    dmmsSubsetObs A x = fun j : A ↦ x j.1 := rfl
/-- Pointwise evaluation of `dmmsSubsetObs`. -/
@[simp, grind =]
theorem dmmsSubsetObs_apply (A : Finset M) (x : ∀ j : M, α j) (j : A) :
    dmmsSubsetObs A x j = x j.1 := rfl
/-- Interactive secret key protocol at blocklength $n$ on a DMMS `p` (Section II-A). -/
structure SKProtocol {M : Type*} {α : M → Type*} (_p : PMF (∀ i : M, α i)) (n : ℕ)
    (F K_type : Type*) where
  /-- Public communication transcript $F$ as a function of the joint block observation $X_M^n$. -/
  comm : (Fin n → ∀ i : M, α i) → F
  /-- Party $i$'s local key map $\varphi_i : \mathcal{X}_i^n \times \mathcal{F} \to \mathcal{K}$. -/
  localKey : (i : M) → (Fin n → α i) → F → K_type
  /-- Target secret key random variable $K$ taking values in $\mathcal{K}$. -/
  secretKey : (Fin n → ∀ i : M, α i) → K_type
  /-- Interactivity constraint: `comm` is generated round by round from party observations. -/
  interactive : IsInteractiveComm (dmmsPartyObs (M := M) (α := α) (n := n)) comm
/-- Probability $\Pr(K_i = K)$ that party $i$'s local key agrees with $K$. -/
def SKProtocol.recoverabilityProb [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [DecidableEq K_type]
    (prot : SKProtocol p n F K_type) (i : M) : ℝ :=
  ∑ x ∈ Finset.univ.filter
      (fun x ↦ prot.localKey i (dmmsPartyObs i x) (prot.comm x) = prot.secretKey x),
    (dmmsBlockPMF p n x).toReal
/-- Definitional unfolding of `SKProtocol.recoverabilityProb`. -/
theorem SKProtocol.recoverabilityProb_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [DecidableEq K_type]
    (prot : SKProtocol p n F K_type) (i : M) :
    prot.recoverabilityProb i =
      ∑ x ∈ Finset.univ.filter
          (fun x ↦ prot.localKey i (dmmsPartyObs i x) (prot.comm x) = prot.secretKey x),
        (dmmsBlockPMF p n x).toReal := by rw [SKProtocol.recoverabilityProb]
/-- `prot.recoverabilityProb i` equals the pushforward mass of `true` under `decide (K_i = K)`. -/
theorem SKProtocol.recoverabilityProb_eq_map_true [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [DecidableEq K_type]
    (prot : SKProtocol p n F K_type) (i : M) :
    prot.recoverabilityProb i =
      (((dmmsBlockPMF p n).map fun x ↦
        decide (prot.localKey i (dmmsPartyObs i x) (prot.comm x) =
          prot.secretKey x)) true).toReal := by
  rw [SKProtocol.recoverabilityProb_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      split_ifs <;> [exact (dmmsBlockPMF p n).apply_ne_top x; exact ENNReal.zero_ne_top],
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : prot.localKey i (dmmsPartyObs i x) (prot.comm x) = prot.secretKey x <;> simp [h]
/-- Joint probability $\Pr(K_1 = \dots = K_m = K)$ that all parties recover `K`. -/
def SKProtocol.jointRecoverabilityProb [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [DecidableEq K_type]
    (prot : SKProtocol p n F K_type) : ℝ :=
  ∑ x ∈ Finset.univ.filter
      (fun x ↦ ∀ i : M, prot.localKey i (dmmsPartyObs i x) (prot.comm x) = prot.secretKey x),
    (dmmsBlockPMF p n x).toReal
/-- Definitional unfolding of `SKProtocol.jointRecoverabilityProb`. -/
theorem SKProtocol.jointRecoverabilityProb_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [DecidableEq K_type]
    (prot : SKProtocol p n F K_type) :
    prot.jointRecoverabilityProb =
      ∑ x ∈ Finset.univ.filter
          (fun x ↦ ∀ i : M, prot.localKey i (dmmsPartyObs i x) (prot.comm x) = prot.secretKey x),
        (dmmsBlockPMF p n x).toReal := by rw [SKProtocol.jointRecoverabilityProb]
/-- Support-wise exact local key agreement holds iff $\Pr(K_1 = \dots = K_m = K) = 1$. -/
theorem isPerfectSKProtocol_recoverability_iff_jointProb_eq_one
    [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [DecidableEq K_type]
    (prot : SKProtocol p n F K_type) :
    (∀ x : Fin n → ∀ i : M, α i, dmmsBlockPMF p n x ≠ 0 →
      ∀ i : M, prot.localKey i (dmmsPartyObs i x) (prot.comm x) = prot.secretKey x) ↔
      prot.jointRecoverabilityProb = 1 := by
  classical
  let P : (Fin n → ∀ i : M, α i) → Prop :=
    fun x ↦ ∀ i : M, prot.localKey i (dmmsPartyObs i x) (prot.comm x) = prot.secretKey x
  have hsplit :
      prot.jointRecoverabilityProb +
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ P x), (dmmsBlockPMF p n x).toReal = 1 := by
    rw [SKProtocol.jointRecoverabilityProb_def]
    calc
      (∑ x ∈ Finset.univ.filter P, (dmmsBlockPMF p n x).toReal) +
          ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ P x), (dmmsBlockPMF p n x).toReal =
          ∑ x : Fin n → ∀ i : M, α i, (dmmsBlockPMF p n x).toReal := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs
        · rw [add_zero]
        · rw [zero_add]
      _ = 1 := (dmmsBlockPMF p n).sum_toReal_eq_one
  have hiff_zero : prot.jointRecoverabilityProb = 1 ↔
      ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ P x), (dmmsBlockPMF p n x).toReal = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  refine ⟨fun h x hx ↦ ?_, fun h x hmem ↦ ?_⟩
  · have hpx0 : dmmsBlockPMF p n x = 0 := by
      by_contra hne
      exact (Finset.mem_filter.mp hx).2 (h x hne)
    simp [hpx0]
  · by_contra hnot
    have hzero : (dmmsBlockPMF p n x).toReal = 0 :=
      h x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnot⟩)
    exact hmem (((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right
      ((dmmsBlockPMF p n).apply_ne_top x))
/-- Definition 1 (Section II-A, lines 160–167): $(n, \epsilon)$-strong secret key conditions. -/
def IsEpsStrongSKProtocol [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [Fintype F]
    [Fintype K_type] [DecidableEq K_type] (prot : SKProtocol p n F K_type) (R ε : ℝ) : Prop :=
  0 < n ∧
  (∀ i : M, 1 - ε ≤ prot.recoverabilityProb i) ∧
  rvMutualInfoBits (dmmsBlockPMF p n) prot.secretKey prot.comm ≤ ε ∧
  (1 / (n : ℝ)) * Real.logb 2 (Fintype.card K_type) - ε ≤
    (1 / (n : ℝ)) * rvEntropyBits (dmmsBlockPMF p n) prot.secretKey ∧
  R - ε ≤ (1 / (n : ℝ)) * rvEntropyBits (dmmsBlockPMF p n) prot.secretKey
/-- Definitional unfolding of `IsEpsStrongSKProtocol`. -/
theorem isEpsStrongSKProtocol_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [Fintype F]
    [Fintype K_type] [DecidableEq K_type] (prot : SKProtocol p n F K_type) (R ε : ℝ) :
    IsEpsStrongSKProtocol prot R ε =
      (0 < n ∧
      (∀ i : M, 1 - ε ≤ prot.recoverabilityProb i) ∧
      rvMutualInfoBits (dmmsBlockPMF p n) prot.secretKey prot.comm ≤ ε ∧
      (1 / (n : ℝ)) * Real.logb 2 (Fintype.card K_type) - ε ≤
        (1 / (n : ℝ)) * rvEntropyBits (dmmsBlockPMF p n) prot.secretKey ∧
      R - ε ≤ (1 / (n : ℝ)) * rvEntropyBits (dmmsBlockPMF p n) prot.secretKey) := by
  rw [IsEpsStrongSKProtocol]
/-- Definition 1 (Section II-A, lines 160–167): Achievable strong secret key rate $R \ge 0$. -/
def IsAchievableStrongSKRate [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    ∃ (r k : ℕ) (_ : 0 < r) (_ : 0 < k) (prot : SKProtocol p n (Fin r) (Fin k)),
      IsEpsStrongSKProtocol prot R ε
/-- Definitional unfolding of `IsAchievableStrongSKRate`. -/
theorem isAchievableStrongSKRate_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) (R : ℝ) :
    IsAchievableStrongSKRate p R =
      (0 ≤ R ∧ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        ∃ (r k : ℕ) (_ : 0 < r) (_ : 0 < k) (prot : SKProtocol p n (Fin r) (Fin k)),
          IsEpsStrongSKProtocol prot R ε) := by rw [IsAchievableStrongSKRate]
/-- Definition 1 (Section II-A, line 168): Secret key capacity $C_{\mathrm{SK}}(X_M)$. -/
def strongSKCapacity [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)] (p : PMF (∀ i : M, α i)) :
    ℝ := sSup {R : ℝ | IsAchievableStrongSKRate p R}
/-- Definitional unfolding of `strongSKCapacity`. -/
theorem strongSKCapacity_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) : strongSKCapacity p =
      sSup {R : ℝ | IsAchievableStrongSKRate p R} := by
  rw [strongSKCapacity]
/-- Equation (2) (`eq:partition-info`, Section II-A, line 178): Multipartite partition info. -/
def dmmsPartitionInfo [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)] (p : PMF (∀ i : M, α i))
    (P : Finpartition (Finset.univ : Finset M)) : ℝ :=
  (1 / ((P.parts.card : ℝ) - 1)) *
    ((∑ C ∈ P.parts, rvEntropyBits p (dmmsSubsetObs C)) - rvEntropyBits p id)
/-- Definitional unfolding of `dmmsPartitionInfo`. -/
theorem dmmsPartitionInfo_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) (P : Finpartition (Finset.univ : Finset M)) :
    dmmsPartitionInfo p P =
      (1 / ((P.parts.card : ℝ) - 1)) *
        ((∑ C ∈ P.parts, rvEntropyBits p (dmmsSubsetObs C)) - rvEntropyBits p id) := by
  rw [dmmsPartitionInfo]
/-- Equation (1) (`eq:capacity-partition`, Section II-A, line 173): Chan–Zheng capacity formula. -/
def chanZhengCapacity [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)] (p : PMF (∀ i : M, α i)) :
    ℝ :=
  ⨅ P : {P : Finpartition (Finset.univ : Finset M) // 1 < P.parts.card}, dmmsPartitionInfo p P.1
/-- Definitional unfolding of `chanZhengCapacity`. -/
theorem chanZhengCapacity_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) :
    chanZhengCapacity p =
      ⨅ P : {P : Finpartition (Finset.univ : Finset M) // 1 < P.parts.card},
        dmmsPartitionInfo p P.1 := by rw [chanZhengCapacity]
/-- Any real-valued function on nontrivial finite partitions of `Finset.univ` is bounded below. -/
theorem bddBelow_range_nontrivialFinpartition [Fintype M] [DecidableEq M]
    (f : {P : Finpartition (Finset.univ : Finset M) // 1 < P.parts.card} → ℝ) :
    BddBelow (Set.range f) := by
  have hfin₁ : Finite (Finpartition (Finset.univ : Finset M)) :=
    Finite.of_injective Finpartition.parts fun _ _ ↦ Finpartition.ext
  have hfin₂ : Finite {P : Finpartition (Finset.univ : Finset M) // 1 < P.parts.card} :=
    @Subtype.finite _ hfin₁ _
  exact (@Set.finite_range _ _ f hfin₂).bddBelow
/-- For every nontrivial partition `P`, `chanZhengCapacity p ≤ dmmsPartitionInfo p P`. -/
theorem chanZhengCapacity_le_dmmsPartitionInfo [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) (P : Finpartition (Finset.univ : Finset M)) (hP : 1 < P.parts.card) :
    chanZhengCapacity p ≤ dmmsPartitionInfo p P :=
  ciInf_le (bddBelow_range_nontrivialFinpartition _) ⟨P, hP⟩
/-- Singleton partition $\mathcal{S} = \{\{i\} : i \in \mathcal{M}\}$ (Section II-A, line 181). -/
def singletonFinpartition (M : Type*) [Fintype M] [DecidableEq M] :
    Finpartition (Finset.univ : Finset M) := ⊥
/-- Definitional unfolding of `singletonFinpartition`. -/
theorem singletonFinpartition_def (M : Type*) [Fintype M] [DecidableEq M] :
    singletonFinpartition M = (⊥ : Finpartition (Finset.univ : Finset M)) := by
  rw [singletonFinpartition]
/-- The parts of `singletonFinpartition M` are the singletons `{i}` for `i ∈ M`. -/
@[simp, grind =]
theorem parts_singletonFinpartition (M : Type*) [Fintype M] [DecidableEq M] :
    (singletonFinpartition M).parts =
      (Finset.univ : Finset M).map ⟨singleton, Finset.singleton_injective⟩ := by
  rw [singletonFinpartition]; rfl
/-- The number of parts in `singletonFinpartition M` equals `Fintype.card M`. -/
@[grind =]
theorem card_parts_singletonFinpartition (M : Type*) [Fintype M] [DecidableEq M] :
    (singletonFinpartition M).parts.card = Fintype.card M := by
  rw [singletonFinpartition]; exact Finpartition.card_bot Finset.univ
/-- When `2 ≤ Fintype.card M`, the singleton partition has strictly more than one part. -/
theorem one_lt_card_parts_singletonFinpartition [Fintype M] [DecidableEq M]
    (hM : 2 ≤ Fintype.card M) : 1 < (singletonFinpartition M).parts.card := by
  rw [card_parts_singletonFinpartition]; omega
/-- Greatest-lower-bound property of `chanZhengCapacity` when `2 ≤ Fintype.card M`. -/
theorem le_chanZhengCapacity [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) (hM : 2 ≤ Fintype.card M) {c : ℝ}
    (hc : ∀ P : Finpartition (Finset.univ : Finset M), 1 < P.parts.card →
      c ≤ dmmsPartitionInfo p P) : c ≤ chanZhengCapacity p := by
  have : Nonempty {P : Finpartition (Finset.univ : Finset M) // 1 < P.parts.card} :=
    ⟨⟨singletonFinpartition M, one_lt_card_parts_singletonFinpartition hM⟩⟩
  exact le_ciInf fun P ↦ hc P.1 P.2
/-- Singleton-partition multipartite information $I_{\mathcal{S}}(X_{\mathcal{M}})$. -/
def dmmsSingletonInfo [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)] (p : PMF (∀ i : M, α i)) :
    ℝ := dmmsPartitionInfo p (singletonFinpartition M)
/-- Definitional unfolding of `dmmsSingletonInfo`. -/
theorem dmmsSingletonInfo_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) :
    dmmsSingletonInfo p = dmmsPartitionInfo p (singletonFinpartition M) := by
  rw [dmmsSingletonInfo]
/-- A DMMS `p` is Type-$\mathcal{S}$ (Section II-A, line 181) if $\mathcal{S}$ minimizes $I_P$. -/
def IsTypeSDMMS [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)] (p : PMF (∀ i : M, α i)) : Prop :=
  ∀ P : Finpartition (Finset.univ : Finset M), 1 < P.parts.card →
    dmmsSingletonInfo p ≤ dmmsPartitionInfo p P
/-- Definitional unfolding of `IsTypeSDMMS`. -/
theorem isTypeSDMMS_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)] (p : PMF (∀ i : M, α i)) :
    IsTypeSDMMS p = (∀ P : Finpartition (Finset.univ : Finset M), 1 < P.parts.card →
      dmmsSingletonInfo p ≤ dmmsPartitionInfo p P) := by rw [IsTypeSDMMS]
/-- For a Type-$\mathcal{S}$ DMMS with `2 ≤ Fintype.card M`, capacity equals singleton info. -/
theorem chanZhengCapacity_eq_dmmsSingletonInfo [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    (p : PMF (∀ i : M, α i)) (hM : 2 ≤ Fintype.card M) (hS : IsTypeSDMMS p) :
    chanZhengCapacity p = dmmsSingletonInfo p :=
  le_antisymm
    (chanZhengCapacity_le_dmmsPartitionInfo p (singletonFinpartition M)
      (one_lt_card_parts_singletonFinpartition hM))
    (le_chanZhengCapacity p hM hS)
/-- Perfect secret key protocol at positive blocklength $n$ (Section II-A, lines 183–184). -/
def IsPerfectSKProtocol [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [Fintype F] [Fintype K_type]
    (prot : SKProtocol p n F K_type) : Prop :=
  0 < n ∧
  (∀ x : Fin n → ∀ i : M, α i, dmmsBlockPMF p n x ≠ 0 →
    ∀ i : M, prot.localKey i (dmmsPartyObs i x) (prot.comm x) = prot.secretKey x) ∧
  rvMutualInfoBits (dmmsBlockPMF p n) prot.secretKey prot.comm = 0 ∧
  rvEntropyBits (dmmsBlockPMF p n) prot.secretKey = Real.logb 2 (Fintype.card K_type)
/-- Definitional unfolding of `IsPerfectSKProtocol`. -/
theorem isPerfectSKProtocol_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [Fintype F] [Fintype K_type]
    (prot : SKProtocol p n F K_type) :
    IsPerfectSKProtocol prot =
      (0 < n ∧
      (∀ x : Fin n → ∀ i : M, α i, dmmsBlockPMF p n x ≠ 0 →
        ∀ i : M, prot.localKey i (dmmsPartyObs i x) (prot.comm x) = prot.secretKey x) ∧
      rvMutualInfoBits (dmmsBlockPMF p n) prot.secretKey prot.comm = 0 ∧
      rvEntropyBits (dmmsBlockPMF p n) prot.secretKey = Real.logb 2 (Fintype.card K_type)) := by
  rw [IsPerfectSKProtocol]
/-- The key rate $\frac{1}{n} \log_2 |\mathcal{K}|$ of an `SKProtocol`. -/
def SKProtocol.keyRate {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [Fintype K_type]
    (_prot : SKProtocol p n F K_type) : ℝ := (1 / (n : ℝ)) * Real.logb 2 (Fintype.card K_type)
/-- Definitional unfolding of `SKProtocol.keyRate`. -/
theorem SKProtocol.keyRate_def {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [Fintype K_type]
    (prot : SKProtocol p n F K_type) :
    prot.keyRate = (1 / (n : ℝ)) * Real.logb 2 (Fintype.card K_type) := by rw [SKProtocol.keyRate]
/-- For a perfect secret key protocol, $\frac{1}{n} H(K)$ equals `prot.keyRate`. -/
theorem IsPerfectSKProtocol.entropy_div_eq_keyRate [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [Fintype F] [Fintype K_type]
    {prot : SKProtocol p n F K_type} (h : IsPerfectSKProtocol prot) :
    (1 / (n : ℝ)) * rvEntropyBits (dmmsBlockPMF p n) prot.secretKey = prot.keyRate := by
  rw [SKProtocol.keyRate_def, h.2.2.2]
/-- Every perfect secret key protocol satisfies `IsEpsStrongSKProtocol` for all $\epsilon \ge 0$. -/
theorem IsPerfectSKProtocol.isEpsStrongSKProtocol [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [Fintype F] [Fintype K_type]
    [DecidableEq K_type] {prot : SKProtocol p n F K_type} (h : IsPerfectSKProtocol prot) {ε : ℝ}
    (hε : 0 ≤ ε) : IsEpsStrongSKProtocol prot prot.keyRate ε := by
  refine ⟨h.1, fun i ↦ ?_, by linarith [h.2.2.1], by rw [h.2.2.2]; linarith,
    by rw [h.entropy_div_eq_keyRate]; linarith⟩
  rw [SKProtocol.recoverabilityProb_def, Finset.sum_filter]
  have hsum : (∑ x : Fin n → ∀ i : M, α i,
      if prot.localKey i (dmmsPartyObs i x) (prot.comm x) = prot.secretKey x
      then (dmmsBlockPMF p n x).toReal else 0) =
      ∑ x : Fin n → ∀ i : M, α i, (dmmsBlockPMF p n x).toReal := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · by_cases hpx : dmmsBlockPMF p n x = 0
      · simp [hpx]
      · exact absurd (h.2.1 x hpx i) hx
  rw [hsum, (dmmsBlockPMF p n).sum_toReal_eq_one]
  linarith
/-- Capacity-achieving perfect secret key protocol (Section II-A, line 185). -/
def IsCapacityAchievingPerfectSK [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [Fintype F] [Fintype K_type]
    (prot : SKProtocol p n F K_type) : Prop :=
  IsPerfectSKProtocol prot ∧ prot.keyRate = chanZhengCapacity p
/-- Definitional unfolding of `IsCapacityAchievingPerfectSK`. -/
theorem isCapacityAchievingPerfectSK_def [Fintype M] [DecidableEq M] [∀ i, Fintype (α i)]
    {p : PMF (∀ i : M, α i)} {n : ℕ} {F K_type : Type*} [Fintype F] [Fintype K_type]
    (prot : SKProtocol p n F K_type) :
    IsCapacityAchievingPerfectSK prot =
      (IsPerfectSKProtocol prot ∧ prot.keyRate = chanZhengCapacity p) := by
  rw [IsCapacityAchievingPerfectSK]

end MultiterminalModel

/-! ### 4. Soundness and Non-Vacuity Witnesses -/

section SoundnessAndWitnesses

private lemma isInteractiveTranscript_finTwo_rect {Ω : Type*} {Obs : Fin 2 → Type*}
    {partyObs : (i : Fin 2) → Ω → Obs i} {F₀ : Type*} {comm₀ : Ω → F₀}
    (htr : IsInteractiveTranscript partyObs comm₀) {x y z : Ω}
    (h0 : partyObs 0 z = partyObs 0 x) (h1 : partyObs 1 z = partyObs 1 y)
    (hcomm : comm₀ x = comm₀ y) : comm₀ z = comm₀ x := by
  induction htr with
  | nil => rfl
  | @round Fprev Msg commPrev _ sender send ih =>
      have hprev_eq : commPrev x = commPrev y := (Prod.ext_iff.mp hcomm).1
      have hsend_eq : send (partyObs sender x) (commPrev x) =
          send (partyObs sender y) (commPrev y) := (Prod.ext_iff.mp hcomm).2
      have hz_prev : commPrev z = commPrev x := ih hprev_eq
      refine Prod.ext hz_prev ?_
      dsimp only
      by_cases hs : sender = 0
      · subst hs; rw [h0, hz_prev]
      · have hs1 : sender = 1 := Fin.ext (by omega)
        subst hs1
        have hy_prev : commPrev z = commPrev y := hz_prev.trans hprev_eq
        rw [h1, hy_prev]
        exact hsend_eq.symm

/-- Soundness check on two independent uniform bits: because `SKProtocol` enforces interactive
public communication, any perfect secret key protocol on `PMF.uniformFintype (Fin 2 → ZMod 2)`
necessarily has `Fintype.card K_type = 1` and `prot.keyRate = 0`. -/
theorem not_exists_pos_perfect_sk_two_indep_bits {n : ℕ} {F K_type : Type*}
    [Fintype F] [Fintype K_type]
    (prot : SKProtocol (PMF.uniformFintype (Fin 2 → ZMod 2)) n F K_type)
    (hperf : IsPerfectSKProtocol prot) :
    Fintype.card K_type = 1 ∧ prot.keyRate = 0 := by
  let p : PMF (Fin 2 → ZMod 2) := PMF.uniformFintype (Fin 2 → ZMod 2)
  have hp_ne : ∀ w : Fin 2 → ZMod 2, p w ≠ 0 := fun w ↦ by
    simp only [p, PMF.uniformFintype_apply, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.natCast_ne_top _
  have hsupp : ∀ x : Fin n → Fin 2 → ZMod 2, dmmsBlockPMF p n x ≠ 0 := fun x ↦ by
    rw [dmmsBlockPMF_apply]
    exact Finset.prod_ne_zero_iff.mpr fun t _ ↦ hp_ne (x t)
  rcases prot.interactive with ⟨F₀, comm₀, e, htr, hcomm⟩
  have hfiber : ∀ x y : Fin n → Fin 2 → ZMod 2,
      prot.comm x = prot.comm y → prot.secretKey x = prot.secretKey y := by
    intro x y hxy
    let z : Fin n → Fin 2 → ZMod 2 := fun t i ↦ if i = 0 then x t 0 else y t 1
    have h0 : dmmsPartyObs 0 z = dmmsPartyObs 0 x := by ext t; simp [dmmsPartyObs, z]
    have h1 : dmmsPartyObs 1 z = dmmsPartyObs 1 y := by ext t; simp [dmmsPartyObs, z]
    have hcomm₀ : comm₀ x = comm₀ y := e.injective (by simpa [hcomm] using hxy)
    have hz₀ : comm₀ z = comm₀ x := isInteractiveTranscript_finTwo_rect htr h0 h1 hcomm₀
    have hcz_x : prot.comm z = prot.comm x := by simp [hcomm, hz₀]
    have hcz_y : prot.comm z = prot.comm y := hcz_x.trans hxy
    have hx_rec := hperf.2.1 x (hsupp x) 0
    have hz_rec0 := hperf.2.1 z (hsupp z) 0
    have hz_rec1 := hperf.2.1 z (hsupp z) 1
    have hy_rec := hperf.2.1 y (hsupp y) 1
    have hxz : prot.secretKey x = prot.secretKey z := by
      rw [← hx_rec, ← hz_rec0, h0, hcz_x]
    have hzy : prot.secretKey z = prot.secretKey y := by
      rw [← hz_rec1, ← hy_rec, h1, hcz_y]
    exact hxz.trans hzy
  have hpair_ent :
      rvEntropyBits (dmmsBlockPMF p n) (fun x ↦ (prot.secretKey x, prot.comm x)) =
        rvEntropyBits (dmmsBlockPMF p n) prot.comm :=
    rvEntropyBits_pair_eq_snd_of_fiber_const (dmmsBlockPMF p n) prot.secretKey prot.comm
      fun x y _ _ hxy ↦ hfiber x y hxy
  have hsec_zero : rvEntropyBits (dmmsBlockPMF p n) prot.secretKey = 0 := by
    have hmi := hperf.2.2.1
    rw [rvMutualInfoBits_def, hpair_ent] at hmi
    linarith
  have hlog_zero : Real.logb 2 (Fintype.card K_type) = 0 := by
    rw [← hperf.2.2.2, hsec_zero]
  have : Nonempty K_type := ⟨prot.secretKey (fun _ _ ↦ 0)⟩
  have hcard_pos : 0 < (Fintype.card K_type : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_real : (Fintype.card K_type : ℝ) = 1 := by
    rcases Real.logb_eq_zero.mp hlog_zero with h | h | h | h | h | h
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · linarith
    · exact h
    · linarith
  have hcard : Fintype.card K_type = 1 := by exact_mod_cast hcard_real
  refine ⟨hcard, ?_⟩
  rw [SKProtocol.keyRate_def, hcard, Nat.cast_one, Real.logb_one, mul_zero]

private def sharedBitPMF : PMF (Fin 2 → ZMod 2) :=
  (PMF.uniformFintype (ZMod 2)).map (fun b (_ : Fin 2) ↦ b)

private lemma rvEntropyBits_sharedBitPMF_id : rvEntropyBits sharedBitPMF id = 1 := by
  have hinj : Function.Injective (fun (b : ZMod 2) (_ : Fin 2) ↦ b) :=
    fun _ _ h ↦ congrFun h 0
  rw [rvEntropyBits_def, PMF.map_id, sharedBitPMF, pmfEntropyBits_map_of_injective _ hinj,
    pmfEntropyBits_uniformOfFintype, ZMod.card 2, Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num)]

private lemma rvEntropyBits_sharedBitPMF_subsetObs {C : Finset (Fin 2)} (hC : C.Nonempty) :
    rvEntropyBits sharedBitPMF (dmmsSubsetObs C) = 1 := by
  obtain ⟨i₀, hi₀⟩ := hC
  have hinjC : Function.Injective (fun (b : ZMod 2) (_ : C) ↦ b) :=
    fun _ _ h ↦ congrFun h ⟨i₀, hi₀⟩
  have hmapC : sharedBitPMF.map (dmmsSubsetObs C) =
      (PMF.uniformFintype (ZMod 2)).map (fun b (_ : C) ↦ b) := by
    rw [sharedBitPMF, PMF.map_comp]; rfl
  rw [rvEntropyBits_def, hmapC, pmfEntropyBits_map_of_injective _ hinjC,
    pmfEntropyBits_uniformOfFintype, ZMod.card 2, Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num)]

private lemma chanZhengCapacity_sharedBitPMF : chanZhengCapacity sharedBitPMF = 1 := by
  have hpart_info : ∀ P : Finpartition (Finset.univ : Finset (Fin 2)),
      1 < P.parts.card → dmmsPartitionInfo sharedBitPMF P = 1 := fun P hP ↦ by
    have hsum : ∑ C ∈ P.parts, rvEntropyBits sharedBitPMF (dmmsSubsetObs C) =
        (P.parts.card : ℝ) := by
      rw [Finset.sum_congr rfl fun C hC ↦
          rvEntropyBits_sharedBitPMF_subsetObs (P.nonempty_of_mem_parts hC),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hden : (P.parts.card : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (P.parts.card : ℝ) := by exact_mod_cast hP
      linarith
    rw [dmmsPartitionInfo_def, hsum, rvEntropyBits_sharedBitPMF_id, one_div, inv_mul_cancel₀ hden]
  have hM : 2 ≤ Fintype.card (Fin 2) := by simp
  have hcap_le : chanZhengCapacity sharedBitPMF ≤ 1 :=
    (chanZhengCapacity_le_dmmsPartitionInfo sharedBitPMF (singletonFinpartition (Fin 2))
      (one_lt_card_parts_singletonFinpartition hM)).trans_eq
      (hpart_info _ (one_lt_card_parts_singletonFinpartition hM))
  have hle_cap : 1 ≤ chanZhengCapacity sharedBitPMF :=
    le_chanZhengCapacity sharedBitPMF hM fun P hP ↦ (hpart_info P hP).ge
  exact le_antisymm hcap_le hle_cap

/-- Non-degenerate capacity-achieving perfect secret key witness on two parties sharing a single
uniform bit (`M = Fin 2`, `α _ = ZMod 2`, `n = 1`, `F = PUnit`, `K_type = ZMod 2`), achieving
`IsCapacityAchievingPerfectSK` with `prot.keyRate = 1`. -/
theorem isCapacityAchievingPerfectSK_shared_bit_witness :
    ∃ prot : SKProtocol ((PMF.uniformFintype (ZMod 2)).map (fun b (_ : Fin 2) ↦ b))
        1 PUnit (ZMod 2),
      IsCapacityAchievingPerfectSK prot ∧ prot.keyRate = 1 := by
  let prot : SKProtocol sharedBitPMF 1 PUnit (ZMod 2) :=
    { comm := fun _ ↦ PUnit.unit
      localKey := fun _ obs _ ↦ obs 0
      secretKey := fun x ↦ x 0 0
      interactive := IsInteractiveComm.nil _ }
  have hrate : prot.keyRate = 1 := by
    rw [SKProtocol.keyRate_def, ZMod.card 2, Nat.cast_one, Nat.cast_ofNat, div_one, one_mul,
      Real.logb_self_eq_one (by norm_num)]
  have hblock0 : (dmmsBlockPMF sharedBitPMF 1).map (fun x ↦ x 0) = sharedBitPMF := by
    ext w
    rw [PMF.map_apply, tsum_fintype]
    refine (Finset.sum_eq_single (fun _ ↦ w) ?_ (by simp)).trans ?_
    · intro x _ hne
      have hx0 : x 0 ≠ w := fun h ↦ hne (funext fun t ↦ by
        have ht : t = 0 := Fin.ext (by omega)
        subst ht; exact h)
      simp only [hx0.symm, ↓reduceIte]
    · simp only [↓reduceIte, dmmsBlockPMF_apply, Fin.prod_univ_one]
  have hsec_pmf :
      (dmmsBlockPMF sharedBitPMF 1).map prot.secretKey = PMF.uniformFintype (ZMod 2) := by
    change (dmmsBlockPMF sharedBitPMF 1).map ((fun w : Fin 2 → ZMod 2 ↦ w 0) ∘ (fun x ↦ x 0)) = _
    rw [← PMF.map_comp, hblock0, sharedBitPMF, PMF.map_comp]
    exact PMF.map_id _
  have hperf : IsPerfectSKProtocol prot := by
    refine ⟨Nat.zero_lt_one, fun x hx i ↦ ?_, ?_, ?_⟩
    · have hx0 : sharedBitPMF (x 0) ≠ 0 := by simpa [dmmsBlockPMF_apply] using hx
      have hmem : x 0 ∈ sharedBitPMF.support := (sharedBitPMF.mem_support_iff (x 0)).mpr hx0
      obtain ⟨b, _, hb⟩ :=
        (PMF.mem_support_map_iff (fun b (_ : Fin 2) ↦ b) (PMF.uniformFintype (ZMod 2)) (x 0)).mp
          hmem
      exact (congrFun hb.symm i).trans (congrFun hb.symm 0).symm
    · rw [rvMutualInfoBits_def, rvEntropyBits_const, add_zero]
      have hpair :
          rvEntropyBits (dmmsBlockPMF sharedBitPMF 1) (fun x ↦ (prot.secretKey x, prot.comm x)) =
            rvEntropyBits (dmmsBlockPMF sharedBitPMF 1) prot.secretKey :=
        (rvEntropyBits_comp_equiv (dmmsBlockPMF sharedBitPMF 1)
          (fun x ↦ (prot.secretKey x, prot.comm x)) (Equiv.prodPUnit (ZMod 2))).symm
      rw [hpair, sub_self]
    · rw [rvEntropyBits_def, hsec_pmf, pmfEntropyBits_uniformOfFintype]
  exact ⟨prot, ⟨hperf, hrate.trans chanZhengCapacity_sharedBitPMF.symm⟩, hrate⟩

end SoundnessAndWitnesses

end Papers.arxiv_2601_10697

end
