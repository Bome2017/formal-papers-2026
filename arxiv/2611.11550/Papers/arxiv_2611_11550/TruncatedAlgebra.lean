module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2611_11550.Constants
public import Papers.arxiv_2611_11550.Defs
public import Papers.arxiv_2611_11550.ExactRank
public import Papers.arxiv_2611_11550.FaithfulPairings

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Truncated Polynomial Algebras and Optimality of the Regularized Rank Constant

This module formalizes Section 6 (`sec:optimality`) of `arXiv:2611.11550v1` (*Linear bound for
commuting matrix algebra II* by Caihua Luo, Xu Song, and Yilin Zeng, CC0 1.0), proved under
standard Lean axioms.

## Main Results

* Truncated polynomial algebra $R_d = \mathbb{F}[x_1,\dots,x_m]/(x_1,\dots,x_m)^{d+1}$:
  `truncatedMvPolyIdeal`, `truncatedMvPoly`, `mem_truncatedMvPolyIdeal_iff`,
  `finrank_truncatedMvPoly`, `exists_adjoin_eq_top_truncatedMvPoly`.
* `regPairingRank_truncatedMvPoly_le` (`lem:truncated`, `eq:truncatedupper`):
  upper bound $\widetilde{g}_{\mathbb{F}}(R_d) \le \sum_{j=0}^d \sqrt{h_j h_{d-j}}$.
* `tendsto_sum_sqrt_choose_div_choose` (`eq:riemann`):
  Riemann-sum convergence $(\sum_{j=0}^d \sqrt{h_j h_{d-j}}) / D_d \to 1 / C_m$.
* `maxPairingRank_truncatedMvPoly_fin3_le` and
  `finrank_div_maxPairingRank_truncatedMvPoly_fin3_ge` (`rem:singlepairing`):
  the three-generator example $T_d = \mathbb{F}[x,y,z]/(x,y,z)^{2d}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

/-! ### Truncated Polynomial Algebra `R_d` -/

section TruncatedMvPoly

/-- The ideal $(x_1, \dots, x_m)^{d+1} \subseteq \mathbb{F}[x_1, \dots, x_m]$. -/
def truncatedMvPolyIdeal (m : ℕ) (F : Type*) [Field F] (d : ℕ) :
    Ideal (MvPolynomial (Fin m) F) :=
  (Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F))) ^ (d + 1)

theorem truncatedMvPolyIdeal_def (m : ℕ) (F : Type*) [Field F] (d : ℕ) :
    truncatedMvPolyIdeal m F d =
      (Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F))) ^ (d + 1) := by
  rfl

/-- The truncated polynomial algebra
$R_d = \mathbb{F}[x_1, \dots, x_m] / (x_1, \dots, x_m)^{d+1}$. -/
abbrev truncatedMvPoly (m : ℕ) (F : Type*) [Field F] (d : ℕ) : Type _ :=
  MvPolynomial (Fin m) F ⧸ truncatedMvPolyIdeal m F d

private theorem mem_span_X_pow_iff {m : ℕ} {F : Type*} [Field F] (k : ℕ)
    (p : MvPolynomial (Fin m) F) :
    p ∈ (Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F))) ^ k ↔
      ∀ s ∈ p.support, k ≤ s.degree := by
  let I : Ideal (MvPolynomial (Fin m) F) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F))
  constructor
  · intro hp
    induction k generalizing p with
    | zero =>
        intro s _
        exact Nat.zero_le _
    | succ k ih =>
        rw [pow_succ] at hp
        refine Submodule.mul_induction_on hp (fun a ha b hb s hs ↦ ?_)
          (fun a b ha hb s hs ↦ ?_)
        · have hsub := MvPolynomial.support_mul a b hs
          rw [Finset.mem_add] at hsub
          rcases hsub with ⟨sa, hsa, sb, hsb, rfl⟩
          have hka : k ≤ sa.degree := ih a ha sa hsa
          have h1b : 1 ≤ sb.degree := by
            have hconst : MvPolynomial.constantCoeff b = 0 := by
              have hle : I ≤ RingHom.ker (MvPolynomial.constantCoeff (R := F) (σ := Fin m)) := by
                rw [Ideal.span_le]
                rintro _ ⟨i, rfl⟩
                simp [RingHom.mem_ker]
              exact hle hb
            have hne0 : sb ≠ 0 := by
              intro h0
              subst h0
              rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq] at hsb
              exact hsb hconst
            obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne0
            have hle_deg : sb i ≤ sb.degree :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
            have hi1 : 1 ≤ sb i := Nat.one_le_iff_ne_zero.mpr (by simpa using hi)
            exact le_trans hi1 hle_deg
          rw [map_add]
          omega
        · rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
          · exact ha s h
          · exact hb s h
  · intro hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    have hk : k ≤ s.degree := hp s hs
    rw [MvPolynomial.monomial_eq]
    refine Ideal.mul_mem_left _ _ ?_
    have hprod : (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) F) ^ s i) ∈
        I ^ (∑ i : Fin m, s i) := by
      clear hk hs hp
      have hind : ∀ (S : Finset (Fin m)),
          (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin m) F) ^ s i) ∈ I ^ (∑ i ∈ S, s i) := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | insert i S hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
            exact Ideal.mul_mem_mul
              (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) (s i)) ih
      exact hind Finset.univ
    have hprod_eq : (s.prod fun n e ↦ (MvPolynomial.X n : MvPolynomial (Fin m) F) ^ e) =
        ∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) F) ^ s i :=
      Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ by simp)
    have hsdeg : s.degree = ∑ i : Fin m, s i := by
      simp [Finsupp.degree_eq_sum]
    rw [← hsdeg] at hprod
    rw [hprod_eq]
    exact Ideal.pow_le_pow_right hk hprod

/-- Membership in `(x_1, \dots, x_m)^{d+1}` holds iff every term has total degree at least
`d + 1`. -/
theorem mem_truncatedMvPolyIdeal_iff {m : ℕ} {F : Type*} [Field F] {d : ℕ}
    (p : MvPolynomial (Fin m) F) :
    p ∈ truncatedMvPolyIdeal m F d ↔ ∀ s ∈ p.support, d + 1 ≤ s.degree :=
  mem_span_X_pow_iff (d + 1) p

private def restrictTotalDegreeEquiv (m : ℕ) (F : Type*) [Field F] (d : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin m) F d ≃ₗ[F] truncatedMvPoly m F d := by
  let π := (Ideal.Quotient.mkₐ F (truncatedMvPolyIdeal m F d)).toLinearMap
  let f : MvPolynomial.restrictTotalDegree (Fin m) F d →ₗ[F] truncatedMvPoly m F d :=
    π.comp (Submodule.subtype _)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨p, hp⟩ hfp
    rw [LinearMap.mem_ker] at hfp
    have hpI : p ∈ truncatedMvPolyIdeal m F d :=
      (Ideal.Quotient.eq_zero_iff_mem).mp hfp
    have hdeg := (mem_truncatedMvPolyIdeal_iff p).mp hpI
    ext s
    by_cases hs : s ∈ p.support
    · have h1 := hdeg s hs
      have h2 : s.degree ≤ d := by
        rw [MvPolynomial.mem_restrictTotalDegree] at hp
        exact le_trans (Finset.le_sup hs) hp
      omega
    · exact MvPolynomial.notMem_support_iff.mp hs
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    let p0 : MvPolynomial (Fin m) F :=
      ∑ s ∈ p.support.filter (fun s ↦ s.degree ≤ d), MvPolynomial.monomial s (p.coeff s)
    have hp0_mem : p0 ∈ MvPolynomial.restrictTotalDegree (Fin m) F d := by
      rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree]
      refine Finset.sup_le fun s hs ↦ ?_
      have hsup : s ∈ p.support.filter (fun s ↦ s.degree ≤ d) := by
        by_contra hnot
        apply MvPolynomial.mem_support_iff.mp hs
        simp [p0, MvPolynomial.coeff_monomial, hnot]
      exact (Finset.mem_filter.mp hsup).2
    refine ⟨⟨p0, hp0_mem⟩, ?_⟩
    change Ideal.Quotient.mk (truncatedMvPolyIdeal m F d) p0 =
      Ideal.Quotient.mk (truncatedMvPolyIdeal m F d) p
    rw [Ideal.Quotient.eq, ← neg_mem_iff, neg_sub, mem_truncatedMvPolyIdeal_iff]
    intro s hs
    by_contra hlt
    have hle : s.degree ≤ d := by omega
    have hcoeff : (p - p0).coeff s = 0 := by
      have hsub : (p - p0).coeff s = p.coeff s - p0.coeff s :=
        map_sub (MvPolynomial.coeffAddMonoidHom s) p p0
      rw [hsub, sub_eq_zero]
      by_cases hsp : s ∈ p.support
      · have hfilt : s ∈ p.support.filter (fun s ↦ s.degree ≤ d) :=
          Finset.mem_filter.mpr ⟨hsp, hle⟩
        simp [p0, MvPolynomial.coeff_monomial, hfilt]
      · have hnot : s ∉ p.support.filter (fun s ↦ s.degree ≤ d) := fun h ↦
          hsp (Finset.mem_filter.mp h).1
        rw [MvPolynomial.notMem_support_iff.mp hsp]
        simp [p0, MvPolynomial.coeff_monomial, hnot]
    exact MvPolynomial.mem_support_iff.mp hs hcoeff
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

theorem finiteDimensional_truncatedMvPoly (m : ℕ) (F : Type*) [Field F] (d : ℕ) :
    FiniteDimensional F (truncatedMvPoly m F d) :=
  (restrictTotalDegreeEquiv m F d).finiteDimensional

theorem nontrivial_truncatedMvPoly (m : ℕ) (F : Type*) [Field F] (d : ℕ) :
    Nontrivial (truncatedMvPoly m F d) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 : (1 : MvPolynomial (Fin m) F) ∈ truncatedMvPolyIdeal m F d :=
    (Ideal.Quotient.eq_zero_iff_mem).mp h
  have hdeg := (mem_truncatedMvPolyIdeal_iff (1 : MvPolynomial (Fin m) F)).mp h1
    0 (by simp)
  simp at hdeg

/-- The dimension of $R_d = \mathbb{F}[x_1,\dots,x_m]/(x_1,\dots,x_m)^{d+1}$ is
$\binom{d + m}{m}$. -/
theorem finrank_truncatedMvPoly (m : ℕ) (F : Type*) [Field F] (d : ℕ) :
    Module.finrank F (truncatedMvPoly m F d) = Nat.choose (d + m) m := by
  rw [← (restrictTotalDegreeEquiv m F d).finrank_eq]
  simpa using TauCeti.finrank_restrictTotalDegree (Fin m) F d

/-- $R_d$ is generated as an $F$-algebra by the images of the $m$ indeterminates. -/
theorem exists_adjoin_eq_top_truncatedMvPoly (m : ℕ) (F : Type*) [Field F] (d : ℕ) :
    ∃ gen : Fin m → truncatedMvPoly m F d, Algebra.adjoin F (Set.range gen) = ⊤ := by
  let π := Ideal.Quotient.mkₐ F (truncatedMvPolyIdeal m F d)
  refine ⟨fun i ↦ π (MvPolynomial.X i), ?_⟩
  have hrange : Set.range (fun i ↦ π (MvPolynomial.X i)) =
      π '' Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F) := by
    ext x
    simp [Set.mem_image, Set.mem_range]
  rw [hrange, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top, eq_top_iff]
  intro q _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective F _ q
  exact ⟨p, rfl⟩

end TruncatedMvPoly

local instance instFiniteDimensionalTruncatedMvPoly (m : ℕ) (F : Type*) [Field F] (d : ℕ) :
    FiniteDimensional F (truncatedMvPoly m F d) :=
  finiteDimensional_truncatedMvPoly m F d

local instance instNontrivialTruncatedMvPoly (m : ℕ) (F : Type*) [Field F] (d : ℕ) :
    Nontrivial (truncatedMvPoly m F d) :=
  nontrivial_truncatedMvPoly m F d

/-! ### Degree Filtration and Upper Bound (`lem:truncated`, `eq:truncatedupper`) -/

section TruncatedUpper

private def degGePolySub (m : ℕ) (F : Type*) [Field F] (k : ℕ) :
    Submodule F (MvPolynomial (Fin m) F) where
  carrier := { p | ∀ s ∈ p.support, k ≤ s.degree }
  zero_mem' := by simp
  add_mem' {a b} ha hb s hs := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
    · exact ha s h
    · exact hb s h
  smul_mem' c {a} ha s hs := by
    have hsub : (c • a).support ⊆ a.support := by
      intro t ht
      by_contra hnot
      apply MvPolynomial.mem_support_iff.mp ht
      simp [MvPolynomial.notMem_support_iff.mp hnot]
    exact ha s (hsub hs)

private def degGeSub (m : ℕ) (F : Type*) [Field F] (d k : ℕ) :
    Submodule F (truncatedMvPoly m F d) :=
  (degGePolySub m F k).map (Ideal.Quotient.mkₐ F (truncatedMvPolyIdeal m F d)).toLinearMap

private theorem degGeSub_antitone {m : ℕ} {F : Type*} [Field F] {d : ℕ} :
    Antitone (degGeSub m F d) := by
  rintro k₁ k₂ hk _ ⟨p, hp, rfl⟩
  exact ⟨p, fun s hs ↦ le_trans hk (hp s hs), rfl⟩

private theorem degGeSub_zero (m : ℕ) (F : Type*) [Field F] (d : ℕ) :
    degGeSub m F d 0 = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨p, fun _ _ ↦ Nat.zero_le _, hp⟩

private theorem degGeSub_eq_bot_of_le {m : ℕ} {F : Type*} [Field F] {d k : ℕ}
    (hk : d + 1 ≤ k) : degGeSub m F d k = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨p, hp, rfl⟩
  rw [Submodule.mem_bot]
  change Ideal.Quotient.mk (truncatedMvPolyIdeal m F d) p = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_truncatedMvPolyIdeal_iff]
  exact fun s hs ↦ le_trans hk (hp s hs)

private theorem degGeSub_mul_eq_zero {m : ℕ} {F : Type*} [Field F] {d j k : ℕ}
    (hjk : d + 1 ≤ j + k) {u y : truncatedMvPoly m F d}
    (hu : u ∈ degGeSub m F d j) (hy : y ∈ degGeSub m F d k) :
    u * y = 0 := by
  rcases hu with ⟨p, hp, rfl⟩
  rcases hy with ⟨q, hq, rfl⟩
  change Ideal.Quotient.mk (truncatedMvPolyIdeal m F d) (p * q) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_truncatedMvPolyIdeal_iff]
  intro s hs
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hs) with ⟨sp, hsp, sq, hsq, rfl⟩
  rw [map_add]
  have hp1 := hp sp hsp
  have hq1 := hq sq hsq
  omega

private def degBlockEquiv (m : ℕ) (F : Type*) [Field F] {d j : ℕ} (hjd : j ≤ d) :
    MvPolynomial.homogeneousSubmodule (Fin m) F j ≃ₗ[F]
      (degGeSub m F d j ⧸
        (degGeSub m F d (j + 1)).comap (degGeSub m F d j).subtype) := by
  let π := (Ideal.Quotient.mkₐ F (truncatedMvPolyIdeal m F d)).toLinearMap
  have hdeg_w : ∀ s : Fin m →₀ ℕ, Finsupp.weight (1 : Fin m → ℕ) s = s.degree := by
    intro s
    simp [Finsupp.weight_apply, Finsupp.degree_eq_sum, Finsupp.sum_fintype]
  let inc : MvPolynomial.homogeneousSubmodule (Fin m) F j →ₗ[F] degGeSub m F d j :=
    { toFun := fun p ↦ ⟨π p.1, ⟨p.1, fun s hs ↦ by
        have hhom := (MvPolynomial.mem_homogeneousSubmodule j p.1).mp p.2
          (MvPolynomial.mem_support_iff.mp hs)
        rw [hdeg_w] at hhom
        omega, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f : MvPolynomial.homogeneousSubmodule (Fin m) F j →ₗ[F]
      (degGeSub m F d j ⧸
        (degGeSub m F d (j + 1)).comap (degGeSub m F d j).subtype) :=
    (Submodule.mkQ _).comp inc
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨p, hp⟩ hfp
    rw [LinearMap.mem_ker] at hfp
    change Submodule.Quotient.mk (inc ⟨p, hp⟩) = 0 at hfp
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hfp
    rcases hfp with ⟨q, hq, hqp⟩
    have hdiff : q - p ∈ truncatedMvPolyIdeal m F d :=
      (Ideal.Quotient.eq.mp hqp)
    have hdeg := (mem_truncatedMvPolyIdeal_iff (q - p)).mp hdiff
    ext s
    by_cases hs : s ∈ p.support
    · have hps : s.degree = j := by
        have h1 := (MvPolynomial.mem_homogeneousSubmodule j p).mp hp
          (MvPolynomial.mem_support_iff.mp hs)
        rwa [hdeg_w] at h1
      have hqs : s ∉ q.support := fun hmem ↦ by
        have := hq s hmem
        omega
      have hdqs : s ∉ (q - p).support := fun hmem ↦ by
        have := hdeg s hmem
        omega
      have h0 : (q - p).coeff s = 0 := MvPolynomial.notMem_support_iff.mp hdqs
      have hq0 : q.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hqs
      have hsub : (q - p).coeff s = q.coeff s - p.coeff s :=
        map_sub (MvPolynomial.coeffAddMonoidHom s) q p
      rw [hsub, hq0, zero_sub, neg_eq_zero] at h0
      exact absurd h0 (MvPolynomial.mem_support_iff.mp hs)
    · exact MvPolynomial.notMem_support_iff.mp hs
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨_, ⟨p, hp, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    let pj : MvPolynomial (Fin m) F := MvPolynomial.homogeneousComponent j p
    have hpj : pj ∈ MvPolynomial.homogeneousSubmodule (Fin m) F j := by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      intro s hs
      rw [hdeg_w]
      by_contra hne
      apply hs
      simp [pj, MvPolynomial.coeff_homogeneousComponent, hne]
    refine ⟨⟨pj, hpj⟩, ?_⟩
    change Submodule.Quotient.mk (inc ⟨pj, hpj⟩) =
      Submodule.Quotient.mk ⟨π p, ⟨p, hp, rfl⟩⟩
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype]
    refine ⟨pj - p, fun s hs ↦ ?_, rfl⟩
    by_contra hlt
    have hle : s.degree ≤ j := by omega
    have hps : s ∈ p.support → j ≤ s.degree := hp s
    have hsub : (pj - p).coeff s = pj.coeff s - p.coeff s :=
      map_sub (MvPolynomial.coeffAddMonoidHom s) pj p
    by_cases hsp : s ∈ p.support
    · have hsdeg : s.degree = j := by have := hps hsp; omega
      have hcoeff : (pj - p).coeff s = 0 := by
        rw [hsub, MvPolynomial.coeff_homogeneousComponent,
          ite_eq_left_iff.mpr (fun h ↦ absurd hsdeg h), sub_self]
      exact MvPolynomial.mem_support_iff.mp hs hcoeff
    · have hcoeff : (pj - p).coeff s = 0 := by
        rw [hsub, MvPolynomial.notMem_support_iff.mp hsp, sub_zero,
          MvPolynomial.coeff_homogeneousComponent]
        split_ifs
        · exact MvPolynomial.notMem_support_iff.mp hsp
        · rfl
      exact MvPolynomial.mem_support_iff.mp hs hcoeff
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

private theorem finrank_degBlock (m : ℕ) (hm : 1 ≤ m) (F : Type*) [Field F] {d j : ℕ}
    (hjd : j ≤ d) :
    Module.finrank F
        (degGeSub m F d j ⧸
          (degGeSub m F d (j + 1)).comap (degGeSub m F d j).subtype) =
      Nat.choose (j + m - 1) (m - 1) := by
  rw [← (degBlockEquiv m F hjd).finrank_eq]
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose (Fin m) F j, Fintype.card_fin,
    Nat.multichoose_eq, ← Nat.choose_symm (by omega)]
  congr 1 <;> omega

private theorem dualAnnihilator_anti {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W₁ W₂ : Submodule F V} (h : W₁ ≤ W₂) :
    W₂.dualAnnihilator ≤ W₁.dualAnnihilator := by
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ ⊢
  intro x hx
  exact hφ x (h hx)

private theorem finrank_blockQuot_dualAnnihilator {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n : ℕ}
    (dom : Fin (n + 1) → Submodule F V) (hanti : Antitone dom) (i : Fin n) :
    let codFlag : Fin (n + 1) → Submodule F (Module.Dual F V) :=
      fun k ↦ (dom k).dualAnnihilator
    Module.finrank F (blockQuot codFlag i) =
      Module.finrank F (dom i.castSucc ⧸ (dom i.succ).comap (dom i.castSucc).subtype) := by
  intro codFlag
  have hle : dom i.succ ≤ dom i.castSucc := hanti i.castSucc_le_succ
  have hmono : Monotone codFlag := fun a b hab ↦ dualAnnihilator_anti (hanti hab)
  have hq1 := finrank_blockQuot codFlag hmono i
  dsimp only [codFlag] at hq1 ⊢
  have hq2 := Submodule.finrank_quotient_add_finrank
    ((dom i.succ).comap (dom i.castSucc).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hq2
  have hd1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (dom i.castSucc)
  have hd2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (dom i.succ)
  omega

/-- **Truncated polynomial algebra upper bound (`lem:truncated`, `eq:truncatedupper`)**:
for every field $\mathbb{F}$, $m \ge 2$, and $d \ge 0$,
$\widetilde{g}_{\mathbb{F}}(R_d) \le \sum_{j=0}^d \sqrt{h_j h_{d-j}}$. -/
theorem regPairingRank_truncatedMvPoly_le (F : Type*) [Field F] {m : ℕ} (hm : 2 ≤ m)
    (d : ℕ) :
    regPairingRank F (truncatedMvPoly m F d) ≤
      ∑ j ∈ Finset.range (d + 1),
        Real.sqrt ((Nat.choose (j + m - 1) (m - 1) : ℝ) *
          (Nat.choose (d - j + m - 1) (m - 1) : ℝ)) := by
  let R := truncatedMvPoly m F d
  let S := pairingSpace F R
  let domFlag : Fin ((d + 1) + 1) → Submodule F R := fun k ↦ degGeSub m F d (d + 1 - k.1)
  let codFlag : Fin ((d + 1) + 1) → Submodule F (Module.Dual F R) :=
    fun k ↦ (degGeSub m F d k.1).dualAnnihilator
  have hm1 : 1 ≤ m := by omega
  have hdom_mono_w : Monotone domFlag := fun a b hab ↦
    degGeSub_antitone (Nat.sub_le_sub_left hab (d + 1))
  have hcod_mono_w : Monotone codFlag := fun a b hab ↦
    dualAnnihilator_anti (degGeSub_antitone hab)
  have hdom0 : domFlag 0 = ⊥ := degGeSub_eq_bot_of_le (by simp)
  have hdom_last : domFlag (Fin.last (d + 1)) = ⊤ := by
    simp [domFlag, degGeSub_zero]
  have hcod0 : codFlag 0 = ⊥ := by
    simp [codFlag, degGeSub_zero]
  have hcod_last : codFlag (Fin.last (d + 1)) = ⊤ := by
    simp [codFlag, degGeSub_eq_bot_of_le (le_refl _)]
  have hdom_dim : ∀ i : Fin (d + 1),
      Module.finrank F (blockQuot domFlag i) = Nat.choose (d - i.1 + m - 1) (m - 1) := by
    intro i
    have hi : d - i.1 ≤ d := Nat.sub_le _ _
    have h1 : d + 1 - i.succ.1 = d - i.1 := by simp only [Fin.val_succ]; omega
    have h2 : d + 1 - i.castSucc.1 = d - i.1 + 1 := by simp only [Fin.val_castSucc]; omega
    change Module.finrank F
        (degGeSub m F d (d + 1 - i.succ.1) ⧸
          (degGeSub m F d (d + 1 - i.castSucc.1)).comap
            (degGeSub m F d (d + 1 - i.succ.1)).subtype) = _
    rw [h1, h2]
    exact finrank_degBlock m hm1 F hi
  have hcod_dim : ∀ i : Fin (d + 1),
      Module.finrank F (blockQuot codFlag i) = Nat.choose (i.1 + m - 1) (m - 1) := by
    intro i
    have hi : i.1 ≤ d := Nat.lt_succ_iff.mp i.isLt
    have hq := finrank_blockQuot_dualAnnihilator
      (fun k : Fin ((d + 1) + 1) ↦ degGeSub m F d k.1)
      (fun _ _ hab ↦ degGeSub_antitone hab) i
    change Module.finrank F (blockQuot codFlag i) =
      Module.finrank F
        (degGeSub m F d i.1 ⧸
          (degGeSub m F d (i.1 + 1)).comap (degGeSub m F d i.1).subtype) at hq
    rw [hq]
    exact finrank_degBlock m hm1 F hi
  have hdom_strict : StrictMono domFlag := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine lt_of_le_of_ne (hdom_mono_w i.castSucc_le_succ) fun heq ↦ ?_
    have hq := finrank_blockQuot domFlag hdom_mono_w i
    have hdim_eq : Module.finrank F (domFlag i.castSucc) = Module.finrank F (domFlag i.succ) :=
      congrArg (fun W : Submodule F R ↦ Module.finrank F W) heq
    have hpos : 0 < Module.finrank F (blockQuot domFlag i) := by
      rw [hdom_dim i]
      exact Nat.choose_pos (by omega)
    omega
  have hcod_strict : StrictMono codFlag := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine lt_of_le_of_ne (hcod_mono_w i.castSucc_le_succ) fun heq ↦ ?_
    have hq := finrank_blockQuot codFlag hcod_mono_w i
    have hdim_eq : Module.finrank F (codFlag i.castSucc) = Module.finrank F (codFlag i.succ) :=
      congrArg (fun W : Submodule F (Module.Dual F R) ↦ Module.finrank F W) heq
    have hpos : 0 < Module.finrank F (blockQuot codFlag i) := by
      rw [hcod_dim i]
      exact Nat.choose_pos (by omega)
    omega
  have htri : ∀ f ∈ S, ∀ j : Fin ((d + 1) + 1), (domFlag j).map f ≤ codFlag j := by
    rintro f hf j _ ⟨u, hu, rfl⟩
    obtain ⟨lam, rfl⟩ := (mem_pairingSpace_iff f).mp hf
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    rw [mulPairing_apply]
    have hmul0 : u * y = 0 := degGeSub_mul_eq_zero (by omega) hu hy
    rw [hmul0, map_zero]
  have hslopes : ∀ i j : Fin (d + 1), i ≤ j →
      (Module.finrank F (blockQuot codFlag i) : ℝ) /
          (Module.finrank F (blockQuot domFlag i) : ℝ) ≤
        (Module.finrank F (blockQuot codFlag j) : ℝ) /
          (Module.finrank F (blockQuot domFlag j) : ℝ) := by
    intro i j hij
    rw [hcod_dim i, hcod_dim j, hdom_dim i, hdom_dim j]
    have hij_nat : i.1 ≤ j.1 := hij
    have hnum : Nat.choose (i.1 + m - 1) (m - 1) ≤ Nat.choose (j.1 + m - 1) (m - 1) :=
      Nat.choose_le_choose (m - 1) (by omega)
    have hden : Nat.choose (d - j.1 + m - 1) (m - 1) ≤ Nat.choose (d - i.1 + m - 1) (m - 1) :=
      Nat.choose_le_choose (m - 1) (by omega)
    have hden_i_pos : (0 : ℝ) < (Nat.choose (d - i.1 + m - 1) (m - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hden_j_pos : (0 : ℝ) < (Nat.choose (d - j.1 + m - 1) (m - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    calc
      (Nat.choose (i.1 + m - 1) (m - 1) : ℝ) /
          (Nat.choose (d - i.1 + m - 1) (m - 1) : ℝ)
          ≤ (Nat.choose (j.1 + m - 1) (m - 1) : ℝ) /
              (Nat.choose (d - i.1 + m - 1) (m - 1) : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hnum) hden_i_pos.le
      _ ≤ (Nat.choose (j.1 + m - 1) (m - 1) : ℝ) /
            (Nat.choose (d - j.1 + m - 1) (m - 1) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_j_pos (by exact_mod_cast hden)
  let B : ℝ :=
    ∑ j ∈ Finset.range (d + 1),
      Real.sqrt ((Nat.choose (j + m - 1) (m - 1) : ℝ) *
        (Nat.choose (d - j + m - 1) (m - 1) : ℝ))
  have hB_eq :
      (∑ i : Fin (d + 1),
        Real.sqrt ((Module.finrank F (blockQuot codFlag i) : ℝ) *
          (Module.finrank F (blockQuot domFlag i) : ℝ))) = B := by
    have h1 :
        (∑ i : Fin (d + 1),
          Real.sqrt ((Module.finrank F (blockQuot codFlag i) : ℝ) *
            (Module.finrank F (blockQuot domFlag i) : ℝ))) =
          ∑ i : Fin (d + 1),
            Real.sqrt ((Nat.choose (i.1 + m - 1) (m - 1) : ℝ) *
              (Nat.choose (d - i.1 + m - 1) (m - 1) : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcod_dim i, hdom_dim i]
    rw [h1]
    exact Fin.sum_univ_eq_sum_range
      (fun j ↦ Real.sqrt ((Nat.choose (j + m - 1) (m - 1) : ℝ) *
        (Nat.choose (d - j + m - 1) (m - 1) : ℝ))) (d + 1)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hq_le : ∀ q : ℕ,
      (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)) ≤ B := by
    intro q
    have hpow_le := maxRank_matSpaceTensorPow_le_of_blockUpperTriangular
      domFlag codFlag hdom_strict hdom0 hdom_last hcod_strict hcod0 hcod_last htri hslopes q
    rw [hB_eq] at hpow_le
    have hq_pos : (0 : ℝ) < (q + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos q)
    calc
      (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))
          ≤ (B ^ (q + 1)) ^ (1 / ((q + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hpow_le (by positivity)
      _ = B := by
          rw [← Real.rpow_natCast B (q + 1), ← Real.rpow_mul hB_nonneg,
            mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have hSne : S ≠ ⊥ := by
    intro hbot
    have hfull := pairingSpace_hasFullSupport F R
    rw [hasFullSupport_def] at hfull
    have himg : matSpaceImage S (⊤ : Submodule F R) = ⊤ := hfull.2
    rw [hbot, matSpaceImage_bot_left] at himg
    exact (bot_ne_top : (⊥ : Submodule F (Module.Dual F R)) ≠ ⊤) himg
  rw [← regMaxRank_pairingSpace_eq F R]
  exact le_of_tendsto (tendsto_regMaxRank hSne) (Filter.Eventually.of_forall hq_le)

end TruncatedUpper

/-! ### Riemann-Sum Limit (`eq:riemann`) -/

section RiemannLimit

private theorem factorial_mul_choose_add (n r : ℕ) :
    Nat.factorial r * Nat.choose (n + r) r = ∏ k ∈ Finset.range r, (n + k + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ]
      have hch : (r + 1) * Nat.choose (n + (r + 1)) (r + 1) =
          (n + r + 1) * Nat.choose (n + r) r := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (r + 1) n)
        have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r n)
        rw [show n + (r + 1) - (r + 1) = n by omega] at h1
        rw [show n + r - r = n by omega] at h2
        rw [Nat.factorial_succ] at h1
        have hpos : 0 < Nat.factorial r * Nat.factorial n :=
          Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos n)
        have h3 : (r + 1) * Nat.choose (n + (r + 1)) (r + 1) *
              (Nat.factorial r * Nat.factorial n) =
            (n + r + 1) * Nat.choose (n + r) r * (Nat.factorial r * Nat.factorial n) := by
          calc
            (r + 1) * Nat.choose (n + (r + 1)) (r + 1) * (Nat.factorial r * Nat.factorial n)
                = Nat.choose (n + (r + 1)) (r + 1) * ((r + 1) * Nat.factorial r) *
                    Nat.factorial n := by ring
            _ = Nat.factorial (n + (r + 1)) := h1
            _ = (n + r + 1) * Nat.factorial (n + r) := by
                  rw [show n + (r + 1) = (n + r) + 1 by omega, Nat.factorial_succ]
            _ = (n + r + 1) * (Nat.choose (n + r) r * Nat.factorial r * Nat.factorial n) := by
                  rw [h2]
            _ = (n + r + 1) * Nat.choose (n + r) r * (Nat.factorial r * Nat.factorial n) := by
                  ring
        exact Nat.eq_of_mul_eq_mul_right hpos h3
      calc
        (r + 1) * Nat.factorial r * Nat.choose (n + (r + 1)) (r + 1)
            = Nat.factorial r * ((r + 1) * Nat.choose (n + (r + 1)) (r + 1)) := by ring
        _ = Nat.factorial r * ((n + r + 1) * Nat.choose (n + r) r) := by rw [hch]
        _ = (Nat.factorial r * Nat.choose (n + r) r) * (n + r + 1) := by ring
        _ = (∏ k ∈ Finset.range r, (n + k + 1)) * (n + r + 1) := by rw [ih]

private theorem rpow_le_factorial_mul_choose (n r : ℕ) :
    (n : ℝ) ^ r ≤ (Nat.factorial r : ℝ) * (Nat.choose (n + r) r : ℝ) ∧
      (Nat.factorial r : ℝ) * (Nat.choose (n + r) r : ℝ) ≤ (n + r : ℝ) ^ r := by
  have hid : (Nat.factorial r : ℝ) * (Nat.choose (n + r) r : ℝ) =
      ∏ k ∈ Finset.range r, ((n : ℝ) + (k : ℝ) + 1) := by
    exact_mod_cast factorial_mul_choose_add n r
  rw [hid]
  constructor
  · calc
      (n : ℝ) ^ r = ∏ _k ∈ Finset.range r, (n : ℝ) := by simp
      _ ≤ ∏ k ∈ Finset.range r, ((n : ℝ) + (k : ℝ) + 1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
            fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  · calc
      ∏ k ∈ Finset.range r, ((n : ℝ) + (k : ℝ) + 1)
          ≤ ∏ _k ∈ Finset.range r, ((n : ℝ) + (r : ℝ)) :=
          Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k hk ↦ by
            have hkr : k + 1 ≤ r := Finset.mem_range.mp hk
            have hkrR : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hkr
            linarith
      _ = (n + r : ℝ) ^ r := by simp

private theorem tendsto_riemann_sum_continuous {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    Filter.Tendsto
      (fun d : ℕ ↦ (1 / (d : ℝ)) * ∑ j ∈ Finset.range d, g ((j : ℝ) / (d : ℝ)))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..1, g t)) := by
  have hunif : UniformContinuousOn g (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨D0, hD0⟩ := exists_nat_gt (1 / δ)
  refine ⟨max D0 1, fun d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_right D0 1) hd
  have hdD0 : D0 ≤ d := le_trans (le_max_left D0 1) hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have h1d_lt : 1 / (d : ℝ) < δ := by
    have hD0_lt : 1 / δ < d := lt_of_lt_of_le hD0 (Nat.cast_le.mpr hdD0)
    rw [div_lt_iff₀ hδ_pos] at hD0_lt
    rw [div_lt_iff₀ hd_pos]
    linarith
  have hint_g : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    hg.intervalIntegrable_of_Icc zero_le_one
  have hsplit : (∫ t in (0 : ℝ)..1, g t) =
      ∑ j ∈ Finset.range d, ∫ t in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), g t := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j ↦ (j : ℝ) / (d : ℝ)) (μ := MeasureTheory.volume) (f := g) (n := d)
      fun j hj ↦ by
        have hle : (j : ℝ) / d ≤ ((j + 1 : ℕ) : ℝ) / d :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hd_pos.le
        refine hint_g.mono_set ?_
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc
          (div_nonneg (Nat.cast_nonneg _) hd_pos.le)
          (div_le_one_of_le₀ (Nat.cast_le.mpr hj) hd_pos.le)
    simpa [Nat.cast_zero, zero_div, div_self hd_pos.ne'] using hsum.symm
  have hsum_const : (1 / (d : ℝ)) * ∑ j ∈ Finset.range d, g ((j : ℝ) / d) =
      ∑ j ∈ Finset.range d, ∫ _t in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), g ((j : ℝ) / d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : (((j + 1 : ℕ) : ℝ) / d) - ((j : ℝ) / d) = 1 / (d : ℝ) := by
      push_cast
      ring
    rw [hlen, mul_comm]
  rw [Real.dist_eq, hsum_const, hsplit, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range d,
      ‖(∫ _t in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), g ((j : ℝ) / d)) -
          ∫ t in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), g t‖ ≤
        (ε / 2) * (1 / (d : ℝ)) := by
    intro j hj
    have hj_lt : j < d := Finset.mem_range.mp hj
    have hle_ep : (j : ℝ) / d ≤ ((j + 1 : ℕ) : ℝ) / d :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hd_pos.le
    have hint1 : IntervalIntegrable (fun _ ↦ g ((j : ℝ) / d)) MeasureTheory.volume
        ((j : ℝ) / d) (((j + 1 : ℕ) : ℝ) / d) := intervalIntegrable_const
    have hint2 : IntervalIntegrable g MeasureTheory.volume
        ((j : ℝ) / d) (((j + 1 : ℕ) : ℝ) / d) := by
      refine hint_g.mono_set ?_
      rw [Set.uIcc_of_le hle_ep, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc
        (div_nonneg (Nat.cast_nonneg _) hd_pos.le)
        (div_le_one_of_le₀ (Nat.cast_le.mpr hj_lt) hd_pos.le)
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hbd : ∀ t ∈ Set.uIoc ((j : ℝ) / d) (((j + 1 : ℕ) : ℝ) / d),
        ‖g ((j : ℝ) / d) - g t‖ ≤ ε / 2 := by
      intro t ht
      rw [Set.uIoc_of_le hle_ep] at ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hd_pos.le) ht.1.le,
          le_trans ht.2 (div_le_one_of_le₀ (Nat.cast_le.mpr hj_lt) hd_pos.le)⟩
      have hj_icc : (j : ℝ) / d ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hd_pos.le,
          div_le_one_of_le₀ (Nat.cast_le.mpr hj_lt.le) hd_pos.le⟩
      have hdist : dist ((j : ℝ) / d) t < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.1), neg_sub]
        have hlen : (((j + 1 : ℕ) : ℝ) / d) - ((j : ℝ) / d) = 1 / (d : ℝ) := by
          push_cast
          ring
        linarith [ht.2]
      exact (hδ ((j : ℝ) / d) hj_icc t ht_icc hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |(((j + 1 : ℕ) : ℝ) / d) - ((j : ℝ) / d)| = 1 / (d : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hle_ep)]
      push_cast
      ring
    rwa [hlen] at hnorm
  calc
    ‖∑ j ∈ Finset.range d,
        ((∫ _t in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), g ((j : ℝ) / d)) -
          ∫ t in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), g t)‖
        ≤ ∑ j ∈ Finset.range d,
            ‖(∫ _t in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), g ((j : ℝ) / d)) -
              ∫ t in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), g t‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range d, (ε / 2) * (1 / (d : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
    _ < ε := half_lt_self hε

private theorem tendsto_approx_sum_sqrt {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto
      (fun d : ℕ ↦
        (1 / (d : ℝ)) *
          ∑ j ∈ Finset.range (d + 1),
            Real.sqrt
              ((((Nat.factorial (m - 1) : ℝ) *
                  (Nat.choose (j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1))) *
               (((Nat.factorial (m - 1) : ℝ) *
                  (Nat.choose (d - j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1)))))
      Filter.atTop
      (nhds (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ (((m : ℝ) - 1) / 2))) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (p.1 ^ (m - 1) * p.2 ^ (m - 1))
  let g : ℝ → ℝ := fun t ↦ (t * (1 - t)) ^ (((m : ℝ) - 1) / 2)
  have hf_cont : Continuous f :=
    Real.continuous_sqrt.comp ((continuous_fst.pow (m - 1)).mul (continuous_snd.pow (m - 1)))
  have hf_unif : UniformContinuousOn f (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf_cont.continuousOn
  have hg_cont : Continuous g := by
    have hexp : 0 ≤ ((m : ℝ) - 1) / 2 := by
      have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    exact (continuous_id.mul (continuous_const.sub continuous_id)).rpow_const
      fun _ ↦ Or.inr hexp
  have hfg_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (t, 1 - t) = g t := by
    intro t ⟨ht0, ht1⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    dsimp only [f, g]
    rw [← mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (t * (1 - t)) (m - 1),
      ← Real.rpow_mul (mul_nonneg ht0 h1t)]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hriem : Filter.Tendsto
      (fun d : ℕ ↦ (1 / (d : ℝ)) * ∑ j ∈ Finset.range d, g ((j : ℝ) / (d : ℝ)))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ (((m : ℝ) - 1) / 2))) :=
    tendsto_riemann_sum_continuous hg_cont.continuousOn
  let A : ℕ → ℝ := fun d ↦
    (1 / (d : ℝ)) *
      ∑ j ∈ Finset.range (d + 1),
        Real.sqrt
          ((((Nat.factorial (m - 1) : ℝ) *
              (Nat.choose (j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1))) *
           (((Nat.factorial (m - 1) : ℝ) *
              (Nat.choose (d - j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1))))
  let B : ℕ → ℝ := fun d ↦
    (1 / (d : ℝ)) * ∑ j ∈ Finset.range d, g ((j : ℝ) / (d : ℝ))
  have hdiff_zero : Filter.Tendsto (fun d ↦ A d - B d) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hf_unif (ε / 2) (half_pos hε)
    obtain ⟨D1, hD1⟩ := exists_nat_gt ((m : ℝ) / δ)
    obtain ⟨D2, hD2⟩ := exists_nat_gt (2 * f (2, 2) / ε)
    refine ⟨max (max D1 D2) m, fun d hd ↦ ?_⟩
    have hm_le_d : m ≤ d := le_trans (le_max_right _ _) hd
    have hD1_le_d : D1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
    have hD2_le_d : D2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hmd_le1 : (m : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hm_le_d) hd_pos.le
    have hterm_le : ∀ j ≤ d,
        f ((j : ℝ) / d, 1 - (j : ℝ) / d) ≤
          Real.sqrt
            ((((Nat.factorial (m - 1) : ℝ) *
                (Nat.choose (j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1))) *
             (((Nat.factorial (m - 1) : ℝ) *
                (Nat.choose (d - j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1)))) ∧
        Real.sqrt
            ((((Nat.factorial (m - 1) : ℝ) *
                (Nat.choose (j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1))) *
             (((Nat.factorial (m - 1) : ℝ) *
                (Nat.choose (d - j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1)))) ≤
          f ((j : ℝ) / d + (m : ℝ) / d, 1 - (j : ℝ) / d + (m : ℝ) / d) := by
      intro j hj
      have hj1 := rpow_le_factorial_mul_choose j (m - 1)
      have hj2 := rpow_le_factorial_mul_choose (d - j) (m - 1)
      have hidx1 : j + (m - 1) = j + m - 1 := by omega
      have hidx2 : d - j + (m - 1) = d - j + m - 1 := by omega
      rw [hidx1] at hj1
      rw [hidx2] at hj2
      have hdj_eq : ((d - j : ℕ) : ℝ) / (d : ℝ) = 1 - (j : ℝ) / (d : ℝ) := by
        rw [Nat.cast_sub hj, sub_div, div_self hd_pos.ne']
      have ha_lo : ((j : ℝ) / d) ^ (m - 1) ≤
          (Nat.factorial (m - 1) : ℝ) *
            (Nat.choose (j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1) := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right hj1.1 (by positivity)
      have ha_hi :
          (Nat.factorial (m - 1) : ℝ) *
              (Nat.choose (j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1) ≤
            ((j : ℝ) / d + (m : ℝ) / d) ^ (m - 1) := by
        have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        have hsum_le : ((j : ℝ) + ((m - 1 : ℕ) : ℝ)) ^ (m - 1) ≤ ((j : ℝ) + m) ^ (m - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        have hadd : (j : ℝ) / d + (m : ℝ) / d = ((j : ℝ) + m) / d := by ring
        rw [hadd, div_pow]
        exact div_le_div_of_nonneg_right (le_trans hj1.2 hsum_le) (by positivity)
      have hb_lo : (1 - (j : ℝ) / d) ^ (m - 1) ≤
          (Nat.factorial (m - 1) : ℝ) *
            (Nat.choose (d - j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1) := by
        rw [← hdj_eq, div_pow]
        exact div_le_div_of_nonneg_right hj2.1 (by positivity)
      have hb_hi :
          (Nat.factorial (m - 1) : ℝ) *
              (Nat.choose (d - j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1) ≤
            (1 - (j : ℝ) / d + (m : ℝ) / d) ^ (m - 1) := by
        have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        have hsum_le :
            (((d - j : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ)) ^ (m - 1) ≤
              (((d - j : ℕ) : ℝ) + m) ^ (m - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        have hadd : 1 - (j : ℝ) / d + (m : ℝ) / d = (((d - j : ℕ) : ℝ) + m) / d := by
          rw [← hdj_eq]
          ring
        rw [hadd, div_pow]
        exact div_le_div_of_nonneg_right (le_trans hj2.2 hsum_le) (by positivity)
      have h1jd_nonneg : 0 ≤ 1 - (j : ℝ) / d := by
        rw [← hdj_eq]
        positivity
      constructor
      · exact Real.sqrt_le_sqrt (mul_le_mul ha_lo hb_lo (by positivity) (by positivity))
      · exact Real.sqrt_le_sqrt
          (mul_le_mul ha_hi hb_hi (by positivity) (pow_nonneg (by positivity) _))
    have hdiff_nonneg : 0 ≤ A d - B d := by
      dsimp only [A, B]
      rw [← mul_sub]
      refine mul_nonneg (by positivity) ?_
      rw [Finset.sum_range_succ, add_sub_right_comm]
      refine add_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun j hj ↦ ?_)) (Real.sqrt_nonneg _)
      have hj_le : j ≤ d := (Finset.mem_range.mp hj).le
      have hj_icc : (j : ℝ) / d ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hd_pos.le,
          div_le_one_of_le₀ (Nat.cast_le.mpr hj_le) hd_pos.le⟩
      rw [← hfg_eq _ hj_icc]
      exact (hterm_le j hj_le).1
    have hdist_pt : ∀ j ≤ d,
        f ((j : ℝ) / d + (m : ℝ) / d, 1 - (j : ℝ) / d + (m : ℝ) / d) -
          f ((j : ℝ) / d, 1 - (j : ℝ) / d) < ε / 2 := by
      intro j hj
      have hjd0 : 0 ≤ (j : ℝ) / d := by positivity
      have hjd1 : (j : ℝ) / d ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hj) hd_pos.le
      have hmd0 : 0 ≤ (m : ℝ) / d := by positivity
      have hp1 : ((j : ℝ) / d, 1 - (j : ℝ) / d) ∈ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2 := by
        rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
        dsimp only
        exact ⟨⟨hjd0, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hp2 : ((j : ℝ) / d + (m : ℝ) / d, 1 - (j : ℝ) / d + (m : ℝ) / d) ∈
          Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2 := by
        rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
        dsimp only
        exact ⟨⟨by positivity, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hdist_lt :
          dist ((j : ℝ) / d + (m : ℝ) / d, 1 - (j : ℝ) / d + (m : ℝ) / d)
            ((j : ℝ) / d, 1 - (j : ℝ) / d) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        have hmd_lt : (m : ℝ) / (d : ℝ) < δ := by
          have h1 : (m : ℝ) / δ < d := lt_of_lt_of_le hD1 (Nat.cast_le.mpr hD1_le_d)
          rw [div_lt_iff₀ hδ_pos] at h1
          rw [div_lt_iff₀ hd_pos]
          linarith
        have h1 : dist ((j : ℝ) / d + (m : ℝ) / d) ((j : ℝ) / d) < δ := by
          rw [Real.dist_eq, show (j : ℝ) / d + (m : ℝ) / d - (j : ℝ) / d = (m : ℝ) / d by ring,
            abs_of_nonneg (by positivity)]
          exact hmd_lt
        have h2 : dist (1 - (j : ℝ) / d + (m : ℝ) / d) (1 - (j : ℝ) / d) < δ := by
          rw [Real.dist_eq,
            show 1 - (j : ℝ) / d + (m : ℝ) / d - (1 - (j : ℝ) / d) = (m : ℝ) / d by ring,
            abs_of_nonneg (by positivity)]
          exact hmd_lt
        exact ⟨h1, h2⟩
      exact lt_of_le_of_lt (le_abs_self _) (hδ _ hp2 _ hp1 hdist_lt)
    have hlast_le :
        Real.sqrt
            ((((Nat.factorial (m - 1) : ℝ) *
                (Nat.choose (d + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1))) *
             (((Nat.factorial (m - 1) : ℝ) *
                (Nat.choose (d - d + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1)))) ≤
          f (2, 2) := by
      refine le_trans (hterm_le d le_rfl).2 ?_
      dsimp only [f]
      have hd1 : (d : ℝ) / d + (m : ℝ) / d ≤ 2 := by rw [div_self hd_pos.ne']; linarith
      have hd2 : 1 - (d : ℝ) / d + (m : ℝ) / d ≤ 2 := by rw [div_self hd_pos.ne']; linarith
      have hd2_nonneg : 0 ≤ 1 - (d : ℝ) / d + (m : ℝ) / d := by
        have hmd0 : (0 : ℝ) ≤ (m : ℝ) / d := by positivity
        rw [div_self hd_pos.ne']
        linarith
      exact Real.sqrt_le_sqrt
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hd1 _)
          (pow_le_pow_left₀ hd2_nonneg hd2 _) (by positivity) (by positivity))
    have hdiff_lt : A d - B d < ε := by
      have hsum_ub :
          ∑ j ∈ Finset.range (d + 1),
              Real.sqrt
                ((((Nat.factorial (m - 1) : ℝ) *
                    (Nat.choose (j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1))) *
                 (((Nat.factorial (m - 1) : ℝ) *
                    (Nat.choose (d - j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1)))) -
            ∑ j ∈ Finset.range d, g ((j : ℝ) / (d : ℝ)) ≤
            (d : ℝ) * (ε / 2) + f (2, 2) := by
        rw [Finset.sum_range_succ, add_sub_right_comm]
        have h1 :
            ∑ j ∈ Finset.range d,
                Real.sqrt
                  ((((Nat.factorial (m - 1) : ℝ) *
                      (Nat.choose (j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1))) *
                   (((Nat.factorial (m - 1) : ℝ) *
                      (Nat.choose (d - j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1)))) -
              ∑ j ∈ Finset.range d, g ((j : ℝ) / (d : ℝ)) ≤
              ∑ _j ∈ Finset.range d, (ε / 2) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ d := (Finset.mem_range.mp hj).le
          have hj_icc : (j : ℝ) / d ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (Nat.cast_nonneg _) hd_pos.le,
              div_le_one_of_le₀ (Nat.cast_le.mpr hj_le) hd_pos.le⟩
          rw [← hfg_eq _ hj_icc]
          linarith [(hterm_le j hj_le).2, hdist_pt j hj_le]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
        exact add_le_add h1 hlast_le
      have hf22_lt : (1 / (d : ℝ)) * f (2, 2) < ε / 2 := by
        have h2 : 2 * f (2, 2) / ε < d := lt_of_lt_of_le hD2 (Nat.cast_le.mpr hD2_le_d)
        rw [div_lt_iff₀ hε] at h2
        rw [one_div, inv_mul_lt_iff₀ hd_pos]
        linarith
      calc
        A d - B d
            = (1 / (d : ℝ)) *
                (∑ j ∈ Finset.range (d + 1),
                    Real.sqrt
                      ((((Nat.factorial (m - 1) : ℝ) *
                          (Nat.choose (j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1))) *
                       (((Nat.factorial (m - 1) : ℝ) *
                          (Nat.choose (d - j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1)))) -
                  ∑ j ∈ Finset.range d, g ((j : ℝ) / (d : ℝ))) := by
              dsimp only [A, B]; ring
        _ ≤ (1 / (d : ℝ)) * ((d : ℝ) * (ε / 2) + f (2, 2)) :=
            mul_le_mul_of_nonneg_left hsum_ub (by positivity)
        _ = ε / 2 + (1 / (d : ℝ)) * f (2, 2) := by
            rw [mul_add, ← mul_assoc, one_div_mul_cancel hd_pos.ne', one_mul]
        _ < ε := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nonneg]
    exact hdiff_lt
  have hsum_tend := hdiff_zero.add hriem
  rw [zero_add] at hsum_tend
  exact hsum_tend.congr' (Filter.Eventually.of_forall fun d ↦ by dsimp only [A, B]; ring)

private theorem tendsto_pow_div_factorial_div_choose (m : ℕ) :
    Filter.Tendsto
      (fun d : ℕ ↦ ((d : ℝ) ^ m / (Nat.factorial m : ℝ)) / (Nat.choose (d + m) m : ℝ))
      Filter.atTop (nhds 1) := by
  have hratio : Filter.Tendsto
      (fun d : ℕ ↦ (Nat.factorial m : ℝ) * (Nat.choose (d + m) m : ℝ) / (d : ℝ) ^ m)
      Filter.atTop (nhds 1) := by
    have hupper : Filter.Tendsto (fun d : ℕ ↦ (1 + (m : ℝ) / (d : ℝ)) ^ m)
        Filter.atTop (nhds ((1 + 0) ^ m)) := by
      refine Filter.Tendsto.pow ?_ m
      exact tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero, one_pow] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      rw [one_le_div (pow_pos hd_pos m)]
      exact (rpow_le_factorial_mul_choose d m).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      rw [div_le_iff₀ (pow_pos hd_pos m)]
      calc
        (Nat.factorial m : ℝ) * (Nat.choose (d + m) m : ℝ) ≤ (d + m : ℝ) ^ m :=
            (rpow_le_factorial_mul_choose d m).2
        _ = (1 + (m : ℝ) / (d : ℝ)) ^ m * (d : ℝ) ^ m := by
            rw [← mul_pow]
            congr 1
            field_simp
  have hinv := (continuousAt_inv₀ one_ne_zero).tendsto.comp hratio
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hch_ne : (Nat.choose (d + m) m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left m d)).ne'
  dsimp only [Function.comp_def]
  field_simp

/-- **Riemann-sum convergence (`eq:riemann`)**: for $m \ge 2$,
$\left(\sum_{j=0}^d \sqrt{h_j h_{d-j}}\right) / D_d \to 1 / C_m$ as $d \to \infty$. -/
theorem tendsto_sum_sqrt_choose_div_choose {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto
      (fun d : ℕ ↦
        (∑ j ∈ Finset.range (d + 1),
          Real.sqrt ((Nat.choose (j + m - 1) (m - 1) : ℝ) *
            (Nat.choose (d - j + m - 1) (m - 1) : ℝ))) /
          (Nat.choose (d + m) m : ℝ))
      Filter.atTop (nhds (1 / gammaBoundConst m)) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hbeta : (m : ℝ) * (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ (((m : ℝ) - 1) / 2)) =
      1 / gammaBoundConst m := by
    have ha : (0 : ℝ) < ((m : ℝ) + 1) / 2 := by positivity
    have hint := TauCeti.integral_rpow_mul_one_sub_rpow ha ha
    have hfun : Set.EqOn
        (fun t : ℝ ↦ t ^ (((m : ℝ) + 1) / 2 - 1) * (1 - t) ^ (((m : ℝ) + 1) / 2 - 1))
        (fun t : ℝ ↦ (t * (1 - t)) ^ (((m : ℝ) - 1) / 2)) (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hexp : ((m : ℝ) + 1) / 2 - 1 = ((m : ℝ) - 1) / 2 := by ring
      dsimp only
      rw [hexp, ← Real.mul_rpow ht.1 h1t]
    rw [← intervalIntegral.integral_congr hfun, hint]
    rw [ProbabilityTheory.beta, gammaBoundConst_apply]
    have hadd : ((m : ℝ) + 1) / 2 + ((m : ℝ) + 1) / 2 = (m : ℝ) + 1 := by ring
    rw [hadd, Real.Gamma_add_one hm_pos.ne']
    have hmG : Real.Gamma (m : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
    have hhalfG : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    field_simp
  have hprod := (tendsto_pow_div_factorial_div_choose m).mul
    ((tendsto_const_nhds (x := (m : ℝ))).mul (tendsto_approx_sum_sqrt hm))
  rw [one_mul, hbeta] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hfact_m : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
    have hnat : Nat.factorial m = m * Nat.factorial (m - 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hk, Nat.factorial_succ, Nat.succ_sub_one]
    exact_mod_cast hnat
  have hpow_m : (d : ℝ) ^ m = (d : ℝ) * (d : ℝ) ^ (m - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hk, pow_succ', Nat.succ_sub_one]
  have hsum_eq :
      ∑ j ∈ Finset.range (d + 1),
          Real.sqrt
            ((((Nat.factorial (m - 1) : ℝ) *
                (Nat.choose (j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1))) *
             (((Nat.factorial (m - 1) : ℝ) *
                (Nat.choose (d - j + m - 1) (m - 1) : ℝ) / (d : ℝ) ^ (m - 1)))) =
        ((Nat.factorial (m - 1) : ℝ) / (d : ℝ) ^ (m - 1)) *
          ∑ j ∈ Finset.range (d + 1),
            Real.sqrt ((Nat.choose (j + m - 1) (m - 1) : ℝ) *
              (Nat.choose (d - j + m - 1) (m - 1) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : 0 ≤ ((Nat.factorial (m - 1) : ℝ) / (d : ℝ) ^ (m - 1)) := by positivity
    rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    ring
  rw [hsum_eq, hfact_m, hpow_m]
  have hdn : (d : ℝ) ^ (m - 1) ≠ 0 := by positivity
  have hmn : (Nat.factorial (m - 1) : ℝ) ≠ 0 := by positivity
  field_simp

end RiemannLimit

/-! ### Three-Generator Single-Pairing Remark (`rem:singlepairing`) -/

section SinglePairingRemark

/-- **Three-generator single-pairing upper bound (`rem:singlepairing`)**: for $d \ge 1$ and
$T_d = \mathbb{F}[x,y,z]/(x,y,z)^{2d}$, $g_{\mathbb{F}}(T_d) \le 2\binom{d+2}{3}$. -/
theorem maxPairingRank_truncatedMvPoly_fin3_le (F : Type*) [Field F] {d : ℕ} (hd : 1 ≤ d) :
    maxPairingRank F (truncatedMvPoly 3 F (2 * d - 1)) ≤ 2 * Nat.choose (d + 2) 3 := by
  let R := truncatedMvPoly 3 F (2 * d - 1)
  let J : Submodule F R := degGeSub 3 F (2 * d - 1) d
  have hmul : ∀ u ∈ J, ∀ y ∈ J, u * y = 0 := fun u hu y hy ↦
    degGeSub_mul_eq_zero (by omega) hu hy
  have hquot_fin : Module.finrank F (R ⧸ J) = Nat.choose (d + 2) 3 := by
    let π := (Ideal.Quotient.mkₐ F (truncatedMvPolyIdeal 3 F (2 * d - 1))).toLinearMap
    let φ : MvPolynomial (Fin 3) F →ₗ[F] (R ⧸ J) := J.mkQ.comp π
    have hsurj : Function.Surjective φ :=
      (Submodule.mkQ_surjective J).comp (Ideal.Quotient.mkₐ_surjective F _)
    have hker : LinearMap.ker φ = (truncatedMvPolyIdeal 3 F (d - 1)).restrictScalars F := by
      ext p
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      change π p ∈ J ↔ p ∈ truncatedMvPolyIdeal 3 F (d - 1)
      rw [mem_truncatedMvPolyIdeal_iff]
      have hsub : (d - 1) + 1 = d := by omega
      rw [hsub]
      constructor
      · rintro ⟨q, hq, hqp⟩ s hs
        by_contra hlt
        have hdiff : q - p ∈ truncatedMvPolyIdeal 3 F (2 * d - 1) := Ideal.Quotient.eq.mp hqp
        have hdeg := (mem_truncatedMvPolyIdeal_iff (q - p)).mp hdiff
        have hqs : s ∉ q.support := fun hmem ↦ by have := hq s hmem; omega
        have hdqs : s ∉ (q - p).support := fun hmem ↦ by have := hdeg s hmem; omega
        have h0 : (q - p).coeff s = 0 := MvPolynomial.notMem_support_iff.mp hdqs
        have hq0 : q.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hqs
        have hsub_c : (q - p).coeff s = q.coeff s - p.coeff s :=
          map_sub (MvPolynomial.coeffAddMonoidHom s) q p
        rw [hsub_c, hq0, zero_sub, neg_eq_zero] at h0
        exact MvPolynomial.mem_support_iff.mp hs h0
      · intro hp
        exact ⟨p, hp, rfl⟩
    have heq : truncatedMvPoly 3 F (d - 1) ≃ₗ[F] (R ⧸ J) :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans
        ((LinearMap.quotKerEquivRange φ).trans
          (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj)))
    rw [← heq.finrank_eq, finrank_truncatedMvPoly, show d - 1 + 3 = d + 2 by omega]
  obtain ⟨lam, hmax⟩ := exists_pairing_finrank_eq_maxPairingRank (F := F) (R := R)
  let f := mulPairing F R lam
  have hmax_f : Module.finrank F (LinearMap.range f) = maxPairingRank F R := hmax
  have hJ_map : J.map f ≤ J.dualAnnihilator := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    rw [mulPairing_apply, hmul u hu y hy, map_zero]
  have hker_le : Module.finrank F (LinearMap.ker (f.domRestrict J)) ≤
      Module.finrank F (LinearMap.ker f) := by
    let ιker : LinearMap.ker (f.domRestrict J) →ₗ[F] LinearMap.ker f :=
      { toFun := fun ⟨k, hk⟩ ↦ ⟨k.1, hk⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hιker_inj : Function.Injective ιker := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker f ↦ z.1) h))
    exact LinearMap.finrank_le_finrank_of_injective hιker_inj
  have hrank_J : Module.finrank F (LinearMap.range (f.domRestrict J)) =
      Module.finrank F (J.map f) := by
    refine LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ ?_)
    ext w
    simp [Submodule.mem_map]
  have hrk_full := LinearMap.finrank_range_add_finrank_ker f
  rw [hmax_f] at hrk_full
  have hrk_J : Module.finrank F (J.map f) +
      Module.finrank F (LinearMap.ker (f.domRestrict J)) = Module.finrank F J := by
    simpa only [hrank_J] using LinearMap.finrank_range_add_finrank_ker (f.domRestrict J)
  have hquot_add := Submodule.finrank_quotient_add_finrank J
  rw [hquot_fin] at hquot_add
  have hdual_add := Subspace.finrank_add_finrank_dualAnnihilator_eq J
  have hmap_le := Submodule.finrank_mono hJ_map
  change maxPairingRank F R ≤ 2 * Nat.choose (d + 2) 3
  omega

/-- **Three-generator single-pairing ratio bound (`rem:singlepairing`)**: for $d \ge 1$ and
$T_d = \mathbb{F}[x,y,z]/(x,y,z)^{2d}$,
$\dim_{\mathbb{F}} T_d / g_{\mathbb{F}}(T_d) \ge 4 - 6/(d+2)$. -/
theorem finrank_div_maxPairingRank_truncatedMvPoly_fin3_ge (F : Type*) [Field F] {d : ℕ}
    (hd : 1 ≤ d) :
    4 - 6 / ((d : ℝ) + 2) ≤
      (Module.finrank F (truncatedMvPoly 3 F (2 * d - 1)) : ℝ) /
        (maxPairingRank F (truncatedMvPoly 3 F (2 * d - 1)) : ℝ) := by
  have hle_rank : (maxPairingRank F (truncatedMvPoly 3 F (2 * d - 1)) : ℝ) ≤
      2 * (Nat.choose (d + 2) 3 : ℝ) := by
    exact_mod_cast maxPairingRank_truncatedMvPoly_fin3_le F hd
  have hpos_rank : (0 : ℝ) < (maxPairingRank F (truncatedMvPoly 3 F (2 * d - 1)) : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxPairingRank (F := F) (R := truncatedMvPoly 3 F (2 * d - 1)))
  have hfin : Module.finrank F (truncatedMvPoly 3 F (2 * d - 1)) = Nat.choose (2 * d + 2) 3 := by
    rw [finrank_truncatedMvPoly, show 2 * d - 1 + 3 = 2 * d + 2 by omega]
  rw [hfin]
  have hid1 : 6 * Nat.choose (d + 2) 3 = (d + 2) * (d + 1) * d := by
    have h := factorial_mul_choose_add (d - 1) 3
    rw [show d - 1 + 3 = d + 2 by omega, show Nat.factorial 3 = 6 by decide] at h
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
    rw [show d - 1 + 1 = d by omega, show d - 1 + 2 + 1 = d + 2 by omega] at h
    rw [h]
    ring
  have hid2 : 6 * Nat.choose (2 * d + 2) 3 = (2 * d + 2) * (2 * d + 1) * (2 * d) := by
    have h := factorial_mul_choose_add (2 * d - 1) 3
    rw [show 2 * d - 1 + 3 = 2 * d + 2 by omega, show Nat.factorial 3 = 6 by decide] at h
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
    rw [show 2 * d - 1 + 1 = 2 * d by omega, show 2 * d - 1 + 2 + 1 = 2 * d + 2 by omega] at h
    rw [h]
    ring
  have hid1R : 6 * (Nat.choose (d + 2) 3 : ℝ) = ((d : ℝ) + 2) * ((d : ℝ) + 1) * (d : ℝ) := by
    exact_mod_cast hid1
  have hid2R : 6 * (Nat.choose (2 * d + 2) 3 : ℝ) =
      (2 * (d : ℝ) + 2) * (2 * (d : ℝ) + 1) * (2 * (d : ℝ)) := by
    exact_mod_cast hid2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hch_pos_nat : 0 < Nat.choose (d + 2) 3 := Nat.choose_pos (by omega)
  have hch_pos : (0 : ℝ) < 2 * (Nat.choose (d + 2) 3 : ℝ) := by
    have : (0 : ℝ) < Nat.choose (d + 2) 3 := Nat.cast_pos.mpr hch_pos_nat
    positivity
  have hratio : 4 - 6 / ((d : ℝ) + 2) =
      (Nat.choose (2 * d + 2) 3 : ℝ) / (2 * (Nat.choose (d + 2) 3 : ℝ)) := by
    have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hch_ne : (Nat.choose (d + 2) 3 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hch_pos_nat).ne'
    rw [eq_div_iff (by positivity)]
    calc
      (4 - 6 / ((d : ℝ) + 2)) * (2 * (Nat.choose (d + 2) 3 : ℝ))
          = ((4 * (d : ℝ) + 2) / ((d : ℝ) + 2)) * (2 * (Nat.choose (d + 2) 3 : ℝ)) := by
            congr 1
            field_simp
            ring
      _ = ((4 * (d : ℝ) + 2) / ((d : ℝ) + 2)) *
            (2 * (((d : ℝ) + 2) * ((d : ℝ) + 1) * (d : ℝ) / 6)) := by
            rw [← hid1R]
            ring
      _ = ((2 * (d : ℝ) + 2) * (2 * (d : ℝ) + 1) * (2 * (d : ℝ))) / 6 := by
            field_simp
            ring
      _ = (Nat.choose (2 * d + 2) 3 : ℝ) := by
            rw [← hid2R]
            ring
  rw [hratio]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos_rank hle_rank

end SinglePairingRemark

end Papers.arxiv_2611_11550
