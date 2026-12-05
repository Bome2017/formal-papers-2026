module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bhat, Enrico Carlini,
   Shreedevi K. Masuti, Ronnie Sebastian, "Waring rank of certain complete intersection forms",
   arXiv:2610.18346 (v1), https://arxiv.org/abs/2610.18346. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18346.CompleteIntersectionRank

import PaperLib.RingTheory.Regular.Permutability
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Binary Apolar Complete-Intersection Generators

Section 4.2 of Bhat–Carlini–Masuti–Sebastian (`arXiv:2610.18346v1`): existence of homogeneous
complete-intersection generators for the apolar annihilator of any nonzero binary form over a
field of characteristic zero, together with linear-factor divisibility over algebraically
closed fields.

## Main declarations

* `Papers.«arxiv-2610.18346».isRegular_fin2_of_coprime`,
  `Papers.«arxiv-2610.18346».isHomogeneous_of_dvd`,
  `Papers.«arxiv-2610.18346».exists_generators_apolarAnnihilator_binary`,
  `Papers.«arxiv-2610.18346».linearForm_dvd_of_eval_eq_zero`,
  `Papers.«arxiv-2610.18346».exists_linearForm_dvd_fin2`.

## Source correspondence

* `main.tex` (`arXiv:2610.18346v1`), Section 4.2:
  * Supporting binary regular-sequence and linear-factor lemmas for `\label{lem:binary}`
    (lines 431–448): `isRegular_fin2_of_coprime`, `isHomogeneous_of_dvd`,
    `exists_generators_apolarAnnihilator_binary`, `linearForm_dvd_of_eval_eq_zero`,
    `exists_linearForm_dvd_fin2`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18346

open MvPolynomial Finset RingTheory.Sequence

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Regularity and homogeneity of binary divisors -/

section BinaryDivisorHelpers

/-- Two nonzero homogeneous bivariate forms `g₀, g₁` of positive degrees with no common
irreducible factor form a regular sequence `[g₀, g₁]` in `K[X_0, X_1]`. -/
theorem isRegular_fin2_of_coprime {K : Type*} [Field K]
    {g₀ g₁ : MvPolynomial (Fin 2) K} {d₀ d₁ : ℕ}
    (hg₀ : g₀.IsHomogeneous d₀) (hg₁ : g₁.IsHomogeneous d₁)
    (hd₀ : 1 ≤ d₀) (hd₁ : 1 ≤ d₁) (hg₀_ne : g₀ ≠ 0)
    (hcop : ∀ p : MvPolynomial (Fin 2) K, Irreducible p → p ∣ g₀ → p ∣ g₁ → False) :
    IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁] := by
  let 𝒜 := homogeneousSubmodule (Fin 2) K
  have hpos : ∀ r ∈ [g₀, g₁], ∃ d ≥ 1, r ∈ 𝒜 d := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨d₀, hd₀, hg₀⟩
    · exact ⟨d₁, hd₁, hg₁⟩
  refine (isRegular_iff_isWeaklyRegular_of_gradedRing 𝒜 hpos).mpr ?_
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨fun a b h ↦ mul_left_cancel₀ hg₀_ne h, ?_⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  have hmem : ∀ x : MvPolynomial (Fin 2) K,
      open Pointwise in
      x ∈ g₀ • (⊤ : Submodule (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) ↔ g₀ ∣ x := by
    intro x
    open Pointwise in
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and, dvd_def]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩⟩
  simp only [hmem]
  intro p ⟨q, hq⟩
  exact UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors
    (a := g₀) (b := g₁) (c := p) hg₀_ne (fun hr1 hr0 hr ↦ hcop _ hr.irreducible hr1 hr0)
    ⟨q, by rw [← smul_eq_mul, hq]⟩

/-- Any divisor `g` of a nonzero homogeneous polynomial `f` of degree `d` over a field `K` is
homogeneous of some degree `dg ≤ d`. -/
theorem isHomogeneous_of_dvd {K : Type*} [Field K] {σ : Type*}
    {f g : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (hf_ne : f ≠ 0) (hfg : g ∣ f) :
    ∃ dg ≤ d, g.IsHomogeneous dg := by
  obtain ⟨u, rfl⟩ := hfg
  have hg_hom := IsHomogeneous.of_mul_left hf (right_ne_zero_of_mul hf_ne)
  have hu_hom := IsHomogeneous.of_mul_right hf (left_ne_zero_of_mul hf_ne)
  have hdeg := (hg_hom.mul hu_hom).inj_right hf hf_ne
  exact ⟨g.totalDegree, by omega, hg_hom⟩

end BinaryDivisorHelpers

/-! ### 2. Existence of complete-intersection generators for binary apolar annihilators -/

section BinaryAnnihilatorExistence

variable {K : Type*} [Field K]

private lemma finrank_homogeneousSubmodule_finTwo (k : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin 2) K k) = k + 1 := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose]
  simp [Nat.multichoose_eq, add_comm 1 k]

private noncomputable def diffOpHomog {σ : Type*} (F : MvPolynomial σ K) {d : ℕ}
    (hF : F.IsHomogeneous d) (k : ℕ) (hk : k ≤ d) :
    homogeneousSubmodule σ K k →ₗ[K] homogeneousSubmodule σ K (d - k) where
  toFun g := ⟨diffOp g.1 F, isHomogeneous_diffOp ((mem_homogeneousSubmodule k g.1).mp g.2) hF hk⟩
  map_add' g₁ g₂ := Subtype.ext (by simp)
  map_smul' c g := Subtype.ext (by simp)

private noncomputable def annHomog {σ : Type*} (F : MvPolynomial σ K) (k : ℕ) :
    Submodule K (homogeneousSubmodule σ K k) :=
  LinearMap.ker
    ({ toFun := fun g : homogeneousSubmodule σ K k ↦ (diffOp g.1 F : MvPolynomial σ K)
       map_add' := fun g₁ g₂ ↦ by simp
       map_smul' := fun c g ↦ by simp } :
      homogeneousSubmodule σ K k →ₗ[K] MvPolynomial σ K)

private lemma mem_annHomog_iff {σ : Type*} {F : MvPolynomial σ K} {k : ℕ}
    (g : homogeneousSubmodule σ K k) :
    g ∈ annHomog F k ↔ g.1 ∈ apolarAnnihilator F :=
  Iff.rfl

private lemma finrank_range_add_finrank_ker_of_fin {V W : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V := by
  rw [← (LinearMap.quotKerEquivRange f).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)

private lemma finrank_annHomog_finTwo_ge {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (k : ℕ) (hk : k ≤ d) :
    (k + 1) - (d - k + 1) ≤ Module.finrank K (annHomog F k) := by
  have hker : annHomog F k = LinearMap.ker (diffOpHomog F hF k hk) := by
    ext g; simp [annHomog, diffOpHomog, Subtype.ext_iff]
  rw [hker]
  have hrk := finrank_range_add_finrank_ker_of_fin (diffOpHomog F hF k hk)
  have hle : Module.finrank K (LinearMap.range (diffOpHomog F hF k hk)) ≤
      Module.finrank K (homogeneousSubmodule (Fin 2) K (d - k)) :=
    Submodule.finrank_le _
  rw [finrank_homogeneousSubmodule_finTwo] at hrk hle
  omega

private lemma fischerBilin_monomial_eq {σ : Type*} [DecidableEq σ]
    {α β : σ →₀ ℕ} (c₁ c₂ : K) :
    fischerBilin σ K (monomial α c₁) (monomial β c₂) =
      if α = β then c₁ * (multiFactorial α : K) * c₂ else 0 := by
  rw [← constantCoeff_diffOp_eq_fischerBilin, diffOp_monomial, LinearMap.smul_apply,
    LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul K, hasseDeriv_monomial,
    constantCoeff_smul, constantCoeff_smul, constantCoeff_monomial]
  by_cases hab : α = β
  · subst hab
    rw [ite_eq_left rfl]
    have hprod1 : (α.prod fun a b ↦ (α a).choose b) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Nat.choose_self (α i)
    simp [smul_eq_mul, hprod1, mul_assoc]
  · rw [ite_eq_right hab]
    by_cases hle : α ≤ β
    · have hsub_ne : β - α ≠ 0 := fun h0 ↦ hab (le_antisymm hle (tsub_eq_zero_iff_le.mp h0))
      simp [hsub_ne]
    · split_ifs with h0
      · obtain ⟨i, hi⟩ : ∃ i, ¬ α i ≤ β i := by
          by_contra! hall; exact hle hall
        have hlt : β i < α i := Nat.lt_of_not_le hi
        have hch : (α.prod fun a b ↦ (β a).choose b) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by omega))
            (Nat.choose_eq_zero_of_lt hlt)
        simp [hch]
      · simp

private lemma finrank_annHomog_finTwo_eq_of_eq_zero [CharZero K]
    {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (k : ℕ) (hk : k ≤ d)
    (hzero : ∀ m ≤ d - k, annHomog F m = ⊥) :
    Module.finrank K (annHomog F k) = (k + 1) - (d - k + 1) := by
  have hker : annHomog F k = LinearMap.ker (diffOpHomog F hF k hk) := by
    ext g; simp [annHomog, diffOpHomog, Subtype.ext_iff]
  rw [hker]
  have hrk := finrank_range_add_finrank_ker_of_fin (diffOpHomog F hF k hk)
  have hsurj : LinearMap.range (diffOpHomog F hF k hk) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    by_contra hy
    obtain ⟨φ, hφy, hφker⟩ := Submodule.exists_le_ker_of_notMem hy
    let basisIdx (i : Fin (d - k + 1)) : {s : Fin 2 →₀ ℕ // s.degree = d - k} :=
      (TauCeti.finsuppDegreeFinTwoEquiv (d - k)).symm i
    let bDK : Module.Basis {s : Fin 2 →₀ ℕ // s.degree = d - k} K
        (homogeneousSubmodule (Fin 2) K (d - k)) :=
      TauCeti.homogeneousMonomialBasis (R := K) (d - k)
    let q : MvPolynomial (Fin 2) K :=
      ∑ i : Fin (d - k + 1),
        C ((multiFactorial (basisIdx i).1 : K)⁻¹ * φ (bDK (basisIdx i))) *
          monomial (basisIdx i).1 1
    have hq_hom : q.IsHomogeneous (d - k) := by
      refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
      rw [C_mul_monomial]
      exact isHomogeneous_monomial _ (basisIdx i).2
    have hq_fisch : ∀ w : homogeneousSubmodule (Fin 2) K (d - k),
        fischerBilin (Fin 2) K q w.1 = φ w := by
      intro w
      have hw_hom : w.1.IsHomogeneous (d - k) := (mem_homogeneousSubmodule (d - k) w.1).mp w.2
      have hw_val : w.1 = ∑ i : Fin (d - k + 1),
          C (w.1.coeff (basisIdx i).1) * monomial (basisIdx i).1 1 := by
        ext β
        rw [coeff_sum]
        by_cases hdeg : β.degree = d - k
        · let i₀ : Fin (d - k + 1) := TauCeti.finsuppDegreeFinTwoEquiv (d - k) ⟨β, hdeg⟩
          have hi₀ : (basisIdx i₀).1 = β :=
            congrArg Subtype.val
              ((TauCeti.finsuppDegreeFinTwoEquiv (d - k)).symm_apply_apply ⟨β, hdeg⟩)
          rw [Finset.sum_eq_single i₀
            (fun i' _ hi' ↦ by
              rw [C_mul_monomial, coeff_monomial]
              have hne : (basisIdx i').1 ≠ β := fun h ↦
                hi' ((TauCeti.finsuppDegreeFinTwoEquiv (d - k)).symm.injective
                  (Subtype.ext (h.trans hi₀.symm)))
              simp [hne])
            (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
          rw [hi₀, C_mul_monomial, coeff_monomial]
          simp
        · rw [hw_hom.coeff_eq_zero hdeg]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [C_mul_monomial, coeff_monomial]
          have hne : (basisIdx i).1 ≠ β := fun h ↦ hdeg (h ▸ (basisIdx i).2)
          simp [hne]
      have hw_sub : w = ∑ i : Fin (d - k + 1),
          w.1.coeff (basisIdx i).1 • bDK (basisIdx i) := by
        ext1
        conv_lhs => rw [hw_val]
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [SetLike.val_smul, TauCeti.coe_homogeneousMonomialBasis, smul_eq_C_mul]
      rw [hw_val, map_sum]
      have hφ_w : φ w = ∑ i : Fin (d - k + 1),
          w.1.coeff (basisIdx i).1 * φ (bDK (basisIdx i)) := by
        conv_lhs => rw [hw_sub, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hφ_w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, LinearMap.sum_apply]
      rw [Finset.sum_eq_single i
        (fun i' _ hi' ↦ by
          rw [C_mul_monomial, C_mul_monomial, fischerBilin_monomial_eq]
          have hne : (basisIdx i').1 ≠ (basisIdx i).1 := fun h ↦
            hi' ((TauCeti.finsuppDegreeFinTwoEquiv (d - k)).symm.injective (Subtype.ext h))
          simp [hne])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]
      rw [C_mul_monomial, C_mul_monomial, fischerBilin_monomial_eq, ite_eq_left rfl]
      have hmf : (multiFactorial (basisIdx i).1 : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (multiFactorial_pos _).ne'
      simp only [mul_one]
      calc
        ((multiFactorial (basisIdx i).1 : K)⁻¹ * φ (bDK (basisIdx i))) *
            (multiFactorial (basisIdx i).1 : K) * w.1.coeff (basisIdx i).1
          = ((multiFactorial (basisIdx i).1 : K)⁻¹ * (multiFactorial (basisIdx i).1 : K)) *
              (w.1.coeff (basisIdx i).1 * φ (bDK (basisIdx i))) := by ring
        _ = w.1.coeff (basisIdx i).1 * φ (bDK (basisIdx i)) := by
            rw [inv_mul_cancel₀ hmf, one_mul]
    have hq_mem : (⟨q, (mem_homogeneousSubmodule (d - k) q).mpr hq_hom⟩ :
        homogeneousSubmodule (Fin 2) K (d - k)) ∈ annHomog F (d - k) := by
      rw [mem_annHomog_iff, mem_apolarAnnihilator_iff]
      have hdiff_hom : (diffOp q F).IsHomogeneous k := by
        have h1 := isHomogeneous_diffOp hq_hom hF (by omega)
        rwa [Nat.sub_sub_self hk] at h1
      refine eq_zero_of_forall_fischerBilin_eq_zero hdiff_hom fun p hp ↦ ?_
      let g : homogeneousSubmodule (Fin 2) K k :=
        ⟨p, (mem_homogeneousSubmodule k p).mpr hp⟩
      have hfg : fischerBilin (Fin 2) K g.1 (diffOp q F) =
          fischerBilin (Fin 2) K q (diffOp g.1 F) := by
        rw [← constantCoeff_diffOp_eq_fischerBilin, ← constantCoeff_diffOp_eq_fischerBilin,
          ← mul_apply_eq_comp, ← diffOp_mul, mul_comm, diffOp_mul, mul_apply_eq_comp]
      rw [hfg]
      have hdiff_g : (diffOpHomog F hF k hk g).1 = diffOp g.1 F := rfl
      rw [← hdiff_g, hq_fisch (diffOpHomog F hF k hk g)]
      exact hφker (LinearMap.mem_range_self _ g)
    have hq_zero : q = 0 := by
      have hbot := hzero (d - k) le_rfl
      rw [hbot, Submodule.mem_bot, Subtype.ext_iff] at hq_mem
      exact hq_mem
    have hy0 : φ y = 0 := by
      have h := hq_fisch y
      rw [hq_zero, map_zero, LinearMap.zero_apply] at h
      exact h.symm
    exact hφy hy0
  rw [hsurj, finrank_top, finrank_homogeneousSubmodule_finTwo] at hrk
  rw [finrank_homogeneousSubmodule_finTwo] at hrk
  omega

private noncomputable def mulHomog {σ : Type*} (g₀ : MvPolynomial σ K) {e₀ : ℕ}
    (hg₀ : g₀.IsHomogeneous e₀) (m : ℕ) :
    homogeneousSubmodule σ K m →ₗ[K] homogeneousSubmodule σ K (m + e₀) where
  toFun q := ⟨q.1 * g₀, ((mem_homogeneousSubmodule m q.1).mp q.2).mul hg₀⟩
  map_add' q₁ q₂ := Subtype.ext (add_mul q₁.1 q₂.1 g₀)
  map_smul' c q := Subtype.ext (smul_mul_assoc c q.1 g₀)

private lemma mulHomog_injective {σ : Type*} {g₀ : MvPolynomial σ K} (hg₀_ne : g₀ ≠ 0)
    {e₀ : ℕ} (hg₀ : g₀.IsHomogeneous e₀) (m : ℕ) :
    Function.Injective (mulHomog g₀ hg₀ m) := by
  intro q₁ q₂ h
  ext1
  have h1 : q₁.1 * g₀ = q₂.1 * g₀ := congrArg Subtype.val h
  exact mul_right_cancel₀ hg₀_ne h1

private lemma mem_of_hilbertFun_eq_zero {n : ℕ} {I : Ideal (MvPolynomial (Fin (n + 1)) K)}
    {m : ℕ} (h0 : hilbertFun K n I m = 0) {p : MvPolynomial (Fin (n + 1)) K}
    (hp : p.IsHomogeneous m) : p ∈ I := by
  rw [hilbertFun_eq_finrank_quotientPiece, Submodule.finrank_eq_zero, eq_bot_iff] at h0
  have hq := h0 (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I hp)
  rw [Submodule.mem_bot] at hq
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq

private lemma eq_zero_of_forall_isHomogeneous_mem_apolarAnnihilator [CharZero K] {σ : Type*}
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hall : ∀ g : MvPolynomial σ K, g.IsHomogeneous d → g ∈ apolarAnnihilator F) :
    F = 0 := by
  ext α
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hdeg : α.degree = d
  · have hmem := hall (monomial α 1) (isHomogeneous_monomial 1 hdeg)
    rw [mem_apolarAnnihilator_iff, diffOp_monomial, one_smul] at hmem
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff 0) hmem
    rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul K, coeff_smul, hasseDeriv_coeff,
      zero_add, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, smul_eq_mul, mul_eq_zero] at hc
    simp only [Finsupp.zero_apply, zero_add, Nat.choose_self, Finsupp.prod,
      Finset.prod_const_one, Nat.cast_one, one_mul] at hc
    exact hc.resolve_left (Nat.cast_ne_zero.mpr (multiFactorial_pos α).ne')
  · exact hF.coeff_eq_zero hdeg

private lemma isRegular_pair_of_isRelPrime {g₀ g₁ : MvPolynomial (Fin 2) K}
    {d₀ d₁ : ℕ} (hg₀ : g₀.IsHomogeneous d₀) (hd₀ : 1 ≤ d₀)
    (hg₁ : g₁.IsHomogeneous d₁) (hd₁ : 1 ≤ d₁)
    (hg₀_ne : g₀ ≠ 0) (hrel : IsRelPrime g₀ g₁) :
    IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁] := by
  have hw : IsWeaklyRegular (MvPolynomial (Fin 2) K) [g₀, g₁] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    refine ⟨mul_right_injective₀ hg₀_ne, ?_⟩
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun a b hab ↦ ?_) hxy
    change Submodule.Quotient.mk (g₁ • a) = Submodule.Quotient.mk (g₁ • b) at hab
    change Submodule.Quotient.mk a = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hab ⊢
    obtain ⟨u, _, hu⟩ := hab
    simp only [smul_eq_mul] at hu ⊢
    rw [← mul_sub, mul_comm g₁] at hu
    obtain ⟨v, hv⟩ := hrel.dvd_of_dvd_mul_right ⟨u, hu.symm⟩
    exact ⟨v, Submodule.mem_top, hv.symm⟩
  exact (isRegular_iff_isWeaklyRegular_of_gradedRing (homogeneousSubmodule (Fin 2) K)
    (fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact hr.elim
        (fun h ↦ h ▸ ⟨d₀, hd₀, (mem_homogeneousSubmodule d₀ _).mpr hg₀⟩)
        (fun h ↦ h ▸ ⟨d₁, hd₁, (mem_homogeneousSubmodule d₁ _).mpr hg₁⟩))).mpr hw

private lemma not_mem_of_completeIntersection_annihilator [CharZero K]
    {F p h₀ h₁ : MvPolynomial (Fin 2) K} {d r e₀' m' : ℕ}
    (hF : F.IsHomogeneous d) (hp_hom : p.IsHomogeneous r) (hp_ne : p ≠ 0)
    (hr_le : r ≤ d) (he₀' : 1 ≤ e₀') (hm' : 1 ≤ m') (hdeg_sum : e₀' + m' - 1 ≤ d - r)
    (hh₀_hom : h₀.IsHomogeneous e₀') (hh₁_hom : h₁.IsHomogeneous m')
    (hreg01 : IsRegular (MvPolynomial (Fin 2) K) [h₀, h₁])
    (hh₀_G : h₀ ∈ apolarAnnihilator (diffOp p F))
    (hh₁_G : h₁ ∈ apolarAnnihilator (diffOp p F))
    (hann_r : annHomog F r = ⊥) : False := by
  have hreg01' : IsRegular (MvPolynomial (Fin 2) K) (List.ofFn (![h₀, h₁] : Fin 2 → _)) := by
    simpa [List.ofFn_succ] using hreg01
  have hG_hom : (diffOp p F).IsHomogeneous (d - r) := isHomogeneous_diffOp hp_hom hF hr_le
  have h0 := hilbertFun_completeIntersection_artinian_eq_zero hreg01'.toIsWeaklyRegular
    (a := ![e₀', m'])
    (fun i ↦ by fin_cases i <;> [exact hh₀_hom; exact hh₁_hom])
    (fun i ↦ by fin_cases i <;> [exact he₀'; exact hm'])
    (m := d - r) (by simp [Fin.sum_univ_two]; omega)
  have hlist : List.ofFn (![h₀, h₁] : Fin 2 → _) = [h₀, h₁] := by
    simp [List.ofFn_succ]
  have h0' : hilbertFun K 1 (Ideal.ofList [h₀, h₁]) (d - r) = 0 := by
    simpa [hlist] using h0
  have hG_zero : diffOp p F = 0 :=
    eq_zero_of_forall_isHomogeneous_mem_apolarAnnihilator hG_hom (fun u hu ↦ by
      have hu_mem : u ∈ Ideal.ofList [h₀, h₁] := mem_of_hilbertFun_eq_zero h0' hu
      rw [Ideal.ofList] at hu_mem
      refine Ideal.span_le.mpr ?_ hu_mem
      rintro _ hx
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx.elim (fun h ↦ Eq.ndrec hh₀_G h.symm) (fun h ↦ Eq.ndrec hh₁_G h.symm))
  have hp_ann : (⟨p, (mem_homogeneousSubmodule r p).mpr hp_hom⟩ :
      homogeneousSubmodule (Fin 2) K r) ∈ annHomog F r := hG_zero
  rw [hann_r, Submodule.mem_bot, Subtype.ext_iff] at hp_ann
  exact hp_ne hp_ann

private lemma coprime_and_deg_of_not_dvd [CharZero K]
    {F g₀ h : MvPolynomial (Fin 2) K} {d e₀ m : ℕ}
    (hF : F.IsHomogeneous d) (hF_ne : F ≠ 0)
    (he₀ : 1 ≤ e₀) (hg₀ : g₀.IsHomogeneous e₀) (hg₀_ne : g₀ ≠ 0)
    (hg₀_ann : g₀ ∈ apolarAnnihilator F)
    (hann_lt : ∀ r < e₀, annHomog F r = ⊥)
    (hem : e₀ ≤ m) (hem_sum : e₀ + m ≤ d + 2)
    (hh : h.IsHomogeneous m) (hh_ne : h ≠ 0)
    (hh_ann : h ∈ apolarAnnihilator F) (h_not_dvd : ¬ (g₀ ∣ h)) :
    IsRelPrime g₀ h ∧ d + 2 ≤ e₀ + m := by
  classical
  let D : Finset ℕ := @Finset.filter ℕ
    (fun r ↦ ∃ p : MvPolynomial (Fin 2) K, p ≠ 0 ∧ p.IsHomogeneous r ∧ p ∣ g₀ ∧ p ∣ h)
    (Classical.decPred _) (Finset.Icc 1 e₀)
  rcases Finset.eq_empty_or_nonempty D with hD_emp | hD_ne
  case inl =>
    have hrel : IsRelPrime g₀ h := by
      intro q hqg₀ hqh
      by_contra hnu
      obtain ⟨ϖ, hϖ_irr, hϖ_dvd⟩ :=
        WfDvdMonoid.exists_irreducible_factor hnu
          (fun hq0 ↦ hg₀_ne (zero_dvd_iff.mp (hq0 ▸ hqg₀)))
      have hϖ_ne : ϖ ≠ 0 := hϖ_irr.ne_zero
      have hϖ_g₀ : ϖ ∣ g₀ := hϖ_dvd.trans hqg₀
      have hϖ_h : ϖ ∣ h := hϖ_dvd.trans hqh
      obtain ⟨u₀, hu₀⟩ := hϖ_g₀
      have hϖ_hom : ϖ.IsHomogeneous ϖ.totalDegree :=
        IsHomogeneous.of_mul_left (hu₀ ▸ hg₀) (right_ne_zero_of_mul (hu₀ ▸ hg₀_ne))
      have hϖ_deg : 1 ≤ ϖ.totalDegree := by
        by_contra h0
        have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h0)
        have hc_ne : ϖ.coeff 0 ≠ 0 := fun h0' ↦ hϖ_ne (by rw [hc, h0', map_zero])
        exact hϖ_irr.not_isUnit (hc ▸ (IsUnit.mk0 _ hc_ne).map C)
      have hϖ_deg_le : ϖ.totalDegree ≤ e₀ := by
        have hu₀_hom : u₀.IsHomogeneous u₀.totalDegree :=
          IsHomogeneous.of_mul_right (hu₀ ▸ hg₀) hϖ_ne
        have heq_deg := (hϖ_hom.mul hu₀_hom).inj_right (hu₀ ▸ hg₀) (hu₀ ▸ hg₀_ne)
        omega
      have hmem : ϖ.totalDegree ∈ D := by
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨Finset.mem_Icc.mpr ⟨hϖ_deg, hϖ_deg_le⟩, ϖ, hϖ_ne, hϖ_hom, ⟨u₀, hu₀⟩, hϖ_h⟩
      rw [hD_emp] at hmem
      exact Finset.notMem_empty _ hmem
    refine ⟨hrel, ?_⟩
    by_contra hlt
    have hreg_gh := isRegular_pair_of_isRelPrime hg₀ he₀ hh (by omega) hg₀_ne hrel
    have hreg_gh' : IsRegular (MvPolynomial (Fin 2) K) (List.ofFn (![g₀, h] : Fin 2 → _)) := by
      simpa [List.ofFn_succ] using hreg_gh
    have hm1 : 1 ≤ m := by omega
    have h0 := hilbertFun_completeIntersection_artinian_eq_zero hreg_gh'.toIsWeaklyRegular
      (a := ![e₀, m]) (fun i ↦ by fin_cases i <;> [exact hg₀; exact hh])
      (fun i ↦ by fin_cases i <;> [exact he₀; exact hm1])
      (m := d) (by simp [Fin.sum_univ_two]; omega)
    have hlist : List.ofFn (![g₀, h] : Fin 2 → _) = [g₀, h] := by simp [List.ofFn_succ]
    rw [hlist] at h0
    exact hF_ne (eq_zero_of_forall_isHomogeneous_mem_apolarAnnihilator hF fun u hu ↦ by
      have hu_mem : u ∈ Ideal.ofList [g₀, h] := mem_of_hilbertFun_eq_zero h0 hu
      rw [Ideal.ofList] at hu_mem
      refine Ideal.span_le.mpr ?_ hu_mem
      rintro _ hx
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
  case inr =>
    exfalso
    obtain ⟨r, hr_eq_max⟩ : ∃ r, r = D.max' hD_ne := ⟨_, rfl⟩
    have hr_mem := Finset.mem_filter.mp (hr_eq_max ▸ Finset.max'_mem D hD_ne)
    obtain ⟨hr_icc, p, hp_ne, hp_hom, ⟨h₀, hg₀_eq⟩, ⟨h₁, hh_eq⟩⟩ := hr_mem
    have hr_pos : 1 ≤ r := (Finset.mem_Icc.mp hr_icc).1
    have hr_le_e₀ : r ≤ e₀ := (Finset.mem_Icc.mp hr_icc).2
    have hh₀_ne : h₀ ≠ 0 := right_ne_zero_of_mul (hg₀_eq ▸ hg₀_ne)
    have hh₁_ne : h₁ ≠ 0 := right_ne_zero_of_mul (hh_eq ▸ hh_ne)
    have hh₀_hom : h₀.IsHomogeneous (e₀ - r) := by
      have h0 := IsHomogeneous.of_mul_right (hg₀_eq ▸ hg₀) hp_ne
      have heq := (hp_hom.mul h0).inj_right (hg₀_eq ▸ hg₀) (hg₀_eq ▸ hg₀_ne)
      rwa [show h₀.totalDegree = e₀ - r by omega] at h0
    have hh₁_hom : h₁.IsHomogeneous (m - r) := by
      have h1 := IsHomogeneous.of_mul_right (hh_eq ▸ hh) hp_ne
      have heq := (hp_hom.mul h1).inj_right (hh_eq ▸ hh) (hh_eq ▸ hh_ne)
      rwa [show h₁.totalDegree = m - r by omega] at h1
    have hr_lt : r < e₀ := by
      by_contra hreq
      have hr_eq : r = e₀ := by omega
      have hh₀_hom0 : h₀.IsHomogeneous 0 := by
        have h0 := hh₀_hom; rwa [hr_eq, Nat.sub_self] at h0
      have hc₀ : h₀ = C (h₀.coeff 0) :=
        totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hh₀_hom0.totalDegree_le)
      have hc₀_ne : h₀.coeff 0 ≠ 0 := fun h0 ↦ hh₀_ne (by rw [hc₀, h0, map_zero])
      refine h_not_dvd ⟨C (h₀.coeff 0)⁻¹ * h₁, ?_⟩
      rw [hg₀_eq, hh_eq, hc₀, ← mul_assoc, mul_assoc p, ← map_mul, coeff_C, ite_eq_left rfl,
        mul_inv_cancel₀ hc₀_ne, map_one, mul_one]
    have hrel01 : IsRelPrime h₀ h₁ := by
      intro q hq₀ hq₁
      by_contra hnu
      obtain ⟨ϖ, hϖ_irr, hϖ_dvd⟩ :=
        WfDvdMonoid.exists_irreducible_factor hnu
          (fun hq0 ↦ hh₀_ne (zero_dvd_iff.mp (hq0 ▸ hq₀)))
      have hϖ_ne : ϖ ≠ 0 := hϖ_irr.ne_zero
      have hϖ_h₀ : ϖ ∣ h₀ := hϖ_dvd.trans hq₀
      have hϖ_h₁ : ϖ ∣ h₁ := hϖ_dvd.trans hq₁
      obtain ⟨u₀, hu₀⟩ := hϖ_h₀
      have hϖ_hom : ϖ.IsHomogeneous ϖ.totalDegree :=
        IsHomogeneous.of_mul_left (hu₀ ▸ hh₀_hom) (right_ne_zero_of_mul (hu₀ ▸ hh₀_ne))
      have hϖ_deg : 1 ≤ ϖ.totalDegree := by
        by_contra h0
        have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h0)
        have hc_ne : ϖ.coeff 0 ≠ 0 := fun h0' ↦ hϖ_ne (by rw [hc, h0', map_zero])
        exact hϖ_irr.not_isUnit (hc ▸ (IsUnit.mk0 _ hc_ne).map C)
      have hpϖ_ne : p * ϖ ≠ 0 := mul_ne_zero hp_ne hϖ_ne
      have hpϖ_hom : (p * ϖ).IsHomogeneous (r + ϖ.totalDegree) := hp_hom.mul hϖ_hom
      have hpϖ_g₀ : p * ϖ ∣ g₀ := by
        rw [hg₀_eq, hu₀, ← mul_assoc]; exact dvd_mul_right _ _
      have hpϖ_h : p * ϖ ∣ h := by
        obtain ⟨u₁, hu₁⟩ := hϖ_h₁
        rw [hh_eq, hu₁, ← mul_assoc]; exact dvd_mul_right _ _
      have hpϖ_deg_le : r + ϖ.totalDegree ≤ e₀ := by
        obtain ⟨v, hv⟩ := hpϖ_g₀
        have hv_ne : v ≠ 0 := right_ne_zero_of_mul (hv ▸ hg₀_ne)
        have hv_hom : v.IsHomogeneous v.totalDegree :=
          IsHomogeneous.of_mul_right (hv ▸ hg₀) hpϖ_ne
        have heq_deg := (hpϖ_hom.mul hv_hom).inj_right (hv ▸ hg₀) (hv ▸ hg₀_ne)
        omega
      have hmem_D : r + ϖ.totalDegree ∈ D := by
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, hpϖ_deg_le⟩,
          p * ϖ, hpϖ_ne, hpϖ_hom, hpϖ_g₀, hpϖ_h⟩
      have hle_max : r + ϖ.totalDegree ≤ r := by
        have h0 := Finset.le_max' D _ hmem_D
        rwa [← hr_eq_max] at h0
      clear hr_eq_max
      omega
    have hreg01 := isRegular_pair_of_isRelPrime hh₀_hom (by omega) hh₁_hom (by omega)
      hh₀_ne hrel01
    have hh₀_G : h₀ ∈ apolarAnnihilator (diffOp p F) := by
      rw [mem_apolarAnnihilator_iff, ← mul_apply_eq_comp, ← diffOp_mul,
        mul_comm h₀ p, ← hg₀_eq]
      exact mem_apolarAnnihilator_iff.mp hg₀_ann
    have hh₁_G : h₁ ∈ apolarAnnihilator (diffOp p F) := by
      rw [mem_apolarAnnihilator_iff, ← mul_apply_eq_comp, ← diffOp_mul,
        mul_comm h₁ p, ← hh_eq]
      exact mem_apolarAnnihilator_iff.mp hh_ann
    exact not_mem_of_completeIntersection_annihilator hF hp_hom hp_ne
      (by omega) (by omega) (by omega) (by omega) hh₀_hom hh₁_hom hreg01
      hh₀_G hh₁_G (hann_lt r (by omega))

/-- **Existence of complete-intersection generators for binary apolar annihilators**: over any
characteristic-zero field `K`, every nonzero homogeneous binary form `F` of degree `d ≥ 1` has
apolar annihilator `F^⊥ = (g₀, g₁)` generated by a homogeneous regular sequence `[g₀, g₁]` of
degrees `1 ≤ d₀ ≤ d₁` with `d₀ + d₁ = d + 2`. -/
theorem exists_generators_apolarAnnihilator_binary [CharZero K]
    (d : ℕ) (F : MvPolynomial (Fin 2) K)
    (hF : F.IsHomogeneous d) (hF_ne : F ≠ 0) (hd : 1 ≤ d) :
    ∃ (g₀ g₁ : MvPolynomial (Fin 2) K) (d₀ d₁ : ℕ),
      g₀.IsHomogeneous d₀ ∧ g₁.IsHomogeneous d₁ ∧
      1 ≤ d₀ ∧ d₀ ≤ d₁ ∧ d₀ + d₁ = d + 2 ∧
      IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁] ∧
      apolarAnnihilator F = Ideal.span {g₀, g₁} := by
  classical
  let S : Set ℕ := { e : ℕ | 1 ≤ e ∧ annHomog F e ≠ ⊥ }
  have hd1_mem : d + 1 ∈ S := by
    refine ⟨by omega, (Submodule.ne_bot_iff _).mpr ?_⟩
    let x0p : homogeneousSubmodule (Fin 2) K (d + 1) :=
      ⟨X 0 ^ (d + 1), (mem_homogeneousSubmodule (d + 1) _).mpr (isHomogeneous_X_pow 0 (d + 1))⟩
    refine ⟨x0p, ?_, fun h0 ↦ ?_⟩
    · rw [mem_annHomog_iff, mem_apolarAnnihilator_iff]
      exact diffOp_eq_zero_of_lt (isHomogeneous_X_pow 0 (d + 1)) hF (by omega)
    · have hc := congrArg (fun g : homogeneousSubmodule (Fin 2) K (d + 1) ↦
        g.1.coeff (Finsupp.single 0 (d + 1))) h0
      simp [x0p, X_pow_eq_monomial] at hc
  let e₀ : ℕ := sInf S
  have he₀_mem : e₀ ∈ S := Nat.sInf_mem ⟨d + 1, hd1_mem⟩
  have he₀ : 1 ≤ e₀ := he₀_mem.1
  have hann_e₀ : annHomog F e₀ ≠ ⊥ := he₀_mem.2
  have he₀_le : e₀ ≤ d + 1 := Nat.sInf_le hd1_mem
  have hann_lt : ∀ m < e₀, annHomog F m = ⊥ := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [eq_bot_iff]
      intro g hg
      ext1
      have hg0 : g.1.IsHomogeneous 0 := (mem_homogeneousSubmodule 0 g.1).mp g.2
      have hc : g.1 = C (g.1.coeff 0) :=
        totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hg0.totalDegree_le)
      rw [mem_annHomog_iff, mem_apolarAnnihilator_iff, hc] at hg
      have h0 : diffOp (C (g.1.coeff 0)) F = g.1.coeff 0 • F := by simp
      rw [h0, smul_eq_zero] at hg
      rw [hc, hg.resolve_right hF_ne, map_zero]; rfl
    · by_contra hne
      exact Nat.notMem_of_lt_sInf hm ⟨hm_pos, hne⟩
  let e₁ : ℕ := d + 2 - e₀
  have he₀₁ : e₀ ≤ e₁ := by
    by_contra hlt
    have hge := finrank_annHomog_finTwo_ge hF (e₀ - 1) (by omega)
    have hbot := hann_lt (e₀ - 1) (by omega)
    rw [hbot, finrank_bot] at hge
    omega
  have he_sum : e₀ + e₁ = d + 2 := by omega
  have he₁_le : e₁ ≤ d + 1 := by omega
  obtain ⟨g₀_sub, hg₀_sub_mem, hg₀_sub_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann_e₀
  let g₀ : MvPolynomial (Fin 2) K := g₀_sub.1
  have hg₀ : g₀.IsHomogeneous e₀ := (mem_homogeneousSubmodule e₀ g₀).mp g₀_sub.2
  have hg₀_ne : g₀ ≠ 0 := Subtype.coe_ne_coe.mpr hg₀_sub_ne
  have hg₀_ann : g₀ ∈ apolarAnnihilator F := hg₀_sub_mem
  let eSub : homogeneousSubmodule (Fin 2) K (e₁ - e₀ + e₀) ≃ₗ[K]
      homogeneousSubmodule (Fin 2) K e₁ :=
    LinearEquiv.ofEq _ _ (by rw [Nat.sub_add_cancel he₀₁])
  let M₀ : Submodule K (homogeneousSubmodule (Fin 2) K e₁) :=
    (LinearMap.range (mulHomog g₀ hg₀ (e₁ - e₀))).map eSub.toLinearMap
  have hM₀_le : M₀ ≤ annHomog F e₁ := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    rw [mem_annHomog_iff]
    exact (apolarAnnihilator F).mul_mem_left q.1 hg₀_ann
  have hM₀_finrank : Module.finrank K M₀ = e₁ - e₀ + 1 := by
    rw [LinearEquiv.finrank_map_eq eSub,
      LinearMap.finrank_range_of_inj (mulHomog_injective hg₀_ne hg₀ (e₁ - e₀)),
      finrank_homogeneousSubmodule_finTwo]
  have hann_e₁_finrank : e₁ - e₀ + 2 ≤ Module.finrank K (annHomog F e₁) := by
    by_cases he₁_d : e₁ ≤ d
    · have h := finrank_annHomog_finTwo_ge hF e₁ he₁_d
      omega
    · have htop : annHomog F e₁ = ⊤ := eq_top_iff.mpr fun g _ ↦
        diffOp_eq_zero_of_lt ((mem_homogeneousSubmodule e₁ g.1).mp g.2) hF (by omega)
      rw [htop, finrank_top, finrank_homogeneousSubmodule_finTwo]
      omega
  have hM₀_ne : M₀ ≠ annHomog F e₁ := fun h ↦ by
    rw [h] at hM₀_finrank; omega
  obtain ⟨g₁_sub, hg₁_sub_mem, hg₁_not_M₀⟩ : ∃ x ∈ annHomog F e₁, x ∉ M₀ := by
    by_contra! hall; exact hM₀_ne (le_antisymm hM₀_le hall)
  let g₁ : MvPolynomial (Fin 2) K := g₁_sub.1
  have hg₁ : g₁.IsHomogeneous e₁ := (mem_homogeneousSubmodule e₁ g₁).mp g₁_sub.2
  have hg₁_ann : g₁ ∈ apolarAnnihilator F := hg₁_sub_mem
  have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ hg₁_not_M₀ (by
    have hsub0 : g₁_sub = 0 := Subtype.ext h0
    rw [hsub0]; exact M₀.zero_mem)
  have hg₁_not_dvd : ¬ (g₀ ∣ g₁) := by
    rintro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hg₁_ne)
    have hq_hom : q.IsHomogeneous (e₁ - e₀) := by
      have h := IsHomogeneous.of_mul_right (hq ▸ hg₁) hg₀_ne
      have heq := (hg₀.mul h).inj_right (hq ▸ hg₁) (hq ▸ hg₁_ne)
      rwa [show q.totalDegree = e₁ - e₀ by omega] at h
    refine hg₁_not_M₀ ⟨⟨q * g₀, hq_hom.mul hg₀⟩, ⟨⟨q, (mem_homogeneousSubmodule _ q).mpr hq_hom⟩,
      rfl⟩, Subtype.ext ?_⟩
    simp [eSub, g₁, hq, mul_comm]
  have hrel01 : IsRelPrime g₀ g₁ :=
    (coprime_and_deg_of_not_dvd hF hF_ne he₀ hg₀ hg₀_ne hg₀_ann hann_lt
      he₀₁ (by omega) hg₁ hg₁_ne hg₁_ann hg₁_not_dvd).1
  have hreg : IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁] :=
    isRegular_pair_of_isRelPrime hg₀ he₀ hg₁ (by omega) hg₀_ne hrel01
  have hreg' : IsRegular (MvPolynomial (Fin 2) K) (List.ofFn (![g₀, g₁] : Fin 2 → _)) := by
    simpa [List.ofFn_succ] using hreg
  have hFperp : apolarAnnihilator F = Ideal.ofList [g₀, g₁] := by
    refine le_antisymm (fun u hu ↦ ?_) (Ideal.span_le.mpr ?_)
    · rw [← sum_homogeneousComponent u]
      refine (Ideal.ofList [g₀, g₁]).sum_mem fun m _ ↦ ?_
      have hm_ann : homogeneousComponent m u ∈ apolarAnnihilator F :=
        homogeneousComponent_mem_of_mem (isHomogeneous_apolarAnnihilator hF) hu m
      let u_m : homogeneousSubmodule (Fin 2) K m :=
        ⟨homogeneousComponent m u,
          (mem_homogeneousSubmodule m _).mpr (homogeneousComponent_isHomogeneous m u)⟩
      let JHom : Submodule K (homogeneousSubmodule (Fin 2) K m) :=
        ((Ideal.ofList [g₀, g₁]).restrictScalars K).comap
          (homogeneousSubmodule (Fin 2) K m).subtype
      have hJ_le_ann : JHom ≤ annHomog F m := by
        intro v hv
        rw [mem_annHomog_iff]
        have hv' : v.1 ∈ Ideal.ofList [g₀, g₁] := hv
        rw [Ideal.ofList] at hv'
        refine Ideal.span_le.mpr ?_ hv'
        rintro _ hx
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption
      suffices heq : JHom = annHomog F m by
        have hmem : u_m ∈ JHom := heq ▸ hm_ann
        exact hmem
      by_cases hm_lt_e₀ : m < e₀
      · rw [hann_lt m hm_lt_e₀] at hJ_le_ann ⊢
        exact le_bot_iff.mp hJ_le_ann
      · by_cases hm_ge_d1 : d + 1 ≤ m
        · refine le_antisymm hJ_le_ann fun v _ ↦ ?_
          have he₁_pos : 1 ≤ e₁ := he₀.trans he₀₁
          have h0 := hilbertFun_completeIntersection_artinian_eq_zero hreg'.toIsWeaklyRegular
            (a := ![e₀, e₁]) (fun i ↦ by fin_cases i <;> assumption)
            (fun i ↦ by fin_cases i <;> [exact he₀; exact he₁_pos])
            (m := m) (by simp [Fin.sum_univ_two, e₁]; omega)
          have hlist : List.ofFn (![g₀, g₁] : Fin 2 → _) = [g₀, g₁] := by simp [List.ofFn_succ]
          rw [hlist] at h0
          exact mem_of_hilbertFun_eq_zero h0 ((mem_homogeneousSubmodule m v.1).mp v.2)
        · by_cases hm_lt_e₁ : m < e₁
          · have hm_ge_e₀ : e₀ ≤ m := by omega
            refine Submodule.eq_of_le_of_finrank_eq hJ_le_ann
              (le_antisymm (Submodule.finrank_mono hJ_le_ann) ?_)
            let eSubM : homogeneousSubmodule (Fin 2) K (m - e₀ + e₀) ≃ₗ[K]
                homogeneousSubmodule (Fin 2) K m :=
              LinearEquiv.ofEq _ _ (by rw [Nat.sub_add_cancel hm_ge_e₀])
            let M_m : Submodule K (homogeneousSubmodule (Fin 2) K m) :=
              (LinearMap.range (mulHomog g₀ hg₀ (m - e₀))).map eSubM.toLinearMap
            have hMm_le : M_m ≤ JHom := by
              rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
              change q.1 * g₀ ∈ Ideal.ofList [g₀, g₁]
              exact Ideal.mul_mem_left _ q.1 (Ideal.subset_span (by simp))
            have hMm_fin : Module.finrank K M_m = m - e₀ + 1 := by
              rw [LinearEquiv.finrank_map_eq eSubM,
                LinearMap.finrank_range_of_inj (mulHomog_injective hg₀_ne hg₀ (m - e₀)),
                finrank_homogeneousSubmodule_finTwo]
            by_contra hlt_fin
            have hMm_ne : M_m ≠ annHomog F m := fun h ↦
              hlt_fin (h ▸ Submodule.finrank_mono hMm_le)
            obtain ⟨h_sub, hh_sub_mem, hh_not_Mm⟩ : ∃ x ∈ annHomog F m, x ∉ M_m := by
              by_contra! hall; exact hMm_ne (le_antisymm (hMm_le.trans hJ_le_ann) hall)
            have hh_ne : h_sub.1 ≠ 0 := fun h0 ↦ hh_not_Mm (by
              have hs0 : h_sub = 0 := Subtype.ext h0; rw [hs0]; exact M_m.zero_mem)
            have hh_not_dvd : ¬ (g₀ ∣ h_sub.1) := by
              rintro ⟨q, hq⟩
              have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hh_ne)
              have hq_hom : q.IsHomogeneous (m - e₀) := by
                have h := IsHomogeneous.of_mul_right
                  (hq ▸ (mem_homogeneousSubmodule m h_sub.1).mp h_sub.2) hg₀_ne
                have heq := (hg₀.mul h).inj_right
                  (hq ▸ (mem_homogeneousSubmodule m h_sub.1).mp h_sub.2) (hq ▸ hh_ne)
                rwa [show q.totalDegree = m - e₀ by omega] at h
              refine hh_not_Mm ⟨⟨q * g₀, hq_hom.mul hg₀⟩,
                ⟨⟨q, (mem_homogeneousSubmodule _ q).mpr hq_hom⟩, rfl⟩, Subtype.ext ?_⟩
              simp [eSubM, hq, mul_comm]
            have hdeg_ge := (coprime_and_deg_of_not_dvd hF hF_ne he₀ hg₀ hg₀_ne hg₀_ann hann_lt
              hm_ge_e₀ (by omega)
              ((mem_homogeneousSubmodule m h_sub.1).mp h_sub.2) hh_ne hh_sub_mem hh_not_dvd).2
            omega
          · have hm_ge_e₁ : e₁ ≤ m := by omega
            have hm_ge_e₀ : e₀ ≤ m := by omega
            have hdm_lt : ∀ j ≤ d - m, annHomog F j = ⊥ := fun j hj ↦ hann_lt j (by omega)
            have hann_fin := finrank_annHomog_finTwo_eq_of_eq_zero hF m (by omega) hdm_lt
            let Φ : homogeneousSubmodule (Fin 2) K (m - e₀) ×
                homogeneousSubmodule (Fin 2) K (m - e₁) →ₗ[K] JHom :=
              { toFun := fun pq ↦
                  ⟨⟨pq.1.1 * g₀ + pq.2.1 * g₁, by
                      have h1 := ((mem_homogeneousSubmodule _ pq.1.1).mp pq.1.2).mul hg₀
                      have h2 := ((mem_homogeneousSubmodule _ pq.2.1).mp pq.2.2).mul hg₁
                      rw [Nat.sub_add_cancel hm_ge_e₀] at h1
                      rw [Nat.sub_add_cancel hm_ge_e₁] at h2
                      exact (mem_homogeneousSubmodule m _).mpr (h1.add h2)⟩,
                    (Ideal.ofList [g₀, g₁]).add_mem
                      (Ideal.mul_mem_left _ pq.1.1 (Ideal.subset_span (by simp)))
                      (Ideal.mul_mem_left _ pq.2.1 (Ideal.subset_span (by simp)))⟩
                map_add' := fun pq₁ pq₂ ↦ Subtype.ext (Subtype.ext (by simp [add_mul]; ring))
                map_smul' := fun c pq ↦ Subtype.ext (Subtype.ext (by simp)) }
            have hΦ_inj : Function.Injective Φ := by
              rw [injective_iff_map_eq_zero]
              rintro ⟨p₀, q₁⟩ hpq
              have heq0 : p₀.1 * g₀ + q₁.1 * g₁ = 0 :=
                congrArg Subtype.val (congrArg Subtype.val hpq)
              have hdvd_q₁ : g₀ ∣ q₁.1 := by
                have hdvd : g₀ ∣ q₁.1 * g₁ := ⟨-p₀.1, by
                  have h1 : q₁.1 * g₁ = -p₀.1 * g₀ := by
                    calc
                      q₁.1 * g₁ = (p₀.1 * g₀ + q₁.1 * g₁) - p₀.1 * g₀ := by ring
                      _ = 0 - p₀.1 * g₀ := by rw [heq0]
                      _ = -p₀.1 * g₀ := by ring
                  rw [h1, mul_comm]⟩
                exact hrel01.dvd_of_dvd_mul_right hdvd
              have hq₁_zero : q₁ = 0 := by
                by_contra hq₁_ne
                have hq₁_ne' : q₁.1 ≠ 0 := Subtype.coe_ne_coe.mpr hq₁_ne
                obtain ⟨u, hu⟩ := hdvd_q₁
                have hq₁_hom := (mem_homogeneousSubmodule (m - e₁) q₁.1).mp q₁.2
                have hu_hom := IsHomogeneous.of_mul_right (hu ▸ hq₁_hom) hg₀_ne
                have heq_deg := (hg₀.mul hu_hom).inj_right (hu ▸ hq₁_hom) (hu ▸ hq₁_ne')
                omega
              have hp₀_zero : p₀ = 0 := by
                subst hq₁_zero
                simp only [ZeroMemClass.coe_zero, zero_mul, add_zero, mul_eq_zero] at heq0
                exact Subtype.ext (heq0.resolve_right hg₀_ne)
              exact Prod.ext hp₀_zero hq₁_zero
            have hle_fin := LinearMap.finrank_le_finrank_of_injective hΦ_inj
            rw [Module.finrank_prod, finrank_homogeneousSubmodule_finTwo,
              finrank_homogeneousSubmodule_finTwo] at hle_fin
            exact Submodule.eq_of_le_of_finrank_eq hJ_le_ann
              (le_antisymm (Submodule.finrank_mono hJ_le_ann) (by omega))
    · rintro _ hx
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx.elim (fun h ↦ h ▸ hg₀_ann) (fun h ↦ h ▸ hg₁_ann)
  have hspan : Ideal.ofList [g₀, g₁] = Ideal.span {g₀, g₁} := by
    rw [Ideal.ofList]; congr 1; ext; simp
  exact ⟨g₀, g₁, e₀, e₁, hg₀, hg₁, he₀, he₀₁, he_sum, hreg, hFperp.trans hspan⟩

end BinaryAnnihilatorExistence

/-! ### 3. Linear-factor divisibility over algebraically closed fields -/

section LinearFactorDivisibility

/-- A homogeneous bivariate form `g` over a field `K` vanishing at `(r, 1)` is divisible by
the linear form `X 0 - C r * X 1`. -/
theorem linearForm_dvd_of_eval_eq_zero {K : Type*} [Field K]
    {g : MvPolynomial (Fin 2) K} {d : ℕ} (hg : g.IsHomogeneous d) (r : K)
    (hr : eval ![r, 1] g = 0) :
    (X 0 - C r * X 1 : MvPolynomial (Fin 2) K) ∣ g := by
  let ℓ : MvPolynomial (Fin 2) K := X 0 - C r * X 1
  have hsub : ∀ q : MvPolynomial (Fin 2) K,
      q - aeval (![C r * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) K) q ∈
        Ideal.span ({ℓ} : Set (MvPolynomial (Fin 2) K)) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add, show q₁ + q₂ - (aeval _ q₁ + aeval _ q₂) =
        (q₁ - aeval _ q₁) + (q₂ - aeval _ q₂) by ring]
      exact Ideal.add_mem _ ih₁ ih₂
    | mul_X q j ih =>
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, aeval_X]
        have hid : q * X 0 - aeval (![C r * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) K) q *
            (C r * X 1) =
            (q - aeval (![C r * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) K) q) * X 0 +
              aeval (![C r * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) K) q * ℓ := by
          dsimp only [ℓ]; ring
        rw [hid]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ih)
          (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ℓ))
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          map_mul, aeval_X, ← sub_mul]
        exact Ideal.mul_mem_right _ _ ih
  have haev0 : aeval (![C r * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) K) g = 0 := by
    have hzero_x0 : aeval (![C r * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) K) g =
        C (eval ![r, 1] g) * X 1 ^ d := by
      conv_lhs => rw [g.as_sum, map_sum]
      rw [eval_eq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he' ↦ ?_
      have hdeg_e : e 0 + e 1 = d := by
        have := hg (mem_support_iff.mp he')
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
      simp only [aeval_monomial, Finsupp.prod, algebraMap_eq]
      have hprod1 :
          (∏ x ∈ e.support, (![C r * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) K) x ^ e x) =
          (C r * X 1) ^ e 0 * X 1 ^ e 1 := by
        rw [Finset.prod_subset (Finset.subset_univ e.support) (fun i _ hi ↦ by
          simp [Finsupp.notMem_support_iff.mp hi]), Fin.prod_univ_two]
        simp
      have hprod2 : (∏ i ∈ e.support, (![r, 1] i) ^ e i) = r ^ e 0 * 1 ^ e 1 := by
        rw [Finset.prod_subset (Finset.subset_univ e.support) (fun i _ hi ↦ by
          simp [Finsupp.notMem_support_iff.mp hi]), Fin.prod_univ_two]
        simp
      rw [hprod1, hprod2, one_pow, mul_one, mul_pow, map_mul, ← C_pow]
      calc (C (g.coeff e) : MvPolynomial (Fin 2) K) * (C (r ^ e 0) * X 1 ^ e 0 * X 1 ^ e 1)
          = C (g.coeff e) * C (r ^ e 0) * (X 1 ^ e 0 * X 1 ^ e 1) := by ring
        _ = C (g.coeff e) * C (r ^ e 0) * X 1 ^ d := by rw [← pow_add, hdeg_e]
    rw [hzero_x0, hr, map_zero, zero_mul]
  have hg_sub := hsub g
  rw [haev0, sub_zero] at hg_sub
  exact Ideal.mem_span_singleton.mp hg_sub

/-- Every homogeneous bivariate form `g` of degree `d ≥ 1` over an algebraically closed
field `K` is divisible by a nonzero homogeneous linear form `ℓ`. -/
theorem exists_linearForm_dvd_fin2 {K : Type*} [Field K] [IsAlgClosed K]
    {g : MvPolynomial (Fin 2) K} {d : ℕ} (hg : g.IsHomogeneous d) (hd : 1 ≤ d) :
    ∃ ℓ : MvPolynomial (Fin 2) K, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧ ℓ ∣ g := by
  by_cases hX1 : (X 1 : MvPolynomial (Fin 2) K) ∣ g
  · exact ⟨X 1, isHomogeneous_X K 1, X_ne_zero 1, hX1⟩
  · let P : Polynomial K := aeval (![Polynomial.X, 1] : Fin 2 → Polynomial K) g
    have hsum_coeff : ∀ (s : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → Polynomial K) (k : ℕ),
        (∑ e ∈ s, f e).coeff k = ∑ e ∈ s, (f e).coeff k := fun s f k ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha]
    have hcoeff_P :
        ∀ k : ℕ, P.coeff k = g.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
      intro k; dsimp only [P]
      conv_lhs => rw [g.as_sum, map_sum, hsum_coeff]
      by_cases hkd : k ≤ d
      · let e₀ := Finsupp.single (0 : Fin 2) k + Finsupp.single 1 (d - k)
        by_cases he₀ : e₀ ∈ g.support
        · rw [Finset.sum_eq_single e₀]
          · simp [e₀, aeval_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro e he hne
            have hdeg_e : e 0 + e 1 = d := by
              have := hg (mem_support_iff.mp he)
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
            have he0_ne : e 0 ≠ k := fun h0 ↦ hne (Finsupp.ext fun j ↦ by
              fin_cases j
              · simp [e₀, h0]
              · simp [e₀]; omega)
            simp [aeval_monomial, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, Ne.symm he0_ne]
          · intro hnot; exact absurd he₀ hnot
        · rw [notMem_support_iff.mp he₀]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hdeg_e : e 0 + e 1 = d := by
            have := hg (mem_support_iff.mp he)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
          have he0_ne : e 0 ≠ k := fun h0 ↦ he₀ (by
            convert he using 1; ext j
            fin_cases j
            · simp [e₀, h0]
            · simp [e₀]; omega)
          simp [aeval_monomial, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, Ne.symm he0_ne]
      · rw [notMem_support_iff.mp (fun hm ↦ by
          have := hg (mem_support_iff.mp hm)
          simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this; omega)]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hdeg_e : e 0 + e 1 = d := by
          have := hg (mem_support_iff.mp he)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
        simp [aeval_monomial, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, show k ≠ e 0 by omega]
    have hP_deg : P.natDegree = d := by
      refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hcoeff_P, notMem_support_iff.mp (fun hm ↦ by
          have := hg (mem_support_iff.mp hm)
          simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this; omega)]) ?_
      by_contra hlt
      have hd_zero : P.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hcoeff_P, Nat.sub_self, Finsupp.single_zero, add_zero] at hd_zero
      apply hX1
      refine ⟨∑ e ∈ g.support, monomial (e - Finsupp.single 1 1) (g.coeff e), ?_⟩
      conv_lhs => rw [g.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hdeg_e : e 0 + e 1 = d := by
        have := hg (mem_support_iff.mp he)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
      have he1_pos : 1 ≤ e 1 := by
        by_contra h0
        have he1_0 : e 1 = 0 := by omega
        have he0_d : e 0 = d := by omega
        have he_eq : e = Finsupp.single 0 d := by ext j; fin_cases j <;> simp [he0_d, he1_0]
        rw [he_eq] at he; exact (mem_support_iff.mp he) hd_zero
      have hle : Finsupp.single (1 : Fin 2) 1 ≤ e := Finsupp.single_le_iff.mpr he1_pos
      rw [X, mul_comm, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by simp [h0] at hP_deg; omega), hP_deg]
      exact Nat.cast_ne_zero.mpr (by omega))
    have hev_r : eval ![r, 1] g = 0 := by
      have hcomp : ∀ q : MvPolynomial (Fin 2) K,
          Polynomial.eval r (aeval (![Polynomial.X, 1] : Fin 2 → Polynomial K) q) =
            eval ![r, 1] q := fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C a => simp
        | add p q ihp ihq => simp [ihp, ihq]
        | mul_X p j ih => fin_cases j <;> simp [ih]
      exact (hcomp g).symm.trans hr.eq_zero
    exact ⟨X 0 - C r * X 1, (isHomogeneous_X K 0).sub ((isHomogeneous_X K 1).C_mul r),
      fun h0 ↦ by have := congrArg (eval ![1, 0]) h0; simp at this,
      linearForm_dvd_of_eval_eq_zero hg r hev_r⟩

end LinearFactorDivisibility

end Papers.arxiv_2610_18346
