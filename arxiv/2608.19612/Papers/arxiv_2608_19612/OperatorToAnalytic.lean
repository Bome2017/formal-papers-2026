module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Donn, Lance Edward Miller, William
   D. Taylor, "Arithmetic partial differential operators on ramified extensions of $\ZZ_p$",
   arXiv:2608.19612, https://arxiv.org/abs/2608.19612v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19612.PiDerivation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Taylor Expansion of Iterated $\pi$-Derivations and Analyticity of Partial Differential Operators

This module formalizes Section 3 of `arXiv:2608.19612` (*Arithmetic partial differential operators
on ramified extensions of $\mathbf{Z}_p$*, Donn–Miller–Taylor), together with coefficient
divisibility estimates used in Section 4.

## Main declarations

* `cCoeff`: constructive Taylor expansion coefficients $c_a(j, \mu) \in \mathcal{O}_L$ of
  $\delta_\mu(a + \pi^r u)$ in the monomials $\prod_{\nu \le \mu} \phi_\nu(u)^{j(\nu)}$.
* `wordDelta_add_pow_mul_eq`, `cCoeff_jConst`, `pow_dvd_cCoeff_jInd`,
  `associated_cCoeff_jInd_self`, `pow_dvd_cCoeff_of_two_le_l1Norm`, `isUnit_cCoeff_iff`, `lma1`:
  the Taylor expansion, $\pi$-adic norm bounds, and unit characterization.
* `pow_l1Norm_dvd_cCoeff_of_lt`, `pow_l1Norm_sub_one_dvd_cCoeff_of_eq`: degree-based $\pi$-adic
  divisibility bounds for `cCoeff`.
* `wordDelta_singleton_add_pow_mul`, `wordDelta_pair_add_pow_mul`: explicit first- and
  second-order expansions.
* `toWordsLeFinsupp`, `tauGen`, `tauHom`, `phiEval_tauHom`, `thm_PADOtoAnal`,
  `isAnalyticLevel_of_isPartialDiffOp`: the substitution homomorphism $\tau_a$ showing every
  arithmetic partial differential operator of order at most $r$ is analytic of level $r$.
* `constantCoeff_tauGen`, `coeff_tauGen_single`, `pow_dvd_coeff_tauGen`: coefficient identities and
  divisibility estimates on `tauGen`.

## Source correspondence

* Section 3 (`lma1`, `xmp:n=2`, `\tau_a`, `thm:PADOtoAnal`).
* Section 4 (degree-based divisibility bounds for `c_a(j, \mu)` and `\tau_a(x_\mu)`).
-/

public section

namespace Papers.arxiv_2608_19612

open IsLocalRing IsNonarchimedeanLocalField ValuativeRel

section TaylorExpansion

/-! ### Helper combinatorics for `liftSub`, `JSet`, and monomials -/

private theorem liftSub_jConst {n : ℕ} (i : Fin n) (μ : Word n) :
    liftSub i μ (jConst μ) = jConst (i :: μ) := by
  ext σ
  by_cases hσ : ∃ ν : ↥(subwords μ), σ = inclConsSub i μ ν
  · rcases hσ with ⟨ν, rfl⟩
    rw [liftSub_inclConsSub, jConst_apply, jConst_apply]
  · have hmem : σ ∉ Set.range (inclConsSub i μ) := fun ⟨ν, hEq⟩ ↦ hσ ⟨ν, hEq.symm⟩
    rw [liftSub_eq_zero_of_not_range i μ _ hmem, jConst_apply]

private theorem liftSub_jInd {n : ℕ} (i : Fin n) (μ : Word n) (ν : ↥(subwords μ)) :
    liftSub i μ (jInd ν) = jInd (inclConsSub i μ ν) := by
  ext σ
  by_cases hσ : ∃ ν' : ↥(subwords μ), σ = inclConsSub i μ ν'
  · rcases hσ with ⟨ν', rfl⟩
    rw [liftSub_inclConsSub, jInd_apply, jInd_apply]
    simp [(inclConsSub_injective i μ).eq_iff]
  · have hmem : σ ∉ Set.range (inclConsSub i μ) := fun ⟨ν', hEq⟩ ↦ hσ ⟨ν', hEq.symm⟩
    rw [liftSub_eq_zero_of_not_range i μ _ hmem, jInd_apply_of_ne]
    intro hEq
    exact hmem ⟨ν, hEq.symm⟩

private theorem liftSub_injective {n : ℕ} (i : Fin n) (μ : Word n) :
    Function.Injective (liftSub i μ) := by
  intro j₁ j₂ h
  ext ν
  have := congrFun h (inclConsSub i μ ν)
  simpa using this

private theorem mem_JSet_nil {n p : ℕ} {j : ↥(subwords ([] : Word n)) → ℕ} :
    j ∈ JSet p [] ↔ j = jConst [] ∨ j = jInd ⟨[], self_mem_subwords []⟩ := by
  constructor
  · intro hj
    rw [mem_JSet] at hj
    rcases hj with ⟨hj0, _⟩ | rfl
    · left
      ext σ
      have hσ : σ = ⟨[], self_mem_subwords []⟩ :=
        Subtype.ext (isSubword_nil.mp (mem_subwords.mp σ.2))
      rw [hσ, hj0, jConst_apply]
    · right; rfl
  · rintro (rfl | rfl)
    · exact jConst_mem_JSet p []
    · exact jInd_self_mem_JSet p []

private noncomputable def phiMonom {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}
    (S : PiDeltaStructure p L π n) (μ : Word n) (j : ↥(subwords μ) → ℕ) (u : 𝒪[L]) : 𝒪[L] :=
  ∏ ν : ↥(subwords μ), wordPhi S ν.1 u ^ j ν

private theorem phiMonom_nil {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}
    (S : PiDeltaStructure p L π n) (j : ↥(subwords ([] : Word n)) → ℕ) (u : 𝒪[L]) :
    phiMonom S [] j u = u ^ j ⟨[], self_mem_subwords []⟩ := by
  rw [phiMonom]
  have huniq : (Finset.univ : Finset ↥(subwords ([] : Word n))) =
      {⟨[], self_mem_subwords []⟩} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    exact isSubword_nil.mp (mem_subwords.mp σ.2)
  rw [huniq, Finset.prod_singleton, wordPhi_nil, RingEquiv.refl_apply]

private theorem phiMonom_liftCons {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}
    (S : PiDeltaStructure p L π n) (i : Fin n) (μ' : Word n)
    (j : ↥(subwords μ') → ℕ) (u : 𝒪[L]) :
    phiMonom S (i :: μ') (liftCons i μ' j) u = S.phi i (phiMonom S μ' j u) := by
  rw [phiMonom, phiMonom, map_prod]
  let s : Finset ↥(subwords (i :: μ')) := Finset.univ.image (consSub i μ')
  have hs : ∀ σ ∈ (Finset.univ : Finset ↥(subwords (i :: μ'))),
      σ ∉ s → wordPhi S σ.1 u ^ liftCons i μ' j σ = 1 := by
    intro σ _ hns
    have hnr : σ ∉ Set.range (consSub i μ') := by
      rintro ⟨ν, rfl⟩
      exact hns (Finset.mem_image_of_mem _ (Finset.mem_univ ν))
    rw [liftCons_eq_zero_of_not_range i μ' j hnr, pow_zero]
  rw [← Finset.prod_subset (Finset.subset_univ s) hs]
  rw [Finset.prod_image (fun a _ b _ hab ↦ consSub_injective i μ' hab)]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  rw [liftCons_consSub, map_pow, consSub_coe, wordPhi_cons_apply]

private theorem phiMonom_liftSub {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}
    (S : PiDeltaStructure p L π n) (i : Fin n) (μ' : Word n)
    (j : ↥(subwords μ') → ℕ) (u : 𝒪[L]) :
    phiMonom S (i :: μ') (liftSub i μ' j) u = phiMonom S μ' j u := by
  rw [phiMonom, phiMonom]
  let s : Finset ↥(subwords (i :: μ')) := Finset.univ.image (inclConsSub i μ')
  have hs : ∀ σ ∈ (Finset.univ : Finset ↥(subwords (i :: μ'))),
      σ ∉ s → wordPhi S σ.1 u ^ liftSub i μ' j σ = 1 := by
    intro σ _ hns
    have hnr : σ ∉ Set.range (inclConsSub i μ') := by
      rintro ⟨ν, rfl⟩
      exact hns (Finset.mem_image_of_mem _ (Finset.mem_univ ν))
    rw [liftSub_eq_zero_of_not_range i μ' j hnr, pow_zero]
  rw [← Finset.prod_subset (Finset.subset_univ s) hs]
  rw [Finset.prod_image (fun a _ b _ hab ↦ inclConsSub_injective i μ' hab)]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  rw [liftSub_inclConsSub, inclConsSub_coe]

private theorem phiMonom_sum {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}
    (S : PiDeltaStructure p L π n) (μ : Word n) {κ : Type*} (s : Finset κ)
    (f : κ → ↥(subwords μ) → ℕ) (u : 𝒪[L]) :
    phiMonom S μ (∑ k ∈ s, f k) u = ∏ k ∈ s, phiMonom S μ (f k) u := by
  simp only [phiMonom, Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm

private theorem l1Norm_eq_one_iff_jInd {n : ℕ} {μ : Word n} {j : ↥(subwords μ) → ℕ} :
    l1Norm j = 1 ↔ ∃ ν : ↥(subwords μ), j = jInd ν := by
  rw [l1Norm_eq_one_iff]
  refine exists_congr fun ν ↦ ?_
  have hj : jInd ν = Pi.single ν 1 := by
    ext σ
    rw [jInd_apply, Pi.single_apply]
  rw [hj]

/-! ### Taylor expansion coefficients `cCoeff` -/

private noncomputable def cCoeffNum {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L]
    {π : 𝒪[L]} (S : PiDeltaStructure p L π n) (i : Fin n) (μ' : Word n)
    (c : (↥(subwords μ') → ℕ) → 𝒪[L]) (j' : ↥(subwords (i :: μ')) → ℕ) : 𝒪[L] := by
  classical
  exact
    (∑ j ∈ (JSet p μ').filter (fun j ↦ liftCons i μ' j = j'), S.phi i (c j)) -
    (∑ f ∈ (Finset.univ : Finset (Fin p → ↥(JSet p μ'))).filter
      (fun f ↦ (∑ k : Fin p, liftSub i μ' (f k).1) = j'), ∏ k : Fin p, c (f k).1)

/-- The Taylor expansion coefficient `c_a(j, μ) ∈ 𝒪[L]` in the expansion of `δ_μ(a + π^r u)`
indexed by multi-indices `j : ↥(subwords μ) → ℕ`. -/
noncomputable def cCoeff {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}
    (_hπ : Irreducible π) (S : PiDeltaStructure p L π n) (a : 𝒪[L]) (r : ℕ) :
    (μ : Word n) → (↥(subwords μ) → ℕ) → 𝒪[L]
  | [], j => by
    classical
    exact if j = jConst [] then a
      else if j = jInd ⟨[], self_mem_subwords []⟩ then π ^ r
      else 0
  | i :: μ', j' => by
    classical
    exact if _hr : μ'.length < r then
      let num := cCoeffNum S i μ' (cCoeff _hπ S a r μ') j'
      if h : π ∣ num then Classical.choose h else 0
    else 0

private theorem cCoeff_nil_jConst {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}
    (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (a : 𝒪[L]) (r : ℕ) :
    cCoeff hπ S a r [] (jConst []) = a := by
  rw [cCoeff]
  split_ifs with h₁
  · rfl
  · exact absurd rfl h₁
  · exact absurd rfl h₁

private theorem cCoeff_nil_jInd {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}
    (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (a : 𝒪[L]) (r : ℕ) :
    cCoeff hπ S a r [] (jInd ⟨[], self_mem_subwords []⟩) = π ^ r := by
  rw [cCoeff]
  split_ifs with h₁ h₂
  · exact absurd h₁ (jInd_ne_jConst _)
  · rfl
  · exact absurd rfl h₂

private theorem mul_cCoeff_cons_of_dvd {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L]
    {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (a : 𝒪[L]) {r : ℕ}
    (i : Fin n) {μ' : Word n} (hr : μ'.length < r) (j' : ↥(subwords (i :: μ')) → ℕ)
    (hdvd : π ∣ cCoeffNum S i μ' (cCoeff hπ S a r μ') j') :
    π * cCoeff hπ S a r (i :: μ') j' = cCoeffNum S i μ' (cCoeff hπ S a r μ') j' := by
  rw [cCoeff]
  dsimp only
  split_ifs
  exact (Classical.choose_spec hdvd).symm

private theorem cCoeffNum_jConst {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}
    (S : PiDeltaStructure p L π n) (i : Fin n) (μ' : Word n)
    (c : (↥(subwords μ') → ℕ) → 𝒪[L]) :
    cCoeffNum S i μ' c (jConst (i :: μ')) = S.phi i (c (jConst μ')) - c (jConst μ') ^ p := by
  classical
  rw [cCoeffNum]
  have h1 : (JSet p μ').filter (fun j ↦ liftCons i μ' j = jConst (i :: μ')) = {jConst μ'} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hj⟩
      exact liftCons_injective i μ' (hj.trans (liftCons_jConst i μ').symm)
    · rintro rfl
      exact ⟨jConst_mem_JSet p μ', liftCons_jConst i μ'⟩
  let f₀ : Fin p → ↥(JSet p μ') := fun _ ↦ ⟨jConst μ', jConst_mem_JSet p μ'⟩
  have h2 : (Finset.univ : Finset (Fin p → ↥(JSet p μ'))).filter
      (fun f ↦ (∑ k : Fin p, liftSub i μ' (f k).1) = jConst (i :: μ')) = {f₀} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hf
      funext k
      apply Subtype.ext
      have hsum : l1Norm (∑ k : Fin p, liftSub i μ' (f k).1) = 0 := by
        rw [hf, l1Norm_jConst]
      rw [l1Norm_sum] at hsum
      have hk0 : l1Norm (liftSub i μ' (f k).1) = 0 :=
        Finset.sum_eq_zero_iff.mp hsum k (Finset.mem_univ k)
      rw [l1Norm_liftSub, l1Norm_eq_zero_iff, ← jConst_eq_zero μ'] at hk0
      exact hk0
    · rintro rfl
      rw [Finset.sum_eq_zero (fun k _ ↦ by
        change liftSub i μ' (jConst μ') = 0
        rw [liftSub_jConst, jConst_eq_zero]), jConst_eq_zero]
  rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton]
  have hp : (∏ k : Fin p, c (f₀ k).1) = c (jConst μ') ^ p := by
    dsimp only [f₀]
    rw [Finset.prod_const, Finset.card_fin]
  rw [hp]

private theorem cCoeffNum_jInd_self_cons {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L]
    {π : 𝒪[L]} (hp : 1 ≤ p) (S : PiDeltaStructure p L π n) (i : Fin n) (μ' : Word n)
    (c : (↥(subwords μ') → ℕ) → 𝒪[L]) :
    cCoeffNum S i μ' c (jInd ⟨i :: μ', self_mem_subwords (i :: μ')⟩) =
      S.phi i (c (jInd ⟨μ', self_mem_subwords μ'⟩)) := by
  classical
  rw [cCoeffNum]
  let selfμ : ↥(subwords μ') := ⟨μ', self_mem_subwords μ'⟩
  have hself : (⟨i :: μ', self_mem_subwords (i :: μ')⟩ : ↥(subwords (i :: μ'))) =
      consSub i μ' selfμ := Subtype.ext (by simp [selfμ])
  have h1 : (JSet p μ').filter
      (fun j ↦ liftCons i μ' j = jInd ⟨i :: μ', self_mem_subwords (i :: μ')⟩) =
        {jInd selfμ} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hj⟩
      rw [hself, ← liftCons_jInd] at hj
      exact liftCons_injective i μ' hj
    · rintro rfl
      refine ⟨jInd_mem_JSet hp selfμ, ?_⟩
      rw [hself, liftCons_jInd]
  have h2 : (Finset.univ : Finset (Fin p → ↥(JSet p μ'))).filter
      (fun f ↦ (∑ k : Fin p, liftSub i μ' (f k).1) =
        jInd ⟨i :: μ', self_mem_subwords (i :: μ')⟩) = ∅ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hf
    have hval := congrFun hf ⟨i :: μ', self_mem_subwords (i :: μ')⟩
    simp only [Finset.sum_apply, liftSub_apply_self_cons, Finset.sum_const_zero,
      jInd_apply_self] at hval
    exact absurd hval (by omega)
  rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, sub_zero]

private theorem sum_filter_liftCons_eq_jInd_of_eq {p n : ℕ} (hp : 1 ≤ p)
    {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}
    (S : PiDeltaStructure p L π n) (i : Fin n) (μ' : Word n)
    (c : (↥(subwords μ') → ℕ) → 𝒪[L]) {σ : ↥(subwords (i :: μ'))} {ν₁ : ↥(subwords μ')}
    (hσ : σ = consSub i μ' ν₁) :
    (∑ j ∈ (JSet p μ').filter (fun j ↦ liftCons i μ' j = jInd σ), S.phi i (c j)) =
      S.phi i (c (jInd ν₁)) := by
  classical
  have hflt : (JSet p μ').filter (fun j ↦ liftCons i μ' j = jInd σ) = {jInd ν₁} := by
    subst hσ
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hj⟩
      rw [← liftCons_jInd] at hj
      exact liftCons_injective i μ' hj
    · rintro rfl
      exact ⟨jInd_mem_JSet hp ν₁, liftCons_jInd i μ' ν₁⟩
  rw [hflt, Finset.sum_singleton]

private theorem sum_filter_liftCons_eq_jInd_of_notMem {p n : ℕ}
    {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}
    (S : PiDeltaStructure p L π n) (i : Fin n) (μ' : Word n)
    (c : (↥(subwords μ') → ℕ) → 𝒪[L]) {σ : ↥(subwords (i :: μ'))}
    (hnr : σ ∉ Set.range (consSub i μ')) :
    (∑ j ∈ (JSet p μ').filter (fun j ↦ liftCons i μ' j = jInd σ), S.phi i (c j)) = 0 := by
  classical
  have hflt : (JSet p μ').filter (fun j ↦ liftCons i μ' j = jInd σ) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, hj⟩
    have hval := congrFun hj σ
    rw [liftCons_eq_zero_of_not_range i μ' j hnr, jInd_apply_self] at hval
    exact absurd hval (by omega)
  rw [hflt, Finset.sum_empty]

private theorem sum_filter_sum_liftSub_eq_jInd_of_eq {p n : ℕ} [hp : Fact p.Prime]
    {L : Type*} [Field L] [ValuativeRel L]
    (i : Fin n) (μ' : Word n) (c : (↥(subwords μ') → ℕ) → 𝒪[L])
    {σ : ↥(subwords (i :: μ'))} {ν₂ : ↥(subwords μ')} (hσ : σ = inclConsSub i μ' ν₂) :
    (∑ f ∈ (Finset.univ : Finset (Fin p → ↥(JSet p μ'))).filter
      (fun f ↦ (∑ k : Fin p, liftSub i μ' (f k).1) = jInd σ), ∏ k : Fin p, c (f k).1) =
      (p : 𝒪[L]) * (c (jInd ν₂) * c (jConst μ') ^ (p - 1)) := by
  classical
  let flt := (Finset.univ : Finset (Fin p → ↥(JSet p μ'))).filter
    (fun f ↦ (∑ k : Fin p, liftSub i μ' (f k).1) = jInd σ)
  let g : Fin p → Fin p → ↥(JSet p μ') := fun k₀ k ↦
    if k = k₀ then ⟨jInd ν₂, jInd_mem_JSet hp.out.one_le ν₂⟩
    else ⟨jConst μ', jConst_mem_JSet p μ'⟩
  have hbij : ∑ f ∈ flt, ∏ k : Fin p, c (f k).1 =
      ∑ k₀ : Fin p, ∏ k : Fin p, c (g k₀ k).1 := by
    refine (Finset.sum_bij (fun k₀ _ ↦ g k₀) ?_ ?_ ?_ ?_).symm
    · intro k₀ _
      simp only [flt, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hσ, ← liftSub_jInd]
      have hsum : (∑ k : Fin p, liftSub i μ' (g k₀ k).1) =
          ∑ k : Fin p, if k = k₀ then liftSub i μ' (jInd ν₂) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [g]
        split_ifs with hk
        · rfl
        · rw [liftSub_jConst, jConst_eq_zero]
      rw [hsum, Finset.sum_ite_eq']
      simp
    · intro k₁ _ k₂ _ hEq
      have hk := congrArg (fun f : Fin p → ↥(JSet p μ') ↦ (f k₁).1) hEq
      have hk1 : (g k₁ k₁).1 = jInd ν₂ := by simp [g]
      have hk2 : (g k₂ k₁).1 = if k₁ = k₂ then jInd ν₂ else jConst μ' := by
        dsimp only [g]
        split_ifs <;> rfl
      rw [hk1, hk2] at hk
      split_ifs at hk with hk12
      · exact hk12
      · exact absurd hk (jInd_ne_jConst ν₂)
    · intro f hf
      simp only [flt, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hl1 : (∑ k : Fin p, l1Norm (f k).1) = 1 := by
        have h0 := congrArg l1Norm hf
        rwa [l1Norm_sum, l1Norm_jInd, Finset.sum_congr rfl (fun k _ ↦ l1Norm_liftSub _ _ _)]
          at h0
      have hne0 : ∃ k₀ : Fin p, l1Norm (f k₀).1 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hz : ∑ k : Fin p, l1Norm (f k).1 = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
        omega
      obtain ⟨k₀, hk₀⟩ := hne0
      have hsingle : l1Norm (f k₀).1 ≤ ∑ k : Fin p, l1Norm (f k).1 :=
        Finset.single_le_sum (fun m _ ↦ Nat.zero_le (l1Norm (f m).1)) (Finset.mem_univ k₀)
      have hk₀1 : l1Norm (f k₀).1 = 1 := by omega
      have hothers : ∀ k : Fin p, k ≠ k₀ → (f k).1 = jConst μ' := by
        intro k hne
        have hpair : l1Norm (f k₀).1 + l1Norm (f k).1 ≤ ∑ m : Fin p, l1Norm (f m).1 := by
          have := Finset.sum_le_univ_sum_of_nonneg (s := ({k₀, k} : Finset (Fin p)))
            (f := fun m ↦ l1Norm (f m).1) fun _ ↦ Nat.zero_le _
          simpa [Finset.sum_pair hne.symm] using this
        have hl0 : l1Norm (f k).1 = 0 := by omega
        rw [l1Norm_eq_zero_iff, ← jConst_eq_zero μ'] at hl0
        exact hl0
      have hfk₀ : (f k₀).1 = jInd ν₂ := by
        have hsum : (∑ k : Fin p, liftSub i μ' (f k).1) = liftSub i μ' (f k₀).1 := by
          refine Finset.sum_eq_single k₀ (fun k _ hne ↦ ?_)
            (fun hk ↦ absurd (Finset.mem_univ _) hk)
          rw [hothers k hne, liftSub_jConst, jConst_eq_zero]
        rw [hsum, hσ, ← liftSub_jInd] at hf
        exact liftSub_injective i μ' hf
      refine ⟨k₀, Finset.mem_univ k₀, funext fun k ↦ Subtype.ext ?_⟩
      dsimp only [g]
      split_ifs with hk
      · subst hk; exact hfk₀.symm
      · exact (hothers k hk).symm
    · intro _ _; rfl
  rw [hbij]
  have hterm : ∀ k₀ : Fin p,
      (∏ k : Fin p, c (g k₀ k).1) = c (jInd ν₂) * c (jConst μ') ^ (p - 1) := by
    intro k₀
    have hsplit := Finset.mul_prod_erase Finset.univ (fun k : Fin p ↦ c (g k₀ k).1)
      (Finset.mem_univ k₀)
    rw [← hsplit]
    have hk₀ : c (g k₀ k₀).1 = c (jInd ν₂) := by simp [g]
    have hrest : ∏ k ∈ Finset.univ.erase k₀, c (g k₀ k).1 = c (jConst μ') ^ (p - 1) := by
      have hc : ∀ k ∈ Finset.univ.erase k₀, c (g k₀ k).1 = c (jConst μ') := by
        intro k hk
        have hne := (Finset.mem_erase.mp hk).1
        simp [g, hne]
      rw [Finset.prod_congr rfl hc, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [hk₀, hrest]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem sum_filter_sum_liftSub_eq_jInd_of_notMem {p n : ℕ}
    {L : Type*} [Field L] [ValuativeRel L]
    (i : Fin n) (μ' : Word n) (c : (↥(subwords μ') → ℕ) → 𝒪[L])
    {σ : ↥(subwords (i :: μ'))} (hnr : σ ∉ Set.range (inclConsSub i μ')) :
    (∑ f ∈ (Finset.univ : Finset (Fin p → ↥(JSet p μ'))).filter
      (fun f ↦ (∑ k : Fin p, liftSub i μ' (f k).1) = jInd σ), ∏ k : Fin p, c (f k).1) = 0 := by
  classical
  have hflt : (Finset.univ : Finset (Fin p → ↥(JSet p μ'))).filter
      (fun f ↦ (∑ k : Fin p, liftSub i μ' (f k).1) = jInd σ) = ∅ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hf
    have hval := congrFun hf σ
    have hzero : ∀ k : Fin p, liftSub i μ' (f k).1 σ = 0 :=
      fun k ↦ liftSub_eq_zero_of_not_range i μ' (f k).1 hnr
    simp only [Finset.sum_apply, hzero, Finset.sum_const_zero, jInd_apply_self] at hval
    exact absurd hval (by omega)
  rw [hflt, Finset.sum_empty]

private lemma cCoeff_inductive_props {p n : ℕ} [hp : Fact p.Prime]
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (a : 𝒪[L]) (r : ℕ) :
    ∀ μ : Word n, μ.length ≤ r →
      (cCoeff hπ S a r μ (jConst μ) = wordDelta S μ a) ∧
      (∀ ν : ↥(subwords μ), π ^ (r - ν.1.length) ∣ cCoeff hπ S a r μ (jInd ν)) ∧
      (Associated (cCoeff hπ S a r μ (jInd ⟨μ, self_mem_subwords μ⟩)) (π ^ (r - μ.length))) ∧
      (∀ j ∈ JSet p μ, 2 ≤ l1Norm j →
        π ^ ((r - μ.length + 1) * l1Norm j - 1) ∣ cCoeff hπ S a r μ j) ∧
      (∀ u : 𝒪[L], wordDelta S μ (a + π ^ r * u) =
        ∑ j ∈ JSet p μ, cCoeff hπ S a r μ j * phiMonom S μ j u) := by
  intro μ
  induction μ with
  | nil =>
    intro _
    refine ⟨cCoeff_nil_jConst hπ S a r, ?_, ?_, ?_, ?_⟩
    · intro ν
      have hν : ν = ⟨[], self_mem_subwords []⟩ :=
        Subtype.ext (isSubword_nil.mp (mem_subwords.mp ν.2))
      subst hν
      rw [cCoeff_nil_jInd]
      exact dvd_refl _
    · rw [cCoeff_nil_jInd, List.length_nil, Nat.sub_zero]
    · intro j hj hl1
      rw [mem_JSet_nil] at hj
      rcases hj with rfl | rfl
      · simp [l1Norm_jConst] at hl1
      · simp [l1Norm_jInd] at hl1
    · intro u
      have hset : JSet p ([] : Word n) = {jConst [], jInd ⟨[], self_mem_subwords []⟩} := by
        ext j
        rw [Finset.mem_insert, Finset.mem_singleton, mem_JSet_nil]
      rw [hset, Finset.sum_pair (jInd_ne_jConst _).symm, cCoeff_nil_jConst, cCoeff_nil_jInd,
        phiMonom_nil, phiMonom_nil, jConst_apply, jInd_apply_self, pow_zero, pow_one, mul_one,
        wordDelta_nil]
  | cons i μ' ih =>
    intro hlen
    have hμ'lt : μ'.length < r := by simpa using hlen
    have hμ'le : μ'.length ≤ r := hμ'lt.le
    rcases ih hμ'le with ⟨ih_const, ih_ind, ih_self, ih_two, ih_exp⟩
    let c := cCoeff hπ S a r μ'
    have hc_all : ∀ g ∈ JSet p μ',
        π ^ ((r - (μ'.length + 1) + 1) * l1Norm g) ∣ c g := by
      intro g hg
      have hd1 : r - (μ'.length + 1) + 1 = r - μ'.length := by omega
      rw [hd1]
      rcases Nat.lt_trichotomy (l1Norm g) 1 with h0 | h1 | h2
      · have hg0 : l1Norm g = 0 := by omega
        rw [hg0, mul_zero, pow_zero]
        exact one_dvd _
      · obtain ⟨ν, rfl⟩ := l1Norm_eq_one_iff_jInd.mp h1
        rw [l1Norm_jInd, mul_one]
        have hνlen : ν.1.length ≤ μ'.length := length_le_of_isSubword (mem_subwords.mp ν.2)
        exact (pow_dvd_pow π (by omega : r - μ'.length ≤ r - ν.1.length)).trans (ih_ind ν)
      · have hexp : (r - μ'.length) * l1Norm g ≤ (r - μ'.length + 1) * l1Norm g - 1 := by
          have : (r - μ'.length + 1) * l1Norm g = (r - μ'.length) * l1Norm g + l1Norm g := by ring
          omega
        exact (pow_dvd_pow π hexp).trans (ih_two g hg h2)
    have hdvd_jInd : ∀ σ : ↥(subwords (i :: μ')),
        π ^ (r - σ.1.length + 1) ∣ cCoeffNum S i μ' c (jInd σ) := by
      intro σ
      rw [cCoeffNum]
      refine dvd_sub ?_ ?_
      · by_cases h₁ : σ ∈ Set.range (consSub i μ')
        · rcases h₁ with ⟨ν₁, hν₁⟩
          rw [sum_filter_liftCons_eq_jInd_of_eq hp.out.one_le S i μ' c hν₁.symm]
          have hlen1 : σ.1.length = ν₁.1.length + 1 := by
            rw [← hν₁, consSub_coe, List.length_cons]
          have hsub1 : ν₁.1.length ≤ μ'.length :=
            length_le_of_isSubword (mem_subwords.mp ν₁.2)
          have hexp : r - ν₁.1.length = r - σ.1.length + 1 := by omega
          rw [← hexp, (S.phi i).pow_dvd_apply_iff hπ]
          exact ih_ind ν₁
        · rw [sum_filter_liftCons_eq_jInd_of_notMem S i μ' c h₁]
          exact dvd_zero _
      · by_cases h₂ : σ ∈ Set.range (inclConsSub i μ')
        · rcases h₂ with ⟨ν₂, hν₂⟩
          rw [sum_filter_sum_liftSub_eq_jInd_of_eq i μ' c hν₂.symm]
          have hlen2 : σ.1.length = ν₂.1.length := by
            rw [← hν₂, inclConsSub_coe]
          rw [hlen2, pow_succ']
          refine mul_dvd_mul (irreducible_dvd_prime L p hπ) ?_
          exact dvd_mul_of_dvd_left (ih_ind ν₂) _
        · rw [sum_filter_sum_liftSub_eq_jInd_of_notMem i μ' c h₂]
          exact dvd_zero _
    have hdvd_two : ∀ j' ∈ JSet p (i :: μ'), 2 ≤ l1Norm j' →
        π ^ ((r - (i :: μ').length + 1) * l1Norm j') ∣ cCoeffNum S i μ' c j' := by
      intro j' _ hl1
      rw [cCoeffNum]
      refine dvd_sub ?_ ?_
      · refine Finset.dvd_sum fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        have hlj : l1Norm j = l1Norm j' := by
          rw [← hj.2, l1Norm_liftCons]
        have hexp : (r - (i :: μ').length + 1) * l1Norm j' ≤
            (r - μ'.length + 1) * l1Norm j - 1 := by
          have h1 : r - μ'.length + 1 = (r - (i :: μ').length + 1) + 1 := by
            simp only [List.length_cons]
            omega
          have hmul' : ((r - (i :: μ').length + 1) + 1) * l1Norm j' =
              (r - (i :: μ').length + 1) * l1Norm j' + l1Norm j' := by
            rw [Nat.add_mul, one_mul]
          calc (r - (i :: μ').length + 1) * l1Norm j'
              ≤ (r - (i :: μ').length + 1) * l1Norm j' + (l1Norm j' - 1) := Nat.le_add_right _ _
            _ = ((r - (i :: μ').length + 1) + 1) * l1Norm j' - 1 := by
                rw [hmul']
                omega
            _ = (r - μ'.length + 1) * l1Norm j - 1 := by rw [← h1, hlj]
        refine (pow_dvd_pow π hexp).trans ?_
        rw [(S.phi i).pow_dvd_apply_iff hπ]
        exact ih_two j hj.1 (hlj ▸ hl1)
      · refine Finset.dvd_sum fun f hf ↦ ?_
        rw [Finset.mem_filter] at hf
        have hl1f : ∑ k : Fin p, l1Norm (f k).1 = l1Norm j' := by
          rw [← hf.2, l1Norm_sum]
          refine Finset.sum_congr rfl fun k _ ↦ (l1Norm_liftSub i μ' (f k).1).symm
        have hprod : ∏ k : Fin p, π ^ ((r - (μ'.length + 1) + 1) * l1Norm (f k).1) ∣
            ∏ k : Fin p, c (f k).1 :=
          Finset.prod_dvd_prod_of_dvd _ _ fun k _ ↦ hc_all (f k).1 (f k).2
        have hpow : ∏ k : Fin p, π ^ ((r - (μ'.length + 1) + 1) * l1Norm (f k).1) =
            π ^ ((r - (i :: μ').length + 1) * l1Norm j') := by
          rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hl1f]
          simp
        exact hpow ▸ hprod
    have hdvd_num : ∀ j' ∈ JSet p (i :: μ'), π ∣ cCoeffNum S i μ' c j' := by
      intro j' hj'
      rcases Nat.lt_trichotomy (l1Norm j') 1 with h0 | h1 | h2
      · have hjc : j' = jConst (i :: μ') := by
          have := l1Norm_eq_zero_iff.mp (by omega : l1Norm j' = 0)
          rwa [← jConst_eq_zero (i :: μ')] at this
        rw [hjc, cCoeffNum_jConst]
        exact (S.phi i).sub_pow_dvd (c (jConst μ'))
      · obtain ⟨σ, rfl⟩ := l1Norm_eq_one_iff_jInd.mp h1
        simpa using (pow_dvd_pow π (by omega : 1 ≤ r - σ.1.length + 1)).trans (hdvd_jInd σ)
      · have hpos : 1 ≤ (r - (i :: μ').length + 1) * l1Norm j' := by
          have h1 : 1 ≤ r - (i :: μ').length + 1 := by omega
          nlinarith
        simpa using (pow_dvd_pow π hpos).trans (hdvd_two j' hj' h2)
    have hmul_cCoeff : ∀ j' ∈ JSet p (i :: μ'),
        π * cCoeff hπ S a r (i :: μ') j' = cCoeffNum S i μ' c j' :=
      fun j' hj' ↦ mul_cCoeff_cons_of_dvd hπ S a i hμ'lt j' (hdvd_num j' hj')
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hmul := hmul_cCoeff (jConst (i :: μ')) (jConst_mem_JSet p (i :: μ'))
      rw [cCoeffNum_jConst] at hmul
      dsimp only [c] at hmul
      rw [ih_const] at hmul
      rw [wordDelta_cons]
      exact eq_piDelta_of_mul_eq hπ (S.phi i) hmul
    · intro σ
      have hmul := hmul_cCoeff (jInd σ) (jInd_mem_JSet hp.out.one_le σ)
      have hd := hdvd_jInd σ
      rw [← hmul, pow_succ'] at hd
      exact (mul_dvd_mul_iff_left hπ.ne_zero).mp hd
    · let selfc : ↥(subwords (i :: μ')) := ⟨i :: μ', self_mem_subwords (i :: μ')⟩
      have hmul := hmul_cCoeff (jInd selfc) (jInd_mem_JSet hp.out.one_le selfc)
      rw [cCoeffNum_jInd_self_cons hp.out.one_le] at hmul
      have hnorm : integerNorm π * integerNorm (cCoeff hπ S a r (i :: μ') (jInd selfc)) =
          integerNorm π ^ (r - μ'.length) := by
        calc integerNorm π * integerNorm (cCoeff hπ S a r (i :: μ') (jInd selfc))
            = integerNorm (π * cCoeff hπ S a r (i :: μ') (jInd selfc)) :=
                (integerNorm_mul _ _).symm
          _ = integerNorm (S.phi i (c (jInd ⟨μ', self_mem_subwords μ'⟩))) := by rw [hmul]
          _ = integerNorm (c (jInd ⟨μ', self_mem_subwords μ'⟩)) :=
                (S.phi i).integerNorm_apply _
          _ = integerNorm (π ^ (r - μ'.length)) :=
                integerNorm_eq_integerNorm_iff_associated.mpr ih_self
          _ = integerNorm π ^ (r - μ'.length) := integerNorm_pow π _
      have hexp : r - μ'.length = (r - (i :: μ').length) + 1 := by
        simp only [List.length_cons]
        omega
      rw [hexp, pow_succ'] at hnorm
      have hπpos : (0 : ℝ) < integerNorm π := integerNorm_pos_iff.mpr hπ.ne_zero
      have hnorm_eq : integerNorm (cCoeff hπ S a r (i :: μ') (jInd selfc)) =
          integerNorm (π ^ (r - (i :: μ').length)) := by
        rw [integerNorm_pow]
        exact mul_left_cancel₀ hπpos.ne' hnorm
      exact integerNorm_eq_integerNorm_iff_associated.mp hnorm_eq
    · intro j' hj' hl1
      have hmul := hmul_cCoeff j' hj'
      have hd := hdvd_two j' hj' hl1
      have hexp : (r - (i :: μ').length + 1) * l1Norm j' =
          ((r - (i :: μ').length + 1) * l1Norm j' - 1) + 1 := by
        have h1 : 1 ≤ r - (i :: μ').length + 1 := by omega
        have h2 : 1 ≤ (r - (i :: μ').length + 1) * l1Norm j' := by nlinarith
        omega
      rw [hexp, pow_succ', ← hmul] at hd
      exact (mul_dvd_mul_iff_left hπ.ne_zero).mp hd
    · intro u
      have hmul_delta : π * wordDelta S (i :: μ') (a + π ^ r * u) =
          S.phi i (wordDelta S μ' (a + π ^ r * u)) - wordDelta S μ' (a + π ^ r * u) ^ p := by
        rw [wordDelta_cons, mul_piDelta]
      have hterm1 : S.phi i (wordDelta S μ' (a + π ^ r * u)) =
          ∑ j' ∈ JSet p (i :: μ'),
            (∑ j ∈ (JSet p μ').filter (fun j ↦ liftCons i μ' j = j'), S.phi i (c j)) *
              phiMonom S (i :: μ') j' u := by
        rw [ih_exp u, map_sum]
        have hrew : ∑ j ∈ JSet p μ', S.phi i (c j * phiMonom S μ' j u) =
            ∑ j ∈ JSet p μ', S.phi i (c j) * phiMonom S (i :: μ') (liftCons i μ' j) u := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, phiMonom_liftCons]
        rw [hrew, ← Finset.sum_fiberwise_of_maps_to
          (fun j hj ↦ liftCons_mem_JSet i hj : ∀ j ∈ JSet p μ', liftCons i μ' j ∈ JSet p (i :: μ'))
          (fun j ↦ S.phi i (c j) * phiMonom S (i :: μ') (liftCons i μ' j) u)]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(Finset.mem_filter.mp hj).2]
      have hterm2 : wordDelta S μ' (a + π ^ r * u) ^ p =
          ∑ j' ∈ JSet p (i :: μ'),
            (∑ f ∈ (Finset.univ : Finset (Fin p → ↥(JSet p μ'))).filter
              (fun f ↦ (∑ k : Fin p, liftSub i μ' (f k).1) = j'), ∏ k : Fin p, c (f k).1) *
              phiMonom S (i :: μ') j' u := by
        rw [ih_exp u, ← Finset.sum_coe_sort (JSet p μ'), Fintype.sum_pow]
        have hrew : (∑ f : Fin p → ↥(JSet p μ'), ∏ k : Fin p, c (f k).1 * phiMonom S μ' (f k).1 u) =
            ∑ f : Fin p → ↥(JSet p μ'),
              (∏ k : Fin p, c (f k).1) *
                phiMonom S (i :: μ') (∑ k : Fin p, liftSub i μ' (f k).1) u := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.prod_mul_distrib, phiMonom_sum]
          congr 1
          exact Finset.prod_congr rfl fun k _ ↦ (phiMonom_liftSub S i μ' (f k).1 u).symm
        rw [hrew, ← Finset.sum_fiberwise_of_maps_to
          (fun f _ ↦ sum_liftSub_mem_JSet i f :
            ∀ f ∈ (Finset.univ : Finset (Fin p → ↥(JSet p μ'))),
              (∑ k : Fin p, liftSub i μ' (f k).1) ∈ JSet p (i :: μ'))
          (fun f ↦ (∏ k : Fin p, c (f k).1) *
            phiMonom S (i :: μ') (∑ k : Fin p, liftSub i μ' (f k).1) u)]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        rw [(Finset.mem_filter.mp hf).2]
      rw [hterm1, hterm2, ← Finset.sum_sub_distrib] at hmul_delta
      have hnum : (∑ j' ∈ JSet p (i :: μ'),
          ((∑ j ∈ (JSet p μ').filter (fun j ↦ liftCons i μ' j = j'), S.phi i (c j)) *
              phiMonom S (i :: μ') j' u -
            (∑ f ∈ (Finset.univ : Finset (Fin p → ↥(JSet p μ'))).filter
              (fun f ↦ (∑ k : Fin p, liftSub i μ' (f k).1) = j'), ∏ k : Fin p, c (f k).1) *
              phiMonom S (i :: μ') j' u)) =
          π * ∑ j' ∈ JSet p (i :: μ'),
            cCoeff hπ S a r (i :: μ') j' * phiMonom S (i :: μ') j' u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' hj' ↦ ?_
        rw [← sub_mul, ← cCoeffNum, ← hmul_cCoeff j' hj', mul_assoc]
      rw [hnum] at hmul_delta
      exact mul_left_cancel₀ hπ.ne_zero hmul_delta

section Bounds

variable {p n : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]

/-- Taylor expansion of `δ_μ(a + π^r u)` in the Frobenius monomials `∏_{ν ≤ μ} φ_ν(u)^{j(ν)}`
indexed by `j ∈ J_μ`. -/
theorem wordDelta_add_pow_mul_eq {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length ≤ r) (u : 𝒪[L]) :
    wordDelta S μ (a + π ^ r * u) =
      ∑ j ∈ JSet p μ, cCoeff hπ S a r μ j * ∏ ν : ↥(subwords μ), wordPhi S ν.1 u ^ j ν :=
  (cCoeff_inductive_props hπ S a r μ hμ).2.2.2.2 u

/-- The constant-term Taylor coefficient `c_a(j_const, μ)` equals `δ_μ(a)`. -/
theorem cCoeff_jConst {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length ≤ r) :
    cCoeff hπ S a r μ (jConst μ) = wordDelta S μ a :=
  (cCoeff_inductive_props hπ S a r μ hμ).1

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
/-- The constant-term Taylor coefficient has normalized norm at most `1`. -/
theorem integerNorm_cCoeff_jConst_le {π : 𝒪[L]} (_hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (a : 𝒪[L]) (r : ℕ) (μ : Word n) :
    integerNorm (cCoeff _hπ S a r μ (jConst μ)) ≤ 1 :=
  integerNorm_le_one _

/-- Divisibility of the linear Taylor coefficients `c_a(j_ν, μ)` by `π ^ (r - |ν|)`. -/
theorem pow_dvd_cCoeff_jInd {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length ≤ r) (ν : ↥(subwords μ)) :
    π ^ (r - ν.1.length) ∣ cCoeff hπ S a r μ (jInd ν) :=
  (cCoeff_inductive_props hπ S a r μ hμ).2.1 ν

/-- Normalized norm bound for the linear Taylor coefficients `c_a(j_ν, μ)`. -/
theorem integerNorm_cCoeff_jInd_le {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length ≤ r) (ν : ↥(subwords μ)) :
    integerNorm (cCoeff hπ S a r μ (jInd ν)) ≤ integerNorm π ^ (r - ν.1.length) :=
  (integerNorm_le_norm_pow_iff_pow_dvd hπ).mpr (pow_dvd_cCoeff_jInd hπ S a hμ ν)

/-- The top linear Taylor coefficient `c_a(j_μ, μ)` is associated to `π ^ (r - |μ|)`. -/
theorem associated_cCoeff_jInd_self {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length ≤ r) :
    Associated (cCoeff hπ S a r μ (jInd ⟨μ, self_mem_subwords μ⟩)) (π ^ (r - μ.length)) :=
  (cCoeff_inductive_props hπ S a r μ hμ).2.2.1

/-- Exact normalized norm of the top linear Taylor coefficient `c_a(j_μ, μ)`. -/
theorem integerNorm_cCoeff_jInd_self {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length ≤ r) :
    integerNorm (cCoeff hπ S a r μ (jInd ⟨μ, self_mem_subwords μ⟩)) =
      integerNorm π ^ (r - μ.length) := by
  rw [integerNorm_eq_integerNorm_iff_associated.mpr (associated_cCoeff_jInd_self hπ S a hμ),
    integerNorm_pow]

/-- Divisibility of higher-degree Taylor coefficients (`|j|_1 ≥ 2`) by
`π ^ ((r - |μ| + 1) * |j|_1 - 1)`. -/
theorem pow_dvd_cCoeff_of_two_le_l1Norm {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length ≤ r)
    {j : ↥(subwords μ) → ℕ} (hj : j ∈ JSet p μ) (hl : 2 ≤ l1Norm j) :
    π ^ ((r - μ.length + 1) * l1Norm j - 1) ∣ cCoeff hπ S a r μ j :=
  (cCoeff_inductive_props hπ S a r μ hμ).2.2.2.1 j hj hl

/-- Normalized norm bound for higher-degree Taylor coefficients (`|j|_1 ≥ 2`). -/
theorem integerNorm_cCoeff_of_two_le_l1Norm {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length ≤ r)
    {j : ↥(subwords μ) → ℕ} (hj : j ∈ JSet p μ) (hl : 2 ≤ l1Norm j) :
    integerNorm (cCoeff hπ S a r μ j) ≤
      integerNorm π ^ ((r - μ.length + 1) * l1Norm j - 1) :=
  (integerNorm_le_norm_pow_iff_pow_dvd hπ).mpr
    (pow_dvd_cCoeff_of_two_le_l1Norm hπ S a hμ hj hl)

/-- Characterization of unit Taylor coefficients among non-constant multi-indices `j ∈ J_μ`:
`c_a(j, μ)` is a unit if and only if `j = j_μ` and `|μ| = r`. -/
theorem isUnit_cCoeff_iff {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length ≤ r) {j : ↥(subwords μ) → ℕ}
    (hj : j ∈ JSet p μ) (hne : j ≠ jConst μ) :
    IsUnit (cCoeff hπ S a r μ j) ↔
      j = jInd ⟨μ, self_mem_subwords μ⟩ ∧ μ.length = r := by
  constructor
  · intro hu
    rcases Nat.lt_trichotomy (l1Norm j) 1 with h0 | h1 | h2
    · have hj0 : j = jConst μ := by
        have := l1Norm_eq_zero_iff.mp (by omega : l1Norm j = 0)
        rwa [← jConst_eq_zero μ] at this
      exact absurd hj0 hne
    · obtain ⟨ν, rfl⟩ := l1Norm_eq_one_iff_jInd.mp h1
      have hdvd := pow_dvd_cCoeff_jInd hπ S a hμ ν
      have hpu : IsUnit (π ^ (r - ν.1.length)) := isUnit_of_dvd_unit hdvd hu
      have hzero : r - ν.1.length = 0 := by
        by_contra hnz
        exact hπ.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self π hnz) hpu)
      have hνle : ν.1.length ≤ μ.length := length_le_of_isSubword (mem_subwords.mp ν.2)
      have hlen : μ.length = r := by omega
      have hνlen : ν.1.length = μ.length := by omega
      have hνeq : ν = ⟨μ, self_mem_subwords μ⟩ :=
        Subtype.ext (eq_of_isSubword_of_length_eq (mem_subwords.mp ν.2) hνlen)
      exact ⟨congrArg jInd hνeq, hlen⟩
    · have hdvd := pow_dvd_cCoeff_of_two_le_l1Norm hπ S a hμ hj h2
      have hpos : (r - μ.length + 1) * l1Norm j - 1 ≠ 0 := by
        have h1 : 1 ≤ r - μ.length + 1 := by omega
        have h2' : 2 ≤ (r - μ.length + 1) * l1Norm j := by nlinarith
        omega
      exact absurd (isUnit_of_dvd_unit ((dvd_pow_self π hpos).trans hdvd) hu) hπ.not_isUnit
  · rintro ⟨rfl, hlen⟩
    have hass := associated_cCoeff_jInd_self hπ S a hμ
    rw [hlen, Nat.sub_self, pow_zero] at hass
    exact hass.isUnit_iff.mpr isUnit_one

/-- Combined Taylor expansion, $\pi$-adic norm estimates, and unit characterization for
$\delta_\mu(a + \pi^r u)$ (`|μ| ≤ r`). -/
theorem lma1 {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (a : 𝒪[L])
    {r : ℕ} {μ : Word n} (hμ : μ.length ≤ r) :
    (∀ u : 𝒪[L], wordDelta S μ (a + π ^ r * u) =
      ∑ j ∈ JSet p μ, cCoeff hπ S a r μ j *
        ∏ ν : ↥(subwords μ), wordPhi S ν.1 u ^ j ν) ∧
    (integerNorm (cCoeff hπ S a r μ (jConst μ)) ≤ 1 ∧
      cCoeff hπ S a r μ (jConst μ) = wordDelta S μ a) ∧
    ((∀ ν : ↥(subwords μ),
        integerNorm (cCoeff hπ S a r μ (jInd ν)) ≤ integerNorm π ^ (r - ν.1.length)) ∧
      integerNorm (cCoeff hπ S a r μ (jInd ⟨μ, self_mem_subwords μ⟩)) =
        integerNorm π ^ (r - μ.length)) ∧
    (∀ j ∈ JSet p μ, 2 ≤ l1Norm j →
      integerNorm (cCoeff hπ S a r μ j) ≤
        integerNorm π ^ ((r - μ.length + 1) * l1Norm j - 1)) ∧
    (∀ j ∈ JSet p μ, j ≠ jConst μ →
      (IsUnit (cCoeff hπ S a r μ j) ↔
        j = jInd ⟨μ, self_mem_subwords μ⟩ ∧ μ.length = r)) :=
  ⟨wordDelta_add_pow_mul_eq hπ S a hμ,
    ⟨integerNorm_cCoeff_jConst_le hπ S a r μ, cCoeff_jConst hπ S a hμ⟩,
    ⟨integerNorm_cCoeff_jInd_le hπ S a hμ, integerNorm_cCoeff_jInd_self hπ S a hμ⟩,
    fun _ hj hl ↦ integerNorm_cCoeff_of_two_le_l1Norm hπ S a hμ hj hl,
    fun _ hj hne ↦ isUnit_cCoeff_iff hπ S a hμ hj hne⟩

/-- When `|μ| < r`, every Taylor coefficient `c_a(j, μ)` (`j ∈ J_μ`) is divisible by
`π ^ |j|_1`. -/
theorem pow_l1Norm_dvd_cCoeff_of_lt {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length < r)
    {j : ↥(subwords μ) → ℕ} (hj : j ∈ JSet p μ) :
    π ^ l1Norm j ∣ cCoeff hπ S a r μ j := by
  rcases Nat.lt_trichotomy (l1Norm j) 1 with h0 | h1 | h2
  · have hl0 : l1Norm j = 0 := by omega
    rw [hl0, pow_zero]
    exact one_dvd _
  · obtain ⟨ν, rfl⟩ := l1Norm_eq_one_iff_jInd.mp h1
    rw [l1Norm_jInd]
    have hν : ν.1.length ≤ μ.length := length_le_of_isSubword (mem_subwords.mp ν.2)
    exact (pow_dvd_pow π (by omega : 1 ≤ r - ν.1.length)).trans
      (pow_dvd_cCoeff_jInd hπ S a hμ.le ν)
  · have hexp : l1Norm j ≤ (r - μ.length + 1) * l1Norm j - 1 := by
      have h2r : 2 ≤ r - μ.length + 1 := by omega
      have hmul : 2 * l1Norm j ≤ (r - μ.length + 1) * l1Norm j := Nat.mul_le_mul_right _ h2r
      omega
    exact (pow_dvd_pow π hexp).trans (pow_dvd_cCoeff_of_two_le_l1Norm hπ S a hμ.le hj h2)

/-- When `|μ| = r`, every Taylor coefficient `c_a(j, μ)` (`j ∈ J_μ`) is divisible by
`π ^ (|j|_1 - 1)`. -/
theorem pow_l1Norm_sub_one_dvd_cCoeff_of_eq {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length = r)
    {j : ↥(subwords μ) → ℕ} (hj : j ∈ JSet p μ) :
    π ^ (l1Norm j - 1) ∣ cCoeff hπ S a r μ j := by
  rcases Nat.lt_trichotomy (l1Norm j) 1 with h0 | h1 | h2
  · have hl0 : l1Norm j = 0 := by omega
    rw [hl0, Nat.zero_sub, pow_zero]
    exact one_dvd _
  · rw [h1, Nat.sub_self, pow_zero]
    exact one_dvd _
  · have hdvd := pow_dvd_cCoeff_of_two_le_l1Norm hπ S a hμ.le hj h2
    rwa [hμ, Nat.sub_self, zero_add, one_mul] at hdvd

private theorem pow_sub_length_dvd_cCoeff_of_ne_jConst {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (a : 𝒪[L]) {r : ℕ} {μ : Word n} (hμ : μ.length ≤ r)
    {j : ↥(subwords μ) → ℕ} (hj : j ∈ JSet p μ) (hne : j ≠ jConst μ) :
    π ^ (r - μ.length) ∣ cCoeff hπ S a r μ j := by
  rcases Nat.lt_trichotomy (l1Norm j) 1 with h0 | h1 | h2
  · have hj0 : j = jConst μ := by
      have := l1Norm_eq_zero_iff.mp (by omega : l1Norm j = 0)
      rwa [← jConst_eq_zero μ] at this
    exact absurd hj0 hne
  · obtain ⟨ν, rfl⟩ := l1Norm_eq_one_iff_jInd.mp h1
    have hν : ν.1.length ≤ μ.length := length_le_of_isSubword (mem_subwords.mp ν.2)
    exact (pow_dvd_pow π (by omega : r - μ.length ≤ r - ν.1.length)).trans
      (pow_dvd_cCoeff_jInd hπ S a hμ ν)
  · have hexp : r - μ.length ≤ (r - μ.length + 1) * l1Norm j - 1 := by
      have hmul : (r - μ.length + 1) * 2 ≤ (r - μ.length + 1) * l1Norm j :=
        Nat.mul_le_mul_left _ h2
      omega
    exact (pow_dvd_pow π hexp).trans (pow_dvd_cCoeff_of_two_le_l1Norm hπ S a hμ hj h2)

end Bounds

end TaylorExpansion

section ExampleN2

variable {p n : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]

private theorem subword_singleton_eq {i : Fin n} {ν : Word n} (hν : IsSubword ν [i]) :
    ν = [] ∨ ν = [i] := by
  rw [isSubword_cons_iff, isSubword_nil] at hν
  rcases hν with rfl | ⟨ν', rfl, hν'⟩
  · exact Or.inl rfl
  · rw [isSubword_nil.mp hν']
    exact Or.inr rfl

private theorem subword_pair_eq {i₂ i₁ : Fin n} {ν : Word n} (hν : IsSubword ν [i₂, i₁]) :
    ν = [] ∨ ν = [i₁] ∨ ν = [i₂] ∨ ν = [i₂, i₁] := by
  rw [isSubword_cons_iff] at hν
  rcases hν with h₁ | ⟨ν', rfl, hν'⟩
  · rcases subword_singleton_eq h₁ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases subword_singleton_eq hν' with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private theorem sum_filter_factor_pow {α : Type*} {R : Type*} [CommRing R] {β : Type*}
    (t : Finset β) (s : Finset α) (e : β → α) (he_inj : Function.Injective e)
    (he_mem : ∀ b ∈ t, e b ∈ s) (q : β → R) :
    ∃ c : α → R, ∀ m : α → R,
      ∑ x ∈ s, c x * m x = ∑ b ∈ t, q b * m (e b) := by
  classical
  refine ⟨fun x ↦ if h : x ∈ t.image e then q (Classical.choose (Finset.mem_image.mp h)) else 0,
    fun m ↦ ?_⟩
  have hsub : t.image e ⊆ s := Finset.image_subset_iff.mpr he_mem
  rw [← Finset.sum_subset hsub (fun x _ hnx ↦ by simp [hnx]),
    Finset.sum_image (fun a _ b _ hab ↦ he_inj hab)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have him : e b ∈ t.image e := Finset.mem_image_of_mem e hb
  dsimp only
  split_ifs
  have hspec := Classical.choose_spec (Finset.mem_image.mp him)
  rw [he_inj hspec.2]

/-- First-order Taylor expansion of `δ_i(a + π^r u)`:
`δ_i(a + π^r u) = δ_i(a) + π^(r - 1) ∑_{k₁ + k₂ ≥ 1} c(k₁, k₂) u^{k₁} φ_i(u)^{k₂}` for `r ≥ 1`. -/
theorem wordDelta_singleton_add_pow_mul {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (a : 𝒪[L]) {r : ℕ} (hr : 1 ≤ r) (i : Fin n) :
    ∃ c : ℕ × ℕ → 𝒪[L], ∀ u : 𝒪[L],
      wordDelta S [i] (a + π ^ r * u) = wordDelta S [i] a +
        π ^ (r - 1) * ∑ e ∈ (Finset.range (p + 1) ×ˢ Finset.range 2).filter
          (fun e : ℕ × ℕ ↦ 1 ≤ e.1 + e.2),
          c e * u ^ e.1 * S.phi i u ^ e.2 := by
  classical
  let ν₀ : ↥(subwords [i]) := ⟨[], nil_mem_subwords [i]⟩
  let ν₁ : ↥(subwords [i]) := ⟨[i], self_mem_subwords [i]⟩
  have hne01 : ν₀ ≠ ν₁ := fun h ↦ by simpa [ν₀, ν₁] using congrArg Subtype.val h
  have huniv : (Finset.univ : Finset ↥(subwords [i])) = {ν₀, ν₁} := by
    ext ν
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff]
    exact subword_singleton_eq (mem_subwords.mp ν.2)
  let e : (↥(subwords [i]) → ℕ) → ℕ × ℕ := fun j ↦ (j ν₀, j ν₁)
  have he_inj : Function.Injective e := by
    intro j₁ j₂ h
    ext ν
    rcases subword_singleton_eq (mem_subwords.mp ν.2) with h0 | h1
    · have : ν = ν₀ := Subtype.ext h0; subst this; exact (Prod.ext_iff.mp h).1
    · have : ν = ν₁ := Subtype.ext h1; subst this; exact (Prod.ext_iff.mp h).2
  have hl1_eq : ∀ j : ↥(subwords [i]) → ℕ, l1Norm j = j ν₀ + j ν₁ := fun j ↦ by
    rw [l1Norm_apply, huniv, Finset.sum_pair hne01]
  have hmon : ∀ (j : ↥(subwords [i]) → ℕ) (u : 𝒪[L]),
      (∏ ν : ↥(subwords [i]), wordPhi S ν.1 u ^ j ν) = u ^ j ν₀ * S.phi i u ^ j ν₁ := fun j u ↦ by
    rw [huniv, Finset.prod_pair hne01, wordPhi_nil, RingEquiv.refl_apply, wordPhi_singleton_apply]
  let t : Finset (↥(subwords [i]) → ℕ) := (JSet p [i]).erase (jConst [i])
  let s : Finset (ℕ × ℕ) :=
    (Finset.range (p + 1) ×ˢ Finset.range 2).filter (fun e : ℕ × ℕ ↦ 1 ≤ e.1 + e.2)
  have he_mem : ∀ j ∈ t, e j ∈ s := by
    intro j hj
    rw [Finset.mem_erase] at hj
    simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range, e]
    have hl1 : l1Norm j ≤ p := by simpa using l1Norm_le_of_mem_JSet hp.out.one_le hj.2
    have h0le : j ν₀ ≤ p := by have := hl1_eq j; omega
    have h1lt : j ν₁ < 2 := by
      rw [mem_JSet] at hj
      rcases hj.2 with ⟨hj1, _⟩ | rfl
      · change j ν₁ = 0 at hj1; omega
      · rw [jInd_apply_self]; omega
    have hpos : 1 ≤ j ν₀ + j ν₁ := by
      by_contra hlt
      have hj0 : j = jConst [i] := by
        have := l1Norm_eq_zero_iff.mp (by rw [hl1_eq]; omega : l1Norm j = 0)
        rwa [← jConst_eq_zero [i]] at this
      exact hj.1 hj0
    exact ⟨⟨Nat.lt_succ_of_le h0le, h1lt⟩, hpos⟩
  have hlen : ([i] : Word n).length ≤ r := by simpa using hr
  have hdvd : ∀ j ∈ t, π ^ (r - 1) ∣ cCoeff hπ S a r [i] j := by
    intro j hj; rw [Finset.mem_erase] at hj
    simpa using pow_sub_length_dvd_cCoeff_of_ne_jConst hπ S a hlen hj.2 hj.1
  let q : (↥(subwords [i]) → ℕ) → 𝒪[L] := fun j ↦
    if hj : j ∈ t then Classical.choose (hdvd j hj) else 0
  have hq : ∀ j ∈ t, π ^ (r - 1) * q j = cCoeff hπ S a r [i] j := fun j hj ↦ by
    dsimp only [q]
    split_ifs
    exact (Classical.choose_spec (hdvd j hj)).symm
  obtain ⟨c, hc⟩ := sum_filter_factor_pow t s e he_inj he_mem q
  refine ⟨c, fun u ↦ ?_⟩
  rw [wordDelta_add_pow_mul_eq hπ S a hlen u,
    ← Finset.add_sum_erase (JSet p [i]) _ (jConst_mem_JSet p [i]),
    cCoeff_jConst hπ S a hlen]
  have hconst_prod : (∏ ν : ↥(subwords [i]), wordPhi S ν.1 u ^ jConst [i] ν) = 1 := by
    simp [jConst_apply]
  rw [hconst_prod, mul_one]
  congr 1
  simp_rw [mul_assoc]
  rw [hc (fun x ↦ u ^ x.1 * S.phi i u ^ x.2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← mul_assoc, hq j hj, hmon j u]

/-- Second-order Taylor expansion of `δ_{i₂}(δ_{i₁}(a + π^r u))`:
`δ_{i₂}(δ_{i₁}(a + π^r u))` equals `δ_{i₂}(δ_{i₁}(a))` plus `π^(r - 2)` times a non-constant
polynomial in `u`, `φ_{i₁}(u)`, `φ_{i₂}(u)`, and `φ_{i₂}(φ_{i₁}(u))` for `r ≥ 2`. -/
theorem wordDelta_pair_add_pow_mul {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (a : 𝒪[L]) {r : ℕ} (hr : 2 ≤ r) (i₂ i₁ : Fin n) :
    ∃ c : ℕ × ℕ × ℕ × ℕ → 𝒪[L], ∀ u : 𝒪[L],
      wordDelta S [i₂, i₁] (a + π ^ r * u) = wordDelta S [i₂, i₁] a +
        π ^ (r - 2) * ∑ e ∈ (Finset.range (p ^ 2 + 1) ×ˢ Finset.range (p ^ 2 + 1) ×ˢ
          Finset.range (p ^ 2 + 1) ×ˢ Finset.range 2).filter
          (fun e : ℕ × ℕ × ℕ × ℕ ↦ 1 ≤ e.1 + e.2.1 + e.2.2.1 + e.2.2.2),
          c e * u ^ e.1 * S.phi i₁ u ^ e.2.1 * S.phi i₂ u ^ e.2.2.1 *
            S.phi i₂ (S.phi i₁ u) ^ e.2.2.2 := by
  classical
  let μ : Word n := [i₂, i₁]
  let ν₀ : ↥(subwords μ) := ⟨[], nil_mem_subwords μ⟩
  let ν₁ : ↥(subwords μ) := ⟨[i₁], mem_subwords.mpr (isSubword_cons_self i₂ [i₁])⟩
  let ν₂ : ↥(subwords μ) := ⟨[i₂], mem_subwords.mpr (by
    rw [isSubword_cons_iff]
    exact Or.inr ⟨[], rfl, nil_isSubword [i₁]⟩)⟩
  let ν₁₂ : ↥(subwords μ) := ⟨μ, self_mem_subwords μ⟩
  have hne01 : ν₀ ≠ ν₁ := fun h ↦ by simpa [ν₀, ν₁] using congrArg Subtype.val h
  have hne02 : ν₀ ≠ ν₂ := fun h ↦ by simpa [ν₀, ν₂] using congrArg Subtype.val h
  have hne012 : ν₀ ≠ ν₁₂ := fun h ↦ by simpa [ν₀, ν₁₂, μ] using congrArg Subtype.val h
  have hne112 : ν₁ ≠ ν₁₂ := fun h ↦ by
    have := congrArg (fun x : ↥(subwords μ) ↦ x.1.length) h
    simp [ν₁, ν₁₂, μ] at this
  have hne212 : ν₂ ≠ ν₁₂ := fun h ↦ by
    have := congrArg (fun x : ↥(subwords μ) ↦ x.1.length) h
    simp [ν₂, ν₁₂, μ] at this
  let e : (↥(subwords μ) → ℕ) → ℕ × ℕ × ℕ × ℕ := fun j ↦
    (j ν₀, j ν₁, if i₂ = i₁ then 0 else j ν₂, j ν₁₂)
  have he_inj : Function.Injective e := by
    intro j₁ j₂ h
    have hp := Prod.ext_iff.mp h
    have hp2 := Prod.ext_iff.mp hp.2
    have hp3 := Prod.ext_iff.mp hp2.2
    ext ν
    have hν := subword_pair_eq (mem_subwords.mp ν.2)
    rcases hν with h0 | h1 | h2 | h12
    · have : ν = ν₀ := Subtype.ext h0; subst this; exact hp.1
    · have : ν = ν₁ := Subtype.ext h1; subst this; exact hp2.1
    · by_cases hi : i₂ = i₁
      · have : ν = ν₁ := Subtype.ext (by simp [ν₁, h2, hi]); subst this; exact hp2.1
      · have : ν = ν₂ := Subtype.ext h2; subst this
        have h3 := hp3.1
        dsimp only [e] at h3
        simpa [hi] using h3
    · have : ν = ν₁₂ := Subtype.ext h12; subst this; exact hp3.2
  have hl1_eq : ∀ j : ↥(subwords μ) → ℕ,
      l1Norm j = (e j).1 + (e j).2.1 + (e j).2.2.1 + (e j).2.2.2 := by
    intro j
    rw [l1Norm_apply]
    by_cases hi : i₂ = i₁
    · have huniv : (Finset.univ : Finset ↥(subwords μ)) = {ν₀, ν₁, ν₁₂} := by
        ext ν
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Subtype.ext_iff]
        rcases subword_pair_eq (mem_subwords.mp ν.2) with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inl (by simp [ν₁, h, hi]))
        · exact Or.inr (Or.inr h)
      rw [huniv, Finset.sum_insert (by simp [hne01, hne012]),
        Finset.sum_pair hne112]
      simp [e, hi]; ring
    · have hne12 : ν₁ ≠ ν₂ := fun h ↦ hi (by
        have := congrArg Subtype.val h
        simpa [ν₁, ν₂] using this.symm)
      have huniv : (Finset.univ : Finset ↥(subwords μ)) = {ν₀, ν₁, ν₂, ν₁₂} := by
        ext ν
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Subtype.ext_iff]
        exact subword_pair_eq (mem_subwords.mp ν.2)
      rw [huniv, Finset.sum_insert (by simp [hne01, hne02, hne012]),
        Finset.sum_insert (by simp [hne12, hne112]), Finset.sum_pair hne212]
      simp [e, hi]; ring
  have hmon : ∀ (j : ↥(subwords μ) → ℕ) (u : 𝒪[L]),
      (∏ ν : ↥(subwords μ), wordPhi S ν.1 u ^ j ν) =
        u ^ (e j).1 * S.phi i₁ u ^ (e j).2.1 * S.phi i₂ u ^ (e j).2.2.1 *
          S.phi i₂ (S.phi i₁ u) ^ (e j).2.2.2 := by
    intro j u
    by_cases hi : i₂ = i₁
    · have huniv : (Finset.univ : Finset ↥(subwords μ)) = {ν₀, ν₁, ν₁₂} := by
        ext ν
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Subtype.ext_iff]
        rcases subword_pair_eq (mem_subwords.mp ν.2) with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inl (by simp [ν₁, h, hi]))
        · exact Or.inr (Or.inr h)
      rw [huniv, Finset.prod_insert (by simp [hne01, hne012]), Finset.prod_pair hne112]
      simp [e, hi, ν₀, ν₁, ν₁₂, μ, mul_assoc]
    · have hne12 : ν₁ ≠ ν₂ := fun h ↦ hi (by
        have := congrArg Subtype.val h
        simpa [ν₁, ν₂] using this.symm)
      have huniv : (Finset.univ : Finset ↥(subwords μ)) = {ν₀, ν₁, ν₂, ν₁₂} := by
        ext ν
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Subtype.ext_iff]
        exact subword_pair_eq (mem_subwords.mp ν.2)
      rw [huniv, Finset.prod_insert (by simp [hne01, hne02, hne012]),
        Finset.prod_insert (by simp [hne12, hne112]), Finset.prod_pair hne212]
      simp [e, hi, ν₀, ν₁, ν₂, ν₁₂, μ, mul_assoc]
  let t : Finset (↥(subwords μ) → ℕ) := (JSet p μ).erase (jConst μ)
  let s : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (Finset.range (p ^ 2 + 1) ×ˢ Finset.range (p ^ 2 + 1) ×ˢ
      Finset.range (p ^ 2 + 1) ×ˢ Finset.range 2).filter
      (fun e : ℕ × ℕ × ℕ × ℕ ↦ 1 ≤ e.1 + e.2.1 + e.2.2.1 + e.2.2.2)
  have he_mem : ∀ j ∈ t, e j ∈ s := by
    intro j hj
    rw [Finset.mem_erase] at hj
    simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hl1 : l1Norm j ≤ p ^ 2 := by
      simpa [μ] using l1Norm_le_of_mem_JSet hp.out.one_le hj.2
    have hsum := hl1_eq j
    have h0lt : (e j).1 < p ^ 2 + 1 := by omega
    have h1lt : (e j).2.1 < p ^ 2 + 1 := by omega
    have h2lt : (e j).2.2.1 < p ^ 2 + 1 := by omega
    have h12lt : (e j).2.2.2 < 2 := by
      dsimp only [e]
      rw [mem_JSet] at hj
      rcases hj.2 with ⟨hj12, _⟩ | rfl
      · change j ν₁₂ = 0 at hj12
        omega
      · rw [jInd_apply_self]
        omega
    have hpos : 1 ≤ (e j).1 + (e j).2.1 + (e j).2.2.1 + (e j).2.2.2 := by
      by_contra hlt
      have hj0 : j = jConst μ := by
        have := l1Norm_eq_zero_iff.mp (by rw [hsum]; omega : l1Norm j = 0)
        rwa [← jConst_eq_zero μ] at this
      exact hj.1 hj0
    exact ⟨⟨h0lt, h1lt, h2lt, h12lt⟩, hpos⟩
  have hlen : μ.length ≤ r := by simpa [μ] using hr
  have hdvd : ∀ j ∈ t, π ^ (r - 2) ∣ cCoeff hπ S a r μ j := by
    intro j hj
    rw [Finset.mem_erase] at hj
    simpa [μ] using pow_sub_length_dvd_cCoeff_of_ne_jConst hπ S a hlen hj.2 hj.1
  let q : (↥(subwords μ) → ℕ) → 𝒪[L] := fun j ↦
    if hj : j ∈ t then Classical.choose (hdvd j hj) else 0
  have hq : ∀ j ∈ t, π ^ (r - 2) * q j = cCoeff hπ S a r μ j := by
    intro j hj
    dsimp only [q]
    split_ifs
    exact (Classical.choose_spec (hdvd j hj)).symm
  obtain ⟨c, hc⟩ := sum_filter_factor_pow t s e he_inj he_mem q
  refine ⟨c, fun u ↦ ?_⟩
  rw [wordDelta_add_pow_mul_eq hπ S a hlen u,
    ← Finset.add_sum_erase (JSet p μ) _ (jConst_mem_JSet p μ),
    cCoeff_jConst hπ S a hlen]
  have hconst_prod : (∏ ν : ↥(subwords μ), wordPhi S ν.1 u ^ jConst μ ν) = 1 := by
    simp [jConst_apply]
  rw [hconst_prod, mul_one]
  congr 1
  have hm := hc (fun x ↦ u ^ x.1 * S.phi i₁ u ^ x.2.1 * S.phi i₂ u ^ x.2.2.1 *
    S.phi i₂ (S.phi i₁ u) ^ x.2.2.2)
  simp_rw [mul_assoc] at hm ⊢
  rw [hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← mul_assoc, hq j hj, hmon j u]
  ring

end ExampleN2

section TauHomSection

/-! ### Extending multi-indices and constructing the algebra homomorphism `τ_a` -/

/-- Extend a multi-index `j : ↥(subwords μ) → ℕ` (for `μ ∈ wordsLe n r`) by `0` outside
`subwords μ` to a finitely supported function on `↥(wordsLe n r)`. -/
@[expose]
noncomputable def toWordsLeFinsupp {n r : ℕ} {μ : Word n} (_hμ : μ ∈ wordsLe n r)
    (j : ↥(subwords μ) → ℕ) : ↥(wordsLe n r) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ν : ↥(wordsLe n r) ↦
    if h : ν.1 ∈ subwords μ then j ⟨ν.1, h⟩ else 0

theorem toWordsLeFinsupp_apply {n r : ℕ} {μ : Word n} (hμ : μ ∈ wordsLe n r)
    (j : ↥(subwords μ) → ℕ) (ν : ↥(wordsLe n r)) :
    toWordsLeFinsupp hμ j ν = if h : ν.1 ∈ subwords μ then j ⟨ν.1, h⟩ else 0 := rfl

@[simp]
theorem toWordsLeFinsupp_apply_of_mem {n r : ℕ} {μ : Word n} (hμ : μ ∈ wordsLe n r)
    (j : ↥(subwords μ) → ℕ) {ν : ↥(wordsLe n r)} (hν : ν.1 ∈ subwords μ) :
    toWordsLeFinsupp hμ j ν = j ⟨ν.1, hν⟩ := by
  rw [toWordsLeFinsupp_apply]
  split_ifs
  rfl

@[simp]
theorem toWordsLeFinsupp_apply_of_notMem {n r : ℕ} {μ : Word n} (hμ : μ ∈ wordsLe n r)
    (j : ↥(subwords μ) → ℕ) {ν : ↥(wordsLe n r)} (hν : ν.1 ∉ subwords μ) :
    toWordsLeFinsupp hμ j ν = 0 := by
  rw [toWordsLeFinsupp_apply]
  split_ifs
  rfl

theorem toWordsLeFinsupp_apply_subword {n r : ℕ} {μ : Word n} (hμ : μ ∈ wordsLe n r)
    (j : ↥(subwords μ) → ℕ) (ν : ↥(subwords μ)) :
    toWordsLeFinsupp hμ j ⟨ν.1, subwords_subset_wordsLe hμ ν.2⟩ = j ν :=
  toWordsLeFinsupp_apply_of_mem hμ j ν.2

theorem toWordsLeFinsupp_injective {n r : ℕ} {μ : Word n} (hμ : μ ∈ wordsLe n r) :
    Function.Injective (toWordsLeFinsupp hμ) := by
  intro j₁ j₂ h
  ext ν
  have h1 := DFunLike.congr_fun h ⟨ν.1, subwords_subset_wordsLe hμ ν.2⟩
  simpa [toWordsLeFinsupp_apply_subword] using h1

theorem toWordsLeFinsupp_injOn {n r p : ℕ} {μ : Word n} (hμ : μ ∈ wordsLe n r) :
    Set.InjOn (toWordsLeFinsupp hμ) (JSet p μ : Set (↥(subwords μ) → ℕ)) :=
  (toWordsLeFinsupp_injective hμ).injOn

@[simp]
theorem toWordsLeFinsupp_jConst {n r : ℕ} {μ : Word n} (hμ : μ ∈ wordsLe n r) :
    toWordsLeFinsupp hμ (jConst μ) = 0 := by
  ext ν
  by_cases hν : ν.1 ∈ subwords μ
  · simp [hν, jConst_apply]
  · simp [hν]

@[simp]
theorem toWordsLeFinsupp_jInd {n r : ℕ} {μ : Word n} (hμ : μ ∈ wordsLe n r)
    (ν : ↥(subwords μ)) :
    toWordsLeFinsupp hμ (jInd ν) = Finsupp.single ⟨ν.1, subwords_subset_wordsLe hμ ν.2⟩ 1 := by
  ext σ
  by_cases hσ : σ.1 ∈ subwords μ
  · rw [toWordsLeFinsupp_apply_of_mem hμ _ hσ, jInd_apply, Finsupp.single_apply]
    simp [Subtype.ext_iff, eq_comm]
  · rw [toWordsLeFinsupp_apply_of_notMem hμ _ hσ, Finsupp.single_apply]
    split_ifs with hEq
    · exfalso
      apply hσ
      rw [← hEq]
      exact ν.2
    · rfl

@[simp]
theorem degree_toWordsLeFinsupp {n r : ℕ} {μ : Word n} (hμ : μ ∈ wordsLe n r)
    (j : ↥(subwords μ) → ℕ) :
    (toWordsLeFinsupp hμ j).degree = l1Norm j := by
  rw [Finsupp.degree_eq_sum, l1Norm_apply]
  let s : Finset ↥(wordsLe n r) := Finset.univ.filter fun ν ↦ ν.1 ∈ subwords μ
  have hs : ∀ ν ∈ (Finset.univ : Finset ↥(wordsLe n r)),
      ν ∉ s → toWordsLeFinsupp hμ j ν = 0 := by
    intro ν _ hns
    rw [Finset.mem_filter] at hns
    exact toWordsLeFinsupp_apply_of_notMem hμ j fun h ↦ hns ⟨Finset.mem_univ _, h⟩
  rw [← Finset.sum_subset (Finset.subset_univ s) hs]
  refine Finset.sum_bij (fun ν hν ↦ ⟨ν.1, (Finset.mem_filter.mp hν).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro ν₁ _ ν₂ _ h; exact Subtype.ext (congrArg (Subtype.val : ↥(subwords μ) → Word n) h)
  · intro ν _
    exact ⟨⟨ν.1, subwords_subset_wordsLe hμ ν.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ν.2⟩, Subtype.ext rfl⟩
  · intro ν hν
    exact toWordsLeFinsupp_apply_of_mem hμ j (Finset.mem_filter.mp hν).2

theorem prod_toWordsLeFinsupp {n r : ℕ} {μ : Word n} (hμ : μ ∈ wordsLe n r)
    (j : ↥(subwords μ) → ℕ) {M : Type*} [CommMonoid M] (v : ↥(wordsLe n r) → M) :
    (toWordsLeFinsupp hμ j).prod (fun ν k ↦ v ν ^ k) =
      ∏ ν : ↥(subwords μ), v ⟨ν.1, subwords_subset_wordsLe hμ ν.2⟩ ^ j ν := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  let s : Finset ↥(wordsLe n r) := Finset.univ.filter fun ν ↦ ν.1 ∈ subwords μ
  have hs : ∀ ν ∈ (Finset.univ : Finset ↥(wordsLe n r)),
      ν ∉ s → v ν ^ toWordsLeFinsupp hμ j ν = 1 := by
    intro ν _ hns
    rw [Finset.mem_filter] at hns
    rw [toWordsLeFinsupp_apply_of_notMem hμ j fun h ↦ hns ⟨Finset.mem_univ _, h⟩, pow_zero]
  rw [← Finset.prod_subset (Finset.subset_univ s) hs]
  refine Finset.prod_bij (fun ν hν ↦ ⟨ν.1, (Finset.mem_filter.mp hν).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro ν₁ _ ν₂ _ h; exact Subtype.ext (congrArg (Subtype.val : ↥(subwords μ) → Word n) h)
  · intro ν _
    exact ⟨⟨ν.1, subwords_subset_wordsLe hμ ν.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ν.2⟩, Subtype.ext rfl⟩
  · intro ν hν
    rw [toWordsLeFinsupp_apply_of_mem hμ j (Finset.mem_filter.mp hν).2]

section TauDefs

variable {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] {π : 𝒪[L]}

/-- The generator image `τ_a(x_μ) = ∑_{j ∈ J_μ} c_a(j, μ) x^{toWordsLeFinsupp μ j}` in
`RestrictedIntSeries ↥(wordsLe n r) L`. -/
@[expose]
noncomputable def tauGen (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (r : ℕ)
    (a : 𝒪[L]) (μ : ↥(wordsLe n r)) : RestrictedIntSeries ↥(wordsLe n r) L :=
  ∑ j ∈ JSet p μ.1,
    RestrictedIntSeries.monomial (toWordsLeFinsupp μ.2 j) (cCoeff hπ S a r μ.1 j)

theorem tauGen_def (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (r : ℕ)
    (a : 𝒪[L]) (μ : ↥(wordsLe n r)) :
    tauGen hπ S r a μ = ∑ j ∈ JSet p μ.1,
      RestrictedIntSeries.monomial (toWordsLeFinsupp μ.2 j) (cCoeff hπ S a r μ.1 j) := rfl

/-- The continuous `𝒪[L]`-algebra endomorphism `τ_a : Γ_r →ₐ[𝒪[L]] Γ_r` sending `x_μ` to
`tauGen hπ S r a μ`. -/
@[expose]
noncomputable def tauHom (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (r : ℕ)
    (a : 𝒪[L]) :
    RestrictedIntSeries ↥(wordsLe n r) L →ₐ[𝒪[L]] RestrictedIntSeries ↥(wordsLe n r) L :=
  substRestrictedIntSeries (tauGen hπ S r a)

@[simp]
theorem tauHom_X (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (r : ℕ)
    (a : 𝒪[L]) (μ : ↥(wordsLe n r)) :
    tauHom hπ S r a (RestrictedIntSeries.X μ) = tauGen hπ S r a μ :=
  substRestrictedIntSeries_X _ μ

@[continuity]
theorem continuous_tauHom (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (r : ℕ)
    (a : 𝒪[L]) : Continuous (tauHom hπ S r a) :=
  continuous_substRestrictedIntSeries _

theorem val_tauGen (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (r : ℕ)
    (a : 𝒪[L]) (μ : ↥(wordsLe n r)) :
    (tauGen hπ S r a μ : MvPowerSeries ↥(wordsLe n r) 𝒪[L]) =
      ∑ j ∈ JSet p μ.1,
        MvPowerSeries.monomial (toWordsLeFinsupp μ.2 j) (cCoeff hπ S a r μ.1 j) := by
  change (RestrictedIntSeries ↥(wordsLe n r) L).subtype (tauGen hπ S r a μ) = _
  rw [tauGen, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ RestrictedIntSeries.val_monomial _ _

theorem coeff_tauGen (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (r : ℕ)
    (a : 𝒪[L]) (μ : ↥(wordsLe n r)) (t : ↥(wordsLe n r) →₀ ℕ) :
    MvPowerSeries.coeff t (tauGen hπ S r a μ : MvPowerSeries ↥(wordsLe n r) 𝒪[L]) =
      ∑ j ∈ JSet p μ.1, if toWordsLeFinsupp μ.2 j = t then cCoeff hπ S a r μ.1 j else 0 := by
  rw [val_tauGen, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPowerSeries.coeff_monomial]
  simp [eq_comm]

end TauDefs

section TauProps

variable {p n : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]

theorem phiEval_tauGen {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (r : ℕ) (a : 𝒪[L]) (μ : ↥(wordsLe n r)) (u : 𝒪[L]) :
    phiEval S (wordsLe n r) (tauGen hπ S r a μ) u = wordDelta S μ.1 (a + π ^ r * u) := by
  rw [phiEval_apply, tauGen, map_sum]
  simp_rw [evalRestrictedIntSeries_monomial, prod_toWordsLeFinsupp]
  exact (wordDelta_add_pow_mul_eq hπ S a (mem_wordsLe.mp μ.2) u).symm

theorem phiEval_tauHom {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (r : ℕ) (a : 𝒪[L]) (F : RestrictedIntSeries ↥(wordsLe n r) L) (u : 𝒪[L]) :
    phiEval S (wordsLe n r) (tauHom hπ S r a F) u =
      deltaEval S (wordsLe n r) F (a + π ^ r * u) := by
  rw [phiEval_apply, tauHom, evalRestrictedIntSeries_substRestrictedIntSeries, deltaEval_apply]
  exact congrArg (fun b ↦ evalRestrictedIntSeries b F)
    (funext fun μ ↦ phiEval_tauGen hπ S r a μ u)

/-- Every arithmetic partial differential operator of order at most `r` is represented on each
ball `a + π^r 𝒪[L]` of a ball cover `𝒜` by `τ_a(F)`. -/
theorem thm_PADOtoAnal {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    {r : ℕ} {𝒜 : Set 𝒪[L]} (h𝒜 : IsBallCover π r 𝒜)
    (F : RestrictedIntSeries ↥(wordsLe n r) L) :
    deltaEval S (wordsLe n r) F = phiBallEval S h𝒜 (wordsLe n r) (fun a ↦ tauHom hπ S r a.1 F) := by
  ext v
  obtain ⟨⟨a, u⟩, hv⟩ := h𝒜.exists v
  rw [hv, phiBallEval_apply_add, phiEval_tauHom]

/-- Every arithmetic partial differential operator of order at most `r` is analytic of level
`r`. -/
theorem isAnalyticLevel_of_isPartialDiffOp {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) {r : ℕ} {f : 𝒪[L] → 𝒪[L]}
    (hf : IsPartialDiffOp S r f) : IsAnalyticLevel S r f := by
  rcases (isPartialDiffOp_iff S r f).mp hf with ⟨F, rfl⟩
  exact (isAnalyticLevel_iff S r _).mpr fun a ↦ (isAnalyticAt_iff S r a _).mpr
    ⟨tauHom hπ S r a F, fun u ↦ (phiEval_tauHom hπ S r a F u).symm⟩

/-- The constant coefficient of `tauGen hπ S r a μ` equals `δ_μ(a)`. -/
theorem constantCoeff_tauGen {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (r : ℕ) (a : 𝒪[L]) (μ : ↥(wordsLe n r)) :
    MvPowerSeries.constantCoeff (tauGen hπ S r a μ : MvPowerSeries ↥(wordsLe n r) 𝒪[L]) =
      wordDelta S μ.1 a := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_tauGen]
  rw [Finset.sum_eq_single (jConst μ.1)]
  · simp [cCoeff_jConst hπ S a (mem_wordsLe.mp μ.2)]
  · intro j _ hne
    rw [ite_eq_right_iff]
    intro h0
    exfalso
    apply hne
    exact toWordsLeFinsupp_injective μ.2 (h0.trans (toWordsLeFinsupp_jConst μ.2).symm)
  · intro hnot
    exact absurd (jConst_mem_JSet p μ.1) hnot

omit [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
/-- The linear coefficient of `x_ν` in `tauGen hπ S r a μ` equals `c_a(j_ν, μ)` if `ν ≤ μ`
and `0` otherwise. -/
theorem coeff_tauGen_single {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (r : ℕ) (a : 𝒪[L]) (μ ν : ↥(wordsLe n r)) :
    MvPowerSeries.coeff (Finsupp.single ν 1)
        (tauGen hπ S r a μ : MvPowerSeries ↥(wordsLe n r) 𝒪[L]) =
      if hν : ν.1 ∈ subwords μ.1 then cCoeff hπ S a r μ.1 (jInd ⟨ν.1, hν⟩) else 0 := by
  rw [coeff_tauGen]
  split_ifs with hν
  · have hmem : jInd ⟨ν.1, hν⟩ ∈ JSet p μ.1 := jInd_mem_JSet hp.out.one_le ⟨ν.1, hν⟩
    have hsin : toWordsLeFinsupp μ.2 (jInd ⟨ν.1, hν⟩) = Finsupp.single ν 1 := by
      rw [toWordsLeFinsupp_jInd]
    rw [Finset.sum_eq_single (jInd ⟨ν.1, hν⟩)]
    · rw [ite_eq_left_iff]
      intro hne
      exact absurd hsin hne
    · intro j _ hne
      rw [ite_eq_right_iff]
      intro hEq
      exact absurd (toWordsLeFinsupp_injective μ.2 (hEq.trans hsin.symm)) hne
    · intro hnot
      exact absurd hmem hnot
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hEq
    exfalso
    have hval := DFunLike.congr_fun hEq ν
    rw [toWordsLeFinsupp_apply_of_notMem μ.2 j hν, Finsupp.single_eq_same] at hval
    exact one_ne_zero hval.symm

/-- Coefficient divisibility estimates on `tauGen`:
for `|μ| < r`, `π ^ t.degree ∣ coeff t (tauGen μ)`;
for `|μ| = r`, `π ^ (t.degree - 1) ∣ coeff t (tauGen μ)`. -/
theorem pow_dvd_coeff_tauGen {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (r : ℕ) (a : 𝒪[L]) (μ : ↥(wordsLe n r)) (t : ↥(wordsLe n r) →₀ ℕ) :
    (μ.1.length < r → π ^ t.degree ∣
        MvPowerSeries.coeff t (tauGen hπ S r a μ : MvPowerSeries ↥(wordsLe n r) 𝒪[L])) ∧
      (μ.1.length = r → π ^ (t.degree - 1) ∣
        MvPowerSeries.coeff t (tauGen hπ S r a μ : MvPowerSeries ↥(wordsLe n r) 𝒪[L])) := by
  constructor
  · intro hlt
    rw [coeff_tauGen]
    refine Finset.dvd_sum fun j hj ↦ ?_
    split_ifs with hEq
    · rw [← hEq, degree_toWordsLeFinsupp]
      exact pow_l1Norm_dvd_cCoeff_of_lt hπ S a hlt hj
    · exact dvd_zero _
  · intro heq
    rw [coeff_tauGen]
    refine Finset.dvd_sum fun j hj ↦ ?_
    split_ifs with hEq
    · rw [← hEq, degree_toWordsLeFinsupp]
      exact pow_l1Norm_sub_one_dvd_cCoeff_of_eq hπ S a heq hj
    · exact dvd_zero _

end TauProps

end TauHomSection

end Papers.arxiv_2608_19612
