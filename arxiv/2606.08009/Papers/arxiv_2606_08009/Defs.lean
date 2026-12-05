module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Mafi, Rando Rasul Qadir, "On the
   Regularity of Dominant and Almost Complete Intersection Monomial Ideals", arXiv:2606.08009,
   https://arxiv.org/abs/2606.08009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.Regular.RegularSequence

import PaperLib.RingTheory.GradedResolution.RegularSequencePowers

/-!
# Monomial LCM/GCD, Monomial Regular Sequences, and Dominant and Semidominant Ideals

Over `MvPolynomial V k`, this module develops exponent-vector least common multiples and greatest
common divisors, monic monomial regular sequences and their Dickson minimal generating sets, and
dominant and semidominant exponent sets and monomial ideals.

## Main declarations

- `Papers.arxiv_2606_08009.monomialLcm`, `Papers.arxiv_2606_08009.monomialGcd`,
  `Papers.arxiv_2606_08009.degree_sub_monomialGcd_add_degree_monomialGcd`,
  `Papers.arxiv_2606_08009.disjoint_support_iff_monomialGcd_eq_zero`,
  `Papers.arxiv_2606_08009.monomial_one_dvd_monomial_one_iff`: exponent-vector LCM/GCD, degree
  identity, support-disjointness criterion, and monic monomial divisibility bridge.
- `Papers.arxiv_2606_08009.isRegular_monomial_ofFn_iff`,
  `Papers.arxiv_2606_08009.isWeaklyRegular_monomial_ofFn_iff`,
  `Papers.arxiv_2606_08009.injective_of_isRegular_monomial_ofFn`,
  `Papers.arxiv_2606_08009.isAntichain_range_of_isRegular_monomial_ofFn`,
  `Papers.arxiv_2606_08009.minimalMonomialExponents_span_of_isRegular_monomial_ofFn`:
  support-disjointness characterization of monic monomial regular sequences and Dickson basis.
- `Papers.arxiv_2606_08009.IsDominantIn`, `Papers.arxiv_2606_08009.IsDominantExponentSet`,
  `Papers.arxiv_2606_08009.IsDominantMonomialIdeal`,
  `Papers.arxiv_2606_08009.IsSemidominantExponentSet`,
  `Papers.arxiv_2606_08009.IsSemidominantMonomialIdeal`: dominant and semidominant exponent sets
  and monomial ideals.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`, Section 1,
lines 105–151):
- Line 107: `isRegular_monomial_ofFn_iff`, `isWeaklyRegular_monomial_ofFn_iff`,
  `minimalMonomialExponents_span_of_isRegular_monomial_ofFn`.
- Definition 1.1 (lines 109–111): `IsDominantIn`, `IsDominantExponentSet`,
  `IsDominantMonomialIdeal`.
- Definition 1.2 (lines 113–115, 147): `IsSemidominantExponentSet`, `IsSemidominantMonomialIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08009

/-! ### 1. Monomial LCM, Monomial GCD, and Polynomial Divisibility -/

section LcmGcd
variable {V : Type*}

private lemma finset_sup_apply_finsupp {ι : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (v : V) :
    (s.sup f) v = s.sup fun i ↦ f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp only [Finset.sup_insert, Finsupp.sup_apply, ih]

/-- Least common multiple of a finite set of exponent vectors `S : Finset (V →₀ ℕ)`. -/
noncomputable def monomialLcm (S : Finset (V →₀ ℕ)) : V →₀ ℕ := S.sup id
lemma monomialLcm_def (S : Finset (V →₀ ℕ)) : monomialLcm S = S.sup id := by
  unfold monomialLcm; rfl
@[simp, grind =] lemma monomialLcm_apply (S : Finset (V →₀ ℕ)) (v : V) :
    monomialLcm S v = S.sup fun α ↦ α v := finset_sup_apply_finsupp S id v
@[simp, grind =] lemma monomialLcm_empty : monomialLcm (∅ : Finset (V →₀ ℕ)) = 0 := by
  rw [monomialLcm_def, Finset.sup_empty, bot_eq_zero]
@[simp, grind =] lemma monomialLcm_singleton (α : V →₀ ℕ) : monomialLcm {α} = α := by
  rw [monomialLcm_def, Finset.sup_singleton]; rfl
@[simp, grind =] lemma monomialLcm_insert [DecidableEq (V →₀ ℕ)] (α : V →₀ ℕ)
    (S : Finset (V →₀ ℕ)) : monomialLcm (insert α S) = α ⊔ monomialLcm S := by
  simp only [monomialLcm_def, Finset.sup_insert]; rfl
/-- Every member `α ∈ S` is coordinatewise bounded above by `monomialLcm S`. -/
theorem le_monomialLcm {S : Finset (V →₀ ℕ)} {α : V →₀ ℕ} (hα : α ∈ S) : α ≤ monomialLcm S := by
  rw [monomialLcm_def]; exact Finset.le_sup (f := id) hα
/-- Universal property of `monomialLcm`: `monomialLcm S ≤ β` iff `α ≤ β` for every `α ∈ S`. -/
@[simp, grind =] theorem monomialLcm_le_iff {S : Finset (V →₀ ℕ)} {β : V →₀ ℕ} :
    monomialLcm S ≤ β ↔ ∀ α ∈ S, α ≤ β := by
  rw [monomialLcm_def]; exact Finset.sup_le_iff
/-- Monotonicity of `monomialLcm` with respect to finite-set inclusion. -/
theorem monomialLcm_mono {S T : Finset (V →₀ ℕ)} (hST : S ⊆ T) : monomialLcm S ≤ monomialLcm T := by
  rw [monomialLcm_def, monomialLcm_def]; exact Finset.sup_mono hST
@[simp] lemma monomialLcm_image {ι : Type*} [DecidableEq (V →₀ ℕ)] (s : Finset ι)
    (f : ι → V →₀ ℕ) : monomialLcm (s.image f) = s.sup f := by
  rw [monomialLcm_def, Finset.sup_image]; rfl

/-- Greatest common divisor of two exponent vectors `α, β : V →₀ ℕ`, defined as `α ⊓ β`. -/
noncomputable def monomialGcd (α β : V →₀ ℕ) : V →₀ ℕ := α ⊓ β
lemma monomialGcd_def (α β : V →₀ ℕ) : monomialGcd α β = α ⊓ β := by
  unfold monomialGcd; rfl
@[simp, grind =] lemma monomialGcd_apply (α β : V →₀ ℕ) (v : V) :
    monomialGcd α β v = min (α v) (β v) := by rw [monomialGcd_def, Finsupp.inf_apply]
/-- Symmetry of `monomialGcd`. -/
theorem monomialGcd_comm (α β : V →₀ ℕ) : monomialGcd α β = monomialGcd β α := by
  rw [monomialGcd_def, monomialGcd_def, inf_comm]
/-- `monomialGcd α β` is coordinatewise bounded above by `α`. -/
theorem monomialGcd_le_left (α β : V →₀ ℕ) : monomialGcd α β ≤ α := by
  rw [monomialGcd_def]; exact inf_le_left
/-- `monomialGcd α β` is coordinatewise bounded above by `β`. -/
theorem monomialGcd_le_right (α β : V →₀ ℕ) : monomialGcd α β ≤ β := by
  rw [monomialGcd_def]; exact inf_le_right
/-- Universal property of `monomialGcd`: `γ ≤ monomialGcd α β ↔ γ ≤ α ∧ γ ≤ β`. -/
@[simp, grind =] theorem le_monomialGcd_iff {γ α β : V →₀ ℕ} :
    γ ≤ monomialGcd α β ↔ γ ≤ α ∧ γ ≤ β := by
  rw [monomialGcd_def]; exact le_inf_iff
/-- Over `[DecidableEq V]`, the support of `monomialGcd α β` is `α.support ∩ β.support`. -/
@[simp] theorem support_monomialGcd [DecidableEq V] (α β : V →₀ ℕ) :
    (monomialGcd α β).support = α.support ∩ β.support := by
  ext v; simp only [Finset.mem_inter, Finsupp.mem_support_iff, monomialGcd_apply]; omega
/-- Two exponent vectors have disjoint supports if and only if their `monomialGcd` is `0`. -/
theorem disjoint_support_iff_monomialGcd_eq_zero (α β : V →₀ ℕ) :
    Disjoint α.support β.support ↔ monomialGcd α β = 0 := by
  classical
  rw [Finset.disjoint_iff_inter_eq_empty, ← support_monomialGcd, Finsupp.support_eq_empty]

private lemma degree_add_eq (α β : V →₀ ℕ) : (α + β).degree = α.degree + β.degree := by
  simp only [Finsupp.degree_eq_weight_one, map_add]
/-- Degree identity `(α - monomialGcd α β).degree + (monomialGcd α β).degree = α.degree`. -/
theorem degree_sub_monomialGcd_add_degree_monomialGcd (α β : V →₀ ℕ) :
    (α - monomialGcd α β).degree + (monomialGcd α β).degree = α.degree := by
  rw [← degree_add_eq, tsub_add_cancel_of_le (monomialGcd_le_left α β)]
/-- Degree of `α - monomialGcd α β` equals `α.degree - (monomialGcd α β).degree`. -/
theorem degree_sub_monomialGcd (α β : V →₀ ℕ) :
    (α - monomialGcd α β).degree = α.degree - (monomialGcd α β).degree := by
  have h := degree_sub_monomialGcd_add_degree_monomialGcd α β; omega

/-- Monic monomial divisibility bridge: `monomial α 1 ∣ monomial β 1 ↔ α ≤ β`. -/
@[grind =] theorem monomial_one_dvd_monomial_one_iff {k : Type*} [CommSemiring k]
    [Nontrivial k] {α β : V →₀ ℕ} :
    MvPolynomial.monomial α (1 : k) ∣ MvPolynomial.monomial β (1 : k) ↔ α ≤ β := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hnot
    have hc := congrArg (fun p : MvPolynomial V k ↦ p.coeff β) hf
    classical
    rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, MvPolynomial.coeff_monomial_mul',
      ite_eq_right hnot] at hc
    exact one_ne_zero hc
  · obtain ⟨δ, rfl⟩ := exists_add_of_le hle
    exact ⟨MvPolynomial.monomial δ 1, by rw [MvPolynomial.monomial_mul_monomial, mul_one]⟩
end LcmGcd

/-! ### 2. Monomial Regular Sequences -/

section MonomialRegularSequence

private lemma nontrivial_of_isRegular {V k : Type*} [CommRing k] {rs : List (MvPolynomial V k)}
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial V k) rs) : Nontrivial k := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  exact hreg.top_ne_smul (Subsingleton.elim _ _)

private lemma ideal_ofList_take_ofFn_monomial {V k : Type*} [CommSemiring k] {m : ℕ}
    (u : Fin m → V →₀ ℕ) (j : ℕ) :
    Ideal.ofList ((List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k)).take j) =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) ''
        {α | ∃ i : Fin m, i.1 < j ∧ u i = α}) := by
  rw [Ideal.ofList]; congr 1; ext p
  simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.length_ofFn, List.getElem_ofFn,
    Set.mem_image]
  refine ⟨fun ⟨n, hn, hp⟩ ↦ ?_, ?_⟩
  · obtain ⟨hnj, hnm⟩ := Nat.lt_min.mp hn; exact ⟨u ⟨n, hnm⟩, ⟨⟨n, hnm⟩, hnj, rfl⟩, hp⟩
  · rintro ⟨_, ⟨i, hij, rfl⟩, rfl⟩; exact ⟨i.1, Nat.lt_min.mpr ⟨hij, i.2⟩, rfl⟩

private lemma exists_perm_zero_one {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    ∃ (n : ℕ) (e : m = n + 2) (σ : Equiv.Perm (Fin (n + 2))),
      σ 0 = i.cast e ∧ σ 1 = j.cast e := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  let σ₁ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 i
  let j' : Fin (n + 2) := σ₁.symm j
  have hj'0 : j' ≠ 0 := fun h0 ↦ hij <| by
    have heq : j = σ₁ 0 := by simpa [j'] using congrArg σ₁ h0
    rwa [Equiv.swap_apply_left, eq_comm] at heq
  refine ⟨n, rfl, (Equiv.swap 1 j').trans σ₁, ?_, ?_⟩
  · change σ₁ (Equiv.swap 1 j' 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hj'0.symm, Equiv.swap_apply_left]
  · change σ₁ (Equiv.swap 1 j' 1) = j; rw [Equiv.swap_apply_left]; exact σ₁.apply_symm_apply j

/-- Over a nontrivial commutative ring `k`, a finite sequence of monic monomials in
`MvPolynomial V k` is regular iff every exponent is nonzero and supports are pairwise disjoint. -/
theorem isRegular_monomial_ofFn_iff {V k : Type*} [CommRing k] [Nontrivial k] {m : ℕ}
    {u : Fin m → V →₀ ℕ} :
    RingTheory.Sequence.IsRegular (MvPolynomial V k)
        (List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k)) ↔
      (∀ i : Fin m, u i ≠ 0) ∧ Pairwise fun i j ↦ Disjoint (u i).support (u j).support := by
  let rs : List (MvPolynomial V k) := List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k)
  refine ⟨fun hreg ↦ ?_, fun ⟨hu0, hdisj⟩ ↦ ?_⟩
  · have hu_ne : ∀ i : Fin m, u i ≠ 0 := fun i hi0 ↦ hreg.top_ne_smul <| by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, eq_comm, Ideal.eq_top_iff_one]
      have hmem : MvPolynomial.monomial (u i) (1 : k) ∈ Ideal.ofList rs :=
        Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rwa [hi0, MvPolynomial.monomial_zero'] at hmem
    refine ⟨hu_ne, fun i j hij ↦ ?_⟩; by_contra hnot_disj
    obtain ⟨v, hvi, hvj⟩ := Finset.not_disjoint_iff.mp hnot_disj
    obtain ⟨n, rfl, σ, hσ0, hσ1⟩ := exists_perm_zero_one hij
    have hd_pos : ∀ idx : Fin (n + 2), 1 ≤ (u idx).degree := fun idx ↦
      Nat.one_le_iff_ne_zero.mpr ((Finsupp.degree_eq_zero_iff (u idx)).not.mpr (hu_ne idx))
    have hgrade : ∀ idx : Fin (n + 2),
        MvPolynomial.monomial (u idx) (1 : k) ∈
          TauCeti.mvPolynomialGrade V k ((u idx).degree : ℤ) :=
      fun idx ↦ TauCeti.monomial_mem_mvPolynomialGrade V k (u idx) 1
    have hsmul1 := (TauCeti.isRegular_ofFn_comp_perm hd_pos hgrade hreg σ).regular_mod_prev 1
      (by simp)
    have htake1 :
        Ideal.ofList ((List.ofFn ((fun idx ↦ MvPolynomial.monomial (u idx) (1 : k)) ∘ σ)).take 1) =
          Ideal.span {MvPolynomial.monomial (u i) (1 : k)} := by
      rw [List.ofFn_succ, List.take_succ_cons, List.take_zero, Ideal.ofList_singleton]
      simp [Function.comp_apply, hσ0]
    have hget1 :
        (List.ofFn ((fun idx ↦ MvPolynomial.monomial (u idx) (1 : k)) ∘ σ))[1]'(by simp) =
          MvPolynomial.monomial (u j) (1 : k) := by simp [Function.comp_apply, hσ1]
    rw [Ideal.smul_eq_mul, Ideal.mul_top, htake1, hget1,
      isSMulRegular_quotient_iff_mem_of_smul_mem] at hsmul1
    let β : V →₀ ℕ := u i - Finsupp.single v 1
    have hvi1 : 1 ≤ u i v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvi)
    have hvj1 : 1 ≤ u j v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvj)
    have hui_le : u i ≤ u j + β := fun w ↦ by
      classical
      simp only [Finsupp.add_apply, β, Finsupp.tsub_apply]
      by_cases hwv : w = v
      · subst hwv; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hwv]; omega
    have hprod_mem :
        MvPolynomial.monomial (u j) (1 : k) • MvPolynomial.monomial β (1 : k) ∈
          Ideal.span {MvPolynomial.monomial (u i) (1 : k)} := by
      rw [smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul, Ideal.mem_span_singleton,
        monomial_one_dvd_monomial_one_iff]; exact hui_le
    have hβ_mem := hsmul1 (MvPolynomial.monomial β (1 : k)) hprod_mem
    rw [Ideal.mem_span_singleton, monomial_one_dvd_monomial_one_iff] at hβ_mem
    have hbad : u i v ≤ β v := hβ_mem v
    simp only [β, Finsupp.tsub_apply, Finsupp.single_eq_same] at hbad; omega
  · refine ⟨⟨fun j hj ↦ ?_⟩, ?_⟩
    · have hj' : j < m := by simpa [rs] using hj
      let j₀ : Fin m := ⟨j, hj'⟩
      have hget : rs[j] = MvPolynomial.monomial (u j₀) (1 : k) := by simp [rs, j₀]
      rw [Ideal.smul_eq_mul, Ideal.mul_top, hget, ideal_ofList_take_ofFn_monomial u j,
        isSMulRegular_quotient_iff_mem_of_smul_mem]
      intro f hf; rw [smul_eq_mul, MvPolynomial.mem_ideal_span_monomial_image] at hf
      rw [MvPolynomial.mem_ideal_span_monomial_image]; intro γ hγ
      have hsupp : u j₀ + γ ∈ (MvPolynomial.monomial (u j₀) (1 : k) * f).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
        exact MvPolynomial.mem_support_iff.mp hγ
      obtain ⟨_, ⟨i, hij, rfl⟩, hle⟩ := hf (u j₀ + γ) hsupp
      have hij_ne : i ≠ j₀ := fun heq ↦ Nat.ne_of_lt hij (congrArg Fin.val heq)
      refine ⟨u i, ⟨i, hij, rfl⟩, fun w ↦ ?_⟩
      by_cases hw : w ∈ (u i).support
      · have hw0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp (hdisj hij_ne) hw)
        have hle_w := hle w; rwa [Finsupp.add_apply, hw0, zero_add] at hle_w
      · rw [Finsupp.notMem_support_iff.mp hw]; exact Nat.zero_le _
    · rw [Ideal.smul_eq_mul, Ideal.mul_top]; intro htop
      have hle : Ideal.ofList rs ≤
          RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial V k →+* k) := by
        classical
        rw [Ideal.ofList, Ideal.span_le]; intro p hp
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.constantCoeff_monomial,
          ite_eq_right (hu0 i)]
      exact RingHom.ker_ne_top MvPolynomial.constantCoeff (top_unique (htop ▸ hle.ge))

/-- For nonzero exponent vectors `u : Fin m → V →₀ ℕ`, the monic monomial list is weakly regular
iff the supports `(u i).support` are pairwise disjoint. -/
theorem isWeaklyRegular_monomial_ofFn_iff {V k : Type*} [CommRing k] [Nontrivial k] {m : ℕ}
    {u : Fin m → V →₀ ℕ} (hu0 : ∀ i : Fin m, u i ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial V k)
        (List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k)) ↔
      Pairwise fun i j ↦ Disjoint (u i).support (u j).support := by
  have hhom : ∀ f ∈ (List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k)),
      ∃ d : ℕ, 1 ≤ d ∧ f ∈ TauCeti.mvPolynomialGrade V k d := fun f hf ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact ⟨(u i).degree,
      Nat.one_le_iff_ne_zero.mpr ((Finsupp.degree_eq_zero_iff (u i)).not.mpr (hu0 i)),
      TauCeti.monomial_mem_mvPolynomialGrade V k (u i) 1⟩
  rw [← TauCeti.isRegular_iff_isWeaklyRegular_mvPolynomialGrade hhom, isRegular_monomial_ofFn_iff]
  exact and_iff_right hu0

/-- Nonzero exponent vectors with pairwise disjoint supports are injective. -/
theorem injective_of_ne_zero_of_pairwise_disjoint_support {V : Type*} {m : ℕ}
    {u : Fin m → V →₀ ℕ} (hu0 : ∀ i : Fin m, u i ≠ 0)
    (hdisj : Pairwise fun i j ↦ Disjoint (u i).support (u j).support) : Function.Injective u := by
  intro i j hij; by_contra hne
  have hd : Disjoint (u i).support (u j).support := hdisj hne
  rw [← hij, disjoint_self, Finset.bot_eq_empty, Finsupp.support_eq_empty] at hd; exact hu0 i hd

/-- Nonzero exponent vectors with pairwise disjoint supports form a coordinatewise antichain. -/
theorem isAntichain_range_of_ne_zero_of_pairwise_disjoint_support {V : Type*} {m : ℕ}
    {u : Fin m → V →₀ ℕ} (hu0 : ∀ i : Fin m, u i ≠ 0)
    (hdisj : Pairwise fun i j ↦ Disjoint (u i).support (u j).support) :
    IsAntichain (· ≤ ·) (Set.range u) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hle
  obtain ⟨v, hvi⟩ := Finsupp.support_nonempty_iff.mpr (hu0 i)
  have hvi1 : 1 ≤ u i v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvi)
  have hle_v := hle v
  exact Finset.disjoint_left.mp (hdisj fun h ↦ hne (congrArg u h)) hvi
    (Finsupp.mem_support_iff.mpr (by omega))

/-- In any monic monomial regular sequence `u : Fin m → V →₀ ℕ`, `u` is injective. -/
theorem injective_of_isRegular_monomial_ofFn {V k : Type*} [CommRing k] {m : ℕ}
    {u : Fin m → V →₀ ℕ} (hreg : RingTheory.Sequence.IsRegular (MvPolynomial V k)
      (List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k))) : Function.Injective u := by
  have : Nontrivial k := nontrivial_of_isRegular hreg
  obtain ⟨hu0, hdisj⟩ := isRegular_monomial_ofFn_iff.mp hreg
  exact injective_of_ne_zero_of_pairwise_disjoint_support hu0 hdisj

/-- In any monic monomial regular sequence `u : Fin m → V →₀ ℕ`, `Set.range u` is an antichain. -/
theorem isAntichain_range_of_isRegular_monomial_ofFn {V k : Type*} [CommRing k] {m : ℕ}
    {u : Fin m → V →₀ ℕ} (hreg : RingTheory.Sequence.IsRegular (MvPolynomial V k)
      (List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k))) :
    IsAntichain (· ≤ ·) (Set.range u) := by
  have : Nontrivial k := nontrivial_of_isRegular hreg
  obtain ⟨hu0, hdisj⟩ := isRegular_monomial_ofFn_iff.mp hreg
  exact isAntichain_range_of_ne_zero_of_pairwise_disjoint_support hu0 hdisj

/-- Minimal monomial exponents of the ideal spanned by a monic monomial regular sequence `u` equal
`Set.range u`. -/
theorem minimalMonomialExponents_span_of_isRegular_monomial_ofFn {V k : Type*} [CommRing k]
    {m : ℕ} {u : Fin m → V →₀ ℕ} (hreg : RingTheory.Sequence.IsRegular (MvPolynomial V k)
      (List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k))) :
    MvPolynomial.minimalMonomialExponents
        (Ideal.span (Set.range fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k))) =
      Set.range u := by
  have : Nontrivial k := nontrivial_of_isRegular hreg
  have hrange : (Set.range fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k)) =
      (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' Set.range u := by ext p; simp
  have hmon := hrange ▸ MvPolynomial.isMonomialIdeal_span_monomial_image (R := k) (Set.range u)
  exact ((MvPolynomial.IsMonomialIdeal.eq_minimalMonomialExponents_iff hmon).mpr
    ⟨isAntichain_range_of_isRegular_monomial_ofFn hreg, congrArg Ideal.span hrange⟩).symm
end MonomialRegularSequence

/-! ### 3. Dominant and Semidominant Monomial Ideals -/

section DominantAndSemidominant
variable {V : Type*}

/-- `u` is dominant in `S` if some `v ∈ u.support` satisfies `w v < u v` for all `w ∈ S`, `w ≠ u`.
-/
@[expose] def IsDominantIn (S : Set (V →₀ ℕ)) (u : V →₀ ℕ) : Prop :=
  ∃ v ∈ u.support, ∀ w ∈ S, w ≠ u → w v < u v
@[simp, grind =] lemma isDominantIn_iff {S : Set (V →₀ ℕ)} {u : V →₀ ℕ} :
    IsDominantIn S u ↔ ∃ v ∈ u.support, ∀ w ∈ S, w ≠ u → w v < u v := Iff.rfl
lemma isDominantIn_def (S : Set (V →₀ ℕ)) (u : V →₀ ℕ) :
    IsDominantIn S u = (∃ v ∈ u.support, ∀ w ∈ S, w ≠ u → w v < u v) := rfl
/-- Every exponent vector dominant in `S` is nonzero. -/
theorem IsDominantIn.ne_zero {S : Set (V →₀ ℕ)} {u : V →₀ ℕ} (h : IsDominantIn S u) : u ≠ 0 :=
  let ⟨v, hv, _⟩ := h; Finsupp.support_nonempty_iff.mp ⟨v, hv⟩
lemma not_isDominantIn_zero (S : Set (V →₀ ℕ)) : ¬ IsDominantIn S 0 :=
  fun h ↦ h.ne_zero rfl
/-- Monotonicity of `IsDominantIn` under shrinking `T ⊆ S`. -/
theorem IsDominantIn.mono {S T : Set (V →₀ ℕ)} {u : V →₀ ℕ} (hTS : T ⊆ S) (h : IsDominantIn S u) :
    IsDominantIn T u := let ⟨v, hv, hall⟩ := h; ⟨v, hv, fun w hwT hne ↦ hall w (hTS hwT) hne⟩
/-- Whenever `S` contains an element distinct from `u`, `v ∈ u.support` is automatic. -/
theorem isDominantIn_iff_of_exists_ne {S : Set (V →₀ ℕ)} {u : V →₀ ℕ} (hw : ∃ w ∈ S, w ≠ u) :
    IsDominantIn S u ↔ ∃ v : V, ∀ w ∈ S, w ≠ u → w v < u v := by
  refine ⟨fun ⟨v, _, hall⟩ ↦ ⟨v, hall⟩, fun ⟨v, hall⟩ ↦ ⟨v, ?_, hall⟩⟩
  obtain ⟨w₀, hw₀S, hw₀ne⟩ := hw
  exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt (hall w₀ hw₀S hw₀ne)))
/-- `u` is dominant in `G : Finset (V →₀ ℕ)` iff `u` does not divide `monomialLcm (G.erase u)`. -/
theorem isDominantIn_coe_finset_iff_not_le_monomialLcm_erase [DecidableEq (V →₀ ℕ)]
    (G : Finset (V →₀ ℕ)) (u : V →₀ ℕ) :
    IsDominantIn (G : Set (V →₀ ℕ)) u ↔ ¬ (u ≤ monomialLcm (G.erase u)) := by
  refine ⟨fun ⟨v, hvu, hall⟩ hle ↦ ?_, fun hnot ↦ ?_⟩
  · have hvu1 : 1 ≤ u v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvu)
    have hsup_lt : (G.erase u).sup (fun w ↦ w v) < u v :=
      (Finset.sup_lt_iff (by omega : (0 : ℕ) < u v)).mpr fun w hw ↦
        hall w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1
    have hle_v := hle v; rw [monomialLcm_apply] at hle_v; omega
  · have hex : ∃ v : V, monomialLcm (G.erase u) v < u v := by by_contra! hall_le; exact hnot hall_le
    obtain ⟨v, hvlt⟩ := hex; rw [monomialLcm_apply] at hvlt
    refine ⟨v, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hvlt)),
      fun w hwG hne ↦ ?_⟩
    have hw_le := Finset.le_sup (f := fun α : V →₀ ℕ ↦ α v) (Finset.mem_erase.mpr ⟨hne, hwG⟩); omega

/-- `S : Set (V →₀ ℕ)` is dominant if every `u ∈ S` is dominant in `S`. -/
@[expose] def IsDominantExponentSet (S : Set (V →₀ ℕ)) : Prop := ∀ u ∈ S, IsDominantIn S u
@[simp, grind =] lemma isDominantExponentSet_iff {S : Set (V →₀ ℕ)} :
    IsDominantExponentSet S ↔ ∀ u ∈ S, IsDominantIn S u := Iff.rfl
lemma isDominantExponentSet_def (S : Set (V →₀ ℕ)) :
    IsDominantExponentSet S = (∀ u ∈ S, IsDominantIn S u) := rfl
/-- No dominant exponent set contains `0`. -/
theorem IsDominantExponentSet.zero_notMem {S : Set (V →₀ ℕ)} (h : IsDominantExponentSet S) :
    (0 : V →₀ ℕ) ∉ S := fun h0 ↦ not_isDominantIn_zero S (h 0 h0)
/-- Every dominant exponent set is a coordinatewise antichain. -/
theorem IsDominantExponentSet.isAntichain {S : Set (V →₀ ℕ)} (h : IsDominantExponentSet S) :
    IsAntichain (· ≤ ·) S := fun u hu w hw hne hle ↦
  let ⟨v, _, hall⟩ := h u hu; Nat.not_le_of_gt (hall w hw hne.symm) (hle v)

/-- `S : Set (V →₀ ℕ)` is semidominant if there exists a nonzero `v ∈ S` not dominant in `S` while
every `u ∈ S` with `u ≠ v` is dominant in `S`. -/
@[expose] def IsSemidominantExponentSet (S : Set (V →₀ ℕ)) : Prop :=
  ∃ v ∈ S, v ≠ 0 ∧ ¬ IsDominantIn S v ∧ ∀ u ∈ S, u ≠ v → IsDominantIn S u
@[simp, grind =] lemma isSemidominantExponentSet_iff {S : Set (V →₀ ℕ)} :
    IsSemidominantExponentSet S ↔
      ∃ v ∈ S, v ≠ 0 ∧ ¬ IsDominantIn S v ∧ ∀ u ∈ S, u ≠ v → IsDominantIn S u := Iff.rfl
lemma isSemidominantExponentSet_def (S : Set (V →₀ ℕ)) :
    IsSemidominantExponentSet S =
      (∃ v ∈ S, v ≠ 0 ∧ ¬ IsDominantIn S v ∧ ∀ u ∈ S, u ≠ v → IsDominantIn S u) := rfl
/-- Whenever `0 ∉ S`, `v ≠ 0` is automatic in `IsSemidominantExponentSet S`. -/
theorem isSemidominantExponentSet_iff_of_zero_notMem {S : Set (V →₀ ℕ)} (h0 : (0 : V →₀ ℕ) ∉ S) :
    IsSemidominantExponentSet S ↔
      ∃ v ∈ S, ¬ IsDominantIn S v ∧ ∀ u ∈ S, u ≠ v → IsDominantIn S u :=
  ⟨fun ⟨v, hvS, _, hvn, hall⟩ ↦ ⟨v, hvS, hvn, hall⟩,
    fun ⟨v, hvS, hvn, hall⟩ ↦ ⟨v, hvS, fun hv0 ↦ h0 (hv0 ▸ hvS), hvn, hall⟩⟩
/-- No semidominant exponent set contains `0`. -/
theorem IsSemidominantExponentSet.zero_notMem {S : Set (V →₀ ℕ)}
    (h : IsSemidominantExponentSet S) : (0 : V →₀ ℕ) ∉ S := fun h0 ↦ by
  classical
  obtain ⟨v, _, hv0, _, hall⟩ := h
  exact if h0v : (0 : V →₀ ℕ) = v then hv0 h0v.symm else not_isDominantIn_zero S (hall 0 h0 h0v)
/-- In a semidominant exponent set `S`, the nondominant element `v ∈ S` is unique. -/
theorem IsSemidominantExponentSet.existsUnique_not_isDominantIn {S : Set (V →₀ ℕ)}
    (h : IsSemidominantExponentSet S) : ∃! v, v ∈ S ∧ ¬ IsDominantIn S v :=
  let ⟨v, hvS, _, hvn, hall⟩ := h
  ⟨v, ⟨hvS, hvn⟩, fun w ⟨hwS, hwn⟩ ↦ by_contra fun hne ↦ hwn (hall w hwS hne)⟩
/-- No exponent set is simultaneously dominant and semidominant. -/
theorem not_isDominantExponentSet_and_isSemidominantExponentSet (S : Set (V →₀ ℕ)) :
    ¬ (IsDominantExponentSet S ∧ IsSemidominantExponentSet S) :=
  fun ⟨hdom, v, hvS, _, hvn, _⟩ ↦ hvn (hdom v hvS)

section Ideals
variable {k : Type*} [CommSemiring k] {I : Ideal (MvPolynomial V k)}

private lemma zero_mem_minimalMonomialExponents_top :
    (0 : V →₀ ℕ) ∈ MvPolynomial.minimalMonomialExponents (⊤ : Ideal (MvPolynomial V k)) :=
  ⟨MvPolynomial.mem_monomialUpperSet_iff.mpr Submodule.mem_top, fun _ _ _ ↦ zero_le⟩

/-- A monomial ideal `I` is dominant if `MvPolynomial.minimalMonomialExponents I` is dominant. -/
@[expose] def IsDominantMonomialIdeal (I : Ideal (MvPolynomial V k)) : Prop :=
  MvPolynomial.IsMonomialIdeal I ∧ IsDominantExponentSet (MvPolynomial.minimalMonomialExponents I)
@[simp, grind =] lemma isDominantMonomialIdeal_iff :
    IsDominantMonomialIdeal I ↔ MvPolynomial.IsMonomialIdeal I ∧
      IsDominantExponentSet (MvPolynomial.minimalMonomialExponents I) := Iff.rfl
lemma isDominantMonomialIdeal_def (I : Ideal (MvPolynomial V k)) :
    IsDominantMonomialIdeal I = (MvPolynomial.IsMonomialIdeal I ∧
      IsDominantExponentSet (MvPolynomial.minimalMonomialExponents I)) := rfl
lemma IsDominantMonomialIdeal.isMonomialIdeal (h : IsDominantMonomialIdeal I) :
    MvPolynomial.IsMonomialIdeal I := h.1
lemma IsDominantMonomialIdeal.isDominantExponentSet (h : IsDominantMonomialIdeal I) :
    IsDominantExponentSet (MvPolynomial.minimalMonomialExponents I) := h.2
/-- Every dominant monomial ideal is proper (`I ≠ ⊤`). -/
theorem IsDominantMonomialIdeal.ne_top (h : IsDominantMonomialIdeal I) : I ≠ ⊤ :=
  fun htop ↦ h.2.zero_notMem (htop ▸ zero_mem_minimalMonomialExponents_top)
/-- Over `[Finite V]`, `IsDominantMonomialIdeal I` is characterized via `minimalMonomialFinset I`.
-/
theorem isDominantMonomialIdeal_iff_minimalMonomialFinset [Finite V] :
    IsDominantMonomialIdeal I ↔ MvPolynomial.IsMonomialIdeal I ∧
      IsDominantExponentSet (MvPolynomial.minimalMonomialFinset I : Set (V →₀ ℕ)) := by
  rw [isDominantMonomialIdeal_iff, MvPolynomial.coe_minimalMonomialFinset]

/-- A monomial ideal `I` is semidominant if `MvPolynomial.minimalMonomialExponents I` is
semidominant. -/
@[expose] def IsSemidominantMonomialIdeal (I : Ideal (MvPolynomial V k)) : Prop :=
  MvPolynomial.IsMonomialIdeal I ∧
    IsSemidominantExponentSet (MvPolynomial.minimalMonomialExponents I)
@[simp, grind =] lemma isSemidominantMonomialIdeal_iff :
    IsSemidominantMonomialIdeal I ↔ MvPolynomial.IsMonomialIdeal I ∧
      IsSemidominantExponentSet (MvPolynomial.minimalMonomialExponents I) := Iff.rfl
lemma isSemidominantMonomialIdeal_def (I : Ideal (MvPolynomial V k)) :
    IsSemidominantMonomialIdeal I = (MvPolynomial.IsMonomialIdeal I ∧
      IsSemidominantExponentSet (MvPolynomial.minimalMonomialExponents I)) := rfl
lemma IsSemidominantMonomialIdeal.isMonomialIdeal (h : IsSemidominantMonomialIdeal I) :
    MvPolynomial.IsMonomialIdeal I := h.1
lemma IsSemidominantMonomialIdeal.isSemidominantExponentSet (h : IsSemidominantMonomialIdeal I) :
    IsSemidominantExponentSet (MvPolynomial.minimalMonomialExponents I) := h.2
/-- Every semidominant monomial ideal is proper (`I ≠ ⊤`). -/
theorem IsSemidominantMonomialIdeal.ne_top (h : IsSemidominantMonomialIdeal I) : I ≠ ⊤ :=
  fun htop ↦ h.2.zero_notMem (htop ▸ zero_mem_minimalMonomialExponents_top)
/-- Every semidominant monomial ideal is nonzero (`I ≠ ⊥`). -/
theorem IsSemidominantMonomialIdeal.ne_bot (h : IsSemidominantMonomialIdeal I) : I ≠ ⊥ := by
  rintro rfl; rcases subsingleton_or_nontrivial k with _ | _
  · exact h.ne_top (Subsingleton.elim _ _)
  · obtain ⟨v, hv, _⟩ := h.2
    have hmem : v ∈ MvPolynomial.monomialUpperSet (⊥ : Ideal (MvPolynomial V k)) := hv.prop
    rw [MvPolynomial.monomialUpperSet_bot] at hmem; exact UpperSet.notMem_top hmem
/-- Over `[Finite V]`, `IsSemidominantMonomialIdeal I` is characterized via
`minimalMonomialFinset I`. -/
theorem isSemidominantMonomialIdeal_iff_minimalMonomialFinset [Finite V] :
    IsSemidominantMonomialIdeal I ↔ MvPolynomial.IsMonomialIdeal I ∧
      IsSemidominantExponentSet (MvPolynomial.minimalMonomialFinset I : Set (V →₀ ℕ)) := by
  rw [isSemidominantMonomialIdeal_iff, MvPolynomial.coe_minimalMonomialFinset]
/-- No monomial ideal is simultaneously dominant and semidominant. -/
theorem not_isDominantMonomialIdeal_and_isSemidominantMonomialIdeal
    (I : Ideal (MvPolynomial V k)) :
    ¬ (IsDominantMonomialIdeal I ∧ IsSemidominantMonomialIdeal I) :=
  fun ⟨hdom, hsemi⟩ ↦ not_isDominantExponentSet_and_isSemidominantExponentSet _ ⟨hdom.2, hsemi.2⟩
end Ideals
end DominantAndSemidominant

end Papers.arxiv_2606_08009
