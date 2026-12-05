module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nitin Kenjale and Anuradha S. Garge, "On the Algebraic Structure Underlying the Support Enumerators
of Linear Codes", arXiv:2601.08744 (v1), https://arxiv.org/abs/2601.08744. Original paper copyright
(c) 2026 Nitin Kenjale and Anuradha S. Garge, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_08744/README.md. -/

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Papers.arxiv_2601_08744.SupportIdentity

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Support Enumerator of the Simplex Code and the Simplex–Hamming Illustration

This module formalizes the Simplex-code computation in Section 2 (`(*)`, lines 208–223) and
Illustration 1 of Section 5.1 (lines 434–481) of Nitin Kenjale and Anuradha S. Garge, *On the
Algebraic Structure Underlying the Support Enumerators of Linear Codes* (`arXiv:2601.08744v1`):

1. **Section 2 `(*)` via monomial transitivity (lines 208–223, independent of Theorem 2.2)**:
   any linear automorphism `g : V ≃ₗ[F] V` mapping `p.rep` to `q.rep` induces a monomial
   automorphism in `TauCeti.monomialAut (TauCeti.simplexCode F V)` sending coordinate `p` to `q`
   (`exists_monomialEquiv_simplexCode_apply`), forcing constant coordinate support distribution
   (`supportDistribution_simplexCode_eq`); combining total weight via
   `sum_supportDistribution_eq_sum_hammingNorm` (`sum_supportDistribution_simplexCode`) with
   `Projectivization.card'` yields $S_p(\mathcal{C}) = q^{m-1}(q - 1)$
   (`simplexCode_support_div_card`, `supportDistribution_simplexCode`) and
   $S_{\mathcal{C}}(z) = q^{m-1}(q - 1)\sum_{i=1}^n z^i$ (`supportEnumerator_reindex_simplexCode`).
2. **Section 5.1, Illustration 1 (lines 434–481)**: exclusion of standard basis vectors from
   `TauCeti.projectiveHammingCode F V` (`single_notMem_projectiveHammingCode`) and from
   `TauCeti.simplexCode F V` when `2 ≤ Module.finrank F V` (`single_notMem_simplexCode`), uniform
   support distribution and support enumerator of `TauCeti.projectiveHammingCode F V`
   (`supportDistribution_projectiveHammingCode`,
   `supportEnumerator_reindex_projectiveHammingCode`), normalized support enumerators of both codes
   (`normalizedSupportEnumerator_reindex_simplexCode`,
   `normalizedSupportEnumerator_reindex_projectiveHammingCode`), identification of
   `unconstrainedCoordPoly` with `coordSumPoly` (`unconstrainedCoordPoly_reindex_simplexCode`),
   and verification of both sides of the support enumerator identity
   (`supportEnumerator_identity_reindex_simplexCode`).
3. **Section 5.1, line 468 analysis**: for every finite field `F` and `2 ≤ Module.finrank F V`,
   every nonzero codeword of `TauCeti.simplexCode F V` has weight strictly less than the length
   `Fintype.card (Projectivization F V)` (`hammingNorm_lt_card_of_mem_simplexCode`), with an
   explicit `q = 3, m = 2` witness on `ZMod 3` and `Fin 2 → ZMod 3` of length `4` and
   nonzero weight `3 < 4` (`simplexCode_zmod3_fin2_not_full_support`).

## Main declarations

* `Papers.arxiv_2601_08744.exists_monomialEquiv_simplexCode_apply`,
  `Papers.arxiv_2601_08744.supportDistribution_simplexCode_eq`,
  `Papers.arxiv_2601_08744.sum_supportDistribution_simplexCode`,
  `Papers.arxiv_2601_08744.natCard_projectivization_eq_div`,
  `Papers.arxiv_2601_08744.simplexCode_support_div_card`,
  `Papers.arxiv_2601_08744.supportDistribution_simplexCode`,
  `Papers.arxiv_2601_08744.supportEnumerator_reindex_simplexCode`.
* `Papers.arxiv_2601_08744.single_notMem_projectiveHammingCode`,
  `Papers.arxiv_2601_08744.single_notMem_simplexCode`,
  `Papers.arxiv_2601_08744.supportDistribution_projectiveHammingCode`,
  `Papers.arxiv_2601_08744.supportEnumerator_reindex_projectiveHammingCode`,
  `Papers.arxiv_2601_08744.normalizedSupportEnumerator_reindex_simplexCode`,
  `Papers.arxiv_2601_08744.normalizedSupportEnumerator_reindex_projectiveHammingCode`,
  `Papers.arxiv_2601_08744.unconstrainedCoordPoly_reindex_simplexCode`,
  `Papers.arxiv_2601_08744.supportEnumerator_identity_reindex_simplexCode`.
* `Papers.arxiv_2601_08744.hammingNorm_lt_card_of_mem_simplexCode`,
  `Papers.arxiv_2601_08744.simplexCode_zmod3_fin2_not_full_support`.

## Source correspondence

* Section 2 (`Support-Identity-Kenjale-Garge.tex`, lines 208–223):
  automorphism transitivity (`exists_monomialEquiv_simplexCode_apply`), uniform support count
  (`supportDistribution_simplexCode_eq`, `sum_supportDistribution_simplexCode`,
  `simplexCode_support_div_card`, `supportDistribution_simplexCode`), and equation `(*)`
  (`supportEnumerator_reindex_simplexCode`).
* Section 5.1, Illustration 1 (lines 434–481): `single_notMem_projectiveHammingCode`,
  `single_notMem_simplexCode`, `supportDistribution_projectiveHammingCode`,
  `supportEnumerator_reindex_projectiveHammingCode`,
  `normalizedSupportEnumerator_reindex_simplexCode`,
  `normalizedSupportEnumerator_reindex_projectiveHammingCode`,
  `unconstrainedCoordPoly_reindex_simplexCode`, and
  `supportEnumerator_identity_reindex_simplexCode`.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2601_08744

/-! ### Section 2 (`*`): Transitivity and support enumerator of the Simplex code -/

section SimplexSupportEnumerator

private lemma exists_linearEquiv_rep_eq {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (p q : Projectivization F V) :
    ∃ g : V ≃ₗ[F] V, g p.rep = q.rep := by
  let Lp : Submodule F V := F ∙ p.rep
  let Lq : Submodule F V := F ∙ q.rep
  obtain ⟨Wp, hWp⟩ := Submodule.exists_isCompl Lp
  obtain ⟨Wq, hWq⟩ := Submodule.exists_isCompl Lq
  have hdim_p : Module.finrank F Lp = 1 := finrank_span_singleton p.rep_ne_zero
  have hdim_q : Module.finrank F Lq = 1 := finrank_span_singleton q.rep_ne_zero
  have hsum_p := Submodule.finrank_add_eq_of_isCompl hWp
  have hsum_q := Submodule.finrank_add_eq_of_isCompl hWq
  have hdim_W : Module.finrank F Wp = Module.finrank F Wq := by omega
  let eL : Lp ≃ₗ[F] Lq :=
    (LinearEquiv.toSpanNonzeroSingleton F V p.rep p.rep_ne_zero).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton F V q.rep q.rep_ne_zero)
  let eW : Wp ≃ₗ[F] Wq := LinearEquiv.ofFinrankEq Wp Wq hdim_W
  let x : Lp := ⟨p.rep, Submodule.mem_span_singleton_self p.rep⟩
  have hsymm : (Lp.prodEquivOfIsCompl Wp hWp).symm p.rep = (x, 0) :=
    (Lp.prodEquivOfIsCompl Wp hWp).symm_apply_eq.mpr
      (by simp [Submodule.coe_prodEquivOfIsCompl', x])
  refine ⟨(Lp.prodEquivOfIsCompl Wp hWp).symm.trans
    ((eL.prodCongr eW).trans (Lq.prodEquivOfIsCompl Wq hWq)), ?_⟩
  change (Lq.prodEquivOfIsCompl Wq hWq)
    ((eL.prodCongr eW) ((Lp.prodEquivOfIsCompl Wp hWp).symm p.rep)) = q.rep
  rw [hsymm, LinearEquiv.prodCongr_apply, Submodule.coe_prodEquivOfIsCompl']
  simp only [eL, LinearEquiv.trans_apply, LinearEquiv.map_zero, ZeroMemClass.coe_zero, add_zero, x]
  rw [← LinearEquiv.toSpanNonzeroSingleton_one F V p.rep p.rep_ne_zero,
    LinearEquiv.symm_apply_apply, LinearEquiv.toSpanNonzeroSingleton_one]

/-- Transitivity of the monomial automorphism group of `TauCeti.simplexCode F V` on projective
coordinates (Section 2, line 216): for any `p q : Projectivization F V` over a finite-dimensional
vector space `V`, there exist unit multipliers `u` and a coordinate permutation `σ` such that
`TauCeti.monomialEquiv u σ ∈ TauCeti.monomialAut (TauCeti.simplexCode F V)` and `σ p = q`. -/
theorem exists_monomialEquiv_simplexCode_apply {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (p q : Projectivization F V) :
    ∃ (u : Projectivization F V → Fˣ) (σ : Equiv.Perm (Projectivization F V)),
      TauCeti.monomialEquiv u σ ∈ TauCeti.monomialAut (TauCeti.simplexCode F V) ∧ σ p = q := by
  obtain ⟨g, hg⟩ := exists_linearEquiv_rep_eq p q
  let σ : Equiv.Perm (Projectivization F V) :=
    { toFun := Projectivization.map (g : V →ₗ[F] V) g.injective
      invFun := Projectivization.map (g.symm : V →ₗ[F] V) g.symm.injective
      left_inv := fun r ↦ by
        induction r using Projectivization.ind with | h v hv =>
        simp [Projectivization.map_mk]
      right_inv := fun r ↦ by
        induction r using Projectivization.ind with | h v hv =>
        simp [Projectivization.map_mk] }
  have hσ_mk (s : Projectivization F V) :
      σ s = Projectivization.mk F (g s.rep) (by simp [s.rep_ne_zero]) := by
    change Projectivization.map (g : V →ₗ[F] V) g.injective s = _
    conv_lhs => rw [← s.mk_rep]
    exact Projectivization.map_mk (g : V →ₗ[F] V) g.injective s.rep s.rep_ne_zero
  have hu_ex : ∀ s : Projectivization F V, ∃ a : Fˣ, (a : F) • g s.rep = (σ s).rep := by
    intro s
    obtain ⟨a, ha⟩ :=
      Projectivization.exists_smul_eq_mk_rep F (g s.rep) (by simp [s.rep_ne_zero])
    refine ⟨a, ?_⟩
    rw [hσ_mk s]
    simpa [Units.smul_def] using ha
  choose u hu using hu_ex
  have hrep (r : Projectivization F V) :
      (u (σ.symm r) : F) • (σ.symm r).rep = g.symm r.rep := by
    have h1 := congrArg g.symm (hu (σ.symm r))
    simpa [map_smul] using h1
  have hmap_eval (φ : Module.Dual F V) :
      TauCeti.monomialEquiv u σ (TauCeti.projectiveEvalLinearMap F V φ) =
        TauCeti.projectiveEvalLinearMap F V (φ.comp (g.symm : V →ₗ[F] V)) := by
    ext r
    simp only [TauCeti.monomialEquiv_apply, TauCeti.projectiveEvalLinearMap_apply,
      LinearMap.comp_apply, ← smul_eq_mul, ← map_smul, hrep r]
    rfl
  refine ⟨u, σ, TauCeti.mem_monomialAut.mpr ⟨TauCeti.monomialEquiv_mem_monomialGroup u σ, ?_⟩, ?_⟩
  · ext w
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨φ, rfl⟩ := (TauCeti.mem_simplexCode F V).mp hx
      exact (TauCeti.mem_simplexCode F V).mpr
        ⟨φ.comp (g.symm : V →ₗ[F] V), (hmap_eval φ).symm⟩
    · intro hw
      obtain ⟨ψ, rfl⟩ := (TauCeti.mem_simplexCode F V).mp hw
      refine ⟨TauCeti.projectiveEvalLinearMap F V (ψ.comp (g : V →ₗ[F] V)),
        (TauCeti.mem_simplexCode F V).mpr ⟨ψ.comp (g : V →ₗ[F] V), rfl⟩, ?_⟩
      change TauCeti.monomialEquiv u σ
        (TauCeti.projectiveEvalLinearMap F V (ψ.comp (g : V →ₗ[F] V))) = _
      rw [hmap_eval]
      ext r
      simp
  · rw [hσ_mk p]
    simp_rw [hg]
    exact q.mk_rep

/-- By monomial-automorphism transitivity, every coordinate `p q : Projectivization F V` has the
same support distribution count in `TauCeti.simplexCode F V`. -/
theorem supportDistribution_simplexCode_eq {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (p q : Projectivization F V) :
    supportDistribution (TauCeti.simplexCode F V : Set (Projectivization F V → F)) p =
      supportDistribution (TauCeti.simplexCode F V : Set (Projectivization F V → F)) q := by
  obtain ⟨u, σ, haut, hσ⟩ := exists_monomialEquiv_simplexCode_apply p q
  have hmap : (TauCeti.simplexCode F V).map
      (TauCeti.monomialEquiv u σ : (Projectivization F V → F) →ₗ[F] (Projectivization F V → F)) =
      TauCeti.simplexCode F V :=
    (TauCeti.mem_monomialAut.mp haut).2
  have hsd := supportDistribution_map_monomialEquiv (TauCeti.simplexCode F V) u σ q
  have hqp : σ.symm q = p := σ.symm_apply_eq.mpr hσ.symm
  rw [hmap, hqp] at hsd
  exact hsd.symm

/-- Total nonzero entries across all codewords of `TauCeti.simplexCode F V` (Section 2,
lines 212–214), proved directly via `sum_supportDistribution_eq_sum_hammingNorm` (Theorem 2.1)
and constant Hamming weight without Theorem 2.2:
$$\sum_{p \in \mathbb{P}(V)} S_p(\mathcal{C}) = (|F|^{\dim_F V} - 1) \cdot |F|^{\dim_F V - 1}.$$ -/
theorem sum_supportDistribution_simplexCode (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [FiniteDimensional F V] [Fintype (Projectivization F V)] :
    ∑ p : Projectivization F V,
        supportDistribution (TauCeti.simplexCode F V : Set (Projectivization F V → F)) p =
      (Nat.card F ^ Module.finrank F V - 1) * Nat.card F ^ (Module.finrank F V - 1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hC : (TauCeti.simplexCode F V : Set (Projectivization F V → F)).Finite := Set.toFinite _
  rw [sum_supportDistribution_eq_sum_hammingNorm hC]
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hbot : TauCeti.simplexCode F V = ⊥ := TauCeti.simplexCode_eq_bot_iff.mpr hsub
    have hrank : Module.finrank F V = 0 := Module.finrank_zero_of_subsingleton
    rw [hrank, pow_zero, Nat.sub_self, zero_mul]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hc_mem : c ∈ TauCeti.simplexCode F V := hC.mem_toFinset.mp hc
    rw [hbot, Submodule.mem_bot] at hc_mem
    simp [hc_mem]
  · have hzero : (0 : Projectivization F V → F) ∈ hC.toFinset :=
      hC.mem_toFinset.mpr (TauCeti.simplexCode F V).zero_mem
    rw [← Finset.add_sum_erase _ _ hzero, hammingNorm_zero, zero_add]
    have hterm :
        ∑ c ∈ hC.toFinset.erase 0, hammingNorm c =
          ∑ _c ∈ hC.toFinset.erase 0, Fintype.card F ^ (Module.finrank F V - 1) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      exact TauCeti.hammingNorm_eq_of_mem_simplexCode
        (hC.mem_toFinset.mp (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)
    rw [hterm, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hzero,
      ← Nat.card_eq_card_finite_toFinset hC, SetLike.coe_sort_coe, TauCeti.natCard_simplexCode,
      Nat.card_eq_fintype_card]

private lemma natCard_sub_one_ne_zero (F K : Type*) [Field F] [Finite F] [Field K]
    [CharZero K] : (Nat.card F : K) - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h ↦
    (Finite.one_lt_card (α := F)).ne' (Nat.cast_injective (R := K) (by simpa using h))

/-- Projective space cardinality identity $n = \frac{|F|^{\dim_F V} - 1}{|F| - 1}$ in any
characteristic-zero field `K`, deduced directly from `Projectivization.card'`. -/
theorem natCard_projectivization_eq_div (F V K : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [FiniteDimensional F V] [Field K] [CharZero K] :
    (Nat.card (Projectivization F V) : K) =
      ((Nat.card F : K) ^ Module.finrank F V - 1) / ((Nat.card F : K) - 1) := by
  have : Finite V := Module.finite_of_finite F
  have hcard := congrArg (Nat.cast (R := K)) (Projectivization.card' F V)
  rw [Module.natCard_eq_pow_finrank (K := F) (V := V)] at hcard
  push_cast [Nat.card_pos] at hcard
  exact eq_div_of_mul_eq (natCard_sub_one_ne_zero F K) (eq_sub_of_add_eq hcard.symm)

/-- Division step in Section 2 (lines 217–219) over a characteristic-zero field `K`:
$$\frac{(|F|^m - 1) |F|^{m-1}}{n} = |F|^{m-1}(|F| - 1).$$ -/
theorem simplexCode_support_div_card (F V K : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [FiniteDimensional F V] [Nontrivial V] [Field K] [CharZero K] :
    (((Nat.card F : K) ^ Module.finrank F V - 1) *
          (Nat.card F : K) ^ (Module.finrank F V - 1)) /
        (Nat.card (Projectivization F V) : K) =
      (Nat.card F : K) ^ (Module.finrank F V - 1) * ((Nat.card F : K) - 1) := by
  have : Finite V := Module.finite_of_finite F
  have : Finite (Projectivization F V) :=
    (Projectivization.finite_iff_of_finite F V).mpr ‹Finite V›
  have hnum : (Nat.card F : K) ^ Module.finrank F V - 1 ≠ 0 := by
    have hgt1 : 1 < Nat.card F ^ Module.finrank F V :=
      one_lt_pow₀ Finite.one_lt_card Module.finrank_pos.ne'
    refine sub_ne_zero.mpr fun h ↦ hgt1.ne' (Nat.cast_injective (R := K) ?_)
    push_cast; exact h
  rw [natCard_projectivization_eq_div F V K]
  field_simp [natCard_sub_one_ne_zero F K, hnum]

/-- **Coordinate support distribution of the Simplex code** (Section 2, lines 216–219, proved
directly before Theorem 2.2): for every `p : Projectivization F V` over a finite field `F` and
finite-dimensional `V`,
$$S_p(\mathcal{C}) = |F|^{\dim_F V - 1} (|F| - 1).$$ -/
theorem supportDistribution_simplexCode (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [FiniteDimensional F V] (p : Projectivization F V) :
    supportDistribution (TauCeti.simplexCode F V : Set (Projectivization F V → F)) p =
      Nat.card F ^ (Module.finrank F V - 1) * (Nat.card F - 1) := by
  have : Finite V := Module.finite_of_finite F
  have : Finite (Projectivization F V) :=
    (Projectivization.finite_iff_of_finite F V).mpr ‹Finite V›
  let _ : Fintype (Projectivization F V) := Fintype.ofFinite _
  have hconst :
      ∑ q : Projectivization F V,
          supportDistribution (TauCeti.simplexCode F V : Set (Projectivization F V → F)) q =
        Nat.card (Projectivization F V) *
          supportDistribution (TauCeti.simplexCode F V : Set (Projectivization F V → F)) p := by
    rw [Finset.sum_congr rfl fun q _ ↦ supportDistribution_simplexCode_eq q p,
      Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
  have hcard := Projectivization.card' F V
  rw [Module.natCard_eq_pow_finrank (K := F) (V := V)] at hcard
  have hmul :
      Nat.card (Projectivization F V) *
          supportDistribution (TauCeti.simplexCode F V : Set (Projectivization F V → F)) p =
        Nat.card (Projectivization F V) *
          (Nat.card F ^ (Module.finrank F V - 1) * (Nat.card F - 1)) := by
    rw [← hconst, sum_supportDistribution_simplexCode F V,
      show Nat.card F ^ Module.finrank F V - 1 =
        Nat.card (Projectivization F V) * (Nat.card F - 1) by omega]
    ring
  let _ : Nonempty (Projectivization F V) := ⟨p⟩
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul

/-- **Support enumerator of the Simplex code** (Section 2, equation `(*)`, lines 220–223): for any
coordinate equivalence `e : Fin n ≃ Projectivization F V` and semiring `R`,
$$S_{\mathcal{C}}(z) = |F|^{\dim_F V - 1}(|F| - 1) \sum_{i=1}^n z^i.$$ -/
theorem supportEnumerator_reindex_simplexCode (F V : Type*) {n : ℕ} [Field F] [AddCommGroup V]
    [Module F V] [Finite F] [FiniteDimensional F V] (R : Type*) [Semiring R]
    (e : Fin n ≃ Projectivization F V) :
    supportEnumerator R (TauCeti.reindex (TauCeti.simplexCode F V) e : Set (Fin n → F)) =
      Polynomial.C ((Nat.card F ^ (Module.finrank F V - 1) * (Nat.card F - 1) : ℕ) : R) *
        coordSumPoly R n := by
  rw [supportEnumerator_def, coordSumPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [supportDistribution_reindex, supportDistribution_simplexCode F V (e i)]

end SimplexSupportEnumerator

/-! ### Section 5.1, Illustration 1: Simplex and Projective Hamming dual pair -/

section SimplexHammingIllustration

private lemma single_mem_reindex_iff {ι κ F : Type*} [Field F] [DecidableEq ι] [DecidableEq κ]
    (C : LinearCode F ι) (e : κ ≃ ι) (j : κ) (a : F) :
    Pi.single j a ∈ TauCeti.reindex C e ↔ Pi.single (e j) a ∈ C := by
  rw [TauCeti.mem_reindex]
  refine ⟨fun ⟨x, hx, hxj⟩ ↦ ?_, fun hx ↦ ⟨Pi.single (e j) a, hx, fun k ↦ ?_⟩⟩
  · have hxeq : x = Pi.single (e j) a := by
      ext i; obtain ⟨k, rfl⟩ := e.surjective i; rw [hxj k]
      by_cases hk : k = j <;> simp [hk, e.injective.eq_iff]
    rwa [← hxeq]
  · by_cases hk : k = j <;> simp [hk, e.injective.eq_iff]

/-- No standard basis vector `Pi.single p 1` belongs to `TauCeti.projectiveHammingCode F V`
(Section 5.1, line 470), since `∑ q, (Pi.single p 1 q) • q.rep = p.rep ≠ 0`. -/
theorem single_notMem_projectiveHammingCode (F V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [Fintype (Projectivization F V)] [DecidableEq (Projectivization F V)]
    (p : Projectivization F V) :
    Pi.single p (1 : F) ∉ TauCeti.projectiveHammingCode F V := by
  intro hmem
  rw [TauCeti.mem_projectiveHammingCode_iff, Fintype.sum_eq_single p] at hmem
  · exact p.rep_ne_zero (by simpa using hmem)
  · intro q hqp
    simp [Pi.single_eq_of_ne hqp]

/-- When `2 ≤ Module.finrank F V` over a finite field `F`, no standard basis vector
`Pi.single p 1` belongs to `TauCeti.simplexCode F V`, because every nonzero simplex codeword has
Hamming weight $|F|^{\dim_F V - 1} \ge 2 > 1$. -/
theorem single_notMem_simplexCode (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [FiniteDimensional F V] [DecidableEq (Projectivization F V)]
    (hm : 2 ≤ Module.finrank F V) (p : Projectivization F V) :
    Pi.single p (1 : F) ∉ TauCeti.simplexCode F V := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have : Finite V := Module.finite_of_finite F
  have : Finite (Projectivization F V) := (Projectivization.finite_iff_of_finite F V).mpr ‹_›
  let _ : Fintype (Projectivization F V) := Fintype.ofFinite _
  have : Nontrivial V := ⟨⟨p.rep, 0, p.rep_ne_zero⟩⟩
  intro hmem
  have hne0 : (Pi.single p (1 : F) : Projectivization F V → F) ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h0 p)
  have hwt := TauCeti.hammingNorm_eq_of_mem_simplexCode hmem hne0
  have hsingle : hammingNorm (Pi.single p (1 : F) : Projectivization F V → F) = 1 := by
    rw [← card_codewordSupport, codewordSupport_single p one_ne_zero, Finset.card_singleton]
  have hgt : 1 < Fintype.card F ^ (Module.finrank F V - 1) :=
    one_lt_pow₀ Fintype.one_lt_card (by omega)
  omega

/-- At every projective coordinate `p : Projectivization F V`, the support distribution of the
projective Hamming code `TauCeti.projectiveHammingCode F V` (`2 ≤ Module.finrank F V`) over a
finite field `F` is $S_p = |F|^{|\mathbb{P}(V)| - \dim_F V - 1}(|F| - 1)$ (Section 5.1, line 450).
-/
theorem supportDistribution_projectiveHammingCode (F V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [Finite F] [FiniteDimensional F V] [Fintype (Projectivization F V)]
    (hm : 2 ≤ Module.finrank F V) (p : Projectivization F V) :
    supportDistribution (TauCeti.projectiveHammingCode F V : Set (Projectivization F V → F)) p =
      Nat.card F ^ (Nat.card (Projectivization F V) - Module.finrank F V - 1) *
        (Nat.card F - 1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hnot : Pi.single p (1 : F) ∉ (TauCeti.projectiveHammingCode F V).euclideanDual := by
    rw [TauCeti.euclideanDual_projectiveHammingCode]; exact single_notMem_simplexCode F V hm p
  rw [supportDistribution_eq_ite_nat]
  simp only [hnot, ↓reduceIte, TauCeti.natCard_projectiveHammingCode, ← Nat.card_eq_fintype_card]
  rw [Nat.mul_comm (Nat.card F - 1)]
  congr 1
  have hdim_pos : 0 < Module.finrank F (TauCeti.projectiveHammingCode F V) :=
    Nat.pos_of_ne_zero fun h0 ↦
      TauCeti.projectiveHammingCode_ne_bot hm (Submodule.finrank_eq_zero.mp h0)
  rw [TauCeti.finrank_projectiveHammingCode, ← Nat.card_eq_fintype_card] at hdim_pos
  rw [show Nat.card F ^ (Nat.card (Projectivization F V) - Module.finrank F V) =
    Nat.card F ^ (Nat.card (Projectivization F V) - Module.finrank F V - 1) * Nat.card F by
    rw [← pow_succ, Nat.sub_add_cancel hdim_pos], Nat.mul_div_left _ Nat.card_pos]

/-- **Support enumerator of the projective Hamming code** (Section 5.1, lines 450–455): for any
coordinate indexing `e : Fin n ≃ Projectivization F V` of `TauCeti.projectiveHammingCode F V`
(`2 ≤ Module.finrank F V`) and any coefficient semiring `R`,
$$S_{C^\perp}(z) = |F|^{|\mathbb{P}(V)| - \dim_F V - 1}(|F| - 1) \sum_{i=1}^n z^i.$$ -/
theorem supportEnumerator_reindex_projectiveHammingCode (F V : Type*) {n : ℕ} [Field F]
    [AddCommGroup V] [Module F V] [Finite F] [FiniteDimensional F V]
    [Fintype (Projectivization F V)] (hm : 2 ≤ Module.finrank F V)
    (R : Type*) [Semiring R] (e : Fin n ≃ Projectivization F V) :
    supportEnumerator R
        (TauCeti.reindex (TauCeti.projectiveHammingCode F V) e : Set (Fin n → F)) =
      Polynomial.C
          ((Nat.card F ^ (Nat.card (Projectivization F V) - Module.finrank F V - 1) *
            (Nat.card F - 1) : ℕ) : R) *
        coordSumPoly R n := by
  rw [supportEnumerator_def, coordSumPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [supportDistribution_reindex, supportDistribution_projectiveHammingCode F V hm (e i)]

private lemma inv_pow_mul_pow_sub_one_mul_sub_one (F K : Type*) [Field F] [Finite F]
    [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k) :
    (Nat.card F ^ k : K)⁻¹ * ((Nat.card F ^ (k - 1) * (Nat.card F - 1) : ℕ) : K) =
      ((Nat.card F : K) - 1) / (Nat.card F : K) := by
  have hq0 : (Nat.card F : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hpow : (Nat.card F : K) ^ k = (Nat.card F : K) ^ (k - 1) * (Nat.card F : K) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  push_cast [Nat.card_pos]
  rw [hpow]
  field_simp [hq0]

/-- **Normalized support enumerator of the $q$-ary Simplex code** (Section 5.1, Illustration 1,
line 446): for any coordinate equivalence `e : Fin n ≃ Projectivization F V` and characteristic-zero
field `K`,
$$\frac{1}{|C|} S_C(z) = \frac{|F| - 1}{|F|} \sum_{i=1}^n z^i.$$ -/
theorem normalizedSupportEnumerator_reindex_simplexCode (F V : Type*) {n : ℕ} [Field F]
    [AddCommGroup V] [Module F V] [Finite F] (K : Type*) [Field K] [CharZero K]
    (e : Fin n ≃ Projectivization F V) :
    Polynomial.C (Nat.card (TauCeti.reindex (TauCeti.simplexCode F V) e) : K)⁻¹ *
        supportEnumerator K (TauCeti.reindex (TauCeti.simplexCode F V) e : Set (Fin n → F)) =
      Polynomial.C (((Nat.card F : K) - 1) / (Nat.card F : K)) * coordSumPoly K n := by
  have : Finite (Projectivization F V) := Finite.of_equiv (Fin n) e
  have : Finite V := (Projectivization.finite_iff_of_finite F V).mp ‹_›
  have : FiniteDimensional F V := Module.Finite.of_finite
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [supportEnumerator_def, coordSumPoly_def]
  · have : Nontrivial V := ⟨⟨(e ⟨0, hn⟩).rep, 0, (e ⟨0, hn⟩).rep_ne_zero⟩⟩
    have hcard : Nat.card (TauCeti.reindex (TauCeti.simplexCode F V) e) =
        Nat.card F ^ Module.finrank F V := by
      let _ : Fintype F := Fintype.ofFinite F
      rw [(TauCeti.isPermutationEquivalent_reindex _ e).card_eq, TauCeti.natCard_simplexCode,
        Nat.card_eq_fintype_card]
    rw [supportEnumerator_reindex_simplexCode F V K e, hcard, ← mul_assoc, ← Polynomial.C_mul,
      Nat.cast_pow, inv_pow_mul_pow_sub_one_mul_sub_one F K Module.finrank_pos]

/-- **Normalized support enumerator of the $q$-ary Projective Hamming code** (Section 5.1,
Illustration 1, line 454): when `2 ≤ Module.finrank F V`, for any coordinate equivalence
`e : Fin n ≃ Projectivization F V` and characteristic-zero field `K`,
$$\frac{1}{|C^\perp|} S_{C^\perp}(z) = \frac{|F| - 1}{|F|} \sum_{i=1}^n z^i.$$ -/
theorem normalizedSupportEnumerator_reindex_projectiveHammingCode (F V : Type*) {n : ℕ}
    [Field F] [AddCommGroup V] [Module F V] [Finite F] [FiniteDimensional F V]
    [Fintype (Projectivization F V)] (hm : 2 ≤ Module.finrank F V) (K : Type*) [Field K]
    [CharZero K] (e : Fin n ≃ Projectivization F V) :
    Polynomial.C (Nat.card (TauCeti.reindex (TauCeti.projectiveHammingCode F V) e) : K)⁻¹ *
        supportEnumerator K
          (TauCeti.reindex (TauCeti.projectiveHammingCode F V) e : Set (Fin n → F)) =
      Polynomial.C (((Nat.card F : K) - 1) / (Nat.card F : K)) * coordSumPoly K n := by
  let _ : Fintype F := Fintype.ofFinite F
  have hdim_pos : 1 ≤ Nat.card (Projectivization F V) - Module.finrank F V := by
    have hpos : 0 < Module.finrank F (TauCeti.projectiveHammingCode F V) :=
      Nat.pos_of_ne_zero fun h0 ↦
        TauCeti.projectiveHammingCode_ne_bot hm (Submodule.finrank_eq_zero.mp h0)
    rwa [TauCeti.finrank_projectiveHammingCode, ← Nat.card_eq_fintype_card] at hpos
  have hcard : Nat.card (TauCeti.reindex (TauCeti.projectiveHammingCode F V) e) =
      Nat.card F ^ (Nat.card (Projectivization F V) - Module.finrank F V) := by
    rw [(TauCeti.isPermutationEquivalent_reindex _ e).card_eq,
      TauCeti.natCard_projectiveHammingCode]
    simp only [Nat.card_eq_fintype_card]
  rw [supportEnumerator_reindex_projectiveHammingCode F V hm K e, hcard, ← mul_assoc,
    ← Polynomial.C_mul, Nat.cast_pow, inv_pow_mul_pow_sub_one_mul_sub_one F K hdim_pos]

/-- When `2 ≤ Module.finrank F V`, no standard basis vector belongs to either the reindexed Simplex
code or its dual Projective Hamming code, so `unconstrainedCoordPoly` equals `coordSumPoly`
(Section 5.1, line 474). -/
theorem unconstrainedCoordPoly_reindex_simplexCode (F V : Type*) {n : ℕ} [Field F]
    [AddCommGroup V] [Module F V] [Finite F] [FiniteDimensional F V]
    (hm : 2 ≤ Module.finrank F V) (R : Type*) [Semiring R]
    (e : Fin n ≃ Projectivization F V) :
    unconstrainedCoordPoly R (TauCeti.reindex (TauCeti.simplexCode F V) e) = coordSumPoly R n := by
  classical
  let _ : Fintype (Projectivization F V) := Fintype.ofEquiv (Fin n) e
  rw [unconstrainedCoordPoly_def, coordSumPoly_def]
  have hfilt :
      Finset.univ.filter (fun i : Fin n ↦
        Pi.single i (1 : F) ∉
          (TauCeti.reindex (TauCeti.simplexCode F V) e : Set (Fin n → F)) ∪
            ((TauCeti.reindex (TauCeti.simplexCode F V) e).euclideanDual : Set (Fin n → F))) =
        Finset.univ := by
    rw [Finset.filter_eq_self]
    intro i _
    rw [Set.mem_union, SetLike.mem_coe, SetLike.mem_coe, not_or, TauCeti.euclideanDual_reindex,
      TauCeti.euclideanDual_simplexCode, single_mem_reindex_iff, single_mem_reindex_iff]
    exact ⟨single_notMem_simplexCode F V hm (e i), single_notMem_projectiveHammingCode F V (e i)⟩
  rw [hfilt]

/-- **Simplex–Hamming support enumerator identity illustration** (Section 5.1, Illustration 1,
lines 458–481): when `2 ≤ Module.finrank F V`, both the left-hand side
$|C|^{-1} S_C(z) + |C^\perp|^{-1} S_{C^\perp}(z)$ and the right-hand side
$\frac{|F|-1}{|F|} (\sum_{i=1}^n z^i + \sum_{e_i \notin C \cup C^\perp} z^i)$ for the reindexed
Simplex–Hamming dual pair equal $\frac{2(|F| - 1)}{|F|} \sum_{i=1}^n z^i$. -/
theorem supportEnumerator_identity_reindex_simplexCode (F V : Type*) {n : ℕ} [Field F]
    [AddCommGroup V] [Module F V] [Finite F] [FiniteDimensional F V]
    [Fintype (Projectivization F V)] (hm : 2 ≤ Module.finrank F V)
    (K : Type*) [Field K] [CharZero K] (e : Fin n ≃ Projectivization F V) :
    Polynomial.C (Nat.card (TauCeti.reindex (TauCeti.simplexCode F V) e) : K)⁻¹ *
          supportEnumerator K (TauCeti.reindex (TauCeti.simplexCode F V) e : Set (Fin n → F)) +
        Polynomial.C (Nat.card (TauCeti.reindex (TauCeti.projectiveHammingCode F V) e) : K)⁻¹ *
          supportEnumerator K
            (TauCeti.reindex (TauCeti.projectiveHammingCode F V) e : Set (Fin n → F)) =
      Polynomial.C (2 * ((Nat.card F : K) - 1) / (Nat.card F : K)) * coordSumPoly K n ∧
    Polynomial.C (((Nat.card F : K) - 1) / (Nat.card F : K)) *
        (coordSumPoly K n +
          unconstrainedCoordPoly K (TauCeti.reindex (TauCeti.simplexCode F V) e)) =
      Polynomial.C (2 * ((Nat.card F : K) - 1) / (Nat.card F : K)) * coordSumPoly K n := by
  refine ⟨?_, ?_⟩
  · rw [normalizedSupportEnumerator_reindex_simplexCode F V K e,
      normalizedSupportEnumerator_reindex_projectiveHammingCode F V hm K e, ← add_mul,
      ← Polynomial.C_add]
    congr 2
    ring
  · rw [unconstrainedCoordPoly_reindex_simplexCode F V hm K e, ← two_mul, ← Polynomial.C_ofNat,
      ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    ring

end SimplexHammingIllustration

/-! ### Section 5.1, line 468 Erratum: Nonzero Simplex codewords do not have full support -/

section Line468Erratum

/-- **Refutation of the Section 5.1 line 468 full-support claim**: for *every* finite field `F`
(including $q > 2$) and every vector space `V` of dimension `2 ≤ Module.finrank F V`, every
nonzero codeword `w ∈ TauCeti.simplexCode F V` has Hamming weight strictly less than the code length
`Fintype.card (Projectivization F V)`. -/
theorem hammingNorm_lt_card_of_mem_simplexCode (F V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [Finite F] [FiniteDimensional F V] [DecidableEq F]
    [Fintype (Projectivization F V)] (hm : 2 ≤ Module.finrank F V)
    {w : Projectivization F V → F} (hw : w ∈ TauCeti.simplexCode F V) (hw0 : w ≠ 0) :
    hammingNorm w < Fintype.card (Projectivization F V) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp fun _ ↦ by
    have := Module.finrank_zero_of_subsingleton (R := F) (M := V); omega
  rw [TauCeti.hammingNorm_eq_of_mem_simplexCode hw hw0]
  conv_rhs =>
    rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank F V rfl,
      Nat.card_eq_fintype_card]
  have hsplit : ∑ i ∈ Finset.range (Module.finrank F V), Fintype.card F ^ i =
      (∑ i ∈ Finset.range (Module.finrank F V - 1), Fintype.card F ^ i) +
        Fintype.card F ^ (Module.finrank F V - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Module.finrank F V), Finset.sum_range_succ]
  have hge1 : 1 ≤ ∑ i ∈ Finset.range (Module.finrank F V - 1), Fintype.card F ^ i :=
    (pow_zero _).symm.trans_le
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
  omega

/-- **Explicit `q = 3, m = 2` counterexample to the line 468 full-support prose**: on `ZMod 3` and
`Fin 2 → ZMod 3`, the projective space has length `4`, there is an explicit nonzero codeword
`w ∈ TauCeti.simplexCode (ZMod 3) (Fin 2 → ZMod 3)` with weight `3 < 4` and a zero coordinate,
while still `∀ p, Pi.single p 1 ∉ TauCeti.simplexCode (ZMod 3) (Fin 2 → ZMod 3)`. -/
theorem simplexCode_zmod3_fin2_not_full_support :
    ∃ (instF : Fintype (Projectivization (ZMod 3) (Fin 2 → ZMod 3)))
      (instD : DecidableEq (Projectivization (ZMod 3) (Fin 2 → ZMod 3))),
      @Fintype.card (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) instF = 4 ∧
        (∃ w ∈ TauCeti.simplexCode (ZMod 3) (Fin 2 → ZMod 3),
          w ≠ 0 ∧
            @hammingNorm _ (fun _ ↦ ZMod 3) instF _ _ w = 3 ∧
            @hammingNorm _ (fun _ ↦ ZMod 3) instF _ _ w <
              @Fintype.card (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) instF ∧
            ∃ p : Projectivization (ZMod 3) (Fin 2 → ZMod 3), w p = 0) ∧
        ∀ p : Projectivization (ZMod 3) (Fin 2 → ZMod 3),
          @Pi.single _ (fun _ ↦ ZMod 3) _ instD p (1 : ZMod 3) ∉
            TauCeti.simplexCode (ZMod 3) (Fin 2 → ZMod 3) := by
  classical
  have : Finite (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) :=
    (Projectivization.finite_iff_of_finite (ZMod 3) (Fin 2 → ZMod 3)).mpr inferInstance
  let instF : Fintype (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) := Fintype.ofFinite _
  let instD : DecidableEq (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) := Classical.decEq _
  let _ := instF
  let _ := instD
  have hcard : @Fintype.card (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) instF = 4 := by
    rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank (ZMod 3) (Fin 2 → ZMod 3) rfl,
      Module.finrank_fin_fun, Nat.card_eq_fintype_card, ZMod.card]
    decide
  let φ : Module.Dual (ZMod 3) (Fin 2 → ZMod 3) := LinearMap.proj 0
  let w : Projectivization (ZMod 3) (Fin 2 → ZMod 3) → ZMod 3 :=
    TauCeti.projectiveEvalLinearMap (ZMod 3) (Fin 2 → ZMod 3) φ
  have hw : w ∈ TauCeti.simplexCode (ZMod 3) (Fin 2 → ZMod 3) :=
    (TauCeti.mem_simplexCode (ZMod 3) (Fin 2 → ZMod 3)).mpr ⟨φ, rfl⟩
  have eval_mk (v : Fin 2 → ZMod 3) (hv : v ≠ 0) :
      ∃ a : (ZMod 3)ˣ, w (Projectivization.mk (ZMod 3) v hv) = (a : ZMod 3) * v 0 := by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 3) v hv
    refine ⟨a, ?_⟩
    dsimp only [w]
    rw [TauCeti.projectiveEvalLinearMap_apply, ← ha, Units.smul_def, map_smul, smul_eq_mul]
    rfl
  have hw0 : w ≠ 0 := by
    obtain ⟨a, ha⟩ := eval_mk ![1, 0] (by decide)
    intro h0
    have hz : (a : ZMod 3) * (![1, 0] : Fin 2 → ZMod 3) 0 = 0 := ha.symm.trans (congrFun h0 _)
    simp at hz
  have hwt : @hammingNorm _ (fun _ ↦ ZMod 3) instF _ _ w = 3 := by
    rw [TauCeti.hammingNorm_eq_of_mem_simplexCode hw hw0, Module.finrank_fin_fun, ZMod.card]
    norm_num
  obtain ⟨a₀, ha₀⟩ := eval_mk ![0, 1] (by decide)
  have hp0 : w (Projectivization.mk (ZMod 3) ![0, 1] (by decide)) = 0 := by
    simpa using ha₀
  refine ⟨instF, instD, hcard, ⟨w, hw, hw0, hwt, by omega, _, hp0⟩, fun p ↦ ?_⟩
  exact single_notMem_simplexCode (ZMod 3) (Fin 2 → ZMod 3) (by simp) p

end Line468Erratum

end Papers.arxiv_2601_08744
