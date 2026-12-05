module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank I: Amata-Crupi monomial modules, Kozlov
   polytopes, and r-vectors of simplicial complexes", arXiv:2609.23605,
   https://arxiv.org/abs/2609.23605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Cascade
public import PaperLib.LinearAlgebra.ExteriorAlgebra.GenericInitial
public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2609_23605.SimplicialComplex

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

/-!
# Exterior Modules, Hilbert Functions, Kruskal--Katona, and the Submodule Hierarchy

Formalization of Section 3 (`sec-setup`), the algebraic portion of Section 4 (`sec-rank1`), and
Section 6 (`sec-hierarchy`) of `arXiv:2609.23605`
(`exterior-convex_article1_latest.tex`):

1. **Exterior algebras, graded free modules, Hilbert functions/series, and invariance
   (`def-exterior`, `def-free-module`, `thm-invariance`)**: `stdExteriorBasis`,
   `quotientHilbertFn`, `idealQuotientHilbertFn`, `quotientHilbertSeries`, and invariance under
   `initialSubmodule` and `genericInitialSubmodule`.
2. **Rank one (`def-sr-ideal`, `prop-dictionary`, `rem-three-rings`, `thm-kk`, `def-proper`)**:
   Stanley--Reisner bijection, Artinian comparison, Kruskal--Katona / Aramova--Herzog--Hibi
   theorem (plus the `(1, 3, 3, 0)` witness for `E_3 / (e_1 ∧ e_2 ∧ e_3)`), and algebraic
   properness `IsProperIdeal` matching `properFVecSet n` ($S_n$).
3. **Higher rank (`sec-hierarchy`, `def-ids`, `def-monomial-submodule`, `prop-hierarchy`,
   `prop-hierarchy-strict`, `ex-nonids`, `rem-ac-reduction`, `prop-in-ids`)**:
   `IsProperIdsSubmodule`, `IsProperMonomialSubmodule`, hierarchy inclusions and sharp strictness
   thresholds, `ex_nonids`, `rem_ac_reduction`, and componentwise initial-submodule splitting.

## Main declarations

- `Papers.arxiv_2609_23605.stdExteriorBasis`, `Papers.arxiv_2609_23605.quotientHilbertFn`,
  `Papers.arxiv_2609_23605.idealQuotientHilbertFn`,
  `Papers.arxiv_2609_23605.quotientHilbertSeries`
- `Papers.arxiv_2609_23605.hilbertFn_initialSubmodule_eq`,
  `Papers.arxiv_2609_23605.hilbertSeries_initialSubmodule_eq`,
  `Papers.arxiv_2609_23605.hilbertFn_genericInitialSubmodule_eq`,
  `Papers.arxiv_2609_23605.hilbertSeries_genericInitialSubmodule_eq`
- `Papers.arxiv_2609_23605.stanleyReisnerEquivMonomialIdeal`,
  `Papers.arxiv_2609_23605.hilbertFn_set_eq_faceCount_set`,
  `Papers.arxiv_2609_23605.idealQuotientHilbertFn_eq_artinianStanleyReisner`,
  `Papers.arxiv_2609_23605.exists_homogeneousIdeal_hilbertFn_iff`,
  `Papers.arxiv_2609_23605.footnote_hilbertFn_fin_three_top_monomial`
- `Papers.arxiv_2609_23605.IsProperIdeal`,
  `Papers.arxiv_2609_23605.isProperIdeal_iff_hilbertFn`,
  `Papers.arxiv_2609_23605.isProperIdeal_stanleyReisnerIdeal_iff`,
  `Papers.arxiv_2609_23605.properHilbertFnSet_eq_properFVecSet`
- `Papers.arxiv_2609_23605.IsProperIdsSubmodule`,
  `Papers.arxiv_2609_23605.IsProperMonomialSubmodule`,
  `Papers.arxiv_2609_23605.prop_hierarchy_monomial_imp_ids`,
  `Papers.arxiv_2609_23605.prop_hierarchy_ids_imp_homogeneous`,
  `Papers.arxiv_2609_23605.exists_homogeneous_ids_not_monomial_iff`,
  `Papers.arxiv_2609_23605.exists_homogeneous_not_ids_iff`,
  `Papers.arxiv_2609_23605.ex_nonids`, `Papers.arxiv_2609_23605.rem_ac_reduction`,
  `Papers.arxiv_2609_23605.prop_in_ids_split`,
  `Papers.arxiv_2609_23605.prop_in_ids_proper_iff`

## Formalization Notes

None.
-/

public section

open ExteriorAlgebra Finset
open scoped DirectSum LaurentPolynomial

namespace Papers.arxiv_2609_23605

/-! ### Private Helpers -/

private lemma ι_mul_comm_neg {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (u v : V) : ι R u * ι R v = -(ι R v * ι R u) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := R) (u + v)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma basis_univ_fin_three_eq_mul {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Module.Basis (Fin 3) R V) :
    b.ExteriorAlgebra (Finset.univ : Finset (Fin 3)) = ι R (b 0) * ι R (b 1) * ι R (b 2) := by
  have huniv : insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  have hnot : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hmul := TauCeti.ExteriorAlgebra.ι_mul_basis b (0 : Fin 3) ({1, 2} : Finset (Fin 3))
  rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, huniv,
    TauCeti.ExteriorAlgebra.basis_pair b (by decide : (1 : Fin 3) < 2),
    TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt] at hmul
  have hfilt : ((Finset.univ : Finset (Fin 3)).filter (· < (0 : Fin 3))).card = 0 := by decide
  rw [hfilt, pow_zero, one_smul] at hmul
  rw [← hmul, mul_assoc]

private lemma basis_mem_exteriorPower_aux {R V κ : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [LinearOrder κ] (b : Module.Basis κ R V) (σ : Finset κ) :
    b.ExteriorAlgebra σ ∈ ⋀[R]^σ.card V := by
  rw [ExteriorAlgebra.basis_apply]; exact ExteriorAlgebra.ιMulti_range R σ.card ⟨_, rfl⟩

private lemma basis_repr_sum_eq {R V κ : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [LinearOrder κ] (b : Module.Basis κ R V) (f : ExteriorAlgebra R V) :
    ∑ τ ∈ (b.ExteriorAlgebra.repr f).support, b.ExteriorAlgebra.repr f τ • b.ExteriorAlgebra τ =
      f := by
  have h := b.ExteriorAlgebra.linearCombination_repr f
  rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h

private lemma repr_decompose_exteriorPower_eq {R V κ : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [LinearOrder κ] (b : Module.Basis κ R V) (f : ExteriorAlgebra R V)
    (q : ℕ) (σ : Finset κ) :
    b.ExteriorAlgebra.repr
        (DirectSum.decompose (fun m : ℕ ↦ ⋀[R]^m V) f q : ExteriorAlgebra R V) σ =
      if σ.card = q then b.ExteriorAlgebra.repr f σ else 0 := by
  classical
  let 𝒜 : ℕ → Submodule R (ExteriorAlgebra R V) := fun m ↦ ⋀[R]^m V
  conv_lhs => rw [← basis_repr_sum_eq b f]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, map_sum,
    ← Finsupp.applyAddHom_apply, map_sum]
  have hterm : ∀ τ ∈ (b.ExteriorAlgebra.repr f).support,
      Finsupp.applyAddHom σ (b.ExteriorAlgebra.repr
        (DirectSum.decompose 𝒜 (b.ExteriorAlgebra.repr f τ • b.ExteriorAlgebra τ) q :
          ExteriorAlgebra R V)) =
      if τ = σ ∧ τ.card = q then b.ExteriorAlgebra.repr f τ else 0 := by
    intro τ _; rw [Finsupp.applyAddHom_apply]
    by_cases hcard : τ.card = q
    · have hmem : b.ExteriorAlgebra.repr f τ • b.ExteriorAlgebra τ ∈ 𝒜 q :=
        Submodule.smul_mem _ _ (hcard ▸ basis_mem_exteriorPower_aux b τ)
      rw [DirectSum.decompose_of_mem_same 𝒜 hmem, map_smul, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs with h1 h2 h2
      · simp
      · exact (h2 ⟨h1, hcard⟩).elim
      · exact (h1 h2.1).elim
      · simp
    · have hmem : b.ExteriorAlgebra.repr f τ • b.ExteriorAlgebra τ ∈ 𝒜 τ.card :=
        Submodule.smul_mem _ _ (basis_mem_exteriorPower_aux b τ)
      rw [DirectSum.decompose_of_mem_ne 𝒜 hmem hcard, map_zero, Finsupp.zero_apply]
      split_ifs with h2
      · exact (hcard h2.2).elim
      · rfl
  rw [Finset.sum_congr rfl hterm]; split_ifs with hcard
  · by_cases hsupp : σ ∈ (b.ExteriorAlgebra.repr f).support
    · rw [Finset.sum_eq_single σ (fun τ _ hne ↦ by simp [hne]) (fun hm ↦ (hm hsupp).elim)]
      simp [hcard]
    · rw [Finsupp.notMem_support_iff.mp hsupp]
      exact Finset.sum_eq_zero fun τ hτ ↦ by
        split_ifs with h
        · exact (hsupp (h.1 ▸ hτ)).elim
        · rfl
  · exact Finset.sum_eq_zero fun τ _ ↦ by
      split_ifs with h
      · exact (hcard (h.1 ▸ h.2)).elim
      · rfl

private lemma submodule_eq_bot_of_finrank_eq_zero {k M : Type*} [Field k] [AddCommGroup M]
    [Module k M] {S : Submodule k M} [Module.Finite k S] (h : Module.finrank k S = 0) : S = ⊥ := by
  have _ : Subsingleton S := Module.finrank_zero_iff.mp h
  exact (Submodule.eq_bot_iff S).mpr fun x hx ↦
    congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : S) 0)

private lemma exteriorPower_eq_bot_of_finrank_lt {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Module.Finite k V] {q : ℕ} (hq : Module.finrank k V < q) :
    ⋀[k]^q V = (⊥ : Submodule k (ExteriorAlgebra k V)) :=
  submodule_eq_bot_of_finrank_eq_zero (by
    rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hq])

private lemma zsmul_unit_one_ne_zero {k : Type*} [Field k] (u : ℤˣ) : (u • (1 : k)) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma repr_zsmul_unit {k V κ : Type*} [Field k] [AddCommGroup V] [Module k V]
    [LinearOrder κ] (b : Module.Basis κ k V) (u : ℤˣ) (x : ExteriorAlgebra k V) (σ : Finset κ) :
    b.ExteriorAlgebra.repr (u • x) σ = u • b.ExteriorAlgebra.repr x σ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma leadingMonomial_pot_slot_one {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {n : ℕ} (b : Module.Basis (Fin n) k V) {x : Fin 2 → ExteriorAlgebra k V} (hx : x ≠ 0)
    {σ : Finset (Fin n)} {u : ℤˣ} (hx1 : x 1 = u • b.ExteriorAlgebra σ) :
    leadingMonomial (ExteriorFreeMonomialOrder.pot (κ := Fin n) (ι := Fin 2)) b x hx =
      ((1 : Fin 2), σ) := by
  let pot := ExteriorFreeMonomialOrder.pot (κ := Fin n) (ι := Fin 2)
  have h1 : pot.ord.le ((1 : Fin 2), σ) (leadingMonomial pot b x hx) := by
    apply le_leadingMonomial_of_mem_support pot b hx
    rw [Finsupp.mem_support_iff, freeBasis_repr_apply, hx1, repr_zsmul_unit,
      Module.Basis.repr_self, Finsupp.single_eq_same]
    exact zsmul_unit_one_ne_zero u
  have h2 : pot.ord.le (leadingMonomial pot b x hx) ((1 : Fin 2), σ) := by
    have hsupp := leadingMonomial_mem_support pot b hx
    rcases hlm : leadingMonomial pot b x hx with ⟨p', τ'⟩
    rw [hlm] at hsupp; fin_cases p'
    · exact ((pot.ord.lt_iff_le_not_ge _ _).mp
        ((ExteriorFreeMonomialOrder.pot_ord_lt_iff (0 : Fin 2) (1 : Fin 2)
          τ' σ).mpr (Or.inl zero_lt_one))).1
    · rw [Finsupp.mem_support_iff] at hsupp
      change ((freeBasis b).repr x ((1 : Fin 2), τ')) ≠ 0 at hsupp
      rw [freeBasis_repr_apply, hx1, repr_zsmul_unit, Module.Basis.repr_self,
        Finsupp.single_apply] at hsupp
      have hτ : τ' = σ := by
        by_contra hne
        rw [ite_eq_right_iff.mpr fun (h : σ = τ') ↦ (hne h.symm).elim, smul_zero] at hsupp
        exact hsupp rfl
      subst hτ; exact pot.ord.le_refl _
  exact pot.ord.le_antisymm _ _ h2 h1

private lemma not_mem_initialSubmodule_pot_slot_zero {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] {n : ℕ} (b : Module.Basis (Fin n) k V)
    {M : Submodule (ExteriorAlgebra k V) (Fin 2 → ExteriorAlgebra k V)}
    (h1ne : ∀ x ∈ M, x ≠ 0 → x 1 ≠ 0) (σ : Finset (Fin n)) :
    freeBasis b ((0 : Fin 2), σ) ∉
      initialSubmodule (ExteriorFreeMonomialOrder.pot (κ := Fin n) (ι := Fin 2)) b M := by
  let pot := ExteriorFreeMonomialOrder.pot (κ := Fin n) (ι := Fin 2); intro hmem
  rw [mem_initialSubmodule_iff, (freeBasis b).mem_span_image] at hmem
  have hsupp : ((0 : Fin 2), σ) ∈
      ((freeBasis b).repr (freeBasis b ((0 : Fin 2), σ))).support := by
    rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self _
  obtain ⟨x, hxM, hxne, hlm⟩ := hmem hsupp
  obtain ⟨τ, hτ⟩ := Finsupp.support_nonempty_iff.mpr
    (b.ExteriorAlgebra.repr.map_ne_zero_iff.mpr (h1ne x hxM hxne))
  have hle := le_leadingMonomial_of_mem_support pot b hxne
    (show ((1 : Fin 2), τ) ∈ ((freeBasis b).repr x).support by
      simpa [freeBasis_repr_apply] using hτ)
  rw [hlm] at hle
  exact ((pot.ord.lt_iff_le_not_ge _ _).mp
    ((ExteriorFreeMonomialOrder.pot_ord_lt_iff (0 : Fin 2) (1 : Fin 2)
      σ τ).mpr (Or.inl zero_lt_one))).2 hle

/-! ### 1. Exterior Algebra, Free Modules, Hilbert Functions, and Invariance -/

section SetupAndInvariance

/-- The standard basis `e_1, ..., e_n` of `Fin n → k` (`def-exterior`). -/
noncomputable def stdExteriorBasis (k : Type*) [CommRing k] (n : ℕ) :
    Module.Basis (Fin n) k (Fin n → k) := Pi.basisFun k (Fin n)

theorem stdExteriorBasis_def (k : Type*) [CommRing k] (n : ℕ) :
    stdExteriorBasis k n = Pi.basisFun k (Fin n) := by rfl

@[simp] theorem stdExteriorBasis_apply (k : Type*) [CommRing k] (n : ℕ) (i j : Fin n) :
    stdExteriorBasis k n i j = if j = i then 1 else 0 := by
  simp [stdExteriorBasis_def, Pi.single_apply]

/-- The **Hilbert function** $H_{F/M}(j) = \dim_k (F/M)_j$ of the quotient of the shifted free
module $F = \bigoplus_{i} E(-d_i)$ by a graded submodule $M \subseteq F$ (`def-free-module`). -/
noncomputable def quotientHilbertFn (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    {ι : Type*} [Finite ι] (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ) : ℕ :=
  Module.finrank k (((freeGrading k V d).quotient M hM).piece j)

/-- The rank-one **Hilbert function** $H_{E/I}(j) = \dim_k (E/I)_j$ for a two-sided ideal
$I \subseteq E$ (`def-free-module`, `sec-rank1`). -/
noncomputable def idealQuotientHilbertFn (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    (I : Ideal (ExteriorAlgebra k V)) [I.IsTwoSided] (j : ℕ) : ℕ :=
  Module.finrank k (TauCeti.GradedAlgebra.quotientPiece (fun q : ℕ ↦ ⋀[k]^q V) I j)

/-- The **Hilbert series** $H_{F/M}(t) = \sum_j H_{F/M}(j)\, t^j \in \mathbb{Z}[t, t^{-1}]$
(`def-free-module`). -/
noncomputable def quotientHilbertSeries (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    {ι : Type*} [Fintype ι] (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) : LaurentPolynomial ℤ :=
  ∑ j ∈ Finset.univ.biUnion (fun i : ι ↦ Finset.Icc (d i) (d i + (Module.finrank k V : ℤ))),
    LaurentPolynomial.C (quotientHilbertFn k V d M hM j : ℤ) * LaurentPolynomial.T j

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Dimension of the `j`-th exterior power: `dim_k E_j = n.choose j` (`sec-setup`). -/
theorem finrank_exteriorPower_eq_choose {n : ℕ} (b : Module.Basis (Fin n) k V) (j : ℕ) :
    Module.finrank k (⋀[k]^j V) = n.choose j := by
  have _ : Module.Finite k V := Module.Finite.of_basis b
  rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Total dimension of the exterior algebra: `dim_k E = 2 ^ n` (`sec-setup`). -/
theorem finrank_exteriorAlgebra_eq_two_pow {n : ℕ} (b : Module.Basis (Fin n) k V) :
    Module.finrank k (ExteriorAlgebra k V) = 2 ^ n := by
  have _ : Module.Free k V := Module.Free.of_basis b
  have _ : Module.Finite k V := Module.Finite.of_basis b
  rw [TauCeti.ExteriorAlgebra.finrank_eq_two_pow, Module.finrank_eq_card_basis b, Fintype.card_fin]

theorem quotientHilbertFn_def {ι : Type*} [Finite ι] (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ) :
    quotientHilbertFn k V d M hM j =
      Module.finrank k (((freeGrading k V d).quotient M hM).piece j) := by rfl

theorem quotientHilbertFn_congr {ι : Type*} [Finite ι] (d : ι → ℤ)
    {M₁ M₂ : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)} (hEq : M₁ = M₂)
    {h₁ : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M₁}
    {h₂ : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M₂} (j : ℤ) :
    quotientHilbertFn k V d M₁ h₁ j = quotientHilbertFn k V d M₂ h₂ j := by subst hEq; rfl

theorem idealQuotientHilbertFn_def (I : Ideal (ExteriorAlgebra k V)) [I.IsTwoSided] (j : ℕ) :
    idealQuotientHilbertFn k V I j =
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece (fun q : ℕ ↦ ⋀[k]^q V) I j) := by rfl

theorem idealQuotientHilbertFn_congr {I J : Ideal (ExteriorAlgebra k V)} [I.IsTwoSided]
    [J.IsTwoSided] (h : I = J) (j : ℕ) :
    idealQuotientHilbertFn k V I j = idealQuotientHilbertFn k V J j := by subst h; rfl

@[simp] theorem idealQuotientHilbertFn_top (j : ℕ) :
    idealQuotientHilbertFn k V (⊤ : Ideal (ExteriorAlgebra k V)) j = 0 := by
  rw [idealQuotientHilbertFn_def]
  have hbot : TauCeti.GradedAlgebra.quotientPiece (fun q : ℕ ↦ ⋀[k]^q V)
      (⊤ : Ideal (ExteriorAlgebra k V)) j = ⊥ :=
    (TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff _ _).mpr fun _ _ ↦ trivial
  rw [hbot, finrank_bot]

theorem idealQuotientHilbertFn_bot [Module.Finite k V] (j : ℕ) :
    idealQuotientHilbertFn k V (⊥ : Ideal (ExteriorAlgebra k V)) j =
      (Module.finrank k V).choose j := by
  rw [idealQuotientHilbertFn_def, TauCeti.GradedAlgebra.finrank_quotientPiece_bot,
    exteriorPower.finrank_eq]

/-- Hilbert-function splitting for `directSumSubmodule I`. -/
theorem quotientHilbertFn_directSumSubmodule [Module.Finite k V] {ι : Type*} [Fintype ι]
    (d : ι → ℤ) (I : ι → Ideal (ExteriorAlgebra k V)) [∀ i, (I i).IsTwoSided]
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece (directSumSubmodule I))
    (j : ℤ) :
    quotientHilbertFn k V d (directSumSubmodule I) hM j =
      ∑ i : ι, if 0 ≤ j - d i then idealQuotientHilbertFn k V (I i) (j - d i).toNat else 0 :=
  finrank_quotientPiece_directSumSubmodule d I hM j

/-- Face-count splitting for a direct sum of Stanley--Reisner ideals. -/
theorem quotientHilbertFn_directSumSubmodule_stanleyReisnerIdeal {κ ι : Type*} [Fintype κ]
    [LinearOrder κ] [Fintype ι] (b : Module.Basis κ k V) (d : ι → ℤ)
    (Δ : ι → LowerSet (Finset κ))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece
      (directSumSubmodule fun i ↦ stanleyReisnerIdeal b (Δ i))) (j : ℤ) :
    quotientHilbertFn k V d (directSumSubmodule fun i ↦ stanleyReisnerIdeal b (Δ i)) hM j =
      ∑ i : ι, if 0 ≤ j - d i then (Δ i).faceCount (j - d i).toNat else 0 :=
  finrank_quotientPiece_directSumSubmodule_stanleyReisnerIdeal b d Δ hM j

/-- Outside `⋃ i, [d i, d i + finrank k V]`, `quotientHilbertFn` vanishes. -/
theorem quotientHilbertFn_eq_zero_of_notMem_support [Module.Finite k V] {ι : Type*} [Finite ι]
    (d : ι → ℤ) (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) {j : ℤ}
    (hj : ∀ i : ι, j < d i ∨ d i + (Module.finrank k V : ℤ) < j) :
    quotientHilbertFn k V d M hM j = 0 := by
  let _ := Fintype.ofFinite ι
  have hadd := finrank_quotient_piece_add_finrank_submodule_piece d M hM j
  have htot := finrank_freeGrading_piece_eq_sum_choose (Module.finBasis k V) d j
  have hzero : Module.finrank k ((freeGrading k V d).piece j) = 0 := by
    rw [htot, Finset.sum_eq_zero]; intro i _
    rcases hj i with hlt | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    · rw [ite_eq_left_iff.mpr fun h ↦ by omega, Fintype.card_fin,
        Nat.choose_eq_zero_of_lt (by omega)]
  rw [hzero] at hadd; rw [quotientHilbertFn_def]; omega

theorem quotientHilbertSeries_def {ι : Type*} [Fintype ι] (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) :
    quotientHilbertSeries k V d M hM =
      ∑ j ∈ Finset.univ.biUnion (fun i : ι ↦ Finset.Icc (d i) (d i + (Module.finrank k V : ℤ))),
        LaurentPolynomial.C (quotientHilbertFn k V d M hM j : ℤ) * LaurentPolynomial.T j := by rfl

@[simp] theorem coeff_quotientHilbertSeries [Module.Finite k V] {ι : Type*} [Fintype ι]
    (d : ι → ℤ) (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ) :
    (quotientHilbertSeries k V d M hM).coeff j = (quotientHilbertFn k V d M hM j : ℤ) := by
  let S : Finset ℤ :=
    Finset.univ.biUnion fun i : ι ↦ Finset.Icc (d i) (d i + (Module.finrank k V : ℤ))
  have hsum : quotientHilbertSeries k V d M hM =
      ∑ m ∈ S, AddMonoidAlgebra.single m (quotientHilbertFn k V d M hM m : ℤ) := by
    rw [quotientHilbertSeries_def]
    exact Finset.sum_congr rfl fun m _ ↦ (LaurentPolynomial.single_eq_C_mul_T _ _).symm
  rw [hsum]
  change (AddMonoidAlgebra.coeffAddEquiv
    (∑ m ∈ S, AddMonoidAlgebra.single m (quotientHilbertFn k V d M hM m : ℤ))) j = _
  rw [map_sum, ← Finsupp.applyAddHom_apply, map_sum]
  have hterm : ∀ m ∈ S,
      Finsupp.applyAddHom j (AddMonoidAlgebra.coeffAddEquiv
        (AddMonoidAlgebra.single m (quotientHilbertFn k V d M hM m : ℤ))) =
      if m = j then (quotientHilbertFn k V d M hM m : ℤ) else 0 := fun m _ ↦ by
    change (Finsupp.single m (quotientHilbertFn k V d M hM m : ℤ)) j = _
    exact Finsupp.single_apply
  rw [Finset.sum_congr rfl hterm]
  by_cases hj : j ∈ S
  · rw [Finset.sum_eq_single j (fun m _ hmj ↦ ite_eq_right_iff.mpr fun (h : m = j) ↦ (hmj h).elim)
      (fun h ↦ (h hj).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun (h : m = j) ↦ (hj (h ▸ hm)).elim]
    have hzero : quotientHilbertFn k V d M hM j = 0 := by
      refine quotientHilbertFn_eq_zero_of_notMem_support d M hM fun i ↦ ?_
      have hi : j ∉ Finset.Icc (d i) (d i + (Module.finrank k V : ℤ)) := fun h ↦
        hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi; exact hi
    simp [hzero]

/-- Support bound for `quotientHilbertSeries`: if `dmin ≤ d i ≤ dmax` for all `i`, every
nonzero term has degree in `[dmin, dmax + finrank k V]` (`def-free-module`). -/
theorem support_quotientHilbertSeries_subset [Module.Finite k V] {ι : Type*} [Fintype ι]
    (d : ι → ℤ) (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M)
    {dmin dmax : ℤ} (hd : ∀ i : ι, dmin ≤ d i ∧ d i ≤ dmax) :
    (quotientHilbertSeries k V d M hM).coeff.support ⊆
      Finset.Icc dmin (dmax + (Module.finrank k V : ℤ)) := by
  intro j hj; rw [Finsupp.mem_support_iff, coeff_quotientHilbertSeries] at hj
  have hne : quotientHilbertFn k V d M hM j ≠ 0 := fun h ↦ hj (by simp [h])
  have hex : ∃ i : ι, d i ≤ j ∧ j ≤ d i + (Module.finrank k V : ℤ) := by
    by_contra hall; push Not at hall
    exact hne (quotientHilbertFn_eq_zero_of_notMem_support d M hM fun i ↦
      (lt_or_ge j (d i)).imp id fun h ↦ hall i h)
  obtain ⟨i, h1, h2⟩ := hex; obtain ⟨hmin, hmax⟩ := hd i
  exact Finset.mem_Icc.mpr ⟨hmin.trans h1, h2.trans (by omega)⟩

theorem quotientHilbertSeries_eq_iff [Module.Finite k V] {ι : Type*} [Fintype ι] (d : ι → ℤ)
    {M₁ M₂ : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (h₁ : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M₁)
    (h₂ : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M₂) :
    quotientHilbertSeries k V d M₁ h₁ = quotientHilbertSeries k V d M₂ h₂ ↔
      ∀ j : ℤ, quotientHilbertFn k V d M₁ h₁ j = quotientHilbertFn k V d M₂ h₂ j := by
  refine ⟨fun h j ↦ ?_, fun h ↦ LaurentPolynomial.ext fun j ↦ by simp [h j]⟩
  have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff j) h
  rw [coeff_quotientHilbertSeries, coeff_quotientHilbertSeries] at hc
  exact Int.ofNat.inj hc

/-- **Hilbert-function invariance under initial submodules (`thm-invariance` (1))**: over any field
`k` and for any free-module monomial order `m`, $H_{F/\mathrm{in}_>(M)}(j) = H_{F/M}(j)$. -/
theorem hilbertFn_initialSubmodule_eq {κ ι : Type*} [Finite κ] [LinearOrder κ] [Finite ι]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ) :
    quotientHilbertFn k V d (initialSubmodule m b M) (isHomogeneous_initialSubmodule m b d M) j =
      quotientHilbertFn k V d M hM j := by
  let _ := Fintype.ofFinite ι
  exact finrank_quotientPiece_initialSubmodule_eq m b d M hM j

/-- **Hilbert-series invariance under initial submodules (`thm-invariance` (1))**. -/
theorem hilbertSeries_initialSubmodule_eq {κ ι : Type*} [Finite κ] [LinearOrder κ] [Fintype ι]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) :
    quotientHilbertSeries k V d (initialSubmodule m b M)
        (isHomogeneous_initialSubmodule m b d M) =
      quotientHilbertSeries k V d M hM := by
  have _ : Module.Finite k V := Module.Finite.of_basis b
  exact (quotientHilbertSeries_eq_iff d _ hM).mpr (hilbertFn_initialSubmodule_eq m b d M hM)

/-- **Hilbert-function invariance under generic initial submodules (`thm-invariance` (2))**: over
an infinite field `k`, $H_{F/\mathrm{gin}_>(M)}(j) = H_{F/M}(j)$. -/
theorem hilbertFn_genericInitialSubmodule_eq [Infinite k] {κ ι : Type*} [Fintype κ] [LinearOrder κ]
    [Fintype ι] (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ) :
    quotientHilbertFn k V d (genericInitialSubmodule m b d M)
        (isHomogeneous_genericInitialSubmodule m b d M) j =
      quotientHilbertFn k V d M hM j :=
  finrank_quotientPiece_genericInitialSubmodule_eq m b d hM j

/-- **Hilbert-series invariance under generic initial submodules (`thm-invariance` (2))**. -/
theorem hilbertSeries_genericInitialSubmodule_eq [Infinite k] {κ ι : Type*} [Fintype κ]
    [LinearOrder κ] [Fintype ι] (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V)
    (d : ι → ℤ) (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) :
    quotientHilbertSeries k V d (genericInitialSubmodule m b d M)
        (isHomogeneous_genericInitialSubmodule m b d M) =
      quotientHilbertSeries k V d M hM := by
  have _ : Module.Finite k V := Module.Finite.of_basis b
  exact (quotientHilbertSeries_eq_iff d _ hM).mpr (hilbertFn_genericInitialSubmodule_eq m b d M hM)

/-- Rank-one Hilbert-function invariance under initial ideals (`thm-invariance` for `r = 1`). -/
theorem idealQuotientHilbertFn_initialIdeal_eq {κ : Type*} [Finite κ] [LinearOrder κ]
    (m₀ : ExteriorMonomialOrder κ) (b : Module.Basis κ k V) {I : Ideal (ExteriorAlgebra k V)}
    [I.IsTwoSided] (hI : I.IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q V)) (j : ℕ) :
    idealQuotientHilbertFn k V (initialIdeal m₀ b I) j = idealQuotientHilbertFn k V I j :=
  finrank_quotientPiece_initialIdeal_eq m₀ b hI j

end SetupAndInvariance

/-! ### 2. Rank One: Dictionary, Artinian Comparison, Kruskal--Katona, and Properness -/

section RankOne

section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **Stanley--Reisner dictionary, Part (1), surviving basis (`prop-dictionary` (1))**: the
degree-`j` piece of `E / I_Δ` is spanned by the linearly independent images of the surviving
monomials `{e_σ | σ ∈ Δ, |σ| = j}`. -/
theorem quotientPiece_stanleyReisnerIdeal_eq_span_surviving {κ : Type*} [LinearOrder κ]
    (b : Module.Basis κ k V) (Δ : LowerSet (Finset κ)) (j : ℕ) :
    TauCeti.GradedAlgebra.quotientPiece (fun q : ℕ ↦ ⋀[k]^q V) (stanleyReisnerIdeal b Δ) j =
      Submodule.span k
        ((fun σ : Finset κ ↦ Ideal.Quotient.mk (stanleyReisnerIdeal b Δ) (b.ExteriorAlgebra σ)) ''
          {σ : Finset κ | σ ∈ Δ ∧ σ.card = j}) := by
  rw [quotientPiece_stanleyReisnerIdeal_eq_span b Δ j]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  refine ⟨fun ⟨σ, hσ, hcard, hx⟩ ↦ ⟨σ, ⟨hσ, hcard⟩, by
      rwa [stanleyReisnerMonomialBasis_apply] at hx⟩,
    fun ⟨σ, ⟨hσ, hcard⟩, hx⟩ ↦ ⟨σ, hσ, hcard, by rwa [stanleyReisnerMonomialBasis_apply]⟩⟩

/-- **Stanley--Reisner dictionary, Part (1) (`prop-dictionary` (1))**: `H_{E/I_Δ}(j) = f_j(Δ)`. -/
theorem idealQuotientHilbertFn_stanleyReisnerIdeal {κ : Type*} [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ k V) (Δ : LowerSet (Finset κ)) (j : ℕ) :
    idealQuotientHilbertFn k V (stanleyReisnerIdeal b Δ) j = Δ.faceCount j :=
  finrank_quotientPiece_stanleyReisnerIdeal b Δ j

/-- **Stanley--Reisner dictionary, Part (2) (`prop-dictionary` (2))**: bijection `Δ ↦ I_Δ` from
order ideals `LowerSet (Finset κ)` to exterior monomial ideals. -/
noncomputable def stanleyReisnerEquivMonomialIdeal {κ : Type*} [LinearOrder κ]
    (b : Module.Basis κ k V) :
    LowerSet (Finset κ) ≃ {I : Ideal (ExteriorAlgebra k V) // IsMonomialIdeal b I} :=
  (stanleyReisnerOrderIso b).toEquiv.trans OrderDual.ofDual

theorem stanleyReisnerEquivMonomialIdeal_def {κ : Type*} [LinearOrder κ] (b : Module.Basis κ k V) :
    stanleyReisnerEquivMonomialIdeal b =
      (stanleyReisnerOrderIso b).toEquiv.trans OrderDual.ofDual := by rfl

@[simp] theorem stanleyReisnerEquivMonomialIdeal_apply {κ : Type*} [LinearOrder κ]
    (b : Module.Basis κ k V) (Δ : LowerSet (Finset κ)) :
    (stanleyReisnerEquivMonomialIdeal b Δ).1 = stanleyReisnerIdeal b Δ := by
  simp [stanleyReisnerEquivMonomialIdeal_def, stanleyReisnerOrderIso_apply]

@[simp] theorem stanleyReisnerEquivMonomialIdeal_symm_apply {κ : Type*} [LinearOrder κ]
    (b : Module.Basis κ k V) (I : {I : Ideal (ExteriorAlgebra k V) // IsMonomialIdeal b I}) :
    (stanleyReisnerEquivMonomialIdeal b).symm I = stanleyReisnerComplex b I.1 := by
  simp [stanleyReisnerEquivMonomialIdeal_def, stanleyReisnerOrderIso_symm_apply]

theorem stanleyReisnerEquivMonomialIdeal_bot {κ : Type*} [LinearOrder κ] (b : Module.Basis κ k V) :
    (stanleyReisnerEquivMonomialIdeal b (⊥ : LowerSet (Finset κ))).1 = ⊤ := by
  rw [stanleyReisnerEquivMonomialIdeal_apply, stanleyReisnerIdeal_bot]

/-- **Stanley--Reisner dictionary, Part (3) (`prop-dictionary` (3))**: graded ideal Hilbert
functions coincide with `f`-vectors of all order ideals in `LowerSet (Finset (Fin n))`. -/
theorem hilbertFn_set_eq_faceCount_set {n : ℕ} (b : Module.Basis (Fin n) k V) :
    {h : Fin (n + 1) → ℕ | ∃ (I : Ideal (ExteriorAlgebra k V)) (_ : I.IsTwoSided),
        I.IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q V) ∧
        ∀ j : Fin (n + 1), idealQuotientHilbertFn k V I j.val = h j} =
      {h : Fin (n + 1) → ℕ | ∃ Δ : LowerSet (Finset (Fin n)),
        ∀ j : Fin (n + 1), Δ.faceCount j.val = h j} := by
  ext h; refine ⟨?_, ?_⟩
  · rintro ⟨I, _, hI, hh⟩
    let m₀ : ExteriorMonomialOrder (Fin n) := ExteriorFreeMonomialOrder.pot
    let Δ := stanleyReisnerComplex b (initialIdeal m₀ b I)
    have hJeq := stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b
      (isMonomialIdeal_initialIdeal m₀ b I)
    exact ⟨Δ, fun j ↦ by
      rw [← idealQuotientHilbertFn_stanleyReisnerIdeal b Δ j.val,
        idealQuotientHilbertFn_congr hJeq j.val,
        idealQuotientHilbertFn_initialIdeal_eq m₀ b hI j.val, hh j]⟩
  · rintro ⟨Δ, hΔ⟩
    exact ⟨stanleyReisnerIdeal b Δ, inferInstance, isHomogeneous_stanleyReisnerIdeal b Δ,
      fun j ↦ (idealQuotientHilbertFn_stanleyReisnerIdeal b Δ j.val).trans (hΔ j)⟩

/-- Rank-nullity characterization: `H_{E/I}(q) = dim_k(⋀^q V)` iff `I ⊓ ⋀^q V = ⊥`. -/
theorem idealQuotientHilbertFn_eq_finrank_exteriorPower_iff [Module.Finite k V]
    (I : Ideal (ExteriorAlgebra k V)) [I.IsTwoSided] (q : ℕ) :
    idealQuotientHilbertFn k V I q = Module.finrank k (⋀[k]^q V) ↔
      I.restrictScalars k ⊓ (⋀[k]^q V) = ⊥ := by
  let f : (⋀[k]^q V) →ₗ[k] (ExteriorAlgebra k V ⧸ I) :=
    (Ideal.Quotient.mkₐ k I).toLinearMap.comp (⋀[k]^q V).subtype
  have hrange : LinearMap.range f =
      TauCeti.GradedAlgebra.quotientPiece (fun m : ℕ ↦ ⋀[k]^m V) I q := by
    rw [TauCeti.GradedAlgebra.quotientPiece_def, LinearMap.range_comp, Submodule.range_subtype]
  have hker_eq : LinearMap.ker f = ⊥ ↔ I.restrictScalars k ⊓ (⋀[k]^q V) = ⊥ := by
    simp only [Submodule.eq_bot_iff, LinearMap.mem_ker, Submodule.mem_inf,
      Submodule.restrictScalars_mem]
    refine ⟨fun h x ⟨hxI, hxq⟩ ↦ ?_, fun h ⟨x, hxq⟩ hx ↦ Subtype.ext (h x ⟨?_, hxq⟩)⟩
    · exact congrArg Subtype.val (h ⟨x, hxq⟩ (by simpa [f] using
        (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr hxI))
    · exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp (by simpa [f] using hx)
  have hadd := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange] at hadd; rw [idealQuotientHilbertFn_def, ← hker_eq]
  exact ⟨fun h ↦ submodule_eq_bot_of_finrank_eq_zero (by omega), fun h ↦ by
    rw [h, finrank_bot, add_zero] at hadd; exact hadd⟩

/-- For any two-sided ideal `I`, `H_{E/I}(0) = 0 ↔ I = ⊤` (`prop-dictionary` (3)). -/
theorem idealQuotientHilbertFn_zero_eq_zero_iff [Module.Finite k V]
    (I : Ideal (ExteriorAlgebra k V)) [I.IsTwoSided] :
    idealQuotientHilbertFn k V I 0 = 0 ↔ I = ⊤ := by
  rw [idealQuotientHilbertFn_def]
  refine ⟨fun h0 ↦ ?_, fun htop ↦ by subst htop; exact idealQuotientHilbertFn_top 0⟩
  have hbot : TauCeti.GradedAlgebra.quotientPiece (fun q : ℕ ↦ ⋀[k]^q V) I 0 = ⊥ :=
    submodule_eq_bot_of_finrank_eq_zero h0
  rw [Ideal.eq_top_iff_one]
  exact (TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff _ _).mp hbot 1 (SetLike.one_mem_graded _)

/-- For any two-sided ideal `I`, `H_{E/I}(0) = 1 ↔ I ≠ ⊤` (`prop-dictionary` (3)). -/
theorem idealQuotientHilbertFn_zero_eq_one_iff [Module.Finite k V]
    (I : Ideal (ExteriorAlgebra k V)) [I.IsTwoSided] :
    idealQuotientHilbertFn k V I 0 = 1 ↔ I ≠ ⊤ := by
  have hle : idealQuotientHilbertFn k V I 0 ≤ 1 := by
    let f : (⋀[k]^0 V) →ₗ[k] (ExteriorAlgebra k V ⧸ I) :=
      (Ideal.Quotient.mkₐ k I).toLinearMap.comp (⋀[k]^0 V).subtype
    have hadd := LinearMap.finrank_range_add_finrank_ker f
    have hrange : LinearMap.range f =
        TauCeti.GradedAlgebra.quotientPiece (fun m : ℕ ↦ ⋀[k]^m V) I 0 := by
      rw [TauCeti.GradedAlgebra.quotientPiece_def, LinearMap.range_comp, Submodule.range_subtype]
    rw [hrange, exteriorPower.finrank_eq, Nat.choose_zero_right] at hadd
    rw [idealQuotientHilbertFn_def]; omega
  rw [← not_iff_not, not_not, ← idealQuotientHilbertFn_zero_eq_zero_iff I]; omega

/-- **Three rings comparison (`rem-three-rings`)**: `E / I_Δ` and the artinified Stanley--Reisner
ring `k[x_1, ..., x_n] / (I_Δ^sym + (x_1^2, ..., x_n^2))` have identical Hilbert functions. -/
theorem idealQuotientHilbertFn_eq_artinianStanleyReisner {κ : Type*} [Finite κ] [LinearOrder κ]
    (b : Module.Basis κ k V) (Δ : LowerSet (Finset κ)) (j : ℕ) :
    idealQuotientHilbertFn k V (stanleyReisnerIdeal b Δ) j =
      Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule κ k)
          (MvPolynomial.stanleyReisnerIdeal k Δ.toSetLowerSet ⊔
            Ideal.span (Set.range fun i : κ ↦ (MvPolynomial.X i : MvPolynomial κ k) ^ 2)) j) :=
  finrank_quotientPiece_eq_artinianStanleyReisner b Δ j

/-- **Kruskal--Katona / Aramova--Herzog--Hibi theorem (`thm-kk`)**: for `1 ≤ n`, a sequence
`h : ℕ → ℕ` with `h 0 = 1` is the Hilbert function `(1, h 1, ..., h n)` of `E / I` for some
homogeneous ideal `I` iff `h 1 ≤ n` and `h (j + 1) ≤ h_j^{(j)}` for all `1 ≤ j < n`. -/
theorem exists_homogeneousIdeal_hilbertFn_iff {n : ℕ} (hn : 1 ≤ n) (b : Module.Basis (Fin n) k V)
    {h : ℕ → ℕ} (hh0 : h 0 = 1) :
    (∃ (I : Ideal (ExteriorAlgebra k V)) (_ : I.IsTwoSided),
        I.IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q V) ∧
        ∀ j ≤ n, idealQuotientHilbertFn k V I j = h j) ↔
      h 1 ≤ n ∧ ∀ j, 1 ≤ j → j < n → h (j + 1) ≤ Nat.kruskalKatonaUpperShadow j (h j) := by
  have hkk := LowerSet.exists_faceCount_eq_iff (n := n) hn (h := h)
  rw [LowerSet.isKruskalKatonaSeq_iff] at hkk
  refine ⟨fun ⟨I, _, hI, hh⟩ ↦ ?_, fun ⟨h1, hstep⟩ ↦ ?_⟩
  · let m₀ : ExteriorMonomialOrder (Fin n) := ExteriorFreeMonomialOrder.pot
    let Δ := stanleyReisnerComplex b (initialIdeal m₀ b I)
    have hJeq := stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b
      (isMonomialIdeal_initialIdeal m₀ b I)
    have hface : ∀ j ≤ n, Δ.faceCount j = h j := fun j hj ↦ by
      rw [← idealQuotientHilbertFn_stanleyReisnerIdeal b Δ j,
        idealQuotientHilbertFn_congr hJeq j, idealQuotientHilbertFn_initialIdeal_eq m₀ b hI j,
        hh j hj]
    have hne : Δ ≠ ⊥ := fun hbot ↦ by
      have h0 := hface 0 (Nat.zero_le n); rw [hbot, LowerSet.faceCount_bot, hh0] at h0
      exact zero_ne_one h0
    exact (hkk.mp ⟨Δ, hne, hface⟩).2
  · obtain ⟨Δ, _, hface⟩ := hkk.mpr ⟨hh0, h1, hstep⟩
    exact ⟨stanleyReisnerIdeal b Δ, inferInstance, isHomogeneous_stanleyReisnerIdeal b Δ,
      fun j hj ↦ (idealQuotientHilbertFn_stanleyReisnerIdeal b Δ j).trans (hface j hj)⟩

end

/-- Footnote check (`thm-kk`): `(1, 3, 3, 0)` is realized by `E_3 / (e_1 ∧ e_2 ∧ e_3)`. -/
theorem footnote_hilbertFn_fin_three_top_monomial (k : Type*) [Field k] :
    let b := stdExteriorBasis k 3
    let I : Ideal (ExteriorAlgebra k (Fin 3 → k)) :=
      Ideal.span {ι k (b 0) * ι k (b 1) * ι k (b 2)}
    ∃ (_ : I.IsTwoSided), I.IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q (Fin 3 → k)) ∧
      idealQuotientHilbertFn k (Fin 3 → k) I 0 = 1 ∧
      idealQuotientHilbertFn k (Fin 3 → k) I 1 = 3 ∧
      idealQuotientHilbertFn k (Fin 3 → k) I 2 = 3 ∧
      idealQuotientHilbertFn k (Fin 3 → k) I 3 = 0 := by
  intro b I
  let Δ : LowerSet (Finset (Fin 3)) :=
    ⟨{σ : Finset (Fin 3) | σ ≠ Finset.univ}, fun _ _ hτσ hσ hτ ↦
      hσ (Finset.eq_univ_iff_forall.mpr fun x ↦ hτσ (hτ ▸ Finset.mem_univ x))⟩
  have hIeq : I = stanleyReisnerIdeal b Δ := by
    rw [stanleyReisnerIdeal_def]
    have hset : {σ : Finset (Fin 3) | σ ∉ Δ} = {Finset.univ} := by
      ext σ; change ¬ (σ ≠ Finset.univ) ↔ σ = Finset.univ; simp
    rw [hset, Set.image_singleton, basis_univ_fin_three_eq_mul b]
  have _ : I.IsTwoSided := hIeq ▸ isTwoSided_stanleyReisnerIdeal b Δ
  have hIhom : I.IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q (Fin 3 → k)) :=
    hIeq ▸ isHomogeneous_stanleyReisnerIdeal b Δ
  have hfc (m : ℕ) : idealQuotientHilbertFn k (Fin 3 → k) I m =
      (((Finset.univ : Finset (Fin 3)).powersetCard m).filter (· ≠ Finset.univ)).card := by
    rw [idealQuotientHilbertFn_congr hIeq m, idealQuotientHilbertFn_stanleyReisnerIdeal b Δ m,
      LowerSet.faceCount_def]
    congr 1; ext σ; rw [LowerSet.mem_facesOfCard, Finset.mem_filter, Finset.mem_powersetCard_univ]
    exact and_comm
  exact ⟨inferInstance, hIhom, by rw [hfc 0]; decide, by rw [hfc 1]; decide,
    by rw [hfc 2]; decide, by rw [hfc 3]; decide⟩

/-- An ideal `I` of `ExteriorAlgebra k V` is **proper** (`def-proper`, `def-ids`) if `I_q = 0`
for all `q ≤ 1`. -/
def IsProperIdeal (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    (I : Ideal (ExteriorAlgebra k V)) : Prop :=
  ∀ q ≤ 1, I.restrictScalars k ⊓ (⋀[k]^q V) = ⊥

section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem isProperIdeal_def (I : Ideal (ExteriorAlgebra k V)) :
    IsProperIdeal k V I = (∀ q ≤ 1, I.restrictScalars k ⊓ (⋀[k]^q V) = ⊥) := by rfl

@[simp, grind =] theorem isProperIdeal_iff {I : Ideal (ExteriorAlgebra k V)} :
    IsProperIdeal k V I ↔ ∀ q ≤ 1, I.restrictScalars k ⊓ (⋀[k]^q V) = ⊥ := by rfl

/-- Algebraic properness equals `H_{E/I}(0) = 1 ∧ H_{E/I}(1) = n` (`def-proper`). -/
theorem isProperIdeal_iff_hilbertFn {κ : Type*} [Fintype κ] (b : Module.Basis κ k V)
    (I : Ideal (ExteriorAlgebra k V)) [I.IsTwoSided] :
    IsProperIdeal k V I ↔
      idealQuotientHilbertFn k V I 0 = 1 ∧ idealQuotientHilbertFn k V I 1 = Fintype.card κ := by
  have _ : Module.Finite k V := Module.Finite.of_basis b
  have h0 := idealQuotientHilbertFn_eq_finrank_exteriorPower_iff I 0
  have h1 := idealQuotientHilbertFn_eq_finrank_exteriorPower_iff I 1
  rw [exteriorPower.finrank_eq, Nat.choose_zero_right] at h0
  rw [exteriorPower.finrank_eq, Nat.choose_one_right, Module.finrank_eq_card_basis b] at h1
  rw [h0, h1, isProperIdeal_iff]
  refine ⟨fun h ↦ ⟨h 0 (Nat.zero_le 1), h 1 le_rfl⟩, fun ⟨ha, hb⟩ q hq ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl <;> assumption

/-- A Stanley--Reisner ideal `I_Δ` is proper iff `Δ` is a strict simplicial complex
(`def-proper`). -/
theorem isProperIdeal_stanleyReisnerIdeal_iff {n : ℕ} (b : Module.Basis (Fin n) k V)
    (Δ : LowerSet (Finset (Fin n))) :
    IsProperIdeal k V (stanleyReisnerIdeal b Δ) ↔ IsSimplicialComplex Δ := by
  rw [isProperIdeal_iff_hilbertFn b, Fintype.card_fin,
    idealQuotientHilbertFn_stanleyReisnerIdeal b Δ 0,
    idealQuotientHilbertFn_stanleyReisnerIdeal b Δ 1]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hΔ ↦ ⟨hΔ.faceCount_zero, hΔ.faceCount_one⟩⟩
  have hne : Δ ≠ ⊥ := fun hbot ↦ by rw [hbot, LowerSet.faceCount_bot] at h0; exact zero_ne_one h0
  have hfaces : Δ.facesOfCard 1 = (Finset.univ : Finset (Fin n)).powersetCard 1 := by
    refine Finset.eq_of_subset_of_card_le (fun σ hσ ↦ Finset.mem_powersetCard_univ.mpr
      (LowerSet.mem_facesOfCard.mp hσ).2) ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right,
      ← LowerSet.faceCount_def, h1]
  refine ⟨LowerSet.empty_mem_finset_iff_ne_bot.mpr hne, fun i ↦ ?_⟩
  have hm : ({i} : Finset (Fin n)) ∈ Δ.facesOfCard 1 := by
    rw [hfaces, Finset.mem_powersetCard_univ]; exact Finset.card_singleton i
  exact (LowerSet.mem_facesOfCard.mp hm).1

/-- The set of Hilbert-function vectors of proper homogeneous ideals equals `properFVecSet n`
($S_n$) (`def-proper`). -/
theorem properHilbertFnSet_eq_properFVecSet {n : ℕ} (b : Module.Basis (Fin n) k V) :
    {v : EuclideanSpace ℝ (Fin (n + 1)) |
        ∃ (I : Ideal (ExteriorAlgebra k V)) (_ : I.IsTwoSided),
          I.IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q V) ∧ IsProperIdeal k V I ∧
          v = WithLp.toLp 2 (fun j : Fin (n + 1) ↦ (idealQuotientHilbertFn k V I j.val : ℝ))} =
      properFVecSet n := by
  ext v; rw [mem_properFVecSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨I, _, hI, hprop, rfl⟩
    let m₀ : ExteriorMonomialOrder (Fin n) := ExteriorFreeMonomialOrder.pot
    let Δ := stanleyReisnerComplex b (initialIdeal m₀ b I)
    have hJeq := stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b
      (isMonomialIdeal_initialIdeal m₀ b I)
    have hface (j : ℕ) : Δ.faceCount j = idealQuotientHilbertFn k V I j := by
      rw [← idealQuotientHilbertFn_stanleyReisnerIdeal b Δ j,
        idealQuotientHilbertFn_congr hJeq j, idealQuotientHilbertFn_initialIdeal_eq m₀ b hI j]
    have hΔ : IsSimplicialComplex Δ := by
      rw [← isProperIdeal_stanleyReisnerIdeal_iff b Δ, isProperIdeal_iff_hilbertFn b,
        idealQuotientHilbertFn_stanleyReisnerIdeal b Δ 0,
        idealQuotientHilbertFn_stanleyReisnerIdeal b Δ 1, hface 0, hface 1]
      exact (isProperIdeal_iff_hilbertFn b I).mp hprop
    exact ⟨Δ, hΔ, by ext j; simp [fVec_apply, hface j.val]⟩
  · rintro ⟨Δ, hΔ, rfl⟩
    exact ⟨stanleyReisnerIdeal b Δ, inferInstance, isHomogeneous_stanleyReisnerIdeal b Δ,
      (isProperIdeal_stanleyReisnerIdeal_iff b Δ).mpr hΔ,
      by ext j; simp [fVec_apply, idealQuotientHilbertFn_stanleyReisnerIdeal]⟩

end

end RankOne

/-! ### 3. Higher Rank: Four Nested Classes of Submodule -/

section SubmoduleHierarchy

/-- A **proper `ids`-submodule** (`def-ids`) is an ideal direct sum whose slot ideals are all
proper (`I_q = 0` for `q ≤ 1`). -/
def IsProperIdsSubmodule (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    {ι : Type*} [DecidableEq ι]
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) : Prop :=
  IsIdealDirectSum M ∧ ∀ i : ι, IsProperIdeal k V (slotIdeal M i)

section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Every slot ideal `slotIdeal M i` of a `ℤ`-homogeneous submodule `M` is `ℕ`-homogeneous. -/
theorem isHomogeneous_slotIdeal_of_isHomogeneous {ι : Type*} [Finite ι] [DecidableEq ι]
    (d : ι → ℤ) {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (i : ι) :
    (slotIdeal M i).IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q V) := by
  rw [isHomogeneous_iff_integerGrading]; intro p a ha; rw [mem_slotIdeal_iff] at ha ⊢
  have hdec := hM (d i + p) ha
  have heq : (DirectSum.decompose (freeGrading k V d).piece
      (Pi.single i a) (d i + p) : ι → ExteriorAlgebra k V) =
      Pi.single i (DirectSum.decompose (TauCeti.ExteriorAlgebra.integerGrading k V) a p :
        ExteriorAlgebra k V) := by
    ext j; rw [coe_decompose_freeGrading_apply]
    by_cases hji : j = i
    · subst hji; rw [Pi.single_eq_same, Pi.single_eq_same, add_sub_cancel_left]
    · simp [Pi.single_eq_of_ne hji]
  exact heq ▸ hdec

theorem isProperIdsSubmodule_def {ι : Type*} [DecidableEq ι]
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) :
    IsProperIdsSubmodule k V M =
      (IsIdealDirectSum M ∧ ∀ i : ι, IsProperIdeal k V (slotIdeal M i)) := by rfl

@[simp, grind =] theorem isProperIdsSubmodule_iff {ι : Type*} [DecidableEq ι]
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)} :
    IsProperIdsSubmodule k V M ↔
      IsIdealDirectSum M ∧ ∀ i : ι, IsProperIdeal k V (slotIdeal M i) := by rfl

theorem IsProperIdsSubmodule.isIdealDirectSum {ι : Type*} [DecidableEq ι]
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : IsProperIdsSubmodule k V M) : IsIdealDirectSum M := (isProperIdsSubmodule_iff.mp hM).1

theorem IsProperIdsSubmodule.isProperIdeal {ι : Type*} [DecidableEq ι]
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : IsProperIdsSubmodule k V M) (i : ι) : IsProperIdeal k V (slotIdeal M i) :=
  (isProperIdsSubmodule_iff.mp hM).2 i

/-- An **Amata--Crupi** (or **proper**) **monomial submodule** (`def-monomial-submodule`) is a
monomial submodule whose slot ideals are all proper. -/
def IsProperMonomialSubmodule {κ ι : Type*} [LinearOrder κ] [Finite ι] [DecidableEq ι]
    (b : Module.Basis κ k V)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) : Prop :=
  IsMonomialSubmodule b M ∧ ∀ i : ι, IsProperIdeal k V (slotIdeal M i)

theorem isProperMonomialSubmodule_def {κ ι : Type*} [LinearOrder κ] [Finite ι] [DecidableEq ι]
    (b : Module.Basis κ k V) (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) :
    IsProperMonomialSubmodule b M =
      (IsMonomialSubmodule b M ∧ ∀ i : ι, IsProperIdeal k V (slotIdeal M i)) := by rfl

@[simp, grind =] theorem isProperMonomialSubmodule_iff {κ ι : Type*} [LinearOrder κ] [Finite ι]
    [DecidableEq ι] {b : Module.Basis κ k V}
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)} :
    IsProperMonomialSubmodule b M ↔
      IsMonomialSubmodule b M ∧ ∀ i : ι, IsProperIdeal k V (slotIdeal M i) := by rfl

theorem IsProperMonomialSubmodule.isMonomialSubmodule {κ ι : Type*} [LinearOrder κ] [Finite ι]
    [DecidableEq ι] {b : Module.Basis κ k V}
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : IsProperMonomialSubmodule b M) : IsMonomialSubmodule b M :=
  (isProperMonomialSubmodule_iff.mp hM).1

theorem IsProperMonomialSubmodule.isProperIdsSubmodule {κ ι : Type*} [LinearOrder κ] [Finite ι]
    [DecidableEq ι] {b : Module.Basis κ k V}
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : IsProperMonomialSubmodule b M) : IsProperIdsSubmodule k V M :=
  isProperIdsSubmodule_iff.mpr
    ⟨hM.isMonomialSubmodule.isIdealDirectSum.1, (isProperMonomialSubmodule_iff.mp hM).2⟩

/-- A monomial submodule `M` is proper (Amata--Crupi) iff each `stanleyReisnerComplex b
(slotIdeal M i)` is a strict simplicial complex (`def-monomial-submodule`). -/
theorem isProperMonomialSubmodule_iff_isSimplicialComplex {n : ℕ} {ι : Type*} [Finite ι]
    [DecidableEq ι] (b : Module.Basis (Fin n) k V)
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : IsMonomialSubmodule b M) :
    IsProperMonomialSubmodule b M ↔
      ∀ i : ι, IsSimplicialComplex (stanleyReisnerComplex b (slotIdeal M i)) := by
  rw [isProperMonomialSubmodule_iff, and_iff_right hM]
  refine forall_congr' fun i ↦ ?_
  rw [← isProperIdeal_stanleyReisnerIdeal_iff b,
    stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b (hM.isIdealDirectSum.2 i)]

/-- A direct sum of Stanley--Reisner ideals `directSumSubmodule (fun i ↦ I_{Δ_i})` is an
Amata--Crupi (proper) monomial submodule iff every `Δ_i` is a strict simplicial complex
(`def-monomial-submodule`). -/
theorem isProperMonomialSubmodule_directSumSubmodule_stanleyReisnerIdeal_iff {n : ℕ} {ι : Type*}
    [Finite ι] [DecidableEq ι] (b : Module.Basis (Fin n) k V)
    (Δ : ι → LowerSet (Finset (Fin n))) :
    IsProperMonomialSubmodule b (directSumSubmodule fun i ↦ stanleyReisnerIdeal b (Δ i)) ↔
      ∀ i : ι, IsSimplicialComplex (Δ i) := by
  have hmono : IsMonomialSubmodule b
      (directSumSubmodule fun i ↦ stanleyReisnerIdeal b (Δ i)) := by
    rw [isMonomialSubmodule_iff]; intro x hx i σ hσ
    rw [freeBasis_apply, ← mem_slotIdeal_iff, slotIdeal_directSumSubmodule]
    exact isMonomialIdeal_stanleyReisnerIdeal b (Δ i)
      ((mem_directSumSubmodule_iff _ _).mp hx i) σ hσ
  rw [isProperMonomialSubmodule_iff_isSimplicialComplex b hmono]
  refine forall_congr' fun i ↦ ?_
  rw [slotIdeal_directSumSubmodule, stanleyReisnerComplex_stanleyReisnerIdeal]

/-- **Hierarchy inclusions, Part (1) (`prop-hierarchy` (1))**: every monomial submodule is an
`ids`-module with monomial slot ideals. -/
theorem prop_hierarchy_monomial_imp_ids {κ ι : Type*} [LinearOrder κ] [Finite ι] [DecidableEq ι]
    (b : Module.Basis κ k V) {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : IsMonomialSubmodule b M) :
    IsIdealDirectSum M ∧ ∀ i : ι, IsMonomialIdeal b (slotIdeal M i) := hM.isIdealDirectSum

/-- **Hierarchy inclusions, Part (2) (`prop-hierarchy` (2))**: every `ids`-module with homogeneous
slot ideals is a `ℤ`-homogeneous submodule of `F`. -/
theorem prop_hierarchy_ids_imp_homogeneous {ι : Type*} [Finite ι] [DecidableEq ι] (d : ι → ℤ)
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)} (hM : IsIdealDirectSum M)
    (hI : ∀ i : ι, (slotIdeal M i).IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q V)) :
    DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M := by
  rw [isIdealDirectSum_def] at hM; rw [hM]; exact isHomogeneous_directSumSubmodule d _ hI

/-- For `n ≤ 1`, every `ℕ`-homogeneous ideal of `ExteriorAlgebra k V` is a monomial ideal. -/
theorem isMonomialIdeal_of_isHomogeneous_of_le_one {n : ℕ} (hn : n ≤ 1)
    (b : Module.Basis (Fin n) k V) {I : Ideal (ExteriorAlgebra k V)}
    (hI : I.IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q V)) : IsMonomialIdeal b I := by
  rw [isMonomialIdeal_iff]; intro f hf σ hσ
  let g : ExteriorAlgebra k V := (DirectSum.decompose (fun q : ℕ ↦ ⋀[k]^q V) f σ.card)
  have hgI : g ∈ I := hI σ.card hf
  have hcard_eq : ∀ τ : Finset (Fin n), τ.card = σ.card → τ = σ := fun τ hτ ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact Subsingleton.elim τ σ
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using σ.card_le_univ) with h0 | h1
      · rw [Finset.card_eq_zero.mp (hτ.trans h0), Finset.card_eq_zero.mp h0]
      · rw [Finset.eq_univ_of_card τ (by simpa using hτ.trans h1),
          Finset.eq_univ_of_card σ (by simpa using h1)]
  have hg_eq : g = (b.ExteriorAlgebra.repr f σ) • b.ExteriorAlgebra σ := by
    apply b.ExteriorAlgebra.repr.injective; ext τ
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      repr_decompose_exteriorPower_eq b f σ.card τ]
    split_ifs with h1 h2 h2
    · simp [h2]
    · exact (h2 (hcard_eq τ h1).symm).elim
    · exact (h1 (congrArg Finset.card h2.symm)).elim
    · simp
  have hsmul : (b.ExteriorAlgebra.repr f σ)⁻¹ • g ∈ I := by
    rw [Algebra.smul_def]; exact I.mul_mem_left _ hgI
  rwa [hg_eq, inv_smul_smul₀ (Finsupp.mem_support_iff.mp hσ)] at hsmul

/-- Classification for `n = 1` (`prop-hierarchy-strict` (1)): every homogeneous ideal of `E_1` is
`⊥`, `(e_1)`, or `⊤`. -/
theorem homogeneousIdeal_fin_one_cases (b : Module.Basis (Fin 1) k V)
    {I : Ideal (ExteriorAlgebra k V)} (hI : I.IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q V)) :
    I = ⊥ ∨ I = Ideal.span {ι k (b 0)} ∨ I = ⊤ := by
  let Δ := stanleyReisnerComplex b I
  have hEq := stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b
    (isMonomialIdeal_of_isHomogeneous_of_le_one le_rfl b hI)
  have hfin1 : ∀ σ : Finset (Fin 1), σ = ∅ ∨ σ = {0} := fun σ ↦
    σ.eq_empty_or_nonempty.imp id fun ⟨y, hy⟩ ↦ by
      ext x; fin_cases x; fin_cases y; simpa using hy
  by_cases h0 : (∅ : Finset (Fin 1)) ∈ Δ
  · by_cases h1 : ({0} : Finset (Fin 1)) ∈ Δ
    · left; rw [← hEq, ← stanleyReisnerIdeal_top b]; congr 1
      ext σ; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩; rcases hfin1 σ with rfl | rfl <;> assumption
    · right; left; rw [← hEq, stanleyReisnerIdeal_def]
      have hset : {σ : Finset (Fin 1) | σ ∉ Δ} = {{0}} := by
        ext σ; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        rcases hfin1 σ with rfl | rfl
        · exact ⟨fun h ↦ (h h0).elim, fun h ↦ by simp at h⟩
        · exact ⟨fun _ ↦ rfl, fun _ ↦ h1⟩
      rw [hset, Set.image_singleton, TauCeti.ExteriorAlgebra.basis_singleton b 0]
  · right; right; rw [← hEq, ← stanleyReisnerIdeal_bot b]; congr 1
    ext σ; exact ⟨fun hσ ↦ (h0 (Δ.lower (Finset.empty_subset σ) hσ)).elim,
      fun h ↦ (LowerSet.notMem_bot h).elim⟩

private lemma not_isMonomialIdeal_span_add_basis {n : ℕ} (hn : 2 ≤ n)
    (b : Module.Basis (Fin n) k V) :
    ¬ IsMonomialIdeal b (Ideal.span (Set.singleton
        (ι k (b ⟨0, by omega⟩) + ι k (b ⟨1, by omega⟩)))) := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by
    have hv := congrArg Fin.val h; change 0 = 1 at hv; exact Nat.zero_ne_one hv
  have hs01 : ({i0} : Finset (Fin n)) ≠ {i1} := fun h ↦ h01 (Finset.singleton_injective h)
  let I : Ideal (ExteriorAlgebra k V) := Ideal.span {ι k (b i0) + ι k (b i1)}
  intro hmono
  have hsupp : ({i0} : Finset (Fin n)) ∈
      (b.ExteriorAlgebra.repr (ι k (b i0) + ι k (b i1))).support := by
    rw [← TauCeti.ExteriorAlgebra.basis_singleton b i0,
      ← TauCeti.ExteriorAlgebra.basis_singleton b i1, map_add, Module.Basis.repr_self,
      Module.Basis.repr_self, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hs01, add_zero]
    exact one_ne_zero
  have hb0 : ι k (b i0) ∈ I := by
    rw [← TauCeti.ExteriorAlgebra.basis_singleton b i0]
    exact hmono (Ideal.subset_span (Set.mem_singleton _)) {i0} hsupp
  let f : V →ₗ[k] k := b.coord i0 - b.coord i1
  let φ : ExteriorAlgebra k V →ₐ[k] ExteriorAlgebra k k := ExteriorAlgebra.map f
  have hker : I ≤ RingHom.ker φ.toRingHom := by
    rw [Ideal.span_le]; rintro _ rfl; change φ (ι k (b i0) + ι k (b i1)) = 0
    simp [φ, f, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne h01,
      Finsupp.single_eq_of_ne h01.symm]
  have hzero : φ (ι k (b i0)) = 0 := hker hb0
  rw [show φ (ι k (b i0)) = Superalgebra.dualGrassmannGen k by
    simp [φ, f, Superalgebra.dualGrassmannGen_def, b.coord_apply, b.repr_self,
      Finsupp.single_eq_of_ne h01.symm]] at hzero
  exact Superalgebra.dualGrassmannGen_ne_zero k hzero

/-- **Strictness of monomial ⊂ ids (`prop-hierarchy-strict` (1))**: for `1 ≤ r`, there exists a
homogeneous `ids`-module that is not a monomial submodule iff `2 ≤ n`. -/
theorem exists_homogeneous_ids_not_monomial_iff {n r : ℕ} (hr : 1 ≤ r)
    (b : Module.Basis (Fin n) k V) (d : Fin r → ℤ) :
    (∃ M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V),
        DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M ∧
        IsIdealDirectSum M ∧ ¬ IsMonomialSubmodule b M) ↔ 2 ≤ n := by
  refine ⟨fun ⟨M, hMhom, hMids, hnotmono⟩ ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hlt; push Not at hlt; apply hnotmono
    rw [isMonomialSubmodule_iff]; intro x hx i σ hσ
    have hslot_mono := isMonomialIdeal_of_isHomogeneous_of_le_one (by omega) b
      (isHomogeneous_slotIdeal_of_isHomogeneous d hMhom i)
    rw [isIdealDirectSum_def] at hMids
    have hmem := hslot_mono ((mem_directSumSubmodule_iff _ _).mp (hMids ▸ hx) i) σ hσ
    rw [mem_slotIdeal_iff] at hmem; rwa [freeBasis_apply]
  · let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩; let r0 : Fin r := ⟨0, hr⟩
    let I₀ : Ideal (ExteriorAlgebra k V) := Ideal.span {ι k (b i0) + ι k (b i1)}
    let I : Fin r → Ideal (ExteriorAlgebra k V) := fun i ↦ if i = r0 then I₀ else ⊥
    have hI0_hom : I₀.IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q V) := by
      refine Ideal.homogeneous_span _ _ fun _ hx ↦ ⟨1, ?_⟩
      rw [Set.mem_singleton_iff.mp hx]
      change ι k (b i0) + ι k (b i1) ∈ LinearMap.range (ι k) ^ 1; rw [pow_one]
      exact Submodule.add_mem _ (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
    have hI_hom : ∀ i : Fin r, (I i).IsHomogeneous (fun q : ℕ ↦ ⋀[k]^q V) := fun i ↦ by
      dsimp only [I]; split_ifs
      · exact hI0_hom
      · exact (isMonomialIdeal_bot b).isHomogeneous
    refine ⟨directSumSubmodule I, isHomogeneous_directSumSubmodule d I hI_hom,
      (isIdealDirectSum_iff_exists_directSumSubmodule _).mpr ⟨I, rfl⟩, fun hmono ↦ ?_⟩
    have hslot := hmono.isIdealDirectSum.2 r0
    rw [slotIdeal_directSumSubmodule] at hslot; simp only [I, ite_true] at hslot
    exact not_isMonomialIdeal_span_add_basis hn b hslot

/-- **Strictness of ids ⊂ graded (`prop-hierarchy-strict` (2))**: there exists a `ℤ`-homogeneous
submodule of `F` that is not an `ids`-module iff `|d i - d j| ≤ n` for some `i ≠ j`. -/
theorem exists_homogeneous_not_ids_iff {n r : ℕ} (b : Module.Basis (Fin n) k V) (d : Fin r → ℤ) :
    (∃ M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V),
        DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M ∧ ¬ IsIdealDirectSum M) ↔
      ∃ i j : Fin r, i ≠ j ∧ |d i - d j| ≤ (n : ℤ) := by
  classical
  have _ : Module.Finite k V := Module.Finite.of_basis b
  have hfinrank : Module.finrank k V = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  refine ⟨fun ⟨M, hMhom, hnotids⟩ ↦ ?_, fun ⟨i, j, hij, hgap⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno; apply hnotids
    rw [isIdealDirectSum_iff_forall_single_mem]; intro x hx p
    rw [← DirectSum.sum_support_decompose (freeGrading k V d).piece x]
    have hsingle_sum : Pi.single (M := fun _ : Fin r ↦ ExteriorAlgebra k V) p
        ((∑ deg ∈ (DirectSum.decompose (freeGrading k V d).piece x).support,
          (DirectSum.decompose (freeGrading k V d).piece x deg :
            Fin r → ExteriorAlgebra k V)) p) =
        ∑ deg ∈ (DirectSum.decompose (freeGrading k V d).piece x).support,
          Pi.single (M := fun _ : Fin r ↦ ExteriorAlgebra k V) p
            ((DirectSum.decompose (freeGrading k V d).piece x deg :
              Fin r → ExteriorAlgebra k V) p) := by
      ext q; simp only [Finset.sum_apply, Pi.single_apply]; by_cases hqp : q = p <;> simp [hqp]
    rw [hsingle_sum]; refine Submodule.sum_mem M fun deg _ ↦ ?_
    let y : Fin r → ExteriorAlgebra k V := DirectSum.decompose (freeGrading k V d).piece x deg
    have hyM : y ∈ M := hMhom deg hx
    have hyG := (DirectSum.decompose (freeGrading k V d).piece x deg).2
    by_cases hyp : y p = 0
    · change Pi.single (M := fun _ : Fin r ↦ ExteriorAlgebra k V) p (y p) ∈ M
      rw [hyp, Pi.single_zero]; exact M.zero_mem
    · have hrange (q : Fin r) (hyq : y q ≠ 0) : d q ≤ deg ∧ deg ≤ d q + (n : ℤ) := by
        have hmem := (mem_freeGrading_piece_iff d deg y).mp hyG q
        have hnn : 0 ≤ deg - d q := by
          by_contra hlt; push Not at hlt
          rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hlt] at hmem
          exact hyq ((Submodule.mem_bot _).mp hmem)
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnn
        rw [hm, TauCeti.ExteriorAlgebra.integerGrading_natCast] at hmem
        have hle : m ≤ n := by
          by_contra hgt; push Not at hgt
          rw [exteriorPower_eq_bot_of_finrank_lt (hfinrank.symm ▸ hgt)] at hmem
          exact hyq ((Submodule.mem_bot _).mp hmem)
        omega
      have hp_rng := hrange p hyp
      have hsingle_eq : Pi.single (M := fun _ : Fin r ↦ ExteriorAlgebra k V) p (y p) = y := by
        ext q; by_cases hqp : q = p
        · subst hqp; simp
        · rw [Pi.single_eq_of_ne hqp]; by_contra hyq
          have hq_rng := hrange q (Ne.symm hyq); have hbig := hno q p hqp
          rcases lt_abs.mp hbig with h | h <;> omega
      rwa [hsingle_eq]
  · wlog hle : d i ≤ d j generalizing i j
    · exact this j i hij.symm (by rwa [abs_sub_comm]) (le_of_not_ge hle)
    let δ : ℕ := (d j - d i).toNat
    have hδ_le : δ ≤ n := by have := abs_le.mp hgap; omega
    have hδ_eq : (δ : ℤ) = d j - d i := Int.toNat_of_nonneg (by omega)
    obtain ⟨σ, _, hσcard⟩ :=
      Finset.exists_subset_card_eq (show δ ≤ (Finset.univ : Finset (Fin n)).card by simpa)
    let v : Fin r → ExteriorAlgebra k V :=
      Pi.single i (b.ExteriorAlgebra σ) + Pi.single j (1 : ExteriorAlgebra k V)
    let M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V) :=
      Submodule.span (ExteriorAlgebra k V) {v}
    have hv_hom : v ∈ (freeGrading k V d).piece (d j) := by
      rw [mem_freeGrading_piece_iff]; intro p; simp only [v, Pi.add_apply]
      by_cases hpi : p = i
      · subst hpi; rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero, ← hδ_eq,
          TauCeti.ExteriorAlgebra.integerGrading_natCast, ← hσcard]
        exact basis_mem_exteriorPower_aux b σ
      · by_cases hpj : p = j
        · subst hpj; rw [Pi.single_eq_of_ne hij.symm, Pi.single_eq_same, zero_add, sub_self]
          exact SetLike.one_mem_graded _
        · rw [Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hpj, add_zero]; exact Submodule.zero_mem _
    refine ⟨M, isHomogeneous_span_freeGrading d {v} fun _ hx ↦
      (Set.mem_singleton_iff.mp hx) ▸ ⟨d j, hv_hom⟩, fun hids ↦ ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      ((isIdealDirectSum_iff_forall_single_mem M).mp hids
        (Submodule.subset_span (Set.mem_singleton v)) j)
    have haj : a = 1 := by simpa [v, Pi.single_eq_of_ne hij.symm] using congrFun ha j
    have hai : b.ExteriorAlgebra σ = 0 := by
      simpa [v, haj, Pi.single_eq_of_ne hij] using congrFun ha i
    exact b.ExteriorAlgebra.ne_zero σ hai

private lemma repr_mul_ι_eq_zero_iff {κ : Type*} [LinearOrder κ] (b : Module.Basis κ k V)
    (a : ExteriorAlgebra k V) (i : κ) (σ : Finset κ) :
    b.ExteriorAlgebra.repr (a * ι k (b i)) σ = 0 ↔
      i ∉ σ ∨ b.ExteriorAlgebra.repr a (σ.erase i) = 0 := by
  have hzero (τ : Finset κ) (hne : ¬ (i ∈ σ ∧ τ = σ.erase i)) :
      b.ExteriorAlgebra.repr (b.ExteriorAlgebra τ * b.ExteriorAlgebra {i}) σ = 0 := by
    by_cases hdisj : Disjoint τ {i}
    · obtain ⟨u, hu⟩ := exists_unit_basis_mul_of_disjoint b hdisj
      rw [hu, repr_zsmul_unit, Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right_iff.mpr fun (hu' : τ ∪ {i} = σ) ↦ (hne ⟨hu' ▸ Finset.mem_union_right τ
          (Finset.mem_singleton_self i), by
            rw [← hu', Finset.erase_union_distrib, Finset.erase_singleton, Finset.union_empty,
              Finset.erase_eq_of_notMem (Finset.disjoint_singleton_right.mp hdisj)]⟩).elim,
        smul_zero]
    · rw [basis_mul_of_not_disjoint b ⟨τ, rfl⟩ ⟨{i}, rfl⟩ hdisj, map_zero, Finsupp.zero_apply]
  rw [← TauCeti.ExteriorAlgebra.basis_singleton b i]
  conv_lhs => rw [← basis_repr_sum_eq b a]
  rw [Finset.sum_mul, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
  by_cases hi : i ∈ σ
  · simp only [hi, not_true_eq_false, false_or]
    obtain ⟨u, hu⟩ := exists_unit_basis_mul_of_disjoint b
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase i σ))
    have hself : b.ExteriorAlgebra.repr (b.ExteriorAlgebra (σ.erase i) * b.ExteriorAlgebra {i}) σ =
        u • (1 : k) := by
      rw [hu, Finset.union_comm, Finset.singleton_union, Finset.insert_erase hi,
        repr_zsmul_unit, Module.Basis.repr_self, Finsupp.single_eq_same]
    by_cases hsupp : σ.erase i ∈ (b.ExteriorAlgebra.repr a).support
    · rw [Finset.sum_eq_single (σ.erase i) (fun τ _ hne ↦ by
        rw [Finsupp.applyAddHom_apply, smul_mul_assoc, map_smul, Finsupp.smul_apply,
          hzero τ (fun hc ↦ hne hc.2), smul_zero]) (fun hm ↦ (hm hsupp).elim),
        Finsupp.applyAddHom_apply, smul_mul_assoc, map_smul, Finsupp.smul_apply, hself,
        smul_eq_mul, mul_eq_zero]
      exact ⟨fun h ↦ h.resolve_right (zsmul_unit_one_ne_zero u), Or.inl⟩
    · have h0 := Finsupp.notMem_support_iff.mp hsupp
      have hs0 : ∑ τ ∈ (b.ExteriorAlgebra.repr a).support,
          Finsupp.applyAddHom σ (b.ExteriorAlgebra.repr
            (b.ExteriorAlgebra.repr a τ • b.ExteriorAlgebra τ * b.ExteriorAlgebra {i})) = 0 :=
        Finset.sum_eq_zero fun τ hτ ↦ by
          rw [Finsupp.applyAddHom_apply, smul_mul_assoc, map_smul, Finsupp.smul_apply,
            hzero τ (fun hc ↦ hsupp (hc.2 ▸ hτ)), smul_zero]
      rw [hs0, h0]
  · simp only [hi, not_false_eq_true, true_or, iff_true]
    exact Finset.sum_eq_zero fun τ _ ↦ by
      rw [Finsupp.applyAddHom_apply, smul_mul_assoc, map_smul, Finsupp.smul_apply,
        hzero τ (fun hc ↦ hi hc.1), smul_zero]

end

/-- **Coupled non-ids example (`ex-nonids`)**: for `n = 3`, `r = 2`, `d = ![0, 1]`,
`v = (e_1 ∧ e_2) g_1 + e_1 g_2`, and `M = E · v`: `v` has degree `2`, `M` is homogeneous,
`slotIdeal M 0 = ⊥`, `slotIdeal M 1 = (e_1 ∧ e_2)`, `¬ IsIdealDirectSum M`, `H_{F/M} = (1,4,5,2,0)`,
while `H_{F / (0 ⊕ (e_1 e_2) g_2)} = (1,4,6,3,0)`. -/
theorem ex_nonids (k : Type*) [Field k] :
    let b := stdExteriorBasis k 3
    let d : Fin 2 → ℤ := ![0, 1]
    let e1 := ι k (b 0)
    let e2 := ι k (b 1)
    let v : Fin 2 → ExteriorAlgebra k (Fin 3 → k) := ![e1 * e2, e1]
    let M : Submodule (ExteriorAlgebra k (Fin 3 → k)) (Fin 2 → ExteriorAlgebra k (Fin 3 → k)) :=
      Submodule.span (ExteriorAlgebra k (Fin 3 → k)) {v}
    let N := directSumSubmodule (slotIdeal M)
    v ∈ (freeGrading k (Fin 3 → k) d).piece 2 ∧
    ∃ (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k (Fin 3 → k) d).piece M)
      (hN : DirectSum.SetLike.IsHomogeneous (freeGrading k (Fin 3 → k) d).piece N),
      slotIdeal M 0 = ⊥ ∧ slotIdeal M 1 = Ideal.span {e1 * e2} ∧ ¬ IsIdealDirectSum M ∧
      (quotientHilbertFn k (Fin 3 → k) d M hM 0 = 1 ∧
        quotientHilbertFn k (Fin 3 → k) d M hM 1 = 4 ∧
        quotientHilbertFn k (Fin 3 → k) d M hM 2 = 5 ∧
        quotientHilbertFn k (Fin 3 → k) d M hM 3 = 2 ∧
        quotientHilbertFn k (Fin 3 → k) d M hM 4 = 0) ∧
      (quotientHilbertFn k (Fin 3 → k) d N hN 0 = 1 ∧
        quotientHilbertFn k (Fin 3 → k) d N hN 1 = 4 ∧
        quotientHilbertFn k (Fin 3 → k) d N hN 2 = 6 ∧
        quotientHilbertFn k (Fin 3 → k) d N hN 3 = 3 ∧
        quotientHilbertFn k (Fin 3 → k) d N hN 4 = 0) := by
  intro b d e1 e2 v M N
  have he12 : e1 * e2 = b.ExteriorAlgebra {0, 1} :=
    (TauCeti.ExteriorAlgebra.basis_pair b (by decide)).symm
  have he1 : e1 = b.ExteriorAlgebra {0} := (TauCeti.ExteriorAlgebra.basis_singleton b 0).symm
  have hv_hom : v ∈ (freeGrading k (Fin 3 → k) d).piece 2 := by
    rw [mem_freeGrading_piece_iff]; intro i; fin_cases i
    · change e1 * e2 ∈ TauCeti.ExteriorAlgebra.integerGrading k (Fin 3 → k) (2 - 0)
      rw [sub_zero, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
        TauCeti.ExteriorAlgebra.integerGrading_natCast, he12]
      exact basis_mem_exteriorPower_aux b ({0, 1} : Finset (Fin 3))
    · change e1 ∈ TauCeti.ExteriorAlgebra.integerGrading k (Fin 3 → k) (2 - 1)
      rw [show (2 : ℤ) - 1 = ((1 : ℕ) : ℤ) from rfl,
        TauCeti.ExteriorAlgebra.integerGrading_natCast, he1]
      exact basis_mem_exteriorPower_aux b ({0} : Finset (Fin 3))
  have hM : DirectSum.SetLike.IsHomogeneous (freeGrading k (Fin 3 → k) d).piece M :=
    isHomogeneous_span_freeGrading d {v} fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ⟨2, hv_hom⟩
  have h1ne : ∀ x ∈ M, x ≠ 0 → x 1 ≠ 0 := fun x hx hne h1 ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    apply hne; ext p; fin_cases p
    · change a * (e1 * e2) = 0; rw [← mul_assoc, show a * e1 = 0 from h1, zero_mul]
    · exact h1
  have hslot0 : slotIdeal M 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; rw [mem_slotIdeal_iff] at hx
    by_contra hx0
    exact h1ne _ hx (fun h ↦ hx0 (by simpa using congrFun h 0)) (by simp)
  have hslot1 : slotIdeal M 1 = Ideal.span {e1 * e2} := by
    ext x; rw [mem_slotIdeal_iff, he12, ← Set.image_singleton, mem_ideal_span_basis_image]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
      have h0 : a * (e1 * e2) = 0 := by simpa [v] using congrFun ha 0
      have h1 : a * e1 = x := by simpa [v] using congrFun ha 1
      intro σ hσ; refine ⟨{0, 1}, rfl, ?_⟩
      have hne : b.ExteriorAlgebra.repr (a * e1) σ ≠ 0 := by
        rw [h1]; exact Finsupp.mem_support_iff.mp hσ
      have h0in : (0 : Fin 3) ∈ σ := by
        by_contra hnot; exact hne ((repr_mul_ι_eq_zero_iff b a 0 σ).mpr (Or.inl hnot))
      have h1in : (1 : Fin 3) ∈ σ := by
        by_contra hnot
        have hzero : b.ExteriorAlgebra.repr ((a * e1) * e2) (insert 1 σ) = 0 := by
          rw [mul_assoc, h0, map_zero, Finsupp.zero_apply]
        rcases (repr_mul_ι_eq_zero_iff b (a * e1) 1 (insert 1 σ)).mp hzero with h | h
        · exact h (Finset.mem_insert_self 1 σ)
        · rw [Finset.erase_insert hnot] at h; exact hne h
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    · have hx_span : x ∈ Ideal.span ({b.ExteriorAlgebra {0, 1}} : Set _) := by
        rw [← Set.image_singleton, mem_ideal_span_basis_image]; exact hx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_span
      refine Submodule.mem_span_singleton.mpr ⟨-(c * e2), ?_⟩
      have hcomm : e2 * e1 = -(e1 * e2) := ι_mul_comm_neg (b 1) (b 0)
      ext i; fin_cases i
      · change -(c * e2) * (e1 * e2) = 0
        rw [neg_mul, mul_assoc, ← mul_assoc e2 e1 e2, hcomm, neg_mul, mul_assoc,
          ExteriorAlgebra.ι_sq_zero, mul_zero, neg_zero, mul_zero, neg_zero]
      · change -(c * e2) * e1 = x
        rw [neg_mul, mul_assoc, hcomm, mul_neg, neg_neg, he12]; exact hc
  have hnotids : ¬ IsIdealDirectSum M := fun hids ↦ by
    rw [isIdealDirectSum_def] at hids
    have hvM : v ∈ M := Submodule.subset_span (Set.mem_singleton v)
    rw [hids] at hvM
    have hv0 := (mem_directSumSubmodule_iff _ _).mp hvM 0
    rw [hslot0, Submodule.mem_bot] at hv0
    exact b.ExteriorAlgebra.ne_zero ({0, 1} : Finset (Fin 3)) (he12 ▸ hv0)
  have hN := isHomogeneous_directSumSubmodule d (slotIdeal M)
    (isHomogeneous_slotIdeal_of_isHomogeneous d hM)
  let pot := ExteriorFreeMonomialOrder.pot (κ := Fin 3) (ι := Fin 2)
  let ΔM : Fin 2 → LowerSet (Finset (Fin 3)) := ![⊤, LowerSet.Iic ({1, 2} : Finset (Fin 3))]
  have hinM_eq : initialSubmodule pot b M =
      directSumSubmodule (fun i ↦ stanleyReisnerIdeal b (ΔM i)) := by
    have hids_in := (isMonomialSubmodule_initialSubmodule pot b M).isIdealDirectSum
    rw [hids_in.1]; congr 1; ext i a
    rw [(hids_in.2 i).mem_iff, (isMonomialIdeal_stanleyReisnerIdeal b _).mem_iff]
    refine forall₂_congr fun σ _ ↦ ?_
    rw [mem_slotIdeal_iff, ← freeBasis_apply b i σ, basis_mem_stanleyReisnerIdeal_iff]
    fin_cases i
    · change freeBasis b ((0 : Fin 2), σ) ∈ initialSubmodule pot b M ↔
        σ ∉ (⊤ : LowerSet (Finset (Fin 3)))
      exact ⟨fun h ↦ (not_mem_initialSubmodule_pot_slot_zero b h1ne σ h).elim,
        fun h ↦ (h trivial).elim⟩
    · change freeBasis b ((1 : Fin 2), σ) ∈ initialSubmodule pot b M ↔
        σ ∉ LowerSet.Iic ({1, 2} : Finset (Fin 3))
      have hmem_Δ : σ ∉ LowerSet.Iic ({1, 2} : Finset (Fin 3)) ↔ (0 : Fin 3) ∈ σ := by
        change ¬ (σ ⊆ {1, 2}) ↔ (0 : Fin 3) ∈ σ
        refine ⟨fun hnot ↦ ?_, fun h0 hsub ↦ by have := hsub h0; revert this; decide⟩
        by_contra h0; apply hnot; intro u hu; fin_cases u
        · exact (h0 hu).elim
        · simp
        · simp
      rw [hmem_Δ, mem_initialSubmodule_iff, (freeBasis b).mem_span_image]
      refine ⟨fun h ↦ ?_, fun h0 p hp ↦ ?_⟩
      · have hsupp : ((1 : Fin 2), σ) ∈
            ((freeBasis b).repr (freeBasis b ((1 : Fin 2), σ))).support := by
          rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero]
          exact Finset.mem_singleton_self _
        obtain ⟨x, hxM, hxne, hlm⟩ := h hsupp
        obtain ⟨a', rfl⟩ := Submodule.mem_span_singleton.mp hxM
        have hc := repr_leadingMonomial_ne_zero pot b hxne
        rw [hlm, freeBasis_repr_apply] at hc
        change b.ExteriorAlgebra.repr (a' * e1) σ ≠ 0 at hc
        by_contra hnot; exact hc ((repr_mul_ι_eq_zero_iff b a' 0 σ).mpr (Or.inl hnot))
      · rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero, Finset.mem_coe,
          Finset.mem_singleton] at hp; rw [hp]
        obtain ⟨u, hu⟩ := exists_unit_basis_mul_of_disjoint b
          (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase 0 σ))
        have hx1 : (b.ExteriorAlgebra (σ.erase 0) • v) 1 = u • b.ExteriorAlgebra σ := by
          change b.ExteriorAlgebra (σ.erase 0) * e1 = _
          rw [he1, hu, Finset.union_comm, Finset.singleton_union, Finset.insert_erase h0]
        have hxne : b.ExteriorAlgebra (σ.erase 0) • v ≠ 0 := fun hzero ↦
          zsmul_unit_one_ne_zero (k := k) u (by
            have h1 := congrArg (fun z ↦ b.ExteriorAlgebra.repr z σ) (congrFun hzero 1)
            rw [hx1, Pi.zero_apply, map_zero, Finsupp.zero_apply, repr_zsmul_unit,
              Module.Basis.repr_self, Finsupp.single_eq_same] at h1; exact h1)
        exact ⟨b.ExteriorAlgebra (σ.erase 0) • v,
          Submodule.smul_mem M _ (Submodule.subset_span (Set.mem_singleton v)), hxne,
          leadingMonomial_pot_slot_one b hxne hx1⟩
  let ΔN : Fin 2 → LowerSet (Finset (Fin 3)) :=
    ![⊤, ⟨{σ : Finset (Fin 3) | ¬ ({0, 1} ⊆ σ)}, fun _ _ hτσ hσ hsub ↦ hσ (hsub.trans hτσ)⟩]
  have hN_eq : N = directSumSubmodule (fun i ↦ stanleyReisnerIdeal b (ΔN i)) := by
    dsimp only [N]; congr 1; funext i; fin_cases i
    · change slotIdeal M 0 = stanleyReisnerIdeal b ⊤; rw [hslot0, stanleyReisnerIdeal_top]
    · change slotIdeal M 1 = stanleyReisnerIdeal b (ΔN 1)
      rw [hslot1, he12, stanleyReisnerIdeal_def]; ext f
      rw [← Set.image_singleton, mem_ideal_span_basis_image, mem_ideal_span_basis_image]
      refine forall₂_congr fun σ _ ↦ ⟨fun ⟨τ, hτ, hsub⟩ ↦ ⟨{0, 1}, by
          simp only [Set.mem_ofPred_eq, ΔN]; change ¬ ¬ ({0, 1} ⊆ ({0, 1} : Finset (Fin 3))); simp,
          by rwa [Set.mem_singleton_iff.mp hτ] at hsub⟩,
        fun ⟨τ, hτ, hsub⟩ ↦ ⟨{0, 1}, rfl, ?_⟩⟩
      simp only [Set.mem_ofPred_eq, ΔN] at hτ
      have h01 : ({0, 1} : Finset (Fin 3)) ⊆ τ := by
        change ¬ ¬ (({0, 1} : Finset (Fin 3)) ⊆ τ) at hτ; exact not_not.mp hτ
      exact h01.trans hsub
  have hM_hilb (j : ℤ) : quotientHilbertFn k (Fin 3 → k) d M hM j =
      (if 0 ≤ j then (3 : ℕ).choose j.toNat else 0) +
      (if 0 ≤ j - 1 then (ΔM 1).faceCount (j - 1).toNat else 0) := by
    have hhom := isHomogeneous_directSumSubmodule d _
      (fun i ↦ isHomogeneous_stanleyReisnerIdeal b (ΔM i))
    rw [← hilbertFn_initialSubmodule_eq pot b d M hM j,
      quotientHilbertFn_congr d hinM_eq (h₂ := hhom) j,
      quotientHilbertFn_directSumSubmodule_stanleyReisnerIdeal b d ΔM hhom j, Fin.sum_univ_two]
    simp [d, ΔM]
  have hN_hilb (j : ℤ) : quotientHilbertFn k (Fin 3 → k) d N hN j =
      (if 0 ≤ j then (3 : ℕ).choose j.toNat else 0) +
      (if 0 ≤ j - 1 then (ΔN 1).faceCount (j - 1).toNat else 0) := by
    have hhom := isHomogeneous_directSumSubmodule d _
      (fun i ↦ isHomogeneous_stanleyReisnerIdeal b (ΔN i))
    rw [quotientHilbertFn_congr d hN_eq (h₂ := hhom) j,
      quotientHilbertFn_directSumSubmodule_stanleyReisnerIdeal b d ΔN hhom j, Fin.sum_univ_two]
    simp [d, ΔN]
  have hM1 (m : ℕ) : (ΔM 1).faceCount m = (2 : ℕ).choose m := by
    have hs : (ΔM 1).facesOfCard m = ({1, 2} : Finset (Fin 3)).powersetCard m := by
      ext σ; simp [ΔM, Finset.mem_powersetCard]
    rw [LowerSet.faceCount_def, hs, Finset.card_powersetCard]; rfl
  have hN1 (m : ℕ) : (ΔN 1).faceCount m =
      (((Finset.univ : Finset (Fin 3)).powersetCard m).filter (fun σ ↦ ¬ ({0, 1} ⊆ σ))).card := by
    rw [LowerSet.faceCount_def]; congr 1; ext σ
    rw [LowerSet.mem_facesOfCard, Finset.mem_filter, Finset.mem_powersetCard_univ]
    exact and_comm
  refine ⟨hv_hom, hM, hN, hslot0, hslot1, hnotids, by simp [hM_hilb, hM1], ?_⟩
  simp only [hN_hilb, hN1]; refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Properness obstruction under initial submodules (`rem-ac-reduction`)**: for `n = 2`, `r = 2`,
`d = ![0, 0]`, `M = E · (g_1 + g_2)`: `H_{F/M} = (1, 2, 1)`, `in_pot(M) = 0 g_1 ⊕ E g_2`, and
every proper monomial submodule `N` of `F` has `H_{F/N}(1) = 4 ≠ 2`. -/
theorem rem_ac_reduction (k : Type*) [Field k] :
    let b := stdExteriorBasis k 2
    let d : Fin 2 → ℤ := ![0, 0]
    let g : Fin 2 → ExteriorAlgebra k (Fin 2 → k) := ![1, 1]
    let M : Submodule (ExteriorAlgebra k (Fin 2 → k)) (Fin 2 → ExteriorAlgebra k (Fin 2 → k)) :=
      Submodule.span (ExteriorAlgebra k (Fin 2 → k)) {g}
    let pot := ExteriorFreeMonomialOrder.pot (κ := Fin 2) (ι := Fin 2)
    ∃ hM : DirectSum.SetLike.IsHomogeneous (freeGrading k (Fin 2 → k) d).piece M,
      (quotientHilbertFn k (Fin 2 → k) d M hM 0 = 1 ∧
        quotientHilbertFn k (Fin 2 → k) d M hM 1 = 2 ∧
        quotientHilbertFn k (Fin 2 → k) d M hM 2 = 1) ∧
      slotIdeal (initialSubmodule pot b M) 0 = ⊥ ∧
      slotIdeal (initialSubmodule pot b M) 1 = ⊤ ∧
      ∀ (N : Submodule (ExteriorAlgebra k (Fin 2 → k)) (Fin 2 → ExteriorAlgebra k (Fin 2 → k)))
        (hN : IsProperMonomialSubmodule b N),
        quotientHilbertFn k (Fin 2 → k) d N (hN.isMonomialSubmodule.isHomogeneous d) 1 = 4 := by
  intro b d g M pot
  have hg_hom : g ∈ (freeGrading k (Fin 2 → k) d).piece 0 := by
    rw [mem_freeGrading_piece_iff]; intro i; fin_cases i <;> simp [g, d, SetLike.one_mem_graded]
  have hM : DirectSum.SetLike.IsHomogeneous (freeGrading k (Fin 2 → k) d).piece M :=
    isHomogeneous_span_freeGrading d {g} fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ⟨0, hg_hom⟩
  have h1ne : ∀ x ∈ M, x ≠ 0 → x 1 ≠ 0 := fun x hx hne h1 ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    apply hne; ext p; fin_cases p <;> exact h1
  let Δ0 : Fin 2 → LowerSet (Finset (Fin 2)) := ![⊤, ⊥]
  have hinM_eq : initialSubmodule pot b M =
      directSumSubmodule (fun i ↦ stanleyReisnerIdeal b (Δ0 i)) := by
    have hids_in := (isMonomialSubmodule_initialSubmodule pot b M).isIdealDirectSum
    rw [hids_in.1]; congr 1; ext i a
    rw [(hids_in.2 i).mem_iff, (isMonomialIdeal_stanleyReisnerIdeal b _).mem_iff]
    refine forall₂_congr fun σ _ ↦ ?_
    rw [mem_slotIdeal_iff, ← freeBasis_apply b i σ, basis_mem_stanleyReisnerIdeal_iff]
    fin_cases i
    · change freeBasis b ((0 : Fin 2), σ) ∈ initialSubmodule pot b M ↔
        σ ∉ (⊤ : LowerSet (Finset (Fin 2)))
      exact ⟨fun h ↦ (not_mem_initialSubmodule_pot_slot_zero b h1ne σ h).elim,
        fun h ↦ (h trivial).elim⟩
    · change freeBasis b ((1 : Fin 2), σ) ∈ initialSubmodule pot b M ↔
        σ ∉ (⊥ : LowerSet (Finset (Fin 2)))
      simp only [LowerSet.notMem_bot, not_false_eq_true, iff_true]
      rw [mem_initialSubmodule_iff, (freeBasis b).mem_span_image]; intro p hp
      rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero, Finset.mem_coe,
        Finset.mem_singleton] at hp; rw [hp]
      have hx1 : (b.ExteriorAlgebra σ • g) 1 = (1 : ℤˣ) • b.ExteriorAlgebra σ := by
        change b.ExteriorAlgebra σ * 1 = _; simp
      have hxne : b.ExteriorAlgebra σ • g ≠ 0 := fun h0 ↦ b.ExteriorAlgebra.ne_zero σ (by
        simpa [g] using congrFun h0 1)
      exact ⟨b.ExteriorAlgebra σ • g,
        Submodule.smul_mem M _ (Submodule.subset_span (Set.mem_singleton g)), hxne,
        leadingMonomial_pot_slot_one b hxne hx1⟩
  have hslot0 : slotIdeal (initialSubmodule pot b M) 0 = ⊥ := by
    rw [hinM_eq, slotIdeal_directSumSubmodule]; exact stanleyReisnerIdeal_top b
  have hslot1 : slotIdeal (initialSubmodule pot b M) 1 = ⊤ := by
    rw [hinM_eq, slotIdeal_directSumSubmodule]; exact stanleyReisnerIdeal_bot b
  have hM_hilb (m : ℕ) : quotientHilbertFn k (Fin 2 → k) d M hM m = (2 : ℕ).choose m := by
    have hhom := isHomogeneous_directSumSubmodule d _
      (fun i ↦ isHomogeneous_stanleyReisnerIdeal b (Δ0 i))
    rw [← hilbertFn_initialSubmodule_eq pot b d M hM m,
      quotientHilbertFn_congr d hinM_eq (h₂ := hhom) m,
      quotientHilbertFn_directSumSubmodule_stanleyReisnerIdeal b d Δ0 hhom m, Fin.sum_univ_two]
    simp [d, Δ0]
  refine ⟨hM, ⟨by simpa using hM_hilb 0, by simpa using hM_hilb 1, by simpa using hM_hilb 2⟩,
    hslot0, hslot1, fun N hN ↦ ?_⟩
  let Δ : Fin 2 → LowerSet (Finset (Fin 2)) := fun i ↦ stanleyReisnerComplex b (slotIdeal N i)
  have hN_eq : N = directSumSubmodule (fun i : Fin 2 ↦ stanleyReisnerIdeal b (Δ i)) := by
    have hids := hN.isMonomialSubmodule.isIdealDirectSum
    rw [isIdealDirectSum_def] at hids; conv_lhs => rw [hids.1]
    congr 1; funext i; exact (stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b (hids.2 i)).symm
  have hΔ_sc : ∀ i : Fin 2, IsSimplicialComplex (Δ i) :=
    (isProperMonomialSubmodule_iff_isSimplicialComplex b hN.isMonomialSubmodule).mp hN
  have hhom := isHomogeneous_directSumSubmodule d _
    (fun i ↦ isHomogeneous_stanleyReisnerIdeal b (Δ i))
  rw [quotientHilbertFn_congr d hN_eq (h₂ := hhom) 1,
    quotientHilbertFn_directSumSubmodule_stanleyReisnerIdeal b d Δ hhom 1, Fin.sum_univ_two]
  simp [d, (hΔ_sc 0).faceCount_one, (hΔ_sc 1).faceCount_one]

section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **Initial submodule of an `ids`-module, Part (1) (`prop-in-ids` (1))**: for any `ids`-module
`M = directSumSubmodule I` and any monomial order `m`, `initialSubmodule m b M` splits
componentwise as `directSumSubmodule (fun i ↦ initialIdeal (m.restrict i) b (I i))`. -/
theorem prop_in_ids_split {κ ι : Type*} [LinearOrder κ] [Finite ι]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V)
    (I : ι → Ideal (ExteriorAlgebra k V)) :
    initialSubmodule m b (directSumSubmodule I) =
      directSumSubmodule (fun i ↦ initialIdeal (m.restrict i) b (I i)) := by
  let _ := Fintype.ofFinite ι; exact initialSubmodule_directSumSubmodule m b I

theorem prop_in_ids_split_of_isIdealDirectSum {κ ι : Type*} [LinearOrder κ] [Finite ι]
    [DecidableEq ι] (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V)
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)} (hM : IsIdealDirectSum M) :
    initialSubmodule m b M =
      directSumSubmodule (fun i ↦ initialIdeal (m.restrict i) b (slotIdeal M i)) := by
  let _ := Fintype.ofFinite ι
  exact initialSubmodule_eq_directSumSubmodule_of_isIdealDirectSum m b hM

/-- **Initial submodule of an `ids`-module, Part (2) (`prop-in-ids` (2))**: for any homogeneous
`ids`-module `M` and any monomial order `m`, `initialSubmodule m b M` is an Amata--Crupi (proper)
monomial submodule iff `M` is a proper `ids`-module. -/
theorem prop_in_ids_proper_iff {κ ι : Type*} [Finite κ] [LinearOrder κ] [Finite ι] [DecidableEq ι]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hMhom : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M)
    (hMids : IsIdealDirectSum M) :
    IsProperMonomialSubmodule b (initialSubmodule m b M) ↔ IsProperIdsSubmodule k V M := by
  let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite ι
  have hsplit := prop_in_ids_split_of_isIdealDirectSum m b hMids
  rw [isProperMonomialSubmodule_iff, isProperIdsSubmodule_iff,
    and_iff_right (isMonomialSubmodule_initialSubmodule m b M), and_iff_right hMids]
  refine forall_congr' fun i ↦ ?_
  rw [hsplit, slotIdeal_directSumSubmodule]
  have hslot_hom := isHomogeneous_slotIdeal_of_isHomogeneous d hMhom i
  have _ : (slotIdeal M i).IsTwoSided := isTwoSided_of_isHomogeneous hslot_hom
  rw [isProperIdeal_iff_hilbertFn b, isProperIdeal_iff_hilbertFn b,
    idealQuotientHilbertFn_initialIdeal_eq (m.restrict i) b hslot_hom 0,
    idealQuotientHilbertFn_initialIdeal_eq (m.restrict i) b hslot_hom 1]

/-- Consequence of `prop-in-ids`: proper homogeneous `ids`-modules and proper (Amata--Crupi)
monomial submodules realize the exact same set of Hilbert functions. -/
theorem hilbertFn_set_properIds_eq_properMonomial {κ ι : Type*} [Finite κ] [LinearOrder κ]
    [Finite ι] [LinearOrder ι] [WellFoundedLT κ] [WellFoundedLT ι]
    (b : Module.Basis κ k V) (d : ι → ℤ) :
    {h : ℤ → ℕ | ∃ (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
        (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M),
        IsProperIdsSubmodule k V M ∧ ∀ j, quotientHilbertFn k V d M hM j = h j} =
      {h : ℤ → ℕ | ∃ (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
        (hM : IsProperMonomialSubmodule b M),
        ∀ j, quotientHilbertFn k V d M (hM.isMonomialSubmodule.isHomogeneous d) j = h j} := by
  ext h; refine ⟨?_, ?_⟩
  · rintro ⟨M, hM, hprop, hh⟩
    let m : ExteriorFreeMonomialOrder κ ι := ExteriorFreeMonomialOrder.pot
    exact ⟨initialSubmodule m b M, (prop_in_ids_proper_iff m b d hM hprop.isIdealDirectSum).mpr
      hprop, fun j ↦ (hilbertFn_initialSubmodule_eq m b d M hM j).trans (hh j)⟩
  · rintro ⟨M, hM, hh⟩
    exact ⟨M, hM.isMonomialSubmodule.isHomogeneous d, hM.isProperIdsSubmodule, hh⟩

end

end SubmoduleHierarchy

end Papers.arxiv_2609_23605
