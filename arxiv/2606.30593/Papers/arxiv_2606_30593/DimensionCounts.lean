module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omran Ahmadi, Hassan Norouzi, "A Polynomial
   Improvement of Naslund--Sawin Bound for Sunflower-Free Families Using Triangular Tensors",
   arXiv:2606.30593, https://arxiv.org/abs/2606.30593. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.LinearAlgebra
public import PaperLib.Combinatorics.SetFamily.InclusionMatrix
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Combinatorics.SetFamily.JohnsonSpace
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Dimension Counts for Multilinear and Layer-Restricted Monomial Spaces

This module formalizes the dimension counts in Section 5.1 of Ahmadi and Norouzi
(`arXiv:2606.30593`), establishing exact dimension formulas for the bounded-degree square-free
monomial space `U_r` and the layer-restricted monomial space `V_r`:

1. **Square-free monomial space `U_r`**: `monomialCount n r`, `monomialSubspace F n r`, and
   `lemma_monomial_count` showing `Module.finrank F (monomialSubspace F n r) = monomialCount n r`.
2. **Layer-restricted monomials and direct-sum decomposition**: `layerMonomial F n l S`,
   `layerSliceSubspace F n r l`, `layerSubspace F n r`, `layerDim n r`, vanishing off the `l`-th
   layer (`apply_eq_zero_of_mem_layerSliceSubspace`), independence (`iSupIndep_layerSliceSubspace`),
   and `finrank_layerSubspace_eq_sum`.
3. **Slice dimension formulas**: `finrank_layerSliceSubspace_of_lt` (`l < r`, point indicators)
   and `finrank_layerSliceSubspace_of_le` (`r ≤ l ≤ n` in characteristic zero, via
   `sum_layerMonomial_powersetCard` and `Finset.finrank_span_inclusionMatrix_rows`).
4. **Total layer-space dimension**: `lemma_layer_function_spaces` proving
   `Module.finrank F (layerSubspace F n r) = layerDim n r` for `2 * r ≤ n` in characteristic zero,
   together with the concrete check `layerSubspace_finrank_fin_four_rat`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2606_30593

public section

/-! ### 1. Square-Free Monomial Space `U_r` -/

/-- Number of square-free monomials of degree at most `r` in `n` variables:
`N(r) = ∑ i ∈ Finset.range (r + 1), n.choose i`. -/
def monomialCount (n r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), n.choose i

/-- Definitional formula for `monomialCount`. -/
theorem monomialCount_def (n r : ℕ) :
    monomialCount n r = ∑ i ∈ Finset.range (r + 1), n.choose i := by rfl

/-- The `F`-subspace `U_r` of functions `Finset (Fin n) → F` spanned by square-free monomials
`Finset.subsetMonomial F S` with `S.card ≤ r`. -/
noncomputable def monomialSubspace (F : Type*) [Field F] (n r : ℕ) :
    Submodule F (Finset (Fin n) → F) :=
  Finset.multilinearSubmodule F (Fin n) r

/-- Definitional formula for `monomialSubspace`. -/
theorem monomialSubspace_def (F : Type*) [Field F] (n r : ℕ) :
    monomialSubspace F n r = Finset.multilinearSubmodule F (Fin n) r := by rfl

/-- Every subset-inclusion monomial of degree at most `r` lies in `monomialSubspace F n r`. -/
theorem subsetMonomial_mem_monomialSubspace {F : Type*} [Field F] {n r : ℕ}
    {S : Finset (Fin n)} (hS : S.card ≤ r) :
    Finset.subsetMonomial F S ∈ monomialSubspace F n r :=
  Finset.subsetMonomial_mem_multilinearSubmodule hS

/-- Dimension count for the square-free monomial space `U_r` over any field `F`. -/
theorem lemma_monomial_count (F : Type*) [Field F] (n r : ℕ) :
    Module.finrank F (monomialSubspace F n r) = monomialCount n r := by
  rw [monomialSubspace_def, Finset.finrank_multilinearSubmodule, Fintype.card_fin,
    monomialCount_def]

/-! ### 2. Layer-Restricted Monomials and Direct-Sum Decomposition -/

/-- The layer-restricted monomial `g_{l, S}` sending `A ⊆ Fin n` to `Finset.subsetMonomial F S A`
when `A.card = l`, and to `0` otherwise. -/
def layerMonomial (F : Type*) [Semiring F] (n l : ℕ) (S : Finset (Fin n)) :
    Finset (Fin n) → F :=
  fun A ↦ if A.card = l then Finset.subsetMonomial F S A else 0

/-- Definitional formula for `layerMonomial`. -/
theorem layerMonomial_def (F : Type*) [Semiring F] (n l : ℕ) (S : Finset (Fin n)) :
    layerMonomial F n l S =
      fun A ↦ if A.card = l then Finset.subsetMonomial F S A else 0 := by rfl

/-- Pointwise evaluation of `layerMonomial`. -/
@[simp]
theorem layerMonomial_apply {F : Type*} [Semiring F] {n l : ℕ}
    (S A : Finset (Fin n)) :
    layerMonomial F n l S A = if A.card = l then (if S ⊆ A then 1 else 0) else 0 := by
  rw [layerMonomial_def]
  dsimp only
  rw [Finset.subsetMonomial_apply]

/-- The `l`-th layer slice subspace `V_{r, l}` spanned by `layerMonomial F n l S` for
`S.card ≤ r`. -/
noncomputable def layerSliceSubspace (F : Type*) [Field F] (n r l : ℕ) :
    Submodule F (Finset (Fin n) → F) :=
  Submodule.span F {f | ∃ S : Finset (Fin n), S.card ≤ r ∧ f = layerMonomial F n l S}

/-- Definitional formula for `layerSliceSubspace`. -/
theorem layerSliceSubspace_def (F : Type*) [Field F] (n r l : ℕ) :
    layerSliceSubspace F n r l =
      Submodule.span F {f | ∃ S : Finset (Fin n), S.card ≤ r ∧ f = layerMonomial F n l S} := by
  rfl

/-- Every `layerMonomial F n l S` with `S.card ≤ r` belongs to `layerSliceSubspace F n r l`. -/
theorem layerMonomial_mem_layerSliceSubspace {F : Type*} [Field F] {n r l : ℕ}
    {S : Finset (Fin n)} (hS : S.card ≤ r) :
    layerMonomial F n l S ∈ layerSliceSubspace F n r l :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- The total layer-restricted monomial space `V_r` spanned by `layerMonomial F n l S` for
`l ≤ n` and `S.card ≤ r`. -/
noncomputable def layerSubspace (F : Type*) [Field F] (n r : ℕ) :
    Submodule F (Finset (Fin n) → F) :=
  Submodule.span F
    {f | ∃ l ≤ n, ∃ S : Finset (Fin n), S.card ≤ r ∧ f = layerMonomial F n l S}

/-- Definitional formula for `layerSubspace`. -/
theorem layerSubspace_def (F : Type*) [Field F] (n r : ℕ) :
    layerSubspace F n r =
      Submodule.span F
        {f | ∃ l ≤ n, ∃ S : Finset (Fin n), S.card ≤ r ∧ f = layerMonomial F n l S} := by rfl

/-- Every `layerMonomial F n l S` with `l ≤ n` and `S.card ≤ r` belongs to
`layerSubspace F n r`. -/
theorem layerMonomial_mem_layerSubspace {F : Type*} [Field F] {n r l : ℕ}
    (hl : l ≤ n) {S : Finset (Fin n)} (hS : S.card ≤ r) :
    layerMonomial F n l S ∈ layerSubspace F n r :=
  Submodule.subset_span ⟨l, hl, S, hS, rfl⟩

/-- Closed-form dimension `D(r)` of the layer-restricted monomial space `V_r` for `2 * r ≤ n`:
`2 * ∑ i ∈ Finset.range r, n.choose i + (n - 2 * r + 1) * n.choose r`. -/
def layerDim (n r : ℕ) : ℕ :=
  2 * ∑ i ∈ Finset.range r, n.choose i + (n - 2 * r + 1) * n.choose r

/-- Definitional formula for `layerDim`. -/
theorem layerDim_def (n r : ℕ) :
    layerDim n r =
      2 * ∑ i ∈ Finset.range r, n.choose i + (n - 2 * r + 1) * n.choose r := by rfl

/-- Every function in `layerSliceSubspace F n r l` vanishes on sets `A` of cardinality
`A.card ≠ l`. -/
theorem apply_eq_zero_of_mem_layerSliceSubspace {F : Type*} [Field F] {n r l : ℕ}
    {f : Finset (Fin n) → F} (hf : f ∈ layerSliceSubspace F n r l)
    {A : Finset (Fin n)} (hA : A.card ≠ l) :
    f A = 0 := by
  rw [layerSliceSubspace_def] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨S, _, rfl⟩
    simp [hA]
  | zero => rfl
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, ih₁, ih₂, add_zero]
  | smul c g _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, ih, mul_zero]

/-- `layerSubspace F n r` is the supremum of the layer slice subspaces `layerSliceSubspace F n r l`
for `l : Fin (n + 1)`. -/
theorem layerSubspace_eq_iSup (F : Type*) [Field F] (n r : ℕ) :
    layerSubspace F n r = ⨆ l : Fin (n + 1), layerSliceSubspace F n r l.1 := by
  refine le_antisymm ?_ ?_
  · rw [layerSubspace_def, Submodule.span_le]
    rintro f ⟨l, hl, S, hS, rfl⟩
    have hl_lt : l < n + 1 := Nat.lt_succ_of_le hl
    exact Submodule.mem_iSup_of_mem ⟨l, hl_lt⟩ (layerMonomial_mem_layerSliceSubspace hS)
  · refine iSup_le fun l ↦ ?_
    rw [layerSliceSubspace_def, Submodule.span_le]
    rintro f ⟨S, hS, rfl⟩
    exact layerMonomial_mem_layerSubspace (Nat.le_of_lt_succ l.isLt) hS

/-- The layer slice subspaces `layerSliceSubspace F n r l.1` for `l : Fin (n + 1)` are
mutually independent. -/
theorem iSupIndep_layerSliceSubspace (F : Type*) [Field F] (n r : ℕ) :
    iSupIndep (fun l : Fin (n + 1) ↦ layerSliceSubspace F n r l.1) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum l hl
  ext A
  by_cases hAl : A.card = l.1
  · have hsumA : ∑ k ∈ s, v k A = 0 := by
      simpa [Finset.sum_apply] using congr_fun hsum A
    rw [Finset.sum_eq_single l] at hsumA
    · exact hsumA
    · intro k hk hkl
      have hk_ne : A.card ≠ k.1 := by
        rw [hAl]
        exact fun h ↦ hkl (Fin.ext h.symm)
      exact apply_eq_zero_of_mem_layerSliceSubspace (hv k hk) hk_ne
    · intro hmem
      exact absurd hl hmem
  · exact apply_eq_zero_of_mem_layerSliceSubspace (hv l hl) hAl

/-- Dimension decomposition of `layerSubspace F n r` into the sum of dimensions of the
layer slice subspaces `layerSliceSubspace F n r l` for `0 ≤ l ≤ n`. -/
theorem finrank_layerSubspace_eq_sum (F : Type*) [Field F] (n r : ℕ) :
    Module.finrank F (layerSubspace F n r) =
      ∑ l ∈ Finset.range (n + 1), Module.finrank F (layerSliceSubspace F n r l) := by
  let V : Fin (n + 1) → Submodule F (Finset (Fin n) → F) :=
    fun l ↦ layerSliceSubspace F n r l.1
  have hsup : layerSubspace F n r = ⨆ l, V l := layerSubspace_eq_iSup F n r
  have hind : iSupIndep V := iSupIndep_layerSliceSubspace F n r
  let φ : (∀ l : Fin (n + 1), V l) →ₗ[F] layerSubspace F n r :=
    { toFun := fun g ↦ ⟨∑ l : Fin (n + 1), (g l).1, Submodule.sum_mem _ fun l _ ↦ by
        rw [hsup]
        exact Submodule.mem_iSup_of_mem l (g l).2⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext <| by
        simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ Subtype.ext <| by
        simp only [Pi.smul_apply, SetLike.val_smul, Finset.smul_sum, RingHom.id_apply] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hsum : ∑ l : Fin (n + 1), (g l).1 = 0 := congrArg Subtype.val hg
    have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero V).mp hind
      Finset.univ (fun l ↦ (g l).1) (fun l _ ↦ (g l).2) hsum
    ext l : 2
    exact hzero l (Finset.mem_univ l)
  have hsurj : Function.Surjective φ := by
    rintro ⟨f, hf⟩
    rw [hsup, Submodule.mem_iSup_iff_exists_finsupp] at hf
    rcases hf with ⟨c, hc, rfl⟩
    refine ⟨fun l ↦ ⟨c l, hc l⟩, Subtype.ext ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    exact (Finsupp.sum_of_support_subset c (Finset.subset_univ _)
      (fun _ x ↦ x) (fun _ _ ↦ rfl)).symm
  have heq : (∀ l : Fin (n + 1), V l) ≃ₗ[F] layerSubspace F n r :=
    LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  rw [← heq.finrank_eq, Module.finrank_pi_fintype, Fin.sum_univ_eq_sum_range
    (fun l ↦ Module.finrank F (layerSliceSubspace F n r l))]

/-! ### 3. Slice Dimension Formulas -/

private lemma layerMonomial_slice_apply {F : Type*} [Semiring F] {n l : ℕ}
    (A : Johnson.Slice (Fin n) l) (B : Finset (Fin n)) :
    layerMonomial F n l A.1 B = if A.1 = B then 1 else 0 := by
  rw [layerMonomial_apply]
  by_cases hAB : A.1 = B
  · subst hAB
    simp [A.2]
  · have hnot : ¬ (B.card = l ∧ A.1 ⊆ B) := fun ⟨hcard, hsub⟩ ↦
      hAB (Finset.eq_of_subset_of_card_le hsub (by rw [A.2, hcard]))
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hnot
    · rfl
    · rfl

/-- When `l < r`, `layerSliceSubspace F n r l` is spanned by the point indicators
`layerMonomial F n l A.1` on `A : Johnson.Slice (Fin n) l`, and has dimension `n.choose l`. -/
theorem finrank_layerSliceSubspace_of_lt (F : Type*) [Field F] {n r l : ℕ} (hlr : l < r) :
    Module.finrank F (layerSliceSubspace F n r l) = n.choose l := by
  have hspan : layerSliceSubspace F n r l =
      Submodule.span F (Set.range fun A : Johnson.Slice (Fin n) l ↦ layerMonomial F n l A.1) := by
    refine le_antisymm ?_ ?_
    · rw [layerSliceSubspace_def, Submodule.span_le]
      rintro f ⟨S, _, rfl⟩
      have hexp : layerMonomial F n l S =
          ∑ A : Johnson.Slice (Fin n) l,
            layerMonomial F n l S A.1 • layerMonomial F n l A.1 := by
        ext B
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, layerMonomial_slice_apply]
        by_cases hBl : B.card = l
        · let B' : Johnson.Slice (Fin n) l := ⟨B, hBl⟩
          rw [Finset.sum_eq_single B']
          · simp [B', hBl]
          · intro A _ hAB
            have hne : A.1 ≠ B := fun h ↦ hAB (Subtype.ext h)
            simp [hne]
          · intro hmem
            exact absurd (Finset.mem_univ B') hmem
        · have hLHS : layerMonomial F n l S B = 0 := by simp [hBl]
          rw [hLHS]
          symm
          exact Finset.sum_eq_zero fun A _ ↦ by
            have hne : A.1 ≠ B := fun h ↦ hBl (h ▸ A.2)
            simp [hne]
      rw [hexp]
      exact Submodule.sum_mem _ fun A _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨A, rfl⟩
      exact layerMonomial_mem_layerSliceSubspace (A.2.le.trans hlr.le)
  have hli : LinearIndependent F
      (fun A : Johnson.Slice (Fin n) l ↦ layerMonomial F n l A.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc B
    have heval : ∑ A : Johnson.Slice (Fin n) l,
        c A * layerMonomial F n l A.1 B.1 = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc B.1
    rw [Finset.sum_eq_single B] at heval
    · simp only [layerMonomial_slice_apply, ↓reduceIte, mul_one] at heval
      exact heval
    · intro A _ hAB
      have hne : A.1 ≠ B.1 := fun h ↦ hAB (Subtype.ext h)
      simp only [layerMonomial_slice_apply, hne, ↓reduceIte, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ B) hmem
  rw [hspan, finrank_span_eq_card hli, Johnson.card_slice, Fintype.card_fin]

/-- Combinatorial identity on the `l`-th layer: for `S.card ≤ r`, summing `layerMonomial F n l R`
over `r`-subsets `R ⊇ S` gives `((l - S.card).choose (r - S.card) : F) • layerMonomial F n l S`.
-/
theorem sum_layerMonomial_powersetCard {F : Type*} [Semiring F] {n r l : ℕ}
    {S : Finset (Fin n)} (hSr : S.card ≤ r) :
    ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard r with S ⊆ R,
        layerMonomial F n l R =
      ((l - S.card).choose (r - S.card) : F) • layerMonomial F n l S := by
  ext A
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, layerMonomial_apply]
  by_cases hAl : A.card = l
  · simp only [hAl, ↓reduceIte]
    by_cases hSA : S ⊆ A
    · simp only [hSA, ↓reduceIte, mul_one]
      have hfilt :
          ((Finset.univ : Finset (Fin n)).powersetCard r |>.filter (S ⊆ ·)).filter (· ⊆ A) =
            (A.powersetCard r).filter (S ⊆ ·) := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        tauto
      have hsum :
          ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard r with S ⊆ R,
              (if R ⊆ A then (1 : F) else 0) =
            (((A.powersetCard r).filter (S ⊆ ·)).card : F) := by
        rw [Finset.sum_boole, hfilt]
      rw [hsum, Johnson.card_powersetCard_filter_subset hSA r,
        ite_eq_left_iff.mpr (fun h ↦ absurd hSr h), hAl]
    · simp only [hSA, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun R hR ↦ by
        have hSR : S ⊆ R := (Finset.mem_filter.mp hR).2
        have hnot : ¬ R ⊆ A := fun hRA ↦ hSA (hSR.trans hRA)
        simp [hnot]
  · simp only [hAl, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ rfl

/-- Over a characteristic-zero field `F`, when `r ≤ l`, `layerSliceSubspace F n r l` is spanned
by the degree-`r` generators `layerMonomial F n l R.1` for `R : Johnson.Slice (Fin n) r`. -/
theorem layerSliceSubspace_eq_span_slice (F : Type*) [Field F] [CharZero F]
    {n r l : ℕ} (hrl : r ≤ l) :
    layerSliceSubspace F n r l =
      Submodule.span F (Set.range fun R : Johnson.Slice (Fin n) r ↦ layerMonomial F n l R.1) := by
  refine le_antisymm ?_ ?_
  · rw [layerSliceSubspace_def, Submodule.span_le]
    rintro f ⟨S, hSr, rfl⟩
    have hpos : 0 < (l - S.card).choose (r - S.card) :=
      Nat.choose_pos (by omega)
    have hne : ((l - S.card).choose (r - S.card) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr hpos.ne'
    have hsum_mem :
        ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard r with S ⊆ R,
            layerMonomial F n l R ∈
          Submodule.span F
            (Set.range fun R : Johnson.Slice (Fin n) r ↦ layerMonomial F n l R.1) := by
      refine Submodule.sum_mem _ fun R hR ↦ Submodule.subset_span ?_
      have hRc : R.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
      exact ⟨⟨R, hRc⟩, rfl⟩
    rw [sum_layerMonomial_powersetCard hSr] at hsum_mem
    simpa [hne] using Submodule.smul_mem _ ((l - S.card).choose (r - S.card) : F)⁻¹ hsum_mem
  · rw [Submodule.span_le]
    rintro _ ⟨R, rfl⟩
    exact layerMonomial_mem_layerSliceSubspace R.2.le

/-- When `r ≤ l ≤ n` over a characteristic-zero field `F`, `layerSliceSubspace F n r l` is
linearly isomorphic to the row space of `Finset.inclusionMatrix (Fin n) F r l`, and hence has
dimension `min (n.choose r) (n.choose l)`. -/
theorem finrank_layerSliceSubspace_of_le (F : Type*) [Field F] [CharZero F]
    {n r l : ℕ} (hrl : r ≤ l) (hln : l ≤ n) :
    Module.finrank F (layerSliceSubspace F n r l) = min (n.choose r) (n.choose l) := by
  let res : (Finset (Fin n) → F) →ₗ[F] (Johnson.Slice (Fin n) l → F) :=
    { toFun := fun f A ↦ f A.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_row : ∀ R : Johnson.Slice (Fin n) r,
      res (layerMonomial F n l R.1) = (Finset.inclusionMatrix (Fin n) F r l).row R := by
    intro R
    ext A
    simp only [res, LinearMap.coe_mk, AddHom.coe_mk, layerMonomial_apply, A.2, ↓reduceIte,
      Matrix.row_apply, Finset.inclusionMatrix_apply]
  have hmap :
      Submodule.map res (layerSliceSubspace F n r l) =
        Submodule.span F (Set.range (Finset.inclusionMatrix (Fin n) F r l).row) := by
    rw [layerSliceSubspace_eq_span_slice F hrl, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext f
    simp only [Set.mem_range, Function.comp_apply, hres_row]
  have hinj : Function.Injective (res.domRestrict (layerSliceSubspace F n r l)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ hfg
    have hfA : ∀ A : Johnson.Slice (Fin n) l, f A.1 = 0 := fun A ↦
      congr_fun hfg A
    ext B : 2
    by_cases hBl : B.card = l
    · exact hfA ⟨B, hBl⟩
    · exact apply_eq_zero_of_mem_layerSliceSubspace hf hBl
  have heq : layerSliceSubspace F n r l ≃ₗ[F]
      LinearMap.range (res.domRestrict (layerSliceSubspace F n r l)) :=
    LinearEquiv.ofInjective (res.domRestrict (layerSliceSubspace F n r l)) hinj
  have hrange : LinearMap.range (res.domRestrict (layerSliceSubspace F n r l)) =
      Submodule.span F (Set.range (Finset.inclusionMatrix (Fin n) F r l).row) := by
    rw [← hmap]
    ext y
    simp [Submodule.mem_map]
  rw [heq.finrank_eq, hrange]
  simpa [Fintype.card_fin] using Finset.finrank_span_inclusionMatrix_rows (α := Fin n) (F := F)
    hrl (by simpa [Fintype.card_fin] using hln)

/-! ### 4. Total Layer-Space Dimension Formula `Lemma Layer-FunctionSpaces` -/

private lemma choose_le_of_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction hab with
  | refl => exact le_rfl
  | @step k hk ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma choose_le_choose_of_middle {n r l : ℕ} (hrl : r ≤ l) (hl : l ≤ n - r) :
    n.choose r ≤ n.choose l := by
  by_cases hhalf : l ≤ n / 2
  · exact choose_le_of_le_half hrl hhalf
  · rw [← Nat.choose_symm (by omega : l ≤ n)]
    exact choose_le_of_le_half (by omega) (by omega)

private lemma choose_le_choose_of_upper {n r l : ℕ} (hrl : n - r + 1 ≤ l) (hln : l ≤ n)
    (h2r : 2 * r ≤ n) :
    n.choose l ≤ n.choose r := by
  rw [← Nat.choose_symm hln]
  exact choose_le_of_le_half (by omega) (by omega)

/-- Exact dimension `D(r)` of the layer-restricted monomial space `V_r` over any field `F` of
characteristic zero, for `2 * r ≤ n`. -/
theorem lemma_layer_function_spaces (F : Type*) [Field F] [CharZero F]
    {n r : ℕ} (h2r : 2 * r ≤ n) :
    Module.finrank F (layerSubspace F n r) = layerDim n r := by
  rw [finrank_layerSubspace_eq_sum, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive (fun l ↦ Module.finrank F (layerSliceSubspace F n r l))
    (Nat.zero_le r) (by omega : r ≤ n + 1)]
  rw [← Finset.sum_Ico_consecutive (fun l ↦ Module.finrank F (layerSliceSubspace F n r l))
    (by omega : r ≤ n - r + 1) (by omega : n - r + 1 ≤ n + 1)]
  have h1 :
      ∑ l ∈ Finset.Ico 0 r, Module.finrank F (layerSliceSubspace F n r l) =
        ∑ i ∈ Finset.range r, n.choose i := by
    rw [Nat.Ico_zero_eq_range]
    exact Finset.sum_congr rfl fun l hl ↦
      finrank_layerSliceSubspace_of_lt F (Finset.mem_range.mp hl)
  have h2 :
      ∑ l ∈ Finset.Ico r (n - r + 1), Module.finrank F (layerSliceSubspace F n r l) =
        (n - 2 * r + 1) * n.choose r := by
    have hcongr :
        ∑ l ∈ Finset.Ico r (n - r + 1), Module.finrank F (layerSliceSubspace F n r l) =
          ∑ _ ∈ Finset.Ico r (n - r + 1), n.choose r := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rcases Finset.mem_Ico.mp hl with ⟨hrl, hlnr⟩
      rw [finrank_layerSliceSubspace_of_le F hrl (by omega)]
      exact min_eq_left (choose_le_choose_of_middle hrl (by omega))
    rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    congr 1
    omega
  have h3 :
      ∑ l ∈ Finset.Ico (n - r + 1) (n + 1), Module.finrank F (layerSliceSubspace F n r l) =
        ∑ i ∈ Finset.range r, n.choose i := by
    have hcongr :
        ∑ l ∈ Finset.Ico (n - r + 1) (n + 1), Module.finrank F (layerSliceSubspace F n r l) =
          ∑ l ∈ Finset.Ico (n - r + 1) (n + 1), n.choose (n - l) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rcases Finset.mem_Ico.mp hl with ⟨hrl, hln⟩
      have hrl' : r ≤ l := by omega
      have hln' : l ≤ n := by omega
      rw [finrank_layerSliceSubspace_of_le F hrl' hln',
        min_eq_right (choose_le_choose_of_upper hrl hln' h2r), Nat.choose_symm hln']
    rw [hcongr]
    refine Finset.sum_bij (fun l _ ↦ n - l) ?_ ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_Ico.mp hl with ⟨hrl, hln⟩
      exact Finset.mem_range.mpr (by omega)
    · intro l₁ hl₁ l₂ hl₂ heq
      rcases Finset.mem_Ico.mp hl₁ with ⟨_, hln₁⟩
      rcases Finset.mem_Ico.mp hl₂ with ⟨_, hln₂⟩
      omega
    · intro i hi
      have hir : i < r := Finset.mem_range.mp hi
      refine ⟨n - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  rw [h1, h2, h3, layerDim_def]
  ring

/-- Concrete non-vacuity check: for `n = 4` and `r = 1` over `ℚ`, `layerSubspace ℚ 4 1` has
dimension `14`. -/
theorem layerSubspace_finrank_fin_four_rat :
    Module.finrank ℚ (layerSubspace ℚ 4 1) = 14 := by
  rw [lemma_layer_function_spaces ℚ (by decide), layerDim_def]
  decide

end

end Papers.arxiv_2606_30593
