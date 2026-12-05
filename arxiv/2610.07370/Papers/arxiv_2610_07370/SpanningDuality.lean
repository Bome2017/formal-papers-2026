module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roee Gross, Yitzchak Grunbaum, Matteo
   Bertuzzo, Eitan Yaakobi, Alberto Ravagnani, "Optimal Codes for the Coverage Depth Problem and
   the Performance of Random Codes", arXiv:2610.07370 (v1), https://arxiv.org/abs/2610.07370.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07370.CodeDefs
public import Papers.arxiv_2610_07370.MatroidLogConcave
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Spanning and Independent Column Subset Counts, Duality, and Simplex Maximality

This module formalizes the dual combinatorial counting arguments for $q$-ary Hamming codes:

* `spanningSubsetCount` ($\alpha(G, s)$): number of $s$-element column subsets of $G$ that span
  the ambient row space $F^\rho$.
* `indepSubsetCount` ($I(G, t)$): number of $t$-element linearly independent column subsets of
  $G$.
* `spanningSubsetCount_eq_indepSubsetCount_of_isParityCheckMatrix`: the duality identity
  $\alpha(G, s) = I(B, n - s)$ linking spanning column subsets of a generator matrix $G$ of
  $\mathcal{C}$ to linearly independent column subsets of any parity-check matrix $B$ of
  $\mathcal{C}$.
* `indepSubsetCount_eq_eval_projTruncBasisPoly`: representation
  $I(B, t) = g_{r,t}(m_B)$ via the basis-generating polynomial of the truncated projective
  geometry matroid `projTruncMatroid`.
* `simplexMatrix` ($S$): canonical simplex matrix over $\mathbb{P}_F(F^r)$, its generator-matrix
  and parity-check properties (`TauCeti.simplexCode`, `TauCeti.projectiveHammingCode`), its
  exact $I(S, t)$ formula, and the upper bound `indepSubsetCount_le_simplexMatrix` showing
  $I(B, t) \le I(S, t)$ for every matrix $B$ with at most $|\mathbb{P}_F(F^r)|$ columns.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07370

open scoped BigOperators LinearAlgebra.Projectivization
open Finset Matrix TauCeti

section SubsetCounts

/-- Number $\alpha(G, s)$ of $s$-element subsets of columns of $G \in F^{\rho \times \iota}$
that span $F^\rho$. -/
def spanningSubsetCount {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (s : ℕ) : ℕ :=
  let _ : DecidablePred (fun S : Finset ι ↦
    S.card = s ∧ Submodule.span F (G.col '' (S : Set ι)) = ⊤) := Classical.decPred _
  Fintype.card {S : Finset ι // S.card = s ∧ Submodule.span F (G.col '' (S : Set ι)) = ⊤}

/-- Definitional unfolding of `spanningSubsetCount`. -/
theorem spanningSubsetCount_def {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (s : ℕ) :
    spanningSubsetCount G s = Nat.card
      {S : Finset ι // S.card = s ∧ Submodule.span F (G.col '' (S : Set ι)) = ⊤} := by
  unfold spanningSubsetCount
  rw [@Nat.card_eq_fintype_card _ (@Subtype.fintype _ _ (Classical.decPred _) _)]

/-- Filtered `Finset` cardinality formula for `spanningSubsetCount`. -/
theorem spanningSubsetCount_eq_card_filter {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (s : ℕ)
    [DecidablePred fun S : Finset ι ↦
      S.card = s ∧ Submodule.span F (G.col '' (S : Set ι)) = ⊤] :
    spanningSubsetCount G s =
      (Finset.univ.filter fun S : Finset ι ↦
        S.card = s ∧ Submodule.span F (G.col '' (S : Set ι)) = ⊤).card := by
  rw [spanningSubsetCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Fewer than `Fintype.card ρ` columns cannot span `ρ → F`, so `spanningSubsetCount G s = 0`.
-/
theorem spanningSubsetCount_eq_zero_of_lt_finrank {F ρ ι : Type*} [Field F] [Fintype ρ]
    [Fintype ι] (G : Matrix ρ ι F) {s : ℕ} (hs : s < Fintype.card ρ) :
    spanningSubsetCount G s = 0 := by
  classical
  rw [spanningSubsetCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨S, hScard, hSspan⟩ ↦ ?_⟩
  have hle : Fintype.card ρ ≤ S.card := by
    have himg : Submodule.span F (Set.range fun j : (S : Set ι) ↦ G.col j.1) = ⊤ := by
      rw [← Set.image_eq_range]
      exact hSspan
    have hfin : Set.finrank F (Set.range fun j : (S : Set ι) ↦ G.col j.1) ≤ S.card := by
      simpa [Fintype.card_coe] using
        finrank_range_le_card (R := F) (fun j : (S : Set ι) ↦ G.col j.1)
    dsimp only [Set.finrank] at hfin
    rw [himg, finrank_top, Module.finrank_fintype_fun_eq_card] at hfin
    exact hfin
  omega

/-- Number $I(G, t)$ of $t$-element linearly independent subsets of columns of
$G \in F^{\rho \times \iota}$. -/
def indepSubsetCount {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (t : ℕ) : ℕ :=
  let _ : DecidablePred (fun T : Finset ι ↦
    T.card = t ∧ LinearIndepOn F G.col (T : Set ι)) := Classical.decPred _
  Fintype.card {T : Finset ι // T.card = t ∧ LinearIndepOn F G.col (T : Set ι)}

/-- Definitional unfolding of `indepSubsetCount`. -/
theorem indepSubsetCount_def {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (t : ℕ) :
    indepSubsetCount G t =
      Nat.card {T : Finset ι // T.card = t ∧ LinearIndepOn F G.col (T : Set ι)} := by
  unfold indepSubsetCount
  rw [@Nat.card_eq_fintype_card _ (@Subtype.fintype _ _ (Classical.decPred _) _)]

/-- Filtered `Finset` cardinality formula for `indepSubsetCount`. -/
theorem indepSubsetCount_eq_card_filter {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (t : ℕ)
    [DecidablePred fun T : Finset ι ↦ T.card = t ∧ LinearIndepOn F G.col (T : Set ι)] :
    indepSubsetCount G t =
      (Finset.univ.filter fun T : Finset ι ↦
        T.card = t ∧ LinearIndepOn F G.col (T : Set ι)).card := by
  rw [indepSubsetCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every matrix has exactly `1` linearly independent `0`-element subset of columns. -/
@[simp]
theorem indepSubsetCount_zero {F ρ ι : Type*} [Field F] [Fintype ι] (G : Matrix ρ ι F) :
    indepSubsetCount G 0 = 1 := by
  classical
  rw [indepSubsetCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  refine ⟨⟨∅, rfl, by simp [LinearIndepOn]⟩, fun ⟨T, hT, _⟩ ↦ ?_⟩
  exact Subtype.ext (Finset.card_eq_zero.mp hT)

/-- Reindexing the columns of `G` along an equivalence `e : ι' ≃ ι` preserves
`indepSubsetCount`. -/
@[simp]
theorem indepSubsetCount_reindex {F ρ ι ι' : Type*} [Field F] [Fintype ι] [Fintype ι']
    (G : Matrix ρ ι F) (e : ι' ≃ ι) (t : ℕ) :
    indepSubsetCount (G.submatrix id e) t = indepSubsetCount G t := by
  rw [indepSubsetCount_def, indepSubsetCount_def]
  have hcol : (G.submatrix id e).col = G.col ∘ e := rfl
  have hindep_iff : ∀ T' : Finset ι',
      LinearIndepOn F (G.submatrix id e).col (T' : Set ι') ↔
        LinearIndepOn F G.col ((T'.map e.toEmbedding : Finset ι) : Set ι) := by
    intro T'
    let he : (T' : Set ι') ≃ ((T'.map e.toEmbedding : Finset ι) : Set ι) :=
      { toFun := fun x ↦ ⟨e x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
          simpa [← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    rw [LinearIndepOn, LinearIndepOn, hcol]
    exact linearIndependent_equiv (R := F)
      (f := fun y : ((T'.map e.toEmbedding : Finset ι) : Set ι) ↦ G.col y.1) he
  refine Nat.card_congr
    { toFun := fun T' ↦ ⟨T'.1.map e.toEmbedding,
        (Finset.card_map e.toEmbedding).trans T'.2.1, (hindep_iff T'.1).mp T'.2.2⟩
      invFun := fun T ↦ ⟨T.1.map e.symm.toEmbedding,
        (Finset.card_map e.symm.toEmbedding).trans T.2.1,
        (hindep_iff (T.1.map e.symm.toEmbedding)).mpr (by
          have heq : (T.1.map e.symm.toEmbedding).map e.toEmbedding = T.1 := by
            ext x; simp
          simpa [heq] using T.2.2)⟩
      left_inv := fun T' ↦ Subtype.ext (by ext x; simp)
      right_inv := fun T ↦ Subtype.ext (by ext x; simp) }

end SubsetCounts

section SpanningDuality

private lemma span_cols_eq_top_iff_forall_vecMul {F ρ ι : Type*} [Field F] [Fintype ρ]
    (G : Matrix ρ ι F) (S : Finset ι) :
    Submodule.span F (G.col '' (S : Set ι)) = ⊤ ↔
      ∀ a : ρ → F, (∀ j ∈ S, (a ᵥ* G) j = 0) → a = 0 := by
  rw [← Submodule.euclideanDual_injective.eq_iff, Submodule.euclideanDual_top_eq_bot,
    Submodule.eq_bot_iff]
  refine forall_congr' fun a ↦ ?_
  rw [Submodule.mem_euclideanDual_span]
  refine imp_congr_left ?_
  constructor
  · intro h j hj
    have hdot := h ⟨j, hj, rfl⟩
    simpa [Matrix.vecMul, dotProduct, Matrix.col_apply, mul_comm] using hdot
  · rintro h _ ⟨j, hj, rfl⟩
    have hdot := h j hj
    simpa [Matrix.vecMul, dotProduct, Matrix.col_apply, mul_comm] using hdot

private lemma mulVec_eq_sum_col {F σ ι : Type*} [CommSemiring F] [Fintype ι]
    (B : Matrix σ ι F) (c : ι → F) :
    B *ᵥ c = ∑ j : ι, c j • B.col j := by
  ext s
  simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]

/-- **Spanning-Independence Duality**: for a full-row-rank generator matrix `G` and a parity-check
matrix `B` of the same linear code `C : LinearCode F ι`, the number of `s`-element column subsets
of `G` spanning `F^ρ` equals the number of `(n - s)`-element linearly independent column subsets
of `B`. -/
theorem spanningSubsetCount_eq_indepSubsetCount_of_isParityCheckMatrix
    {F ρ σ ι : Type*} [Field F] [Fintype ρ] [Fintype ι]
    {C : LinearCode F ι} {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) {B : Matrix σ ι F} (hB : C.IsParityCheckMatrix B)
    {s : ℕ} (hs : s ≤ Fintype.card ι) :
    spanningSubsetCount G s = indepSubsetCount B (Fintype.card ι - s) := by
  classical
  rw [spanningSubsetCount_def, indepSubsetCount_def]
  have hcode_iff : ∀ S : Finset ι,
      Submodule.span F (G.col '' (S : Set ι)) = ⊤ ↔
        ∀ c ∈ C, (∀ j ∈ S, c j = 0) → c = 0 := by
    intro S
    rw [span_cols_eq_top_iff_forall_vecMul]
    constructor
    · intro h c hc hS
      obtain ⟨a, rfl⟩ := (LinearCode.isGeneratorMatrix_iff_forall.mp hG).1 c hc
      rw [h a hS, Matrix.zero_vecMul]
    · intro h a hS
      have hmem : a ᵥ* G ∈ C := (LinearCode.isGeneratorMatrix_iff_forall.mp hG).2 a
      have hc0 : a ᵥ* G = 0 := h (a ᵥ* G) hmem hS
      have henc : hG.encodingEquiv hli a = 0 :=
        Subtype.ext (by simpa [hG.coe_encodingEquiv_apply hli a] using hc0)
      exact (map_eq_zero_iff (hG.encodingEquiv hli) (hG.encodingEquiv hli).injective).mp henc
  have hdual_iff : ∀ S : Finset ι,
      (∀ c ∈ C, (∀ j ∈ S, c j = 0) → c = 0) ↔
        LinearIndepOn F B.col ((Finset.univ \ S : Finset ι) : Set ι) := by
    intro S
    let T : Finset ι := Finset.univ \ S
    rw [LinearIndepOn, Fintype.linearIndependent_iff]
    constructor
    · intro h f hf
      let c : ι → F := fun j ↦ if hj : j ∈ T then f ⟨j, hj⟩ else 0
      have hc_S : ∀ j ∈ S, c j = 0 := fun j hj ↦ by
        have hjT : j ∉ T := fun hT ↦ (Finset.mem_sdiff.mp hT).2 hj
        simp [c, hjT]
      have hmul : B *ᵥ c = 0 := by
        rw [mulVec_eq_sum_col]
        have hsum : ∑ j : ι, c j • B.col j = ∑ j ∈ T, c j • B.col j := by
          refine (Finset.sum_subset (Finset.subset_univ T) fun j _ hjT ↦ ?_).symm
          simp [c, hjT]
        rw [hsum, ← Finset.sum_coe_sort T]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hf
        simp [c, j.2]
      have hcC : c ∈ C := (LinearCode.isParityCheckMatrix_iff_mem.mp hB c).mpr hmul
      have hc0 := h c hcC hc_S
      intro j
      have hj := congrFun hc0 j.1
      simpa [c, j.2] using hj
    · intro h c hc hS
      let f : T → F := fun j ↦ c j.1
      have hsum : ∑ j : T, f j • B.col j.1 = 0 := by
        have hmul : B *ᵥ c = 0 := (LinearCode.isParityCheckMatrix_iff_mem.mp hB c).mp hc
        rw [mulVec_eq_sum_col] at hmul
        have hsub : ∑ j : ι, c j • B.col j = ∑ j ∈ T, c j • B.col j := by
          refine (Finset.sum_subset (Finset.subset_univ T) fun j _ hjT ↦ ?_).symm
          have hjS : j ∈ S := by
            by_contra hjS
            exact hjT (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩)
          simp [hS j hjS]
        rw [hsub, ← Finset.sum_coe_sort T] at hmul
        exact hmul
      have hf0 := h f hsum
      ext j
      by_cases hjS : j ∈ S
      · exact hS j hjS
      · have hjT : j ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩
        exact hf0 ⟨j, hjT⟩
  refine Nat.card_congr
    { toFun := fun S ↦ ⟨Finset.univ \ S.1, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S.1), Finset.card_univ, S.2.1],
        (hdual_iff S.1).mp ((hcode_iff S.1).mp S.2.2)⟩
      invFun := fun T ↦ ⟨Finset.univ \ T.1, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T.1), Finset.card_univ, T.2.1]
        omega,
        (hcode_iff (Finset.univ \ T.1)).mpr ((hdual_iff (Finset.univ \ T.1)).mpr (by
          simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ T.1)] using T.2.2))⟩
      left_inv := fun S ↦ Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ S.1))
      right_inv := fun T ↦ Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ T.1)) }

end SpanningDuality

section BasisPolyRepresentation

private lemma linearIndepOn_col_to_projBase {F : Type*} [Field F] {r : ℕ} {ι : Type*}
    [DecidableEq (ℙ F (Fin r → F))] (B : Matrix (Fin r) ι F) {t : ℕ} (htr : t ≤ r)
    {T : Finset ι} (hTc : T.card = t) (hTli : LinearIndepOn F B.col (T : Set ι)) :
    let dir : T → ℙ F (Fin r → F) :=
      fun j ↦ Projectivization.mk F (B.col j.1) (hTli.ne_zero j.2)
    Function.Injective dir ∧
      (projTruncMatroid F r t).IsBase
        ((T.attach.image dir : Finset (ℙ F (Fin r → F))) : Set (ℙ F (Fin r → F))) := by
  classical
  intro dir
  have hli_sub : LinearIndependent F (fun j : T ↦ B.col j.1) := hTli.linearIndependent
  have hdir_inj : Function.Injective dir := by
    intro j₁ j₂ hdir
    by_contra hne
    have hmk : Projectivization.mk F (B.col j₁.1) (hTli.ne_zero j₁.2) =
        Projectivization.mk F (B.col j₂.1) (hTli.ne_zero j₂.2) := hdir
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hmk
    let f : T → F := fun j ↦ if j = j₂ then (c : F) else if j = j₁ then -1 else 0
    have hfsum : ∑ j : T, f j • B.col j.1 = 0 := by
      have hsplit : ∀ j : T, f j • B.col j.1 =
          (if j = j₂ then (c : F) • B.col j₂.1 else 0) +
            (if j = j₁ then (-1 : F) • B.col j₁.1 else 0) := fun j ↦ by
        by_cases hj2 : j = j₂
        · simp [f, hj2, Ne.symm hne]
        · by_cases hj1 : j = j₁ <;> simp [f, hj1, hj2, hne]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← Units.smul_def, hc, neg_one_smul, add_neg_cancel]
    have hfz := Fintype.linearIndependent_iff.mp hli_sub f hfsum j₁
    have hfv : f j₁ = -1 := by simp [f, hne]
    rw [hfv] at hfz
    exact one_ne_zero (neg_eq_zero.mp hfz)
  refine ⟨hdir_inj, ?_⟩
  let P : Finset (ℙ F (Fin r → F)) := T.attach.image dir
  have hPcard : (P : Set (ℙ F (Fin r → F))).ncard = t := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hdir_inj, Finset.card_attach, hTc]
  have hrep : ∀ j : T, ∃ c : Fˣ, c • B.col j.1 = (dir j).rep := fun j ↦
    Projectivization.exists_smul_eq_mk_rep F (B.col j.1) (hTli.ne_zero j.2)
  choose c hc using hrep
  have hli_dir : LinearIndependent F (fun j : T ↦ (dir j).rep) := by
    rw [show (fun j : T ↦ (dir j).rep) = fun j : T ↦ c j • B.col j.1 from
      funext fun j ↦ (hc j).symm]
    exact hli_sub.units_smul c
  have hrange : (P : Set (ℙ F (Fin r → F))) = Set.range dir := by
    ext p
    simp [P]
  let e : T ≃ (P : Set (ℙ F (Fin r → F))) :=
    (Equiv.ofInjective dir hdir_inj).trans (Equiv.subtypeEquivRight fun p ↦ by simp [hrange])
  have hli_P : LinearIndependent F (fun p : (P : Set (ℙ F (Fin r → F))) ↦ p.1.rep) := by
    rw [← linearIndependent_equiv e]
    convert hli_dir using 2 with j
    simp [e]
  exact (projTruncMatroid_isBase_iff htr).mpr ⟨hPcard, hli_P⟩

private lemma projBase_choice_to_indep {F : Type*} [Field F] {r : ℕ} {ι : Type*}
    [DecidableEq ι] [DecidableEq (ℙ F (Fin r → F))] (B : Matrix (Fin r) ι F) {t : ℕ}
    (htr : t ≤ r) {P : Finset (ℙ F (Fin r → F))}
    (hPbase : (projTruncMatroid F r t).IsBase (P : Set _))
    (choice : ∀ p : P,
      {j : ι // ∃ hj : B.col j ≠ 0, Projectivization.mk F (B.col j) hj = p.1}) :
    let T : Finset ι := P.attach.image fun p ↦ (choice p).1
    T.card = t ∧ LinearIndepOn F B.col (T : Set ι) ∧
      ∀ (hTli : LinearIndepOn F B.col (T : Set ι)),
        T.attach.image (fun j ↦ Projectivization.mk F (B.col j.1) (hTli.ne_zero j.2)) = P := by
  intro T
  obtain ⟨hPncard, hPli⟩ := (projTruncMatroid_isBase_iff htr).mp hPbase
  let pick : P → ι := fun p ↦ (choice p).1
  have hpick_inj : Function.Injective pick := by
    intro p₁ p₂ hp
    have h1 := (choice p₁).2
    have h2 := (choice p₂).2
    have hmk_eq : Projectivization.mk F (B.col (pick p₁)) h1.1 =
        Projectivization.mk F (B.col (pick p₂)) h2.1 := by
      have hcol : B.col (pick p₁) = B.col (pick p₂) := congrArg B.col hp
      revert h1 h2
      rw [hcol]
      intro _ _
      rfl
    exact Subtype.ext (h1.2.symm.trans (hmk_eq.trans h2.2))
  have hTc : T.card = t := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach]
    simpa [Set.ncard_coe_finset] using hPncard
  have hTli : LinearIndepOn F B.col (T : Set ι) := by
    have hrep : ∀ p : P, ∃ c : Fˣ, c • p.1.rep = B.col (pick p) := fun p ↦ by
      obtain ⟨hj, hmk⟩ := (choice p).2
      have hmk' : Projectivization.mk F (B.col (pick p)) hj =
          Projectivization.mk F p.1.rep p.1.rep_ne_zero := hmk.trans p.1.mk_rep.symm
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hmk'
      exact ⟨c, hc⟩
    choose c hc using hrep
    have hli_pick : LinearIndependent F (fun p : P ↦ B.col (pick p)) := by
      rw [show (fun p : P ↦ B.col (pick p)) = fun p : P ↦ c p • p.1.rep from
        funext fun p ↦ (hc p).symm]
      exact hPli.units_smul c
    have hrange : (T : Set ι) = Set.range pick := by ext j; simp [T, pick]
    let e : P ≃ (T : Set ι) :=
      (Equiv.ofInjective pick hpick_inj).trans (Equiv.subtypeEquivRight fun j ↦ by simp [hrange])
    rw [LinearIndepOn, ← linearIndependent_equiv e]
    convert hli_pick using 2 with p
    simp [e]
  refine ⟨hTc, hTli, fun hTli' ↦ ?_⟩
  ext q
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨j, hjT, hjq⟩
    have hjT' : j ∈ P.attach.image pick := hjT
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hjT'
    have hp_eq : p.1 = q := (choice p).2.2.symm.trans hjq
    exact hp_eq ▸ p.2
  · intro hq
    have hjT : (choice ⟨q, hq⟩).1 ∈ T :=
      Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩
    exact ⟨(choice ⟨q, hq⟩).1, hjT, (choice ⟨q, hq⟩).2.2⟩

/-- **Polynomial Representation of Independent Subset Counts**: for `t ≤ r`,
$I(B, t) = g_{r,t}(m_B)$, where $g_{r,t}$ is `projTruncBasisPoly F r t` and $m_B(p)$ is
`colDirCount B p`. -/
theorem indepSubsetCount_eq_eval_projTruncBasisPoly {F : Type*} [Field F] [Finite F]
    {r : ℕ} {ι : Type*} [Fintype ι] (B : Matrix (Fin r) ι F) {t : ℕ} (htr : t ≤ r) :
    (indepSubsetCount B t : ℝ) =
      MvPolynomial.eval (fun p ↦ (colDirCount B p : ℝ)) (projTruncBasisPoly F r t) := by
  classical
  let _ := Fintype.ofFinite (ℙ F (Fin r → F))
  let M := projTruncMatroid F r t
  let fBases : Finset (Finset (ℙ F (Fin r → F))) :=
    Finset.univ.filter fun P : Finset (ℙ F (Fin r → F)) ↦ M.IsBase (P : Set _)
  have heval_sum :
      MvPolynomial.eval (fun p ↦ (colDirCount B p : ℝ)) (projTruncBasisPoly F r t) =
        ∑ P ∈ fBases, ∏ p ∈ P, (colDirCount B p : ℝ) := by
    let Bases : Type _ := {P : Set (ℙ F (Fin r → F)) // M.IsBase P}
    have hfin : {P : Set (ℙ F (Fin r → F)) | M.IsBase P}.Finite :=
      M.ground_finite.finite_subsets.subset fun _ hP ↦ hP.subset_ground
    have := hfin.to_subtype
    let _ := Fintype.ofFinite Bases
    rw [projTruncBasisPoly_def, Matroid.basisGenPoly_def, finsum_eq_sum_of_fintype, map_sum]
    let eB : fBases ≃ Bases :=
      { toFun := fun P ↦ ⟨(P.1 : Set _), (Finset.mem_filter.mp P.2).2⟩
        invFun := fun P ↦ ⟨P.2.finite.toFinset,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using P.2⟩⟩
        left_inv := fun P ↦ Subtype.ext (by ext p; simp)
        right_inv := fun P ↦ Subtype.ext (by simp) }
    rw [← Fintype.sum_equiv eB (fun P ↦ ∏ p ∈ P.1, (colDirCount B p : ℝ))
      (fun P ↦ MvPolynomial.eval (fun p ↦ (colDirCount B p : ℝ))
        (∏ᶠ e ∈ (P.1 : Set (ℙ F (Fin r → F))), MvPolynomial.X e)) fun P ↦ ?_,
      Finset.sum_coe_sort fBases (fun P ↦ ∏ p ∈ P, (colDirCount B p : ℝ))]
    have hPfin : (P.1 : Set (ℙ F (Fin r → F))).Finite := P.1.finite_toSet
    change ∏ p ∈ P.1, (colDirCount B p : ℝ) =
      MvPolynomial.eval (fun p ↦ (colDirCount B p : ℝ))
        (∏ᶠ e ∈ (P.1 : Set (ℙ F (Fin r → F))), MvPolynomial.X e)
    have hto : hPfin.toFinset = P.1 := Finset.coe_injective (Set.Finite.coe_toFinset hPfin)
    rw [finprod_mem_eq_finite_toFinset_prod _ hPfin, map_prod, hto]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp
  rw [heval_sum, indepSubsetCount_def]
  norm_cast
  let IndepSets : Type _ :=
    {T : Finset ι // T.card = t ∧ LinearIndepOn F B.col (T : Set ι)}
  let Fiber (p : ℙ F (Fin r → F)) : Type _ :=
    {j : ι // ∃ hj : B.col j ≠ 0, Projectivization.mk F (B.col j) hj = p}
  let dirSet : IndepSets → fBases := fun ⟨T, hTc, hTli⟩ ↦
    ⟨T.attach.image fun j ↦ Projectivization.mk F (B.col j.1) (hTli.ne_zero j.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (linearIndepOn_col_to_projBase B htr hTc hTli).2⟩⟩
  have hcard_fib : ∀ P : fBases,
      Fintype.card {T : IndepSets // dirSet T = P} = ∏ p ∈ P.1, colDirCount B p := by
    intro P
    have hPbase : M.IsBase (P.1 : Set (ℙ F (Fin r → F))) := (Finset.mem_filter.mp P.2).2
    let invT (choice : ∀ p : P.1, Fiber p.1) : {T : IndepSets // dirSet T = P} :=
      have hspec := projBase_choice_to_indep B htr hPbase choice
      ⟨⟨P.1.attach.image fun p ↦ (choice p).1, hspec.1, hspec.2.1⟩,
        Subtype.ext (hspec.2.2 hspec.2.1)⟩
    let toChoice : {T : IndepSets // dirSet T = P} → ∀ p : P.1, Fiber p.1 :=
      fun ⟨⟨T, hTc, hTli⟩, hTdir⟩ p ↦
        let hpP : p.1 ∈ (dirSet ⟨T, hTc, hTli⟩).1 := by rw [hTdir]; exact p.2
        let hex : ∃ j : T, Projectivization.mk F (B.col j.1) (hTli.ne_zero j.2) = p.1 := by
          simpa [dirSet] using hpP
        ⟨(Classical.choose hex).1, hTli.ne_zero (Classical.choose hex).2,
          Classical.choose_spec hex⟩
    have hequiv : {T : IndepSets // dirSet T = P} ≃ ∀ p : P.1, Fiber p.1 :=
      { toFun := toChoice
        invFun := invT
        left_inv := fun ⟨⟨T, hTc, hTli⟩, hTdir⟩ ↦ by
          apply Subtype.ext
          apply Subtype.ext
          ext j
          dsimp only [invT, toChoice]
          rw [Finset.mem_image]
          constructor
          · rintro ⟨p, _, hchoose⟩
            have hp_dir : p.1 ∈ (dirSet ⟨T, hTc, hTli⟩).1 := by rw [hTdir]; exact p.2
            have hex : ∃ k : T,
                Projectivization.mk F (B.col k.1) (hTli.ne_zero k.2) = p.1 := by
              simpa [dirSet] using hp_dir
            have hk := (Classical.choose hex).2
            rwa [hchoose] at hk
          · intro hjT
            let p : ℙ F (Fin r → F) := Projectivization.mk F (B.col j) (hTli.ne_zero hjT)
            have hp_dir : p ∈ (dirSet ⟨T, hTc, hTli⟩).1 :=
              Finset.mem_image.mpr ⟨⟨j, hjT⟩, Finset.mem_attach _ _, rfl⟩
            have hpP : p ∈ P.1 := by
              have := hp_dir
              rwa [hTdir] at this
            have hex : ∃ k : T,
                Projectivization.mk F (B.col k.1) (hTli.ne_zero k.2) = p := by
              simpa [dirSet] using hp_dir
            have hdir_inj := (linearIndepOn_col_to_projBase B htr hTc hTli).1
            have hk_eq : Classical.choose hex = ⟨j, hjT⟩ :=
              hdir_inj (Classical.choose_spec hex)
            exact ⟨⟨p, hpP⟩, Finset.mem_attach _ _, congrArg Subtype.val hk_eq⟩
        right_inv := fun choice ↦ by
          funext p
          apply Subtype.ext
          have hmem_T : ∀ (y : {T : IndepSets // dirSet T = P}), (toChoice y p).1 ∈ y.1.1 := by
            rintro ⟨⟨T, hTc, hTli⟩, hTdir⟩
            have hpP : p.1 ∈ (dirSet ⟨T, hTc, hTli⟩).1 := by rw [hTdir]; exact p.2
            have hex : ∃ j : T,
                Projectivization.mk F (B.col j.1) (hTli.ne_zero j.2) = p.1 := by
              simpa [dirSet] using hpP
            exact (Classical.choose hex).2
          have hj_mem : (toChoice (invT choice) p).1 ∈
              P.1.attach.image (fun q : P.1 ↦ (choice q).1) := hmem_T (invT choice)
          obtain ⟨q, -, hq_val⟩ := Finset.mem_image.mp hj_mem
          have h1 := (choice q).2.2
          have h2 := (toChoice (invT choice) p).2.2
          have hqp : q = p := by
            apply Subtype.ext
            have hmk_eq : Projectivization.mk F (B.col (choice q).1) (choice q).2.1 =
                Projectivization.mk F (B.col (toChoice (invT choice) p).1)
                  (toChoice (invT choice) p).2.1 :=
              (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨1, by simp [hq_val]⟩
            exact h1.symm.trans (hmk_eq.trans h2)
          subst hqp
          exact hq_val.symm }
    have hfib_card : ∀ p : ℙ F (Fin r → F), Fintype.card (Fiber p) = colDirCount B p := fun p ↦ by
      rw [colDirCount_def, Nat.card_eq_fintype_card]
    rw [Fintype.card_congr hequiv, Fintype.card_pi]
    simp_rw [hfib_card]
    exact Finset.prod_coe_sort P.1 (colDirCount B)
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.sigmaFiberEquiv dirSet).symm,
    Fintype.card_sigma]
  simp_rw [hcard_fib]
  exact Finset.sum_coe_sort fBases (fun P ↦ ∏ p ∈ P, colDirCount B p)

end BasisPolyRepresentation

section SimplexMatrix

/-- Canonical $r \times \frac{q^r - 1}{q - 1}$ simplex matrix over $F$: columns are the canonical
representatives `p.rep` for $p \in \mathbb{P}_F(F^r)$. -/
def simplexMatrix (F : Type*) [Field F] (r : ℕ) :
    Matrix (Fin r) (ℙ F (Fin r → F)) F :=
  Matrix.of fun i p ↦ p.rep i

/-- Definitional unfolding of `simplexMatrix`. -/
theorem simplexMatrix_def (F : Type*) [Field F] (r : ℕ) :
    simplexMatrix F r = Matrix.of fun i p ↦ p.rep i := by
  unfold simplexMatrix; rfl

/-- Entry evaluation of `simplexMatrix`. -/
@[simp]
theorem simplexMatrix_apply (F : Type*) [Field F] (r : ℕ) (i : Fin r)
    (p : ℙ F (Fin r → F)) :
    simplexMatrix F r i p = p.rep i := by
  rw [simplexMatrix_def]; rfl

/-- Column `p` of `simplexMatrix F r` is `p.rep`. -/
@[simp]
theorem simplexMatrix_col (F : Type*) [Field F] (r : ℕ) (p : ℙ F (Fin r → F)) :
    (simplexMatrix F r).col p = p.rep := by
  ext i
  simp [Matrix.col_apply]

/-- The row space of `simplexMatrix F r` is `TauCeti.simplexCode F (Fin r → F)`. -/
theorem simplexMatrix_generatedBy (F : Type*) [Field F] (r : ℕ) :
    (simplexMatrix F r).generatedBy = TauCeti.simplexCode F (Fin r → F) := by
  ext w
  rw [Matrix.mem_generatedBy_iff, TauCeti.mem_simplexCode]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨{ toFun := fun v ↦ ∑ i : Fin r, a i * v i
              map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun c v ↦ by simp [Finset.mul_sum, mul_left_comm] }, ?_⟩
    ext p
    simp [Matrix.vecMul, dotProduct]
  · rintro ⟨φ, rfl⟩
    refine ⟨fun i ↦ φ (Pi.single i 1), ?_⟩
    ext p
    have hp : p.rep = ∑ i : Fin r, p.rep i • Pi.single i (1 : F) := by
      ext j; simp [Pi.single_apply]
    conv_rhs => rw [TauCeti.projectiveEvalLinearMap_apply, hp, map_sum]
    simp [Matrix.vecMul, dotProduct, mul_comm]

/-- The rows of `simplexMatrix F r` are linearly independent over `F`. -/
theorem linearIndependent_simplexMatrix_row (F : Type*) [Field F] (r : ℕ) :
    LinearIndependent F (simplexMatrix F r).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i₀
  let v : Fin r → F := Pi.single i₀ 1
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 i₀
    simp [v] at this
  let p : ℙ F (Fin r → F) := Projectivization.mk F v hv
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  have hcol := congrFun ha p
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, simplexMatrix_apply,
    smul_eq_mul, Pi.zero_apply] at hcol
  have hsum : ∑ i : Fin r, a i * p.rep i = (c : F) * a i₀ := by
    have hrep : ∀ i : Fin r, p.rep i = (c : F) * v i := fun i ↦ by
      simpa [p, Units.smul_def, smul_eq_mul] using (congrFun hc i).symm
    calc
      ∑ i : Fin r, a i * p.rep i
        = ∑ i : Fin r, a i * ((c : F) * v i) := Finset.sum_congr rfl fun i _ ↦ by rw [hrep i]
      _ = ∑ i : Fin r, if i = i₀ then a i * (c : F) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : i = i₀ <;> simp [v, hi]
      _ = a i₀ * (c : F) := by simp
      _ = (c : F) * a i₀ := mul_comm _ _
  rw [hsum] at hcol
  exact (mul_eq_zero.mp hcol).resolve_left (Units.ne_zero c)

/-- The canonical simplex matrix `simplexMatrix F r` has full row rank `r`. -/
theorem simplexMatrix_rank (F : Type*) [Field F] (r : ℕ) [Fintype (ℙ F (Fin r → F))] :
    (simplexMatrix F r).rank = r := by
  simpa [Fintype.card_fin] using (linearIndependent_simplexMatrix_row F r).rank_matrix

/-- `simplexMatrix F r` is a parity-check matrix for
`TauCeti.projectiveHammingCode F (Fin r → F)`. -/
theorem isParityCheckMatrix_projectiveHammingCode_simplexMatrix
    (F : Type*) [Field F] (r : ℕ) [Fintype (ℙ F (Fin r → F))] :
    (TauCeti.projectiveHammingCode F (Fin r → F)).IsParityCheckMatrix (simplexMatrix F r) := by
  rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
    TauCeti.euclideanDual_projectiveHammingCode, LinearCode.isGeneratorMatrix_def]
  exact simplexMatrix_generatedBy F r

/-- Every projective point appears exactly once as a column direction of `simplexMatrix F r`. -/
@[simp]
theorem colDirCount_simplexMatrix (F : Type*) [Field F] (r : ℕ)
    [Fintype (ℙ F (Fin r → F))] (p : ℙ F (Fin r → F)) :
    colDirCount (simplexMatrix F r) p = 1 := by
  classical
  rw [colDirCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  refine ⟨⟨p, by simp [p.rep_ne_zero], by simp⟩, fun ⟨q, hq, hmk⟩ ↦ ?_⟩
  apply Subtype.ext
  simpa using hmk

/-- `simplexMatrix F r` has no zero columns. -/
@[simp]
theorem zeroColCount_simplexMatrix (F : Type*) [Field F] (r : ℕ)
    [Fintype (ℙ F (Fin r → F))] :
    zeroColCount (simplexMatrix F r) = 0 := by
  classical
  rw [zeroColCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨p, hp⟩ ↦ p.rep_ne_zero (by simpa using hp)⟩

/-- Exact formula for $I(S, t)$ when $S = \mathrm{simplexMatrix}\ F\ r$ and $t \le r$:
$I(S, t) = \frac{1}{t!} \prod_{i=0}^{t-1} \frac{q^r - q^i}{q - 1}$. -/
theorem indepSubsetCount_simplexMatrix_eq (F : Type*) [Field F] [Fintype F]
    {r t : ℕ} [Fintype (ℙ F (Fin r → F))] (htr : t ≤ r) :
    (indepSubsetCount (simplexMatrix F r) t : ℝ) =
      (∏ i ∈ Finset.range t,
        (((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ i) /
          ((Fintype.card F : ℝ) - 1))) / (t.factorial : ℝ) := by
  rw [indepSubsetCount_eq_eval_projTruncBasisPoly (simplexMatrix F r) htr]
  simp only [colDirCount_simplexMatrix, Nat.cast_one]
  exact eval_one_projTruncBasisPoly_eq F htr

/-- **Simplex Maximality Bound**: for any matrix $B \in F^{r \times \iota}$ with
$|\iota| \le |\mathbb{P}_F(F^r)|$ and any $0 \le t \le r$,
$I(B, t) \le I(S, t)$. -/
theorem indepSubsetCount_le_simplexMatrix {F : Type*} [Field F] [Finite F]
    {r : ℕ} {ι : Type*} [Fintype ι] (B : Matrix (Fin r) ι F)
    [Fintype (ℙ F (Fin r → F))] (hcard : Fintype.card ι ≤ Fintype.card (ℙ F (Fin r → F)))
    {t : ℕ} (htr : t ≤ r) :
    indepSubsetCount B t ≤ indepSubsetCount (simplexMatrix F r) t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · simp
  · rw [← Nat.cast_le (α := ℝ), indepSubsetCount_eq_eval_projTruncBasisPoly B htr,
      indepSubsetCount_eq_eval_projTruncBasisPoly (simplexMatrix F r) htr]
    simp only [colDirCount_simplexMatrix, Nat.cast_one]
    refine projTruncBasisPoly_eval_le_one ht1 htr (fun _ ↦ Nat.cast_nonneg _) ?_
    have hsum : ∑ p : ℙ F (Fin r → F), colDirCount B p ≤ Fintype.card (ℙ F (Fin r → F)) :=
      (Nat.le_add_right _ _).trans
        ((sum_colDirCount_add_zeroColCount B).symm ▸ hcard)
    exact_mod_cast hsum

end SimplexMatrix

end Papers.arxiv_2610_07370
