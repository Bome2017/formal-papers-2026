module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt McClinton, "On the $q$-multiplicity of
   sums of distinct simple roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$", arXiv:2603.20053 (v1),
   https://arxiv.org/abs/2603.20053 (`arXiv:2603.20053v1`). Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SpecialLinear.KillingRootSystem
public import PaperLib.Combinatorics.Additive.IntervalPartition
public import PaperLib.LinearAlgebra.RootSystem.KostantQPartition
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.LinearAlgebra.RootSystem.Height
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Basic

/-!
# Root-System and Weyl-Group Preliminaries for $\mathfrak{sl}_{r+1}$

Field-polymorphic and abstract root-pairing lemmas for $\mathfrak{sl}_{r+1}(K)$ over any
characteristic-zero field $K$, providing simple-root linear independence, explicit coroot pairings,
`1`-based simple reflections, reduced words, dot-action formulas, and simple-root coefficient
nonnegativity of Kostant partitions. Keeping these foundational calculations polymorphic over $K$
avoids `Complex`/`Matrix` definitional-unfolding diamonds when specializing to $K = \mathbb{C}$ in
`Papers.arxiv_2603_20053.Defs`.

## Main declarations

* `Papers.arxiv_2603_20053.abstractSimpleRefl`: `1`-based simple reflections in an abstract root
  pairing.
* `Papers.arxiv_2603_20053.genIdx`: `k`-th simple-root index `(k, k + 1)` in
  `(specialLinearDiagonalCartan r K).root`.
* `Papers.arxiv_2603_20053.gen_coroot'_simple`,
  `Papers.arxiv_2603_20053.gen_coroot'_highestRoot`,
  `Papers.arxiv_2603_20053.gen_coroot'_highestRoot_sub_sum`: explicit coroot pairings on simple
  roots and highest-root differences.
* `Papers.arxiv_2603_20053.gen_coeff_nonneg`,
  `Papers.arxiv_2603_20053.gen_exists_isKostantPartition_of_natCoeffs`: simple-root coordinate
  characterization of Kostant partitions.

## Source correspondence

Supports the $\mathfrak{sl}_{r+1}(\mathbb{C})$ root-system setup in Section 1 of
`weightmultpaper.tex` (`arXiv:2603.20053v1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_20053

open TauCeti LieAlgebra LieAlgebra.SpecialLinear RootPairing

/-! ### Abstract root-pairing lemmas -/

section AbstractRootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [CharZero R] [IsDomain R]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- `1`-based simple reflection in an abstract root pairing `P` indexed by `f : Fin r → ι`
(equal to `1` outside `[1, r]`). -/
noncomputable def abstractSimpleRefl {r : ℕ} (f : Fin r → ι) (i : ℕ) : P.weylGroup :=
  if hi : 1 ≤ i ∧ i ≤ r then RootPairing.weylGroup.ofIdx P (f ⟨i - 1, by omega⟩) else 1

omit [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstractSimpleRefl_of_mem {r i : ℕ} (f : Fin r → ι) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    abstractSimpleRefl P f i = RootPairing.weylGroup.ofIdx P (f ⟨i - 1, by omega⟩) :=
  dite_eq_left ⟨hi1, hir⟩

omit [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstractSimpleRefl_of_notMem {r i : ℕ} (f : Fin r → ι) (hi : ¬ (1 ≤ i ∧ i ≤ r)) :
    abstractSimpleRefl P f i = 1 :=
  dite_eq_right hi

omit [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstractSimpleRefl_mul_self {r : ℕ} (f : Fin r → ι) (i : ℕ) :
    abstractSimpleRefl P f i * abstractSimpleRefl P f i = 1 := by
  by_cases hi : 1 ≤ i ∧ i ≤ r
  · rw [abstractSimpleRefl_of_mem P f hi.1 hi.2]
    exact RootPairing.weylGroup.ofIdx_mul_self P _
  · rw [abstractSimpleRefl_of_notMem P f hi, mul_one]

omit [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstractSimpleRefl_commute {r i j : ℕ} (f : Fin r → ι)
    (hi1 : 1 ≤ i) (hir : i ≤ r) (hj1 : 1 ≤ j) (hjr : j ≤ r)
    (horth : P.IsOrthogonal (f ⟨i - 1, by omega⟩) (f ⟨j - 1, by omega⟩)) :
    Commute (abstractSimpleRefl P f i) (abstractSimpleRefl P f j) := by
  rw [abstractSimpleRefl_of_mem P f hi1 hir, abstractSimpleRefl_of_mem P f hj1 hjr]
  exact RootPairing.weylGroup.commute_ofIdx_of_isOrthogonal P horth

omit [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstract_wordProd_aux {r : ℕ} (f : Fin r → ι)
    (hf_mem : ∀ k : Fin r, f k ∈ b.support) (L : List ℕ) (hL : ∀ i ∈ L, 1 ≤ i ∧ i ≤ r) :
    (L.map (abstractSimpleRefl P f)).prod =
      wordProd P b (L.attach.map fun x ↦
        ⟨f ⟨x.1 - 1, by have := hL x.1 x.2; omega⟩,
          hf_mem ⟨x.1 - 1, by have := hL x.1 x.2; omega⟩⟩) := by
  induction L with
  | nil => simp [wordProd_nil]
  | cons i L ih =>
    have hi := hL i List.mem_cons_self
    have hL' : ∀ j ∈ L, 1 ≤ j ∧ j ≤ r := fun j hj ↦ hL j (List.mem_cons_of_mem i hj)
    rw [List.map_cons, List.prod_cons, abstractSimpleRefl_of_mem P f hi.1 hi.2, ih hL',
      List.attach_cons, List.map_cons, wordProd_cons]
    congr 1
    rw [List.map_map]
    rfl

theorem abstract_exists_reducedNatWord {r : ℕ} (f : Fin r → ι)
    (hf_mem : ∀ k : Fin r, f k ∈ b.support)
    (hf_surj : ∀ α ∈ b.support, ∃ k : Fin r, α = f k) (w : P.weylGroup) :
    ∃ L : List ℕ, (L.map (abstractSimpleRefl P f)).prod = w ∧
      (∀ i ∈ L, 1 ≤ i ∧ i ≤ r) ∧
      (inversions P b ((L.map (abstractSimpleRefl P f)).prod)).ncard = L.length := by
  obtain ⟨l, hl_eq, hl_len⟩ := exists_wordProd_eq_and_length_eq_ncard_inversions P b w
  have hmem : ∀ x : b.support, ∃ k : Fin r, (x : ι) = f k := fun x ↦ hf_surj x.1 x.2
  choose idx hidx using hmem
  let L : List ℕ := l.map fun x ↦ (idx x : ℕ) + 1
  have hL_mem : ∀ i ∈ L, 1 ≤ i ∧ i ≤ r := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨by omega, (idx x).isLt⟩
  have hL_list : (L.attach.map fun x ↦
      (⟨f ⟨x.1 - 1, by have := hL_mem x.1 x.2; omega⟩,
        hf_mem ⟨x.1 - 1, by have := hL_mem x.1 x.2; omega⟩⟩ : b.support)) = l := by
    apply List.ext_getElem
    · simp [L]
    · intro n hn1 hn2
      simp only [L, List.getElem_map, List.getElem_attach]
      apply Subtype.ext
      have hx : (⟨((idx l[n] : ℕ) + 1) - 1,
          by have := (idx l[n]).isLt; omega⟩ : Fin r) = idx l[n] := by
        apply Fin.ext; simp
      change f _ = (l[n] : ι)
      rw [hx, ← hidx l[n]]
  have hL_prod : (L.map (abstractSimpleRefl P f)).prod = wordProd P b l := by
    rw [abstract_wordProd_aux P b f hf_mem L hL_mem, hL_list]
  refine ⟨L, hL_prod.trans hl_eq, hL_mem, ?_⟩
  rw [hL_prod, hl_eq, ← hl_len]
  simp [L]

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstract_coeff_nonneg {r : ℕ} (g : ℕ → M)
    (hg_indep : ∀ c : ℕ → R, ∑ k ∈ Finset.Icc 1 r, c k • g k = 0 →
      ∀ k, 1 ≤ k → k ≤ r → c k = 0)
    (hpos_exp : ∀ γ ∈ posRootsFinset P b,
      ∃ f : ℕ → ℕ, P.root γ = ∑ m ∈ Finset.Icc 1 r, (f m : R) • g m)
    (d : ℕ → ℤ) {c : ι → ℕ}
    (hc : IsKostantPartition P b (∑ k ∈ Finset.Icc 1 r, (d k : R) • g k) c)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) : 0 ≤ d k := by
  have hsum := ((isKostantPartition_iff P b _ c).mp hc).2
  choose f hf using hpos_exp
  have hnat : ∑ m ∈ Finset.Icc 1 r,
      ((∑ γ : posRootsFinset P b, c γ.1 * f γ.1 γ.2 m : ℕ) : R) • g m =
      ∑ m ∈ Finset.Icc 1 r, (d m : R) • g m := by
    rw [← hsum, ← Finset.sum_coe_sort (posRootsFinset P b)]
    simp_rw [fun γ : posRootsFinset P b ↦ hf γ.1 γ.2, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.cast_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul R (c γ.1)]
  have hdiff : ∑ m ∈ Finset.Icc 1 r,
      (((∑ γ : posRootsFinset P b, c γ.1 * f γ.1 γ.2 m : ℕ) : R) - (d m : R)) • g m = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact hnat
  have hcoef := hg_indep _ hdiff k hk1 hkr
  have hint : ((∑ γ : posRootsFinset P b, c γ.1 * f γ.1 γ.2 k : ℕ) : ℤ) = d k := by
    exact_mod_cast sub_eq_zero.mp hcoef
  rw [← hint]
  exact Nat.cast_nonneg _

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstract_dotAction_one [Invertible (2 : R)] (lam : M) :
    dotAction P b 1 lam = lam :=
  dotAction_one P b lam

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstract_dotAction_mul [Invertible (2 : R)] (v w : P.weylGroup) (lam : M) :
    dotAction P b (v * w) lam = dotAction P b v (dotAction P b w lam) :=
  dotAction_mul P b v w lam

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstract_dotAction_add_weylVector [Invertible (2 : R)] (w : P.weylGroup) (lam : M) :
    dotAction P b w lam + weylVector P b = w • (lam + weylVector P b) :=
  dotAction_add_weylVector P b w lam

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstract_dotAction_mul_sub [Invertible (2 : R)]
    (w s : P.weylGroup) (lam α : M) (m : ℕ)
    (hs : dotAction P b s lam = lam - m • α) :
    dotAction P b (w * s) lam = dotAction P b w lam - m • (w • α) := by
  have h1 : dotAction P b (w * s) lam + weylVector P b =
      (dotAction P b w lam + weylVector P b) - m • (w • α) := by
    rw [dotAction_add_weylVector, mul_smul, ← dotAction_add_weylVector, hs,
      sub_add_eq_add_sub, smul_sub, ← dotAction_add_weylVector, smul_comm w m α]
  exact add_right_cancel (h1.trans (sub_add_eq_add_sub _ _ _).symm)

theorem abstract_sign_mul (v w : P.weylGroup) :
    weylSign P b (v * w) = weylSign P b v * weylSign P b w :=
  (weylSign P b).map_mul v w

theorem abstract_qMult_eq_sum [Invertible (2 : R)] [Fintype P.weylGroup] (lam mu : M) :
    kostantQMultiplicity P b lam mu =
      ∑ w ∈ weylAlternationSet P b lam mu,
        (weylSign P b w : ℤ) • kostantQPartition P b (dotAction P b w lam - mu) :=
  kostantQMultiplicity_eq_sum_weylAlternationSet P b lam mu

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstract_add_isKostantPartition {ν₁ ν₂ : M} {c₁ c₂ : ι → ℕ}
    (h₁ : IsKostantPartition P b ν₁ c₁) (h₂ : IsKostantPartition P b ν₂ c₂) :
    IsKostantPartition P b (ν₁ + ν₂) (c₁ + c₂) := by
  rw [isKostantPartition_iff] at h₁ h₂ ⊢
  refine ⟨fun γ hγ ↦ ?_, ?_⟩
  · rw [Function.mem_support, Pi.add_apply] at hγ
    by_cases h1 : c₁ γ = 0
    · exact h₂.1 (Function.mem_support.mpr (by omega))
    · exact h₁.1 (Function.mem_support.mpr h1)
  · simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib, h₁.2, h₂.2]

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstract_nsmul_root_isKostantPartition {γ : ι} (hγ : γ ∈ posRootsFinset P b) (m : ℕ) :
    ∃ c, IsKostantPartition P b (m • P.root γ) c := by
  classical
  refine ⟨fun α ↦ if α = γ then m else 0, (isKostantPartition_iff P b _ _).mpr ⟨fun α hα ↦ ?_, ?_⟩⟩
  · have hαγ : α = γ := by_contra fun hne ↦ (Function.mem_support.mp hα) (by simp [hne])
    exact hαγ ▸ (mem_posRootsFinset P b γ).mp hγ
  · rw [Finset.sum_eq_single_of_mem γ hγ (fun α _ hne ↦ by simp [hne])]
    simp

theorem abstract_notMem_inversions_of_append_reduced {r : ℕ} (f : Fin r → ι)
    (hf_mem : ∀ k : Fin r, f k ∈ b.support) (L : List ℕ) (k : ℕ)
    (hLk : ∀ i ∈ L ++ [k], 1 ≤ i ∧ i ≤ r)
    (hred : (inversions P b ((L ++ [k]).map (abstractSimpleRefl P f)).prod).ncard =
      (L ++ [k]).length) :
    f ⟨k - 1, by have := hLk k (by simp); omega⟩ ∉
      inversions P b (L.map (abstractSimpleRefl P f)).prod := by
  have hk_mem : 1 ≤ k ∧ k ≤ r := hLk k (by simp)
  have hL_mem : ∀ i ∈ L, 1 ≤ i ∧ i ≤ r := fun i hi ↦ hLk i (List.mem_append_left _ hi)
  have hprod : ((L ++ [k]).map (abstractSimpleRefl P f)).prod =
      (L.map (abstractSimpleRefl P f)).prod *
        RootPairing.weylGroup.ofIdx P (f ⟨k - 1, by omega⟩) := by
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      abstractSimpleRefl_of_mem P f hk_mem.1 hk_mem.2]
  have hle : (inversions P b (L.map (abstractSimpleRefl P f)).prod).ncard ≤ L.length := by
    rw [abstract_wordProd_aux P b f hf_mem L hL_mem]
    have hle' := ncard_inversions_wordProd_le_length P b
      (L.attach.map fun x ↦
        ⟨f ⟨x.1 - 1, by have := hL_mem x.1 x.2; omega⟩,
          hf_mem ⟨x.1 - 1, by have := hL_mem x.1 x.2; omega⟩⟩)
    simpa using hle'
  have hpos : b.IsPos (f ⟨k - 1, by omega⟩) :=
    b.isPos_of_mem_support (hf_mem ⟨k - 1, by omega⟩)
  rw [← lt_ncard_inversions_mul_ofIdx_iff P b _ hpos, ← hprod, hred, List.length_append,
    List.length_singleton]
  omega

theorem abstract_length_mul_le (v w : P.weylGroup) :
    (inversions P b (v * w)).ncard ≤ (inversions P b v).ncard + (inversions P b w).ncard := by
  obtain ⟨lv, rfl, hlv⟩ := exists_wordProd_eq_and_length_eq_ncard_inversions P b v
  obtain ⟨lw, rfl, hlw⟩ := exists_wordProd_eq_and_length_eq_ncard_inversions P b w
  rw [← wordProd_append, ← hlv, ← hlw, ← List.length_append]
  exact ncard_inversions_wordProd_le_length P b (lv ++ lw)

omit [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstract_smul_root_ofIdx {r k : ℕ} (f : Fin r → ι) (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (w : P.weylGroup) :
    w • P.root (f ⟨k - 1, by omega⟩) =
      P.root (P.weylGroupToPerm w (f ⟨k - 1, by omega⟩)) :=
  P.weylGroup_apply_root w _

omit [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
theorem abstract_wordProd_smul_of_nonadj {r k : ℕ} (f : Fin r → ι) (g : ℕ → M)
    (hact : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r →
      abstractSimpleRefl P f i • g j =
        if j = i then -g i else if j + 1 = i ∨ i + 1 = j then g j + g i else g j)
    (hk1 : 1 ≤ k) (hkr : k ≤ r) (L : List ℕ)
    (hL_mem : ∀ x ∈ L, 2 ≤ x ∧ x + 1 ≤ r)
    (hL_pw : L.Pairwise (fun x y ↦ x + 1 < y ∨ y + 1 < x))
    (hkL : k ∉ L) :
    (L.map (abstractSimpleRefl P f)).prod • g k =
      g k + ∑ x ∈ L.toFinset.filter (fun x ↦ k + 1 = x ∨ x + 1 = k), g x := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha_mem : 2 ≤ a ∧ a + 1 ≤ r := hL_mem a List.mem_cons_self
    have hL_mem' : ∀ x ∈ L, 2 ≤ x ∧ x + 1 ≤ r :=
      fun x hx ↦ hL_mem x (List.mem_cons_of_mem a hx)
    have hpw_cons := List.pairwise_cons.mp hL_pw
    have hk_ne_a : k ≠ a := fun h ↦ hkL (h ▸ List.mem_cons_self)
    have hkL' : k ∉ L := fun h ↦ hkL (List.mem_cons_of_mem a h)
    have ha_notMem_L : a ∉ L := fun haL ↦ by
      have hnon := hpw_cons.1 a haL
      omega
    rw [List.map_cons, List.prod_cons, mul_smul, ih hL_mem' hpw_cons.2 hkL', smul_add,
      Finset.smul_sum, hact a k (by omega) (by omega) hk1 hkr]
    have hfix : ∀ x ∈ L.toFinset.filter (fun x ↦ k + 1 = x ∨ x + 1 = k),
        abstractSimpleRefl P f a • g x = g x := by
      intro x hx
      have hxL : x ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
      have hx_mem := hL_mem' x hxL
      have hnon := hpw_cons.1 x hxL
      rw [hact a x (by omega) (by omega) (by omega) (by omega)]
      have hxa : x ≠ a := by omega
      have hna : ¬ (x + 1 = a ∨ a + 1 = x) := by omega
      simp [hxa, hna]
    rw [Finset.sum_congr rfl hfix, List.toFinset_cons]
    by_cases hadj : k + 1 = a ∨ a + 1 = k
    · rw [ite_eq_right hk_ne_a, ite_eq_left hadj, Finset.filter_insert, ite_eq_left hadj,
        Finset.sum_insert (fun h ↦ ha_notMem_L (List.mem_toFinset.mp (Finset.mem_filter.mp h).1))]
      abel
    · rw [ite_eq_right hk_ne_a, ite_eq_right hadj, Finset.filter_insert, ite_eq_right hadj]

end AbstractRootPairing

/-! ### Generic-field `sl (Fin (r + 1)) K` lemmas -/

section GenericField

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `k`-th simple-root index `(k, k + 1)` in `(specialLinearDiagonalCartan r K).root`. -/
noncomputable def genIdx (r : ℕ) (K : Type*) [Field K] [CharZero K] (k : Fin r) :
    (specialLinearDiagonalCartan r K).root :=
  specialLinearRootEquivPairs r K
    ⟨(k.castSucc, k.succ), (Fin.castSucc_lt_succ (i := k)).ne⟩

theorem genIdx_def (r : ℕ) (K : Type*) [Field K] [CharZero K] (k : Fin r) :
    genIdx r K k =
      specialLinearRootEquivPairs r K
        ⟨(k.castSucc, k.succ), (Fin.castSucc_lt_succ (i := k)).ne⟩ := by
  rw [genIdx]

variable {K : Type*} [Field K] [CharZero K]

theorem genIdx_injective (r : ℕ) : Function.Injective (genIdx r K) := by
  intro k m hkm
  have h := (specialLinearRootEquivPairs r K).injective hkm
  exact Fin.castSucc_injective r (congrArg (fun x ↦ x.1.1) h)

theorem root_genIdx (r : ℕ) (k : Fin r) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root (genIdx r K k) =
      specialLinearEpsilon r K k.castSucc - specialLinearEpsilon r K k.succ := by
  rw [genIdx, IsKilling.rootSystem_root_apply, coe_specialLinearRootEquivPairs_apply]

theorem genIdx_mem_support (r : ℕ) (k : Fin r) :
    genIdx r K k ∈ (specialLinearKillingBase r K).support := by
  rw [← RootPairing.Base.height_eq_one_iff, genIdx, height_specialLinearRootEquivPairs]
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

theorem mem_support_genBase_iff {r : ℕ} {α : (specialLinearDiagonalCartan r K).root} :
    α ∈ (specialLinearKillingBase r K).support ↔ ∃ k : Fin r, α = genIdx r K k := by
  constructor
  · intro hα
    rw [← RootPairing.Base.height_eq_one_iff] at hα
    obtain ⟨p, rfl⟩ := (specialLinearRootEquivPairs r K).surjective α
    rw [height_specialLinearRootEquivPairs] at hα
    have hp1 : (p.1.1 : ℕ) < r := by have := p.1.2.isLt; omega
    have hp2 : (p.1.2 : ℕ) = (p.1.1 : ℕ) + 1 := by omega
    refine ⟨⟨p.1.1, hp1⟩, ?_⟩
    rw [genIdx]
    congr 1
    apply Subtype.ext
    exact Prod.ext rfl (Fin.ext hp2)
  · rintro ⟨k, rfl⟩
    exact genIdx_mem_support r k

theorem support_genBase_eq (r : ℕ) :
    (specialLinearKillingBase r K).support =
      Finset.univ.map ⟨genIdx r K, genIdx_injective r⟩ := by
  ext α
  rw [mem_support_genBase_iff]
  simp [eq_comm]

theorem genSimpleRootNat_eq_root {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    specialLinearSimpleRootNat r K i =
      (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
        (genIdx r K ⟨i - 1, by omega⟩) := by
  rw [specialLinearSimpleRootNat_of_mem r K hi1 hir, specialLinearSimpleRoot_eq, root_genIdx]

theorem gen_coeff_eq_zero (r : ℕ) (c : ℕ → K)
    (hsum : ∑ k ∈ Finset.Icc 1 r, c k • specialLinearSimpleRootNat r K k = 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ r) : c k = 0 := by
  classical
  let P := IsKilling.rootSystem (specialLinearDiagonalCartan r K)
  let b := specialLinearKillingBase r K
  let d : (specialLinearDiagonalCartan r K).root → K := fun α ↦
    ∑ m : Fin r, if α = genIdx r K m then c ((m : ℕ) + 1) else 0
  have hd_supp : ∀ α, d α ≠ 0 → α ∈ b.support := by
    intro α hα
    by_contra hnot
    apply hα
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    split_ifs with heq
    · exact absurd (heq ▸ genIdx_mem_support r m) hnot
    · rfl
  have hd_val : ∀ m : Fin r, d (genIdx r K m) = c ((m : ℕ) + 1) := by
    intro m
    dsimp only [d]
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm
      rw [ite_eq_right]
      intro heq
      exact absurd (genIdx_injective r heq).symm hjm
    · simp
  have hsum_root : ∑ α ∈ b.support, d α • P.root α = 0 := by
    rw [show b = specialLinearKillingBase r K from rfl, support_genBase_eq, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hd_val]
    rw [← hsum]
    symm
    refine Finset.sum_bij (fun m hm ↦ ⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        rw [Finset.mem_Icc] at hm₁ hm₂
        have h' : m₁ - 1 = m₂ - 1 := Fin.ext_iff.mp h
        omega)
      (fun m _ ↦ ⟨(m : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩, by apply Fin.ext; simp⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_Icc] at hm
    have hidx : (⟨m - 1, by omega⟩ : Fin r).val + 1 = m := by change m - 1 + 1 = m; omega
    rw [hidx, genSimpleRootNat_eq_root hm.1 hm.2]
  have hlin := b.linearIndepOn_root
  rw [linearIndepOn_iff] at hlin
  let l : (specialLinearDiagonalCartan r K).root →₀ K := Finsupp.onFinset b.support d hd_supp
  have hl_supp : (l.support : Set (specialLinearDiagonalCartan r K).root) ⊆
      (b.support : Set (specialLinearDiagonalCartan r K).root) :=
    fun α hα ↦ hd_supp α (by simpa [l] using hα)
  have hl_sum : Finsupp.linearCombination K P.root l = 0 := by
    rw [Finsupp.linearCombination_apply]
    change l.sum (fun α a ↦ a • P.root α) = 0
    rw [Finsupp.sum_of_support_subset _ (fun α hα ↦ hl_supp hα) _ (fun α _ ↦ by simp)]
    simpa [l] using hsum_root
  have hl_zero : l = 0 := hlin l hl_supp hl_sum
  have hmk : l (genIdx r K ⟨k - 1, by omega⟩) = 0 := by rw [hl_zero]; rfl
  rw [Finsupp.onFinset_apply, hd_val] at hmk
  have hkk : (⟨k - 1, by omega⟩ : Fin r).val + 1 = k := by change k - 1 + 1 = k; omega
  rwa [hkk] at hmk

private lemma gen_coroot'_pair {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2}) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).coroot'
        (genIdx r K ⟨k - 1, by omega⟩)
        ((IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
          (specialLinearRootEquivPairs r K p)) =
      ((if (p.1.1 : ℕ) = k - 1 then (1 : K) else 0) -
        (if (p.1.1 : ℕ) = k then 1 else 0)) -
      ((if (p.1.2 : ℕ) = k - 1 then (1 : K) else 0) -
        (if (p.1.2 : ℕ) = k then 1 else 0)) := by
  rw [RootPairing.root_coroot'_eq_pairing, genIdx, pairing_specialLinearRootEquivPairs]
  have hcast : ∀ x : Fin (r + 1),
      (x = (⟨k - 1, by omega⟩ : Fin r).castSucc) ↔ (x : ℕ) = k - 1 := by
    intro x; simp [Fin.ext_iff]
  have hsucc : ∀ x : Fin (r + 1),
      (x = (⟨k - 1, by omega⟩ : Fin r).succ) ↔ (x : ℕ) = k := by
    intro x
    rw [Fin.ext_iff, Fin.val_succ]
    change (x : ℕ) = k - 1 + 1 ↔ (x : ℕ) = k
    omega
  simp only [hcast, hsucc]

theorem gen_coroot'_simple {r k j : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).coroot'
        (genIdx r K ⟨k - 1, by omega⟩) (specialLinearSimpleRootNat r K j) =
      if j = k then (2 : K) else if j + 1 = k ∨ k + 1 = j then (-1 : K) else 0 := by
  let pj : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2} :=
    ⟨((⟨j - 1, by omega⟩ : Fin r).castSucc, (⟨j - 1, by omega⟩ : Fin r).succ),
      (Fin.castSucc_lt_succ (i := (⟨j - 1, by omega⟩ : Fin r))).ne⟩
  have hroot : specialLinearSimpleRootNat r K j =
      (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
        (specialLinearRootEquivPairs r K pj) := genSimpleRootNat_eq_root hj1 hjr
  rw [hroot, gen_coroot'_pair hk1 hkr pj]
  change ((if j - 1 = k - 1 then (1 : K) else 0) - (if j - 1 = k then 1 else 0)) -
      ((if j - 1 + 1 = k - 1 then (1 : K) else 0) - (if j - 1 + 1 = k then 1 else 0)) =
    if j = k then (2 : K) else if j + 1 = k ∨ k + 1 = j then (-1 : K) else 0
  clear hroot pj
  have hsub1 : j - 1 + 1 = k - 1 ↔ j = k - 1 := by omega
  have hsub2 : j - 1 + 1 = k ↔ j = k := by omega
  simp only [hsub1, hsub2]
  by_cases hjk : j = k
  · subst hjk
    have ha : j - 1 ≠ j := by omega
    have hb : j ≠ j - 1 := by omega
    simp [ha, hb]; norm_num
  · by_cases hj1k : j + 1 = k
    · subst hj1k
      have h1 : j - 1 ≠ j := by omega
      have h2 : j - 1 ≠ j + 1 := by omega
      have h3 : j + 1 - 1 = j := by omega
      simp [h1, h2, h3]
    · by_cases hk1j : k + 1 = j
      · subst hk1j
        have h1 : k + 1 - 1 = k := by omega
        have h2 : k ≠ k - 1 := by omega
        have h3 : k + 1 ≠ k - 1 := by omega
        have h5 : k + 1 + 1 ≠ k := by omega
        simp [h1, h2, h3, h5]
      · have h11 : j - 1 ≠ k - 1 := by omega
        have h12 : j - 1 ≠ k := by omega
        have h21 : j ≠ k - 1 := by omega
        simp [hjk, hj1k, hk1j, h11, h12, h21]

theorem gen_coroot'_highestRoot {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).coroot'
        (genIdx r K ⟨k - 1, by omega⟩) (specialLinearRootSubset r K (Finset.Icc 1 r)) =
      if r = 1 then (2 : K) else if k = 1 ∨ k = r then 1 else 0 := by
  have hr1 : 1 ≤ r := hk1.trans hkr
  have hneq : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := fun h ↦ by
    have h' : (0 : ℕ) = r := Fin.ext_iff.mp h; omega
  let p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2} :=
    ⟨(⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩), hneq⟩
  have hsub := specialLinearRootSubset_Icc r K le_rfl hr1 le_rfl
  rw [hsub, gen_coroot'_pair hk1 hkr p]
  change ((if (0 : ℕ) = k - 1 then (1 : K) else 0) - (if (0 : ℕ) = k then 1 else 0)) -
      ((if r = k - 1 then (1 : K) else 0) - (if r = k then 1 else 0)) =
    if r = 1 then (2 : K) else if k = 1 ∨ k = r then 1 else 0
  clear hsub p hneq
  have hk0 : (0 : ℕ) = k - 1 ↔ k = 1 := by omega
  have hr0 : (0 : ℕ) ≠ k := by omega
  have hrkm1 : r ≠ k - 1 := by omega
  simp only [hk0, hr0, hrkm1, ↓reduceIte]
  by_cases hr_eq : r = 1
  · subst hr_eq; have hk_eq : k = 1 := by omega
    subst hk_eq; norm_num
  · by_cases hk1_eq : k = 1
    · subst hk1_eq; simp [hr_eq]
    · by_cases hkr_eq : k = r
      · subst hkr_eq; simp [hr_eq]
      · simp [hr_eq, hk1_eq, hkr_eq, Ne.symm hkr_eq]

theorem gen_isOrthogonal {r i j : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) (hnon : i + 1 < j ∨ j + 1 < i) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).IsOrthogonal
      (genIdx r K ⟨i - 1, by omega⟩) (genIdx r K ⟨j - 1, by omega⟩) := by
  rw [RootPairing.IsOrthogonal, genIdx, genIdx,
    pairing_specialLinearRootEquivPairs, pairing_specialLinearRootEquivPairs]
  have h11 : (i - 1 : ℕ) ≠ j - 1 := by omega
  have h12 : (i - 1 : ℕ) ≠ j := by omega
  have h21 : i ≠ j - 1 := by omega
  have h22 : i ≠ j := by omega
  have hj_eq : j - 1 + 1 = j := by omega
  have hi_eq : i - 1 + 1 = i := by omega
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  change (((if i - 1 = j - 1 then (1 : K) else 0) - (if i - 1 = j - 1 + 1 then 1 else 0)) -
      ((if i - 1 + 1 = j - 1 then 1 else 0) - (if i - 1 + 1 = j - 1 + 1 then 1 else 0)) = 0) ∧
    (((if j - 1 = i - 1 then (1 : K) else 0) - (if j - 1 = i - 1 + 1 then 1 else 0)) -
      ((if j - 1 + 1 = i - 1 then 1 else 0) - (if j - 1 + 1 = i - 1 + 1 then 1 else 0)) = 0)
  simp only [hi_eq, hj_eq]
  exact ⟨by simp [h11, h12, h21, h22], by simp [Ne.symm h11, Ne.symm h12, Ne.symm h21, Ne.symm h22]⟩

theorem gen_smul_simple {r i j : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    abstractSimpleRefl (IsKilling.rootSystem (specialLinearDiagonalCartan r K))
      (genIdx r K) i • specialLinearSimpleRootNat r K j =
      if j = i then -specialLinearSimpleRootNat r K i
      else if j + 1 = i ∨ i + 1 = j then
        specialLinearSimpleRootNat r K j + specialLinearSimpleRootNat r K i
      else specialLinearSimpleRootNat r K j := by
  rw [abstractSimpleRefl_of_mem _ _ hi1 hir, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul]
  nth_rw 1 [genSimpleRootNat_eq_root hj1 hjr]
  rw [RootPairing.reflection_apply, ← genSimpleRootNat_eq_root hj1 hjr,
    ← genSimpleRootNat_eq_root hi1 hir, gen_coroot'_simple hi1 hir hj1 hjr]
  split_ifs with hij hadj
  · subst hij; simp only [two_smul]; abel
  · simp only [neg_smul, one_smul, sub_neg_eq_add]
  · simp

theorem gen_dotAction_simpleRefl {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r)
    (lam : Module.Dual K (specialLinearDiagonalCartan r K)) :
    dotAction (IsKilling.rootSystem (specialLinearDiagonalCartan r K))
      (specialLinearKillingBase r K)
      (abstractSimpleRefl (IsKilling.rootSystem (specialLinearDiagonalCartan r K))
        (genIdx r K) i) lam =
      lam - ((IsKilling.rootSystem (specialLinearDiagonalCartan r K)).coroot'
        (genIdx r K ⟨i - 1, by omega⟩) lam + 1) • specialLinearSimpleRootNat r K i := by
  have hisup := genIdx_mem_support (K := K) r ⟨i - 1, by omega⟩
  rw [abstractSimpleRefl_of_mem _ _ hi1 hir, dotAction_ofIdx _ _ hisup,
    genSimpleRootNat_eq_root hi1 hir]

theorem gen_coroot'_highestRoot_sub_sum {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 r) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).coroot'
        (genIdx r K ⟨k - 1, by omega⟩)
        (specialLinearRootSubset r K (Finset.Icc 1 r) - specialLinearRootSubset r K S) =
      (if r = 1 then (2 : K) else if k = 1 ∨ k = r then 1 else 0) -
        ((if k ∈ S then (2 : K) else 0) -
          (if k - 1 ∈ S then (1 : K) else 0) -
          (if k + 1 ∈ S then (1 : K) else 0)) := by
  rw [map_sub, gen_coroot'_highestRoot hk1 hkr, specialLinearRootSubset_def, map_sum]
  have hterm : ∀ m ∈ S, (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).coroot'
      (genIdx r K ⟨k - 1, by omega⟩) (specialLinearSimpleRootNat r K m) =
      (if m = k then (2 : K) else 0) - (if m = k - 1 then (1 : K) else 0) -
        (if m = k + 1 then (1 : K) else 0) := by
    intro m hm
    have hm_mem := Finset.mem_Icc.mp (hS hm)
    rw [gen_coroot'_simple hk1 hkr hm_mem.1 hm_mem.2]
    by_cases hmk : m = k
    · subst hmk; have hksub : m ≠ m - 1 := by omega
      simp [hksub]
    · by_cases hm1 : m + 1 = k
      · have hsub : m = k - 1 := by omega
        have hadd : m ≠ k + 1 := by omega
        subst hsub
        have h1 : k - 1 ≠ k := by omega
        have h2 : ¬ (k + 1 = k - 1) := by omega
        simp [h1, hm1, h2, hadd]
      · by_cases hm2 : k + 1 = m
        · have hsub : m ≠ k - 1 := by omega
          have hadd : m = k + 1 := by omega
          subst hadd; simp [hm1, hsub]
        · have hsub : m ≠ k - 1 := by omega
          have hadd : m ≠ k + 1 := by omega
          simp [hmk, hm1, hm2, hsub, hadd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq']

theorem gen_exists_Icc_of_mem_posRoots {r : ℕ}
    {γ : (specialLinearDiagonalCartan r K).root}
    (hγ : γ ∈ posRootsFinset (IsKilling.rootSystem (specialLinearDiagonalCartan r K))
      (specialLinearKillingBase r K)) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ r ∧
      (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root γ =
        specialLinearRootSubset r K (Finset.Icc a b) := by
  rw [mem_posRootsFinset, mem_posRoots] at hγ
  obtain ⟨p, rfl⟩ := (specialLinearRootEquivPairs r K).surjective γ
  rw [isPos_specialLinearRootEquivPairs_iff] at hγ
  refine ⟨(p.1.1 : ℕ) + 1, (p.1.2 : ℕ), by omega, hγ, Nat.lt_succ_iff.mp p.1.2.isLt, ?_⟩
  rw [specialLinearRootSubset_Icc r K (by omega) hγ (Nat.lt_succ_iff.mp p.1.2.isLt)]
  rfl

theorem gen_coeff_nonneg {r : ℕ} (d : ℕ → ℤ)
    {c : (specialLinearDiagonalCartan r K).root → ℕ}
    (hc : IsKostantPartition (IsKilling.rootSystem (specialLinearDiagonalCartan r K))
      (specialLinearKillingBase r K)
      (∑ k ∈ Finset.Icc 1 r, (d k : K) • specialLinearSimpleRootNat r K k) c)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) : 0 ≤ d k := by
  refine abstract_coeff_nonneg (IsKilling.rootSystem (specialLinearDiagonalCartan r K))
    (specialLinearKillingBase r K) (specialLinearSimpleRootNat r K)
    (fun c' hc' m hm1 hmr ↦ gen_coeff_eq_zero r c' hc' hm1 hmr)
    (fun γ hγ ↦ ?_) d hc hk1 hkr
  obtain ⟨a, b', ha, hab, hb, hγeq⟩ := gen_exists_Icc_of_mem_posRoots hγ
  refine ⟨fun m ↦ if m ∈ Finset.Icc a b' then 1 else 0, ?_⟩
  rw [hγeq, specialLinearRootSubset_def]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_smul, one_smul, zero_smul]
  symm
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

theorem gen_exists_isKostantPartition_of_natCoeffs {r : ℕ} (d : ℕ → ℕ) :
    ∃ c, IsKostantPartition (IsKilling.rootSystem (specialLinearDiagonalCartan r K))
      (specialLinearKillingBase r K)
      (∑ k ∈ Finset.Icc 1 r, (d k : K) • specialLinearSimpleRootNat r K k) c := by
  classical
  let P := IsKilling.rootSystem (specialLinearDiagonalCartan r K)
  let b := specialLinearKillingBase r K
  let c : (specialLinearDiagonalCartan r K).root → ℕ := fun γ ↦
    if h : ∃ k : Fin r, γ = genIdx r K k then d ((h.choose : ℕ) + 1) else 0
  have hc_pos : ∀ γ, c γ ≠ 0 → γ ∈ posRoots P b := by
    intro γ hγ
    dsimp [c] at hγ
    split_ifs at hγ with hex
    · rw [hex.choose_spec]
      exact support_subset_posRoots P b (genIdx_mem_support r _)
    · exact absurd rfl hγ
  have hsum : ∑ γ ∈ posRootsFinset P b, c γ • P.root γ =
      ∑ k ∈ Finset.Icc 1 r, (d k : K) • specialLinearSimpleRootNat r K k := by
    have hsub : Finset.univ.map ⟨genIdx r K, genIdx_injective r⟩ ⊆ posRootsFinset P b := by
      intro γ hγ
      rw [mem_posRootsFinset]
      refine support_subset_posRoots P b ?_
      rw [support_genBase_eq]
      exact hγ
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      symm
      refine Finset.sum_bij (fun k hk ↦ ⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          rw [Finset.mem_Icc] at hk₁ hk₂
          have h' : k₁ - 1 = k₂ - 1 := Fin.ext_iff.mp h
          omega)
        (fun m _ ↦ ⟨(m : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩, by apply Fin.ext; simp⟩)
        (fun k hk ↦ ?_)
      · rw [Finset.mem_Icc] at hk
        let m : Fin r := ⟨k - 1, by omega⟩
        have hcval : c (genIdx r K m) = d k := by
          dsimp [c]
          have hex : ∃ x : Fin r, genIdx r K m = genIdx r K x := ⟨m, rfl⟩
          rw [dite_eq_left hex]
          have hch : (hex.choose : Fin r) = m :=
            (genIdx_injective r hex.choose_spec).symm
          rw [hch]
          congr 1
          change k - 1 + 1 = k
          omega
        simp only [Function.Embedding.coeFn_mk]
        rw [hcval, genSimpleRootNat_eq_root hk.1 hk.2, Nat.cast_smul_eq_nsmul]
    · intro γ _ hγ
      dsimp [c]
      split_ifs with hex
      · exfalso
        exact hγ (Finset.mem_map.mpr ⟨hex.choose, Finset.mem_univ _, hex.choose_spec.symm⟩)
      · simp
  exact ⟨c, (isKostantPartition_iff P b _ c).mpr
    ⟨fun γ hγ ↦ hc_pos γ (Function.mem_support.mp hγ), hsum⟩⟩

theorem gen_wordProd_dotAction_highestRoot_of_nonadj {r : ℕ}
    (L : List ℕ) (hL_mem : ∀ x ∈ L, 2 ≤ x ∧ x + 1 ≤ r)
    (hL_pw : L.Pairwise (fun x y ↦ x + 1 < y ∨ y + 1 < x)) :
    dotAction (IsKilling.rootSystem (specialLinearDiagonalCartan r K))
      (specialLinearKillingBase r K)
      ((L.map (abstractSimpleRefl (IsKilling.rootSystem (specialLinearDiagonalCartan r K))
        (genIdx r K))).prod)
      (specialLinearRootSubset r K (Finset.Icc 1 r)) =
      specialLinearRootSubset r K (Finset.Icc 1 r) -
        specialLinearRootSubset r K L.toFinset := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha_mem : 2 ≤ a ∧ a + 1 ≤ r := hL_mem a List.mem_cons_self
    have hL_mem' : ∀ x ∈ L, 2 ≤ x ∧ x + 1 ≤ r :=
      fun x hx ↦ hL_mem x (List.mem_cons_of_mem a hx)
    have hpw_cons := List.pairwise_cons.mp hL_pw
    have ha_notMem_L : a ∉ L := fun haL ↦ by
      have hnon := hpw_cons.1 a haL
      omega
    have hS_sub : L.toFinset ⊆ Finset.Icc 1 r := by
      intro x hx
      have hx_mem := hL_mem' x (List.mem_toFinset.mp hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [List.map_cons, List.prod_cons, dotAction_mul, ih hL_mem' hpw_cons.2,
      gen_dotAction_simpleRefl (by omega) (by omega),
      gen_coroot'_highestRoot_sub_sum (by omega) (by omega) L.toFinset hS_sub]
    have hr_ne1 : r ≠ 1 := by omega
    have ha_ne1r : ¬ (a = 1 ∨ a = r) := by omega
    have ha_notS : a ∉ L.toFinset := by simpa using ha_notMem_L
    have ha_sub1 : a - 1 ∉ L.toFinset := fun h ↦ by
      have hnon := hpw_cons.1 (a - 1) (List.mem_toFinset.mp h)
      omega
    have ha_add1 : a + 1 ∉ L.toFinset := fun h ↦ by
      have hnon := hpw_cons.1 (a + 1) (List.mem_toFinset.mp h)
      omega
    simp only [hr_ne1, ha_ne1r, ha_notS, ha_sub1, ha_add1, ↓reduceIte, sub_zero, zero_add,
      one_smul, List.toFinset_cons]
    have hins : specialLinearRootSubset r K (insert a L.toFinset) =
        specialLinearSimpleRootNat r K a + specialLinearRootSubset r K L.toFinset := by
      rw [specialLinearRootSubset_def, specialLinearRootSubset_def, Finset.sum_insert ha_notS]
    rw [hins]
    abel

end GenericField

section WeylPermEquiv

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def genWeylGroupEquivPermAux {r : ℕ} (hr : 1 ≤ r) (K : Type*) [Field K]
    [CharZero K] [Algebra ℚ K] :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).weylGroup ≃*
      Equiv.Perm (Fin (r + 1)) :=
  (specialLinearKillingRootEquiv r hr K).weylGroupEquiv.symm.trans
    ((weylGroupBaseChangeEquiv K
      ((DynkinType.A r).rationalRootSystem (DynkinType.valid_A.mpr hr))
      ((DynkinType.A r).toLinearMap_rationalRootSystem (DynkinType.valid_A.mpr hr))).symm.trans
        (DynkinType.typeARationalWeylGroupEquiv r hr))

/-- Weyl group isomorphism $W \simeq \mathfrak{S}_{r+1}$ for `sl (Fin (r + 1)) K`. -/
noncomputable def genWeylGroupEquivPerm {r : ℕ} (hr : 1 ≤ r) (K : Type*) [Field K] [CharZero K]
    [Algebra ℚ K] :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).weylGroup ≃*
      Equiv.Perm (Fin (r + 1)) :=
  MulEquiv.ofBijective (genWeylGroupEquivPermAux hr K).toMonoidHom
    (genWeylGroupEquivPermAux hr K).bijective

end WeylPermEquiv

end Papers.arxiv_2603_20053
