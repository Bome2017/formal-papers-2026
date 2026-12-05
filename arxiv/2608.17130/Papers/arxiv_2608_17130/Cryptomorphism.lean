module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LorentzianSupport
public import PaperLib.Combinatorics.Polymatroid.Bases
public import PaperLib.Combinatorics.Polymatroid.Basic
public import Papers.arxiv_2608_17130.Defs

import PaperLib.Combinatorics.Polymatroid.BasePolymatroid

/-!
# M-Convex Sets, Polymatroid Cryptomorphism, Matroids, and Cages

This module formalizes Section 2.1 of Ari Pomeranz, *Caged Retractions of Polymatroids*
(`arXiv:2608.17130`): M-convex sets and the equivalence of `(SA)` and `(EA)`, discrete polymatroid
rank functions, the Herzog–Hibi cryptomorphism (`rankOfMConvex` / `mConvexOfRank`), matroid and
simplex examples, and $\kappa$-caged polymatroids.

## Main declarations

- `IsMConvexSetOfRank`, `IsMConvexSet`, `mConvexRank`, `WeakExchangeAxiom`,
  `isMConvexSet_iff_weakExchange`, `isMConvexSet_iff_isMConvex`.
- `IsPolymatroidRank`, `toPolymatroid`, `ofPolymatroid`, `polymatroidRankEquivPolymatroid`.
- `rankOfMConvex`, `mConvexOfRank`, `isPolymatroidRank_rankOfMConvex`,
  `isMConvexSet_mConvexOfRank`, `mConvexOfRank_rankOfMConvex`, `rankOfMConvex_mConvexOfRank`,
  `mConvexEquivPolymatroidRank`.
- `matroidToMConvex`, `isMConvexSet_matroidToMConvex`, `rankOfMConvex_matroidToMConvex`,
  `exists_matroid_of_le_one`, `isMConvexSetOfRank_simplex`, `matroidToMConvex_unif`.
- `IsCaged`, `IsCagedRank`, `isCagedRank_iff_singleton`, `isCaged_mConvexOfRank_iff`.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- `\label{def:m_convex_set}`: `IsMConvexSetOfRank`, `IsMConvexSet`, `mConvexRank`,
  `IsMConvexSet.exists_rank`.
- `\label{def:weak_exchange_axiom}`: `WeakExchangeAxiom`, `isMConvexSet_iff_weakExchange`,
  `isMConvexSet_iff_isMConvex`.
- Section 2.1, Polymatroid rank definition: `IsPolymatroidRank`, `toPolymatroid`, `ofPolymatroid`,
  `polymatroidRankEquivPolymatroid`.
- `\label{prop:M_convex_to_rank}`: `rankOfMConvex`, `mConvexOfRank`,
  `isPolymatroidRank_rankOfMConvex`, `isMConvexSet_mConvexOfRank`,
  `mConvexOfRank_rankOfMConvex`, `rankOfMConvex_mConvexOfRank`, `mConvexEquivPolymatroidRank`.
- `\label{example:matroids_are_polymatroids}` & simplex example: `matroidToMConvex`,
  `matroidToMConvex_eq_ofMatroid_bases`, `isMConvexSet_matroidToMConvex`,
  `rankOfMConvex_matroidToMConvex`, `exists_matroid_of_le_one`, `isMConvexSetOfRank_simplex`,
  `matroidToMConvex_unif`.
- `\label{def:caged_polymatroids}` & `\label{corollary:caged_polymatroids_rank}`: `IsCaged`,
  `IsCagedRank`, `isCaged_mConvexOfRank_iff`, `isCagedRank_iff_singleton`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function
open scoped BigOperators

/-! ### 1. M-Convex Sets and Weak Exchange `(EA)` -/

section MConvexAndPolymatroid

/-- An M-convex set of fixed rank `r` on `Fin n` satisfying the symmetric exchange axiom `(SA)`. -/
def IsMConvexSetOfRank (n r : ℕ) (J : Set (Fin n → ℕ)) : Prop :=
  J.Nonempty ∧ J ⊆ simplex n r ∧
    ∀ α ∈ J, ∀ β ∈ J, ∀ i : Fin n, α i < β i →
      ∃ j : Fin n, β j < α j ∧ elemExch α i j ∈ J ∧ elemExch β j i ∈ J

lemma isMConvexSetOfRank_def (n r : ℕ) (J : Set (Fin n → ℕ)) :
    IsMConvexSetOfRank n r J ↔
      J.Nonempty ∧ J ⊆ simplex n r ∧
        ∀ α ∈ J, ∀ β ∈ J, ∀ i : Fin n, α i < β i →
          ∃ j : Fin n, β j < α j ∧ elemExch α i j ∈ J ∧ elemExch β j i ∈ J := Iff.rfl

/-- An M-convex set on `Fin n`: a nonempty subset of `Fin n → ℕ` satisfying the symmetric exchange
axiom `(SA)`. -/
def IsMConvexSet {n : ℕ} (J : Set (Fin n → ℕ)) : Prop :=
  J.Nonempty ∧
    ∀ α ∈ J, ∀ β ∈ J, ∀ i : Fin n, α i < β i →
      ∃ j : Fin n, β j < α j ∧ elemExch α i j ∈ J ∧ elemExch β j i ∈ J

lemma isMConvexSet_def {n : ℕ} (J : Set (Fin n → ℕ)) :
    IsMConvexSet J ↔
      J.Nonempty ∧
        ∀ α ∈ J, ∀ β ∈ J, ∀ i : Fin n, α i < β i →
          ∃ j : Fin n, β j < α j ∧ elemExch α i j ∈ J ∧ elemExch β j i ∈ J := Iff.rfl

/-- The weak (asymmetric) exchange axiom `(EA)` on `Fin n → ℕ`. -/
def WeakExchangeAxiom {n : ℕ} (J : Set (Fin n → ℕ)) : Prop :=
  ∀ α ∈ J, ∀ β ∈ J, ∀ i : Fin n, α i < β i →
    ∃ j : Fin n, β j < α j ∧ elemExch α i j ∈ J

lemma weakExchangeAxiom_def {n : ℕ} (J : Set (Fin n → ℕ)) :
    WeakExchangeAxiom J ↔
      ∀ α ∈ J, ∀ β ∈ J, ∀ i : Fin n, α i < β i →
        ∃ j : Fin n, β j < α j ∧ elemExch α i j ∈ J := Iff.rfl

/-- A discrete polymatroid rank function `f : Finset (Fin n) → ℕ`: normalized, monotone, and
submodular. -/
def IsPolymatroidRank {n : ℕ} (f : Finset (Fin n) → ℕ) : Prop :=
  f ∅ = 0 ∧ Monotone f ∧ ∀ S T : Finset (Fin n), f (S ∪ T) + f (S ∩ T) ≤ f S + f T

lemma isPolymatroidRank_def {n : ℕ} (f : Finset (Fin n) → ℕ) :
    IsPolymatroidRank f ↔
      f ∅ = 0 ∧ Monotone f ∧ ∀ S T : Finset (Fin n), f (S ∪ T) + f (S ∩ T) ≤ f S + f T := Iff.rfl

/-- Rank function associated to a set of vectors `J ⊆ Fin n → ℕ`:
$f_J(A) = \sup_{\alpha \in J} \alpha(A)$. -/
noncomputable def rankOfMConvex {n : ℕ} (J : Set (Fin n → ℕ)) (A : Finset (Fin n)) : ℕ :=
  sSup ((fun α ↦ vecSum α A) '' J)

lemma rankOfMConvex_def {n : ℕ} (J : Set (Fin n → ℕ)) (A : Finset (Fin n)) :
    rankOfMConvex J A = sSup ((fun α ↦ vecSum α A) '' J) := by rfl

/-- Base set associated to a rank function `f : Finset (Fin n) → ℕ`:
$J_f = \{\alpha \in \mathbb{N}^n \mid (\forall S, \alpha(S) \le f(S)) \land \alpha([n]) = f([n])\}$.
-/
def mConvexOfRank {n : ℕ} (f : Finset (Fin n) → ℕ) : Set (Fin n → ℕ) :=
  {α | (∀ S : Finset (Fin n), vecSum α S ≤ f S) ∧ vecSum α Finset.univ = f Finset.univ}

lemma mConvexOfRank_def {n : ℕ} (f : Finset (Fin n) → ℕ) :
    mConvexOfRank f =
      {α | (∀ S : Finset (Fin n), vecSum α S ≤ f S) ∧
        vecSum α Finset.univ = f Finset.univ} := by rfl

@[simp] lemma mem_mConvexOfRank_iff {n : ℕ} {f : Finset (Fin n) → ℕ} {α : Fin n → ℕ} :
    α ∈ mConvexOfRank f ↔
      (∀ S : Finset (Fin n), vecSum α S ≤ f S) ∧ vecSum α Finset.univ = f Finset.univ := Iff.rfl

/-- Common rank $r$ of an M-convex set `J`, defined as $\sup_{\alpha \in J} |\alpha|$. -/
noncomputable def mConvexRank {n : ℕ} (J : Set (Fin n → ℕ)) : ℕ := sSup (vecSize '' J)

lemma mConvexRank_def {n : ℕ} (J : Set (Fin n → ℕ)) :
    mConvexRank J = sSup (vecSize '' J) := by rfl

/-- Construct a canonical `Polymatroid (Fin n)` with ground set `Set.univ` from a polymatroid
rank function `f : Finset (Fin n) → ℕ`. -/
noncomputable def toPolymatroid {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroidRank f) :
    Polymatroid (Fin n) := by
  classical
  exact Polymatroid.ofSetRank Set.univ Set.finite_univ (fun X ↦ f X.toFinset)
    (by simpa using hf.1)
    (fun X Y hXY _ ↦ hf.2.1 (Set.toFinset_mono hXY))
    (fun X Y _ _ ↦ by
      have hsub := hf.2.2 X.toFinset Y.toFinset
      rw [Set.toFinset_inter, Set.toFinset_union]
      omega)

@[simp] lemma toPolymatroid_ground {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroidRank f) :
    (toPolymatroid f hf).E = Set.univ := by rfl

@[simp] lemma toPolymatroid_rk {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroidRank f)
    (S : Finset (Fin n)) : (toPolymatroid f hf).rk (S : Set (Fin n)) = f S := by
  classical
  unfold toPolymatroid
  rw [Polymatroid.ofSetRank_rk]
  congr 1
  ext i
  simp

/-- Extract the finset rank function `Finset (Fin n) → ℕ` of a `Polymatroid (Fin n)`. -/
def ofPolymatroid {n : ℕ} (P : Polymatroid (Fin n)) : Finset (Fin n) → ℕ :=
  fun S ↦ P.rk (S : Set (Fin n))

lemma ofPolymatroid_def {n : ℕ} (P : Polymatroid (Fin n)) :
    ofPolymatroid P = fun S : Finset (Fin n) ↦ P.rk (S : Set (Fin n)) := by rfl

@[simp] lemma ofPolymatroid_apply {n : ℕ} (P : Polymatroid (Fin n)) (S : Finset (Fin n)) :
    ofPolymatroid P S = P.rk (S : Set (Fin n)) := by rfl

lemma isPolymatroidRank_ofPolymatroid {n : ℕ} (P : Polymatroid (Fin n)) :
    IsPolymatroidRank (ofPolymatroid P) := by
  refine ⟨by simp, fun S T hST ↦ P.rk_mono (Finset.coe_subset.mpr hST), fun S T ↦ ?_⟩
  have h := P.rk_submod (S : Set (Fin n)) (T : Set (Fin n))
  rw [ofPolymatroid_apply, ofPolymatroid_apply, ofPolymatroid_apply, ofPolymatroid_apply,
    Finset.coe_union, Finset.coe_inter]
  omega

@[simp] lemma ofPolymatroid_toPolymatroid {n : ℕ} (f : Finset (Fin n) → ℕ)
    (hf : IsPolymatroidRank f) : ofPolymatroid (toPolymatroid f hf) = f := by
  funext S; simp

lemma toPolymatroid_ofPolymatroid {n : ℕ} {P : Polymatroid (Fin n)} (hE : P.E = Set.univ) :
    toPolymatroid (ofPolymatroid P) (isPolymatroidRank_ofPolymatroid P) = P := by
  classical
  refine Polymatroid.ext hE.symm fun X _ ↦ ?_
  have hcoe : (X.toFinset : Set (Fin n)) = X := Set.coe_toFinset X
  rw [← hcoe, toPolymatroid_rk, ofPolymatroid_apply]

/-- Equivalence between polymatroid rank functions on `Fin n` and `Polymatroid (Fin n)` with ground
set `Set.univ`. -/
noncomputable def polymatroidRankEquivPolymatroid (n : ℕ) :
    {f : Finset (Fin n) → ℕ // IsPolymatroidRank f} ≃
      {P : Polymatroid (Fin n) // P.E = Set.univ} where
  toFun f := ⟨toPolymatroid f.1 f.2, toPolymatroid_ground f.1 f.2⟩
  invFun P := ⟨ofPolymatroid P.1, isPolymatroidRank_ofPolymatroid P.1⟩
  left_inv f := Subtype.ext (ofPolymatroid_toPolymatroid f.1 f.2)
  right_inv P := Subtype.ext (toPolymatroid_ofPolymatroid P.2)

/-- The base set `mConvexOfRank f` coincides with `(toPolymatroid f hf).bases`. -/
theorem mConvexOfRank_eq_toPolymatroid_bases {n : ℕ} (f : Finset (Fin n) → ℕ)
    (hf : IsPolymatroidRank f) :
    mConvexOfRank f = (toPolymatroid f hf).bases := by
  ext α
  rw [mem_mConvexOfRank_iff, Polymatroid.mem_bases_iff, Polymatroid.mem_discreteSet_iff_subset,
    Polymatroid.r_def]
  have hE : (toPolymatroid f hf).E = Set.univ := toPolymatroid_ground f hf
  have hfin : (toPolymatroid f hf).finite_ground.toFinset = Finset.univ := by ext i; simp
  have huniv : ((Finset.univ : Finset (Fin n)) : Set (Fin n)) = Set.univ := Finset.coe_univ
  have hrk : (toPolymatroid f hf).rk (toPolymatroid f hf).E = f Finset.univ := by
    rw [hE, ← huniv, toPolymatroid_rk]
  rw [hfin, hrk]
  constructor
  · rintro ⟨hle, heq⟩
    refine ⟨⟨fun e he ↦ (he (hE ▸ mem_univ e)).elim, fun S _ ↦ ?_⟩, ?_⟩
    · rw [toPolymatroid_rk]
      simpa only [vecSum_def] using hle S
    · simpa only [vecSum_def] using heq
  · rintro ⟨⟨_, hle⟩, heq⟩
    refine ⟨fun S ↦ ?_, ?_⟩
    · have hS := hle S (hE ▸ Set.subset_univ _)
      rw [toPolymatroid_rk] at hS
      simpa only [vecSum_def] using hS
    · simpa only [vecSum_def] using heq

private lemma toIntVec_elemExch {n : ℕ} {α : Fin n → ℕ} {i j : Fin n} (hj : 1 ≤ α j) :
    toIntVec (elemExch α i j) = BasePolymatroid.elemStep (toIntVec α) j i := by
  ext k
  rw [toIntVec_apply, elemExch_apply, BasePolymatroid.elemStep_apply, toIntVec_apply]
  by_cases hkj : k = j
  · subst hkj
    by_cases hki : k = i
    · subst hki; simp
    · simp only [hki, ↓reduceIte, add_zero]; omega
  · by_cases hki : k = i
    · subst hki; simp only [hkj, ↓reduceIte, tsub_zero]; omega
    · simp [hki, hkj]

private lemma toBasePolymatroid_of_rank {n : ℕ} (f : Finset (Fin n) → ℕ)
    (hf : IsPolymatroidRank f) :
    let P : BasePolymatroid (Fin n) :=
      BasePolymatroid.ofFinsetRank Finset.univ (fun S ↦ (f S : ℤ)) (by simp [hf.1])
        (fun X Y _ _ ↦ by have h := hf.2.2 X Y; omega)
    ∀ α : Fin n → ℕ, α ∈ mConvexOfRank f ↔ P.IsBase (toIntVec α) := by
  intro P α
  rw [mem_mConvexOfRank_iff, BasePolymatroid.isBase_def]
  simp only [P, BasePolymatroid.ofFinsetRank_E, Finset.mem_univ, not_true_eq_false,
    IsEmpty.forall_iff, Finset.subset_univ, BasePolymatroid.ofFinsetRank_rk, Finset.inter_univ,
    toIntVec_apply, vecSum_def]
  constructor
  · rintro ⟨hle, heq⟩
    refine ⟨fun _ ↦ trivial, fun S _ ↦ ?_, by exact_mod_cast heq⟩
    have hS := hle S
    exact_mod_cast hS
  · rintro ⟨_, hle, heq⟩
    refine ⟨fun S ↦ ?_, by exact_mod_cast heq⟩
    have hS := hle S trivial
    exact_mod_cast hS

/-- Every polymatroid rank function `f` defines an M-convex set `mConvexOfRank f`. -/
theorem isMConvexSet_mConvexOfRank {n : ℕ} {f : Finset (Fin n) → ℕ} (hf : IsPolymatroidRank f) :
    IsMConvexSet (mConvexOfRank f) := by
  have hne : (mConvexOfRank f).Nonempty := by
    rw [mConvexOfRank_eq_toPolymatroid_bases f hf]
    exact (toPolymatroid f hf).bases_nonempty
  refine ⟨hne, fun α hα β hβ i hi ↦ ?_⟩
  let P : BasePolymatroid (Fin n) :=
    BasePolymatroid.ofFinsetRank Finset.univ (fun S ↦ (f S : ℤ)) (by simp [hf.1])
      (fun X Y _ _ ↦ by have h := hf.2.2 X Y; omega)
  have hαB : toIntVec α ∈ P.basesFinset :=
    BasePolymatroid.mem_basesFinset_iff.mpr ((toBasePolymatroid_of_rank f hf α).mp hα)
  have hβB : toIntVec β ∈ P.basesFinset :=
    BasePolymatroid.mem_basesFinset_iff.mpr ((toBasePolymatroid_of_rank f hf β).mp hβ)
  have hlt : toIntVec α i < toIntVec β i := by simp [hi]
  obtain ⟨j, _, hjlt, hβstep, hαstep⟩ :=
    P.isBasePolymatroidSet_basesFinset.exchange (toIntVec β) hβB (toIntVec α) hαB i
      (Finset.mem_univ i) hlt
  have hjlt' : β j < α j := by simpa using hjlt
  refine ⟨j, hjlt', ?_, ?_⟩
  · rw [toBasePolymatroid_of_rank f hf, toIntVec_elemExch (by omega)]
    exact BasePolymatroid.mem_basesFinset_iff.mp hαstep
  · rw [toBasePolymatroid_of_rank f hf, toIntVec_elemExch (by omega)]
    exact BasePolymatroid.mem_basesFinset_iff.mp hβstep

private lemma weakExchange_vecSize_eq {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : WeakExchangeAxiom J)
    {α β : Fin n → ℕ} (hα : α ∈ J) (hβ : β ∈ J) : vecSize α = vecSize β := by
  have hle : ∀ {x y : Fin n → ℕ}, x ∈ J → y ∈ J → vecSize y ≤ vecSize x := fun {x y} hx hy ↦ by
    suffices h : ∀ d : ℕ, ∀ z ∈ J, (∑ k : Fin n, (y k - z k)) = d → vecSize y ≤ vecSize z from
      h (∑ k : Fin n, (y k - x k)) x hx rfl
    intro d
    induction d with
    | zero =>
      intro z _ hz0
      have hle' : ∀ k, y k ≤ z k := fun k ↦ by
        have h0 := Finset.sum_eq_zero_iff.mp hz0 k (Finset.mem_univ k)
        omega
      exact vecSize_mono hle'
    | succ d ih =>
      intro z hz hsum
      have hex : ∃ i : Fin n, z i < y i := by
        by_contra! hge
        have h0 : ∑ k : Fin n, (y k - z k) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ Nat.sub_eq_zero_of_le (hge k)
        omega
      obtain ⟨i, hi⟩ := hex
      obtain ⟨j, hj, hz'⟩ := hJ z hz y hy i hi
      have hij : i ≠ j := fun h ↦ by subst h; omega
      have hdiff : ∑ k : Fin n, (y k - elemExch z i j k) = d := by
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem] at hsum ⊢
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (y k - elemExch z i j k) =
            ∑ k ∈ (Finset.univ.erase i).erase j, (y k - z k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            rw [elemExch_apply_of_ne z hki hkj]
        rw [hrest, elemExch_apply_left z hij, elemExch_apply_right z hij]
        omega
      rw [← vecSize_elemExch (α := z) (i := i) (j := j) (by omega)]
      exact ih _ hz' hdiff
  exact le_antisymm (hle hβ hα) (hle hα hβ)

private lemma weakExchange_finite {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : WeakExchangeAxiom J) :
    J.Finite := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨α₀, hα₀⟩
  · exact finite_empty
  · exact (simplex_finite n (vecSize α₀)).subset fun α hα ↦
      mem_simplex_iff.mpr (weakExchange_vecSize_eq hJ hα hα₀)

private lemma rankOfMConvex_eq_sup'_of_finite {n : ℕ} {J : Set (Fin n → ℕ)}
    (hne : J.Nonempty) (hfin : J.Finite) (A : Finset (Fin n)) :
    rankOfMConvex J A = hfin.toFinset.sup' (hfin.toFinset_nonempty.mpr hne)
      (fun α ↦ vecSum α A) := by
  have hne' : (hfin.toFinset).Nonempty := hfin.toFinset_nonempty.mpr hne
  have hbdd : BddAbove ((fun α ↦ vecSum α A) '' J) := (hfin.image _).bddAbove
  refine le_antisymm ?_ ?_
  · rw [rankOfMConvex_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    exact Finset.le_sup' (fun β ↦ vecSum β A) (hfin.mem_toFinset.mpr hα)
  · obtain ⟨α, hα, hαeq⟩ := hfin.toFinset.exists_mem_eq_sup' hne' (fun β ↦ vecSum β A)
    rw [hαeq, rankOfMConvex_def]
    exact le_csSup hbdd ⟨α, hfin.mem_toFinset.mp hα, rfl⟩

private lemma isPolymatroidRank_of_weakExchange {n : ℕ} {J : Set (Fin n → ℕ)}
    (hne : J.Nonempty) (hJ : WeakExchangeAxiom J) :
    IsPolymatroidRank (rankOfMConvex J) := by
  have hfin : J.Finite := weakExchange_finite hJ
  have hBne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hsup : ∀ A, rankOfMConvex J A = hfin.toFinset.sup' hBne (fun α ↦ vecSum α A) :=
    rankOfMConvex_eq_sup'_of_finite hne hfin
  refine ⟨?_, fun S T hST ↦ ?_, fun S T ↦ ?_⟩
  · rw [hsup]; simp
  · rw [hsup, hsup]
    exact Finset.sup'_le hBne _ fun α hα ↦
      (vecSum_mono_set α hST).trans (Finset.le_sup' (fun β ↦ vecSum β T) hα)
  · rw [hsup, hsup, hsup, hsup]
    let B := hfin.toFinset
    obtain ⟨a, haB, haI⟩ := B.exists_mem_eq_sup' hBne (fun α ↦ vecSum α (S ∩ T))
    obtain ⟨b₀, hb₀B, hb₀U⟩ := B.exists_mem_eq_sup' hBne (fun α ↦ vecSum α (S ∪ T))
    let BU := B.filter fun b ↦ vecSum b (S ∪ T) = B.sup' hBne (fun α ↦ vecSum α (S ∪ T))
    have hBU : BU.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀B, hb₀U.symm⟩⟩
    obtain ⟨b, hbBU, hbmin⟩ :=
      BU.exists_min_image (fun b ↦ ∑ k : Fin n, ((b k : ℤ) - (a k : ℤ)).natAbs) hBU
    obtain ⟨hbB, hbU⟩ := Finset.mem_filter.mp hbBU
    have haJ : a ∈ J := hfin.mem_toFinset.mp haB
    have hbJ : b ∈ J := hfin.mem_toFinset.mp hbB
    have hbI : vecSum b (S ∩ T) = B.sup' hBne (fun α ↦ vecSum α (S ∩ T)) := by
      refine le_antisymm (Finset.le_sup' (fun α ↦ vecSum α (S ∩ T)) hbB) ?_
      rw [haI]
      by_contra! hlt
      rw [vecSum_def, vecSum_def] at hlt
      obtain ⟨i, hiST, hbi⟩ := Finset.exists_lt_of_sum_lt hlt
      have hiU : i ∈ S ∪ T := Finset.mem_union_left T (Finset.mem_inter.mp hiST).1
      obtain ⟨j, haj, hb'J⟩ := hJ b hbJ a haJ i hbi
      have hb'B : elemExch b i j ∈ B := hfin.mem_toFinset.mpr hb'J
      have hjU : j ∈ S ∪ T := by
        by_contra hjU
        have hle := Finset.le_sup' (fun α ↦ vecSum α (S ∪ T)) hb'B
        have hstep := vecSum_elemExch (α := b) (i := i) (j := j) (by omega) (S ∪ T)
        simp only [hjU, hiU, ↓reduceIte] at hstep
        omega
      have hb'BU : elemExch b i j ∈ BU := Finset.mem_filter.mpr ⟨hb'B, by
        have hstep := vecSum_elemExch (α := b) (i := i) (j := j) (by omega) (S ∪ T)
        simp only [hjU, hiU, ↓reduceIte] at hstep
        omega⟩
      have hmin := hbmin (elemExch b i j) hb'BU
      have hdec := l1Dist_elemExch hbi haj
      omega
    calc
      B.sup' hBne (fun α ↦ vecSum α (S ∪ T)) + B.sup' hBne (fun α ↦ vecSum α (S ∩ T))
          = vecSum b (S ∪ T) + vecSum b (S ∩ T) := by rw [← hbU, ← hbI]
      _ = vecSum b S + vecSum b T := vecSum_union_add_inter b S T
      _ ≤ B.sup' hBne (fun α ↦ vecSum α S) + B.sup' hBne (fun α ↦ vecSum α T) :=
          add_le_add (Finset.le_sup' (fun α ↦ vecSum α S) hbB)
            (Finset.le_sup' (fun α ↦ vecSum α T) hbB)

private lemma elemExch_trans_of_weakExchange {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : WeakExchangeAxiom J) {a : Fin n → ℕ} (ha : a ∈ J) {u v w : Fin n}
    (hv : 1 ≤ a v) (hw : 1 ≤ a w)
    (huv : elemExch a u v ∈ J) (hvw : elemExch a v w ∈ J) :
    elemExch a u w ∈ J := by
  by_cases huw : u = w
  · subst huw; simpa using ha
  by_cases huv_eq : u = v
  · subst huv_eq; exact hvw
  by_cases hvw_eq : v = w
  · subst hvw_eq; exact huv
  have hlt : elemExch a v w u < elemExch a u v u := by
    rw [elemExch_apply_of_ne a huv_eq huw, elemExch_apply_left a huv_eq]; omega
  obtain ⟨z, hzlt, hstep⟩ := hJ (elemExch a v w) hvw (elemExch a u v) huv u hlt
  have hzv : z = v := by
    by_contra hzv
    by_cases hzu : z = u
    · rw [hzu] at hzlt; omega
    by_cases hzw : z = w
    · rw [hzw, elemExch_apply_right a hvw_eq,
        elemExch_apply_of_ne a (Ne.symm huw) (Ne.symm hvw_eq)] at hzlt
      omega
    · rw [elemExch_apply_of_ne a hzv hzw, elemExch_apply_of_ne a hzu hzv] at hzlt
      omega
  rw [hzv] at hstep
  have heq : elemExch (elemExch a v w) u v = elemExch a u w := by
    ext k
    simp only [elemExch_apply]
    by_cases hkv : k = v
    · subst hkv; simp only [Ne.symm huv_eq, hvw_eq, ↓reduceIte]; omega
    · by_cases hku : k = u
      · subst hku; simp only [huv_eq, huw, ↓reduceIte]; omega
      · by_cases hkw : k = w
        · subst hkw; simp only [hku, hkv, ↓reduceIte]; omega
        · simp [hku, hkv, hkw]
  rwa [heq] at hstep

private lemma exists_crossing_elemExch_of_weakExchange {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : WeakExchangeAxiom J) (S : Finset (Fin n)) :
    ∀ m : ℕ, ∀ a ∈ J, ∀ b ∈ J,
      (∑ k : Fin n, ((a k : ℤ) - (b k : ℤ)).natAbs) = m →
      vecSum a S < vecSum b S →
      ∃ u ∈ S, ∃ v : Fin n, v ∉ S ∧ 1 ≤ a v ∧ elemExch a u v ∈ J := by
  intro m
  refine Nat.strongRecOn m fun m ih a ha b hb hm hlt ↦ ?_
  by_contra! hno
  rw [vecSum_def, vecSum_def] at hlt
  obtain ⟨u, huS, hau⟩ := Finset.exists_lt_of_sum_lt hlt
  obtain ⟨v, hbv, ha1J⟩ := hJ a ha b hb u hau
  have huv : u ≠ v := fun h ↦ by subst h; omega
  have hvS : v ∈ S := by
    by_contra hvNot
    exact hno u huS v hvNot (by omega) ha1J
  have ha1_sum : vecSum (elemExch a u v) S = vecSum a S := by
    have hstep := vecSum_elemExch (α := a) (i := u) (j := v) (by omega) S
    simp only [huS, hvS, ↓reduceIte] at hstep
    omega
  have hdec := l1Dist_elemExch hau hbv
  have ha1_lt : vecSum (elemExch a u v) S < vecSum b S := by
    rw [ha1_sum, vecSum_def, vecSum_def]
    exact hlt
  obtain ⟨p, hpS, q, hqS, ha1q, hcJ⟩ :=
    ih _ (by omega) (elemExch a u v) ha1J b hb rfl ha1_lt
  have hqu : q ≠ u := fun h ↦ hqS (h ▸ huS)
  have hqv : q ≠ v := fun h ↦ hqS (h ▸ hvS)
  have hqp : q ≠ p := fun h ↦ hqS (h ▸ hpS)
  have haq : 1 ≤ a q := by
    rwa [elemExch_apply_of_ne a hqu hqv] at ha1q
  by_cases hpv : p = v
  · subst hpv
    have heq : elemExch (elemExch a u p) p q = elemExch a u q := by
      ext k
      simp only [elemExch_apply]
      by_cases hkp : k = p
      · subst hkp; simp only [huv.symm, hqv.symm, ↓reduceIte]; omega
      · by_cases hku : k = u
        · subst hku; simp only [hkp, hqu.symm, ↓reduceIte]; omega
        · by_cases hkq : k = q
          · subst hkq; simp only [hku, hkp, ↓reduceIte]; omega
          · simp [hku, hkp, hkq]
    exact hno u huS q hqS haq (heq ▸ hcJ)
  · have hcv : elemExch (elemExch a u v) p q v < a v := by
      rw [elemExch_apply_of_ne _ (Ne.symm hpv) (Ne.symm hqv), elemExch_apply_right a huv]
      omega
    obtain ⟨w, haw, hstep⟩ := hJ _ hcJ a ha v hcv
    have hw_cases : w = u ∨ w = p := by
      by_contra hneither
      push Not at hneither
      obtain ⟨hwu, hwp⟩ := hneither
      have hcw : elemExch (elemExch a u v) p q w ≤ a w := by
        simp only [elemExch_apply, hwu, hwp, ↓reduceIte, add_zero]
        omega
      omega
    rcases hw_cases with rfl | rfl
    · have heq : elemExch (elemExch (elemExch a w v) p q) v w = elemExch a p q := by
        ext k
        simp only [elemExch_apply]
        by_cases hkw : k = w
        · subst hkw
          simp only [huv, hqu.symm, ↓reduceIte]
          by_cases h : k = p
          · subst h; simp only [↓reduceIte]; omega
          · simp only [h, ↓reduceIte]; omega
        · by_cases hkv : k = v
          · subst hkv; simp only [hkw, Ne.symm hpv, Ne.symm hqv, ↓reduceIte]; omega
          · by_cases hkp : k = p
            · subst hkp; simp only [hkw, hkv, hqp.symm, ↓reduceIte]; omega
            · by_cases hkq : k = q
              · subst hkq; simp only [hkw, hkv, hkp, ↓reduceIte]; omega
              · simp [hkw, hkv, hkp, hkq]
      exact hno p hpS q hqS haq (heq ▸ hstep)
    · have heq : elemExch (elemExch (elemExch a u v) w q) v w = elemExch a u q := by
        ext k
        simp only [elemExch_apply]
        by_cases hkw : k = w
        · subst hkw
          simp only [hpv, hqp.symm, ↓reduceIte]
          by_cases h : k = u
          · subst h; simp only [↓reduceIte]; omega
          · simp only [h, ↓reduceIte]; omega
        · by_cases hkv : k = v
          · subst hkv; simp only [hkw, huv.symm, hqv.symm, ↓reduceIte]; omega
          · by_cases hku : k = u
            · subst hku; simp only [hkw, hkv, hqu.symm, ↓reduceIte]; omega
            · by_cases hkq : k = q
              · subst hkq; simp only [hkw, hkv, hku, ↓reduceIte]; omega
              · simp [hkw, hkv, hku, hkq]
      exact hno u huS q hqS haq (heq ▸ hstep)

private lemma mConvexOfRank_rankOfMConvex_of_weakExchange {n : ℕ} {J : Set (Fin n → ℕ)}
    (hne : J.Nonempty) (hJ : WeakExchangeAxiom J) :
    mConvexOfRank (rankOfMConvex J) = J := by
  classical
  have hf : IsPolymatroidRank (rankOfMConvex J) := isPolymatroidRank_of_weakExchange hne hJ
  have hfin : J.Finite := weakExchange_finite hJ
  have hBne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hsup : ∀ A, rankOfMConvex J A = hfin.toFinset.sup' hBne (fun α ↦ vecSum α A) :=
    rankOfMConvex_eq_sup'_of_finite hne hfin
  have hsub : J ⊆ mConvexOfRank (rankOfMConvex J) := fun a ha ↦ by
    refine ⟨fun S ↦ ?_, ?_⟩
    · rw [hsup]
      exact Finset.le_sup' (fun β ↦ vecSum β S) (hfin.mem_toFinset.mpr ha)
    · rw [hsup]
      refine le_antisymm
        (Finset.le_sup' (fun β ↦ vecSum β Finset.univ) (hfin.mem_toFinset.mpr ha))
        (Finset.sup'_le hBne _ fun b hb ↦ ?_)
      rw [vecSize_eq_vecSum_univ, vecSize_eq_vecSum_univ]
      exact (weakExchange_vecSize_eq hJ (hfin.mem_toFinset.mp hb) ha).le
  let P : BasePolymatroid (Fin n) :=
    BasePolymatroid.ofFinsetRank Finset.univ (fun S ↦ (rankOfMConvex J S : ℤ)) (by simp [hf.1])
      (fun X Y _ _ ↦ by have h := hf.2.2 X Y; omega)
  have hstep_mem : ∀ {a : Fin n → ℕ} (ha : a ∈ J) {i j : Fin n},
      1 ≤ a j → elemExch a i j ∈ mConvexOfRank (rankOfMConvex J) → elemExch a i j ∈ J := by
    intro a ha i j hj hstep
    by_cases hij : i = j
    · subst hij; simpa using ha
    let S : Finset (Fin n) :=
      Finset.univ.filter fun u : Fin n ↦ u = i ∨ (1 ≤ a u ∧ elemExch a i u ∈ J)
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩
    by_contra hijJ
    have hjS : j ∉ S := fun h ↦
      (Finset.mem_filter.mp h).2.elim (Ne.symm hij) fun ⟨_, hmem⟩ ↦ hijJ hmem
    have haBase : P.IsBase (toIntVec a) := (toBasePolymatroid_of_rank _ hf a).mp (hsub ha)
    have hstepBase : P.IsBase (BasePolymatroid.elemStep (toIntVec a) j i) := by
      rw [← toIntVec_elemExch hj]
      exact (toBasePolymatroid_of_rank _ hf _).mp hstep
    have hnt : ¬ P.IsTight (toIntVec a) S := fun ht ↦
      hjS (((BasePolymatroid.isBase_elemStep_iff haBase (Finset.mem_univ j)
        (Finset.mem_univ i)).mp hstepBase) S ht hiS)
    have haS_lt : vecSum a S < rankOfMConvex J S := by
      refine lt_of_le_of_ne ((hsub ha).1 S) fun heq ↦ hnt ⟨Finset.subset_univ S, ?_⟩
      simp only [P, BasePolymatroid.ofFinsetRank_rk, Finset.inter_univ, toIntVec_apply]
      rw [vecSum_def] at heq
      exact_mod_cast heq
    rw [hsup] at haS_lt
    obtain ⟨b, hbB, hbS⟩ := hfin.toFinset.exists_mem_eq_sup' hBne (fun c ↦ vecSum c S)
    rw [hbS] at haS_lt
    obtain ⟨u, huS, v, hvS, hav, huvJ⟩ :=
      exists_crossing_elemExch_of_weakExchange hJ S _ a ha b (hfin.mem_toFinset.mp hbB) rfl haS_lt
    have hv_in_S : v ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr ⟨hav, ?_⟩⟩
      rcases (Finset.mem_filter.mp huS).2 with rfl | ⟨hau, hiuJ⟩
      · exact huvJ
      · exact elemExch_trans_of_weakExchange hJ ha hau hav hiuJ huvJ
    exact hvS hv_in_S
  refine Subset.antisymm (fun x hx ↦ ?_) hsub
  obtain ⟨a, haB, hamin⟩ :=
    hfin.toFinset.exists_min_image (fun a ↦ ∑ k : Fin n, ((x k : ℤ) - (a k : ℤ)).natAbs) hBne
  have haJ : a ∈ J := hfin.mem_toFinset.mp haB
  by_cases hEq : x = a
  · exact hEq ▸ haJ
  · have hsum_eq : vecSize x = vecSize a := by
      rw [← vecSize_eq_vecSum_univ, ← vecSize_eq_vecSum_univ]
      exact hx.2.trans (hsub haJ).2.symm
    have hex_lt : ∃ i : Fin n, a i < x i := by
      by_contra! hle
      have hne' : ∃ k, x k < a k := by
        by_contra! hge
        exact hEq (funext fun k ↦ le_antisymm (hle k) (hge k))
      obtain ⟨k, hk⟩ := hne'
      have hlt := Finset.sum_lt_sum (fun m _ ↦ hle m) ⟨k, Finset.mem_univ k, hk⟩
      rw [← vecSize_def, ← vecSize_def] at hlt
      omega
    obtain ⟨i, hi⟩ := hex_lt
    obtain ⟨j, hj, ha'M, _⟩ := (isMConvexSet_mConvexOfRank hf).2 a (hsub haJ) x hx i hi
    have ha'J : elemExch a i j ∈ J := hstep_mem haJ (by omega) ha'M
    have hmin := hamin (elemExch a i j) (hfin.mem_toFinset.mpr ha'J)
    have hdec : ∑ k : Fin n, ((x k : ℤ) - (elemExch a i j k : ℤ)).natAbs + 2 =
        ∑ k : Fin n, ((x k : ℤ) - (a k : ℤ)).natAbs := by
      have h1 := l1Dist_elemExch hi hj
      have hsym : ∀ u v : Fin n → ℕ,
          ∑ k : Fin n, ((u k : ℤ) - (v k : ℤ)).natAbs =
            ∑ k : Fin n, ((v k : ℤ) - (u k : ℤ)).natAbs := fun u v ↦
        Finset.sum_congr rfl fun k _ ↦ by rw [← Int.natAbs_neg, neg_sub]
      rw [hsym x (elemExch a i j), hsym x a]
      exact h1
    omega

/-- **Equivalence of `(SA)` and `(EA)`**: a subset `J ⊆ Fin n → ℕ` is an M-convex set iff it is
nonempty and satisfies the weak exchange axiom `(EA)`. -/
theorem isMConvexSet_iff_weakExchange {n : ℕ} {J : Set (Fin n → ℕ)} :
    IsMConvexSet J ↔ J.Nonempty ∧ WeakExchangeAxiom J := by
  refine ⟨fun hJ ↦ ⟨hJ.1, fun α hα β hβ i hi ↦ ?_⟩, fun ⟨hne, hJ⟩ ↦ ?_⟩
  · obtain ⟨j, hj, h1, _⟩ := hJ.2 α hα β hβ i hi
    exact ⟨j, hj, h1⟩
  · have hEq := mConvexOfRank_rankOfMConvex_of_weakExchange hne hJ
    rw [← hEq]
    exact isMConvexSet_mConvexOfRank (isPolymatroidRank_of_weakExchange hne hJ)

/-- Every M-convex set is nonempty. -/
theorem IsMConvexSet.nonempty {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) : J.Nonempty :=
  (isMConvexSet_def J).mp hJ |>.1

/-- Symmetric exchange property extracted from `IsMConvexSet J`. -/
theorem IsMConvexSet.exchange {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {α β : Fin n → ℕ} (hα : α ∈ J) (hβ : β ∈ J) {i : Fin n} (hi : α i < β i) :
    ∃ j : Fin n, β j < α j ∧ elemExch α i j ∈ J ∧ elemExch β j i ∈ J :=
  (isMConvexSet_def J).mp hJ |>.2 α hα β hβ i hi

/-- Every M-convex set is finite. -/
theorem IsMConvexSet.finite {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) : J.Finite :=
  weakExchange_finite (isMConvexSet_iff_weakExchange.mp hJ).2

/-- All elements of an M-convex set have the same coordinate sum. -/
theorem IsMConvexSet.vecSize_eq {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {α β : Fin n → ℕ} (hα : α ∈ J) (hβ : β ∈ J) : vecSize α = vecSize β :=
  weakExchange_vecSize_eq (isMConvexSet_iff_weakExchange.mp hJ).2 hα hβ

/-- Every element of an M-convex set `J` has size `mConvexRank J`. -/
theorem IsMConvexSet.vecSize_eq_mConvexRank {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {α : Fin n → ℕ} (hα : α ∈ J) : vecSize α = mConvexRank J := by
  rw [mConvexRank_def]
  have hbdd : BddAbove (vecSize '' J) := (hJ.finite.image vecSize).bddAbove
  refine le_antisymm (le_csSup hbdd ⟨α, hα, rfl⟩) ?_
  refine csSup_le (hJ.1.image vecSize) ?_
  rintro _ ⟨β, hβ, rfl⟩
  exact (hJ.vecSize_eq hβ hα).le

/-- Every M-convex set has a unique rank `r = mConvexRank J` making it `IsMConvexSetOfRank n r J`.
-/
theorem IsMConvexSet.exists_rank {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) :
    ∃ r : ℕ, IsMConvexSetOfRank n r J :=
  ⟨mConvexRank J, hJ.1, fun _ hα ↦ mem_simplex_iff.mpr (hJ.vecSize_eq_mConvexRank hα), hJ.2⟩

lemma isMConvexSetOfRank_iff {n r : ℕ} {J : Set (Fin n → ℕ)} :
    IsMConvexSetOfRank n r J ↔ IsMConvexSet J ∧ mConvexRank J = r := by
  refine ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, ?_⟩, fun ⟨hJ, hr⟩ ↦ ?_⟩
  · obtain ⟨α, hα⟩ := h.1
    rw [← IsMConvexSet.vecSize_eq_mConvexRank ⟨h.1, h.2.2⟩ hα]
    exact mem_simplex_iff.mp (h.2.1 hα)
  · exact ⟨hJ.1, fun _ hα ↦ mem_simplex_iff.mpr (hr ▸ hJ.vecSize_eq_mConvexRank hα), hJ.2⟩

/-- Bridge between `IsMConvexSet` on `Fin n → ℕ` and `PaperLib`'s `IsMConvex` on
`Fin n →₀ ℕ`. -/
theorem isMConvexSet_iff_isMConvex {n : ℕ} {J : Set (Fin n → ℕ)} :
    IsMConvexSet J ↔ J.Nonempty ∧ IsMConvex (Finsupp.equivFunOnFinite.symm '' J) := by
  have himg : Finsupp.equivFunOnFinite.symm '' J = finsuppEquivFin.symm '' J := by
    ext a
    simp only [Set.mem_image, finsuppEquivFin_def]
    rfl
  rw [himg]
  constructor
  · intro hJ
    refine ⟨hJ.1, isMConvex_iff.mpr ?_⟩
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ i hbi
    have hlt : β i < α i := by simpa only [finsuppEquivFin_symm_apply] using hbi
    obtain ⟨j, hjlt, _, hα'⟩ := hJ.2 β hβ α hα i hlt
    refine ⟨j, by simpa only [finsuppEquivFin_symm_apply] using hjlt, ?_⟩
    have hstep : finsuppEquivFin.symm α - Finsupp.single i 1 + Finsupp.single j 1 =
        finsuppEquivFin.symm (elemExch α j i) := by
      ext k
      simp only [finsuppEquivFin_symm_apply, elemExch_apply, Finsupp.add_apply, Finsupp.tsub_apply,
        Finsupp.single_apply]
      by_cases hik : i = k
      · subst hik
        by_cases hjk : j = i
        · subst hjk; omega
        · simp only [Ne.symm hjk, ↓reduceIte, hjk]; omega
      · by_cases hjk : j = k
        · subst hjk; simp only [Ne.symm hik, ↓reduceIte, hik]; omega
        · simp [hik, hjk, Ne.symm hik, Ne.symm hjk]
    rw [hstep]
    exact Set.mem_image_of_mem _ hα'
  · rintro ⟨hne, hM⟩
    have hM' := isMConvex_iff.mp hM
    have hJfin : J.Finite := by
      obtain ⟨α₀, hα₀⟩ := hne
      refine (simplex_finite n (vecSize α₀)).subset fun α hα ↦ ?_
      have hdeg := hM.degree_eq ⟨α, hα, rfl⟩ ⟨α₀, hα₀, rfl⟩
      simpa [finsuppEquivFin_degree] using hdeg
    let R := hJfin.toFinset.sup' (hJfin.toFinset_nonempty.mpr hne) (fun α ↦ Finset.univ.sup α)
    let Jrev : Set (Fin n → ℕ) := (fun α k ↦ R - α k) '' J
    have hleR : ∀ α ∈ J, ∀ k : Fin n, α k ≤ R := fun α hα k ↦
      (Finset.le_sup (f := α) (Finset.mem_univ k)).trans
        (Finset.le_sup' (fun β : Fin n → ℕ ↦ Finset.univ.sup β) (hJfin.mem_toFinset.mpr hα))
    have hEA_rev : WeakExchangeAxiom Jrev := by
      rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ i hi
      have hαi := hleR α hα i; have hβi := hleR β hβ i
      have hbi : finsuppEquivFin.symm β i < finsuppEquivFin.symm α i := by
        simp only [finsuppEquivFin_symm_apply]
        simp only at hi
        omega
      obtain ⟨j, haj, hmem_c⟩ :=
        hM' (finsuppEquivFin.symm α) ⟨α, hα, rfl⟩ (finsuppEquivFin.symm β) ⟨β, hβ, rfl⟩ i hbi
      obtain ⟨γ, hγJ, hceq⟩ := hmem_c
      have hαj := hleR α hα j; have hβj := hleR β hβ j
      simp only [finsuppEquivFin_symm_apply] at haj hbi
      have hij : i ≠ j := fun h ↦ by subst h; omega
      have hjlt : (fun k ↦ R - β k) j < (fun k ↦ R - α k) j := by simp only; omega
      have h_eq : elemExch (fun k ↦ R - α k) i j = (fun k ↦ R - γ k) := by
        ext k
        have hk := congrArg (fun x : Fin n →₀ ℕ ↦ x k) hceq
        simp only [finsuppEquivFin_symm_apply, Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_apply] at hk
        rw [elemExch_apply]
        have hαk := hleR α hα k
        have hγk := hleR γ hγJ k
        by_cases hki : k = i
        · subst hki
          simp only [hij, hij.symm, ↓reduceIte, tsub_zero] at hk ⊢
          omega
        · by_cases hkj : k = j
          · subst hkj
            simp only [hij, hij.symm, ↓reduceIte, add_zero] at hk ⊢
            omega
          · simp only [hki, hkj, Ne.symm hki, Ne.symm hkj, ↓reduceIte, add_zero,
              tsub_zero] at hk ⊢
            omega
      exact ⟨j, hjlt, h_eq ▸ ⟨γ, hγJ, rfl⟩⟩
    have hSA_rev : IsMConvexSet Jrev := isMConvexSet_iff_weakExchange.mpr ⟨hne.image _, hEA_rev⟩
    refine ⟨hne, fun α hα β hβ i hi ↦ ?_⟩
    have hαi := hleR α hα i; have hβi := hleR β hβ i
    have hi' : (fun k ↦ R - β k) i < (fun k ↦ R - α k) i := by simp only; omega
    obtain ⟨j, hjlt, h1, h2⟩ := hSA_rev.2 _ ⟨β, hβ, rfl⟩ _ ⟨α, hα, rfl⟩ i hi'
    have hαj := hleR α hα j; have hβj := hleR β hβ j
    have hij : i ≠ j := fun h ↦ by subst h; simp only at hjlt; omega
    obtain ⟨β', hβ'J, hβ'eq⟩ := h1
    obtain ⟨α', hα'J, hα'eq⟩ := h2
    have hα'_eq : α' = elemExch α i j := by
      ext k
      have hk : R - α' k = elemExch (fun m ↦ R - α m) j i k := congrFun hα'eq k
      have hα'k := hleR α' hα'J k; have hαk := hleR α hα k
      rw [elemExch_apply] at hk ⊢
      by_cases hki : k = i
      · subst hki; simp only [hij, ↓reduceIte] at hk ⊢; omega
      · by_cases hkj : k = j
        · subst hkj; simp only [hij.symm, ↓reduceIte] at hk ⊢; omega
        · simp only [hki, hkj, ↓reduceIte] at hk ⊢; omega
    have hjlt' : β j < α j := by simp only at hjlt; omega
    have hβ'_eq : β' = elemExch β j i := by
      ext k
      have hk : R - β' k = elemExch (fun m ↦ R - β m) i j k := congrFun hβ'eq k
      have hβ'k := hleR β' hβ'J k; have hβk := hleR β hβ k
      rw [elemExch_apply] at hk ⊢
      by_cases hki : k = i
      · subst hki; simp only [hij, ↓reduceIte] at hk ⊢; omega
      · by_cases hkj : k = j
        · subst hkj; simp only [hij.symm, ↓reduceIte] at hk ⊢; omega
        · simp only [hki, hkj, ↓reduceIte] at hk ⊢; omega
    exact ⟨j, hjlt', hα'_eq ▸ hα'J, hβ'_eq ▸ hβ'J⟩

/-- Attainment of `rankOfMConvex J A`: for an M-convex set `J`, there exists `α ∈ J` with
`vecSum α A = rankOfMConvex J A`. -/
theorem exists_mem_vecSum_eq_rankOfMConvex {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (A : Finset (Fin n)) : ∃ α ∈ J, vecSum α A = rankOfMConvex J A := by
  have hfin := hJ.finite
  rw [rankOfMConvex_eq_sup'_of_finite hJ.1 hfin A]
  obtain ⟨α, hα, hEq⟩ := hfin.toFinset.exists_mem_eq_sup' (hfin.toFinset_nonempty.mpr hJ.1)
    (fun β ↦ vecSum β A)
  exact ⟨α, hfin.mem_toFinset.mp hα, hEq.symm⟩

/-- Upper bound for `rankOfMConvex J A`: every `α ∈ J` satisfies
`vecSum α A ≤ rankOfMConvex J A`. -/
theorem vecSum_le_rankOfMConvex {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {α : Fin n → ℕ} (hα : α ∈ J) (A : Finset (Fin n)) : vecSum α A ≤ rankOfMConvex J A := by
  have hfin := hJ.finite
  rw [rankOfMConvex_eq_sup'_of_finite hJ.1 hfin A]
  exact Finset.le_sup' (fun β ↦ vecSum β A) (hfin.mem_toFinset.mpr hα)

/-- **Proposition 2.3 (1)**: `rankOfMConvex J` is a polymatroid rank function for every M-convex
set `J`. -/
theorem isPolymatroidRank_rankOfMConvex {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) :
    IsPolymatroidRank (rankOfMConvex J) :=
  isPolymatroidRank_of_weakExchange hJ.1 (isMConvexSet_iff_weakExchange.mp hJ).2

/-- **Proposition 2.3 (3)**: `mConvexOfRank (rankOfMConvex J) = J` for every M-convex set `J`. -/
theorem mConvexOfRank_rankOfMConvex {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) :
    mConvexOfRank (rankOfMConvex J) = J :=
  mConvexOfRank_rankOfMConvex_of_weakExchange hJ.1 (isMConvexSet_iff_weakExchange.mp hJ).2

/-- **Proposition 2.3 (4)**: `rankOfMConvex (mConvexOfRank f) = f` for every polymatroid rank
function `f`. -/
theorem rankOfMConvex_mConvexOfRank {n : ℕ} {f : Finset (Fin n) → ℕ} (hf : IsPolymatroidRank f) :
    rankOfMConvex (mConvexOfRank f) = f := by
  funext A
  have hbases := mConvexOfRank_eq_toPolymatroid_bases f hf
  have hsub : (A : Set (Fin n)) ⊆ (toPolymatroid f hf).E := Set.subset_univ _
  have hrk := (toPolymatroid f hf).rk_eq_sSup_bases hsub
  have htofin : ((toPolymatroid f hf).finite_ground.subset hsub).toFinset = A := by
    ext i; simp
  rw [toPolymatroid_rk, htofin, ← hbases] at hrk
  simp only [rankOfMConvex_def, vecSum_def]
  exact hrk.symm

/-- **Proposition 2.3 (Bijection)**: equivalence between M-convex sets on `Fin n` and polymatroid
rank functions on `Fin n`. -/
noncomputable def mConvexEquivPolymatroidRank (n : ℕ) :
    {J : Set (Fin n → ℕ) // IsMConvexSet J} ≃
      {f : Finset (Fin n) → ℕ // IsPolymatroidRank f} where
  toFun J := ⟨rankOfMConvex J.1, isPolymatroidRank_rankOfMConvex J.2⟩
  invFun f := ⟨mConvexOfRank f.1, isMConvexSet_mConvexOfRank f.2⟩
  left_inv J := Subtype.ext (mConvexOfRank_rankOfMConvex J.2)
  right_inv f := Subtype.ext (rankOfMConvex_mConvexOfRank f.2)

@[simp] lemma mConvexEquivPolymatroidRank_apply {n : ℕ}
    (J : {J : Set (Fin n → ℕ) // IsMConvexSet J}) :
    (mConvexEquivPolymatroidRank n J).1 = rankOfMConvex J.1 := by rfl

@[simp] lemma mConvexEquivPolymatroidRank_symm_apply {n : ℕ}
    (f : {f : Finset (Fin n) → ℕ // IsPolymatroidRank f}) :
    ((mConvexEquivPolymatroidRank n).symm f).1 = mConvexOfRank f.1 := by rfl

end MConvexAndPolymatroid

/-! ### 2. Matroids, Discrete Simplices, and Caged Polymatroids -/

section ExamplesAndCages

/-- The M-convex set $J_M = \{\mathbf{1}_B \mid B \in \mathcal{B}(M)\} \subseteq \{0,1\}^n$
associated to a matroid `M` on `Fin n`. -/
def matroidToMConvex {n : ℕ} (M : Matroid (Fin n)) : Set (Fin n → ℕ) :=
  {α | ∃ B : Set (Fin n), M.IsBase B ∧ α = Set.indicator B 1}

lemma matroidToMConvex_def {n : ℕ} (M : Matroid (Fin n)) :
    matroidToMConvex M = {α | ∃ B : Set (Fin n), M.IsBase B ∧ α = Set.indicator B 1} := by rfl

@[simp] lemma mem_matroidToMConvex_iff {n : ℕ} {M : Matroid (Fin n)} {α : Fin n → ℕ} :
    α ∈ matroidToMConvex M ↔ ∃ B : Set (Fin n), M.IsBase B ∧ α = Set.indicator B 1 := Iff.rfl

/-- `matroidToMConvex M` equals `(Polymatroid.ofMatroid M).bases`. -/
theorem matroidToMConvex_eq_ofMatroid_bases {n : ℕ} (M : Matroid (Fin n)) :
    (Polymatroid.ofMatroid M).bases = matroidToMConvex M := by
  ext α
  rw [Polymatroid.ofMatroid_bases_iff, mem_matroidToMConvex_iff]
  rfl

/-- Every vector in `matroidToMConvex M` is `0`/`1`-valued (`α ≤ 1`). -/
lemma matroidToMConvex_le_one {n : ℕ} (M : Matroid (Fin n)) {α : Fin n → ℕ}
    (hα : α ∈ matroidToMConvex M) : α ≤ 1 := by
  rcases hα with ⟨B, _, rfl⟩
  intro i
  classical
  by_cases hi : i ∈ B <;> simp [Set.indicator, hi]

/-- **Example 2.4 (Forward)**: `matroidToMConvex M` is an M-convex set for every matroid `M` on
`Fin n`. -/
theorem isMConvexSet_matroidToMConvex {n : ℕ} (M : Matroid (Fin n)) :
    IsMConvexSet (matroidToMConvex M) := by
  classical
  let hP := Polymatroid.ofMatroid M
  have hf : IsPolymatroidRank (ofPolymatroid hP) := isPolymatroidRank_ofPolymatroid hP
  have hJ : matroidToMConvex M = mConvexOfRank (ofPolymatroid hP) := by
    rw [← matroidToMConvex_eq_ofMatroid_bases]
    ext α
    simp only [Polymatroid.mem_bases_iff, Polymatroid.mem_discreteSet_iff_subset,
      mem_mConvexOfRank_iff, ofPolymatroid_apply, vecSum_def, hP, Polymatroid.ofMatroid_ground,
      Polymatroid.ofMatroid_rk, Polymatroid.ofMatroid_r]
    constructor
    · rintro ⟨⟨hzero, hle⟩, htot⟩
      refine ⟨fun S ↦ ?_, ?_⟩
      · have hinter : (S : Set (Fin n)) ∩ M.E ⊆ M.E := Set.inter_subset_right
        have hsum_eq : ∑ i ∈ S, α i = ∑ i ∈ ((S : Set (Fin n)) ∩ M.E).toFinset, α i := by
          refine (Finset.sum_subset (fun i hi ↦ ?_) fun i hiS hiNot ↦ ?_).symm
          · exact Finset.mem_coe.mp ((Set.mem_toFinset.mp hi).1)
          · exact hzero i fun hiE ↦ hiNot (Set.mem_toFinset.mpr ⟨Finset.mem_coe.mpr hiS, hiE⟩)
        have hcoe : ((((S : Set (Fin n)) ∩ M.E).toFinset) : Set (Fin n)) =
            (S : Set (Fin n)) ∩ M.E :=
          Set.coe_toFinset _
        have hle' := hle ((S : Set (Fin n)) ∩ M.E).toFinset
          (by rw [hcoe]; exact hinter)
        rw [hcoe, M.rk_inter_ground] at hle'
        rwa [hsum_eq]
      · have hsum : ∑ k : Fin n, α k = ∑ k ∈ M.ground_finite.toFinset, α k :=
          (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
            hzero k (mt M.ground_finite.mem_toFinset.mpr hk)).symm
        rw [hsum, htot, ← M.rk_ground]
        have huniv : ((Finset.univ : Finset (Fin n)) : Set (Fin n)) = Set.univ := Finset.coe_univ
        rw [huniv, ← M.rk_inter_ground Set.univ, Set.univ_inter]
    · rintro ⟨hle, htot⟩
      have hzero : ∀ e ∉ M.E, α e = 0 := fun e he ↦ by
        have hle1 := hle {e}
        have hrk0 : M.rk ({e} : Set (Fin n)) = 0 := by
          rw [← M.rk_inter_ground, show ({e} : Set (Fin n)) ∩ M.E = ∅ by
            ext x; simp [he], M.rk_empty]
        rw [Finset.coe_singleton, hrk0, Finset.sum_singleton] at hle1
        exact Nat.le_zero.mp hle1
      refine ⟨⟨hzero, fun S _ ↦ hle S⟩, ?_⟩
      have hsum : ∑ k ∈ M.ground_finite.toFinset, α k = ∑ k : Fin n, α k :=
        Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
          hzero k (mt M.ground_finite.mem_toFinset.mpr hk)
      rw [hsum, htot, ← M.rk_ground]
      have huniv : ((Finset.univ : Finset (Fin n)) : Set (Fin n)) = Set.univ := Finset.coe_univ
      rw [huniv, ← M.rk_inter_ground Set.univ, Set.univ_inter]
  exact hJ ▸ isMConvexSet_mConvexOfRank hf

/-- **Example 2.4 (Rank)**: for a matroid `M` on `Fin n`, `rankOfMConvex (matroidToMConvex M)`
recovers the matroid rank function `M.rk`. -/
theorem rankOfMConvex_matroidToMConvex {n : ℕ} (M : Matroid (Fin n)) (S : Finset (Fin n)) :
    rankOfMConvex (matroidToMConvex M) S = M.rk (S : Set (Fin n)) := by
  let hP := Polymatroid.ofMatroid M
  have hsub : (S : Set (Fin n)) ∩ M.E ⊆ hP.E := Set.inter_subset_right
  have hrk := hP.rk_eq_sSup_bases hsub
  rw [matroidToMConvex_eq_ofMatroid_bases M] at hrk
  have htofin : ∀ α ∈ matroidToMConvex M,
      ∑ i ∈ (hP.finite_ground.subset hsub).toFinset, α i = vecSum α S := fun α hα ↦ by
    obtain ⟨B, hB, rfl⟩ := hα
    have hsubf : (hP.finite_ground.subset hsub).toFinset ⊆ S := fun i hi ↦
      ((hP.finite_ground.subset hsub).mem_toFinset.mp hi).1
    rw [vecSum_def]
    refine Finset.sum_subset hsubf fun i hiS hiNot ↦ ?_
    have hiE : i ∉ M.E := fun he ↦
      hiNot ((hP.finite_ground.subset hsub).mem_toFinset.mpr ⟨hiS, he⟩)
    exact Set.indicator_of_notMem (fun hiB ↦ hiE (hB.subset_ground hiB)) (1 : Fin n → ℕ)
  have himg : (fun α ↦ ∑ i ∈ (hP.finite_ground.subset hsub).toFinset, α i) '' matroidToMConvex M =
      (fun α ↦ vecSum α S) '' matroidToMConvex M := by
    ext k; constructor
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, (htofin α hα).symm⟩
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, htofin α hα⟩
  rw [rankOfMConvex_def, ← himg, ← hrk]
  simp [hP]

/-- **Example 2.4 (Converse)**: every M-convex set `J` contained in `{0, 1}^n` arises uniquely as
`matroidToMConvex M` for a matroid `M` on ground set `Set.univ`. -/
theorem exists_matroid_of_le_one {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (hle : ∀ α ∈ J, α ≤ 1) :
    ∃! M : Matroid (Fin n), M.E = Set.univ ∧ matroidToMConvex M = J := by
  let f := rankOfMConvex J
  have hf : IsPolymatroidRank f := isPolymatroidRank_rankOfMConvex hJ
  let P := toPolymatroid f hf
  have h1P : P.IsKPolymatroid 1 := fun i _ ↦ by
    rw [show ({i} : Set (Fin n)) = (({i} : Finset (Fin n)) : Set (Fin n)) by simp,
      show P.rk (({i} : Finset (Fin n)) : Set (Fin n)) = f {i} from toPolymatroid_rk f hf {i}]
    obtain ⟨α, hα, hαeq⟩ := exists_mem_vecSum_eq_rankOfMConvex hJ {i}
    change rankOfMConvex J {i} ≤ 1
    rw [← hαeq, vecSum_singleton]
    exact hle α hα i
  let M := P.toMatroid h1P
  have hME : M.E = Set.univ := rfl
  have hMJ : matroidToMConvex M = J := by
    rw [← matroidToMConvex_eq_ofMatroid_bases, Polymatroid.ofMatroid_toMatroid,
      ← mConvexOfRank_eq_toPolymatroid_bases f hf]
    exact mConvexOfRank_rankOfMConvex hJ
  refine ⟨M, ⟨hME, hMJ⟩, fun M' ⟨hM'E, hM'J⟩ ↦ ?_⟩
  have hof : Polymatroid.ofMatroid M' = Polymatroid.ofMatroid M :=
    Polymatroid.eq_of_bases_eq (by simp [hM'E, hME]) (by
      rw [matroidToMConvex_eq_ofMatroid_bases, matroidToMConvex_eq_ofMatroid_bases, hM'J, hMJ])
  have hto : ∀ {P₁ P₂ : Polymatroid (Fin n)} (h₁ : P₁.IsKPolymatroid 1) (h₂ : P₂.IsKPolymatroid 1),
      P₁ = P₂ → P₁.toMatroid h₁ = P₂.toMatroid h₂ := by rintro Q _ _ _ rfl; rfl
  rw [← Polymatroid.toMatroid_ofMatroid M', ← Polymatroid.toMatroid_ofMatroid M]
  exact hto _ _ hof

/-- **Example 2.5**: whenever `simplex n r` is nonempty (i.e. `r = 0 ∨ 0 < n`), it is an M-convex
set of rank `r`. -/
theorem isMConvexSetOfRank_simplex {n r : ℕ} (hne : (simplex n r).Nonempty) :
    IsMConvexSetOfRank n r (simplex n r) := by
  refine ⟨hne, Subset.rfl, fun α hα β hβ i hi ↦ ?_⟩
  have hα' : vecSize α = r := mem_simplex_iff.mp hα
  have hβ' : vecSize β = r := mem_simplex_iff.mp hβ
  have hsum : vecSize α = vecSize β := hα'.trans hβ'.symm
  have hex : ∃ j : Fin n, β j < α j := by
    by_contra! hle
    have hlt := Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, hi⟩
    rw [← vecSize_def, ← vecSize_def] at hlt
    omega
  obtain ⟨j, hj⟩ := hex
  exact ⟨j, hj, mem_simplex_iff.mpr ((vecSize_elemExch (by omega)).trans hα'),
    mem_simplex_iff.mpr ((vecSize_elemExch (by omega)).trans hβ')⟩

/-- **Example 2.5 (Uniform matroid)**: for `r ≤ n`, the M-convex set of the uniform matroid
$U_{r,n}$ is $\Delta_n^r \cap \{0, 1\}^n$. -/
theorem matroidToMConvex_unif {n r : ℕ} (hr : r ≤ n) :
    matroidToMConvex (Matroid.unif r n) = simplex n r ∩ {α | α ≤ 1} := by
  classical
  ext α
  simp only [mem_matroidToMConvex_iff, mem_inter_iff, mem_simplex_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hcard : B.encard = r := (Matroid.unif_isBase_iff hr).mp hB
    have hncard : B.ncard = r := by rw [Set.ncard, hcard]; simp
    refine ⟨?_, matroidToMConvex_le_one (Matroid.unif r n) ⟨B, hB, rfl⟩⟩
    have hsum : vecSize (Set.indicator B (1 : Fin n → ℕ)) = B.ncard := by
      rw [vecSize_def, Set.ncard_eq_toFinset_card' B]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun x ↦ x ∉ B),
          Set.indicator B (1 : Fin n → ℕ) i = 0 :=
        Finset.sum_eq_zero fun x hx ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hx).2 1
      have h1 : ∑ i ∈ Finset.univ.filter (· ∈ B), Set.indicator B (1 : Fin n → ℕ) i =
          (Finset.univ.filter (· ∈ B)).card := by
        rw [Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (Finset.mem_filter.mp hx).2 1]
        simp
      rw [h0, add_zero, h1]
      congr 1; ext x; simp
    rw [hsum, hncard]
  · rintro ⟨hsize, hle⟩
    let B : Set (Fin n) := {i | α i = 1}
    have hα_eq : α = Set.indicator B 1 := by
      ext i
      have hi : α i ≤ 1 := hle i
      by_cases h1 : α i = 1
      · simp [B, Set.indicator, h1]
      · have h0 : α i = 0 := by omega
        simp [B, Set.indicator, h0]
    have hcard : B.ncard = r := by
      rw [Set.ncard_eq_toFinset_card' B, ← hsize, vecSize_def]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ α i = 1)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ α i ≠ 1), α i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hle_i : α i ≤ 1 := hle i
          have hne_i := (Finset.mem_filter.mp hi).2
          omega
      have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ α i = 1), α i =
          (Finset.univ.filter (fun i ↦ α i = 1)).card := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2]
        simp
      rw [h0, add_zero, h1]
      congr 1; ext i; simp [B]
    refine ⟨B, (Matroid.unif_isBase_iff hr).mpr ?_, hα_eq⟩
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite B), hcard]

/-- **Definition 2.6**: a set `J ⊆ Fin n → ℕ` is $\kappa$-caged if every $\alpha \in J$ satisfies
$\alpha \le \kappa$. -/
def IsCaged {n : ℕ} (κ : Fin n → ℕ) (J : Set (Fin n → ℕ)) : Prop := ∀ α ∈ J, α ≤ κ

lemma isCaged_def {n : ℕ} (κ : Fin n → ℕ) (J : Set (Fin n → ℕ)) :
    IsCaged κ J ↔ ∀ α ∈ J, α ≤ κ := Iff.rfl

/-- Rank-function characterization of $\kappa$-caging: $f(S) \le \kappa(S)$ for all
$S \subseteq [n]$. -/
def IsCagedRank {n : ℕ} (κ : Fin n → ℕ) (f : Finset (Fin n) → ℕ) : Prop :=
  ∀ S : Finset (Fin n), f S ≤ vecSum κ S

lemma isCagedRank_def {n : ℕ} (κ : Fin n → ℕ) (f : Finset (Fin n) → ℕ) :
    IsCagedRank κ f ↔ ∀ S : Finset (Fin n), f S ≤ vecSum κ S := Iff.rfl

/-- **Corollary 2.7 (Singleton criterion)**: a polymatroid rank function `f` satisfies
`IsCagedRank κ f` iff `f {i} ≤ κ i` for all `i : Fin n`. -/
theorem isCagedRank_iff_singleton {n : ℕ} {κ : Fin n → ℕ} {f : Finset (Fin n) → ℕ}
    (hf : IsPolymatroidRank f) :
    IsCagedRank κ f ↔ ∀ i : Fin n, f {i} ≤ κ i := by
  refine ⟨fun h i ↦ by simpa using h {i}, fun h S ↦ ?_⟩
  induction S using Finset.induction_on with
  | empty => simp [hf.1]
  | @insert a s has ih =>
    have hsub := hf.2.2 {a} s
    have hinter : ({a} : Finset (Fin n)) ∩ s = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr has)
    rw [Finset.singleton_union, hinter, hf.1, add_zero] at hsub
    rw [vecSum_def, Finset.sum_insert has]
    have ha := h a
    rw [vecSum_def] at ih
    omega

/-- **Corollary 2.7**: for a polymatroid rank function `f`, `mConvexOfRank f` is $\kappa$-caged
iff `IsCagedRank κ f`. -/
theorem isCaged_mConvexOfRank_iff {n : ℕ} {κ : Fin n → ℕ} {f : Finset (Fin n) → ℕ}
    (hf : IsPolymatroidRank f) :
    IsCaged κ (mConvexOfRank f) ↔ IsCagedRank κ f := by
  constructor
  · intro h S
    have hJ : IsMConvexSet (mConvexOfRank f) := isMConvexSet_mConvexOfRank hf
    obtain ⟨α, hα, hαeq⟩ := exists_mem_vecSum_eq_rankOfMConvex hJ S
    rw [rankOfMConvex_mConvexOfRank hf] at hαeq
    rw [← hαeq]
    exact vecSum_mono_vec (h α hα) S
  · intro h α hα i
    have h1 := hα.1 {i}
    have h2 := h {i}
    simp only [vecSum_singleton] at h1 h2
    exact h1.trans h2

end ExamplesAndCages

end

end Papers.arxiv_2608_17130
