module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee, Abisek Dewan, Rajiv
   Mishra, "Even-Intersecting Families of Permutations", arXiv:2609.21645,
   https://arxiv.org/abs/2609.21645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_21645.Defs

import PaperLib.RepresentationTheory.Symmetric.Branching
import PaperLib.RepresentationTheory.Symmetric.CentralIdempotent
import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Cameron--Deza--Frankl Modular Bound and Character Sum Specializations

Formalizes the Cameron--Deza--Frankl (1987) modular upper bound for `L`-intersecting families of
permutations and its even-`n` and odd-`n` specializations cited in Section 1 of
*Even-Intersecting Families of Permutations* (`arXiv:2609.21645`, `main.tex` L171--200 and
L240--243).

## Main declarations

* `Papers.arxiv_2609_21645.IsLIntersecting`, `Papers.arxiv_2609_21645.maxLIntersecting`.
* `Papers.arxiv_2609_21645.isEvenIntersecting_iff_isLIntersecting`.
* `Papers.arxiv_2609_21645.cameron_deza_frankl_bound`: if `p` is prime, no element of `L` is
  congruent to `n` modulo `p`, and `L` occupies at most `s` residue classes modulo `p`, then
  `maxLIntersecting n L ≤ ∑_{λ ⊢ n, n - λ_1 ≤ s} (f^λ)^2`.
* `Papers.arxiv_2609_21645.maxEvenIntersecting_le_cdfCharSum`: for even `n`, taking `p > n`
  yields `M(n) ≤ cdfCharSum n`.
* `Papers.arxiv_2609_21645.standardCount_hookTwoPartition`,
  `Papers.arxiv_2609_21645.cdf_odd_sum_eq`, and
  `Papers.arxiv_2609_21645.maxEvenIntersecting_le_odd`: for odd `n`, `p = 2` gives `s = 1`, so
  `M(n) ≤ (f^{(n-1,1)})^2 + (f^{(n)})^2 = (n - 1)^2 + 1`.

## Source correspondence

Compiled `main.tex` (`arXiv:2609.21645`):
* `L171-L190`: `IsLIntersecting`, `maxLIntersecting`, `cameron_deza_frankl_bound`.
* `L191-L200` (`eq:CDF-even-bound`): `maxEvenIntersecting_le_cdfCharSum`.
* `L240-L243`: `standardCount_hookTwoPartition`, `cdf_odd_sum_eq`, `maxEvenIntersecting_le_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21645

open scoped Nat
open Finset Equiv TauCeti

/-! ### Part 1: `L`-Intersecting Families and Parity Specialization -/

section LIntersecting

/-- A family `F ⊆ S_n` is **`L`-intersecting** if `#(σ ∩ τ) ∈ L` for all distinct `σ, τ ∈ F`.
-/
def IsLIntersecting {n : ℕ} (L : Finset ℕ) (F : Finset (Perm (Fin n))) : Prop :=
  ∀ σ ∈ F, ∀ τ ∈ F, σ ≠ τ → #(permInter σ τ) ∈ L

/-- Definitional unfolding of `IsLIntersecting`. -/
theorem isLIntersecting_def {n : ℕ} (L : Finset ℕ) (F : Finset (Perm (Fin n))) :
    IsLIntersecting L F = (∀ σ ∈ F, ∀ τ ∈ F, σ ≠ τ → #(permInter σ τ) ∈ L) := (rfl)

@[simp, grind =]
theorem isLIntersecting_iff {n : ℕ} {L : Finset ℕ} {F : Finset (Perm (Fin n))} :
    IsLIntersecting L F ↔ ∀ σ ∈ F, ∀ τ ∈ F, σ ≠ τ → #(permInter σ τ) ∈ L := Iff.rfl

private theorem bddAbove_lIntersecting_cards (n : ℕ) (L : Finset ℕ) :
    BddAbove {k : ℕ | ∃ F : Finset (Perm (Fin n)), IsLIntersecting L F ∧ #F = k} :=
  ⟨Fintype.card (Perm (Fin n)), by rintro k ⟨F, _, rfl⟩; exact Finset.card_le_univ F⟩

/-- `m(n, L)`: maximum size of an `L`-intersecting family in `S_n`. -/
noncomputable def maxLIntersecting (n : ℕ) (L : Finset ℕ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Perm (Fin n)), IsLIntersecting L F ∧ #F = k}

/-- Definitional unfolding of `maxLIntersecting`. -/
theorem maxLIntersecting_def (n : ℕ) (L : Finset ℕ) :
    maxLIntersecting n L =
      sSup {k : ℕ | ∃ F : Finset (Perm (Fin n)), IsLIntersecting L F ∧ #F = k} := (rfl)

/-- Every `L`-intersecting family in `S_n` has size at most `m(n, L)`. -/
theorem card_le_maxLIntersecting_of_isLIntersecting {n : ℕ} {L : Finset ℕ}
    {F : Finset (Perm (Fin n))} (hF : IsLIntersecting L F) : #F ≤ maxLIntersecting n L :=
  le_csSup (bddAbove_lIntersecting_cards n L) ⟨F, hF, rfl⟩

/-- There exists an `L`-intersecting family in `S_n` attaining `m(n, L)`. -/
theorem exists_isLIntersecting_card_eq_maxLIntersecting (n : ℕ) (L : Finset ℕ) :
    ∃ F : Finset (Perm (Fin n)), IsLIntersecting L F ∧ #F = maxLIntersecting n L := by
  have hne : {k : ℕ | ∃ F : Finset (Perm (Fin n)), IsLIntersecting L F ∧ #F = k}.Nonempty :=
    ⟨0, ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_lIntersecting_cards n L)

private theorem card_permInter_lt_of_ne {n : ℕ} {σ τ : Perm (Fin n)} (hne : σ ≠ τ) :
    #(permInter σ τ) < n := by
  refine lt_of_le_of_ne ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) ?_
  intro heq
  apply hne
  have hall : permInter σ τ = Finset.univ :=
    Finset.eq_univ_of_card _ (heq.trans (Fintype.card_fin n).symm)
  exact Perm.ext fun i ↦ mem_permInter_iff.mp (hall ▸ Finset.mem_univ i)

/-- A family `F ⊆ S_n` is even-intersecting iff it is `L`-intersecting for
`L = {k < n | Even k}`. -/
theorem isEvenIntersecting_iff_isLIntersecting (n : ℕ) (F : Finset (Perm (Fin n))) :
    IsEvenIntersecting F ↔ IsLIntersecting ((Finset.range n).filter Even) F := by
  rw [isEvenIntersecting_iff, isLIntersecting_iff]
  refine ⟨fun h σ hσ τ hτ hne ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (card_permInter_lt_of_ne hne), h σ hσ τ hτ hne⟩,
    fun h σ hσ τ hτ hne ↦ (Finset.mem_filter.mp (h σ hσ τ hτ hne)).2⟩

/-- `M(n) = m(n, {k < n | Even k})`. -/
theorem maxEvenIntersecting_eq_maxLIntersecting (n : ℕ) :
    maxEvenIntersecting n = maxLIntersecting n ((Finset.range n).filter Even) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hcard⟩ := exists_isEvenIntersecting_card_eq_maxEvenIntersecting n
    rw [← hcard]
    exact card_le_maxLIntersecting_of_isLIntersecting
      ((isEvenIntersecting_iff_isLIntersecting n F).mp hF)
  · obtain ⟨F, hF, hcard⟩ :=
      exists_isLIntersecting_card_eq_maxLIntersecting n ((Finset.range n).filter Even)
    rw [← hcard]
    exact card_le_maxEvenIntersecting_of_isEvenIntersecting
      ((isEvenIntersecting_iff_isLIntersecting n F).mpr hF)

end LIntersecting

/-! ### Part 2: Polynomial Method over `ZMod p` and Integer Rank Lift -/

section ModularPolynomialSpan

private def partialMapInd (n : ℕ) (I : Finset (Fin n)) (g : Fin n → Fin n)
    (τ : Perm (Fin n)) : ℤ :=
  ∏ i ∈ I, if τ i = g i then 1 else 0

private def spanLe (p n k : ℕ) : Submodule (ZMod p) (Perm (Fin n) → ZMod p) :=
  Submodule.span (ZMod p)
    {f : Perm (Fin n) → ZMod p | ∃ (I : Finset (Fin n)) (g : Fin n → Fin n),
      #I ≤ k ∧ f = fun τ ↦ (partialMapInd n I g τ : ZMod p)}

private theorem spanLe_mono (p n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    spanLe p n k₁ ≤ spanLe p n k₂ := by
  refine Submodule.span_mono ?_
  rintro f ⟨I, g, hI, rfl⟩
  exact ⟨I, g, hI.trans hk, rfl⟩

private theorem mul_inter_sub_mem_spanLe_succ {p n k : ℕ} (σ : Perm (Fin n)) (r : ZMod p)
    {f : Perm (Fin n) → ZMod p} (hf : f ∈ spanLe p n k) :
    (fun τ ↦ f τ * ((#(permInter σ τ) : ZMod p) - r)) ∈ spanLe p n (k + 1) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨I, g, hI, rfl⟩
    have heq : (fun τ ↦ ((partialMapInd n I g τ : ZMod p) *
          ((#(permInter σ τ) : ZMod p) - r))) =
        (∑ i₀ : Fin n, fun τ : Perm (Fin n) ↦
          (partialMapInd n I g τ : ZMod p) * (if τ i₀ = σ i₀ then (1 : ZMod p) else 0)) -
        r • (fun τ : Perm (Fin n) ↦ (partialMapInd n I g τ : ZMod p)) := by
      ext τ
      have hcard : (#(permInter σ τ) : ZMod p) =
          ∑ i₀ : Fin n, if τ i₀ = σ i₀ then (1 : ZMod p) else 0 := by
        rw [permInter_def, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
        split_ifs with h1 h2 <;> simp_all [eq_comm]
      rw [hcard]
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.mul_sum, mul_comm r]
    rw [heq]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i₀ _ ↦ ?_)
      (Submodule.smul_mem _ r (spanLe_mono p n (Nat.le_succ k)
        (Submodule.subset_span ⟨I, g, hI, rfl⟩)))
    by_cases hi : i₀ ∈ I
    · by_cases hgi : g i₀ = σ i₀
      · have hprod : (fun τ : Perm (Fin n) ↦
            (partialMapInd n I g τ : ZMod p) * (if τ i₀ = σ i₀ then (1 : ZMod p) else 0)) =
            fun τ ↦ (partialMapInd n I g τ : ZMod p) := by
          ext τ
          by_cases hτ : τ i₀ = σ i₀
          · simp [hτ]
          · have hz : (partialMapInd n I g τ : ZMod p) = 0 := by
              rw [partialMapInd, Finset.prod_eq_zero hi (by simp [hgi, hτ]), Int.cast_zero]
            simp [hz, hτ]
        rw [hprod]
        exact spanLe_mono p n (Nat.le_succ k) (Submodule.subset_span ⟨I, g, hI, rfl⟩)
      · have hzero : (fun τ : Perm (Fin n) ↦
            (partialMapInd n I g τ : ZMod p) * (if τ i₀ = σ i₀ then (1 : ZMod p) else 0)) = 0 := by
          ext τ
          by_cases hτ : τ i₀ = σ i₀
          · have hz : (partialMapInd n I g τ : ZMod p) = 0 := by
              rw [partialMapInd, Finset.prod_eq_zero hi (by simp [hτ, Ne.symm hgi]), Int.cast_zero]
            simp [hz]
          · simp [hτ]
        rw [hzero]
        exact Submodule.zero_mem _
    · let g' : Fin n → Fin n := Function.update g i₀ (σ i₀)
      have hprod : (fun τ : Perm (Fin n) ↦
            (partialMapInd n I g τ : ZMod p) * (if τ i₀ = σ i₀ then (1 : ZMod p) else 0)) =
            fun τ ↦ (partialMapInd n (insert i₀ I) g' τ : ZMod p) := by
        ext τ
        rw [partialMapInd, partialMapInd, Finset.prod_insert hi, Int.cast_mul]
        have hrest : (∏ i ∈ I, if τ i = g' i then (1 : ℤ) else 0) =
            ∏ i ∈ I, if τ i = g i then 1 else 0 := Finset.prod_congr rfl fun i hmem ↦ by
          have hne : i ≠ i₀ := fun hEq ↦ hi (hEq ▸ hmem)
          simp [g', hne]
        rw [hrest, mul_comm]
        simp [g']
      rw [hprod]
      exact Submodule.subset_span ⟨insert i₀ I, g',
        (Finset.card_insert_of_notMem hi).symm ▸ Nat.add_le_add_right hI 1, rfl⟩
  | zero =>
    convert Submodule.zero_mem (spanLe p n (k + 1)) using 1
    ext τ; simp
  | add x y _ _ hx hy =>
    convert Submodule.add_mem (spanLe p n (k + 1)) hx hy using 1
    ext τ; simp [Pi.add_apply, add_mul]
  | smul c x _ hx =>
    convert Submodule.smul_mem (spanLe p n (k + 1)) c hx using 1
    ext τ; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem prod_inter_sub_mem_spanLe {p n : ℕ} (σ : Perm (Fin n)) (R : Finset (ZMod p)) :
    (fun τ ↦ ∏ r ∈ R, ((#(permInter σ τ) : ZMod p) - r)) ∈ spanLe p n #R := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    refine Submodule.subset_span ⟨∅, id, by simp, ?_⟩
    ext τ
    simp [partialMapInd]
  | insert r S hr ih =>
    have heq : (fun τ ↦ ∏ x ∈ insert r S, ((#(permInter σ τ) : ZMod p) - x)) =
        fun τ ↦ (∏ x ∈ S, ((#(permInter σ τ) : ZMod p) - x)) *
          ((#(permInter σ τ) : ZMod p) - r) := by
      ext τ
      rw [Finset.prod_insert hr, mul_comm]
    rw [heq, Finset.card_insert_of_notMem hr]
    exact mul_inter_sub_mem_spanLe_succ σ r ih

private theorem card_le_finrank_spanLe {n p s : ℕ} [Fact p.Prime] {L : Finset ℕ}
    {F : Finset (Perm (Fin n))} (hF : IsLIntersecting L F)
    (hnot : ∀ a ∈ L, (a : ZMod p) ≠ (n : ZMod p))
    (hres : ∃ S : Finset (ZMod p), #S ≤ s ∧ ∀ a ∈ L, (a : ZMod p) ∈ S) :
    #F ≤ Module.finrank (ZMod p) (spanLe p n s) := by
  classical
  let R : Finset (ZMod p) := L.image (Nat.cast : ℕ → ZMod p)
  have hR_le : #R ≤ s := by
    obtain ⟨S, hSs, hLS⟩ := hres
    exact (Finset.card_le_card (Finset.image_subset_iff.mpr hLS)).trans hSs
  have hRn : (n : ZMod p) ∉ R := by
    intro hmem
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp hmem
    exact hnot a ha ha_eq
  let P : F → (Perm (Fin n) → ZMod p) :=
    fun σ τ ↦ ∏ r ∈ R, ((#(permInter σ.1 τ) : ZMod p) - r)
  have hP_li : LinearIndependent (ZMod p) P := by
    rw [Fintype.linearIndependent_iff]
    intro c hc σ
    have heval := congrFun hc σ.1
    rw [Finset.sum_apply, Pi.zero_apply] at heval
    have hdiag : (∑ τ : F, (c τ • P τ) σ.1) = c σ * P σ σ.1 := by
      rw [Finset.sum_eq_single σ]
      · simp
      · intro τ _ hne
        have hmem : #(permInter τ.1 σ.1) ∈ L :=
          hF τ.1 τ.2 σ.1 σ.2 (fun hEq ↦ hne (Subtype.ext hEq))
        have hr : (#(permInter τ.1 σ.1) : ZMod p) ∈ R := Finset.mem_image_of_mem _ hmem
        have hz : P τ σ.1 = 0 := Finset.prod_eq_zero hr (sub_self _)
        simp [hz]
      · intro hnotMem
        exact (hnotMem (Finset.mem_univ σ)).elim
    rw [hdiag, mul_eq_zero] at heval
    refine heval.resolve_right ?_
    change (∏ r ∈ R, ((#(permInter σ.1 σ.1) : ZMod p) - r)) ≠ 0
    have hall : #(permInter σ.1 σ.1) = n := by simp [permInter_def]
    rw [hall, Finset.prod_ne_zero_iff]
    intro r hr
    exact sub_ne_zero.mpr fun hEq ↦ hRn (hEq ▸ hr)
  have hP_mem : ∀ σ : F, P σ ∈ spanLe p n s := fun σ ↦
    spanLe_mono p n hR_le (prod_inter_sub_mem_spanLe σ.1 R)
  let Q : F → spanLe p n s := fun σ ↦ ⟨P σ, hP_mem σ⟩
  have hQ_li : LinearIndependent (ZMod p) Q :=
    hP_li.of_comp (spanLe p n s).subtype
  simpa using hQ_li.fintype_card_le_finrank

private theorem finrank_span_zmod_le_finrank_span_rat {κ X : Type*} [Finite κ] [Finite X]
    {p : ℕ} [Fact p.Prime] (w : κ → X → ℤ) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p)
      (Set.range fun q : κ ↦ fun x : X ↦ (w q x : ZMod p))) ≤
      Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun q : κ ↦ fun x : X ↦ (w q x : ℚ))) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : Fintype X := Fintype.ofFinite X
  let fP : κ → (X → ZMod p) := fun q x ↦ (w q x : ZMod p)
  let fQ : κ → (X → ℚ) := fun q x ↦ (w q x : ℚ)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent (ZMod p) (Set.range fP)
  let _ : Fintype t := ((Set.finite_range fP).subset ht_sub).fintype
  have hcard : Fintype.card t =
      Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fP)) := by
    rw [← ht_span, finrank_span_set_eq_card ht_li]
    simp
  choose c hc using fun a : t ↦ ht_sub a.2
  have hc_liP : LinearIndependent (ZMod p) (fP ∘ c) := by
    have heq : fP ∘ c = fun a : t ↦ (a : X → ZMod p) := funext hc
    rw [heq]
    exact ht_li
  have hc_liQ : LinearIndependent ℚ (fQ ∘ c) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne
    push Not at hne
    let D : ℤ := ∏ i : t, ((a i).den : ℤ)
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ Int.natCast_pos.mpr (a i).pos
    let b : t → ℤ := fun i ↦ D * (a i).num / ((a i).den : ℤ)
    have hb_eq : ∀ i : t, (b i : ℚ) = (D : ℚ) * a i := fun i ↦ by
      have hden_dvd : ((a i).den : ℤ) ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_ne : ((a i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a i).den_nz
      have hmul : (b i : ℚ) * ((a i).den : ℚ) = (D : ℚ) * ((a i).num : ℚ) := by
        exact_mod_cast Int.ediv_mul_cancel (dvd_mul_of_dvd_left hden_dvd _)
      have hmul' : (b i : ℚ) * ((a i).den : ℚ) = (D : ℚ) * a i * ((a i).den : ℚ) := by
        rw [hmul, ← Rat.mul_den_eq_num (a i)]
        ring
      exact mul_right_cancel₀ hden_ne hmul'
    have hb_sum : ∀ x : X, ∑ i : t, b i * w (c i) x = 0 := fun x ↦ by
      have hx : ∑ i : t, a i * fQ (c i) x = 0 := by
        simpa [Finset.sum_apply, Function.comp_apply] using congrFun ha x
      have hQ : ∑ i : t, (b i : ℚ) * fQ (c i) x = 0 := by
        calc ∑ i : t, (b i : ℚ) * fQ (c i) x
            = (D : ℚ) * ∑ i : t, a i * fQ (c i) x := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hb_eq i]; ring
          _ = 0 := by rw [hx, mul_zero]
      have hQ' : ((∑ i : t, b i * w (c i) x : ℤ) : ℚ) = 0 := by
        push_cast
        exact hQ
      exact Int.cast_injective hQ'
    have hb_ne : ∃ i : t, b i ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hne
      refine ⟨i₀, fun h0 ↦ hi₀ ?_⟩
      have hmul := hb_eq i₀
      rw [h0, Int.cast_zero, eq_comm, mul_eq_zero] at hmul
      exact hmul.resolve_left (Int.cast_ne_zero.mpr hD_pos.ne')
    let g : ℕ := Finset.univ.gcd fun i : t ↦ (b i).natAbs
    have hg_pos : 0 < g := by
      obtain ⟨i₀, hi₀⟩ := hb_ne
      exact Nat.pos_of_ne_zero fun hg0 ↦ (Int.natAbs_ne_zero.mpr hi₀)
        (Nat.eq_zero_of_zero_dvd (hg0 ▸ Finset.gcd_dvd (Finset.mem_univ i₀)))
    let b' : t → ℤ := fun i ↦ b i / (g : ℤ)
    have hb'_mul : ∀ i : t, (g : ℤ) * b' i = b i := fun i ↦ by
      have hdvd : (g : ℤ) ∣ b i := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
      exact Int.mul_ediv_cancel' hdvd
    have hb'_sum : ∀ x : X, ∑ i : t, b' i * w (c i) x = 0 := fun x ↦ by
      have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
      have hmul0 : (g : ℤ) * ∑ i : t, b' i * w (c i) x = 0 := by
        rw [Finset.mul_sum]
        calc ∑ i : t, (g : ℤ) * (b' i * w (c i) x)
            = ∑ i : t, b i * w (c i) x :=
                Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, hb'_mul i]
          _ = 0 := hb_sum x
      exact (mul_eq_zero.mp hmul0).resolve_left hg_ne
    have hp_not_dvd : ∃ i : t, (b' i : ZMod p) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hp_dvd_b' : ∀ i : t, p ∣ (b' i).natAbs := fun i ↦
        Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (b' i) p).mp (hall i))
      have hp_dvd_b : ∀ i : t, p * g ∣ (b i).natAbs := fun i ↦ by
        have h := congrArg Int.natAbs (hb'_mul i)
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h
        rw [← h, mul_comm p g]
        exact Nat.mul_dvd_mul_left g (hp_dvd_b' i)
      have hpg : p * g ∣ g := Finset.dvd_gcd fun i _ ↦ hp_dvd_b i
      have hle := Nat.le_of_dvd hg_pos hpg
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      nlinarith
    have hli_zero := Fintype.linearIndependent_iff.mp hc_liP (fun i ↦ (b' i : ZMod p)) (by
      ext x
      rw [Finset.sum_apply, Pi.zero_apply]
      have hz := congrArg (Int.cast (R := ZMod p)) (hb'_sum x)
      push_cast at hz
      simpa [Function.comp_apply, smul_eq_mul, fP] using hz)
    obtain ⟨i₀, hi₀⟩ := hp_not_dvd
    exact hi₀ (hli_zero i₀)
  have hQ_mem : ∀ a : t, (fQ ∘ c) a ∈ Submodule.span ℚ (Set.range fQ) := fun a ↦
    Submodule.subset_span ⟨c a, rfl⟩
  let Qvec : t → Submodule.span ℚ (Set.range fQ) := fun a ↦ ⟨(fQ ∘ c) a, hQ_mem a⟩
  have hQ_li : LinearIndependent ℚ Qvec :=
    hc_liQ.of_comp (Submodule.span ℚ (Set.range fQ)).subtype
  have hle : Fintype.card t ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range fQ)) := by
    simpa using hQ_li.fintype_card_le_finrank
  exact hcard ▸ hle

end ModularPolynomialSpan

/-! ### Part 3: Specht Vanishing under Point-Set Stabilizers -/

section SpechtStabilizerVanishing

private noncomputable def finCastAddPermHom (k : ℕ) :
    ∀ r : ℕ, Perm (Fin k) →* Perm (Fin (k + r))
  | 0 => MonoidHom.id _
  | r + 1 => (Perm.finCastSuccHom (k + r)).comp (finCastAddPermHom k r)

private theorem finCastAddPermHom_apply_natAdd (k : ℕ) :
    ∀ (r : ℕ) (σ : Perm (Fin k)) (j : Fin r),
      finCastAddPermHom k r σ (Fin.natAdd k j) = Fin.natAdd k j
  | 0, _, j => Fin.elim0 j
  | r + 1, σ, j => by
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · change Perm.finCastSuccHom (k + r) (finCastAddPermHom k r σ) (Fin.last (k + r)) =
          Fin.last (k + r)
      exact Perm.finCastSuccHom_apply_last _
    · change Perm.finCastSuccHom (k + r) (finCastAddPermHom k r σ)
          (Fin.natAdd k j').castSucc = (Fin.natAdd k j').castSucc
      rw [Perm.finCastSuccHom_apply_castSucc, finCastAddPermHom_apply_natAdd k r σ j']

private theorem sum_spechtChar_eq_zero_of_ne_indiscrete {k : ℕ} {μ : k.Partition}
    (hne : μ ≠ Nat.Partition.indiscrete k) :
    ∑ σ : Perm (Fin k), spechtChar μ σ = 0 := by
  have h := sum_mul_spechtChar μ (Nat.Partition.indiscrete k)
  rw [ite_eq_right hne] at h
  simpa [spechtChar_indiscrete] using h

private theorem firstRowLen_le_of_le {m n : ℕ} {μ : m.Partition} {ν : n.Partition}
    (hle : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν) :
    firstRowLen μ ≤ firstRowLen ν := by
  rw [firstRowLen_def, firstRowLen_def]
  exact YoungDiagram.rowLen_le_of_le hle 0

private theorem sum_spechtChar_finCastAddPermHom_eq_zero (k : ℕ) :
    ∀ (r : ℕ) (lam : (k + r).Partition),
      firstRowLen lam < k →
      ∑ σ : Perm (Fin k), spechtChar lam (finCastAddPermHom k r σ) = 0
  | 0, lam, hlt => by
    refine sum_spechtChar_eq_zero_of_ne_indiscrete ?_
    rintro rfl
    simp only [firstRowLen_indiscrete, Nat.add_zero] at hlt
    omega
  | r + 1, lam, hlt => by
    have hrew : ∀ σ : Perm (Fin k),
        spechtChar lam (finCastAddPermHom k (r + 1) σ) =
          ∑ μ : (k + r).Partition with YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam,
            spechtChar μ (finCastAddPermHom k r σ) := fun σ ↦ by
      change spechtChar lam (Perm.finCastSuccHom (k + r) (finCastAddPermHom k r σ)) = _
      exact spechtChar_finCastSuccHom lam (finCastAddPermHom k r σ)
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hle : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam :=
      (Finset.mem_filter.mp hμ).2
    exact sum_spechtChar_finCastAddPermHom_eq_zero k r μ
      ((firstRowLen_le_of_le hle).trans_lt hlt)

private theorem spechtChar_permCongr {m n : ℕ} (hmn : m = n) (e : Fin m ≃ Fin n)
    (lam : n.Partition) (π : Perm (Fin m)) :
    spechtChar lam (e.permCongr π) =
      spechtChar (Equiv.cast (congrArg Nat.Partition hmn.symm) lam) π := by
  subst hmn
  change spechtChar lam (e * π * e⁻¹) = spechtChar lam π
  exact spechtChar_conj lam π e

private theorem firstRowLen_equivCast {m n : ℕ} (hmn : m = n) (lam : n.Partition) :
    firstRowLen (Equiv.cast (congrArg Nat.Partition hmn.symm) lam) = firstRowLen lam := by
  subst hmn
  rfl

private def fixSetSubgroup (n : ℕ) (J : Finset (Fin n)) : Subgroup (Perm (Fin n)) where
  carrier := {h : Perm (Fin n) | ∀ y ∈ J, h y = y}
  one_mem' _ _ := rfl
  mul_mem' hx hy y hyJ := by simp [hx y hyJ, hy y hyJ]
  inv_mem' hx y hyJ := (Perm.inv_eq_iff_eq).mpr (hx y hyJ).symm

private theorem invariants_fixSetSubgroup_eq_bot {n : ℕ} (J : Finset (Fin n))
    (lam : n.Partition) (hlam : firstRowLen lam < n - #J) :
    Representation.invariants
      ((spechtModule (R := ℚ) lam).ρ.comp (fixSetSubgroup n J).subtype) = ⊥ := by
  classical
  have hrn : #J ≤ n := (Finset.card_le_univ J).trans_eq (Fintype.card_fin n)
  let k : ℕ := n - #J
  have hkr : k + #J = n := Nat.sub_add_cancel hrn
  let complJ : Finset (Fin n) := Jᶜ
  have hcard_cJ : #complJ = k := by
    have h := Finset.card_compl J
    rw [Fintype.card_fin] at h
    omega
  let ecJ : Fin k ≃ ↥((J : Set (Fin n))ᶜ) :=
    (Fintype.equivFinOfCardEq (by
      rw [← hcard_cJ, ← Fintype.card_coe complJ]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [complJ]))).symm
  let eJ : Fin #J ≃ ↥(J : Set (Fin n)) := (Fintype.equivFinOfCardEq (by simp)).symm
  let e : Fin (k + #J) ≃ Fin n :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr ecJ eJ)).trans
      ((Equiv.sumComm ↥((J : Set (Fin n))ᶜ) ↥(J : Set (Fin n))).trans
        (Equiv.Set.sumCompl (J : Set (Fin n))))
  let embHom : Perm (Fin k) →* Perm (Fin n) :=
    e.permCongrHom.toMonoidHom.comp (finCastAddPermHom k #J)
  have hemb_mem : ∀ σ : Perm (Fin k), embHom σ ∈ fixSetSubgroup n J := fun σ y hy ↦ by
    obtain ⟨j, hj⟩ := eJ.surjective ⟨y, hy⟩
    have hey : e (Fin.natAdd k j) = y := by
      change (Equiv.Set.sumCompl (J : Set (Fin n)))
        (Equiv.sumComm _ _ (Equiv.sumCongr ecJ eJ (finSumFinEquiv.symm (Fin.natAdd k j)))) = y
      rw [finSumFinEquiv_symm_apply_natAdd]
      exact congrArg Subtype.val hj
    rw [← hey]
    change e ((finCastAddPermHom k #J σ) (e.symm (e (Fin.natAdd k j)))) = e (Fin.natAdd k j)
    rw [e.symm_apply_apply, finCastAddPermHom_apply_natAdd]
  let ρφ : Representation ℚ (Perm (Fin k)) (spechtModule (R := ℚ) lam) :=
    (spechtModule (R := ℚ) lam).ρ.comp embHom
  have _ : Invertible (Fintype.card (Perm (Fin k)) : ℚ) := invertibleOfNonzero (by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne')
  have hproj : LinearMap.IsProj ρφ.invariants ρφ.averageMap :=
    Representation.isProj_averageMap ρφ
  have htrace_eq : LinearMap.trace ℚ (spechtModule (R := ℚ) lam) ρφ.averageMap =
      (Module.finrank ℚ ρφ.invariants : ℚ) := hproj.trace
  have htrace_zero : LinearMap.trace ℚ (spechtModule (R := ℚ) lam) ρφ.averageMap = 0 := by
    rw [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum, map_smul, map_sum]
    have hsum0 : (∑ σ : Perm (Fin k),
        LinearMap.trace ℚ (spechtModule (R := ℚ) lam)
          (ρφ.asAlgebraHom (MonoidAlgebra.of ℚ (Perm (Fin k)) σ))) = 0 := by
      let lam' : (k + #J).Partition := Equiv.cast (congrArg Nat.Partition hkr.symm) lam
      have hlam' : firstRowLen lam' < k := by
        rw [firstRowLen_equivCast hkr lam]
        exact hlam
      have hterm : ∀ σ : Perm (Fin k),
          LinearMap.trace ℚ (spechtModule (R := ℚ) lam)
            (ρφ.asAlgebraHom (MonoidAlgebra.of ℚ (Perm (Fin k)) σ)) =
            (spechtChar lam' (finCastAddPermHom k #J σ) : ℚ) := fun σ ↦ by
        rw [Representation.asAlgebraHom_of]
        change ((spechtModule (R := ℚ) lam).character (embHom σ)) = _
        rw [← spechtChar_cast]
        change (spechtChar lam (e.permCongr (finCastAddPermHom k #J σ)) : ℚ) = _
        rw [spechtChar_permCongr hkr e lam]
      simp_rw [hterm, ← Int.cast_sum]
      rw [sum_spechtChar_finCastAddPermHom_eq_zero k #J lam' hlam', Int.cast_zero]
    rw [hsum0, smul_zero]
  have hfinrank_zero : Module.finrank ℚ ρφ.invariants = 0 := by
    exact_mod_cast (htrace_eq.symm.trans htrace_zero)
  have hbot : ρφ.invariants = ⊥ := Submodule.finrank_eq_zero.mp hfinrank_zero
  rw [eq_bot_iff]
  intro v hv
  have hv' : v ∈ ρφ.invariants := fun σ ↦ hv ⟨embHom σ, hemb_mem σ⟩
  rwa [hbot] at hv'

private theorem vecOfFun_mem_spechtIsotypic_sup {n s : ℕ} (hs : s < n)
    (I : Finset (Fin n)) (hI : #I ≤ s) (g : Fin n → Fin n) :
    (∑ τ : Perm (Fin n), MonoidAlgebra.single τ (partialMapInd n I g τ : ℚ)) ∈
      ⨆ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦ n - firstRowLen μ ≤ s),
        (spechtIsotypicComponent (Representation.leftRegular ℚ (Perm (Fin n))) μ).toSubmodule := by
  classical
  have _ : NeZero (n.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'⟩
  let J : Finset (Fin n) := I.image g
  have hJ : #J ≤ s := (Finset.card_image_le).trans hI
  let H := fixSetSubgroup n J
  let ρ := Representation.leftRegular ℚ (Perm (Fin n))
  let v : MonoidAlgebra ℚ (Perm (Fin n)) :=
    ∑ τ : Perm (Fin n), MonoidAlgebra.single τ (partialMapInd n I g τ : ℚ)
  have hv_inv : v ∈ Representation.invariants (ρ.comp H.subtype) := fun ⟨h, hh⟩ ↦ by
    change ρ h v = v
    dsimp only [v]
    rw [map_sum]
    have hterm : ∀ τ : Perm (Fin n),
        ρ h (MonoidAlgebra.single τ (partialMapInd n I g τ : ℚ)) =
          MonoidAlgebra.single (h * τ) (partialMapInd n I g τ : ℚ) := fun τ ↦
      Representation.ofMulAction_single h τ _
    simp_rw [hterm]
    refine Finset.sum_equiv (Equiv.mulLeft h) (by simp) fun τ _ ↦ ?_
    congr 2
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hgi : h (g i) = g i := hh (g i) (Finset.mem_image_of_mem g hi)
    have heqv : h (τ i) = g i ↔ τ i = g i :=
      ⟨fun hEq ↦ h.injective (hEq.trans hgi.symm), fun hEq ↦ hEq ▸ hgi⟩
    change (if τ i = g i then (1 : ℤ) else 0) =
      if ((Equiv.mulLeft h) τ) i = g i then 1 else 0
    simp [Perm.mul_apply, heqv]
  have hsum_v : ∑ μ : n.Partition, ρ.asAlgebraHom (spechtBlockIdempotent ℚ μ) v = v := by
    rw [← LinearMap.sum_apply, ← map_sum, sum_spechtBlockIdempotent_eq_one, map_one,
      one_apply_eq_self]
  change v ∈ _
  rw [← hsum_v]
  refine Submodule.sum_mem _ fun μ _ ↦ ?_
  by_cases hμ : n - firstRowLen μ ≤ s
  · refine Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hμ⟩) ?_)
    exact ⟨v, rfl⟩
  · have hlam : firstRowLen μ < n - #J := by omega
    have hbot : Representation.invariants ((spechtModule (R := ℚ) μ).ρ.comp H.subtype) = ⊥ :=
      invariants_fixSetSubgroup_eq_bot J μ hlam
    have hfin_zero : Module.finrank ℚ
        (Representation.invariants
          ((spechtIsotypicComponent ρ μ).toRepresentation.comp H.subtype)) = 0 := by
      rw [finrank_invariants_spechtIsotypicComponent ρ μ H, hbot, finrank_bot, mul_zero]
    have hiso_bot : Representation.invariants
        ((spechtIsotypicComponent ρ μ).toRepresentation.comp H.subtype) = ⊥ :=
      Submodule.finrank_eq_zero.mp hfin_zero
    have hmem_iso : ρ.asAlgebraHom (spechtBlockIdempotent ℚ μ) v ∈ spechtIsotypicComponent ρ μ :=
      ⟨v, rfl⟩
    let w : (spechtIsotypicComponent ρ μ).toSubmodule :=
      ⟨ρ.asAlgebraHom (spechtBlockIdempotent ℚ μ) v, hmem_iso⟩
    have hw_inv : w ∈ Representation.invariants
        ((spechtIsotypicComponent ρ μ).toRepresentation.comp H.subtype) := fun ⟨h, hh⟩ ↦
      Subtype.ext <| by
        change ρ h (ρ.asAlgebraHom (spechtBlockIdempotent ℚ μ) v) = _
        have hcomm := LinearMap.congr_fun (congrArg ρ.asAlgebraHom
          (Subalgebra.mem_center_iff.mp (spechtBlockIdempotent_mem_center ℚ μ)
            (MonoidAlgebra.single h 1))) v
        simp only [map_mul, mul_apply_eq_comp, Representation.asAlgebraHom_single_one] at hcomm
        have hh' : ρ h v = v := hv_inv ⟨h, hh⟩
        exact hcomm.trans (congrArg (ρ.asAlgebraHom (spechtBlockIdempotent ℚ μ)) hh')
    rw [hiso_bot, Submodule.mem_bot] at hw_inv
    have hw0 : ρ.asAlgebraHom (spechtBlockIdempotent ℚ μ) v = 0 := congrArg Subtype.val hw_inv
    rw [hw0]
    exact Submodule.zero_mem _

end SpechtStabilizerVanishing

/-! ### Part 4: Cameron--Deza--Frankl Theorem and `M(n)` Specializations -/

section CameronDezaFranklMain

private theorem finrank_biSup_le_sum {R M ι : Type*} [DivisionRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (S : Finset ι) (A : ι → Submodule R M) :
    Module.finrank R (↥(⨆ i ∈ S, A i : Submodule R M)) ≤ ∑ i ∈ S, Module.finrank R (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hsup : (⨆ j ∈ insert i S, A j : Submodule R M) = A i ⊔ (⨆ j ∈ S, A j) := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun j hj ↦ ?_
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact le_sup_left
        · exact le_trans (le_iSup₂ (f := fun j _ ↦ A j) j hjS) le_sup_right
      · exact sup_le (le_iSup₂ (f := fun j _ ↦ A j) i (Finset.mem_insert_self i S))
          (iSup₂_le fun j hjS ↦ le_iSup₂ (f := fun j _ ↦ A j) j (Finset.mem_insert_of_mem hjS))
    rw [Finset.sum_insert hi, hsup]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (A i) (⨆ j ∈ S, A j)
    omega

private noncomputable def funEquivMonoidAlgebra (n : ℕ) :
    (Perm (Fin n) → ℚ) ≃ₗ[ℚ] MonoidAlgebra ℚ (Perm (Fin n)) where
  toFun f := ∑ τ : Perm (Fin n), MonoidAlgebra.single τ (f τ)
  invFun v τ := v.coeff τ
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]
  left_inv f := by
    ext τ
    dsimp only
    rw [MonoidAlgebra.coeff_sum]
    change Finsupp.applyAddHom τ (∑ π : Perm (Fin n),
      (MonoidAlgebra.single π (f π)).coeff) = f τ
    rw [map_sum, Finset.sum_eq_single τ]
    · simp [Finsupp.applyAddHom_apply, MonoidAlgebra.coeff_single]
    · intro π _ hne
      simp [Finsupp.applyAddHom_apply, MonoidAlgebra.coeff_single, hne]
    · intro hnot
      exact (hnot (Finset.mem_univ τ)).elim
  right_inv v := by
    ext τ
    dsimp only
    rw [MonoidAlgebra.coeff_sum]
    change Finsupp.applyAddHom τ (∑ π : Perm (Fin n),
      (MonoidAlgebra.single π (v.coeff π)).coeff) = v.coeff τ
    rw [map_sum, Finset.sum_eq_single τ]
    · simp [Finsupp.applyAddHom_apply, MonoidAlgebra.coeff_single]
    · intro π _ hne
      simp [Finsupp.applyAddHom_apply, MonoidAlgebra.coeff_single, hne]
    · intro hnot
      exact (hnot (Finset.mem_univ τ)).elim

/-- **Cameron--Deza--Frankl (1987) modular bound**: if `p` is a prime such that no element of
`L` is congruent to `n` modulo `p` and `L` is contained in at most `s` residue classes modulo `p`,
then `m(n, L) ≤ ∑_{λ ⊢ n, n - λ_1 ≤ s} (f^λ)^2`. -/
theorem cameron_deza_frankl_bound {n p s : ℕ} (hp : p.Prime) (L : Finset ℕ)
    (hnot : ∀ a ∈ L, (a : ZMod p) ≠ (n : ZMod p))
    (hres : ∃ S : Finset (ZMod p), #S ≤ s ∧ ∀ a ∈ L, (a : ZMod p) ∈ S) :
    maxLIntersecting n L ≤
      ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦ n - firstRowLen μ ≤ s),
        (standardCount (YoungDiagram.ofPartition μ)) ^ 2 := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, hFL, hFcard⟩ := exists_isLIntersecting_card_eq_maxLIntersecting n L
  rw [← hFcard]
  by_cases hsn : n ≤ s
  · have hfilter : Finset.univ.filter (fun μ : n.Partition ↦ n - firstRowLen μ ≤ s) =
        Finset.univ := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [hfilter]
    have hsum : ∑ μ : n.Partition, (standardCount (YoungDiagram.ofPartition μ)) ^ 2 = n ! := by
      have hsq : ∑ μ : n.Partition, (standardCount (YoungDiagram.ofPartition μ)) ^ 2 =
          ∑ μ : n.Partition, Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 :=
        Finset.sum_congr rfl fun μ _ ↦ by rw [finrank_spechtModule]
      rw [hsq, sum_finrank_spechtModule_sq n]
    rw [hsum]
    simpa [Fintype.card_perm, Fintype.card_fin] using Finset.card_le_univ F
  · have hsn' : s < n := not_le.mp hsn
    have h1 := card_le_finrank_spanLe hFL hnot hres
    let κ := {q : Finset (Fin n) × (Fin n → Fin n) // q.1.card ≤ s}
    let w : κ → Perm (Fin n) → ℤ := fun q τ ↦ partialMapInd n q.1.1 q.1.2 τ
    have hspan_eq : spanLe p n s =
        Submodule.span (ZMod p) (Set.range fun q : κ ↦ fun τ ↦ (w q τ : ZMod p)) := by
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro f ⟨I, g, hI, rfl⟩
        exact Submodule.subset_span ⟨⟨(I, g), hI⟩, rfl⟩
      · refine Submodule.span_le.mpr ?_
        rintro f ⟨⟨⟨I, g⟩, hI⟩, rfl⟩
        exact Submodule.subset_span ⟨I, g, hI, rfl⟩
    have h2 : Module.finrank (ZMod p) (spanLe p n s) ≤
        Module.finrank ℚ (Submodule.span ℚ
          (Set.range fun q : κ ↦ fun τ ↦ (w q τ : ℚ))) := by
      rw [hspan_eq]
      exact finrank_span_zmod_le_finrank_span_rat w
    let S : Finset n.Partition :=
      Finset.univ.filter (fun μ : n.Partition ↦ n - firstRowLen μ ≤ s)
    let W : Submodule ℚ (MonoidAlgebra ℚ (Perm (Fin n))) :=
      ⨆ μ ∈ S,
        (spechtIsotypicComponent (Representation.leftRegular ℚ (Perm (Fin n))) μ).toSubmodule
    have hmap_le : (Submodule.span ℚ (Set.range fun q : κ ↦ fun τ ↦ (w q τ : ℚ))).map
        (funEquivMonoidAlgebra n).toLinearMap ≤ W := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro v ⟨_, ⟨q, rfl⟩, rfl⟩
      exact vecOfFun_mem_spechtIsotypic_sup hsn' q.1.1 q.2 q.1.2
    have h3 : Module.finrank ℚ (Submodule.span ℚ
          (Set.range fun q : κ ↦ fun τ ↦ (w q τ : ℚ))) ≤
        Module.finrank ℚ W := by
      rw [← LinearEquiv.finrank_map_eq (funEquivMonoidAlgebra n)
        (Submodule.span ℚ (Set.range fun q : κ ↦ fun τ ↦ (w q τ : ℚ)))]
      exact Submodule.finrank_mono hmap_le
    have _ : NeZero (n.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'⟩
    have h4 : Module.finrank ℚ W ≤ ∑ μ ∈ S, (standardCount (YoungDiagram.ofPartition μ)) ^ 2 := by
      refine (finrank_biSup_le_sum S _).trans_eq ?_
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [finrank_spechtIsotypicComponent_leftRegular ℚ μ, finrank_spechtModule]
    exact h1.trans (h2.trans (h3.trans h4))

/-- **Cameron--Deza--Frankl bound for even `n`** (`eq:CDF-even-bound`):
`M(n) ≤ S(n) = ∑_{λ ⊢ n, λ_1 ≥ n / 2} (f^λ)^2`. -/
theorem maxEvenIntersecting_le_cdfCharSum {n : ℕ} (hn : Even n) :
    maxEvenIntersecting n ≤ cdfCharSum n := by
  rw [maxEvenIntersecting_eq_maxLIntersecting, cdfCharSum_def]
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
  let L : Finset ℕ := (Finset.range n).filter Even
  have hnot : ∀ a ∈ L, (a : ZMod p) ≠ (n : ZMod p) := fun a ha hEq ↦ by
    have ha_lt : a < n := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hap : a < p := by omega
    have hnp' : n < p := by omega
    have ha_mod := congrArg ZMod.val hEq
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hnp'] at ha_mod
    omega
  have hL_sub : L ⊆ (Finset.range (n / 2)).image (2 * ·) := fun a ha ↦ by
    have hmem := Finset.mem_filter.mp ha
    have ha_lt : a < n := Finset.mem_range.mp hmem.1
    obtain ⟨m, hm⟩ := hn
    obtain ⟨k, rfl⟩ := hmem.2
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), two_mul k⟩
  have hcard_L : #L ≤ n / 2 :=
    (Finset.card_le_card hL_sub).trans
      (Finset.card_image_le.trans_eq (Finset.card_range (n / 2)))
  have hres : ∃ S : Finset (ZMod p), #S ≤ n / 2 ∧ ∀ a ∈ L, (a : ZMod p) ∈ S :=
    ⟨L.image (Nat.cast : ℕ → ZMod p),
      Finset.card_image_le.trans hcard_L, fun a ha ↦ Finset.mem_image_of_mem _ ha⟩
  refine (cameron_deza_frankl_bound hp L hnot hres).trans_eq ?_
  congr 1
  ext μ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hle : firstRowLen μ ≤ n := firstRowLen_le μ
  rcases hn with ⟨m, rfl⟩
  omega

private theorem finrank_spechtModule_cast {a b : ℕ} (hab : a = b) (μ : a.Partition) :
    Module.finrank ℚ (spechtModule (R := ℚ) (Equiv.cast (congrArg Nat.Partition hab) μ)) =
      Module.finrank ℚ (spechtModule (R := ℚ) μ) := by
  subst hab
  rfl

/-- Dimension of the hook partition `(n - 1, 1) ⊢ n`: `f^{(n-1, 1)} = n - 1` for `2 ≤ n`. -/
theorem standardCount_hookTwoPartition (n : ℕ) (hn : 2 ≤ n) :
    standardCount (YoungDiagram.ofPartition (hookTwoPartition n hn)) = n - 1 := by
  have heq := finrank_spechtModule (hookTwoPartition n hn)
  rw [← heq]
  have hcast : hookTwoPartition n hn =
      Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel hn))
        (TauCeti.Nat.Partition.singletonSecondRow (n - 2)) := by
    refine Nat.Partition.ext ?_
    rw [hookTwoPartition_parts n hn, parts_equivCast (Nat.sub_add_cancel hn),
      TauCeti.Nat.Partition.singletonSecondRow_parts, show n - 2 + 1 = n - 1 by omega]
  rw [hcast, finrank_spechtModule_cast (Nat.sub_add_cancel hn),
    finrank_spechtModule_singletonSecondRow]
  omega

/-- For `2 ≤ n`, the partitions `λ ⊢ n` with `n - λ_1 ≤ 1` are precisely `(n)` and `(n - 1, 1)`.
-/
theorem filter_sub_firstRowLen_le_one {n : ℕ} (hn : 2 ≤ n) :
    Finset.univ.filter (fun μ : n.Partition ↦ n - firstRowLen μ ≤ 1) =
      {Nat.Partition.indiscrete n, hookTwoPartition n hn} := by
  ext μ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hμ
    have hle : firstRowLen μ ≤ n := firstRowLen_le μ
    have hcases : firstRowLen μ = n ∨ firstRowLen μ = n - 1 := by omega
    rcases hcases with h1 | h1
    · left
      have hts : tailSum μ = 0 := by rw [tailSum_def]; omega
      by_contra hne
      have hpos := tailSum_pos_of_ne_indiscrete hne
      omega
    · right
      have hm : n - 1 ∈ μ.parts := h1 ▸ firstRowLen_mem_parts (by omega : 0 < n) μ
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hm
      have hsum := μ.parts_sum
      rw [hs, Multiset.sum_cons] at hsum
      have hs_sum : s.sum = 1 := by omega
      have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, Multiset.sum_zero] at hs_sum; omega
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hs_ne
      have hxpos := μ.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)
      have hxle : x ≤ s.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx
      have hx1 : x = 1 := by omega
      subst hx1
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
      rw [ht, Multiset.sum_cons] at hs_sum
      have ht0 : t = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun y hy ↦ by
        have hypos := μ.parts_pos (hs ▸ Multiset.mem_cons_of_mem (ht ▸ Multiset.mem_cons_of_mem hy))
        have hyle : y ≤ t.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) y hy
        omega
      rw [ht, ht0, Multiset.cons_zero] at hs
      refine Nat.Partition.ext ?_
      rw [hs, hookTwoPartition_parts n hn]
      rfl
  · rintro (rfl | rfl)
    · rw [firstRowLen_indiscrete]; omega
    · have hrow : firstRowLen (hookTwoPartition n hn) = n - 1 := by
        rw [firstRowLen_eq_headD, hookTwoPartition_parts n hn]
        have hpair : ([n - 1, 1] : List ℕ).Pairwise (· ≥ ·) := by simp; omega
        have hsort : (({n - 1, 1} : Multiset ℕ).sort (· ≥ ·)) = [n - 1, 1] := by
          refine @List.Perm.eq_of_pairwise' _ (· ≥ ·) ⟨fun _ _ h1 h2 ↦ le_antisymm h2 h1⟩ _ _
            (Multiset.pairwise_sort _ _) hpair ?_
          exact Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq]; rfl)
        rw [hsort]
        rfl
      rw [hrow]
      omega

/-- Sum of squared character degrees for `n - λ_1 ≤ 1` (`main.tex` L242):
`∑_{λ ⊢ n, n - λ_1 ≤ 1} (f^λ)^2 = (f^{(n-1, 1)})^2 + (f^{(n)})^2 = (n - 1)^2 + 1` for `2 ≤ n`. -/
theorem cdf_odd_sum_eq {n : ℕ} (hn : 2 ≤ n) :
    (∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦ n - firstRowLen μ ≤ 1),
        (standardCount (YoungDiagram.ofPartition μ)) ^ 2) =
      (standardCount (YoungDiagram.ofPartition (hookTwoPartition n hn))) ^ 2 +
        (standardCount (YoungDiagram.ofPartition (Nat.Partition.indiscrete n))) ^ 2 ∧
    (standardCount (YoungDiagram.ofPartition (hookTwoPartition n hn))) ^ 2 +
        (standardCount (YoungDiagram.ofPartition (Nat.Partition.indiscrete n))) ^ 2 =
      (n - 1) ^ 2 + 1 := by
  have hne : Nat.Partition.indiscrete n ≠ hookTwoPartition n hn := by
    intro hEq
    have hcard := congrArg (fun p : n.Partition ↦ p.parts.card) hEq
    rw [Nat.Partition.indiscrete_parts (by omega), hookTwoPartition_parts n hn,
      Multiset.card_singleton, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton] at hcard
    omega
  rw [filter_sub_firstRowLen_le_one hn, Finset.sum_pair hne, add_comm]
  have h1 : standardCount (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)) = 1 := by
    rw [← finrank_spechtModule, finrank_spechtModule_indiscrete]
  have h2 : standardCount (YoungDiagram.ofPartition (hookTwoPartition n hn)) = n - 1 :=
    standardCount_hookTwoPartition n hn
  refine ⟨rfl, ?_⟩
  rw [h1, h2, one_pow]

/-- **Cameron--Deza--Frankl bound for odd `n`** (`main.tex` L240--243):
for every odd `n`, `M(n) ≤ (n - 1)^2 + 1`. -/
theorem maxEvenIntersecting_le_odd {n : ℕ} (hn : Odd n) :
    maxEvenIntersecting n ≤ (n - 1) ^ 2 + 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn.pos) with h1 | hn2
  · rw [← h1]
    have hle : maxEvenIntersecting 1 ≤ Fintype.card (Perm (Fin 1)) := by
      obtain ⟨F, _, hcard⟩ := exists_isEvenIntersecting_card_eq_maxEvenIntersecting 1
      rw [← hcard]
      exact Finset.card_le_univ F
    simpa using hle
  · rw [maxEvenIntersecting_eq_maxLIntersecting]
    let L : Finset ℕ := (Finset.range n).filter Even
    have hnot : ∀ a ∈ L, (a : ZMod 2) ≠ (n : ZMod 2) := fun a ha ↦ by
      have ha_even : Even a := (Finset.mem_filter.mp ha).2
      have ha0 : (a : ZMod 2) = 0 := by
        obtain ⟨k, rfl⟩ := ha_even
        simp [Nat.cast_add, show (k + k : ZMod 2) = 2 * k by ring, show (2 : ZMod 2) = 0 by decide]
      have hn1 : (n : ZMod 2) = 1 := by
        obtain ⟨k, rfl⟩ := hn
        simp [Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
      rw [ha0, hn1]
      decide
    have hres : ∃ S : Finset (ZMod 2), #S ≤ 1 ∧ ∀ a ∈ L, (a : ZMod 2) ∈ S :=
      ⟨{0}, by simp, fun a ha ↦ by
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp ha).2
        simp [Nat.cast_add, show (k + k : ZMod 2) = 2 * k by ring, show (2 : ZMod 2) = 0 by decide]⟩
    have hcdf := cameron_deza_frankl_bound Nat.prime_two L hnot hres
    have hsum := cdf_odd_sum_eq (by omega : 2 ≤ n)
    change maxLIntersecting n L ≤ (n - 1) ^ 2 + 1
    exact hcdf.trans_eq (hsum.1.trans hsum.2)

end CameronDezaFranklMain

end Papers.arxiv_2609_21645
