module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Xiao, "Schanuel Integration and
   Euler Characteristic of Semi-algebraic Sets", arXiv:2607.07180,
   https://arxiv.org/abs/2607.07180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RealAlgebraic.BorelMooreComparison
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2607_07180.BasisIndependence
public import Papers.arxiv_2607_07180.ConvexEuler
public import Papers.arxiv_2607_07180.SimplicialCells

import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SemialgebraicTriangulation

/-!
# Schanuel--Euler Characteristic: Invariance, Comparison, and Formulas

Formalization of Section 5 (lines 735--1006) and the introduction comparison claims (Section 1,
lines 73--86) of `arXiv:2607.07180`:
- Proposition 5.1 (`prop:semialgebraic-isomorphism-preserves-euler`): invariance of
  `schanuelEulerChar` under semialgebraic homeomorphisms via the graph `Γ_ψ`.
- Corollary 5.2 (`cor:cell-euler-characteristic`): `schanuelEulerChar ((0, 1)^k) = (-1)^k`,
  general semialgebraic `k`-cells, and `IsSnocCAD` / `TauCeti.IsCAD` cells.
- CAD & Borel--Moore comparison (lines 840--853 and Section 1, lines 75--86): agreement of
  `schanuelEulerChar` with `TauCeti.realSemialgebraicEulerChar`, `RealAlgebraic.borelMooreEulerChar`
  (including `ZMod 2` coefficients), and `TauCeti.eulerChar`.
- Corollary 5.3 (`cor:compact-simplicial-euler-characteristic`): simplicial complex Euler
  characteristic formula `∑ σ ∈ K, (-1)^(dim σ)` for both geometric and abstract simplicial
  complexes, plus triangulation existence for compact semialgebraic sets.
- Proposition 5.4 (`prop:coproduct-formula`): finite disjoint additivity.
- Corollary 5.5 (`cor:inclusion-exclusion`): inclusion--exclusion
  `χ(A ∪ B) = χ(A) + χ(B) - χ(A ∩ B)`.
- Proposition 5.6 (`prop:product-formula`): multiplicativity `χ(A × B) = χ(A) χ(B)`.
- Concrete non-vacuity evaluations on spheres `S^n` (`S^1`, `S^2`), the punctured open unit disk in
  `ℝ^2`, standard simplices, inclusion--exclusion, and products.

## Source correspondence

`Euler_Characteristic_of_Semi_Algebraic_Sets.tex` (Section 1,
lines 73--86; Section 5, lines 735--1006): Propositions 5.1, 5.4, 5.6 and Corollaries 5.2, 5.3, 5.5.

## Formalization Notes

None.
-/

public section

open Finset FirstOrder FirstOrder.Language MvPolynomial Set Topology

namespace Papers.arxiv_2607_07180

/-! ### Section 1: Invariance under Semialgebraic Isomorphisms (Proposition 5.1) -/

section Prop5_1

private lemma stdIntegral_cast {a b : ℕ} (h : a = b) (f : (Fin a → ℝ) → ℝ) :
    stdIntegral f = stdIntegral (fun y : Fin b → ℝ ↦ f (y ∘ Fin.cast h)) := by
  subst h; rfl

private noncomputable def graphSet {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (ψ : ↥A ≃ₜ ↥B) : Set (Fin (n + m) → ℝ) :=
  (fun z : Fin (n + m) → ℝ ↦ z ∘ finSumFinEquiv) ⁻¹'
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ⁻¹' A.graphOn (subtypeExtend ψ))

private lemma mem_graphSet_iff {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (ψ : ↥A ≃ₜ ↥B) (z : Fin (n + m) → ℝ) :
    z ∈ graphSet ψ ↔
      z ∘ Fin.castAdd m ∈ A ∧ subtypeExtend ψ (z ∘ Fin.castAdd m) = z ∘ Fin.natAdd n := by
  rw [graphSet, Set.mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
  have h1 : (z ∘ finSumFinEquiv) ∘ Sum.inl = z ∘ Fin.castAdd m := by
    ext i; simp [Function.comp_def]
  have h2 : (z ∘ finSumFinEquiv) ∘ Sum.inr = z ∘ Fin.natAdd n := by
    ext j; simp [Function.comp_def]
  rw [h1, h2]

private lemma append_mem_graphSet_iff {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (ψ : ↥A ≃ₜ ↥B) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Fin.append x y ∈ graphSet ψ ↔ x ∈ A ∧ subtypeExtend ψ x = y := by
  rw [mem_graphSet_iff]
  have h1 : Fin.append x y ∘ Fin.castAdd m = x := by
    ext i; simp
  have h2 : Fin.append x y ∘ Fin.natAdd n = y := by
    ext j; simp
  rw [h1, h2]

private lemma schanuelEulerChar_graphSet {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    {ψ : ↥A ≃ₜ ↥B} (hψ : IsSemialgebraicHomeomorph ψ) :
    TauCeti.IsSemialgebraic (graphSet ψ) ∧
      schanuelEulerChar (graphSet ψ) = schanuelEulerChar A := by
  refine ⟨hψ.graph.preimage_comp finSumFinEquiv, ?_⟩
  rw [schanuelEulerChar_def, eulerCharFun_def, stdIntegral_append_eq (n := n) (m := m)]
  have hinner : ∀ x : Fin n → ℝ,
      stdIntegral (fun y : Fin m → ℝ ↦ (graphSet ψ).indicator (fun _ ↦ (1 : ℝ)) (Fin.append x y)) =
        A.indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ A
    · have hfib : (fun y : Fin m → ℝ ↦
          (graphSet ψ).indicator (fun _ ↦ (1 : ℝ)) (Fin.append x y)) =
          ({subtypeExtend ψ x} : Set (Fin m → ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y
        by_cases hy : y = subtypeExtend ψ x
        · have hm : Fin.append x y ∈ graphSet ψ := (append_mem_graphSet_iff ψ x y).mpr ⟨hx, hy.symm⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hy]
        · have hm : Fin.append x y ∉ graphSet ψ := fun h ↦
            hy ((append_mem_graphSet_iff ψ x y).mp h).2.symm
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hy]
      rw [hfib, Set.indicator_of_mem hx]
      exact schanuelEulerChar_singleton (subtypeExtend ψ x)
    · have hfib : (fun y : Fin m → ℝ ↦
          (graphSet ψ).indicator (fun _ ↦ (1 : ℝ)) (Fin.append x y)) = 0 := by
        ext y
        have hm : Fin.append x y ∉ graphSet ψ := fun h ↦
          hx ((append_mem_graphSet_iff ψ x y).mp h).1
        rw [Set.indicator_of_notMem hm, Pi.zero_apply]
      rw [hfib, stdIntegral_zero_fun, Set.indicator_of_notMem hx]
  rw [show (fun x : Fin n → ℝ ↦ stdIntegral
      (fun y : Fin m → ℝ ↦ (graphSet ψ).indicator (fun _ ↦ (1 : ℝ)) (Fin.append x y))) =
      A.indicator (fun _ ↦ (1 : ℝ)) from funext hinner]
  rfl

/-- **Proposition 5.1 (`prop:semialgebraic-isomorphism-preserves-euler`)**:
Every semialgebraic homeomorphism `ψ : ↥A ≃ₜ ↥B` between subsets of `ℝ^n` and `ℝ^m` preserves the
Schanuel--Euler characteristic: `schanuelEulerChar A = schanuelEulerChar B`. -/
theorem schanuelEulerChar_eq_of_isSemialgebraicHomeomorph {n m : ℕ}
    {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)} {ψ : ↥A ≃ₜ ↥B}
    (hψ : IsSemialgebraicHomeomorph ψ) :
    schanuelEulerChar A = schanuelEulerChar B := by
  obtain ⟨hΓ_sa, hΓA⟩ := schanuelEulerChar_graphSet hψ
  obtain ⟨_, hΓB⟩ := schanuelEulerChar_graphSet hψ.symm
  let e : Fin (n + m) ≃ Fin (m + n) :=
    (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin n) (Fin m))).trans finSumFinEquiv
  let σ : Equiv.Perm (Fin (n + m)) := e.trans (finCongr (Nat.add_comm m n))
  have he_left : ∀ (y : Fin (m + n) → ℝ), (y ∘ e) ∘ Fin.castAdd m = y ∘ Fin.natAdd m := by
    intro y; ext i; simp [e, Function.comp_def]
  have he_right : ∀ (y : Fin (m + n) → ℝ), (y ∘ e) ∘ Fin.natAdd n = y ∘ Fin.castAdd n := by
    intro y; ext j; simp [e, Function.comp_def]
  have hmem_iff : ∀ y : Fin (m + n) → ℝ, y ∈ graphSet ψ.symm ↔ y ∘ e ∈ graphSet ψ := by
    intro y
    rw [mem_graphSet_iff, mem_graphSet_iff, he_left, he_right]
    constructor
    · rintro ⟨hyB, hfy⟩
      have hxA : y ∘ Fin.natAdd m ∈ A := by
        have hmem := (ψ.symm ⟨y ∘ Fin.castAdd n, hyB⟩).2
        rwa [← subtypeExtend_apply_of_mem (⇑ψ.symm) hyB, hfy] at hmem
      refine ⟨hxA, ?_⟩
      rw [subtypeExtend_apply_of_mem (⇑ψ) hxA]
      have hinv : (⟨y ∘ Fin.natAdd m, hxA⟩ : ↥A) = ψ.symm ⟨y ∘ Fin.castAdd n, hyB⟩ :=
        Subtype.ext (hfy.symm.trans (subtypeExtend_apply_of_mem (⇑ψ.symm) hyB))
      calc
        (ψ ⟨y ∘ Fin.natAdd m, hxA⟩ : Fin m → ℝ)
            = (ψ (ψ.symm ⟨y ∘ Fin.castAdd n, hyB⟩) : Fin m → ℝ) :=
          congrArg (fun p : ↥A ↦ (ψ p : Fin m → ℝ)) hinv
        _ = y ∘ Fin.castAdd n := congrArg Subtype.val (ψ.apply_symm_apply ⟨y ∘ Fin.castAdd n, hyB⟩)
    · rintro ⟨hxA, hfx⟩
      have hyB : y ∘ Fin.castAdd n ∈ B := by
        have hmem := (ψ ⟨y ∘ Fin.natAdd m, hxA⟩).2
        rwa [← subtypeExtend_apply_of_mem (⇑ψ) hxA, hfx] at hmem
      refine ⟨hyB, ?_⟩
      rw [subtypeExtend_apply_of_mem (⇑ψ.symm) hyB]
      have hinv : (⟨y ∘ Fin.castAdd n, hyB⟩ : ↥B) = ψ ⟨y ∘ Fin.natAdd m, hxA⟩ :=
        Subtype.ext (hfx.symm.trans (subtypeExtend_apply_of_mem (⇑ψ) hxA))
      calc
        (ψ.symm ⟨y ∘ Fin.castAdd n, hyB⟩ : Fin n → ℝ)
            = (ψ.symm (ψ ⟨y ∘ Fin.natAdd m, hxA⟩) : Fin n → ℝ) :=
          congrArg (fun p : ↥B ↦ (ψ.symm p : Fin n → ℝ)) hinv
        _ = y ∘ Fin.natAdd m := congrArg Subtype.val (ψ.symm_apply_apply ⟨y ∘ Fin.natAdd m, hxA⟩)
  have hcomp_eq : ∀ y : Fin (m + n) → ℝ, (y ∘ Fin.cast (Nat.add_comm n m)) ∘ σ = y ∘ e := by
    intro y; ext i; rfl
  have hind_eq : (fun y : Fin (m + n) → ℝ ↦
      (graphSet ψ).indicator (fun _ ↦ (1 : ℝ)) ((y ∘ Fin.cast (Nat.add_comm n m)) ∘ σ)) =
      (graphSet ψ.symm).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    rw [hcomp_eq y]
    by_cases hy : y ∈ graphSet ψ.symm
    · rw [Set.indicator_of_mem ((hmem_iff y).mp hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt (hmem_iff y).mpr hy), Set.indicator_of_notMem hy]
  calc
    schanuelEulerChar A = schanuelEulerChar (graphSet ψ) := hΓA.symm
    _ = stdIntegral ((graphSet ψ).indicator (fun _ ↦ (1 : ℝ))) := rfl
    _ = stdIntegral (fun x ↦ (graphSet ψ).indicator (fun _ ↦ (1 : ℝ)) (x ∘ σ)) :=
        stdIntegral_perm_indicator_of_isSemialgebraic (graphSet ψ) hΓ_sa σ
    _ = stdIntegral (fun y : Fin (m + n) → ℝ ↦
          (graphSet ψ).indicator (fun _ ↦ (1 : ℝ)) ((y ∘ Fin.cast (Nat.add_comm n m)) ∘ σ)) :=
        stdIntegral_cast (Nat.add_comm n m) _
    _ = stdIntegral ((graphSet ψ.symm).indicator (fun _ ↦ (1 : ℝ))) :=
        congrArg stdIntegral hind_eq
    _ = schanuelEulerChar B := hΓB

end Prop5_1

/-! ### Section 2: CAD Cells, Borel--Moore Homology, and Comparison (Corollary 5.2) -/

section Cor5_2AndComparison

/-- The Schanuel--Euler characteristic of the open unit `k`-cube `(0, 1)^k` is `(-1)^k`. -/
theorem schanuelEulerChar_openCube (k : ℕ) :
    schanuelEulerChar (openCube k) = (-1 : ℝ) ^ k := by
  induction k with
  | zero => rw [openCube_zero, schanuelEulerChar_univ, pow_zero]
  | succ k ih =>
    have hstep : stepIntegral ((openCube (k + 1)).indicator (fun _ ↦ (1 : ℝ))) =
        fun x ↦ -((openCube k).indicator (fun _ ↦ (1 : ℝ)) x) := by
      ext x
      rw [stepIntegral_apply]
      by_cases hx : x ∈ openCube k
      · have hfib : (fun t ↦ (openCube (k + 1)).indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) =
            (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
          ext t
          have hm : Fin.snoc x t ∈ openCube (k + 1) ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
            rw [mem_openCube_iff]
            constructor
            · intro h; simpa using h (Fin.last k)
            · intro ht i; cases i using Fin.lastCases with
              | cast j => simpa using mem_openCube_iff.mp hx j
              | last => simpa using ht
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
          · rw [Set.indicator_of_mem (hm.mpr ht), Set.indicator_of_mem ht]
          · rw [Set.indicator_of_notMem (mt hm.mp ht), Set.indicator_of_notMem ht]
        rw [hfib, integral1D_indicator_Ioo zero_lt_one, Set.indicator_of_mem hx]
      · have hfib : (fun t ↦ (openCube (k + 1)).indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) =
            0 := by
          ext t
          rw [Set.indicator_of_notMem (fun h ↦ hx fun j ↦ by
            simpa using mem_openCube_iff.mp h j.castSucc), Pi.zero_apply]
        rw [hfib, integral1D_zero, Set.indicator_of_notMem hx, neg_zero]
    rw [schanuelEulerChar_def, eulerCharFun_def, stdIntegral_succ, hstep,
      stdIntegral_neg (isStdIntegrable_indicator_of_isSemialgebraic (isSemialgebraic_openCube k))]
    change -schanuelEulerChar (openCube k) = (-1 : ℝ) ^ (k + 1)
    rw [ih, pow_succ]
    ring

/-- **Corollary 5.2 (`cor:cell-euler-characteristic`)**:
If `C ⊆ ℝ^n` is semialgebraically homeomorphic to the open cube `(0, 1)^k`, then
`schanuelEulerChar C = (-1)^k`. -/
theorem schanuelEulerChar_eq_pow_of_isSemialgebraicHomeomorph_openCube {n k : ℕ}
    {C : Set (Fin n → ℝ)} {ψ : ↥C ≃ₜ ↥(openCube k)} (hψ : IsSemialgebraicHomeomorph ψ) :
    schanuelEulerChar C = (-1 : ℝ) ^ k :=
  (schanuelEulerChar_eq_of_isSemialgebraicHomeomorph hψ).trans (schanuelEulerChar_openCube k)

/-- Every `d`-dimensional cell `E` of a `Fin.snoc` CAD of `ℝ^n` satisfies
`schanuelEulerChar E = (-1)^d`. -/
theorem schanuelEulerChar_snocCAD_cell {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : IsSnocCAD n 𝒞)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) {d : ℕ}
    (hd : TauCeti.semialgebraicDim E = (d : WithBot ℕ∞)) :
    schanuelEulerChar E = (-1 : ℝ) ^ d := by
  obtain ⟨d', ψ, _, hd', hψ⟩ := h𝒞.exists_isSemialgebraicHomeomorph_openCube hE
  have hdd' : d = d' := by exact_mod_cast hd.symm.trans hd'
  subst hdd'
  exact schanuelEulerChar_eq_pow_of_isSemialgebraicHomeomorph_openCube hψ

/-- Every `d`-dimensional cell `E` of a standard `TauCeti.IsCAD` of `ℝ^n` satisfies
`schanuelEulerChar E = (-1)^d`. -/
theorem schanuelEulerChar_isCAD_cell {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : TauCeti.IsCAD n 𝒞)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) {d : ℕ}
    (hd : TauCeti.semialgebraicDim E = (d : WithBot ℕ∞)) :
    schanuelEulerChar E = (-1 : ℝ) ^ d := by
  let 𝒞' : Set (Set (Fin n → ℝ)) := Set.image (revCoord n) '' 𝒞
  have h𝒞' : IsSnocCAD n 𝒞' := by
    rw [isSnocCAD_def]
    convert h𝒞 using 1
    ext S; simp [𝒞', Set.image_image, revCoord_involutive]
  have hE_sa : TauCeti.IsSemialgebraic E := h𝒞.isSemialgebraic hE
  have heq : schanuelEulerChar E = schanuelEulerChar (revCoord n '' E) :=
    schanuelEulerChar_eq_of_isSemialgebraicHomeomorph (isSemialgebraicHomeomorph_revCoord hE_sa)
  have hdim : TauCeti.semialgebraicDim (revCoord n '' E) = (d : WithBot ℕ∞) := by
    rw [TauCeti.semialgebraicDim_image_of_isEmbedding (revCoord n).isEmbedding E, hd]
  rw [heq]
  exact schanuelEulerChar_snocCAD_cell h𝒞' (Set.mem_image_of_mem _ hE) hdim

/-- Finite additivity of `schanuelEulerChar` over pairwise disjoint families of semialgebraic
sets. -/
theorem schanuelEulerChar_biUnion_of_pairwiseDisjoint {n : ℕ} {ι : Type*}
    (s : Finset ι) (F : ι → Set (Fin n → ℝ))
    (hF_sa : ∀ i ∈ s, TauCeti.IsSemialgebraic (F i))
    (hF_disj : (s : Set ι).PairwiseDisjoint F) :
    schanuelEulerChar (⋃ i ∈ s, F i) = ∑ i ∈ s, schanuelEulerChar (F i) := by
  classical
  have hind : (⋃ i ∈ s, F i).indicator (fun _ ↦ (1 : ℝ)) =
      fun x ↦ ∑ i ∈ s, (F i).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    by_cases hx : x ∈ ⋃ i ∈ s, F i
    · rw [Set.indicator_of_mem hx]
      obtain ⟨i₀, hi₀, hxi₀⟩ := Set.mem_iUnion₂.mp hx
      rw [Finset.sum_eq_single i₀
          (fun j hj hne ↦ Set.indicator_of_notMem
            (Set.disjoint_left.mp (hF_disj hi₀ hj hne.symm) hxi₀) _)
          (fun hnot ↦ absurd hi₀ hnot),
        Set.indicator_of_mem hxi₀]
    · rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero]
      intro i hi
      exact Set.indicator_of_notMem (fun hxi ↦ hx (Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩)) _
  rw [schanuelEulerChar_def, eulerCharFun_def, hind, stdIntegral_finset_sum]
  · rfl
  · exact fun i hi ↦ isStdIntegrable_indicator_of_isSemialgebraic (hF_sa i hi)

private lemma exists_snocCAD_partition_of_isSemialgebraic {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) :
    ∃ (𝒞 : Set (Set (Fin n → ℝ))) (𝒜 : Finset (Set (Fin n → ℝ))),
      IsSnocCAD n 𝒞 ∧ (∀ C ∈ 𝒜, C ∈ 𝒞) ∧ (⋃ C ∈ 𝒜, C) = A := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hA.exists_eq_setOf_sign_eval
  let L : Finset (MvPolynomial (Fin n) ℝ) := Finset.univ.image p
  obtain ⟨𝒞, h𝒞_cad, _, _, _, h𝒞_inv⟩ := cad_theorem L
  let S : Set (Fin n → ℝ) := {x | Φ fun i ↦ SignType.sign (eval x (p i))}
  have hcad := h𝒞_cad n le_rfl
  have hadap : ∀ E ∈ 𝒞 n le_rfl, E ⊆ S ∨ Disjoint E S := fun E hE ↦
    TauCeti.subset_or_disjoint_setOf_sign (f := fun i x ↦ eval x (p i)) (fun i ↦
      h𝒞_inv n le_rfl E hE (p i) (by
        rw [iteratedProjPolyAt_self]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))) Φ
  let 𝒜 : Finset (Set (Fin n → ℝ)) := hcad.finite.toFinset.filter (· ⊆ S)
  have hUnion : (⋃ C ∈ 𝒜, C) = S := by
    rw [← hcad.sUnion_sep_subset hadap]
    ext x
    simp only [Set.mem_iUnion, Set.mem_sUnion, Set.mem_ofPred_eq, Finset.mem_filter,
      Set.Finite.mem_toFinset, exists_prop, 𝒜]
  exact ⟨𝒞 n le_rfl, 𝒜, hcad, fun C hC ↦ hcad.finite.mem_toFinset.mp (Finset.mem_filter.mp hC).1,
    hUnion⟩

/-- Cell-counting formula for `schanuelEulerChar` on a finite `IsSnocCAD` decomposition of `A`. -/
theorem schanuelEulerChar_eq_sum_snocCAD {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : IsSnocCAD n 𝒞)
    {A : Set (Fin n → ℝ)} {𝒜 : Finset (Set (Fin n → ℝ))} (h𝒜_mem : ∀ C ∈ 𝒜, C ∈ 𝒞)
    (h𝒜_eq : (⋃ C ∈ 𝒜, C) = A) :
    schanuelEulerChar A =
      ∑ C ∈ 𝒜, (-1 : ℝ) ^ ((TauCeti.semialgebraicDim C).unbotD 0).toNat := by
  rw [← h𝒜_eq, schanuelEulerChar_biUnion_of_pairwiseDisjoint 𝒜 (fun C ↦ C)
    (fun C hC ↦ h𝒞.isSemialgebraic (h𝒜_mem C hC))
    (h𝒞.isPartition.pairwiseDisjoint.subset fun C hC ↦ h𝒜_mem C hC)]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  obtain ⟨d, _, _, hd, _⟩ := h𝒞.exists_isSemialgebraicHomeomorph_openCube (h𝒜_mem C hC)
  have hdim_eq : ((TauCeti.semialgebraicDim C).unbotD 0).toNat = d := by
    rw [hd]; rfl
  rw [hdim_eq]
  exact schanuelEulerChar_snocCAD_cell h𝒞 (h𝒜_mem C hC) hd

/-- Cell-counting formula (Section 5, lines 840--846) for `schanuelEulerChar` on a finite
`TauCeti.IsCAD` cell decomposition `𝒜` of `A`. -/
theorem schanuelEulerChar_eq_sum_isCAD {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : TauCeti.IsCAD n 𝒞)
    {A : Set (Fin n → ℝ)} {𝒜 : Finset (Set (Fin n → ℝ))} (h𝒜_mem : ∀ C ∈ 𝒜, C ∈ 𝒞)
    (h𝒜_eq : (⋃ C ∈ 𝒜, C) = A) :
    schanuelEulerChar A =
      ∑ C ∈ 𝒜, (-1 : ℝ) ^ ((TauCeti.semialgebraicDim C).unbotD 0).toNat := by
  rw [← h𝒜_eq, schanuelEulerChar_biUnion_of_pairwiseDisjoint 𝒜 (fun C ↦ C)
    (fun C hC ↦ h𝒞.isSemialgebraic (h𝒜_mem C hC))
    (h𝒞.isPartition.pairwiseDisjoint.subset fun C hC ↦ h𝒜_mem C hC)]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  have hd : TauCeti.semialgebraicDim C =
      (((Language.ring.sum Language.order).oMinimalCellDim C : ℕ) : WithBot ℕ∞) :=
    h𝒞.semialgebraicDim_eq_oMinimalCellDim (h𝒜_mem C hC)
  have hdim_eq : ((TauCeti.semialgebraicDim C).unbotD 0).toNat =
      (Language.ring.sum Language.order).oMinimalCellDim C := by
    rw [hd]; rfl
  rw [hdim_eq]
  exact schanuelEulerChar_isCAD_cell h𝒞 (h𝒜_mem C hC) hd

/-- Cell-counting formula for any semialgebraic set `A` adapted to a `TauCeti.IsCAD` decomposition
`𝒞`. -/
theorem schanuelEulerChar_eq_sum_of_isAdapted_isCAD {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))}
    (h𝒞 : TauCeti.IsCAD n 𝒞) {A : Set (Fin n → ℝ)} (hadap : IsAdaptedCellDecomp 𝒞 A) :
    schanuelEulerChar A =
      ∑ C ∈ @Finset.filter _ (fun C ↦ C ⊆ A) (fun _ ↦ Classical.propDecidable _) h𝒞.finite.toFinset,
        (-1 : ℝ) ^ ((TauCeti.semialgebraicDim C).unbotD 0).toNat := by
  classical
  have hUnion : (⋃ C ∈ h𝒞.finite.toFinset.filter (fun C ↦ C ⊆ A), C) = A := by
    have hU := h𝒞.sUnion_sep_subset hadap
    conv_rhs => rw [← hU]
    ext x
    simp only [Set.mem_iUnion, Set.mem_sUnion, Set.mem_ofPred_eq, Finset.mem_filter,
      Set.Finite.mem_toFinset, exists_prop]
  exact schanuelEulerChar_eq_sum_isCAD h𝒞
    (fun C hC ↦ h𝒞.finite.mem_toFinset.mp (Finset.mem_filter.mp hC).1) hUnion

/-- **Comparison with van den Dries's CAD Euler characteristic** (Section 1, lines 81--86;
Section 5, lines 840--846): for every semialgebraic set `A ⊆ Fin n → ℝ`,
`schanuelEulerChar A = (TauCeti.realSemialgebraicEulerChar A : ℝ)`. -/
theorem schanuelEulerChar_eq_realSemialgebraicEulerChar {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) :
    schanuelEulerChar A = (TauCeti.realSemialgebraicEulerChar A : ℝ) := by
  classical
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  obtain ⟨𝒞, h𝒞, hadap⟩ := hA.exists_isCAD_subset_or_disjoint
  rw [hA.realSemialgebraicEulerChar_eq_cad h𝒞 hadap,
    decompEulerChar_eq_sum_filter h𝒞.finite A,
    schanuelEulerChar_eq_sum_of_isAdapted_isCAD h𝒞 hadap]
  push_cast
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hC𝒞 : C ∈ 𝒞 := h𝒞.finite.mem_toFinset.mp (Finset.mem_filter.mp hC).1
  obtain ⟨ι, hC_typed⟩ := h𝒞.isOMinimalCellDecomp.isOMinimalCell hC𝒞
  have hC_cell : (Language.ring.sum Language.order).IsOMinimalCell n C := ⟨ι, hC_typed⟩
  have hdim : TauCeti.semialgebraicDim C =
      (((Language.ring.sum Language.order).oMinimalCellDim C : ℕ) : WithBot ℕ∞) :=
    h𝒞.semialgebraicDim_eq_oMinimalCellDim hC𝒞
  have htoNat : ((TauCeti.semialgebraicDim C).unbotD 0).toNat =
      (Language.ring.sum Language.order).oMinimalCellDim C := by
    rw [hdim]; rfl
  rw [hC_cell.oMinimalCellEuler_eq_pow, htoNat]
  norm_cast

/-- **Borel--Moore comparison (locally closed sets)** (Section 5, lines 848--853):
on every locally closed semialgebraic subset `A ⊆ ℝ^n` and every division ring `k`,
`schanuelEulerChar A` equals `RealAlgebraic.borelMooreEulerChar k A`. -/
theorem schanuelEulerChar_eq_borelMooreEulerChar_of_isLocallyClosed (k : Type*) [DivisionRing k]
    {n : ℕ} {A : Set (Fin n → ℝ)} (hAlc : IsLocallyClosed A) (hAsa : TauCeti.IsSemialgebraic A) :
    schanuelEulerChar A = (RealAlgebraic.borelMooreEulerChar k A : ℝ) := by
  rw [schanuelEulerChar_eq_realSemialgebraicEulerChar hAsa,
    RealAlgebraic.borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_isLocallyClosed k hAlc hAsa]

/-- **Borel--Moore comparison (locally compact sets)** (Section 1, lines 75--79;
Section 5, lines 848--853): on every locally compact semialgebraic subset `A ⊆ ℝ^n` and every
division ring `k`, `schanuelEulerChar A = (RealAlgebraic.borelMooreEulerChar k A : ℝ)`. -/
theorem schanuelEulerChar_eq_borelMooreEulerChar_of_locallyCompact (k : Type*) [DivisionRing k]
    {n : ℕ} {A : Set (Fin n → ℝ)} [LocallyCompactSpace A] (hAsa : TauCeti.IsSemialgebraic A) :
    schanuelEulerChar A = (RealAlgebraic.borelMooreEulerChar k A : ℝ) := by
  rw [schanuelEulerChar_eq_realSemialgebraicEulerChar hAsa,
    RealAlgebraic.borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_locallyCompact k hAsa]

/-- **Borel--Moore comparison with `ℤ/2` coefficients** (Section 1, line 77):
on every locally compact semialgebraic subset `A ⊆ ℝ^n`,
`schanuelEulerChar A = (RealAlgebraic.borelMooreEulerChar (ZMod 2) A : ℝ)`. -/
theorem schanuelEulerChar_eq_borelMooreEulerChar_zmod_two_of_locallyCompact
    {n : ℕ} {A : Set (Fin n → ℝ)} [LocallyCompactSpace A] (hAsa : TauCeti.IsSemialgebraic A) :
    schanuelEulerChar A = (RealAlgebraic.borelMooreEulerChar (ZMod 2) A : ℝ) :=
  schanuelEulerChar_eq_borelMooreEulerChar_of_locallyCompact (ZMod 2) hAsa

/-- **Borel--Moore cell-sum comparison for arbitrary semialgebraic sets** (Section 1, lines 79--80;
Section 5, lines 848--853): if `A` is decomposed into finitely many CAD cells `𝒜 ⊆ 𝒞`, then both
`schanuelEulerChar A` and `∑ C ∈ 𝒜, borelMooreEulerChar k C` equal `∑ C ∈ 𝒜, (-1)^(dim C)`. -/
theorem schanuelEulerChar_eq_sum_borelMooreEulerChar_of_isCAD (k : Type*) [DivisionRing k]
    {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : TauCeti.IsCAD n 𝒞)
    {A : Set (Fin n → ℝ)} {𝒜 : Finset (Set (Fin n → ℝ))} (h𝒜_mem : ∀ C ∈ 𝒜, C ∈ 𝒞)
    (h𝒜_eq : (⋃ C ∈ 𝒜, C) = A) :
    schanuelEulerChar A = ∑ C ∈ 𝒜, (RealAlgebraic.borelMooreEulerChar k C : ℝ) := by
  rw [schanuelEulerChar_eq_sum_isCAD h𝒞 h𝒜_mem h𝒜_eq]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hC𝒞 := h𝒜_mem C hC
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  have hd : TauCeti.semialgebraicDim C =
      (((Language.ring.sum Language.order).oMinimalCellDim C : ℕ) : WithBot ℕ∞) :=
    h𝒞.semialgebraicDim_eq_oMinimalCellDim hC𝒞
  have htoNat : ((TauCeti.semialgebraicDim C).unbotD 0).toNat =
      (Language.ring.sum Language.order).oMinimalCellDim C := by
    rw [hd]; rfl
  rw [RealAlgebraic.isCAD_borelMooreEulerChar_cell_eq_pow k h𝒞 hC𝒞 hd, htoNat]
  norm_cast

/-- **CW Euler characteristic comparison (compact sets)**: on every compact semialgebraic subset
`S ⊆ ℝ^n`, `schanuelEulerChar S = (TauCeti.eulerChar S : ℝ)`. -/
theorem schanuelEulerChar_eq_cwEulerChar_of_isCompact {n : ℕ} {S : Set (Fin n → ℝ)}
    (hScomp : IsCompact S) (hSsa : TauCeti.IsSemialgebraic S) :
    let _ : TauCeti.FiniteCWType S :=
      TauCeti.finiteCWType_of_isCompact_isSemialgebraic hScomp hSsa
    schanuelEulerChar S = (TauCeti.eulerChar S : ℝ) := by
  intro _
  rw [schanuelEulerChar_eq_realSemialgebraicEulerChar hSsa,
    RealAlgebraic.eulerChar_eq_realSemialgebraicEulerChar_of_isCompact hScomp hSsa]

end Cor5_2AndComparison

/-! ### Section 3: Compact Simplicial Complexes and Triangulation (Corollary 5.3) -/

section Cor5_3

/-- **Corollary 5.3 (`cor:compact-simplicial-euler-characteristic`, geometric complexes)**:
If `A ⊆ ℝ^n` is semialgebraically homeomorphic to the space `K.space` of a finite geometric
simplicial complex `K` in `ℝ^m`, then `schanuelEulerChar A = ∑ σ ∈ K.faces, (-1)^(σ.card - 1)`. -/
theorem schanuelEulerChar_eq_sum_simplicialComplex_of_isSemialgebraicHomeomorph {n m : ℕ}
    {A : Set (Fin n → ℝ)} (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite)
    {ψ : ↥A ≃ₜ ↥K.space} (hψ : IsSemialgebraicHomeomorph ψ) :
    schanuelEulerChar A = ∑ σ ∈ hK.toFinset, (-1 : ℝ) ^ (σ.card - 1) := by
  rw [schanuelEulerChar_eq_of_isSemialgebraicHomeomorph hψ]
  have hUnion : (⋃ σ ∈ hK.toFinset, geomOpenSimplex σ) = K.space := by
    rw [space_eq_biUnion_geomOpenSimplex K]
    ext x
    simp
  rw [← hUnion, schanuelEulerChar_biUnion_of_pairwiseDisjoint hK.toFinset geomOpenSimplex
    (fun σ hσ ↦ isSemialgebraic_geomOpenSimplex (K.indep (hK.mem_toFinset.mp hσ)))
    ((pairwiseDisjoint_geomOpenSimplex K).subset fun σ hσ ↦ hK.mem_toFinset.mp hσ)]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσK : σ ∈ K.faces := hK.mem_toFinset.mp hσ
  exact schanuelEulerChar_eq_pow_of_isSemialgebraicHomeomorph_openCube
    (isSemialgebraicHomeomorph_geomOpenSimplexHomeomorphOpenCube
      (K.nonempty_of_mem_faces hσK) (K.indep hσK))

/-- The Schanuel--Euler characteristic of the Euclidean realization
`(abstractAsGeomSimplicialComplex K).space` of an abstract simplicial complex `K` on `Fin m`
equals `∑ σ ∈ K.faces, (-1)^(σ.card - 1)`. -/
theorem schanuelEulerChar_abstractAsGeomSimplicialComplex {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) :
    schanuelEulerChar (abstractAsGeomSimplicialComplex K).space =
      ∑ σ ∈ (Set.toFinite K.faces).toFinset, (-1 : ℝ) ^ (σ.card - 1) := by
  classical
  let hfin := Set.toFinite K.faces
  have hUnion :
      (⋃ σ ∈ hfin.toFinset, geomOpenSimplex (σ.image (fun i : Fin m ↦ Pi.single i (1 : ℝ)))) =
        (abstractAsGeomSimplicialComplex K).space := by
    rw [abstractAsGeomSimplicialComplex_space_eq_biUnion K]
    ext x
    simp
  rw [← hUnion, schanuelEulerChar_biUnion_of_pairwiseDisjoint hfin.toFinset
    (fun σ ↦ geomOpenSimplex (σ.image (fun i : Fin m ↦ Pi.single i (1 : ℝ))))
    (fun σ hσ ↦ isSemialgebraic_geomOpenSimplex ((abstractAsGeomSimplicialComplex K).indep
      ((mem_abstractAsGeomSimplicialComplex_faces_iff K _).mpr
        ⟨σ, hfin.mem_toFinset.mp hσ, rfl⟩)))
    ((pairwiseDisjoint_geomOpenSimplex_abstractAsGeomSimplicialComplex K).subset fun σ hσ ↦
      hfin.mem_toFinset.mp hσ)]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  obtain ⟨ψ, hψ⟩ :=
    exists_isSemialgebraicHomeomorph_openCube_of_mem_faces K (hfin.mem_toFinset.mp hσ)
  exact schanuelEulerChar_eq_pow_of_isSemialgebraicHomeomorph_openCube hψ

/-- **Corollary 5.3 (`cor:compact-simplicial-euler-characteristic`, abstract complexes)**:
If `A ⊆ ℝ^n` is semialgebraically homeomorphic to `(abstractAsGeomSimplicialComplex K).space`
for `K : AbstractSimplicialComplex (Fin m)`, then
`schanuelEulerChar A = ∑ σ ∈ K.faces, (-1)^(σ.card - 1)`. -/
theorem schanuelEulerChar_eq_sum_abstractSimplicialComplex_of_isSemialgebraicHomeomorph {n m : ℕ}
    {A : Set (Fin n → ℝ)} (K : AbstractSimplicialComplex (Fin m))
    {ψ : ↥A ≃ₜ ↥(abstractAsGeomSimplicialComplex K).space} (hψ : IsSemialgebraicHomeomorph ψ) :
    schanuelEulerChar A = ∑ σ ∈ (Set.toFinite K.faces).toFinset, (-1 : ℝ) ^ (σ.card - 1) :=
  (schanuelEulerChar_eq_of_isSemialgebraicHomeomorph hψ).trans
    (schanuelEulerChar_abstractAsGeomSimplicialComplex K)

/-- **Triangulation form of Corollary 5.3**: every compact semialgebraic set `A ⊆ ℝ^n` admits a
finite triangulation `Φ : K.Realization ≃ₜ ↥A` (`K : AbstractSimplicialComplex (Fin m)`) with
`schanuelEulerChar A = ∑ σ ∈ K.faces, (-1)^(σ.card - 1)`. -/
theorem exists_triangulation_schanuelEulerChar_eq_sum {n : ℕ} {A : Set (Fin n → ℝ)}
    (hAcomp : IsCompact A) (hAsa : TauCeti.IsSemialgebraic A) :
    ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m)) (_ : K.Realization ≃ₜ ↥A),
      schanuelEulerChar A = ∑ σ ∈ (Set.toFinite K.faces).toFinset, (-1 : ℝ) ^ (σ.card - 1) := by
  obtain ⟨m, K, Φ, _, _, _⟩ := AlgebraicGeometry.exists_triangulation_compact_semialgebraic
    hAcomp hAsa (T := Fin.elim0) (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    (fun j ↦ Fin.elim0 j)
  refine ⟨m, K, Φ, ?_⟩
  have heqBM : RealAlgebraic.borelMooreEulerChar ℚ ↥A =
      RealAlgebraic.borelMooreEulerChar ℚ ↥(abstractAsGeomSimplicialComplex K).space :=
    (RealAlgebraic.borelMooreEulerChar_eq_of_homeomorph ℚ Φ.symm).trans
      (RealAlgebraic.borelMooreEulerChar_eq_of_homeomorph ℚ (realizationHomeomorphSpace K))
  rw [schanuelEulerChar_eq_borelMooreEulerChar_of_isLocallyClosed ℚ
      hAcomp.isClosed.isLocallyClosed hAsa,
    heqBM,
    ← schanuelEulerChar_eq_borelMooreEulerChar_of_isLocallyClosed ℚ
      (isCompact_abstractAsGeomSimplicialComplex_space K).isClosed.isLocallyClosed
      (isSemialgebraic_abstractAsGeomSimplicialComplex_space K),
    schanuelEulerChar_abstractAsGeomSimplicialComplex K]

end Cor5_3

/-! ### Section 4: Coproduct, Inclusion--Exclusion, and Product Formulas -/

section Prop5_4_To_Prop5_6

/-- **Proposition 5.4 (`prop:coproduct-formula`)**:
For disjoint semialgebraic sets `A, B ⊆ ℝ^n`, `schanuelEulerChar (A ∪ B) = χ(A) + χ(B)`. -/
theorem schanuelEulerChar_union_of_disjoint {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) (hB : TauCeti.IsSemialgebraic B) (hdisj : Disjoint A B) :
    schanuelEulerChar (A ∪ B) = schanuelEulerChar A + schanuelEulerChar B := by
  rw [schanuelEulerChar_def, eulerCharFun_def, Set.indicator_union_of_disjoint hdisj]
  exact stdIntegral_add (isStdIntegrable_indicator_of_isSemialgebraic hA)
    (isStdIntegrable_indicator_of_isSemialgebraic hB)

/-- **Corollary 5.5 (`cor:inclusion-exclusion`, additive form)**:
For arbitrary semialgebraic sets `A, B ⊆ ℝ^n`,
`χ(A ∪ B) + χ(A ∩ B) = χ(A) + χ(B)`. -/
theorem schanuelEulerChar_union_add_inter {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) (hB : TauCeti.IsSemialgebraic B) :
    schanuelEulerChar (A ∪ B) + schanuelEulerChar (A ∩ B) =
      schanuelEulerChar A + schanuelEulerChar B := by
  have hAB : TauCeti.IsSemialgebraic (A ∩ B) := hA.inter hB
  have hAsB : TauCeti.IsSemialgebraic (A \ B) := hA.sdiff hB
  have hBsA : TauCeti.IsSemialgebraic (B \ A) := hB.sdiff hA
  have h1 : A ∪ B = (A \ B ∪ B \ A) ∪ A ∩ B := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have h2 : A = (A \ B) ∪ (A ∩ B) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have h3 : B = (B \ A) ∪ (A ∩ B) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hd12 : Disjoint (A \ B) (B \ A) := Set.disjoint_left.mpr fun _ h1' h2' ↦ h2'.2 h1'.1
  have hd123 : Disjoint (A \ B ∪ B \ A) (A ∩ B) :=
    Set.disjoint_left.mpr fun _ h1' h2' ↦ h1'.elim (fun h ↦ h.2 h2'.2) (fun h ↦ h.2 h2'.1)
  have hdA : Disjoint (A \ B) (A ∩ B) :=
    Set.disjoint_left.mpr fun _ h1' h2' ↦ h1'.2 h2'.2
  have hdB : Disjoint (B \ A) (A ∩ B) :=
    Set.disjoint_left.mpr fun _ h1' h2' ↦ h1'.2 h2'.1
  have hU : schanuelEulerChar (A ∪ B) =
      schanuelEulerChar (A \ B) + schanuelEulerChar (B \ A) + schanuelEulerChar (A ∩ B) := by
    conv_lhs => rw [h1]
    rw [schanuelEulerChar_union_of_disjoint (hAsB.union hBsA) hAB hd123,
      schanuelEulerChar_union_of_disjoint hAsB hBsA hd12]
  have hAeq : schanuelEulerChar A = schanuelEulerChar (A \ B) + schanuelEulerChar (A ∩ B) := by
    conv_lhs => rw [h2]; exact schanuelEulerChar_union_of_disjoint hAsB hAB hdA
  have hBeq : schanuelEulerChar B = schanuelEulerChar (B \ A) + schanuelEulerChar (A ∩ B) := by
    conv_lhs => rw [h3]; exact schanuelEulerChar_union_of_disjoint hBsA hAB hdB
  linarith

/-- **Corollary 5.5 (`cor:inclusion-exclusion`)**:
For arbitrary semialgebraic sets `A, B ⊆ ℝ^n`,
`χ(A ∪ B) = χ(A) + χ(B) - χ(A ∩ B)`. -/
theorem schanuelEulerChar_union {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) (hB : TauCeti.IsSemialgebraic B) :
    schanuelEulerChar (A ∪ B) =
      schanuelEulerChar A + schanuelEulerChar B - schanuelEulerChar (A ∩ B) := by
  linarith [schanuelEulerChar_union_add_inter hA hB]

/-- **Proposition 5.6 (`prop:product-formula`, `Fin.appendEquiv` form)**:
For semialgebraic sets `A ⊆ ℝ^n` and `B ⊆ ℝ^m`,
`schanuelEulerChar (Fin.appendEquiv n m '' (A ×ˢ B)) = χ(A) * χ(B)`. -/
theorem schanuelEulerChar_image_appendEquiv_prod {n m : ℕ} {A : Set (Fin n → ℝ)}
    {B : Set (Fin m → ℝ)} (hA : TauCeti.IsSemialgebraic A) (hB : TauCeti.IsSemialgebraic B) :
    schanuelEulerChar (Fin.appendEquiv n m '' (A ×ˢ B)) =
      schanuelEulerChar A * schanuelEulerChar B := by
  obtain ⟨𝒞, 𝒜, h𝒞, h𝒜_mem, h𝒜_eq⟩ := exists_snocCAD_partition_of_isSemialgebraic hB
  have hprod_eq : Fin.appendEquiv n m '' (A ×ˢ B) =
      ⋃ C ∈ 𝒜, (Fin.appendEquiv n m '' (A ×ˢ C)) := by
    ext z
    simp only [Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, y, ⟨hxA, hyB⟩, rfl⟩
      rw [← h𝒜_eq] at hyB
      obtain ⟨C, hC, hyC⟩ := Set.mem_iUnion₂.mp hyB
      exact ⟨C, hC, x, y, ⟨hxA, hyC⟩, rfl⟩
    · rintro ⟨C, hC, x, y, ⟨hxA, hyC⟩, rfl⟩
      refine ⟨x, y, ⟨hxA, h𝒜_eq ▸ Set.mem_iUnion₂.mpr ⟨C, hC, hyC⟩⟩, rfl⟩
  have hdisj : (𝒜 : Set (Set (Fin m → ℝ))).PairwiseDisjoint
      (fun C ↦ Fin.appendEquiv n m '' (A ×ˢ C)) := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
    have hp_eq := (Fin.appendEquiv n m).injective heq
    have hy_eq : p₁.2 = p₂.2 := (congrArg Prod.snd hp_eq).symm
    exact Set.disjoint_left.mp
      (h𝒞.isPartition.pairwiseDisjoint (h𝒜_mem C₁ hC₁) (h𝒜_mem C₂ hC₂) hne)
      hp₁.2 (hy_eq ▸ hp₂.2)
  rw [hprod_eq, schanuelEulerChar_biUnion_of_pairwiseDisjoint 𝒜
    (fun C ↦ Fin.appendEquiv n m '' (A ×ˢ C))
    (fun C hC ↦ hA.image_appendEquiv_prod (h𝒞.isSemialgebraic (h𝒜_mem C hC)))
    hdisj]
  have hcell : ∀ C ∈ 𝒜, schanuelEulerChar (Fin.appendEquiv n m '' (A ×ˢ C)) =
      schanuelEulerChar C * schanuelEulerChar A := by
    intro C hC
    obtain ⟨d, _, _, hd, _⟩ := h𝒞.exists_isSemialgebraicHomeomorph_openCube (h𝒜_mem C hC)
    rw [schanuelEulerChar_def, eulerCharFun_def, stdIntegral_append_eq (n := n) (m := m)]
    have hinner : ∀ x : Fin n → ℝ,
        stdIntegral (fun y : Fin m → ℝ ↦
          (Fin.appendEquiv n m '' (A ×ˢ C)).indicator (fun _ ↦ (1 : ℝ)) (Fin.append x y)) =
          (-1 : ℝ) ^ d * A.indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x
      have hmem_iff : ∀ y : Fin m → ℝ,
          Fin.append x y ∈ Fin.appendEquiv n m '' (A ×ˢ C) ↔ x ∈ A ∧ y ∈ C := by
        intro y
        change Fin.appendEquiv n m (x, y) ∈ Fin.appendEquiv n m '' (A ×ˢ C) ↔ _
        rw [(Fin.appendEquiv n m).injective.mem_set_image, Set.mem_prod]
      by_cases hx : x ∈ A
      · have hfib : (fun y : Fin m → ℝ ↦
            (Fin.appendEquiv n m '' (A ×ˢ C)).indicator (fun _ ↦ (1 : ℝ)) (Fin.append x y)) =
            C.indicator (fun _ ↦ (1 : ℝ)) := by
          ext y
          by_cases hy : y ∈ C
          · rw [Set.indicator_of_mem ((hmem_iff y).mpr ⟨hx, hy⟩), Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem (fun h ↦ hy ((hmem_iff y).mp h).2),
              Set.indicator_of_notMem hy]
        rw [hfib, Set.indicator_of_mem hx, mul_one]
        exact stdIntegral_snocCell h𝒞 (h𝒜_mem C hC) hd
      · have hfib : (fun y : Fin m → ℝ ↦
            (Fin.appendEquiv n m '' (A ×ˢ C)).indicator (fun _ ↦ (1 : ℝ)) (Fin.append x y)) =
            0 := by
          ext y
          rw [Set.indicator_of_notMem (fun h ↦ hx ((hmem_iff y).mp h).1), Pi.zero_apply]
        rw [hfib, stdIntegral_zero_fun, Set.indicator_of_notMem hx, mul_zero]
    rw [show (fun x : Fin n → ℝ ↦ stdIntegral (fun y : Fin m → ℝ ↦
          (Fin.appendEquiv n m '' (A ×ˢ C)).indicator (fun _ ↦ (1 : ℝ)) (Fin.append x y))) =
        fun x ↦ (-1 : ℝ) ^ d * A.indicator (fun _ ↦ (1 : ℝ)) x from funext hinner,
      stdIntegral_const_mul _ (isStdIntegrable_indicator_of_isSemialgebraic hA),
      ← schanuelEulerChar_snocCAD_cell h𝒞 (h𝒜_mem C hC) hd]
    rfl
  rw [Finset.sum_congr rfl hcell, ← Finset.sum_mul,
    ← schanuelEulerChar_biUnion_of_pairwiseDisjoint 𝒜 (fun C ↦ C)
      (fun C hC ↦ h𝒞.isSemialgebraic (h𝒜_mem C hC))
      (h𝒞.isPartition.pairwiseDisjoint.subset fun C hC ↦ h𝒜_mem C hC),
    h𝒜_eq, mul_comm]

/-- **Proposition 5.6 (`prop:product-formula`, integral form)**:
`stdIntegral (1_{A × B}) = stdIntegral (1_A) * stdIntegral (1_B)` via `Fin.appendEquiv n m`. -/
theorem stdIntegral_indicator_image_appendEquiv_prod {n m : ℕ} {A : Set (Fin n → ℝ)}
    {B : Set (Fin m → ℝ)} (hA : TauCeti.IsSemialgebraic A) (hB : TauCeti.IsSemialgebraic B) :
    stdIntegral ((Fin.appendEquiv n m '' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ))) =
      stdIntegral (A.indicator (fun _ ↦ (1 : ℝ))) *
        stdIntegral (B.indicator (fun _ ↦ (1 : ℝ))) :=
  schanuelEulerChar_image_appendEquiv_prod hA hB

private lemma image_appendEquiv_prod_eq_setOf {n m : ℕ} (A : Set (Fin n → ℝ))
    (B : Set (Fin m → ℝ)) :
    Fin.appendEquiv n m '' (A ×ˢ B) =
      {z : Fin (n + m) → ℝ | z ∘ Fin.castAdd m ∈ A ∧ z ∘ Fin.natAdd n ∈ B} := by
  ext z
  rw [Equiv.image_eq_preimage_symm]
  rfl

/-- **Proposition 5.6 (`prop:product-formula`, coordinate-slice form)**:
For semialgebraic sets `A ⊆ ℝ^n` and `B ⊆ ℝ^m`,
`schanuelEulerChar {z | z ∘ castAdd m ∈ A ∧ z ∘ natAdd n ∈ B} = χ(A) * χ(B)`. -/
theorem schanuelEulerChar_prod_set {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) (hB : TauCeti.IsSemialgebraic B) :
    schanuelEulerChar {z : Fin (n + m) → ℝ | z ∘ Fin.castAdd m ∈ A ∧ z ∘ Fin.natAdd n ∈ B} =
      schanuelEulerChar A * schanuelEulerChar B := by
  rw [← image_appendEquiv_prod_eq_setOf]
  exact schanuelEulerChar_image_appendEquiv_prod hA hB

/-- **Proposition 5.6 (`prop:product-formula`, coordinate-slice integral form)**:
`stdIntegral (1_{z | z ∘ castAdd ∈ A ∧ z ∘ natAdd ∈ B}) = stdIntegral (1_A) * stdIntegral (1_B)`. -/
theorem stdIntegral_indicator_prod_set {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) (hB : TauCeti.IsSemialgebraic B) :
    stdIntegral ({z : Fin (n + m) → ℝ |
        z ∘ Fin.castAdd m ∈ A ∧ z ∘ Fin.natAdd n ∈ B}.indicator (fun _ ↦ (1 : ℝ))) =
      stdIntegral (A.indicator (fun _ ↦ (1 : ℝ))) *
        stdIntegral (B.indicator (fun _ ↦ (1 : ℝ))) :=
  schanuelEulerChar_prod_set hA hB

end Prop5_4_To_Prop5_6

/-! ### Section 5: Concrete Non-Vacuity Evaluations -/

section ConcreteWitnesses

/-- The Schanuel--Euler characteristic of the unit `n`-sphere `TauCeti.unitSphereLocus n` is
`1 + (-1)^n`. -/
theorem schanuelEulerChar_unitSphereLocus (n : ℕ) :
    schanuelEulerChar (TauCeti.unitSphereLocus n) = 1 + (-1 : ℝ) ^ n := by
  rw [schanuelEulerChar_eq_borelMooreEulerChar_of_isLocallyClosed ℚ
      (TauCeti.isClosed_unitSphereLocus n).isLocallyClosed
      (TauCeti.isSemialgebraic_unitSphereLocus n),
    RealAlgebraic.borelMooreEulerChar_unitSphereLocus]
  norm_cast

/-- Concrete witness: the Schanuel--Euler characteristic of the unit circle `S¹` is `0`. -/
theorem schanuelEulerChar_unitSphereLocus_one :
    schanuelEulerChar (TauCeti.unitSphereLocus 1) = 0 := by
  rw [schanuelEulerChar_unitSphereLocus]
  norm_num

/-- Concrete witness: the Schanuel--Euler characteristic of the unit `2`-sphere `S²` is `2`. -/
theorem schanuelEulerChar_unitSphereLocus_two :
    schanuelEulerChar (TauCeti.unitSphereLocus 2) = 2 := by
  rw [schanuelEulerChar_unitSphereLocus]
  norm_num

/-- Concrete witness: the open unit disk in `ℝ²` has Schanuel--Euler characteristic `1`. -/
theorem schanuelEulerChar_openUnitDisk_fin_two :
    schanuelEulerChar {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1} = 1 := by
  let D : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 < 1}
  have hD_ne : D.Nonempty := ⟨0, by norm_num [D]⟩
  have hD_open : IsOpen D :=
    isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have hD_conv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have hxy : 2 * (x 0 * y 0 + x 1 * y 1) ≤ (x 0 ^ 2 + x 1 ^ 2) + (y 0 ^ 2 + y 1 ^ 2) := by
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    have hquad : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
        a ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + b ^ 2 * (y 0 ^ 2 + y 1 ^ 2) +
          a * b * (2 * (x 0 * y 0 + x 1 * y 1)) := by ring
    have hle1 : a ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + b ^ 2 * (y 0 ^ 2 + y 1 ^ 2) +
        a * b * (2 * (x 0 * y 0 + x 1 * y 1)) ≤
        a * (a + b) * (x 0 ^ 2 + x 1 ^ 2) + b * (a + b) * (y 0 ^ 2 + y 1 ^ 2) := by
      nlinarith [mul_nonneg ha hb]
    have hlt1 : a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) < 1 := by
      rcases lt_or_eq_of_le ha with ha_pos | ha0
      · have h1 : a * (x 0 ^ 2 + x 1 ^ 2) < a * 1 := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * (y 0 ^ 2 + y 1 ^ 2) ≤ b * 1 := mul_le_mul_of_nonneg_left hy.le hb
        linarith
      · have hb1 : b = 1 := by linarith
        simp only [← ha0, hb1, zero_mul, one_mul, zero_add]
        exact hy
    change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 < 1
    rw [hquad]
    calc
      a ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + b ^ 2 * (y 0 ^ 2 + y 1 ^ 2) +
          a * b * (2 * (x 0 * y 0 + x 1 * y 1))
          ≤ a * (a + b) * (x 0 ^ 2 + x 1 ^ 2) + b * (a + b) * (y 0 ^ 2 + y 1 ^ 2) := hle1
      _ = a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) := by rw [hab, mul_one, mul_one]
      _ < 1 := hlt1
  rw [schanuelEulerChar_of_isOpen_convex hD_ne hD_conv hD_open]
  norm_num

/-- Concrete witness: the punctured open unit disk in `ℝ²` has Schanuel--Euler characteristic
`0`. -/
theorem schanuelEulerChar_puncturedOpenDisk :
    schanuelEulerChar {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x ≠ 0} = 0 := by
  let P : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x ≠ 0}
  let D : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 < 1}
  have hun : P ∪ {(0 : Fin 2 → ℝ)} = D := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, P, D]
    refine ⟨fun h ↦ h.elim And.left fun h0 ↦ by rw [h0]; norm_num, fun hx ↦ ?_⟩
    by_cases h0 : x = 0
    · exact Or.inr h0
    · exact Or.inl ⟨hx, h0⟩
  have hdisj : Disjoint P {(0 : Fin 2 → ℝ)} :=
    Set.disjoint_singleton_right.mpr fun h ↦ h.2 rfl
  have hadd := schanuelEulerChar_union_of_disjoint
    RealAlgebraic.isSemialgebraic_puncturedOpenDisk (TauCeti.isSemialgebraic_singleton 0) hdisj
  rw [hun, schanuelEulerChar_openUnitDisk_fin_two, schanuelEulerChar_singleton] at hadd
  linarith

/-- Concrete witness: every standard closed `d`-simplex has Schanuel--Euler characteristic `1`. -/
theorem schanuelEulerChar_stdClosedSimplex (d : ℕ) :
    schanuelEulerChar (stdClosedSimplex d) = 1 := by
  have hne : (stdClosedSimplex d).Nonempty := ⟨Pi.single 0 1, fun i ↦ by
    by_cases hi : i = 0 <;> simp [hi], by simp⟩
  have hconv : Convex ℝ (stdClosedSimplex d) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2, mul_one]
    exact hab
  exact schanuelEulerChar_of_isCompact_convex hne (isCompact_stdClosedSimplex d) hconv

/-- Concrete witness: every standard open `d`-simplex has Schanuel--Euler characteristic
`(-1)^d`. -/
theorem schanuelEulerChar_stdOpenSimplex (d : ℕ) :
    schanuelEulerChar (stdOpenSimplex d) = (-1 : ℝ) ^ d :=
  schanuelEulerChar_eq_pow_of_isSemialgebraicHomeomorph_openCube
    (isSemialgebraicHomeomorph_stdOpenSimplexHomeomorphOpenCube d)

/-- Concrete product witness: the cylinder `S² × (0, 1)^3` in `ℝ^6` has Schanuel--Euler
characteristic `-2`. -/
theorem schanuelEulerChar_unitSphereTwo_prod_openCubeThree :
    schanuelEulerChar
      (Fin.appendEquiv 3 3 '' (TauCeti.unitSphereLocus 2 ×ˢ openCube 3)) = -2 := by
  rw [schanuelEulerChar_image_appendEquiv_prod
      (TauCeti.isSemialgebraic_unitSphereLocus 2) (isSemialgebraic_openCube 3),
    schanuelEulerChar_unitSphereLocus_two, schanuelEulerChar_openCube]
  norm_num

end ConcreteWitnesses

end Papers.arxiv_2607_07180
