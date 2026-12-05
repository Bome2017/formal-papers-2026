module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_40291.EulerianProjector
public import Papers.arxiv_2609_40291.GeneralMagnusShuffle
public import Papers.arxiv_2609_40291.SpanningTreeSurvivalBase
public import Papers.arxiv_2609_40291.TreePosets
public import Papers.arxiv_2609_40291.WordAlgebra

import Mathlib.Tactic.Ring
import Papers.arxiv_2609_40291.ConvolutionLogarithm
import Papers.arxiv_2609_40291.FriedrichsCriterion
import Papers.arxiv_2609_40291.SolomonIdempotent

/-!
# Linear-Extension Polynomials, Swap-Invariance Block Constancy, and Orientation Scaling

This module provides the foundational algebraic identities from Section 5.2 of
`arXiv:2609.40291v1` used in `MuruaTreeCoefficients`, proved under standard Lean axioms:

- Linear-extension word polynomial `linearExtWordPoly` (`eq:linear-extension-polynomial`), block
  orthonormality under `wordPairing`, and proper-time correspondence `regionWordEquiv_graphRegion`
  (`eq:ThetaGLinearExtensions`).
- Adjacent incomparable-swap invariance `wordPairing_adjointEulerianProj_eq_of_swap` proved via
  `convLogId_lift_of_isPrimitive` and `eulerianProj_eq_convLogId`, and inversion-count block
  constancy for `linearExtWordPoly` and `signWordSum`.
- Orientation scaling `signOrderGraph_orientationsOf` and `signWordSum_orientationsOf` across
  arbitrary pure orientations `g₀, g ∈ orientationsOf G`.

## Main declarations

- `Papers.«arxiv-2609.40291».linearExtWordPoly`,
  `Papers.«arxiv-2609.40291».wordPairing_wordOfPerm_linearExtWordPoly`,
  `Papers.«arxiv-2609.40291».wordPairing_wordOfPerm_linearExtWordPoly_disjoint`,
  `Papers.«arxiv-2609.40291».regionWordEquiv_graphRegion`.
- `Papers.«arxiv-2609.40291».wordPairing_adjointEulerianProj_eq_of_swap`,
  `Papers.«arxiv-2609.40291».wordPairing_adjointEulerianProj_eq_of_mem_linearExtensionFinset`,
  `Papers.«arxiv-2609.40291».wordPairing_adjointEulerianProj_linearExtWordPoly_eq_of_mem_self`,
  `Papers.«arxiv-2609.40291».wordPairing_adjointEulerianProj_linearExtWordPoly_eq_of_mem`,
  `Papers.«arxiv-2609.40291».wordPairing_adjointEulerianProj_signWordSum_eq_of_mem`.
- `Papers.«arxiv-2609.40291».signOrderGraph_orientationsOf`,
  `Papers.«arxiv-2609.40291».signWordSum_orientationsOf`.

## Source correspondence

- `arXiv:2609.40291v1`, Section 5.2 (`eq:linear-extension-polynomial`, `eq:ThetaGLinearExtensions`,
  block constancy via `convLogId_lift_of_isPrimitive`, and relative-flip orientation scaling).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators

/-! ### Linear-extension word polynomial and proper-time correspondence -/

/-- Linear-extension word polynomial `L_g = ∑_{ρ ∈ LE(g)} w_ρ` associated with an oriented
multigraph `g` (`eq:linear-extension-polynomial`). -/
noncomputable def linearExtWordPoly (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) : FreeAlgebra R (Fin n) :=
  ∑ ρ ∈ linearExtensionFinset g, wordOfPerm R ρ

/-- Unfolding characterization of `linearExtWordPoly`. -/
lemma linearExtWordPoly_def (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n) :
    linearExtWordPoly R g = ∑ ρ ∈ linearExtensionFinset g, wordOfPerm R ρ := by
  rfl

/-- `linearExtWordPoly R g` lies in `multilinearSubspace R n`. -/
theorem linearExtWordPoly_mem_multilinearSubspace (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) : linearExtWordPoly R g ∈ multilinearSubspace R n :=
  Submodule.sum_mem _ fun ρ _ ↦ wordOfPerm_mem_multilinearSubspace R ρ

/-- For `1 ≤ n`, `linearExtWordPoly R g` has vanishing counit. -/
@[simp]
theorem wordEpsilon_linearExtWordPoly (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (g : OrientedMultigraph n) : wordEpsilon R (Fin n) (linearExtWordPoly R g) = 0 := by
  rw [linearExtWordPoly_def, map_sum]
  exact Finset.sum_eq_zero fun ρ _ ↦ wordEpsilon_wordOfPerm R hn ρ

/-- Pairing `wordOfPerm R γ` against `linearExtWordPoly R g` tests `γ ∈ linearExtensionFinset g`. -/
@[simp]
theorem wordPairing_wordOfPerm_linearExtWordPoly (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) (γ : Equiv.Perm (Fin n)) :
    wordPairing (wordOfPerm R γ) (linearExtWordPoly R g) =
      if γ ∈ linearExtensionFinset g then 1 else 0 := by
  classical
  rw [linearExtWordPoly_def, map_sum]
  simp only [wordPairing_wordOfPerm, Finset.sum_ite_eq]

/-- Linear-extension block orthogonality: for distinct orientations `g ≠ g'` of `G` and
`γ ∈ linearExtensionFinset g`, `⟨w_γ, L_{g'}⟩ = 0`. -/
theorem wordPairing_wordOfPerm_linearExtWordPoly_disjoint (R : Type*) [CommRing R] {n : ℕ}
    {G : UndirectedMultigraph n} {g g' : OrientedMultigraph n} (hg : g ∈ orientationsOf G)
    (hg' : g' ∈ orientationsOf G) (hne : g ≠ g') {γ : Equiv.Perm (Fin n)}
    (hγ : γ ∈ linearExtensionFinset g) :
    wordPairing (wordOfPerm R γ) (linearExtWordPoly R g') = 0 := by
  rw [wordPairing_wordOfPerm_linearExtWordPoly]
  have hnot : γ ∉ linearExtensionFinset g' :=
    Finset.disjoint_left.mp (disjoint_linearExtensionFinset hg hg' hne) hγ
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- Proper-time causal indicator `Θ_g` viewed as a function on `DistinctProperTimes n`. -/
noncomputable def graphRegionFun (n : ℕ) (g : OrientedMultigraph n) :
    DistinctProperTimes n → ℝ :=
  fun τ ↦ graphRegion g τ.1

/-- Unfolding characterization of `graphRegionFun`. -/
lemma graphRegionFun_def (n : ℕ) (g : OrientedMultigraph n) :
    graphRegionFun n g = fun τ : DistinctProperTimes n ↦ graphRegion g τ.1 := by
  rfl

/-- Pointwise evaluation of `graphRegionFun`. -/
@[simp]
lemma graphRegionFun_apply (n : ℕ) (g : OrientedMultigraph n) (τ : DistinctProperTimes n) :
    graphRegionFun n g τ = graphRegion g τ.1 := by
  rfl

private lemma graphRegionFun_eq_sum_orderedRegionFun (n : ℕ) (g : OrientedMultigraph n) :
    graphRegionFun n g = ∑ f ∈ linearExtensionFinset g, orderedRegionFun n f := by
  ext τ
  simp only [graphRegionFun_apply, Finset.sum_apply, orderedRegionFun_apply]
  exact graphRegion_eq_sum_orderedRegion g τ.2

/-- Every graph causal region `Θ_g` belongs to `RegionSpace n`. -/
theorem graphRegion_mem_regionSpace (n : ℕ) (g : OrientedMultigraph n) :
    graphRegionFun n g ∈ RegionSpace n := by
  rw [graphRegionFun_eq_sum_orderedRegionFun]
  exact Submodule.sum_mem _ fun f _ ↦ orderedRegionFun_mem_regionSpace n f

/-- Under `𝒯 = regionWordEquiv n`, the causal graph region `Θ_g` maps to `L_g`
(`eq:ThetaGLinearExtensions`). -/
theorem regionWordEquiv_graphRegion (n : ℕ) (g : OrientedMultigraph n) :
    regionWordEquiv n ⟨graphRegionFun n g, graphRegion_mem_regionSpace n g⟩ =
      ⟨linearExtWordPoly ℝ g, linearExtWordPoly_mem_multilinearSubspace ℝ g⟩ := by
  ext1
  have hmem : (⟨graphRegionFun n g, graphRegion_mem_regionSpace n g⟩ : RegionSpace n) =
      ∑ f ∈ linearExtensionFinset g,
        ⟨orderedRegionFun n f, orderedRegionFun_mem_regionSpace n f⟩ := by
    ext1
    rw [Submodule.coe_sum]
    exact graphRegionFun_eq_sum_orderedRegionFun n g
  rw [hmem, map_sum, Submodule.coe_sum]
  simp only [regionWordEquiv_orderedRegionFun, linearExtWordPoly_def]

/-! ### Adjacent incomparable swaps and block constancy under `adjointEulerianProj` -/

private lemma lift_wordBasis_ofList {R A B : Type*} [CommRing R] (f : B → FreeAlgebra R A) :
    ∀ L : List B, FreeAlgebra.lift R f (wordBasis R (FreeMonoid.ofList L)) = (L.map f).prod
  | [] => by
    have h1 : (FreeMonoid.ofList ([] : List B) : FreeMonoid B) = 1 := rfl
    simp [h1]
  | b :: bs => by
    have h1 : FreeMonoid.ofList (b :: bs) = FreeMonoid.of b * FreeMonoid.ofList bs := rfl
    rw [h1, wordBasis_mul, wordBasis_of, map_mul, FreeAlgebra.lift_ι_apply,
      lift_wordBasis_ofList f bs, List.map_cons, List.prod_cons]

private lemma wordBasis_ofList_eq_prod {R A : Type*} [CommRing R] :
    ∀ L : List A, wordBasis R (FreeMonoid.ofList L) = (L.map (FreeAlgebra.ι R)).prod
  | [] => by
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    simp [h1]
  | a :: as => by
    have h1 : FreeMonoid.ofList (a :: as) = FreeMonoid.of a * FreeMonoid.ofList as := rfl
    rw [h1, wordBasis_mul, wordBasis_of, wordBasis_ofList_eq_prod as,
      List.map_cons, List.prod_cons]

private lemma list_ofFn_split {α : Type*} {m : ℕ} (g : Fin m → α) (p : Fin m) :
    List.ofFn g =
      (List.ofFn fun i : Fin p.1 ↦ g ⟨i.1, by omega⟩) ++
        g p :: (List.ofFn fun i : Fin (m - 1 - p.1) ↦ g ⟨p.1 + 1 + i.1, by omega⟩) := by
  have hp := p.isLt
  refine List.ext_getElem (by simp; omega) fun k hk _ ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.getElem_cons, List.length_ofFn]
  by_cases hkp : k < p.1
  · simp [hkp]
  · rw [dite_eq_right hkp]
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hkp) with rfl | hpk
    · simp
    · have hnz : k - p.1 ≠ 0 := by omega
      simp only [hnz, dite_false]
      congr 1; ext; dsimp only; omega

private lemma list_ofFn_split2 {α : Type*} {m : ℕ} (g : Fin (m + 1) → α) {p : Fin m} :
    List.ofFn g =
      (List.ofFn fun i : Fin p.1 ↦ g ⟨i.1, by omega⟩) ++
        g p.castSucc :: g p.succ ::
          (List.ofFn fun i : Fin (m - 1 - p.1) ↦ g ⟨p.1 + 2 + i.1, by omega⟩) := by
  have hp := p.isLt
  refine List.ext_getElem (by simp; omega) fun k hk _ ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.getElem_cons, List.length_ofFn]
  by_cases hkp : k < p.1
  · simp [hkp]
  · rw [dite_eq_right hkp]
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hkp) with rfl | hpk
    · simp; rfl
    · have hnz : k - p.1 ≠ 0 := by omega
      simp only [hnz, dite_false]
      by_cases hkp1 : k = p.1 + 1
      · have hz1 : k - p.1 - 1 = 0 := by omega
        simp only [hz1, dite_true]
        congr 1; exact Fin.ext hkp1
      · have hnz1 : k - p.1 - 1 ≠ 0 := by omega
        simp only [hnz1, dite_false]
        congr 1; ext; dsimp only; omega

private lemma swap_adj_lt_iff {n : ℕ} (j : Fin (n - 1)) (x y : Fin n)
    (hxy : ¬ ((x.1 = j.1 ∧ y.1 = j.1 + 1) ∨ (x.1 = j.1 + 1 ∧ y.1 = j.1))) :
    Equiv.swap (⟨j.1, by omega⟩ : Fin n) ⟨j.1 + 1, by omega⟩ x <
      Equiv.swap (⟨j.1, by omega⟩ : Fin n) ⟨j.1 + 1, by omega⟩ y ↔ x < y := by
  rcases j with ⟨j, hj⟩
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def] at *
  split_ifs <;> simp_all <;> omega

private lemma fin_strictMono_perm_eq_one {n : ℕ} (π : Equiv.Perm (Fin n)) (h : StrictMono π) :
    π = 1 := by
  let iso : Fin n ≃o Fin n := h.orderIsoOfSurjective _ π.surjective
  have hiso : iso = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  exact Equiv.ext fun k ↦ congr_arg (fun f : Fin n ≃o Fin n ↦ f k) hiso

private lemma exists_adj_descent_of_ne_one {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (hne : π ≠ 1) :
    ∃ j : Fin (n - 1), π ⟨j.1 + 1, by omega⟩ < π ⟨j.1, by omega⟩ := by
  by_contra h
  push Not at h
  apply hne
  refine fin_strictMono_perm_eq_one π fun a b hab ↦ ?_
  have hstep : ∀ (d : ℕ) (x : ℕ) (hx : x + d + 1 < n),
      π ⟨x, by omega⟩ < π ⟨x + d + 1, hx⟩ := by
    intro d
    induction d with
    | zero =>
      intro x hx
      have hle := h ⟨x, by omega⟩
      exact lt_of_le_of_ne hle fun heq ↦ by
        have hinv := congr_arg Fin.val (π.injective heq)
        dsimp only at hinv; omega
    | succ d ih =>
      intro x hx
      have hle := h ⟨x + d + 1, by omega⟩
      have hlt : π ⟨x + d + 1, by omega⟩ < π ⟨x + d + 2, by omega⟩ :=
        lt_of_le_of_ne hle fun heq ↦ by
          have hinv := congr_arg Fin.val (π.injective heq)
          dsimp only at hinv; omega
      exact lt_trans (ih x (by omega)) hlt
  have hlt : (a : ℕ) < (b : ℕ) := hab
  have heq : (b : ℕ) = (a : ℕ) + ((b : ℕ) - (a : ℕ) - 1) + 1 := by omega
  convert hstep ((b : ℕ) - (a : ℕ) - 1) (a : ℕ) (by omega) using 2
  ext; exact heq

private def invFinset {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ π p.2 < π p.1

private lemma card_invFinset_mul_swap_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin (n - 1))
    (hdesc : π ⟨j.1 + 1, by omega⟩ < π ⟨j.1, by omega⟩) :
    (invFinset (π * Equiv.swap ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩)).card <
      (invFinset π).card := by
  let j₀ : Fin n := ⟨j.1, by omega⟩
  let j₁ : Fin n := ⟨j.1 + 1, by omega⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap j₀ j₁
  let π' : Equiv.Perm (Fin n) := π * s
  have hmem : (j₀, j₁) ∈ invFinset π := by
    rw [invFinset, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, show j₀ < j₁ by simp [j₀, j₁, Fin.lt_def], hdesc⟩
  have hmap : ∀ p ∈ invFinset π', (s p.1, s p.2) ∈ (invFinset π).erase (j₀, j₁) := by
    intro ⟨a, b⟩ hp
    rw [invFinset, Finset.mem_filter] at hp
    rcases hp with ⟨_, hab, hdesc'⟩
    have hnot : ¬ ((a = j₀ ∧ b = j₁) ∨ (a = j₁ ∧ b = j₀)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have hπ1 : π' j₀ = π j₁ := by simp [π', s, Equiv.swap_apply_left]
        have hπ2 : π' j₁ = π j₀ := by simp [π', s, Equiv.swap_apply_right]
        rw [hπ1, hπ2] at hdesc'
        exact lt_asymm hdesc hdesc'
      · exact lt_asymm (show j₀ < j₁ by simp [j₀, j₁, Fin.lt_def]) hab
    have hsab : s a < s b := by
      refine (swap_adj_lt_iff j a b fun h ↦ hnot ?_).mpr hab
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
    have hne_pair : (s a, s b) ≠ (j₀, j₁) := by
      intro h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      apply hnot
      refine Or.inr ⟨s.injective ?_, s.injective ?_⟩
      · simpa [s, Equiv.swap_apply_right] using h1
      · simpa [s, Equiv.swap_apply_left] using h2
    rw [Finset.mem_erase, invFinset, Finset.mem_filter]
    refine ⟨hne_pair, Finset.mem_univ _, hsab, ?_⟩
    simpa [π', s, Equiv.Perm.mul_apply, Equiv.swap_swap] using hdesc'
  have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ (s p.1, s p.2)) (invFinset π') := by
    intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (s.injective h1) (s.injective h2)
  have hle : (invFinset π').card ≤ ((invFinset π).erase (j₀, j₁)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
  rw [Finset.card_erase_of_mem hmem] at hle
  have hpos : 0 < (invFinset π).card := Finset.card_pos.mpr ⟨(j₀, j₁), hmem⟩
  change (invFinset π').card < (invFinset π).card
  omega

private lemma wordPairing_adjointEulerianProj_eq_of_swap_succ {m : ℕ} (hm : 1 ≤ m)
    (Q : FreeAlgebra ℝ (Fin (m + 1))) (j : Fin m) (γ : Equiv.Perm (Fin (m + 1)))
    (hswap : ∀ (σ : Equiv.Perm (Fin (m + 1))) (p : Fin m),
      σ p.castSucc = γ j.castSucc → σ p.succ = γ j.succ →
      wordPairing (wordOfPerm ℝ σ) Q =
        wordPairing (wordOfPerm ℝ (σ * Equiv.swap p.castSucc p.succ)) Q) :
    wordPairing (wordOfPerm ℝ γ) (adjointEulerianProj Q) =
      wordPairing (wordOfPerm ℝ (γ * Equiv.swap j.castSucc j.succ))
        (adjointEulerianProj Q) := by
  let u : Fin (m + 1) := γ j.castSucc
  let v : Fin (m + 1) := γ j.succ
  let γ' : Equiv.Perm (Fin (m + 1)) := γ * Equiv.swap j.castSucc j.succ
  let idx : Fin m → Fin (m + 1) := j.castSucc.succAbove
  let f : Fin m → FreeAlgebra ℝ (Fin (m + 1)) := fun k ↦
    if k = j then ⁅FreeAlgebra.ι ℝ u, FreeAlgebra.ι ℝ v⁆ else FreeAlgebra.ι ℝ (γ (idx k))
  have hf_prim : ∀ k : Fin m, IsPrimitive (f k) := fun k ↦ by
    dsimp only [f]
    split_ifs
    · refine isPrimitive_of_mem_lieSpan ((lieSpan ℝ (Fin (m + 1))).lie_mem ?_ ?_)
      · rw [lieSpan_def]; exact LieSubalgebra.subset_lieSpan (Set.mem_range_self u)
      · rw [lieSpan_def]; exact LieSubalgebra.subset_lieSpan (Set.mem_range_self v)
    · exact (isPrimitive_iff _).mpr (shuffleCoprod_ι ℝ (Fin (m + 1)) _)
  have hf_eps : ∀ k : Fin m, wordEpsilon ℝ (Fin (m + 1)) (f k) = 0 := fun k ↦ by
    dsimp only [f]
    split_ifs
    · have hlie : ⁅FreeAlgebra.ι ℝ u, FreeAlgebra.ι ℝ v⁆ =
          FreeAlgebra.ι ℝ u * FreeAlgebra.ι ℝ v - FreeAlgebra.ι ℝ v * FreeAlgebra.ι ℝ u := rfl
      rw [hlie, map_sub, map_mul, map_mul, wordEpsilon_ι, wordEpsilon_ι, mul_zero, sub_self]
    · exact wordEpsilon_ι ℝ (Fin (m + 1)) _
  have hhole_bij (x : Fin (m + 1)) :
      Function.Bijective (fun o : Option (Fin m) ↦ Option.elim o x x.succAbove) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h ↦ ?_, by simp⟩
    rcases a with _ | i <;> rcases b with _ | k
    · rfl
    · exact absurd h.symm (Fin.succAbove_ne x k)
    · exact absurd h (Fin.succAbove_ne x i)
    · exact congrArg some (Fin.succAbove_right_injective h)
  let holeEquiv (x : Fin (m + 1)) : Option (Fin m) ≃ Fin (m + 1) :=
    Equiv.ofBijective _ (hhole_bij x)
  have hhole_none : ∀ x : Fin (m + 1), (holeEquiv x).symm x = none :=
    fun x ↦ (holeEquiv x).symm_apply_eq.mpr rfl
  have hhole_some : ∀ (x : Fin (m + 1)) (q : Fin m),
      (holeEquiv x).symm (x.succAbove q) = some q :=
    fun x q ↦ (holeEquiv x).symm_apply_eq.mpr rfl
  let σOf (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
    let p : Fin m := τ⁻¹ j
    γ * ((holeEquiv p.castSucc).symm.trans ((Equiv.optionCongr τ).trans (holeEquiv j.castSucc)))
  have hσOf_0 : ∀ τ : Equiv.Perm (Fin m), σOf τ (τ⁻¹ j).castSucc = u := fun τ ↦ by
    simp [σOf, holeEquiv, hhole_none, u]
  have hσOf_1 : ∀ τ : Equiv.Perm (Fin m), σOf τ (τ⁻¹ j).succ = v := fun τ ↦ by
    let p := τ⁻¹ j
    have hp : p.succ = p.castSucc.succAbove p := (Fin.succAbove_castSucc_self p).symm
    have hj : j.castSucc.succAbove j = j.succ := Fin.succAbove_castSucc_self j
    have hτp : τ p = j := τ.apply_symm_apply j
    simp only [σOf, Equiv.Perm.mul_apply, Equiv.trans_apply]
    rw [hp, hhole_some, Equiv.optionCongr_apply, Option.map_some, hτp]
    change γ (j.castSucc.succAbove j) = v
    rw [hj]
  have hσOf_succAbove : ∀ (τ : Equiv.Perm (Fin m)) (q : Fin m),
      σOf τ ((τ⁻¹ j).castSucc.succAbove q) = γ (idx (τ q)) := fun τ q ↦ by
    simp only [σOf, Equiv.Perm.mul_apply, Equiv.trans_apply]
    rw [hhole_some, Equiv.optionCongr_apply, Option.map_some]
    rfl
  have hlift : ∀ τ : Equiv.Perm (Fin m),
      FreeAlgebra.lift ℝ f (wordOfPerm ℝ τ) =
        wordOfPerm ℝ (σOf τ) -
          wordOfPerm ℝ (σOf τ * Equiv.swap (τ⁻¹ j).castSucc (τ⁻¹ j).succ) := fun τ ↦ by
    let p : Fin m := τ⁻¹ j
    let σ : Equiv.Perm (Fin (m + 1)) := σOf τ
    let σ' : Equiv.Perm (Fin (m + 1)) := σ * Equiv.swap p.castSucc p.succ
    have hp0 : σ p.castSucc = u := hσOf_0 τ
    have hp1 : σ p.succ = v := hσOf_1 τ
    have hL : FreeAlgebra.lift ℝ f (wordOfPerm ℝ τ) =
        (List.ofFn fun i : Fin p.1 ↦ f (τ ⟨i.1, by omega⟩)).prod *
          (FreeAlgebra.ι ℝ u * FreeAlgebra.ι ℝ v - FreeAlgebra.ι ℝ v * FreeAlgebra.ι ℝ u) *
          (List.ofFn fun i : Fin (m - 1 - p.1) ↦ f (τ ⟨p.1 + 1 + i.1, by omega⟩)).prod := by
      rw [wordOfPerm_def, wordOfTuple_def, lift_wordBasis_ofList, List.map_ofFn,
        list_ofFn_split (f ∘ τ) p, List.prod_append, List.prod_cons, Function.comp_apply,
        show τ p = j from τ.apply_symm_apply j]
      have hfj : f j = FreeAlgebra.ι ℝ u * FreeAlgebra.ι ℝ v -
          FreeAlgebra.ι ℝ v * FreeAlgebra.ι ℝ u := by simp [f]; rfl
      rw [hfj, ← mul_assoc]
      dsimp only [Function.comp_apply]
    have hpref : (List.ofFn fun i : Fin p.1 ↦ f (τ ⟨i.1, by omega⟩)) =
        List.ofFn fun i : Fin p.1 ↦ FreeAlgebra.ι ℝ (σ ⟨i.1, by omega⟩) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hip : i < p.1 := by simpa using hi
      have hne : τ ⟨i, by omega⟩ ≠ j := fun hτ ↦ by
        have h1 : (⟨i, by omega⟩ : Fin m) = p := τ.injective (hτ.trans (τ.apply_symm_apply j).symm)
        have hval := congr_arg Fin.val h1; dsimp only at hval; omega
      simp only [List.getElem_ofFn, f, hne, ↓reduceIte]
      have hlt : (⟨i, by omega⟩ : Fin m) < p := hip
      have hsa : p.castSucc.succAbove ⟨i, by omega⟩ = ⟨i, by omega⟩ :=
        Fin.succAbove_castSucc_of_lt p _ hlt
      rw [← hσOf_succAbove τ ⟨i, by omega⟩, hsa]
    have hsuff : (List.ofFn fun i : Fin (m - 1 - p.1) ↦ f (τ ⟨p.1 + 1 + i.1, by omega⟩)) =
        List.ofFn fun i : Fin (m - 1 - p.1) ↦ FreeAlgebra.ι ℝ (σ ⟨p.1 + 2 + i.1, by omega⟩) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hi' : i < m - 1 - p.1 := by simpa using hi
      have hne : τ ⟨p.1 + 1 + i, by omega⟩ ≠ j := fun hτ ↦ by
        have h1 : (⟨p.1 + 1 + i, by omega⟩ : Fin m) = p :=
          τ.injective (hτ.trans (τ.apply_symm_apply j).symm)
        have hval := congr_arg Fin.val h1; dsimp only at hval; omega
      simp only [List.getElem_ofFn, f, hne, ↓reduceIte]
      have hle : p ≤ ⟨p.1 + 1 + i, by omega⟩ := by simp [Fin.le_def]; omega
      have hsa : p.castSucc.succAbove ⟨p.1 + 1 + i, by omega⟩ = ⟨p.1 + 2 + i, by omega⟩ := by
        rw [Fin.succAbove_castSucc_of_le p _ hle]; ext; simp; omega
      rw [← hσOf_succAbove τ ⟨p.1 + 1 + i, by omega⟩, hsa]
    have hσ_eq : wordOfPerm ℝ σ =
        (List.ofFn fun i : Fin p.1 ↦ FreeAlgebra.ι ℝ (σ ⟨i.1, by omega⟩)).prod *
          (FreeAlgebra.ι ℝ u * FreeAlgebra.ι ℝ v) *
          (List.ofFn fun i : Fin (m - 1 - p.1) ↦
            FreeAlgebra.ι ℝ (σ ⟨p.1 + 2 + i.1, by omega⟩)).prod := by
      rw [wordOfPerm_def, wordOfTuple_def, wordBasis_ofList_eq_prod, List.map_ofFn,
        list_ofFn_split2 (FreeAlgebra.ι ℝ ∘ σ) (p := p), List.prod_append, List.prod_cons,
        List.prod_cons, Function.comp_apply, Function.comp_apply, hp0, hp1]
      simp only [mul_assoc, Function.comp_apply]
    have hσ'_eq : wordOfPerm ℝ σ' =
        (List.ofFn fun i : Fin p.1 ↦ FreeAlgebra.ι ℝ (σ ⟨i.1, by omega⟩)).prod *
          (FreeAlgebra.ι ℝ v * FreeAlgebra.ι ℝ u) *
          (List.ofFn fun i : Fin (m - 1 - p.1) ↦
            FreeAlgebra.ι ℝ (σ ⟨p.1 + 2 + i.1, by omega⟩)).prod := by
      rw [wordOfPerm_def, wordOfTuple_def, wordBasis_ofList_eq_prod, List.map_ofFn,
        list_ofFn_split2 (FreeAlgebra.ι ℝ ∘ σ') (p := p), List.prod_append, List.prod_cons,
        List.prod_cons, Function.comp_apply, Function.comp_apply]
      have hp' : (List.ofFn fun i : Fin p.1 ↦ (FreeAlgebra.ι ℝ ∘ σ') ⟨i.1, by omega⟩) =
          List.ofFn fun i : Fin p.1 ↦ FreeAlgebra.ι ℝ (σ ⟨i.1, by omega⟩) := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        have hip : i < p.1 := by simpa using hi
        have hne0 : (⟨i, by omega⟩ : Fin (m + 1)) ≠ p.castSucc := by simp [Fin.ext_iff]; omega
        have hne1 : (⟨i, by omega⟩ : Fin (m + 1)) ≠ p.succ := by simp [Fin.ext_iff]; omega
        simp only [List.getElem_ofFn, Function.comp_apply, σ', Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      have hs' : (List.ofFn fun i : Fin (m - 1 - p.1) ↦
            (FreeAlgebra.ι ℝ ∘ σ') ⟨p.1 + 2 + i.1, by omega⟩) =
          List.ofFn fun i : Fin (m - 1 - p.1) ↦
            FreeAlgebra.ι ℝ (σ ⟨p.1 + 2 + i.1, by omega⟩) := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        have hi' : i < m - 1 - p.1 := by simpa using hi
        have hne0 : (⟨p.1 + 2 + i, by omega⟩ : Fin (m + 1)) ≠ p.castSucc := by
          simp [Fin.ext_iff]; omega
        have hne1 : (⟨p.1 + 2 + i, by omega⟩ : Fin (m + 1)) ≠ p.succ := by
          simp [Fin.ext_iff]; omega
        simp only [List.getElem_ofFn, Function.comp_apply, σ', Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      have hv0 : σ' p.castSucc = v := by
        change σ (Equiv.swap p.castSucc p.succ p.castSucc) = v
        rw [Equiv.swap_apply_left]; exact hp1
      have hv1 : σ' p.succ = u := by
        change σ (Equiv.swap p.castSucc p.succ p.succ) = u
        rw [Equiv.swap_apply_right]; exact hp0
      rw [hp', hs', hv0, hv1]; simp only [mul_assoc]
    rw [hL, hpref, hsuff, hσ_eq, hσ'_eq, mul_sub, sub_mul]
  have hσ_one : σOf 1 = γ := by
    have hα : ((holeEquiv ((1 : Equiv.Perm (Fin m))⁻¹ j).castSucc).symm.trans
        ((Equiv.optionCongr (1 : Equiv.Perm (Fin m))).trans (holeEquiv j.castSucc))) = 1 := by
      ext x; simp
    change γ * _ = γ
    rw [hα, mul_one]
  have hlift_one : FreeAlgebra.lift ℝ f (wordOfPerm ℝ (1 : Equiv.Perm (Fin m))) =
      wordOfPerm ℝ γ - wordOfPerm ℝ γ' := by
    have h1 := hlift 1
    rw [hσ_one] at h1
    simpa [γ'] using h1
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, wordPairing_adjointEulerianProj,
    eulerianProj_eq_convLogId, ← hlift_one, ← convLogId_lift_of_isPrimitive hf_prim hf_eps,
    ← eulerianProj_eq_convLogId, eulerianProj_wordOfPerm hm, map_sum, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  rw [one_mul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, hlift τ, map_sub,
    LinearMap.sub_apply, hswap (σOf τ) (τ⁻¹ j) (hσOf_0 τ) (hσOf_1 τ), sub_self, mul_zero]

/-- **Adjacent incomparable-swap invariance** (`wordPairing_adjointEulerianProj_eq_of_swap`): if
`Q : FreeAlgebra ℝ (Fin n)` is invariant under swapping adjacent occurrences of `u = γ j` and
`v = γ (j + 1)`, then `⟨w_γ, π₁*(Q)⟩ = ⟨w_{γ * swap j (j+1)}, π₁*(Q)⟩`. Proved via
`convLogId_lift_of_isPrimitive` and `eulerianProj_eq_convLogId`. -/
theorem wordPairing_adjointEulerianProj_eq_of_swap {n : ℕ} (hn : 2 ≤ n)
    (Q : FreeAlgebra ℝ (Fin n)) (j : Fin (n - 1)) (γ : Equiv.Perm (Fin n))
    (hswap : ∀ (σ : Equiv.Perm (Fin n)) (p : Fin (n - 1)),
      σ ⟨p.1, by omega⟩ = γ ⟨j.1, by omega⟩ →
      σ ⟨p.1 + 1, by omega⟩ = γ ⟨j.1 + 1, by omega⟩ →
      wordPairing (wordOfPerm ℝ σ) Q =
        wordPairing (wordOfPerm ℝ (σ * Equiv.swap ⟨p.1, by omega⟩ ⟨p.1 + 1, by omega⟩)) Q) :
    wordPairing (wordOfPerm ℝ γ) (adjointEulerianProj Q) =
      wordPairing (wordOfPerm ℝ (γ * Equiv.swap ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩))
        (adjointEulerianProj Q) := by
  cases n with
  | zero => omega
  | succ m =>
    exact wordPairing_adjointEulerianProj_eq_of_swap_succ (by omega) Q ⟨j.1, by omega⟩ γ
      fun σ p h0 h1 ↦ hswap σ ⟨p.1, by omega⟩ h0 h1

/-- **Block constancy under `adjointEulerianProj`** for any `g : OrientedMultigraph n` and any
`Q : FreeAlgebra ℝ (Fin n)` invariant under adjacent swaps of pairs not connected by `g`. -/
theorem wordPairing_adjointEulerianProj_eq_of_mem_linearExtensionFinset {n : ℕ}
    (g : OrientedMultigraph n) (Q : FreeAlgebra ℝ (Fin n))
    (hQ : ∀ u v, g.dirMult u v = 0 → g.dirMult v u = 0 →
      ∀ (σ : Equiv.Perm (Fin n)) (p : Fin (n - 1)),
        σ ⟨p.1, by omega⟩ = u → σ ⟨p.1 + 1, by omega⟩ = v →
        wordPairing (wordOfPerm ℝ σ) Q =
          wordPairing (wordOfPerm ℝ (σ * Equiv.swap ⟨p.1, by omega⟩ ⟨p.1 + 1, by omega⟩)) Q)
    {γ₁ γ₂ : Equiv.Perm (Fin n)}
    (hγ₁ : γ₁ ∈ linearExtensionFinset g) (hγ₂ : γ₂ ∈ linearExtensionFinset g) :
    wordPairing (wordOfPerm ℝ γ₁) (adjointEulerianProj Q) =
      wordPairing (wordOfPerm ℝ γ₂) (adjointEulerianProj Q) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨k, hk⟩ : ∃ k, (invFinset (γ₂⁻¹ * γ₁)).card = k := ⟨_, rfl⟩
    induction k using Nat.strong_induction_on generalizing γ₁ with
    | ind k ih =>
      rcases eq_or_ne (γ₂⁻¹ * γ₁) 1 with h1 | hne
      · have heq : γ₁ = γ₂ := (inv_mul_eq_one.mp h1).symm
        subst heq; rfl
      · obtain ⟨j, hdesc⟩ := exists_adj_descent_of_ne_one hn (γ₂⁻¹ * γ₁) hne
        let j₀ : Fin n := ⟨j.1, by omega⟩
        let j₁ : Fin n := ⟨j.1 + 1, by omega⟩
        let u : Fin n := γ₁ j₀
        let v : Fin n := γ₁ j₁
        let γ' : Equiv.Perm (Fin n) := γ₁ * Equiv.swap j₀ j₁
        have huv_lt1 : γ₁⁻¹ u < γ₁⁻¹ v := by
          change γ₁.symm (γ₁ j₀) < γ₁.symm (γ₁ j₁)
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          simp [j₀, j₁, Fin.lt_def]
        have hvu_lt2 : γ₂⁻¹ v < γ₂⁻¹ u := hdesc
        have hvu0 : g.dirMult v u = 0 := by
          by_contra hpos
          have harc : g.hasArc v u := (OrientedMultigraph.hasArc_iff g v u).mpr
            (Nat.pos_of_ne_zero hpos)
          have hlin := (isGraphLinearExtension_iff g γ₁).mp
            ((mem_linearExtensionFinset g γ₁).mp hγ₁) v u harc
          exact lt_asymm huv_lt1 hlin
        have huv0 : g.dirMult u v = 0 := by
          by_contra hpos
          have harc : g.hasArc u v := (OrientedMultigraph.hasArc_iff g u v).mpr
            (Nat.pos_of_ne_zero hpos)
          have hlin := (isGraphLinearExtension_iff g γ₂).mp
            ((mem_linearExtensionFinset g γ₂).mp hγ₂) u v harc
          exact lt_asymm hvu_lt2 hlin
        have hγ' : γ' ∈ linearExtensionFinset g := by
          rw [mem_linearExtensionFinset, isGraphLinearExtension_iff]
          intro a b hab
          have hab_ne : ¬ ((γ₁⁻¹ a).1 = j.1 ∧ (γ₁⁻¹ b).1 = j.1 + 1 ∨
              (γ₁⁻¹ a).1 = j.1 + 1 ∧ (γ₁⁻¹ b).1 = j.1) := by
            rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
            · have ha' : a = u := by
                rw [← γ₁.apply_symm_apply a]; exact congr_arg γ₁ (Fin.ext ha)
              have hb' : b = v := by
                rw [← γ₁.apply_symm_apply b]; exact congr_arg γ₁ (Fin.ext hb)
              rw [ha', hb', OrientedMultigraph.hasArc_iff, huv0] at hab; omega
            · have ha' : a = v := by
                rw [← γ₁.apply_symm_apply a]; exact congr_arg γ₁ (Fin.ext ha)
              have hb' : b = u := by
                rw [← γ₁.apply_symm_apply b]; exact congr_arg γ₁ (Fin.ext hb)
              rw [ha', hb', OrientedMultigraph.hasArc_iff, hvu0] at hab; omega
          have hinv' : γ'⁻¹ = Equiv.swap j₀ j₁ * γ₁⁻¹ := by
            simp [γ', mul_inv_rev, Equiv.swap_inv]
          rw [hinv', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          exact (swap_adj_lt_iff j (γ₁⁻¹ a) (γ₁⁻¹ b) hab_ne).mpr
            ((isGraphLinearExtension_iff g γ₁).mp ((mem_linearExtensionFinset g γ₁).mp hγ₁) a b hab)
        have hstep : wordPairing (wordOfPerm ℝ γ₁) (adjointEulerianProj Q) =
            wordPairing (wordOfPerm ℝ γ') (adjointEulerianProj Q) :=
          wordPairing_adjointEulerianProj_eq_of_swap hn Q j γ₁ (hQ u v huv0 hvu0)
        have hlt_inv : (invFinset (γ₂⁻¹ * γ')).card < k := by
          subst hk
          rw [show γ₂⁻¹ * γ' = (γ₂⁻¹ * γ₁) * Equiv.swap j₀ j₁ by simp [γ', mul_assoc]]
          exact card_invFinset_mul_swap_lt (γ₂⁻¹ * γ₁) j hdesc
        exact hstep.trans (ih _ hlt_inv hγ' rfl)
  · have : Subsingleton (Equiv.Perm (Fin n)) := by
      have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      infer_instance
    rw [Subsingleton.elim γ₁ γ₂]

private lemma swap_adj_order_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n - 1))
    {u v a b : Fin n} (hu : σ ⟨p.1, by omega⟩ = u) (hv : σ ⟨p.1 + 1, by omega⟩ = v)
    (hab : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    (σ * Equiv.swap (⟨p.1, by omega⟩ : Fin n) ⟨p.1 + 1, by omega⟩)⁻¹ a <
        (σ * Equiv.swap (⟨p.1, by omega⟩ : Fin n) ⟨p.1 + 1, by omega⟩)⁻¹ b ↔
      σ⁻¹ a < σ⁻¹ b := by
  have hinv : (σ * Equiv.swap (⟨p.1, by omega⟩ : Fin n) ⟨p.1 + 1, by omega⟩)⁻¹ =
      Equiv.swap (⟨p.1, by omega⟩ : Fin n) ⟨p.1 + 1, by omega⟩ * σ⁻¹ := by
    simp [mul_inv_rev, Equiv.swap_inv]
  rw [hinv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  refine swap_adj_lt_iff p (σ⁻¹ a) (σ⁻¹ b) fun h ↦ hab ?_
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl
      ⟨by rw [← σ.apply_symm_apply a, ← hu]; exact congr_arg σ (Fin.ext h1),
       by rw [← σ.apply_symm_apply b, ← hv]; exact congr_arg σ (Fin.ext h2)⟩
  · exact Or.inr
      ⟨by rw [← σ.apply_symm_apply a, ← hv]; exact congr_arg σ (Fin.ext h1),
       by rw [← σ.apply_symm_apply b, ← hu]; exact congr_arg σ (Fin.ext h2)⟩

/-- Block constancy of `adjointEulerianProj (linearExtWordPoly ℝ g)` on `linearExtensionFinset g`
for any oriented multigraph `g`. -/
theorem wordPairing_adjointEulerianProj_linearExtWordPoly_eq_of_mem_self {n : ℕ}
    (g : OrientedMultigraph n) {γ₁ γ₂ : Equiv.Perm (Fin n)}
    (hγ₁ : γ₁ ∈ linearExtensionFinset g) (hγ₂ : γ₂ ∈ linearExtensionFinset g) :
    wordPairing (wordOfPerm ℝ γ₁) (adjointEulerianProj (linearExtWordPoly ℝ g)) =
      wordPairing (wordOfPerm ℝ γ₂) (adjointEulerianProj (linearExtWordPoly ℝ g)) := by
  refine wordPairing_adjointEulerianProj_eq_of_mem_linearExtensionFinset g _
    (fun u v huv0 hvu0 σ p hp0 hp1 ↦ ?_) hγ₁ hγ₂
  have hiff : σ ∈ linearExtensionFinset g ↔
      σ * Equiv.swap ⟨p.1, by omega⟩ ⟨p.1 + 1, by omega⟩ ∈ linearExtensionFinset g := by
    simp only [mem_linearExtensionFinset, isGraphLinearExtension_iff,
      OrientedMultigraph.hasArc_iff]
    refine forall₂_congr fun a b ↦ imp_congr_right fun hab ↦ ?_
    have hne : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    exact (swap_adj_order_iff σ p hp0 hp1 hne).symm
  simp only [wordPairing_wordOfPerm_linearExtWordPoly, hiff]

/-- Block constancy of `adjointEulerianProj (linearExtWordPoly ℝ g₀)` on each linear-extension
block `linearExtensionFinset g` for orientations `g₀, g ∈ orientationsOf G`. -/
theorem wordPairing_adjointEulerianProj_linearExtWordPoly_eq_of_mem {n : ℕ}
    {G : UndirectedMultigraph n} {g₀ g : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G)
    (hg : g ∈ orientationsOf G) {γ₁ γ₂ : Equiv.Perm (Fin n)}
    (hγ₁ : γ₁ ∈ linearExtensionFinset g) (hγ₂ : γ₂ ∈ linearExtensionFinset g) :
    wordPairing (wordOfPerm ℝ γ₁) (adjointEulerianProj (linearExtWordPoly ℝ g₀)) =
      wordPairing (wordOfPerm ℝ γ₂) (adjointEulerianProj (linearExtWordPoly ℝ g₀)) := by
  have hg₀' := (OrientedMultigraph.isOrientationOf_iff g₀ G).mp ((mem_orientationsOf_iff).mp hg₀)
  have hg' := (OrientedMultigraph.isOrientationOf_iff g G).mp ((mem_orientationsOf_iff).mp hg)
  refine wordPairing_adjointEulerianProj_eq_of_mem_linearExtensionFinset g _ (fun u v huv0 hvu0
      σ p hp0 hp1 ↦ ?_) hγ₁ hγ₂
  have hmult0 : G.mult u v = 0 := by
    rw [← hg'.1, OrientedMultigraph.underlying_mult, huv0, hvu0]
  have h0u : g₀.dirMult u v = 0 ∧ g₀.dirMult v u = 0 := by
    have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg₀'.1) u v
    rw [OrientedMultigraph.underlying_mult, hmult0] at hu
    omega
  have hiff : σ ∈ linearExtensionFinset g₀ ↔
      σ * Equiv.swap ⟨p.1, by omega⟩ ⟨p.1 + 1, by omega⟩ ∈ linearExtensionFinset g₀ := by
    simp only [mem_linearExtensionFinset, isGraphLinearExtension_iff,
      OrientedMultigraph.hasArc_iff]
    refine forall₂_congr fun a b ↦ imp_congr_right fun hab ↦ ?_
    have hne : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    exact (swap_adj_order_iff σ p hp0 hp1 hne).symm
  simp only [wordPairing_wordOfPerm_linearExtWordPoly, hiff]

/-- Block constancy of `adjointEulerianProj (signWordSum ℝ g₀)` on each linear-extension block
`linearExtensionFinset g` for orientations `g₀, g ∈ orientationsOf G`. -/
theorem wordPairing_adjointEulerianProj_signWordSum_eq_of_mem {n : ℕ}
    {G : UndirectedMultigraph n} {g₀ g : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G)
    (hg : g ∈ orientationsOf G) {γ₁ γ₂ : Equiv.Perm (Fin n)}
    (hγ₁ : γ₁ ∈ linearExtensionFinset g) (hγ₂ : γ₂ ∈ linearExtensionFinset g) :
    wordPairing (wordOfPerm ℝ γ₁) (adjointEulerianProj (signWordSum ℝ g₀)) =
      wordPairing (wordOfPerm ℝ γ₂) (adjointEulerianProj (signWordSum ℝ g₀)) := by
  classical
  have hg₀' := (OrientedMultigraph.isOrientationOf_iff g₀ G).mp ((mem_orientationsOf_iff).mp hg₀)
  have hg' := (OrientedMultigraph.isOrientationOf_iff g G).mp ((mem_orientationsOf_iff).mp hg)
  refine wordPairing_adjointEulerianProj_eq_of_mem_linearExtensionFinset g _ (fun u v huv0 hvu0
      σ p hp0 hp1 ↦ ?_) hγ₁ hγ₂
  have hmult0 : G.mult u v = 0 := by
    rw [← hg'.1, OrientedMultigraph.underlying_mult, huv0, hvu0]
  have h0u : g₀.dirMult u v = 0 ∧ g₀.dirMult v u = 0 := by
    have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg₀'.1) u v
    rw [OrientedMultigraph.underlying_mult, hmult0] at hu
    omega
  have hpair (τ : Equiv.Perm (Fin n)) :
      wordPairing (wordOfPerm ℝ τ) (signWordSum ℝ g₀) = signOrderGraph ℝ g₀ τ := by
    rw [signWordSum_def, map_sum, Finset.sum_eq_single τ]
    · simp
    · intro ρ _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpair, hpair, signOrderGraph_def, signOrderGraph_def]
  refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ ?_
  by_cases hab0 : g₀.dirMult a b = 0
  · simp [hab0]
  · have hne : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    simp only [swap_adj_order_iff σ p hp0 hp1 hne]

/-! ### Orientation scaling of `signOrderGraph` and `signWordSum` -/

/-- Sign weight scaling across arbitrary pure orientations `g₀, g ∈ orientationsOf G`:
`ϵ_g(ρ) = (-1)^{s(g₀, g)} ϵ_{g₀}(ρ)`. -/
theorem signOrderGraph_orientationsOf (R : Type*) [CommRing R] {n : ℕ}
    {G : UndirectedMultigraph n} {g₀ g : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G)
    (hg : g ∈ orientationsOf G) (ρ : Equiv.Perm (Fin n)) :
    signOrderGraph R g ρ =
      (-1 : R) ^ OrientedMultigraph.flipCount g₀ g * signOrderGraph R g₀ ρ := by
  have hg₀' := (OrientedMultigraph.isOrientationOf_iff g₀ G).mp ((mem_orientationsOf_iff).mp hg₀)
  have hg' := (OrientedMultigraph.isOrientationOf_iff g G).mp ((mem_orientationsOf_iff).mp hg)
  let s (i j : Fin n) : R := if ρ⁻¹ i < ρ⁻¹ j then 1 else -1
  have hopp (i j : Fin n) (hij : i ≠ j) : s j i = -s i j := by
    have hne : ρ⁻¹ i ≠ ρ⁻¹ j := ρ⁻¹.injective.ne hij
    dsimp only [s]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ ρ⁻¹ j < ρ⁻¹ i := not_lt.mpr hlt.le
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    · have hnot : ¬ ρ⁻¹ i < ρ⁻¹ j := not_lt.mpr hgt.le
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot, neg_neg]
  have hsplit_prod (h : OrientedMultigraph n) :
      signOrderGraph R h ρ =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
          (s i j ^ h.dirMult i j * s j i ^ h.dirMult j i) := by
    rw [signOrderGraph_def]
    have hrow : (∏ i : Fin n, ∏ j : Fin n, s i j ^ h.dirMult i j) =
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), s i j ^ h.dirMult i j) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (· < i), s i j ^ h.dirMult i j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (i < ·)]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (¬ i < ·)) (· < i)]
      have h1 : (Finset.univ.filter (¬ i < ·)).filter (· < i) = Finset.univ.filter (· < i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hj ↦ hj.2, fun hj ↦ ⟨not_lt.mpr hj.le, hj⟩⟩
      have h2 : (∏ j ∈ (Finset.univ.filter (¬ i < ·)).filter (¬ · < i),
          s i j ^ h.dirMult i j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
          have hij : i = j := le_antisymm hj.2 hj.1
          subst hij; simp [h.loopless]
      rw [h1, h2, mul_one]
    have hswap : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (· < i), s i j ^ h.dirMult i j) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), s j i ^ h.dirMult j i := by
      simp only [Finset.prod_filter]
      exact Finset.prod_comm
    dsimp only [s] at hrow hswap ⊢
    rw [hrow, hswap, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hflip_sum :
      OrientedMultigraph.flipCount g₀ g =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          ((if 0 < g₀.dirMult i j then g.dirMult j i else 0) +
            if 0 < g₀.dirMult j i then g.dirMult i j else 0) := by
    rw [OrientedMultigraph.flipCount_def]
    have hrow : (∑ i : Fin n, ∑ j : Fin n, if 0 < g₀.dirMult i j then g.dirMult j i else 0) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          if 0 < g₀.dirMult i j then g.dirMult j i else 0) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          if 0 < g₀.dirMult i j then g.dirMult j i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (¬ i < ·)) (· < i)]
      have h1 : (Finset.univ.filter (¬ i < ·)).filter (· < i) = Finset.univ.filter (· < i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hj ↦ hj.2, fun hj ↦ ⟨not_lt.mpr hj.le, hj⟩⟩
      have h2 : ∑ j ∈ (Finset.univ.filter (¬ i < ·)).filter (¬ · < i),
          (if 0 < g₀.dirMult i j then g.dirMult j i else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
          have hij : i = j := le_antisymm hj.2 hj.1
          subst hij; simp [g₀.loopless]
      rw [h1, h2, add_zero]
    have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          if 0 < g₀.dirMult i j then g.dirMult j i else 0) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          if 0 < g₀.dirMult j i then g.dirMult i j else 0 := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hrow, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
  rw [hsplit_prod g, hsplit_prod g₀, hflip_sum, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hu₀ : g₀.dirMult i j + g₀.dirMult j i = G.mult i j := by
    rw [← OrientedMultigraph.underlying_mult, hg₀'.1]
  have hu : g.dirMult i j + g.dirMult j i = G.mult i j := by
    rw [← OrientedMultigraph.underlying_mult, hg'.1]
  have hsopp := hopp i j hij.ne
  rcases hg₀'.2 i j with h0a | h0b <;> rcases hg'.2 i j with ha | hb
  · have h1 : g₀.dirMult i j = 0 := h0a
    have h2 : g₀.dirMult j i = G.mult i j := by omega
    have h3 : g.dirMult i j = 0 := ha
    have h4 : g.dirMult j i = G.mult i j := by omega
    simp [h1, h2, h3, h4]
  · have h1 : g₀.dirMult i j = 0 := h0a
    have h2 : g₀.dirMult j i = G.mult i j := by omega
    have h3 : g.dirMult i j = G.mult i j := by omega
    have h4 : g.dirMult j i = 0 := hb
    rw [h1, h2, h3, h4, hsopp, pow_zero, pow_zero, mul_one, one_mul,
      neg_eq_neg_one_mul (s i j), mul_pow]
    simp only [lt_irrefl, ite_false, zero_add]
    by_cases hpos : 0 < G.mult i j
    · simp only [hpos, ite_true]
      have hsq : (-1 : R) ^ G.mult i j * (-1 : R) ^ G.mult i j = 1 := by
        rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
      calc s i j ^ G.mult i j
          = ((-1 : R) ^ G.mult i j * (-1 : R) ^ G.mult i j) * s i j ^ G.mult i j := by
              rw [hsq, one_mul]
        _ = (-1 : R) ^ G.mult i j * ((-1 : R) ^ G.mult i j * s i j ^ G.mult i j) := by ring
    · have hm0 : G.mult i j = 0 := by omega
      simp [hm0]
  · have h1 : g₀.dirMult i j = G.mult i j := by omega
    have h2 : g₀.dirMult j i = 0 := h0b
    have h3 : g.dirMult i j = 0 := ha
    have h4 : g.dirMult j i = G.mult i j := by omega
    rw [h1, h2, h3, h4, hsopp, pow_zero, pow_zero, one_mul, mul_one,
      neg_eq_neg_one_mul (s i j), mul_pow]
    simp only [lt_irrefl, ite_false, add_zero]
    by_cases hpos : 0 < G.mult i j
    · simp [hpos]
    · have hm0 : G.mult i j = 0 := by omega
      simp [hm0]
  · have h1 : g₀.dirMult i j = G.mult i j := by omega
    have h2 : g₀.dirMult j i = 0 := h0b
    have h3 : g.dirMult i j = G.mult i j := by omega
    have h4 : g.dirMult j i = 0 := hb
    simp [h1, h2, h3, h4]

/-- Sign-weighted word sum scaling across orientations `g₀, g ∈ orientationsOf G`:
`F_g = (-1)^{s(g₀, g)} F_{g₀}`. -/
theorem signWordSum_orientationsOf (R : Type*) [CommRing R] {n : ℕ}
    {G : UndirectedMultigraph n} {g₀ g : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G)
    (hg : g ∈ orientationsOf G) :
    signWordSum R g = (-1 : R) ^ OrientedMultigraph.flipCount g₀ g • signWordSum R g₀ := by
  simp only [signWordSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [signOrderGraph_orientationsOf R hg₀ hg ρ, mul_smul]

end Papers.arxiv_2609_40291
