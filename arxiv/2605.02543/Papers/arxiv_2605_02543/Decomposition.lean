module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Achintya Raya Polavarapu, "Proof of Thomassen's Conjecture on Highly connected subgraphs with
large chromatic number", arXiv:2605.02543 (v1), https://arxiv.org/abs/2605.02543v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_02543/README.md. -/

public import Papers.arxiv_2605_02543.Connectivity

import PaperLib.Combinatorics.SimpleGraph.DistanceLayerColoring
import Mathlib.Combinatorics.Hall.Finite

/-!
# Admissible Light Decompositions and Reduction Criterion

This module formalizes Section 3 of `arXiv:2605.02543v1`: admissible light decompositions for
a good template `T = (S, c, F)`, the recoloring lemma at palette size `|C| ≥ 3k` via Hall's
marriage theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`), the conditional
reduction theorem `reduction_to_exact_decomposition` deriving `thomassenBound`, and concrete
non-vacuous instantiations on `K₄` showing joint consistency on non-degenerate graphs.

## Main declarations

- `Papers.arxiv_2605_02543.AdmissibleLightDecomposition`: partial coloring on `U ⊆ V \ S` using
  `q` colors outside `c(S)` together with a partition `Q₁, ..., Q_R` of `V \ (S ∪ U)` into
  stable pieces of forbidden weight `< k`.
- `Papers.arxiv_2605_02543.AdmissibleLightDecomposition.IsExact`: `R + q ≤ 2k - |S| + 1`.
- `Papers.arxiv_2605_02543.AdmissibleLightDecomposition.exists_coloring_respects`: Section 3
  recoloring lemma at palette size `|C| ≥ 3k`.
- `Papers.arxiv_2605_02543.reduction_to_exact_decomposition`: Section 3 reduction theorem deriving
  `thomassenBound k m (max (m + 2k - 2) (3k + 1))` and the bound on `thomassenG k m`.
- `Papers.arxiv_2605_02543.exists_isMinInextensible_and_good_complete_fin4`,
  `Papers.arxiv_2605_02543.exists_exact_admissibleLightDecomposition_complete_fin4`: non-vacuous
  instantiations on `K₄`.

## Source correspondence

- `main.tex`:
  - Section 3, Definition (Admissible light decomposition): `AdmissibleLightDecomposition`,
    `AdmissibleLightDecomposition.IsExact`.
  - Section 3, Lemma (Recoloring lemma at palette size `3k`):
    `AdmissibleLightDecomposition.exists_coloring_respects`.
  - Section 3, Theorem `\ref{thm:reduction-to-decomposition}`:
    `reduction_to_exact_decomposition`.

## Formalization Notes

None for Section 3. Note that Theorem `\ref{thm:reduction-to-decomposition}` is stated in Section 3
"for all `k, m`", meaning all parameters under the paper's standing range `k ≥ 1`, `m ≥ 2` from the
introduction (made explicit in `reduction_to_exact_decomposition`).
-/

@[expose] public section

namespace Papers.arxiv_2605_02543

section Decomposition

variable {V : Type*} {H : SimpleGraph V} {C : Type*}

/-- An admissible light decomposition of `(H, T)` consists of a subset `U ⊆ V \ T.S` properly
colored using `q` colors disjoint from `T.c(T.S)` and avoiding `T.F`, together with a family
`Q : Fin R → Finset V` partitioning `V \ (T.S ∪ U)` into stable pieces of forbidden weight `< k`. -/
structure AdmissibleLightDecomposition (H : SimpleGraph V) (C : Type*) (T : Template H C)
    (k : ℕ) where
  /-- The partially colored vertex subset `U ⊆ V \ T.S`. -/
  U : Finset V
  /-- `U` is disjoint from `T.S`. -/
  U_disjoint : Disjoint U T.S
  /-- Proper `C`-coloring on `H[U]`. -/
  colU : (H.induce (U : Set V)).Coloring C
  /-- Set of colors used on `U`. -/
  usedU : Finset C
  /-- Upper bound `q` on the number of colors used on `U`. -/
  q : ℕ
  /-- Every vertex in `U` receives a color in `usedU`. -/
  colU_mem : ∀ u : (U : Set V), colU u ∈ usedU
  /-- Number of colors used on `U` is at most `q`. -/
  usedU_card : usedU.card ≤ q
  /-- Colors on `U` avoid the image `T.c(T.S)`. -/
  usedU_disjoint : ∀ u : (U : Set V), ∀ s : T.S, colU u ≠ T.c s
  /-- `colU` avoids `T.F` on `U`. -/
  colU_avoids : ∀ u : (U : Set V), colU u ∉ T.F u.1
  /-- Number `R` of leftover stable pieces. -/
  R : ℕ
  /-- Leftover stable pieces `Q_1, ..., Q_R`. -/
  Q : Fin R → Finset V
  /-- Leftover pieces are pairwise disjoint. -/
  Q_disjoint : Pairwise fun i j ↦ Disjoint (Q i) (Q j)
  /-- Every leftover vertex `v ∉ T.S ∪ U` lies in some piece `Q j`. -/
  covers : ∀ v : V, v ∉ T.S → v ∉ U → ∃ j : Fin R, v ∈ Q j
  /-- Each piece `Q j` lies outside `T.S ∪ U`. -/
  Q_disjoint_SU : ∀ j : Fin R, Disjoint (Q j) T.S ∧ Disjoint (Q j) U
  /-- Each piece `Q j` is an independent (stable) set in `H`. -/
  Q_indep : ∀ j : Fin R, H.IsIndepSet (Q j : Set V)
  /-- Lightness condition: `w(Q j) < k` for every `j`. -/
  Q_light : ∀ j : Fin R, T.forbiddenWeight (Q j) < k

/-- Exactness budget of an admissible light decomposition: `R + q ≤ 2k - |T.S| + 1`. -/
def AdmissibleLightDecomposition.IsExact {T : Template H C} {k : ℕ}
    (D : AdmissibleLightDecomposition H C T k) : Prop :=
  D.R + D.q ≤ 2 * k - T.S.card + 1

theorem AdmissibleLightDecomposition.isExact_iff {T : Template H C} {k : ℕ}
    (D : AdmissibleLightDecomposition H C T k) :
    D.IsExact ↔ D.R + D.q ≤ 2 * k - T.S.card + 1 :=
  Iff.rfl

private lemma AdmissibleLightDecomposition.exists_coloring_respects_aux [Fintype V] [Fintype C]
    {T : Template H C} {k : ℕ} (hcost : T.cost k < 2 * k ^ 2) (hk : 1 ≤ k)
    (hC : 3 * k ≤ Fintype.card C) (D : AdmissibleLightDecomposition H C T k)
    (hexact : D.IsExact) :
    ∃ φ : H.Coloring C, T.Respects φ := by
  classical
  let usedS : Finset C := Finset.univ.image (fun s : T.S ↦ T.c s)
  let usedU' : Finset C := Finset.univ.image (fun u : (D.U : Set V) ↦ D.colU u)
  let C' : Finset C := (Finset.univ \ usedS) \ usedU'
  have hS_le : T.S.card ≤ 2 * k := by
    have hmul : k * T.S.card < k * (2 * k) := by
      have h1 : k * T.S.card ≤ T.cost k := by rw [Template.cost_def]; omega
      calc
        k * T.S.card ≤ T.cost k := h1
        _ < 2 * k ^ 2 := hcost
        _ = k * (2 * k) := by rw [sq, Nat.mul_left_comm]
    exact ((Nat.mul_lt_mul_left hk).mp hmul).le
  have husedS_card : usedS.card ≤ T.S.card := by
    calc
      usedS.card ≤ (Finset.univ : Finset T.S).card := Finset.card_image_le
      _ = T.S.card := by simp
  have husedU'_card : usedU'.card ≤ D.q := by
    refine (Finset.card_le_card ?_).trans D.usedU_card
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨u, -, rfl⟩
    exact D.colU_mem u
  have hC'_card : 3 * k - T.S.card - D.q ≤ C'.card := by
    have hsub : (usedS ∪ usedU').card ≤ T.S.card + D.q :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add husedS_card husedU'_card)
    have hC'_eq : C' = Finset.univ \ (usedS ∪ usedU') := by
      ext c
      simp only [C', Finset.mem_sdiff, Finset.mem_union, not_or]
      tauto
    rw [hC'_eq]
    have hle := Finset.card_sdiff_add_card (s := Finset.univ) (t := usedS ∪ usedU')
    have hcard_sdiff : Fintype.card C - (usedS ∪ usedU').card ≤
        (Finset.univ \ (usedS ∪ usedU')).card := by
      have hcard_inter_le : (Finset.univ ∩ (usedS ∪ usedU')).card ≤ (usedS ∪ usedU').card :=
        Finset.card_le_card Finset.inter_subset_right
      have h1 : (Finset.univ \ (usedS ∪ usedU')).card +
          (Finset.univ ∩ (usedS ∪ usedU')).card = Fintype.card C := by
        simpa [Finset.card_univ] using Finset.card_sdiff_add_card_inter Finset.univ (usedS ∪ usedU')
      omega
    omega
  let L : Fin D.R → Finset C := fun j ↦ C' \ (D.Q j).biUnion T.F
  have hL_card : ∀ j : Fin D.R, D.R ≤ (L j).card := fun j ↦ by
    have hforb_card : ((D.Q j).biUnion T.F).card ≤ T.forbiddenWeight (D.Q j) := by
      rw [Template.forbiddenWeight_eq_sum_of_disjoint T (D.Q_disjoint_SU j).1]
      exact Finset.card_biUnion_le
    have hw_lt : ((D.Q j).biUnion T.F).card ≤ k - 1 := by
      have h := D.Q_light j
      omega
    have hcard_L : C'.card - ((D.Q j).biUnion T.F).card ≤ (L j).card := by
      have h1 : (L j).card + (C' ∩ (D.Q j).biUnion T.F).card = C'.card :=
        Finset.card_sdiff_add_card_inter C' ((D.Q j).biUnion T.F)
      have h2 : (C' ∩ (D.Q j).biUnion T.F).card ≤ ((D.Q j).biUnion T.F).card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    have hexact' : D.R + D.q ≤ 2 * k - T.S.card + 1 := hexact
    omega
  have hhall : ∀ s : Finset (Fin D.R), s.card ≤ (s.biUnion L).card := fun s ↦ by
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp
    · calc
        s.card ≤ (Finset.univ : Finset (Fin D.R)).card := Finset.card_le_univ s
        _ = D.R := Fintype.card_fin D.R
        _ ≤ (L j).card := hL_card j
        _ ≤ (s.biUnion L).card := Finset.card_le_card (Finset.subset_biUnion_of_mem L hj)
  obtain ⟨γ, hγ_inj, hγ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hhall
  have hpiece : ∀ v : V, v ∉ T.S → v ∉ D.U → ∃! j : Fin D.R, v ∈ D.Q j := fun v hvS hvU ↦ by
    obtain ⟨j, hj⟩ := D.covers v hvS hvU
    refine ⟨j, hj, fun j' hj' ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (D.Q_disjoint hne) hj' hj
  let φfun : V → C := fun v ↦
    if hvS : v ∈ T.S then T.c ⟨v, hvS⟩
    else if hvU : v ∈ D.U then D.colU ⟨v, hvU⟩
    else γ (hpiece v hvS hvU).choose
  have hφ_S : ∀ {v : V} (hv : v ∈ T.S), φfun v = T.c ⟨v, hv⟩ := fun {v} hv ↦ by
    simp [φfun, hv]
  have hφ_U : ∀ {v : V} (hvS : v ∉ T.S) (hvU : v ∈ D.U), φfun v = D.colU ⟨v, hvU⟩ :=
    fun {v} hvS hvU ↦ by simp [φfun, hvS, hvU]
  have hφ_Q : ∀ {v : V} {j : Fin D.R} (hv : v ∈ D.Q j), φfun v = γ j := fun {v} {j} hv ↦ by
    have hvS : v ∉ T.S := Finset.disjoint_left.mp (D.Q_disjoint_SU j).1 hv
    have hvU : v ∉ D.U := Finset.disjoint_left.mp (D.Q_disjoint_SU j).2 hv
    have hj_eq : (hpiece v hvS hvU).choose = j :=
      ((hpiece v hvS hvU).choose_spec.2 j hv).symm
    simp [φfun, hvS, hvU, hj_eq]
  have hγ_not_S : ∀ (j : Fin D.R) (s : T.S), γ j ≠ T.c s := fun j s heq ↦ by
    have hmem := (Finset.mem_sdiff.mp (hγ_mem j)).1
    have hnotS := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1).2
    apply hnotS
    rw [heq]
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
  have hγ_not_U : ∀ (j : Fin D.R) (u : (D.U : Set V)), γ j ≠ D.colU u := fun j u heq ↦ by
    have hmem := (Finset.mem_sdiff.mp (hγ_mem j)).1
    have hnotU := (Finset.mem_sdiff.mp hmem).2
    apply hnotU
    rw [heq]
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  have hγ_not_F : ∀ {j : Fin D.R} {v : V}, v ∈ D.Q j → γ j ∉ T.F v := fun {j} {v} hv hmem ↦ by
    have hnotF := (Finset.mem_sdiff.mp (hγ_mem j)).2
    exact hnotF (Finset.mem_biUnion.mpr ⟨v, hv, hmem⟩)
  let φ : H.Coloring C := SimpleGraph.Coloring.mk φfun (fun {x y} hadj ↦ by
    by_cases hxS : x ∈ T.S <;> by_cases hyS : y ∈ T.S
    · rw [hφ_S hxS, hφ_S hyS]
      exact T.c.valid (by exact hadj)
    · by_cases hyU : y ∈ D.U
      · rw [hφ_S hxS, hφ_U hyS hyU]
        exact (D.usedU_disjoint ⟨y, hyU⟩ ⟨x, hxS⟩).symm
      · obtain ⟨jy, hjy⟩ := D.covers y hyS hyU
        rw [hφ_S hxS, hφ_Q hjy]
        exact (hγ_not_S jy ⟨x, hxS⟩).symm
    · by_cases hxU : x ∈ D.U
      · rw [hφ_U hxS hxU, hφ_S hyS]
        exact D.usedU_disjoint ⟨x, hxU⟩ ⟨y, hyS⟩
      · obtain ⟨jx, hjx⟩ := D.covers x hxS hxU
        rw [hφ_Q hjx, hφ_S hyS]
        exact hγ_not_S jx ⟨y, hyS⟩
    · by_cases hxU : x ∈ D.U <;> by_cases hyU : y ∈ D.U
      · rw [hφ_U hxS hxU, hφ_U hyS hyU]
        exact D.colU.valid (by exact hadj)
      · obtain ⟨jy, hjy⟩ := D.covers y hyS hyU
        rw [hφ_U hxS hxU, hφ_Q hjy]
        exact (hγ_not_U jy ⟨x, hxU⟩).symm
      · obtain ⟨jx, hjx⟩ := D.covers x hxS hxU
        rw [hφ_Q hjx, hφ_U hyS hyU]
        exact hγ_not_U jx ⟨y, hyU⟩
      · obtain ⟨jx, hjx⟩ := D.covers x hxS hxU
        obtain ⟨jy, hjy⟩ := D.covers y hyS hyU
        rw [hφ_Q hjx, hφ_Q hjy]
        intro heq
        have hj_eq : jx = jy := hγ_inj heq
        subst hj_eq
        exact D.Q_indep jx hjx hjy hadj.ne hadj)
  refine ⟨φ, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · change φfun v = T.c ⟨v, hv⟩
    exact hφ_S hv
  · change φfun v ∉ T.F v
    by_cases hvU : v ∈ D.U
    · rw [hφ_U hv hvU]
      exact D.colU_avoids ⟨v, hvU⟩
    · obtain ⟨j, hj⟩ := D.covers v hv hvU
      rw [hφ_Q hj]
      exact hγ_not_F hj

/-- **Recoloring lemma at palette size `3k`**: if `T` is a good `k`-template with `k ≥ 1`,
`|C| ≥ 3k`, and `H` admits an exact admissible light decomposition for `T`, then `T` extends to
a respecting `C`-coloring of `H`. -/
theorem AdmissibleLightDecomposition.exists_coloring_respects [Fintype V] [Fintype C]
    {T : Template H C} {k : ℕ} (hT : T.IsGood k) (hk : 1 ≤ k) (hC : 3 * k ≤ Fintype.card C)
    (D : AdmissibleLightDecomposition H C T k) (hexact : D.IsExact) :
    ∃ φ : H.Coloring C, T.Respects φ :=
  D.exists_coloring_respects_aux hT.1 hk hC hexact

private lemma exists_finite_induce_chromaticNumber_ge {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (hchi : (n : ℕ∞) ≤ G.chromaticNumber) :
    ∃ W : Finset V, (n : ℕ∞) ≤ (G.induce (W : Set V)).chromaticNumber := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, by simp⟩
  · by_cases hcol : G.Colorable (n - 1)
    · have hle := hcol.chromaticNumber_le.trans' hchi
      have hlt : ((n - 1 : ℕ) : ℕ∞) < (n : ℕ∞) := by
        exact_mod_cast Nat.sub_lt hn Nat.one_pos
      exact absurd hle hlt.not_ge
    · rw [SimpleGraph.colorable_iff_forall_finite_induce] at hcol
      push Not at hcol
      obtain ⟨S, hSfin, hSnc⟩ := hcol
      refine ⟨hSfin.toFinset, ?_⟩
      by_contra hlt
      push Not at hlt
      have hle : (G.induce (hSfin.toFinset : Set V)).chromaticNumber ≤ ((n - 1 : ℕ) : ℕ∞) := by
        cases h : (G.induce (hSfin.toFinset : Set V)).chromaticNumber with
        | top =>
          rw [h] at hlt
          exact absurd hlt (not_lt.mpr le_top)
        | coe m =>
          rw [h] at hlt
          have hm : m < n := by exact_mod_cast hlt
          exact_mod_cast (by omega : m ≤ n - 1)
      have hcolS : (G.induce S).Colorable (n - 1) := by
        have hcol' : (G.induce (hSfin.toFinset : Set V)).Colorable (n - 1) :=
          SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
        rcases hcol' with ⟨φ⟩
        refine ⟨φ.comp ⟨fun x ↦ ⟨x.1, hSfin.mem_toFinset.mpr x.2⟩, fun hadj ↦ hadj⟩⟩
      exact hSnc hcolS

/-- **Reduction to exact decomposition**: if every minimal `(C, k)`-inextensible graph `H`
admitting a good template `T` with `|C| ≥ 3k` and `χ(H) ≤ |C| - 2k + 2` admits an exact
admissible light decomposition for `T`, then `thomassenBound k m (max (m + 2k - 2) (3k + 1))`
holds (and `g(k, m) ≤ max(m + 2k - 2, 3k + 1)`) for all `k ≥ 1` and `m ≥ 2`. -/
theorem reduction_to_exact_decomposition
    (hdecomp : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) (C : Type) [Fintype C] (k : ℕ)
      (T : Template H C),
      1 ≤ k → 3 * k ≤ Fintype.card C → IsMinInextensible H C k → T.IsGood k →
      H.chromaticNumber ≤ (Fintype.card C - 2 * k + 2 : ℕ) →
      ∃ D : AdmissibleLightDecomposition H C T k, D.IsExact) :
    ∀ k m : ℕ, 1 ≤ k → 2 ≤ m →
      thomassenBound k m (max (m + 2 * k - 2) (3 * k + 1)) ∧
        thomassenG k m ≤ max (m + 2 * k - 2) (3 * k + 1) := by
  intro k m hk hm
  let N := max (m + 2 * k - 2) (3 * k + 1)
  have hN1 : 1 ≤ N := by omega
  have hb : thomassenBound k m N := by
    intro V G hGchi
    obtain ⟨U₀, hU₀_chi⟩ := exists_finite_induce_chromaticNumber_ge G N hGchi
    let c := N - 1
    have hc_ge : 3 * k ≤ c := by omega
    have hC3k1 : 3 * k - 1 ≤ c := by omega
    have hU₀_nc : ¬ (G.induce (U₀ : Set V)).Colorable c := by
      intro hcol
      have hle := hcol.chromaticNumber_le.trans' hU₀_chi
      have hlt : (c : ℕ∞) < (N : ℕ∞) := by
        exact_mod_cast (by omega : c < N)
      exact hlt.not_ge hle
    have hU₀_inext : IsInextensible (G.induce (U₀ : Set V)) (Fin c) k :=
      isInextensible_of_not_colorable hk (by simpa [Fintype.card_fin] using hU₀_nc)
    obtain ⟨U₁, hU₁_min⟩ := exists_isMinInextensible_induce hU₀_inext
    let H := (G.induce (U₀ : Set V)).induce (U₁ : Set (U₀ : Set V))
    have hH_good : ∃ T : Template H (Fin c), T.IsGood k :=
      exists_isGood_of_isInextensible hk (by simpa [Fintype.card_fin] using hC3k1) hU₁_min.1
    obtain ⟨T, hT⟩ := hH_good
    have hH_conn : H.IsVertexConnected (k + 1 : ℕ) :=
      hU₁_min.isVertexConnected hk (by simpa [Fintype.card_fin] using hC3k1)
    have hH_chi : (m : ℕ∞) ≤ H.chromaticNumber := by
      by_contra hlt
      push Not at hlt
      have hle_chi : H.chromaticNumber ≤ ((c - 2 * k + 2 : ℕ) : ℕ∞) := by
        have hm_le : m - 1 ≤ c - 2 * k + 2 := by omega
        have hlt_le : H.chromaticNumber ≤ ((m - 1 : ℕ) : ℕ∞) := by
          cases h : H.chromaticNumber with
          | top =>
            rw [h] at hlt
            exact absurd hlt (not_lt.mpr le_top)
          | coe r =>
            rw [h] at hlt
            have hr : r < m := by exact_mod_cast hlt
            exact_mod_cast (by omega : r ≤ m - 1)
        exact hlt_le.trans (ENat.natCast_le_natCast.mpr hm_le)
      obtain ⟨D, hexact⟩ := hdecomp H (Fin c) k T hk
        (by simpa [Fintype.card_fin] using hc_ge) hU₁_min
        hT (by simpa [Fintype.card_fin] using hle_chi)
      have hcol : ∃ φ : H.Coloring (Fin c), T.Respects φ := by
        classical
        exact D.exists_coloring_respects hT hk (by simpa [Fintype.card_fin] using hc_ge) hexact
      exact hT.2.2 hcol
    let W : Set V := {v : V | ∃ hv : v ∈ (U₀ : Set V), (⟨v, hv⟩ : (U₀ : Set V)) ∈ (U₁ : Set _)}
    have e : H ≃g G.induce W :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    refine ⟨W, ?_, ?_⟩
    · exact (e.isVertexConnected_iff.mpr hH_conn)
    · rw [SimpleGraph.le_chromaticNumber_iff_colorable] at hH_chi ⊢
      intro r hr
      rcases hr with ⟨col⟩
      exact hH_chi r ⟨col.comp e.toHom⟩
  exact ⟨hb, thomassenG_le_of_bound hN1 hb⟩

/-- Non-vacuous joint-domain witness for minimal inextensibility and good templates: on `K₄`
(`k = 1`, `C = Fin 3`), the graph `K₄` is minimal `(Fin 3, 1)`-inextensible, admits a good
`1`-template `T` with `|T.S| = 0`, and satisfies `3 * 1 ≤ |Fin 3|`. -/
theorem exists_isMinInextensible_and_good_complete_fin4 :
    let H : SimpleGraph (Fin 4) := ⊤
    IsMinInextensible H (Fin 3) 1 ∧
      ∃ T : Template H (Fin 3), T.IsGood 1 ∧ 3 * 1 ≤ Fintype.card (Fin 3) := by
  intro H
  have hnc : ¬ H.Colorable (Fintype.card (Fin 3)) := by
    rw [Fintype.card_fin]
    rintro ⟨col⟩
    have hinj : Function.Injective col := fun {a b} hab ↦ by
      by_contra hne
      exact col.valid hne hab
    have hle := Fintype.card_le_of_injective col hinj
    simp at hle
  have hInext : IsInextensible H (Fin 3) 1 :=
    isInextensible_of_not_colorable le_rfl hnc
  refine ⟨⟨hInext, fun U ⟨x, hx⟩ hU ↦ ?_⟩, ?_⟩
  · have hU_card : U.card ≤ 3 := by
      have hsub : U ⊆ Finset.univ \ {x} := fun y hy ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun heq ↦ hx (Finset.mem_singleton.mp heq ▸ hy)⟩
      calc
        U.card ≤ (Finset.univ \ {x} : Finset (Fin 4)).card := Finset.card_le_card hsub
        _ = 3 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({x} : Finset (Fin 4)))
          simp at this
          omega
    let col : (H.induce (U : Set (Fin 4))).Coloring (Fin 3) :=
      SimpleGraph.Coloring.mk
        (fun y ↦ ⟨(U.equivFin ⟨y.1, y.2⟩).1, (U.equivFin ⟨y.1, y.2⟩).2.trans_le hU_card⟩)
        (fun {a b} hadj hfab ↦ hadj.ne (Subtype.ext (by
          have hfin : U.equivFin ⟨a.1, a.2⟩ = U.equivFin ⟨b.1, b.2⟩ :=
            Fin.ext (congrArg (fun x : Fin 3 ↦ x.val) hfab)
          have hinj := (U.equivFin).injective hfin
          exact congrArg Subtype.val hinj)))
    rcases hU with ⟨T, hcost, -, hno⟩
    rw [Template.cost_def] at hcost
    have hsum_le : T.S.card + T.forbiddenWeight Finset.univ ≤ 1 := by omega
    by_cases hS1 : T.S.card = 1
    · have hw0 : T.forbiddenWeight Finset.univ = 0 := by omega
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hS1
      have hs_mem : s ∈ T.S := by rw [hs]; exact Finset.mem_singleton_self _
      let σ := Equiv.swap (col s) (T.c ⟨s, hs_mem⟩)
      refine hno ⟨(SimpleGraph.Iso.completeGraph σ).toHom.comp col, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · have hvs : v = s := by
          have hv' := hv
          rwa [hs, Finset.mem_singleton] at hv'
        subst hvs
        change σ (col v) = T.c ⟨v, hv⟩
        have hcol_eq : col v = col v := rfl
        exact Equiv.swap_apply_left _ _
      · have hFv : (T.F v).card = 0 := by
          have h1 : (T.F v).card ≤ T.forbiddenWeight Finset.univ := by
            rw [Template.forbiddenWeight_def]
            exact Finset.single_le_sum (f := fun z ↦ (T.F z).card)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
          omega
        rw [Finset.card_eq_zero.mp hFv]
        exact Finset.notMem_empty _
    · have hS0 : T.S.card = 0 := by omega
      have hTS_empty : T.S = ∅ := Finset.card_eq_zero.mp hS0
      by_cases hpos : ∃ u : (U : Set (Fin 4)), (T.F u).card = 1
      · obtain ⟨u, hu⟩ := hpos
        have hex : ∃ β : Fin 3, β ∉ T.F u := by
          by_contra hnone
          push Not at hnone
          have hsub : Finset.univ ⊆ T.F u := fun c _ ↦ hnone c
          have hle := Finset.card_le_card hsub
          simp only [Finset.card_univ, Fintype.card_fin] at hle
          omega
        obtain ⟨β, hβ⟩ := hex
        let σ := Equiv.swap (col u) β
        refine hno ⟨(SimpleGraph.Iso.completeGraph σ).toHom.comp col, fun v hv ↦
          absurd (hTS_empty ▸ hv) (Finset.notMem_empty _), fun v hv ↦ ?_⟩
        by_cases hvu : v = u
        · subst hvu
          change σ (col v) ∉ T.F v
          rwa [Equiv.swap_apply_left]
        · have hFuv : (T.F u).card + (T.F v).card ≤ T.forbiddenWeight Finset.univ := by
            rw [Template.forbiddenWeight_def]
            have hu_mem : u ∈ Finset.univ \ T.S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun h ↦ (hTS_empty ▸ h) |> Finset.notMem_empty _⟩
            have hv_mem : v ∈ Finset.univ \ T.S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
            have hsub : ({u, v} : Finset _) ⊆ Finset.univ \ T.S := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hu_mem
              · rwa [Finset.mem_singleton.mp hz']
            have hsum := Finset.sum_le_sum_of_subset (f := fun z ↦ (T.F z).card) hsub
            rw [Finset.sum_pair (Ne.symm hvu)] at hsum
            exact hsum
          have hFv : (T.F v).card = 0 := by omega
          rw [Finset.card_eq_zero.mp hFv]
          exact Finset.notMem_empty _
      · push Not at hpos
        refine hno ⟨col, fun v hv ↦ absurd (hTS_empty ▸ hv) (Finset.notMem_empty _),
          fun v hv ↦ ?_⟩
        have h1 : (T.F v).card ≤ T.forbiddenWeight Finset.univ := by
          rw [Template.forbiddenWeight_def]
          exact Finset.single_le_sum (f := fun z ↦ (T.F z).card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
        have hFv : (T.F v).card = 0 := by
          have hne := hpos v
          omega
        rw [Finset.card_eq_zero.mp hFv]
        exact Finset.notMem_empty _
  · obtain ⟨T, hT⟩ := exists_isGood_of_isInextensible le_rfl (by simp) hInext
    exact ⟨T, hT, by simp⟩

/-- Concrete non-degenerate instantiation of `AdmissibleLightDecomposition` and `IsExact` on `K₄`
with `k = 2`, `|C| = 6 = 3k`, `S = {0}`, `F(1) = {1}`, `F(2) = {2}`, `U = {1}` (`q = 1`), and
`R = 2` residual singletons `{2}, {3}`, together with a respecting `6`-coloring produced by the
recoloring construction. -/
theorem exists_exact_admissibleLightDecomposition_complete_fin4 :
    let H : SimpleGraph (Fin 4) := ⊤
    ∃ (T : Template H (Fin 6)) (D : AdmissibleLightDecomposition H (Fin 6) T 2),
      T.cost 2 < 2 * 2 ^ 2 ∧
      (∀ v, v ∉ T.S → (T.F v).card ≤ 2 - 1) ∧
      D.IsExact ∧
      3 * 2 ≤ Fintype.card (Fin 6) ∧
      ∃ φ : H.Coloring (Fin 6), T.Respects φ := by
  intro H
  let S₀ : Finset (Fin 4) := {0}
  let T : Template H (Fin 6) :=
    { S := S₀
      c := SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 6)) (fun {x y} hadj ↦ by
        have hx : x.1 = 0 := Finset.mem_singleton.mp (Finset.mem_coe.mp x.2)
        have hy : y.1 = 0 := Finset.mem_singleton.mp (Finset.mem_coe.mp y.2)
        exact absurd (Subtype.ext (hx.trans hy.symm)) hadj.ne)
      F := fun v ↦ if v = 1 then {1} else if v = 2 then {2} else ∅ }
  have hT_cost : T.cost 2 < 2 * 2 ^ 2 := by
    have hs : T.S.card = 1 := by decide
    have hw : T.forbiddenWeight Finset.univ = 2 := by
      rw [Template.forbiddenWeight_def]
      have hdiff : (Finset.univ \ S₀ : Finset (Fin 4)) = {1, 2, 3} := by decide
      rw [hdiff]
      decide
    rw [Template.cost_def, hs, hw]
    decide
  have hT_F : ∀ v : Fin 4, v ∉ T.S → (T.F v).card ≤ 2 - 1 := fun v _ ↦ by
    match v with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
  let U₀ : Finset (Fin 4) := {1}
  let D : AdmissibleLightDecomposition H (Fin 6) T 2 :=
    { U := U₀
      U_disjoint := by decide
      colU := SimpleGraph.Coloring.mk (fun _ ↦ (2 : Fin 6)) (fun {x y} hadj ↦ by
        have hx : x.1 = 1 := Finset.mem_singleton.mp (Finset.mem_coe.mp x.2)
        have hy : y.1 = 1 := Finset.mem_singleton.mp (Finset.mem_coe.mp y.2)
        exact absurd (Subtype.ext (hx.trans hy.symm)) hadj.ne)
      usedU := {2}
      q := 1
      colU_mem := fun _ ↦ by
        change (2 : Fin 6) ∈ ({2} : Finset (Fin 6))
        exact Finset.mem_singleton_self _
      usedU_card := by decide
      usedU_disjoint := fun _ _ ↦ by
        change (2 : Fin 6) ≠ (0 : Fin 6)
        decide
      colU_avoids := fun u ↦ by
        have hu : u.1 = 1 := Finset.mem_singleton.mp (Finset.mem_coe.mp u.2)
        change (2 : Fin 6) ∉ T.F u.1
        dsimp only [T]
        rw [hu]
        decide
      R := 2
      Q := fun j ↦ if j = 0 then {2} else {3}
      Q_disjoint := fun i j hij ↦ by
        match i, j with
        | 0, 0 => exact absurd rfl hij
        | 0, 1 => decide
        | 1, 0 => decide
        | 1, 1 => exact absurd rfl hij
      covers := fun v hvS hvU ↦ by
        match v with
        | 0 => exact absurd (by decide : (0 : Fin 4) ∈ S₀) hvS
        | 1 => exact absurd (by decide : (1 : Fin 4) ∈ U₀) hvU
        | 2 => exact ⟨0, by decide⟩
        | 3 => exact ⟨1, by decide⟩
      Q_disjoint_SU := fun j ↦ by
        match j with
        | 0 => constructor <;> decide
        | 1 => constructor <;> decide
      Q_indep := fun j x hx y hy hne _ ↦ by
        match j with
        | 0 =>
          have hx' : x = 2 := Finset.mem_singleton.mp hx
          have hy' : y = 2 := Finset.mem_singleton.mp hy
          exact hne (hx'.trans hy'.symm)
        | 1 =>
          have hx' : x = 3 := Finset.mem_singleton.mp hx
          have hy' : y = 3 := Finset.mem_singleton.mp hy
          exact hne (hx'.trans hy'.symm)
      Q_light := fun j ↦ by
        have hdisj : Disjoint (if j = 0 then ({2} : Finset (Fin 4)) else {3}) T.S := by
          match j with
          | 0 => decide
          | 1 => decide
        rw [Template.forbiddenWeight_eq_sum_of_disjoint T hdisj]
        match j with
        | 0 =>
          change ∑ v ∈ ({2} : Finset (Fin 4)), (T.F v).card < 2
          simp [T]
        | 1 =>
          change ∑ v ∈ ({3} : Finset (Fin 4)), (T.F v).card < 2
          simp [T] }
  have hexact : D.IsExact := by
    rw [AdmissibleLightDecomposition.isExact_iff]
    change 2 + 1 ≤ 2 * 2 - ({0} : Finset (Fin 4)).card + 1
    decide
  have hC6 : 3 * 2 ≤ Fintype.card (Fin 6) := by simp
  exact ⟨T, D, hT_cost, hT_F, hexact, hC6,
    D.exists_coloring_respects_aux hT_cost (by decide) hC6 hexact⟩

end Decomposition

end Papers.arxiv_2605_02543
