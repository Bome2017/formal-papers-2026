module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azem Adibelli and István Tomon, "Ramsey
   theory of low-degree semialgebraic relations", arXiv:2602.18316 (v1),
   https://arxiv.org/abs/2602.18316v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18316.Defs
public import Papers.arxiv_2602_18316.DominantSign

import Papers.arxiv_2602_18316.ExpSepTuples
import Papers.arxiv_2602_18316.SemilinearRamsey

/-!
# Low-Degree Semialgebraic and Quasi-Algebraic Hypergraph Ramsey Theorems

This module assembles the main theorems of Azem Adibelli and István Tomon, *Ramsey theory of
low-degree semialgebraic relations* (`arXiv:2602.18316v1`), under standard Lean axioms:

- **Section 4 (`D = 2, m = 1` warm-up)**:
  `exists_isHomogeneous_semialgebraic_two_one` and
  `exists_isHomogeneous_card_eq_semialgebraic_two_one`, proving the tower-height-`12` Ramsey
  bound `N ≤ towerNat 12 (C * n)` for `(d, 2, 1)` semialgebraic hypergraphs uniformly in `d`.
- **Section 5.3 (general quasi-algebraic Ramsey theorem)**:
  `exists_expSeparated_decomp_of_isDDependent`, `exists_isHomogeneous_quasiAlgebraic`, and
  `exists_isHomogeneous_card_eq_quasiAlgebraic`, proving the tower-height
  `quasiAlgebraicTowerHeight D = D * (D ^ 2 + 6 * D + 1) / 2` Ramsey bound for `r`-uniform
  quasi-algebraic hypergraphs of complexity `(D, m)`.
- **Main theorem**:
  `exists_isHomogeneous_semialgebraic`, `exists_isHomogeneous_card_eq_semialgebraic`,
  `exists_isHomogeneous_semialgebraic_large`, and
  `exists_isHomogeneous_card_eq_semialgebraic_large`, proving `N ≤ towerNat (3 * D ^ 3) n` for
  sufficiently large `N` (depending only on `r, D, m`, uniformly in `d`) across all `D : ℕ`.
- **Intended-domain geometric benchmarks**:
  `exists_isHomogeneous_cupHypergraph`, `exists_isHomogeneous_cupHypergraph_large`,
  `exists_isHomogeneous_monotoneSeqGraph_large`, and `exists_cupHypergraph_not_isHomogeneous_fin4`.

## Source correspondence

- `semialgebraic.tex`:
  - Section 1, `\label{thm:main}` (lines 85–88) and geometric examples `H_cup`, `G_mon`
    (lines 74–76): `exists_isHomogeneous_semialgebraic`,
    `exists_isHomogeneous_card_eq_semialgebraic`, `exists_isHomogeneous_semialgebraic_large`,
    `exists_isHomogeneous_card_eq_semialgebraic_large`, `exists_isHomogeneous_cupHypergraph`,
    `exists_isHomogeneous_cupHypergraph_large`, `exists_isHomogeneous_monotoneSeqGraph_large`.
  - Section 4, Theorem 4.3 (lines 303–328): `exists_isHomogeneous_semialgebraic_two_one`,
    `exists_isHomogeneous_card_eq_semialgebraic_two_one`.
  - Section 5.3, Theorem 5.5 (lines 577–628) and main-theorem
    deduction (lines 630–635): `quasiAlgebraicTowerHeight`,
    `exists_expSeparated_decomp_of_isDDependent`, `exists_isHomogeneous_quasiAlgebraic`,
    `exists_isHomogeneous_card_eq_quasiAlgebraic`, `quasiAlgebraicTowerHeight_lt_three_mul_cube`.

## Formalization Notes

- For `r < D`, `IsSemialgebraicOfComplexity.isQuasiAlgebraic_min` (complexity `(min D r, m)`) is
  used in place of the literal unguarded `(D, m)` inclusion (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2602_18316

/-! ### Tower height and arithmetic absorption helpers -/

section TowerHelpers

/-- Tower height `K = D * (D^2 + 6*D + 1) / 2` in the general quasi-algebraic Ramsey bound. -/
def quasiAlgebraicTowerHeight (D : ℕ) : ℕ := D * (D ^ 2 + 6 * D + 1) / 2

/-- Definitional unfolding of `quasiAlgebraicTowerHeight`. -/
theorem quasiAlgebraicTowerHeight_def (D : ℕ) :
    quasiAlgebraicTowerHeight D = D * (D ^ 2 + 6 * D + 1) / 2 := by rfl

@[simp]
theorem quasiAlgebraicTowerHeight_zero : quasiAlgebraicTowerHeight 0 = 0 := by decide

@[simp]
theorem quasiAlgebraicTowerHeight_one : quasiAlgebraicTowerHeight 1 = 4 := by decide

@[simp]
theorem quasiAlgebraicTowerHeight_two : quasiAlgebraicTowerHeight 2 = 17 := by decide

/-- Monotonicity of `quasiAlgebraicTowerHeight`. -/
theorem quasiAlgebraicTowerHeight_mono {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    quasiAlgebraicTowerHeight D₁ ≤ quasiAlgebraicTowerHeight D₂ := by
  refine Nat.div_le_div_right (Nat.mul_le_mul h ?_)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 6 h)) 1

/-- For `2 ≤ D`, `quasiAlgebraicTowerHeight D + 1 ≤ 3 * D ^ 3`. -/
theorem quasiAlgebraicTowerHeight_lt_three_mul_cube {D : ℕ} (hD : 2 ≤ D) :
    quasiAlgebraicTowerHeight D + 1 ≤ 3 * D ^ 3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hdiff : ((d + 2) * ((d + 2) ^ 2 + 6 * (d + 2) + 1) + 2) +
      (5 * d ^ 3 + 24 * d ^ 2 + 35 * d + 12) = 2 * (3 * (d + 2) ^ 3) := by ring
  have hpoly : (d + 2) * ((d + 2) ^ 2 + 6 * (d + 2) + 1) + 2 ≤ 2 * (3 * (d + 2) ^ 3) := by omega
  have hdiv : ((d + 2) * ((d + 2) ^ 2 + 6 * (d + 2) + 1) + 2) / 2 ≤ 3 * (d + 2) ^ 3 :=
    (Nat.div_le_div_right hpoly).trans (by rw [Nat.mul_div_right _ (by omega)])
  have hadd : (d + 2) * ((d + 2) ^ 2 + 6 * (d + 2) + 1) / 2 + 1 =
      ((d + 2) * ((d + 2) ^ 2 + 6 * (d + 2) + 1) + 2) / 2 := by
    rw [show (d + 2) * ((d + 2) ^ 2 + 6 * (d + 2) + 1) + 2 =
      (d + 2) * ((d + 2) ^ 2 + 6 * (d + 2) + 1) + 2 * 1 by omega,
      Nat.add_mul_div_left _ _ (by omega)]
  rw [quasiAlgebraicTowerHeight_def, hadd]
  exact hdiv

private lemma towerNat_comp_pow_le {H₁ H₂ C₁ e x : ℕ} (hH1 : 1 ≤ H₁) (hH2 : 2 ≤ H₂)
    (he : 1 ≤ e) (hx : 1 ≤ x) :
    towerNat H₁ (C₁ * towerNat H₂ x ^ e) ≤ towerNat (H₁ + H₂ - 1) ((C₁ + 1) * (e * x)) := by
  have hx1 : 1 ≤ e * x := Nat.mul_pos he hx
  have hpow : towerNat H₂ x ^ e ≤ towerNat H₂ (e * x) := towerNat_pow_le hH2 he hx
  have hmul : C₁ * towerNat H₂ x ^ e ≤ towerNat H₂ ((C₁ + 1) * (e * x)) :=
    (Nat.mul_le_mul_left C₁ hpow).trans (mul_towerNat_le hH2 hx1)
  exact (towerNat_mono_right hmul).trans_eq (towerNat_towerNat hH1 (by omega) _)

private lemma exists_isHomogeneous_card_eq_of_towerNat {r K C : ℕ} (_hK : 1 ≤ K) (hC : 1 ≤ C)
    {W : Type*} [Fintype W] {H : TauCeti.UniformHypergraph r W} {n : ℕ}
    (hBound : ∀ (H' : TauCeti.UniformHypergraph r W), H' = H →
      ∃ T : Finset W, IsHomogeneous H' T ∧ Fintype.card W ≤ towerNat K (C * T.card))
    (hW : towerNat K (C * n) ≤ Fintype.card W) :
    ∃ T : Finset W, IsHomogeneous H T ∧ T.card = n := by
  obtain ⟨T₀, hT₀, hcard⟩ := hBound H rfl
  have hnT : n ≤ T₀.card := by
    by_contra! hlt
    have hltW : towerNat K (C * T₀.card) < towerNat K (C * n) :=
      towerNat_strictMono_right (Nat.mul_lt_mul_of_pos_left hlt hC)
    omega
  obtain ⟨T, hTT₀, hTc⟩ := Finset.exists_subset_card_eq hnT
  exact ⟨T, hT₀.subset hTT₀, hTc⟩

end TowerHelpers

/-! ### Tuple transport and subset-homogeneity helpers -/

section TupleTransport

private def castOrderEmb {A : Type*} [LinearOrder A] {a b : ℕ} (h : a = b)
    (x : Fin a ↪o A) : Fin b ↪o A :=
  (Fin.castOrderIso h.symm).toOrderEmbedding.trans x

private lemma castOrderEmb_inj {A : Type*} [LinearOrder A] {a b : ℕ} (h : a = b) :
    Function.Injective (castOrderEmb (A := A) h) := fun x y hxy ↦
  RelEmbedding.ext fun i ↦ by
    have := DFunLike.congr_fun hxy (Fin.cast h i)
    simpa [castOrderEmb] using this

private lemma subTuple_castOrderEmb {A : Type*} [LinearOrder A] {r a b : ℕ} (h : a = b)
    (x : Fin r ↪o A) (I : Fin a ↪o Fin r) :
    subTuple x (castOrderEmb h I) = castOrderEmb h (subTuple x I) := by
  ext i; simp [subTuple_apply, castOrderEmb]

private lemma map_finset_subtype_iso {A : Type*} [LinearOrder A] (U : Finset A)
    (S₀ : Finset U) :
    ∃ (S : Finset A) (iso : S ≃o S₀),
      S.card = S₀.card ∧
      (iso.toOrderEmbedding.trans (finsetSubtypeEmb S₀)).trans (finsetSubtypeEmb U) =
        finsetSubtypeEmb S := by
  let f := finsetSubtypeEmb U
  let S := S₀.map f.toEmbedding
  let e : S₀ ≃o S :=
    { toEquiv := Equiv.ofBijective (fun x ↦ ⟨f x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
         fun y ↦ let ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2; ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
      map_rel_iff' := f.le_iff_le }
  refine ⟨S, e.symm, Finset.card_map _, RelEmbedding.ext fun x ↦ ?_⟩
  have hval : ((e (e.symm x)).1 : A) = ((e.symm x).1 : A) := finsetSubtypeEmb_apply U _
  have hx : ((e (e.symm x)).1 : A) = (x : A) := congrArg Subtype.val (e.apply_symm_apply x)
  simp only [RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, finsetSubtypeEmb_apply]
  exact hval.symm.trans hx

private lemma isHomogeneous_quasiAlgebraic_map_subtype {A : Type*} [Fintype A] [LinearOrder A]
    {r m : ℕ} (f : Fin m → (Fin r ↪o A) → ℝ) (Γ : (Fin m → Bool) → Bool)
    (S : Finset A) (T₀ : Finset S)
    (hT₀ : IsHomogeneous
      (quasiAlgebraicHypergraph S (fun j a ↦ f j (a.trans (finsetSubtypeEmb S))) Γ) T₀) :
    IsHomogeneous (quasiAlgebraicHypergraph A f Γ)
      (T₀.map (finsetSubtypeEmb S).toEmbedding) := by
  classical
  let ι := finsetSubtypeEmb S
  have hι : ∀ u : S, ι.toEmbedding u = (u : A) := fun u ↦ finsetSubtypeEmb_apply S u
  let fS : Fin m → (Fin r ↪o S) → ℝ := fun j a ↦ f j (a.trans ι)
  let T := T₀.map ι.toEmbedding
  have liftEdge : ∀ (e : Finset A) (he : e.card = r), e ⊆ T →
      ∃ e₀ : Finset S, ∃ he₀ : e₀.card = r, e₀ ⊆ T₀ ∧
        e₀.map ι.toEmbedding = e ∧
        (e₀.orderEmbOfFin he₀).trans ι = e.orderEmbOfFin he := by
    intro e he heT
    let e₀ : Finset S := Finset.univ.filter fun u ↦ (u : A) ∈ e
    have hmap : e₀.map ι.toEmbedding = e := by
      ext x; simp only [e₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, hι]
      refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hxe ↦ ?_⟩
      rcases Finset.mem_map.mp (heT hxe) with ⟨u, _, hux⟩
      rw [hι] at hux
      exact ⟨u, hux.symm ▸ hxe, hux⟩
    have he₀ : e₀.card = r := by rw [← Finset.card_map ι.toEmbedding, hmap, he]
    have he₀T : e₀ ⊆ T₀ := fun u hu ↦ by
      have hxu : (u : A) ∈ T := heT (Finset.mem_filter.mp hu).2
      rcases Finset.mem_map.mp hxu with ⟨v, hvT₀, hvu⟩
      rw [hι] at hvu
      exact Subtype.ext hvu ▸ hvT₀
    have hemb : (e₀.orderEmbOfFin he₀).trans ι = e.orderEmbOfFin he :=
      Finset.orderEmbOfFin_unique' he fun i ↦ by
        rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]
        exact (Finset.mem_filter.mp (e₀.orderEmbOfFin_mem he₀ i)).2
    exact ⟨e₀, he₀, he₀T, hmap, hemb⟩
  rcases isHomogeneous_iff.mp hT₀ with hcl | hind
  · refine isHomogeneous_iff.mpr (Or.inl (isClique_iff.mpr fun e he heT ↦ ?_))
    obtain ⟨e₀, he₀, he₀T, _, hemb⟩ := liftEdge e he heT
    have hmem := mem_edges_quasiAlgebraicHypergraph_iff.mp (isClique_iff.mp hcl he₀ he₀T)
    exact mem_edges_quasiAlgebraicHypergraph_iff.mpr ⟨he, by
      simpa only [fS, ← hemb] using hmem.2⟩
  · refine isHomogeneous_iff.mpr (Or.inr (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr
      fun e he heT ↦ ?_))
    obtain ⟨he_card, hΓ⟩ := mem_edges_quasiAlgebraicHypergraph_iff.mp he
    obtain ⟨e₀, he₀, he₀T, _, hemb⟩ := liftEdge e he_card heT
    have he₀_mem : e₀ ∈ (quasiAlgebraicHypergraph S fS Γ).edges :=
      mem_edges_quasiAlgebraicHypergraph_iff.mpr ⟨he₀, by simpa only [fS, ← hemb] using hΓ⟩
    exact TauCeti.UniformHypergraph.isStrongIndep_iff.mp hind e₀ he₀_mem he₀T

private lemma isHomogeneous_uniform_zero_tower {K : ℕ} {W : Type*} [Fintype W]
    (H : TauCeti.UniformHypergraph 0 W) :
    ∃ T : Finset W, IsHomogeneous H T ∧ Fintype.card W ≤ towerNat K (1 * T.card) ∧
      (1 ≤ Fintype.card W → 1 ≤ T.card) := by
  classical
  refine ⟨Finset.univ, ?_, ?_, fun h ↦ by simpa using h⟩
  · by_cases hmem : (∅ : Finset W) ∈ H.edges
    · exact isHomogeneous_iff.mpr (Or.inl (isClique_iff.mpr fun e he _ ↦
        Finset.card_eq_zero.mp he ▸ hmem))
    · exact isHomogeneous_iff.mpr (Or.inr (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr
        fun e he _ ↦ hmem (Finset.card_eq_zero.mp (H.edge_card e he) ▸ he)))
  · rw [Finset.card_univ, one_mul]; exact le_towerNat_self K _

private lemma isHomogeneous_uniform_one_linear {W : Type*} [Fintype W]
    (H : TauCeti.UniformHypergraph 1 W) :
    ∃ T : Finset W, IsHomogeneous H T ∧ Fintype.card W ≤ 2 * T.card ∧
      (1 ≤ Fintype.card W → 1 ≤ T.card) := by
  classical
  let Win : Finset W := Finset.univ.filter fun w ↦ ({w} : Finset W) ∈ H.edges
  let Wout : Finset W := Finset.univ.filter fun w ↦ ({w} : Finset W) ∉ H.edges
  have hsum : Win.card + Wout.card = Fintype.card W := by
    simpa [Win, Wout] using Finset.card_filter_add_card_filter_not
      (fun w : W ↦ ({w} : Finset W) ∈ H.edges) (s := Finset.univ)
  have hWin : IsHomogeneous H Win :=
    isHomogeneous_iff.mpr (Or.inl (isClique_iff.mpr fun e he hW ↦ by
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp he
      exact (Finset.mem_filter.mp (hW (Finset.mem_singleton_self w))).2))
  have hWout : IsHomogeneous H Wout := isHomogeneous_iff.mpr
    (Or.inr (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he hW ↦ by
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (H.edge_card e he)
      exact (Finset.mem_filter.mp (hW (Finset.mem_singleton_self w))).2 he))
  let T : Finset W := if Win.card ≥ Wout.card then Win else Wout
  have hT_hom : IsHomogeneous H T := by dsimp [T]; split_ifs; exacts [hWin, hWout]
  have hN_le : Fintype.card W ≤ 2 * T.card := by dsimp [T]; split_ifs <;> omega
  exact ⟨T, hT_hom, hN_le, fun _ ↦ by omega⟩

private lemma isHomogeneous_uniform_one_tower {K : ℕ} {W : Type*} [Fintype W]
    (H : TauCeti.UniformHypergraph 1 W) :
    ∃ T : Finset W, IsHomogeneous H T ∧ Fintype.card W ≤ towerNat K (2 * T.card) ∧
      (1 ≤ Fintype.card W → 1 ≤ T.card) := by
  obtain ⟨T, hT, hN_le, hpos⟩ := isHomogeneous_uniform_one_linear H
  exact ⟨T, hT, hN_le.trans (le_towerNat_self K _), hpos⟩

end TupleTransport

/-! ### Section 4 warm-up: `(d, 2, 1)` semialgebraic Ramsey theorem (`tw_{12}`) -/

section DegreeTwoTheorem

private def finEquivOrderEmbOneLocal (r : ℕ) : Fin r ≃ (Fin 1 ↪o Fin r) where
  toFun := singletonOrderEmb
  invFun I := I 0
  left_inv i := singletonOrderEmb_apply i 0
  right_inv I := by ext k; rw [Fin.eq_zero k, singletonOrderEmb_apply]

/-- **Theorem 4.3 (`(d, 2, 1)` semialgebraic Ramsey bound)**: for every `r : ℕ`, there exists a
constant `C ≥ 1` such that every finite `r`-uniform semialgebraic hypergraph `H` of description
complexity `(d, 2, 1)` on `W` (uniformly over ambient dimension `d`) contains a homogeneous subset
`T : Finset W` with `Fintype.card W ≤ towerNat 12 (C * T.card)` (and `1 ≤ T.card` whenever
`1 ≤ Fintype.card W`). -/
theorem exists_isHomogeneous_semialgebraic_two_one (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (d : ℕ) (W : Type*) [Fintype W] (H : TauCeti.UniformHypergraph r W),
        IsSemialgebraicOfComplexity d 2 1 H →
        ∃ T : Finset W,
          IsHomogeneous H T ∧
          Fintype.card W ≤ towerNat 12 (C * T.card) ∧
          (1 ≤ Fintype.card W → 1 ≤ T.card) := by
  classical
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨1, le_rfl, fun _ W _ H _ ↦ isHomogeneous_uniform_zero_tower H⟩
  rcases eq_or_ne r 1 with rfl | hr1
  · exact ⟨2, by omega, fun _ W _ H _ ↦ isHomogeneous_uniform_one_tower H⟩
  have hr2 : 2 ≤ r := by omega
  let idxEquiv : (Fin 2 ↪o Fin r) ≃ Fin (Fintype.card (Fin 2 ↪o Fin r)) := Fintype.equivFin _
  obtain ⟨C₁, hC₁, hSep2⟩ := exists_simultaneous_pair_tupleEquiv_isExpSeparated
    (Fintype.card (Fin 2 ↪o Fin r))
  obtain ⟨C₂, hC₂, hShifted⟩ := exists_simultaneous_shiftedExponential r
  obtain ⟨C₃, hC₃, hDom⟩ := exists_isHomogeneous_of_expSeparated_decomp (D := 2) (by omega) r 1
  let C : ℕ := (C₁ + 1) * (3 * (C₂ * C₃))
  have hC_pos : 1 ≤ C := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos hC₂ hC₃))
  refine ⟨C, hC_pos, fun d W _ H hH ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW0 | hWpos
  · exact ⟨∅, isHomogeneous_of_card_le_one H (by omega) (by simp), by rw [hW0]; exact Nat.zero_le _,
      fun h ↦ by omega⟩
  obtain ⟨A, hFinA, hOrdA, f, Γ, hf, hIso⟩ := isQuasiAlgebraic_iff.mp (hH.isQuasiAlgebraic hr2)
  let _ : Fintype A := hFinA; let _ : LinearOrder A := hOrdA
  obtain ⟨φIso⟩ := TauCeti.UniformHypergraph.isIso_iff.mp hIso
  have hcardWA : Fintype.card W = Fintype.card A := Fintype.card_congr φIso.toEquiv
  have hApos : 1 ≤ Fintype.card A := by omega
  obtain ⟨φ, hφ⟩ := isDDependent_iff.mp (hf 0)
  obtain ⟨S₁, σ₂_raw, hA_S₁, hS₁_pos', hS₁_sep⟩ :=
    hSep2 A (fun p b ↦ φ (idxEquiv.symm p) b)
  have hS₁_pos : 1 ≤ S₁.card := hS₁_pos' hApos
  have hρ_ex : ∀ I : Fin 2 ↪o Fin r, ∃ ρ : (Fin 1 ↪o Fin 2) → (Fin 1 ↪o S₁) → ℝ,
      ∀ b : Fin 2 ↪o S₁, restrictTupleFun (φ I) S₁ b =
        σ₂_raw (idxEquiv I) b - ∑ K : Fin 1 ↪o Fin 2, ρ K (subTuple b K) := fun I ↦ by
    have hteq := (hS₁_sep (idxEquiv I)).1
    rw [Equiv.symm_apply_apply] at hteq
    exact (tupleEquiv_iff_exists_orderEmb (by omega : 1 ≤ 2)).mp hteq
  choose ρ hρ using hρ_ex
  let P := (Fin 2 ↪o Fin r) × (Fin 1 ↪o Fin 2)
  let φ₁ : Fin r → S₁ → ℝ := fun i x ↦
    ∑ p ∈ Finset.univ.filter (fun p : P ↦ subTuple p.1 p.2 0 = i),
      -ρ p.1 p.2 (singletonOrderEmb x)
  obtain ⟨S₂, τ, w, hS₁_S₂, hS₂_pos', hS₂_wex⟩ := hShifted S₁ φ₁
  rw [Fintype.card_coe S₁] at hS₁_S₂
  have hS₂_pos : 1 ≤ S₂.card := hS₂_pos' (by rwa [Fintype.card_coe S₁])
  obtain ⟨S, iso, hScard, hemb⟩ := map_finset_subtype_iso S₁ S₂
  let embS₁ : S ↪o S₁ := iso.toOrderEmbedding.trans (finsetSubtypeEmb S₂)
  have hemb_trans : embS₁.trans (finsetSubtypeEmb S₁) = finsetSubtypeEmb S := hemb
  let σ : Fin 1 → (I : LeqTuple r 2) → (Fin I.1.1 ↪o S) → ℝ := fun _ I c ↦
    if h0 : I.1.1 = 0 then ∑ i : Fin r, w i
    else if h1 : I.1.1 = 1 then
      let i₀ : Fin r := I.2 ⟨0, by omega⟩
      φ₁ i₀ (iso (c ⟨0, by omega⟩)).1 - w i₀
    else if h2 : I.1.1 = 2 then
      σ₂_raw (idxEquiv (castOrderEmb h2 I.2)) ((castOrderEmb h2 c).trans embS₁)
    else 0
  let fS : Fin 1 → (Fin r ↪o S) → ℝ := fun j a ↦ f j (a.trans (finsetSubtypeEmb S))
  have hf_decomp : ∀ (j : Fin 1) (a : Fin r ↪o S),
      fS j a = ∑ I : LeqTuple r 2, σ j I (subTuple a I.2) := fun j a ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hsum_step :
        (∑ I : LeqTuple r 2, σ 0 I (subTuple a I.2)) =
          (∑ i : Fin r, w i) +
            (∑ i : Fin r, (φ₁ i (iso (a i)).1 - w i)) +
            ∑ I : Fin 2 ↪o Fin r, σ₂_raw (idxEquiv I) (subTuple (a.trans embS₁) I) := by
      rw [Fintype.sum_sigma, Fin.sum_univ_three]; dsimp only
      have hL0 :
          (∑ I : Fin (0 : Fin 3).1 ↪o Fin r, σ 0 ⟨0, I⟩ (subTuple a I)) = ∑ i : Fin r, w i := by
        let e0 : Fin (0 : Fin 3).1 ↪o Fin r := OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ i.elim0
        have hsub0 : Subsingleton (Fin (0 : Fin 3).1 ↪o Fin r) :=
          ⟨fun x y ↦ RelEmbedding.ext fun i ↦ i.elim0⟩
        rw [Fintype.sum_eq_single e0 (fun x hx ↦ absurd (Subsingleton.elim x e0) hx)]
        simp [σ]
      have hL1 :
          (∑ I : Fin (1 : Fin 3).1 ↪o Fin r, σ 0 ⟨1, I⟩ (subTuple a I)) =
            ∑ i : Fin r, (φ₁ i (iso (a i)).1 - w i) := by
        change (∑ I : Fin 1 ↪o Fin r, σ 0 ⟨1, I⟩ (subTuple a I)) = _
        rw [← (finEquivOrderEmbOneLocal r).sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [σ, finEquivOrderEmbOneLocal]
        simp [singletonOrderEmb_apply, subTuple_apply]
      have hL2 :
          (∑ I : Fin (2 : Fin 3).1 ↪o Fin r, σ 0 ⟨2, I⟩ (subTuple a I)) =
            ∑ I : Fin 2 ↪o Fin r, σ₂_raw (idxEquiv I) (subTuple (a.trans embS₁) I) := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        dsimp only [σ]
        rw [dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_left (show ((2 : Fin 3) : ℕ) = 2 by decide)]
        have hI : castOrderEmb (show ((2 : Fin 3) : ℕ) = 2 by decide) I = I :=
          RelEmbedding.ext fun _ ↦ rfl
        have hsub :
            (castOrderEmb (show ((2 : Fin 3) : ℕ) = 2 by decide) (subTuple a I)).trans embS₁ =
              subTuple (a.trans embS₁) I :=
          RelEmbedding.ext fun t ↦ by simp [castOrderEmb, subTuple_apply]
        rw [hI, hsub]
      rw [hL0, hL1, hL2]
    have hsplit_sum :
        (∑ i : Fin r, w i) + ∑ i : Fin r, (φ₁ i (iso (a i)).1 - w i) =
          ∑ i : Fin r, φ₁ i (iso (a i)).1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hfiber :
        (∑ i : Fin r, φ₁ i (iso (a i)).1) =
          ∑ I : Fin 2 ↪o Fin r, ∑ K : Fin 1 ↪o Fin 2,
            -ρ I K (subTuple (subTuple (a.trans embS₁) I) K) := by
      let comb : P → Fin r := fun p ↦ subTuple p.1 p.2 0
      have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset P)) comb
        fun p ↦ -ρ p.1 p.2 (singletonOrderEmb (iso (a (comb p))).1)
      have hleft : (∑ i : Fin r, φ₁ i (iso (a i)).1) =
          ∑ p : P, -ρ p.1 p.2 (singletonOrderEmb (iso (a (comb p))).1) := by
        rw [← hfib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [φ₁]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2]
      rw [hleft, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
      congr 2; ext t; rw [Fin.eq_zero t]
      simp [comb, embS₁, subTuple_apply, singletonOrderEmb_apply, finsetSubtypeEmb_apply]
    rw [hsum_step, hsplit_sum, hfiber]
    dsimp only [fS]
    rw [hφ (a.trans (finsetSubtypeEmb S)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have htrans_emb : subTuple (a.trans (finsetSubtypeEmb S)) I =
        (subTuple (a.trans embS₁) I).trans (finsetSubtypeEmb S₁) := by
      ext t; simp only [subTuple_apply, RelEmbedding.trans_apply]
      exact congrArg (fun g : S ↪o A ↦ g (a (I t))) hemb_trans.symm
    have hρI := hρ I (subTuple (a.trans embS₁) I)
    rw [restrictTupleFun_apply, ← htrans_emb] at hρI
    rw [hρI, Finset.sum_neg_distrib]; ring
  have hσ_sep : ∀ (j : Fin 1) (I : LeqTuple r 2), IsExpSeparated (σ j I) := fun _ ⟨⟨l, hl⟩, J⟩ ↦ by
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · have hsub0 : Subsingleton (Fin 0 ↪o S) := ⟨fun x y ↦ RelEmbedding.ext fun i ↦ i.elim0⟩
      exact isExpSeparated_of_subsingleton _
    · let i₀ : Fin r := J ⟨0, Nat.zero_lt_one⟩
      have hwex : IsWeaklyExponentialSeq (τ i₀) (fun x : S₂ ↦ φ₁ i₀ x.1 - w i₀) := hS₂_wex i₀
      let emb : (Fin 1 ↪o S) ↪ S₂ :=
        ⟨fun c ↦ iso (c ⟨0, by omega⟩), fun c₁ c₂ hEq ↦ RelEmbedding.ext fun t ↦ by
          rw [Fin.eq_zero t]; exact iso.injective hEq⟩
      have hEq : σ 0 ⟨⟨1, hl⟩, J⟩ = fun c ↦ φ₁ i₀ (emb c).1 - w i₀ := by
        ext c; simp [σ, emb, i₀]
      rw [hEq]; exact hwex.isExpSeparated.comp_embedding emb
    · let emb : (Fin 2 ↪o S) ↪ (Fin 2 ↪o S₁) :=
        ⟨fun c ↦ (castOrderEmb (rfl : 2 = 2) c).trans embS₁, fun c₁ c₂ hEq ↦
          castOrderEmb_inj (rfl : 2 = 2) (RelEmbedding.ext fun t ↦
            embS₁.injective (DFunLike.congr_fun hEq t))⟩
      have hEq : σ 0 ⟨⟨2, hl⟩, J⟩ = fun c ↦ σ₂_raw (idxEquiv (castOrderEmb rfl J)) (emb c) := by
        ext c; dsimp only [σ]
        rw [dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_left (rfl : (2 : ℕ) = 2)]
        exact congrArg _ (RelEmbedding.ext fun _ ↦ rfl)
      rw [hEq]; exact (hS₁_sep (idxEquiv (castOrderEmb rfl J))).2.comp_embedding emb
  obtain ⟨T₀, hT₀_hom, hS_T₀, hT₀_pos'⟩ := hDom S fS Γ σ hf_decomp hσ_sep
  have hS_pos : 1 ≤ S.card := hScard ▸ hS₂_pos
  have hT₀_pos : 1 ≤ T₀.card := hT₀_pos' (by rwa [Fintype.card_coe S])
  let TA : Finset A := T₀.map (finsetSubtypeEmb S).toEmbedding
  have hTA_hom : IsHomogeneous (quasiAlgebraicHypergraph A f Γ) TA :=
    isHomogeneous_quasiAlgebraic_map_subtype f Γ S T₀ hT₀_hom
  let T : Finset W := TA.map φIso.symm.toEquiv.toEmbedding
  have hT_card : T.card = T₀.card := by simp [T, TA]
  refine ⟨T, (Iso.isHomogeneous_map_iff φIso.symm).mpr hTA_hom, ?_, fun _ ↦ by omega⟩
  rw [Fintype.card_coe S] at hS_T₀
  have hS₁_le : S₁.card ≤ towerNat 5 (C₂ * C₃ * T₀.card) := by
    have h2 : S₁.card ≤ towerNat 2 (S.card ^ C₂) := by simpa [hScard] using hS₁_S₂
    have h4 : S.card ^ C₂ ≤ towerNat 4 (C₂ * (C₃ * T₀.card)) :=
      (Nat.pow_le_pow_left hS_T₀ C₂).trans
        (towerNat_pow_le (by omega) hC₂ (Nat.mul_pos hC₃ hT₀_pos))
    have h5 : towerNat 2 (S.card ^ C₂) ≤ towerNat 5 (C₂ * C₃ * T₀.card) := by
      simpa [towerNat_towerNat (by omega : 1 ≤ 2) (by omega : 1 ≤ 4), mul_assoc] using
        towerNat_mono_right (k := 2) h4
    exact h2.trans h5
  have hA_le : Fintype.card A ≤ towerNat 12 (C * T₀.card) := by
    have hcomp := towerNat_comp_pow_le (H₁ := 8) (H₂ := 5) (C₁ := C₁) (e := 3)
      (x := C₂ * C₃ * T₀.card) (by omega) (by omega) (by omega)
      (Nat.mul_pos (Nat.mul_pos hC₂ hC₃) hT₀_pos)
    have hle : C₁ * S₁.card ^ 3 ≤ C₁ * towerNat 5 (C₂ * C₃ * T₀.card) ^ 3 :=
      Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left hS₁_le 3)
    exact hA_S₁.trans ((towerNat_mono_right hle).trans (by simpa [C, mul_assoc] using hcomp))
  rwa [hcardWA, hT_card]

/-- Exact-size formulation of Theorem 4.3: if `towerNat 12 (C * n) ≤ Fintype.card W`, then any
`(d, 2, 1)` semialgebraic `r`-uniform hypergraph on `W` contains a homogeneous set of size `n`. -/
theorem exists_isHomogeneous_card_eq_semialgebraic_two_one (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (d : ℕ) (W : Type*) [Fintype W] (H : TauCeti.UniformHypergraph r W) (n : ℕ),
        IsSemialgebraicOfComplexity d 2 1 H →
        towerNat 12 (C * n) ≤ Fintype.card W →
        ∃ T : Finset W, IsHomogeneous H T ∧ T.card = n := by
  obtain ⟨C, hC, hThm⟩ := exists_isHomogeneous_semialgebraic_two_one r
  exact ⟨C, hC, fun d W _ H n hH hW ↦
    exists_isHomogeneous_card_eq_of_towerNat (by omega) hC
      (fun H' hEq ↦ let ⟨T, hT, hcard, _⟩ := hThm d W H' (hEq ▸ hH); ⟨T, hT, hcard⟩) hW⟩

end DegreeTwoTheorem

/-! ### Section 5.3: Downward `TupleEquiv` telescope and quasi-algebraic Theorem 5.5 -/

section QuasiAlgebraicTheorem

private lemma two_mul_telescope_height :
    ∀ d : ℕ, 1 ≤ d → 2 * (d * (d + 1) ^ 2 / 2 + 1) = d * (d + 1) ^ 2 + 2
  | 0, h => by omega
  | 1, _ => by decide
  | d + 2, _ => by
    have hev : (d + 2) * (d + 2 + 1) ^ 2 % 2 = 0 := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have : (k + k + 2) * (k + k + 2 + 1) ^ 2 = 2 * ((k + 1) * (k + k + 3) ^ 2) := by ring
        rw [this, Nat.mul_mod_right]
      · have : (2 * k + 1 + 2) * (2 * k + 1 + 2 + 1) ^ 2 =
            2 * ((2 * k + 3) * (2 * (k + 2) ^ 2)) := by ring
        rw [this, Nat.mul_mod_right]
    omega

private lemma telescope_tower_step {d : ℕ} (hd : 1 ≤ d) :
    expSepTowerHeight (d + 1) + (d * (d + 1) ^ 2 / 2 + 1) - 1 =
      (d + 1) * (d + 2) ^ 2 / 2 + 1 := by
  have h1 := two_mul_telescope_height d hd
  have h2 := two_mul_telescope_height (d + 1) (by omega)
  have hev : (d + 1) * (3 * (d + 1) + 1) % 2 = 0 := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (k + k + 1) * (3 * (k + k + 1) + 1) =
          2 * ((2 * k + 1) * (3 * k + 2)) := by ring
      rw [this, Nat.mul_mod_right]
    · have : (2 * k + 1 + 1) * (3 * (2 * k + 1 + 1) + 1) =
          2 * ((k + 1) * (6 * k + 7)) := by ring
      rw [this, Nat.mul_mod_right]
  have hpoly : (d + 1) * (3 * (d + 1) + 1) + d * (d + 1) ^ 2 = (d + 1) * (d + 2) ^ 2 := by ring
  rw [expSepTowerHeight_def]
  omega

private lemma exists_expSeparated_decomp_aux (r m : ℕ) :
    ∀ (d : ℕ), 1 ≤ d → d ≤ r →
      ∃ C : ℕ, 1 ≤ C ∧
        ∀ (A : Type*) [Fintype A] [LinearOrder A]
          (φ : Fin m → (Fin d ↪o Fin r) → (Fin d ↪o A) → ℝ),
          ∃ (S : Finset A) (σ : Fin m → (I : LeqTuple r d) → (Fin I.1.1 ↪o S) → ℝ),
            Fintype.card A ≤ towerNat (d * (d + 1) ^ 2 / 2 + 1) (C * S.card) ∧
            (1 ≤ Fintype.card A → 1 ≤ S.card) ∧
            (∀ j I, IsExpSeparated (σ j I)) ∧
            ∀ (j : Fin m) (a : Fin r ↪o S),
              (∑ I : Fin d ↪o Fin r, φ j I (subTuple (a.trans (finsetSubtypeEmb S)) I)) =
                ∑ I : LeqTuple r d, σ j I (subTuple a I.2)
  | 0, hd, _ => by omega
  | 1, _, _ => by
      classical
      let idxEquiv : (Fin m × (Fin 1 ↪o Fin r)) ≃ Fin (Fintype.card (Fin m × (Fin 1 ↪o Fin r))) :=
        Fintype.equivFin _
      obtain ⟨C, hC, hSep⟩ := exists_simultaneous_tupleEquiv_isExpSeparated (D := 1) le_rfl
        (Fintype.card (Fin m × (Fin 1 ↪o Fin r)))
      refine ⟨C, hC, fun A _ _ φ ↦ ?_⟩
      obtain ⟨S, σ₁, hA_S, hS_pos, hS_sep⟩ :=
        hSep A (fun p b ↦ φ (idxEquiv.symm p).1 (idxEquiv.symm p).2 b)
      have hρ_ex : ∀ (j : Fin m) (I : Fin 1 ↪o Fin r), ∃ t : ℝ,
          ∀ b : Fin 1 ↪o S, restrictTupleFun (φ j I) S b = σ₁ (idxEquiv (j, I)) b - t :=
        fun j I ↦ by
          have hteq := (hS_sep (idxEquiv (j, I))).1
          rw [Equiv.symm_apply_apply] at hteq
          exact tupleEquiv_one_iff.mp hteq
      choose t ht using hρ_ex
      let σ : Fin m → (I : LeqTuple r 1) → (Fin I.1.1 ↪o S) → ℝ := fun j I c ↦
        if h0 : I.1.1 = 0 then - ∑ K : Fin 1 ↪o Fin r, t j K
        else σ₁ (idxEquiv (j, castOrderEmb (by have := I.1.2; omega : I.1.1 = 1) I.2))
          (castOrderEmb (by have := I.1.2; omega : I.1.1 = 1) c)
      refine ⟨S, σ, by simpa [expSepTowerHeight_one] using hA_S, hS_pos,
        fun j ⟨⟨l, hl⟩, J⟩ ↦ ?_, fun j a ↦ ?_⟩
      · rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
        · have hsub0 : Subsingleton (Fin 0 ↪o S) := ⟨fun x y ↦ RelEmbedding.ext fun i ↦ i.elim0⟩
          exact isExpSeparated_of_subsingleton _
        · let emb : (Fin 1 ↪o S) ↪ (Fin 1 ↪o S) :=
            ⟨castOrderEmb (rfl : 1 = 1), castOrderEmb_inj (rfl : 1 = 1)⟩
          have hEqσ : σ j ⟨⟨1, hl⟩, J⟩ =
              fun c ↦ σ₁ (idxEquiv (j, castOrderEmb (rfl : 1 = 1) J)) (emb c) := by
            ext c; simp [σ, emb]
          rw [hEqσ]
          exact (hS_sep (idxEquiv (j, castOrderEmb (rfl : 1 = 1) J))).2.comp_embedding emb
      · rw [Fintype.sum_sigma, Fin.sum_univ_two]; dsimp only
        have h0 :
            (∑ I : Fin (0 : Fin 2).1 ↪o Fin r, σ j ⟨0, I⟩ (subTuple a I)) =
              - ∑ K : Fin 1 ↪o Fin r, t j K := by
          let e0 : Fin (0 : Fin 2).1 ↪o Fin r :=
            OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ i.elim0
          have hsub0 : Subsingleton (Fin (0 : Fin 2).1 ↪o Fin r) :=
            ⟨fun x y ↦ RelEmbedding.ext fun i ↦ i.elim0⟩
          rw [Fintype.sum_eq_single e0 (fun x hx ↦ absurd (Subsingleton.elim x e0) hx)]
          simp [σ]
        have h1 :
            (∑ I : Fin (1 : Fin 2).1 ↪o Fin r, σ j ⟨1, I⟩ (subTuple a I)) =
              ∑ I : Fin 1 ↪o Fin r, σ₁ (idxEquiv (j, I)) (subTuple a I) := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          dsimp only [σ]; rw [dite_eq_right (by decide)]
          have hI : castOrderEmb (rfl : 1 = 1) I = I := RelEmbedding.ext fun _ ↦ rfl
          have hc : castOrderEmb (rfl : 1 = 1) (subTuple a I) = subTuple a I :=
            RelEmbedding.ext fun _ ↦ rfl
          rw [hI, hc]
        rw [h0, h1]
        have hsub : ∀ I : Fin 1 ↪o Fin r,
            (subTuple a I).trans (finsetSubtypeEmb S) =
              subTuple (a.trans (finsetSubtypeEmb S)) I :=
          fun I ↦ RelEmbedding.ext fun _ ↦ by simp [subTuple_apply]
        have hterm : ∀ I : Fin 1 ↪o Fin r, σ₁ (idxEquiv (j, I)) (subTuple a I) =
            φ j I (subTuple (a.trans (finsetSubtypeEmb S)) I) + t j I := fun I ↦ by
          have := ht j I (subTuple a I); rw [restrictTupleFun_apply, hsub I] at this; linarith
        simp_rw [hterm, Finset.sum_add_distrib]; ring
  | d + 2, _, hdr => by
      classical
      let n := d + 1
      have hn1 : 1 ≤ n := by omega
      let idxEquiv : (Fin m × (Fin (n + 1) ↪o Fin r)) ≃
          Fin (Fintype.card (Fin m × (Fin (n + 1) ↪o Fin r))) := Fintype.equivFin _
      obtain ⟨C₁, hC₁, hSep⟩ := exists_simultaneous_tupleEquiv_isExpSeparated (D := n + 1)
        (by omega) (Fintype.card (Fin m × (Fin (n + 1) ↪o Fin r)))
      obtain ⟨C₂, hC₂, hIH⟩ := exists_expSeparated_decomp_aux r m n hn1 (by omega)
      let e_pow : ℕ := 2 * (n + 1) - 1
      let C : ℕ := (C₁ + 1) * (e_pow * C₂)
      have hC_pos : 1 ≤ C := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hC₂)
      refine ⟨C, hC_pos, fun A _ _ φ ↦ ?_⟩
      rcases Nat.eq_zero_or_pos (Fintype.card A) with hA0 | hApos
      · refine ⟨∅, fun _ _ _ ↦ 0, ?_, fun h ↦ by omega,
          fun _ _ ↦ isExpSeparated_const_zero, fun _ a ↦ ?_⟩
        · rw [hA0]; exact Nat.zero_le _
        · have : A := (a ⟨0, by omega⟩).1
          exact absurd (Fintype.card_pos_iff.mpr ⟨this⟩) (by omega)
      obtain ⟨U, σ_top, hA_U, hU_pos', hU_sep⟩ :=
        hSep A (fun p b ↦ φ (idxEquiv.symm p).1 (idxEquiv.symm p).2 b)
      have hU_pos : 1 ≤ U.card := hU_pos' hApos
      have hρ_ex : ∀ (j : Fin m) (I : Fin (n + 1) ↪o Fin r),
          ∃ ρ : (Fin n ↪o Fin (n + 1)) → (Fin n ↪o U) → ℝ,
            ∀ b : Fin (n + 1) ↪o U, restrictTupleFun (φ j I) U b =
              σ_top (idxEquiv (j, I)) b - ∑ K : Fin n ↪o Fin (n + 1), ρ K (subTuple b K) :=
        fun j I ↦ by
          have hteq := (hU_sep (idxEquiv (j, I))).1
          rw [Equiv.symm_apply_apply] at hteq
          exact (tupleEquiv_iff_exists_orderEmb (by omega : 1 ≤ n + 1)).mp hteq
      choose ρ hρ using hρ_ex
      let P := (Fin (n + 1) ↪o Fin r) × (Fin n ↪o Fin (n + 1))
      let comb : P → Fin n ↪o Fin r := fun p ↦ subTuple p.1 p.2
      let φ_next : Fin m → (Fin n ↪o Fin r) → (Fin n ↪o U) → ℝ := fun j J c ↦
        ∑ p ∈ Finset.univ.filter (fun p : P ↦ comb p = J), -ρ j p.1 p.2 c
      obtain ⟨S₀, σ_lo, hU_S₀, hS₀_pos', hS₀_sep, hS₀_eq⟩ := hIH U φ_next
      rw [Fintype.card_coe U] at hU_S₀
      have hS₀_pos : 1 ≤ S₀.card := hS₀_pos' (by rwa [Fintype.card_coe U])
      obtain ⟨S, iso, hScard, hemb⟩ := map_finset_subtype_iso U S₀
      let σ : Fin m → (I : LeqTuple r (n + 1)) → (Fin I.1.1 ↪o S) → ℝ := fun j I c ↦
        if htop : I.1.1 = n + 1 then
          σ_top (idxEquiv (j, castOrderEmb htop I.2))
            ((castOrderEmb htop c).trans (iso.toOrderEmbedding.trans (finsetSubtypeEmb S₀)))
        else
          σ_lo j ⟨⟨I.1.1, by have := I.1.2; omega⟩, I.2⟩ (c.trans iso.toOrderEmbedding)
      refine ⟨S, σ, ?_, fun _ ↦ hScard ▸ hS₀_pos, fun j ⟨⟨l, hl⟩, J⟩ ↦ ?_, fun j a ↦ ?_⟩
      · have hH1 : 1 ≤ expSepTowerHeight (n + 1) := by rw [expSepTowerHeight_def]; omega
        have hH2 : 2 ≤ n * (n + 1) ^ 2 / 2 + 1 := by
          have : 2 ≤ n * (n + 1) ^ 2 := by nlinarith
          omega
        have hcomp := towerNat_comp_pow_le (C₁ := C₁) hH1 hH2 (by omega : 1 ≤ e_pow)
          (Nat.mul_pos hC₂ (hScard ▸ hS₀_pos))
        have hpow : U.card ^ e_pow ≤ towerNat (n * (n + 1) ^ 2 / 2 + 1) (C₂ * S.card) ^ e_pow :=
          Nat.pow_le_pow_left (by simpa [hScard] using hU_S₀) e_pow
        have hmul : C₁ * U.card ^ e_pow ≤
            C₁ * towerNat (n * (n + 1) ^ 2 / 2 + 1) (C₂ * S.card) ^ e_pow :=
          Nat.mul_le_mul_left C₁ hpow
        have hle := hA_U.trans ((towerNat_mono_right hmul).trans hcomp)
        rwa [telescope_tower_step hn1, show (C₁ + 1) * (e_pow * (C₂ * S.card)) = C * S.card by
          dsimp only [C]; ring] at hle
      · by_cases htop : l = n + 1
        · subst htop
          let emb : (Fin (n + 1) ↪o S) ↪ (Fin (n + 1) ↪o U) :=
            ⟨fun c ↦ (castOrderEmb (rfl : n + 1 = n + 1) c).trans
                (iso.toOrderEmbedding.trans (finsetSubtypeEmb S₀)),
              fun c₁ c₂ hEq ↦ castOrderEmb_inj (rfl : n + 1 = n + 1) (RelEmbedding.ext fun t ↦ by
                have h1 : finsetSubtypeEmb S₀ (iso (castOrderEmb (rfl : n + 1 = n + 1) c₁ t)) =
                    finsetSubtypeEmb S₀ (iso (castOrderEmb (rfl : n + 1 = n + 1) c₂ t)) :=
                  DFunLike.congr_fun hEq t
                exact iso.injective ((finsetSubtypeEmb S₀).injective h1))⟩
          have hEqσ : σ j ⟨⟨n + 1, hl⟩, J⟩ =
              fun c ↦ σ_top (idxEquiv (j, castOrderEmb (rfl : n + 1 = n + 1) J)) (emb c) := by
            ext c; dsimp only [σ]
            rw [dite_eq_left (rfl : n + 1 = n + 1)]
            exact congrArg _ (RelEmbedding.ext fun _ ↦ rfl)
          rw [hEqσ]
          exact (hU_sep (idxEquiv (j, castOrderEmb (rfl : n + 1 = n + 1) J))).2.comp_embedding emb
        · have hlo : l < n + 1 := by omega
          let emb : (Fin l ↪o S) ↪ (Fin l ↪o S₀) :=
            ⟨fun c ↦ c.trans iso.toOrderEmbedding, fun c₁ c₂ hEq ↦
              RelEmbedding.ext fun t ↦ iso.injective (DFunLike.congr_fun hEq t)⟩
          have hEqσ : σ j ⟨⟨l, hl⟩, J⟩ = fun c ↦ σ_lo j ⟨⟨l, hlo⟩, J⟩ (emb c) := by
            ext c; dsimp only [σ, emb]; rw [dite_eq_right htop]; rfl
          rw [hEqσ]; exact (hS₀_sep j ⟨⟨l, hlo⟩, J⟩).comp_embedding emb
      · let aS₀ : Fin r ↪o S₀ := a.trans iso.toOrderEmbedding
        let aU : Fin r ↪o U := aS₀.trans (finsetSubtypeEmb S₀)
        have haU_emb : aU.trans (finsetSubtypeEmb U) = a.trans (finsetSubtypeEmb S) := by
          ext t; exact congrArg (fun g : S ↪o A ↦ g (a t)) hemb
        have hLHS :
            (∑ I : Fin (n + 1) ↪o Fin r, φ j I (subTuple (a.trans (finsetSubtypeEmb S)) I)) =
              (∑ I : Fin (n + 1) ↪o Fin r, σ_top (idxEquiv (j, I)) (subTuple aU I)) +
                ∑ J : Fin n ↪o Fin r, φ_next j J (subTuple aU J) := by
          have hterm : ∀ I : Fin (n + 1) ↪o Fin r,
              φ j I (subTuple (a.trans (finsetSubtypeEmb S)) I) =
                σ_top (idxEquiv (j, I)) (subTuple aU I) +
                  ∑ K : Fin n ↪o Fin (n + 1), -ρ j I K (subTuple aU (subTuple I K)) := by
            intro I
            have h1 : subTuple (a.trans (finsetSubtypeEmb S)) I =
                (subTuple aU I).trans (finsetSubtypeEmb U) := by
              ext t; simp only [subTuple_apply, RelEmbedding.trans_apply, ← haU_emb]
            rw [h1, ← restrictTupleFun_apply (φ j I) U, hρ j I (subTuple aU I)]
            simp_rw [subTuple_subTuple]; rw [Finset.sum_neg_distrib]; ring
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          have hprod : (∑ I : Fin (n + 1) ↪o Fin r, ∑ K : Fin n ↪o Fin (n + 1),
              -ρ j I K (subTuple aU (subTuple I K))) =
            ∑ p : P, -ρ j p.1 p.2 (subTuple aU (comb p)) := by
            dsimp only [comb]
            exact (Fintype.sum_prod_type
              fun p : P ↦ -ρ j p.1 p.2 (subTuple aU (subTuple p.1 p.2))).symm
          rw [hprod]
          rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset P)) comb
            fun p : P ↦ -ρ j p.1 p.2 (subTuple aU (comb p))]
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          dsimp only [φ_next]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
        have hRHS :
            (∑ I : LeqTuple r (n + 1), σ j I (subTuple a I.2)) =
              (∑ I : Fin (n + 1) ↪o Fin r, σ_top (idxEquiv (j, I)) (subTuple aU I)) +
                ∑ I : LeqTuple r n, σ_lo j I (subTuple aS₀ I.2) := by
          rw [Fintype.sum_sigma, Fin.sum_univ_castSucc, add_comm]; dsimp only
          congr 1
          · refine Finset.sum_congr rfl fun I _ ↦ ?_
            dsimp only [σ, Fin.last]; rw [dite_eq_left rfl]
            have hI : castOrderEmb (rfl : n + 1 = n + 1) I = I := RelEmbedding.ext fun _ ↦ rfl
            have hc : (castOrderEmb (rfl : n + 1 = n + 1) (subTuple a I)).trans
                (iso.toOrderEmbedding.trans (finsetSubtypeEmb S₀)) = subTuple aU I := by
              ext t; simp [castOrderEmb, subTuple_apply, aU, aS₀]
            rw [hI, hc]
          · rw [Fintype.sum_sigma]; dsimp only
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
            have hne : (l.castSucc : Fin (n + 2)).1 ≠ n + 1 := by simp; omega
            dsimp only [σ]; rw [dite_eq_right hne]
            congr 1; ext t; simp [aS₀, subTuple_apply]
        have hIH_eq := hS₀_eq j aS₀
        dsimp only [aU] at hLHS hRHS ⊢
        rw [hLHS, hRHS, hIH_eq]

/-- Downward `TupleEquiv` telescoping decomposition (`semialgebraic.tex`, Section 5.3, lines
584–602): for all `1 ≤ D ≤ r` and `m : ℕ`, any family `f : Fin m → (Fin r ↪o A) → ℝ` of
`D`-dependent functions restricts to an exponentially separated bounded-arity decomposition on a
subset `S ⊆ A` with `Fintype.card A ≤ towerNat (D * (D + 1) ^ 2 / 2 + 1) (C * S.card)`. -/
theorem exists_expSeparated_decomp_of_isDDependent {D : ℕ} (hD : 1 ≤ D) {r : ℕ} (hDr : D ≤ r)
    (m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (A : Type*) [Fintype A] [LinearOrder A] (f : Fin m → (Fin r ↪o A) → ℝ),
        (∀ j : Fin m, IsDDependent D (f j)) →
        ∃ (S : Finset A) (σ : Fin m → (I : LeqTuple r D) → (Fin I.1.1 ↪o S) → ℝ),
          Fintype.card A ≤ towerNat (D * (D + 1) ^ 2 / 2 + 1) (C * S.card) ∧
          (1 ≤ Fintype.card A → 1 ≤ S.card) ∧
          (∀ j I, IsExpSeparated (σ j I)) ∧
          ∀ (j : Fin m) (a : Fin r ↪o S),
            f j (a.trans (finsetSubtypeEmb S)) = ∑ I : LeqTuple r D, σ j I (subTuple a I.2) := by
  obtain ⟨C, hC, haux⟩ := exists_expSeparated_decomp_aux r m D hD hDr
  refine ⟨C, hC, fun A _ _ f hf ↦ ?_⟩
  choose φ hφ using fun j ↦ isDDependent_iff.mp (hf j)
  obtain ⟨S, σ, hcard, hpos, hsep, heq⟩ := haux A φ
  exact ⟨S, σ, hcard, hpos, hsep, fun j a ↦ (hφ j (a.trans (finsetSubtypeEmb S))).trans (heq j a)⟩

private lemma exists_isHomogeneous_quasiAlgebraic_const_D (r D m : ℕ) (hconst : D = 0 ∨ r < D) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (W : Type*) [Fintype W] (H : TauCeti.UniformHypergraph r W),
        IsQuasiAlgebraic D m H →
        ∃ T : Finset W,
          IsHomogeneous H T ∧
          Fintype.card W ≤ towerNat (quasiAlgebraicTowerHeight D) (C * T.card) ∧
          (1 ≤ Fintype.card W → 1 ≤ T.card) := by
  classical
  refine ⟨1, le_rfl, fun W _ H hH ↦ ?_⟩
  obtain ⟨A, hFinA, hOrdA, f, Γ, hf, hIso⟩ := isQuasiAlgebraic_iff.mp hH
  let _ : Fintype A := hFinA; let _ : LinearOrder A := hOrdA
  obtain ⟨φIso⟩ := TauCeti.UniformHypergraph.isIso_iff.mp hIso
  have hf_const : ∀ a b : Fin r ↪o A, ∀ j : Fin m, f j a = f j b := fun a b j ↦ by
    obtain ⟨φ, hφ⟩ := isDDependent_iff.mp (hf j)
    rw [hφ a, hφ b]
    rcases hconst with rfl | hrD
    · have hsub0 : Subsingleton (Fin 0 ↪o A) := ⟨fun x y ↦ RelEmbedding.ext fun i ↦ i.elim0⟩
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Subsingleton.elim (subTuple a I) (subTuple b I)]
    · have hempty : IsEmpty (Fin D ↪o Fin r) :=
        ⟨fun I ↦ absurd (Fintype.card_le_of_injective I I.injective) (by simp; omega)⟩
      simp
  have hA_hom : IsHomogeneous (quasiAlgebraicHypergraph A f Γ) Finset.univ := by
    by_cases hne : Nonempty (Fin r ↪o A)
    · let a₀ := hne.some
      let v₀ : Fin m → Bool := fun j ↦ decide (f j a₀ ≤ 0)
      have hv : ∀ a : Fin r ↪o A, (fun j ↦ decide (f j a ≤ 0)) = v₀ := fun a ↦
        funext fun j ↦ by rw [hf_const a a₀ j]
      by_cases hΓ : Γ v₀ = true
      · refine isHomogeneous_iff.mpr (Or.inl (isClique_iff.mpr fun e he _ ↦ ?_))
        exact mem_edges_quasiAlgebraicHypergraph_iff.mpr ⟨he, by rw [hv _, hΓ]⟩
      · refine isHomogeneous_iff.mpr (Or.inr
          (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he _ ↦ ?_))
        obtain ⟨_, hΓe⟩ := mem_edges_quasiAlgebraicHypergraph_iff.mp he
        rw [hv _] at hΓe
        exact hΓ hΓe
    · refine isHomogeneous_iff.mpr (Or.inl (isClique_iff.mpr fun e he _ ↦ ?_))
      exact False.elim (hne ⟨e.orderEmbOfFin he⟩)
  let T : Finset W := (Finset.univ : Finset A).map φIso.symm.toEquiv.toEmbedding
  have hT_card : T.card = Fintype.card W := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_congr φIso.toEquiv]
  refine ⟨T, (Iso.isHomogeneous_map_iff φIso.symm).mpr hA_hom, ?_, fun h ↦ by omega⟩
  rw [hT_card, one_mul]; exact le_towerNat_self _ _

/-- **Theorem 5.5 (quasi-algebraic Ramsey bound)**: for all `r, D, m : ℕ`, there exists a constant
`C ≥ 1` such that every finite `r`-uniform quasi-algebraic hypergraph `H` of complexity `(D, m)` on
`W` contains a homogeneous subset `T : Finset W` with
`Fintype.card W ≤ towerNat (quasiAlgebraicTowerHeight D) (C * T.card)` (and `1 ≤ T.card` whenever
`1 ≤ Fintype.card W`). -/
theorem exists_isHomogeneous_quasiAlgebraic (r D m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (W : Type*) [Fintype W] (H : TauCeti.UniformHypergraph r W),
        IsQuasiAlgebraic D m H →
        ∃ T : Finset W,
          IsHomogeneous H T ∧
          Fintype.card W ≤ towerNat (quasiAlgebraicTowerHeight D) (C * T.card) ∧
          (1 ≤ Fintype.card W → 1 ≤ T.card) := by
  classical
  by_cases hD0 : D = 0
  · exact exists_isHomogeneous_quasiAlgebraic_const_D r D m (Or.inl hD0)
  by_cases hrD : r < D
  · exact exists_isHomogeneous_quasiAlgebraic_const_D r D m (Or.inr hrD)
  have hD : 1 ≤ D := by omega
  have hDr : D ≤ r := by omega
  obtain ⟨C₁, hC₁, hTel⟩ := exists_expSeparated_decomp_of_isDDependent hD hDr m
  obtain ⟨C₂, hC₂, hDom⟩ := exists_isHomogeneous_of_expSeparated_decomp hD r m
  let C : ℕ := (C₁ + 1) * C₂
  have hC_pos : 1 ≤ C := Nat.mul_pos (by omega) hC₂
  refine ⟨C, hC_pos, fun W _ H hH ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW0 | hWpos
  · exact ⟨∅, isHomogeneous_of_card_le_one H (by omega) (by simp), by rw [hW0]; exact Nat.zero_le _,
      fun h ↦ by omega⟩
  obtain ⟨A, hFinA, hOrdA, f, Γ, hf, hIso⟩ := isQuasiAlgebraic_iff.mp hH
  let _ : Fintype A := hFinA; let _ : LinearOrder A := hOrdA
  obtain ⟨φIso⟩ := TauCeti.UniformHypergraph.isIso_iff.mp hIso
  have hcardWA : Fintype.card W = Fintype.card A := Fintype.card_congr φIso.toEquiv
  have hApos : 1 ≤ Fintype.card A := by omega
  obtain ⟨S, σ, hA_S, hS_pos', hσ_sep, hf_eq⟩ := hTel A f hf
  have hS_pos : 1 ≤ S.card := hS_pos' hApos
  let fS : Fin m → (Fin r ↪o S) → ℝ := fun j a ↦ f j (a.trans (finsetSubtypeEmb S))
  obtain ⟨T₀, hT₀_hom, hS_T₀, hT₀_pos'⟩ := hDom S fS Γ σ hf_eq hσ_sep
  have hT₀_pos : 1 ≤ T₀.card := hT₀_pos' (by rwa [Fintype.card_coe S])
  let TA : Finset A := T₀.map (finsetSubtypeEmb S).toEmbedding
  have hTA_hom : IsHomogeneous (quasiAlgebraicHypergraph A f Γ) TA :=
    isHomogeneous_quasiAlgebraic_map_subtype f Γ S T₀ hT₀_hom
  let T : Finset W := TA.map φIso.symm.toEquiv.toEmbedding
  have hT_card : T.card = T₀.card := by simp [T, TA]
  refine ⟨T, (Iso.isHomogeneous_map_iff φIso.symm).mpr hTA_hom, ?_, fun _ ↦ by omega⟩
  rw [Fintype.card_coe S] at hS_T₀
  have hcomp := towerNat_comp_pow_le (H₁ := D * (D + 1) ^ 2 / 2 + 1) (H₂ := 2 * D)
    (C₁ := C₁) (e := 1) (x := C₂ * T₀.card) (by omega) (by omega) le_rfl
    (Nat.mul_pos hC₂ hT₀_pos)
  have hmul : C₁ * S.card ≤ C₁ * towerNat (2 * D) (C₂ * T₀.card) ^ 1 := by
    simpa only [pow_one] using Nat.mul_le_mul_left C₁ hS_T₀
  have hheight_eq : (D * (D + 1) ^ 2 / 2 + 1) + 2 * D - 1 = (D * (D + 1) ^ 2 + 4 * D) / 2 := by
    have hadd : D * (D + 1) ^ 2 / 2 + 2 * D = (D * (D + 1) ^ 2 + 4 * D) / 2 := by
      rw [show D * (D + 1) ^ 2 + 4 * D = D * (D + 1) ^ 2 + 2 * (2 * D) by ring,
        Nat.add_mul_div_left _ _ (by omega)]
    omega
  have hheight_le : (D * (D + 1) ^ 2 + 4 * D) / 2 ≤ quasiAlgebraicTowerHeight D := by
    refine Nat.div_le_div_right ?_
    have hle : 4 * D ≤ 4 * D ^ 2 := by nlinarith
    have hid : (D * (D + 1) ^ 2 + 4 * D) + 4 * D ^ 2 =
        D * (D ^ 2 + 6 * D + 1) + 4 * D := by ring
    omega
  have hA_le : Fintype.card A ≤ towerNat (quasiAlgebraicTowerHeight D) (C * T₀.card) := by
    have hstep := hA_S.trans ((towerNat_mono_right hmul).trans hcomp)
    rw [hheight_eq, one_mul, ← mul_assoc] at hstep
    exact hstep.trans (towerNat_mono_left hheight_le _)
  rwa [hcardWA, hT_card]

/-- Exact-size formulation of Theorem 5.5: if
`towerNat (quasiAlgebraicTowerHeight D) (C * n) ≤ Fintype.card W`, then any `r`-uniform
quasi-algebraic hypergraph of complexity `(D, m)` on `W` contains a homogeneous set of size `n`. -/
theorem exists_isHomogeneous_card_eq_quasiAlgebraic (r D m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (W : Type*) [Fintype W] (H : TauCeti.UniformHypergraph r W) (n : ℕ),
        IsQuasiAlgebraic D m H →
        towerNat (quasiAlgebraicTowerHeight D) (C * n) ≤ Fintype.card W →
        ∃ T : Finset W, IsHomogeneous H T ∧ T.card = n := by
  obtain ⟨C, hC, hThm⟩ := exists_isHomogeneous_quasiAlgebraic r D m
  refine ⟨C, hC, fun W _ H n hH hW ↦ ?_⟩
  rcases eq_or_ne D 0 with rfl | hD0
  · simp only [quasiAlgebraicTowerHeight_zero, towerNat_zero] at hW
    obtain ⟨T₀, hT₀, hcard, _⟩ := hThm W H hH
    simp only [quasiAlgebraicTowerHeight_zero, towerNat_zero] at hcard
    have hnT : n ≤ T₀.card := by nlinarith
    obtain ⟨T, hTT₀, hTc⟩ := Finset.exists_subset_card_eq hnT
    exact ⟨T, hT₀.subset hTT₀, hTc⟩
  · have hK : 1 ≤ quasiAlgebraicTowerHeight D := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hD0)
      have hpos : 2 ≤ (d + 1) * ((d + 1) ^ 2 + 6 * (d + 1) + 1) := by nlinarith
      exact Nat.div_pos hpos (by omega)
    exact exists_isHomogeneous_card_eq_of_towerNat hK hC
      (fun H' hEq ↦ let ⟨T, hT, hcard, _⟩ := hThm W H' (hEq ▸ hH); ⟨T, hT, hcard⟩) hW

end QuasiAlgebraicTheorem

/-! ### Main Theorem and intended-domain benchmarks -/

section MainTheoremAndExamples

private lemma isHomogeneous_semialgebraic_deg_zero {r m d : ℕ} {W : Type*} [Fintype W]
    (H : TauCeti.UniformHypergraph r W) (hH : IsSemialgebraicOfComplexity d 0 m H) :
    IsHomogeneous H Finset.univ := by
  obtain ⟨V, hFinV, hOrdV, f, Γ, hf, hIso⟩ := isSemialgebraicOfComplexity_iff.mp hH
  let _ : Fintype V := hFinV; let _ : LinearOrder V := hOrdV
  obtain ⟨φIso⟩ := TauCeti.UniformHypergraph.isIso_iff.mp hIso
  let embV : V ↪ EuclideanSpace ℝ (Fin d) := ⟨Subtype.val, Subtype.val_injective⟩
  have hV_hom : IsHomogeneous (semialgebraicHypergraph V embV f Γ) Finset.univ := by
    have hf_const : ∀ j : Fin m, ∃ c : ℝ, f j = MvPolynomial.C c := fun j ↦
      ⟨(f j).coeff 0,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hf j))⟩
    let v₀ : Fin m → Bool := fun j ↦ decide ((hf_const j).choose ≤ 0)
    have hv : ∀ a : Fin r → EuclideanSpace ℝ (Fin d),
        (fun j ↦ decide (evalTuplePoly (f j) a ≤ 0)) = v₀ := fun a ↦
      funext fun j ↦ by rw [(hf_const j).choose_spec, evalTuplePoly_C]
    by_cases hΓ : Γ v₀ = true
    · refine isHomogeneous_iff.mpr (Or.inl (isClique_iff.mpr fun e he _ ↦ ?_))
      exact mem_edges_semialgebraicHypergraph_iff.mpr ⟨he, by rw [hv _, hΓ]⟩
    · refine isHomogeneous_iff.mpr (Or.inr
        (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he _ ↦ ?_))
      obtain ⟨_, hΓe⟩ := mem_edges_semialgebraicHypergraph_iff.mp he
      rw [hv _] at hΓe
      exact hΓ hΓe
  have hmap : (Finset.univ : Finset V).map φIso.symm.toEquiv.toEmbedding = Finset.univ := by
    ext w; simp
  exact hmap ▸ (Iso.isHomogeneous_map_iff φIso.symm).mpr hV_hom

/-- **Main Theorem (constant-factor tower bound)**: for all `r, D, m : ℕ`, there exists `C ≥ 1`
such that every finite `r`-uniform semialgebraic hypergraph `H` of description complexity
`(d, D, m)` on `W` (uniformly over ambient dimension `d`) contains a homogeneous subset
`T : Finset W` with `Fintype.card W ≤ towerNat (3 * D ^ 3) (C * T.card)` (and `1 ≤ T.card`
whenever `1 ≤ Fintype.card W`). -/
theorem exists_isHomogeneous_semialgebraic (r D m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (d : ℕ) (W : Type*) [Fintype W] (H : TauCeti.UniformHypergraph r W),
        IsSemialgebraicOfComplexity d D m H →
        ∃ T : Finset W,
          IsHomogeneous H T ∧
          Fintype.card W ≤ towerNat (3 * D ^ 3) (C * T.card) ∧
          (1 ≤ Fintype.card W → 1 ≤ T.card) := by
  rcases eq_or_ne D 0 with rfl | hD0
  · refine ⟨1, le_rfl, fun d W _ H hH ↦ ⟨Finset.univ,
      isHomogeneous_semialgebraic_deg_zero H hH, ?_, fun h ↦ by simpa using h⟩⟩
    rw [show 3 * 0 ^ 3 = 0 by decide, towerNat_zero, one_mul, Finset.card_univ]
  rcases eq_or_ne D 1 with rfl | hD1
  · obtain ⟨C₀, _, hSemi1⟩ := exists_isHomogeneous_semialgebraic_one r m
    obtain ⟨n₀, hn₀⟩ := exists_pow_le_two_pow 1 C₀
    let C : ℕ := max (n₀ ^ C₀) 1
    refine ⟨C, le_max_right _ _, fun d W _ H hH ↦ ?_⟩
    obtain ⟨T, hT, hW, hpos⟩ := hSemi1 d W H hH
    refine ⟨T, hT, ?_, hpos⟩
    rcases Nat.eq_zero_or_pos (Fintype.card W) with hW0 | hWpos
    · rw [hW0]; exact Nat.zero_le _
    · have hTpos : 1 ≤ T.card := hpos hWpos
      have hpow : T.card ^ C₀ ≤ 2 ^ (C * T.card) := by
        by_cases htn : n₀ ≤ T.card
        · have h1 := by simpa using hn₀ T.card htn
          exact h1.trans (Nat.pow_le_pow_right (by omega)
            (Nat.le_mul_of_pos_left T.card (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))))
        · push Not at htn
          have h1 : T.card ^ C₀ ≤ n₀ ^ C₀ := Nat.pow_le_pow_left htn.le C₀
          have h2 : n₀ ^ C₀ ≤ C * T.card :=
            (le_max_left _ _).trans (Nat.le_mul_of_pos_right C hTpos)
          exact (h1.trans h2).trans (C * T.card).lt_two_pow_self.le
      rw [show 3 * 1 ^ 3 = 3 by decide,
        show towerNat 3 (C * T.card) = 2 ^ (2 ^ (C * T.card)) by
          rw [towerNat_succ_of_pos (by omega), towerNat_two]]
      exact hW.trans (Nat.pow_le_pow_right (by omega) hpow)
  have hD2 : 2 ≤ D := by omega
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨1, le_rfl, fun _ W _ H _ ↦ isHomogeneous_uniform_zero_tower H⟩
  rcases eq_or_ne r 1 with rfl | hr1
  · exact ⟨2, by omega, fun _ W _ H _ ↦ isHomogeneous_uniform_one_tower H⟩
  let D' := min D r
  have hD'2 : 2 ≤ D' := le_min hD2 (by omega)
  have hD'D : D' ≤ D := min_le_left D r
  obtain ⟨C, hC, hQA⟩ := exists_isHomogeneous_quasiAlgebraic r D' m
  refine ⟨C, hC, fun d W _ H hH ↦ ?_⟩
  obtain ⟨T, hT, hW, hpos⟩ := hQA W H hH.isQuasiAlgebraic_min
  have hheight : quasiAlgebraicTowerHeight D' ≤ 3 * D ^ 3 :=
    (quasiAlgebraicTowerHeight_mono hD'D).trans
      ((Nat.le_succ _).trans (quasiAlgebraicTowerHeight_lt_three_mul_cube hD2))
  exact ⟨T, hT, hW.trans (towerNat_mono_left hheight _), hpos⟩

/-- Exact-size constant-factor formulation of Theorem 1.1: if
`towerNat (3 * D ^ 3) (C * n) ≤ Fintype.card W`, then `H` contains a homogeneous subset of
cardinality `n`. -/
theorem exists_isHomogeneous_card_eq_semialgebraic (r D m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (d : ℕ) (W : Type*) [Fintype W] (H : TauCeti.UniformHypergraph r W) (n : ℕ),
        IsSemialgebraicOfComplexity d D m H →
        towerNat (3 * D ^ 3) (C * n) ≤ Fintype.card W →
        ∃ T : Finset W, IsHomogeneous H T ∧ T.card = n := by
  obtain ⟨C, hC, hThm⟩ := exists_isHomogeneous_semialgebraic r D m
  refine ⟨C, hC, fun d W _ H n hH hW ↦ ?_⟩
  rcases eq_or_ne D 0 with rfl | hD0
  · simp only [show 3 * 0 ^ 3 = 0 by decide, towerNat_zero] at hW
    obtain ⟨T₀, hT₀, hcard, _⟩ := hThm d W H hH
    simp only [show 3 * 0 ^ 3 = 0 by decide, towerNat_zero] at hcard
    have hnT : n ≤ T₀.card := by nlinarith
    obtain ⟨T, hTT₀, hTc⟩ := Finset.exists_subset_card_eq hnT
    exact ⟨T, hT₀.subset hTT₀, hTc⟩
  · have hK : 1 ≤ 3 * D ^ 3 :=
      Nat.mul_pos (by omega) (Nat.pow_pos (n := 3) (Nat.pos_of_ne_zero hD0))
    exact exists_isHomogeneous_card_eq_of_towerNat hK hC
      (fun H' hEq ↦ let ⟨T, hT, hcard, _⟩ := hThm d W H' (hEq ▸ hH); ⟨T, hT, hcard⟩) hW

/-- **Main Theorem (`\label{thm:main}`, literal `N ≫ d, D, m, r` form)**: for all `r, D, m : ℕ`,
there exists a threshold `N₀` (uniform over ambient dimension `d`) such that every `r`-uniform
semialgebraic hypergraph `H` of description complexity `(d, D, m)` on `W` with
`N₀ ≤ Fintype.card W` contains a homogeneous subset `T : Finset W` satisfying
`Fintype.card W ≤ towerNat (3 * D ^ 3) T.card` and `1 ≤ T.card`. -/
theorem exists_isHomogeneous_semialgebraic_large (r D m : ℕ) :
    ∃ N₀ : ℕ,
      ∀ (d : ℕ) (W : Type*) [Fintype W] (H : TauCeti.UniformHypergraph r W),
        IsSemialgebraicOfComplexity d D m H →
        N₀ ≤ Fintype.card W →
        ∃ T : Finset W,
          IsHomogeneous H T ∧
          Fintype.card W ≤ towerNat (3 * D ^ 3) T.card ∧
          1 ≤ T.card := by
  rcases eq_or_ne D 0 with rfl | hD0
  · refine ⟨1, fun d W _ H hH hW ↦ ⟨Finset.univ,
      isHomogeneous_semialgebraic_deg_zero H hH, ?_, by simpa using hW⟩⟩
    rw [show 3 * 0 ^ 3 = 0 by decide, towerNat_zero, Finset.card_univ]
  rcases eq_or_ne D 1 with rfl | hD1
  · obtain ⟨C, _, hSemi1⟩ := exists_isHomogeneous_semialgebraic_one r m
    obtain ⟨n₀, hn₀⟩ := exists_pow_le_two_pow 1 C
    let N₀ : ℕ := towerNat 3 n₀ + 1
    refine ⟨N₀, fun d W _ H hH hW ↦ ?_⟩
    obtain ⟨T, hT, hcard, hpos⟩ := hSemi1 d W H hH
    have hTpos : 1 ≤ T.card := hpos (by omega)
    have hTn₀ : n₀ ≤ T.card := by
      by_contra! hlt
      have h1 : T.card ^ C ≤ n₀ ^ C := Nat.pow_le_pow_left hlt.le C
      have h2 : n₀ ^ C ≤ 2 ^ n₀ := by simpa using hn₀ n₀ le_rfl
      have h3 : Fintype.card W ≤ towerNat 3 n₀ := by
        rw [show towerNat 3 n₀ = 2 ^ (2 ^ n₀) by
          rw [towerNat_succ_of_pos (by omega), towerNat_two]]
        exact hcard.trans (Nat.pow_le_pow_right (by omega) (h1.trans h2))
      omega
    have hpow : T.card ^ C ≤ 2 ^ T.card := by simpa using hn₀ T.card hTn₀
    refine ⟨T, hT, ?_, hTpos⟩
    rw [show 3 * 1 ^ 3 = 3 by decide,
      show towerNat 3 T.card = 2 ^ (2 ^ T.card) by
        rw [towerNat_succ_of_pos (by omega), towerNat_two]]
    exact hcard.trans (Nat.pow_le_pow_right (by omega) hpow)
  have hD2 : 2 ≤ D := by omega
  rcases eq_or_ne r 0 with rfl | hr0
  · refine ⟨1, fun _ W _ H _ hW ↦ ?_⟩
    obtain ⟨T, hT, hcard, hpos⟩ := isHomogeneous_uniform_zero_tower (K := 3 * D ^ 3) H
    exact ⟨T, hT, by simpa using hcard, hpos (by omega)⟩
  rcases eq_or_ne r 1 with rfl | hr1
  · obtain ⟨n₀, hn₀⟩ := exists_mul_le_two_pow 2
    let N₀ : ℕ := towerNat (3 * D ^ 3) n₀ + 1
    refine ⟨N₀, fun _ W _ H _ hW ↦ ?_⟩
    obtain ⟨T, hT, hcard, hpos⟩ := isHomogeneous_uniform_one_linear H
    have hTpos : 1 ≤ T.card := hpos (by omega)
    have h2_le : 2 ≤ 3 * D ^ 3 := by
      have : 8 ≤ D ^ 3 := Nat.pow_le_pow_left hD2 3
      omega
    have hTn₀ : n₀ ≤ T.card := by
      by_contra! hlt
      have h1 : Fintype.card W ≤ 2 ^ n₀ :=
        hcard.trans ((Nat.mul_le_mul_left 2 hlt.le).trans (hn₀ n₀ le_rfl))
      have h2 : 2 ^ n₀ ≤ towerNat (3 * D ^ 3) n₀ := by
        rw [← towerNat_two]; exact towerNat_mono_left h2_le _
      omega
    have hpow : Fintype.card W ≤ towerNat (3 * D ^ 3) T.card := by
      have h1 : Fintype.card W ≤ 2 ^ T.card := hcard.trans (hn₀ T.card hTn₀)
      rw [← towerNat_two] at h1
      exact h1.trans (towerNat_mono_left h2_le _)
    exact ⟨T, hT, hpow, hTpos⟩
  let D' := min D r
  have hD'D : D' ≤ D := min_le_left D r
  obtain ⟨C, _, hQA⟩ := exists_isHomogeneous_quasiAlgebraic r D' m
  obtain ⟨n₀, hn₀⟩ := exists_mul_le_two_pow C
  let K : ℕ := quasiAlgebraicTowerHeight D
  have hK17 : 17 ≤ K := by
    rw [← quasiAlgebraicTowerHeight_two]; exact quasiAlgebraicTowerHeight_mono hD2
  have hK_le : K + 1 ≤ 3 * D ^ 3 := quasiAlgebraicTowerHeight_lt_three_mul_cube hD2
  let N₀ : ℕ := towerNat (3 * D ^ 3) n₀ + 1
  refine ⟨N₀, fun d W _ H hH hW ↦ ?_⟩
  obtain ⟨T, hT, hcard, hpos⟩ := hQA W H hH.isQuasiAlgebraic_min
  have hTpos : 1 ≤ T.card := hpos (by omega)
  have hcardK : Fintype.card W ≤ towerNat K (C * T.card) :=
    hcard.trans (towerNat_mono_left (quasiAlgebraicTowerHeight_mono hD'D) _)
  have hTn₀ : n₀ ≤ T.card := by
    by_contra! hlt
    have h1 : C * T.card ≤ 2 ^ n₀ :=
      (Nat.mul_le_mul_left C hlt.le).trans (hn₀ n₀ le_rfl)
    have h2 : towerNat K (C * T.card) ≤ towerNat K (2 ^ n₀) := towerNat_mono_right h1
    have h3 : towerNat K (2 ^ n₀) = towerNat (K + 1) n₀ := by
      rw [← towerNat_two, towerNat_towerNat (by omega) (by omega),
        show K + 2 - 1 = K + 1 by omega]
    have h4 : towerNat (K + 1) n₀ ≤ towerNat (3 * D ^ 3) n₀ :=
      towerNat_mono_left hK_le _
    omega
  have hpow : Fintype.card W ≤ towerNat (3 * D ^ 3) T.card := by
    have h1 : towerNat K (C * T.card) ≤ towerNat K (2 ^ T.card) :=
      towerNat_mono_right (hn₀ T.card hTn₀)
    have h2 : towerNat K (2 ^ T.card) = towerNat (K + 1) T.card := by
      rw [← towerNat_two, towerNat_towerNat (by omega) (by omega),
        show K + 2 - 1 = K + 1 by omega]
    exact hcardK.trans (h1.trans (h2.le.trans (towerNat_mono_left hK_le _)))
  exact ⟨T, hT, hpow, hTpos⟩

/-- Exact-size literal formulation of Theorem 1.1: for all `r, D, m : ℕ`, there exists `n₀ : ℕ`
such that whenever `n₀ ≤ n` and `towerNat (3 * D ^ 3) n ≤ Fintype.card W`, every `r`-uniform
semialgebraic hypergraph of complexity `(d, D, m)` on `W` contains a homogeneous subset of
cardinality `n`. -/
theorem exists_isHomogeneous_card_eq_semialgebraic_large (r D m : ℕ) :
    ∃ n₀ : ℕ,
      ∀ (d : ℕ) (W : Type*) [Fintype W] (H : TauCeti.UniformHypergraph r W) (n : ℕ),
        IsSemialgebraicOfComplexity d D m H →
        n₀ ≤ n →
        towerNat (3 * D ^ 3) n ≤ Fintype.card W →
        ∃ T : Finset W, IsHomogeneous H T ∧ T.card = n := by
  obtain ⟨N₀, hSemi⟩ := exists_isHomogeneous_semialgebraic_large r D m
  refine ⟨N₀, fun d W _ H n hH hn hW ↦ ?_⟩
  have hNW : N₀ ≤ Fintype.card W :=
    hn.trans ((le_towerNat_self (3 * D ^ 3) n).trans hW)
  obtain ⟨T₀, hT₀, hcard, _⟩ := hSemi d W H hH hNW
  have hnT : n ≤ T₀.card := by
    by_contra! hlt
    have hltW := towerNat_strictMono_right (k := 3 * D ^ 3) hlt
    omega
  obtain ⟨T, hTT₀, hTc⟩ := Finset.exists_subset_card_eq hnT
  exact ⟨T, hT₀.subset hTT₀, hTc⟩

/-- Intended-domain Theorem 4.3 instantiation on the `3`-uniform planar cup hypergraph
`cupHypergraph`: there exists a uniform constant `C ≥ 1` such that for any finite linearly ordered
point set `V` embedded in `EuclideanSpace ℝ (Fin 2)`, `cupHypergraph V pts` contains a homogeneous
subset `T` with `Fintype.card V ≤ towerNat 12 (C * T.card)`. -/
theorem exists_isHomogeneous_cupHypergraph :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (V : Type*) [Fintype V] [LinearOrder V] (pts : V ↪ EuclideanSpace ℝ (Fin 2)),
        ∃ T : Finset V,
          IsHomogeneous (cupHypergraph V pts) T ∧
          Fintype.card V ≤ towerNat 12 (C * T.card) ∧
          (1 ≤ Fintype.card V → 1 ≤ T.card) := by
  obtain ⟨C, hC, hThm⟩ := exists_isHomogeneous_semialgebraic_two_one 3
  exact ⟨C, hC, fun V _ _ pts ↦
    hThm 2 V (cupHypergraph V pts) (isSemialgebraicOfComplexity_cupHypergraph V pts)⟩

/-- Intended-domain Theorem 1.1 instantiation on `cupHypergraph`: for sufficiently large `V`
embedded in `EuclideanSpace ℝ (Fin 2)`, `cupHypergraph V pts` contains a homogeneous subset `T`
satisfying `Fintype.card V ≤ towerNat 24 T.card` and `1 ≤ T.card`. -/
theorem exists_isHomogeneous_cupHypergraph_large :
    ∃ N₀ : ℕ,
      ∀ (V : Type*) [Fintype V] [LinearOrder V] (pts : V ↪ EuclideanSpace ℝ (Fin 2)),
        N₀ ≤ Fintype.card V →
        ∃ T : Finset V,
          IsHomogeneous (cupHypergraph V pts) T ∧
          Fintype.card V ≤ towerNat 24 T.card ∧
          1 ≤ T.card := by
  obtain ⟨N₀, hThm⟩ := exists_isHomogeneous_semialgebraic_large 3 2 1
  exact ⟨N₀, fun V _ _ pts hV ↦ by
    simpa only [show 3 * 2 ^ 3 = 24 by decide] using
      hThm 2 V (cupHypergraph V pts) (isSemialgebraicOfComplexity_cupHypergraph V pts) hV⟩

/-- Intended-domain Theorem 1.1 instantiation on the monotone-sequence graph `monotoneSeqGraph`:
for sufficiently large `N` and any `seq : Fin N → ℝ`, `monotoneSeqGraph seq` contains a homogeneous
subset `T : Finset (Fin N)` with `N ≤ towerNat 3 T.card` and `1 ≤ T.card`. -/
theorem exists_isHomogeneous_monotoneSeqGraph_large :
    ∃ N₀ : ℕ,
      ∀ (N : ℕ) (seq : Fin N → ℝ),
        N₀ ≤ N →
        ∃ T : Finset (Fin N),
          IsHomogeneous (monotoneSeqGraph seq) T ∧
          N ≤ towerNat 3 T.card ∧
          1 ≤ T.card := by
  obtain ⟨N₀, hThm⟩ := exists_isHomogeneous_semialgebraic_large 2 1 1
  exact ⟨N₀, fun N seq hN ↦ by
    simpa only [Fintype.card_fin, show 3 * 1 ^ 3 = 3 by decide] using
      hThm 1 (Fin N) (monotoneSeqGraph seq)
        (isSemialgebraicOfComplexity_monotoneSeqGraph seq)
        (by simpa only [Fintype.card_fin] using hN)⟩

private noncomputable def pt2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 y

private lemma pt2D_zero (x y : ℝ) : pt2D x y 0 = x := by simp [pt2D]

private lemma pt2D_one (x y : ℝ) : pt2D x y 1 = y := by simp [pt2D]

/-- Non-vacuity benchmark on `cupHypergraph`: on `Fin 4`, there exists an embedding
`pts : Fin 4 ↪ EuclideanSpace ℝ (Fin 2)` for which `Finset.univ` is not homogeneous. -/
theorem exists_cupHypergraph_not_isHomogeneous_fin4 :
    ∃ pts : Fin 4 ↪ EuclideanSpace ℝ (Fin 2),
      ¬ IsHomogeneous (cupHypergraph (Fin 4) pts) Finset.univ := by
  let yCoord : Fin 4 → ℝ := fun i ↦ if i = 1 then 1 else if i = 3 then 3 else 0
  let pts : Fin 4 ↪ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun i ↦ pt2D (i : ℝ) (yCoord i)
      inj' := fun i j hij ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
        rw [pt2D_zero, pt2D_zero] at h0
        exact Fin.ext (Nat.cast_injective h0) }
  have hmem : ∀ a : Fin 3 ↪o Fin 4,
      (Finset.univ.map a.toEmbedding) ∈ (cupHypergraph (Fin 4) pts).edges ↔
        0 < planarOrient2D (pts (a 0)) (pts (a 1)) (pts (a 2)) := fun a ↦ by
    rw [mem_edges_cupHypergraph_iff]
    have hcard : (Finset.univ.map a.toEmbedding).card = 3 := by simp
    have huniq : ∀ h, (Finset.univ.map a.toEmbedding).orderEmbOfFin h = a := fun h ↦
      (Finset.orderEmbOfFin_unique' h fun x ↦ by simp).symm
    exact ⟨fun ⟨he, hpos⟩ ↦ by rwa [huniq he] at hpos,
      fun hpos ↦ ⟨hcard, by rwa [huniq hcard]⟩⟩
  have hpts : ∀ i : Fin 4, pts i = pt2D (i : ℝ) (yCoord i) := fun _ ↦ rfl
  have hy0 : yCoord 0 = 0 := (ite_eq_right (by decide)).trans (ite_eq_right (by decide))
  have hy1 : yCoord 1 = 1 := ite_eq_left rfl
  have hy2 : yCoord 2 = 0 := (ite_eq_right (by decide)).trans (ite_eq_right (by decide))
  have hy3 : yCoord 3 = 3 := (ite_eq_right (by decide)).trans (ite_eq_left rfl)
  let aNeg : Fin 3 ↪o Fin 4 := Fin.castLEOrderEmb (by omega)
  let eNeg : Finset (Fin 4) := Finset.univ.map aNeg.toEmbedding
  have heNeg_not : eNeg ∉ (cupHypergraph (Fin 4) pts).edges := by
    rw [hmem aNeg]
    have h0 : aNeg 0 = 0 := rfl
    have h1 : aNeg 1 = 1 := rfl
    have h2 : aNeg 2 = 2 := rfl
    simp only [h0, h1, h2, hpts, planarOrient2D_def, pt2D_zero, pt2D_one, hy0, hy1, hy2]
    norm_num
  let aPos : Fin 3 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![0, 2, 3] (by decide)
  let ePos : Finset (Fin 4) := Finset.univ.map aPos.toEmbedding
  have hePos_mem : ePos ∈ (cupHypergraph (Fin 4) pts).edges := by
    rw [hmem aPos]
    have h0 : aPos 0 = 0 := rfl
    have h1 : aPos 1 = 2 := rfl
    have h2 : aPos 2 = 3 := rfl
    simp only [h0, h1, h2, hpts, planarOrient2D_def, pt2D_zero, pt2D_one, hy0, hy2, hy3]
    norm_num
  refine ⟨pts, fun hhom ↦ ?_⟩
  rcases isHomogeneous_iff.mp hhom with hcl | hind
  · exact heNeg_not (isClique_iff.mp hcl (by simp [eNeg]) (Finset.subset_univ _))
  · exact TauCeti.UniformHypergraph.isStrongIndep_iff.mp hind ePos hePos_mem
      (Finset.subset_univ _)

/-- Non-vacuity benchmark on `monotoneSeqGraph`: for `seq = ![0, 2, (1 : ℝ)]` on `Fin 3`,
`Finset.univ` is neither a clique nor a strong independent set. -/
theorem exists_monotoneSeqGraph_not_isHomogeneous_fin3 :
    ∃ seq : Fin 3 → ℝ, ¬ IsHomogeneous (monotoneSeqGraph seq) Finset.univ := by
  let seq : Fin 3 → ℝ := ![0, 2, (1 : ℝ)]
  refine ⟨seq, fun hhom ↦ ?_⟩
  rcases isHomogeneous_iff.mp hhom with hcl | hind
  · let a12 : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![1, 2] (by decide)
    have hmem := isClique_iff.mp hcl (e := Finset.univ.map a12.toEmbedding) (by simp)
      (Finset.subset_univ _)
    rw [mem_edges_monotoneSeqGraph_iff] at hmem
    obtain ⟨he, hlt⟩ := hmem
    have huniq : (Finset.univ.map a12.toEmbedding).orderEmbOfFin he = a12 :=
      (Finset.orderEmbOfFin_unique' he fun x ↦ by simp).symm
    rw [huniq] at hlt
    have h0 : a12 0 = 1 := rfl
    have h1 : a12 1 = 2 := rfl
    rw [h0, h1] at hlt
    simp only [seq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hlt
    norm_num at hlt
  · let a01 : Fin 2 ↪o Fin 3 := Fin.castLEOrderEmb (by omega)
    have hedge : Finset.univ.map a01.toEmbedding ∈ (monotoneSeqGraph seq).edges := by
      rw [mem_edges_monotoneSeqGraph_iff]
      refine ⟨by simp, ?_⟩
      have huniq : (Finset.univ.map a01.toEmbedding).orderEmbOfFin (by simp) = a01 :=
        (Finset.orderEmbOfFin_unique' (by simp) fun x ↦ by simp).symm
      rw [huniq]
      have h0 : a01 0 = 0 := rfl
      have h1 : a01 1 = 1 := rfl
      rw [h0, h1]
      simp only [seq, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact TauCeti.UniformHypergraph.isStrongIndep_iff.mp hind _ hedge (Finset.subset_univ _)

end MainTheoremAndExamples

end Papers.arxiv_2602_18316
