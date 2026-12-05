module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21069.TransienceCounterexampleComplex

/-!
# Compiling Counterexample to Unguarded Theorem 5.5(a) (`README.md#formalization-notes`)

In `Recurrence_26_05_19.tex` (Section 5.3, Theorem 5.5(a)), the authors state that if a
`d`-dimensional weighted simplicial complex `(Σ, m)` satisfies property `(T')` (`[PR]`), then for
every `(d - 2)`-dimensional simplex `ρ ∈ Σ`, the link graph `b_ρ` has a transient connected
component. Because Section 2.1 permits non-pure simplicial complexes, a maximal `(d - 2)`-simplex
`ρ` with no `(d - 1)`-cofaces (such as an isolated vertex in a `2`-complex) has empty link
`lk(ρ) = ∅` and therefore no transient link component.

Using the non-pure `2`-dimensional coned binary-tree weighted simplicial complex
`(binComplex, binWeight)` (`TransienceCounterexampleComplex.lean`), this module constructs explicit
`ℓ²` `2`-chains `binSubtreeChain u` whose boundaries telescope along the binary subdivision tree:

1. `boundary_orientedBinTri`: each single `2`-simplex `binTri w` satisfies
   `∂(orientedBinTri w) = directedBinEdge w - directedBinEdge (false :: w) -`
   `directedBinEdge (true :: w)`;
2. `binSubtreeChain_l2` & `boundary_binSubtreeChain`: the formal subtree sum
   `binSubtreeChain u = ∑_{v : List Bool} orientedBinTri (v ++ u)` lies in
   `ℓ²(binComplex, binWeight)` (geometric series `∑_k 2^k · 4^{-k} = 2 < ∞`) and satisfies
   `∂(binSubtreeChain u) = directedBinEdge u`;
3. `binComplex_satisfies_TPrime` & `theorem_5_5_a_counterexample`: `(binComplex, binWeight)` has
   dimension `2` and satisfies property `(T')`, yet `ρ = {.iso}` (`dim(ρ) = 0 = 2 - 2`) has
   `lk(ρ) = ∅` and therefore no transient connected component in `linkGraph binComplexWeighted ρ`.

## Main declarations

- `Papers.arxiv_2605_21069.theorem_5_5_a_counterexample`.

## Source correspondence

- Refutes the unguarded statement of Theorem 5.5(a) in `Recurrence_26_05_19.tex`, Section 5.3
  (lines 432–436); see `README.md#formalization-notes` and the repaired theorems
  `transience_T'_implies_transient_link` and `transience_T'_implies_transient_link_of_nonempty_link`
  in `Papers/arxiv_2605_21069/TransienceCriteria.lean`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_21069

open scoped Papers.arxiv_2605_21069 Papers.arxiv_2605_21069.WeightedGraph

/-! ### 1. Oriented `1`-chains and `2`-chains on the binary subdivision tree -/

/-- Weighted unit `1`-chain on `binEdgeSimplex w` oriented from `(binEdge w).1` to
`(binEdge w).2`. -/
def directedBinEdge (w : List Bool) : binComplexWeighted.Simplex → ℂ :=
  (((binWeight (binEdgeSet w))⁻¹ *
      binCoboundary.sign (mkBinVert (binEdge w).1 w (by simp [binTri_def]))
        (binEdgeSimplex w) : ℝ) : ℂ) •
    (Finsupp.single (binEdgeSimplex w) (1 : ℂ) : binComplexWeighted.Simplex → ℂ)

/-- Unit-boundary `2`-chain supported on the single `2`-simplex `binTriSimplex w`. -/
def orientedBinTri (w : List Bool) : binComplexWeighted.Simplex → ℂ :=
  (((binCoboundary.sign (mkBinVert (binEdge w).1 w (by simp [binTri_def])) (binEdgeSimplex w) *
      binCoboundary.sign (binEdgeSimplex w) (binTriSimplex w) *
      (binWeight (binTriSimplex w).1)⁻¹ : ℝ)) : ℂ) •
    (Finsupp.single (binTriSimplex w) (1 : ℂ) : binComplexWeighted.Simplex → ℂ)

private theorem single_simplex_eq_one (x : binComplexWeighted.Simplex) :
    (Finsupp.single x (1 : ℂ) : binComplexWeighted.Simplex → ℂ) x = 1 :=
  Finsupp.single_eq_same

private theorem single_simplex_eq_zero {x y : binComplexWeighted.Simplex} (h : y ≠ x) :
    (Finsupp.single x (1 : ℂ) : binComplexWeighted.Simplex → ℂ) y = 0 :=
  Finsupp.single_eq_of_ne h

private theorem binEdge_mid_ne (w : List Bool) :
    BinTreeVert.mid w ≠ (binEdge w).1 ∧ BinTreeVert.mid w ≠ (binEdge w).2 := by
  have hcard := binTri_card w
  rw [binTri_def] at hcard
  have h1 : (binEdge w).1 ∉ ({(binEdge w).2, BinTreeVert.mid w} : Finset BinTreeVert) := by
    intro hm
    have hle :
        ({(binEdge w).1, (binEdge w).2, BinTreeVert.mid w} : Finset BinTreeVert).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem hm]
      exact Finset.card_le_two
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
  have h2 : (binEdge w).2 ≠ BinTreeVert.mid w := by
    intro heq
    rw [heq] at hcard
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at hcard
    have hle : ({(binEdge w).1, BinTreeVert.mid w} : Finset BinTreeVert).card ≤ 2 :=
      Finset.card_le_two
    omega
  exact ⟨Ne.symm h1.2, h2.symm⟩

private theorem isFace_binEdge_binTri (w : List Bool) :
    IsFace (binEdgeSimplex w).1 (binTriSimplex w).1 := by
  refine ⟨?_, by simp only [binEdgeSimplex_val, binTriSimplex_val, binEdgeSet_card, binTri_card]⟩
  intro z hz
  simp only [binEdgeSimplex_val, binTriSimplex_val, binEdgeSet_def, binTri_def,
    Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  tauto

private theorem isFace_binEdge_left_binTri (w : List Bool) :
    IsFace (binEdgeSimplex (false :: w)).1 (binTriSimplex w).1 := by
  refine ⟨?_, by simp only [binEdgeSimplex_val, binTriSimplex_val, binEdgeSet_card, binTri_card]⟩
  intro z hz
  simp only [binEdgeSimplex_val, binTriSimplex_val, binEdgeSet_def, binEdge_false, binTri_def,
    Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  tauto

private theorem isFace_binEdge_right_binTri (w : List Bool) :
    IsFace (binEdgeSimplex (true :: w)).1 (binTriSimplex w).1 := by
  refine ⟨?_, by simp only [binEdgeSimplex_val, binTriSimplex_val, binEdgeSet_card, binTri_card]⟩
  intro z hz
  simp only [binEdgeSimplex_val, binTriSimplex_val, binEdgeSet_def, binEdge_true, binTri_def,
    Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  tauto

/-- Single-triangle telescoping boundary formula:
`∂(orientedBinTri w) = directedBinEdge w - directedBinEdge (false :: w) -`
`directedBinEdge (true :: w)`. -/
theorem boundary_orientedBinTri (w : List Bool) :
    boundary binComplexWeighted binCoboundary (orientedBinTri w) =
      directedBinEdge w - directedBinEdge (false :: w) - directedBinEdge (true :: w) := by
  ext ρ
  let a := (binEdge w).1
  let b := (binEdge w).2
  let m := BinTreeVert.mid w
  let T := binTriSimplex w
  let e0 := binEdgeSimplex w
  let eL := binEdgeSimplex (false :: w)
  let eR := binEdgeSimplex (true :: w)
  let va := mkBinVert a w (by simp [a, binTri_def])
  let vb := mkBinVert b w (by simp [b, binTri_def])
  let vm := mkBinVert m w (by simp [m, binTri_def])
  have hab : a ≠ b := binEdge_fst_ne_snd w
  have hma : m ≠ a := (binEdge_mid_ne w).1
  have hmb : m ≠ b := (binEdge_mid_ne w).2
  have hT_wt : (binWeight T.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (binWeight_pos T.1).ne'
  have hlhs : boundary binComplexWeighted binCoboundary (orientedBinTri w) ρ =
      ((binWeight ρ.1 : ℂ))⁻¹ *
        (((binCoboundary.sign va e0 * binCoboundary.sign e0 T *
          binCoboundary.sign ρ T : ℝ)) : ℂ) := by
    rw [boundary_def]
    congr 1
    rw [tsum_eq_single T]
    · simp only [orientedBinTri, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, Complex.ofReal_mul, Complex.ofReal_inv]
      split_ifs with hT
      · change (binWeight T.1 : ℂ) * (binCoboundary.sign ρ T : ℂ) *
              ((binCoboundary.sign va e0 : ℂ) * (binCoboundary.sign e0 T : ℂ) *
                ((binWeight T.1 : ℂ))⁻¹ * 1) =
            ((binCoboundary.sign va e0 : ℂ) * (binCoboundary.sign e0 T : ℂ) *
              (binCoboundary.sign ρ T : ℂ))
        calc (binWeight T.1 : ℂ) * (binCoboundary.sign ρ T : ℂ) *
              ((binCoboundary.sign va e0 : ℂ) * (binCoboundary.sign e0 T : ℂ) *
                ((binWeight T.1 : ℂ))⁻¹ * 1)
            = ((binCoboundary.sign va e0 : ℂ) * (binCoboundary.sign e0 T : ℂ) *
                (binCoboundary.sign ρ T : ℂ)) *
              ((binWeight T.1 : ℂ) * ((binWeight T.1 : ℂ))⁻¹) := by ring
          _ = (binCoboundary.sign va e0 : ℂ) * (binCoboundary.sign e0 T : ℂ) *
                (binCoboundary.sign ρ T : ℂ) := by rw [mul_inv_cancel₀ hT_wt, mul_one]
      · exact absurd rfl hT
    · intro τ hτ
      have hs : (Finsupp.single (binTriSimplex w) (1 : ℂ) :
          binComplexWeighted.Simplex → ℂ) τ = 0 := Finsupp.single_eq_of_ne hτ
      simp [orientedBinTri, hs]
  rw [hlhs]
  simp only [Pi.sub_apply]
  by_cases hf : IsFace ρ.1 T.1
  · have hρ_card : ρ.1.card = 2 := by
      have hc := hf.2
      simp only [T, binTriSimplex_val, binTri_card] at hc
      omega
    have hρ_mem : ρ.1 ∈ binComplex.faces :=
      (Set.ext_iff.mp bin_activeSimplices_eq ρ.1).mp ρ.2
    obtain ⟨u, hu_eq⟩ := (card_two_mem_binComplex_iff hρ_card).mp hρ_mem
    have hsub : binEdgeSet u ⊆ binTri w := by rw [← hu_eq]; exact hf.1
    have hρ_eq_u : ρ = binEdgeSimplex u := Subtype.ext hu_eq
    rcases (binEdgeSet_subset_binTri_iff u w).mp hsub with rfl | rfl | rfl
    · have he0L : e0 ≠ eL := fun h ↦ by
        have := congrArg Subtype.val h
        simp only [e0, eL, binEdgeSimplex_val] at this
        have hw := binEdgeSet_injective this
        have hl := congrArg List.length hw
        simp at hl
      have he0R : e0 ≠ eR := fun h ↦ by
        have := congrArg Subtype.val h
        simp only [e0, eR, binEdgeSimplex_val] at this
        have hw := binEdgeSet_injective this
        have hl := congrArg List.length hw
        simp at hl
      have hsq : binCoboundary.sign e0 T * binCoboundary.sign e0 T = 1 := by
        rw [← sq]
        exact binCoboundary.sign_sq_of_isFace (isFace_binEdge_binTri w)
      change ρ = e0 at hρ_eq_u
      rw [hρ_eq_u]
      have h_eq :
          (binCoboundary.sign va e0 * binCoboundary.sign e0 T * binCoboundary.sign e0 T : ℝ) =
            binCoboundary.sign va e0 := by
        rw [mul_assoc, hsq, mul_one]
      rw [h_eq]
      change ((binWeight e0.1 : ℂ))⁻¹ * (binCoboundary.sign va e0 : ℂ) =
        directedBinEdge w e0 - directedBinEdge (false :: w) e0 - directedBinEdge (true :: w) e0
      dsimp only [e0, eL, eR] at he0L he0R ⊢
      simp only [directedBinEdge, Pi.smul_apply, smul_eq_mul,
        single_simplex_eq_one, single_simplex_eq_zero he0L, single_simplex_eq_zero he0R,
        mul_one, mul_zero, Complex.ofReal_mul, Complex.ofReal_inv]
      rw [binEdgeSimplex_val]
      ring
    · have heL0 : eL ≠ e0 := fun h ↦ by
        have := congrArg Subtype.val h
        simp only [e0, eL, binEdgeSimplex_val] at this
        have hw := binEdgeSet_injective this
        have hl := congrArg List.length hw
        simp at hl
      have heLR : eL ≠ eR := fun h ↦ by
        have := congrArg Subtype.val h
        simp only [eL, eR, binEdgeSimplex_val] at this
        have hw := binEdgeSet_injective this
        cases hw
      have hva_val : va.1 = {a} := rfl
      have hdiff_va : T.1 \ va.1 = {b, m} := by
        ext z
        simp only [T, hva_val, binTriSimplex_val, binTri_def, a, b, m,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hne⟩
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
          · exact ⟨Or.inr (Or.inr rfl), hma⟩
      have hcard_va : (T.1 \ va.1).card = 2 := by rw [hdiff_va, Finset.card_pair hmb.symm]
      have he0_act : insert b va.1 ∈ activeSimplices binComplex binComplexWeighted.weight := by
        convert e0.2 using 1
        ext z
        simp only [hva_val, e0, binEdgeSimplex_val, binEdgeSet_def, a, b,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      have heL_act : insert m va.1 ∈ activeSimplices binComplex binComplexWeighted.weight := by
        convert eL.2 using 1
        ext z
        simp only [hva_val, eL, binEdgeSimplex_val, binEdgeSet_def, binEdge_false, a, m,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hd_va := binCoboundary.diamond_sign_mul_add_eq_zero
        (ρ := va) (σ := T) (v := b) (v' := m)
        (by simp [hva_val, T, binTriSimplex_val, binTri_def, a])
        hcard_va
        (by rw [hdiff_va]; simp)
        (by rw [hdiff_va]; simp)
        hmb.symm
        he0_act
        heL_act
      have hins_b : (⟨insert b va.1, he0_act⟩ : binComplexWeighted.Simplex) = e0 := by
        apply Subtype.ext
        ext z
        simp only [hva_val, e0, binEdgeSimplex_val, binEdgeSet_def, a, b,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hins_m : (⟨insert m va.1, heL_act⟩ : binComplexWeighted.Simplex) = eL := by
        apply Subtype.ext
        ext z
        simp only [hva_val, eL, binEdgeSimplex_val, binEdgeSet_def, binEdge_false, a, m,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hins_b, hins_m] at hd_va
      have hsqL : binCoboundary.sign eL T * binCoboundary.sign eL T = 1 := by
        rw [← sq]
        exact binCoboundary.sign_sq_of_isFace (isFace_binEdge_left_binTri w)
      have hsignL :
          binCoboundary.sign va e0 * binCoboundary.sign e0 T * binCoboundary.sign eL T =
            - binCoboundary.sign va eL := by
        have h1 : binCoboundary.sign va e0 * binCoboundary.sign e0 T =
            - (binCoboundary.sign va eL * binCoboundary.sign eL T) := by linarith
        rw [h1]
        calc - (binCoboundary.sign va eL * binCoboundary.sign eL T) * binCoboundary.sign eL T
            = - (binCoboundary.sign va eL *
                (binCoboundary.sign eL T * binCoboundary.sign eL T)) := by ring
          _ = - binCoboundary.sign va eL := by rw [hsqL, mul_one]
      have hva_L : mkBinVert (binEdge (false :: w)).1 (false :: w) (by simp [binTri_def]) = va :=
        Subtype.ext rfl
      change ρ = eL at hρ_eq_u
      rw [hρ_eq_u, hsignL]
      change ((binWeight eL.1 : ℂ))⁻¹ * ((- binCoboundary.sign va eL : ℝ) : ℂ) =
        directedBinEdge w eL - directedBinEdge (false :: w) eL - directedBinEdge (true :: w) eL
      dsimp only [e0, eL, eR] at heL0 heLR ⊢
      simp only [directedBinEdge, hva_L, Pi.smul_apply, smul_eq_mul,
        single_simplex_eq_one, single_simplex_eq_zero heL0, single_simplex_eq_zero heLR,
        mul_one, mul_zero, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv]
      rw [binEdgeSimplex_val]
      ring
    · have heR0 : eR ≠ e0 := fun h ↦ by
        have := congrArg Subtype.val h
        simp only [e0, eR, binEdgeSimplex_val] at this
        have hw := binEdgeSet_injective this
        have hl := congrArg List.length hw
        simp at hl
      have heRL : eR ≠ eL := fun h ↦ by
        have := congrArg Subtype.val h
        simp only [eL, eR, binEdgeSimplex_val] at this
        have hw := binEdgeSet_injective this
        cases hw
      have hvb_val : vb.1 = {b} := rfl
      have hdiff_vb : T.1 \ vb.1 = {a, m} := by
        ext z
        simp only [T, hvb_val, binTriSimplex_val, binTri_def, a, b, m,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hab⟩
          · exact ⟨Or.inr (Or.inr rfl), hmb⟩
      have hcard_vb : (T.1 \ vb.1).card = 2 := by rw [hdiff_vb, Finset.card_pair hma.symm]
      have he0_act' : insert a vb.1 ∈ activeSimplices binComplex binComplexWeighted.weight := by
        convert e0.2 using 1
        ext z
        simp only [hvb_val, e0, binEdgeSimplex_val, binEdgeSet_def, a, b,
          Finset.mem_insert, Finset.mem_singleton]
      have heR_act : insert m vb.1 ∈ activeSimplices binComplex binComplexWeighted.weight := by
        convert eR.2 using 1
        ext z
        simp only [hvb_val, eR, binEdgeSimplex_val, binEdgeSet_def, binEdge_true, b, m,
          Finset.mem_insert, Finset.mem_singleton]
      have hd_vb := binCoboundary.diamond_sign_mul_add_eq_zero
        (ρ := vb) (σ := T) (v := a) (v' := m)
        (by simp [hvb_val, T, binTriSimplex_val, binTri_def, b])
        hcard_vb
        (by rw [hdiff_vb]; simp)
        (by rw [hdiff_vb]; simp)
        hma.symm
        he0_act'
        heR_act
      have hins_a : (⟨insert a vb.1, he0_act'⟩ : binComplexWeighted.Simplex) = e0 := by
        apply Subtype.ext
        ext z
        simp only [hvb_val, e0, binEdgeSimplex_val, binEdgeSet_def, a, b,
          Finset.mem_insert, Finset.mem_singleton]
      have hins_m : (⟨insert m vb.1, heR_act⟩ : binComplexWeighted.Simplex) = eR := by
        apply Subtype.ext
        ext z
        simp only [hvb_val, eR, binEdgeSimplex_val, binEdgeSet_def, binEdge_true, b, m,
          Finset.mem_insert, Finset.mem_singleton]
      rw [hins_a, hins_m] at hd_vb
      have hanti0 : binCoboundary.sign vb e0 = - binCoboundary.sign va e0 :=
        binAlternating_edge_sign_antisymm hab va vb e0 rfl rfl rfl
      have hantiR : binCoboundary.sign vb eR = - binCoboundary.sign vm eR :=
        binAlternating_edge_sign_antisymm hmb vm vb eR rfl rfl rfl
      rw [hanti0, hantiR] at hd_vb
      have hsqR : binCoboundary.sign eR T * binCoboundary.sign eR T = 1 := by
        rw [← sq]
        exact binCoboundary.sign_sq_of_isFace (isFace_binEdge_right_binTri w)
      have hsignR :
          binCoboundary.sign va e0 * binCoboundary.sign e0 T * binCoboundary.sign eR T =
            - binCoboundary.sign vm eR := by
        have h1 : binCoboundary.sign va e0 * binCoboundary.sign e0 T =
            - (binCoboundary.sign vm eR * binCoboundary.sign eR T) := by linarith
        rw [h1]
        calc - (binCoboundary.sign vm eR * binCoboundary.sign eR T) * binCoboundary.sign eR T
            = - (binCoboundary.sign vm eR *
                (binCoboundary.sign eR T * binCoboundary.sign eR T)) := by ring
          _ = - binCoboundary.sign vm eR := by rw [hsqR, mul_one]
      have hvm_R : mkBinVert (binEdge (true :: w)).1 (true :: w) (by simp [binTri_def]) = vm :=
        Subtype.ext rfl
      change ρ = eR at hρ_eq_u
      rw [hρ_eq_u, hsignR]
      change ((binWeight eR.1 : ℂ))⁻¹ * ((- binCoboundary.sign vm eR : ℝ) : ℂ) =
        directedBinEdge w eR - directedBinEdge (false :: w) eR - directedBinEdge (true :: w) eR
      dsimp only [e0, eL, eR] at heR0 heRL ⊢
      simp only [directedBinEdge, hvm_R, Pi.smul_apply, smul_eq_mul,
        single_simplex_eq_one, single_simplex_eq_zero heR0, single_simplex_eq_zero heRL,
        mul_one, mul_zero, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv]
      rw [binEdgeSimplex_val]
      ring
  · have hsign0 : binCoboundary.sign ρ T = 0 := binCoboundary.sign_eq_zero_of_not_isFace hf
    have hne0 : ρ ≠ e0 := fun h ↦ hf (h ▸ isFace_binEdge_binTri w)
    have hneL : ρ ≠ eL := fun h ↦ hf (h ▸ isFace_binEdge_left_binTri w)
    have hneR : ρ ≠ eR := fun h ↦ hf (h ▸ isFace_binEdge_right_binTri w)
    simp [hsign0, directedBinEdge, e0, eL, eR,
      Finsupp.single_eq_of_ne hne0, Finsupp.single_eq_of_ne hneL, Finsupp.single_eq_of_ne hneR]

/-! ### 2. Subtree `ℓ²` `2`-chain and boundary telescoping -/

/-- Formal subtree `2`-chain `∑_{v : List Bool} orientedBinTri (v ++ u)` on `binComplexWeighted`. -/
def binSubtreeChain (u : List Bool) (σ : binComplexWeighted.Simplex) : ℂ :=
  by classical exact
    if h : ∃ v : List Bool, σ = binTriSimplex (v ++ u) then
      orientedBinTri (Classical.choose h ++ u) σ
    else
      0

private theorem binSubtreeChain_apply_tri (u v : List Bool) :
    binSubtreeChain u (binTriSimplex (v ++ u)) =
      orientedBinTri (v ++ u) (binTriSimplex (v ++ u)) := by
  classical
  have hex : ∃ v' : List Bool, binTriSimplex (v ++ u) = binTriSimplex (v' ++ u) := ⟨v, rfl⟩
  unfold binSubtreeChain
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hv_eq : Classical.choose hex = v :=
    List.append_cancel_right (binTriSimplex_injective (Classical.choose_spec hex).symm)
  rw [hv_eq]

private theorem binSubtreeChain_support {u : List Bool} {σ : binComplexWeighted.Simplex}
    (hdim : simplexDim σ.1 ≠ 2) : binSubtreeChain u σ = 0 := by
  classical
  have hnot : ¬ ∃ v : List Bool, σ = binTriSimplex (v ++ u) := by
    rintro ⟨v, rfl⟩
    apply hdim
    rw [simplexDim_def, binTriSimplex_val, binTri_card]; norm_num
  unfold binSubtreeChain
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- Square-summability of `binSubtreeChain u` in `ℓ²(binComplex, binWeight)`. -/
theorem binSubtreeChain_l2 (u : List Bool) :
    Summable (fun τ : binComplexWeighted.Simplex ↦
      binComplexWeighted.weight τ.1 * ‖binSubtreeChain u τ‖ ^ 2) := by
  have hgeom_list : Summable (fun v : List Bool ↦ (1 / 4 : ℝ) ^ v.length) := by
    rw [← (Equiv.sigmaFiberEquiv List.length).summable_iff]
    let e (k : ℕ) : List.Vector Bool k ≃ {v : List Bool // v.length = k} :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun v ↦ ⟨v.1, v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfib_sum (k : ℕ) : Summable (fun p : {v : List Bool // v.length = k} ↦
        ((fun v : List Bool ↦ (1 / 4 : ℝ) ^ v.length) ∘
          ⇑(Equiv.sigmaFiberEquiv List.length)) ⟨k, p⟩) := by
      rw [← (e k).summable_iff]
      exact Summable.of_finite
    have htsum_eq : (fun k : ℕ ↦ ∑' p : {v : List Bool // v.length = k},
        ((fun v : List Bool ↦ (1 / 4 : ℝ) ^ v.length) ∘
          ⇑(Equiv.sigmaFiberEquiv List.length)) ⟨k, p⟩) =
        fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
      ext k
      rw [← (e k).tsum_eq, tsum_fintype]
      have hcongr : (∑ x : List.Vector Bool k, (1 / 4 : ℝ) ^ x.1.length) =
          ∑ _ : List.Vector Bool k, (1 / 4 : ℝ) ^ k :=
        Finset.sum_congr rfl fun x _ ↦ by rw [x.2]
      change (∑ x : List.Vector Bool k, (1 / 4 : ℝ) ^ x.1.length) = (1 / 2 : ℝ) ^ k
      rw [hcongr, Finset.sum_const, Finset.card_univ, card_vector, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      norm_num
    refine (summable_sigma_of_nonneg fun _ ↦ by dsimp; positivity).mpr ⟨hfib_sum, ?_⟩
    rw [htsum_eq]
    exact summable_geometric_two
  have hsum_v : Summable (fun v : List Bool ↦
      binComplexWeighted.weight (binTriSimplex (v ++ u)).1 *
        ‖binSubtreeChain u (binTriSimplex (v ++ u))‖ ^ 2) := by
    refine (hgeom_list.mul_left ((1 / 4 : ℝ) ^ u.length)).congr fun v ↦ ?_
    rw [binSubtreeChain_apply_tri]
    change (1 / 4 : ℝ) ^ u.length * (1 / 4 : ℝ) ^ v.length =
      binWeight (binTri (v ++ u)) * ‖orientedBinTri (v ++ u) (binTriSimplex (v ++ u))‖ ^ 2
    have hwt : binWeight (binTri (v ++ u)) = (4 : ℝ) ^ (v ++ u).length := binWeight_tri (v ++ u)
    have hv_val :
        (mkBinVert (binEdge (v ++ u)).1 (v ++ u) (by simp [binTri_def])).1 =
          {(binEdge (v ++ u)).1} := rfl
    have hs1 : |binCoboundary.sign
        (mkBinVert (binEdge (v ++ u)).1 (v ++ u) (by simp [binTri_def]))
        (binEdgeSimplex (v ++ u))| = 1 := by
      rcases binCoboundary.sign_mem
        (mkBinVert (binEdge (v ++ u)).1 (v ++ u) (by simp [binTri_def]))
        (binEdgeSimplex (v ++ u)) with h | h | h
      · rw [h]; norm_num
      · exfalso
        exact (binCoboundary.sign_ne_zero_iff
          (mkBinVert (binEdge (v ++ u)).1 (v ++ u) (by simp [binTri_def]))
          (binEdgeSimplex (v ++ u))).mpr
          ⟨by
            intro z hz
            rw [hv_val, Finset.mem_singleton] at hz
            rw [hz, binEdgeSimplex_val, binEdgeSet_def]
            exact Finset.mem_insert_self _ _,
           by
            rw [hv_val, Finset.card_singleton, binEdgeSimplex_val, binEdgeSet_card]⟩ h
      · rw [h]; norm_num
    have hs2 : |binCoboundary.sign (binEdgeSimplex (v ++ u)) (binTriSimplex (v ++ u))| = 1 := by
      rcases binCoboundary.sign_mem
        (binEdgeSimplex (v ++ u)) (binTriSimplex (v ++ u)) with h | h | h
      · rw [h]; norm_num
      · exfalso
        exact (binCoboundary.sign_ne_zero_iff
          (binEdgeSimplex (v ++ u)) (binTriSimplex (v ++ u))).mpr
          (isFace_binEdge_binTri (v ++ u)) h
      · rw [h]; norm_num
    have hnorm : ‖orientedBinTri (v ++ u) (binTriSimplex (v ++ u))‖ =
        ((4 : ℝ) ^ (v ++ u).length)⁻¹ := by
      simp only [orientedBinTri, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_eq_same, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv]
      rw [hs1, hs2, one_mul, one_mul]
      change |binWeight (binTri (v ++ u))|⁻¹ = _
      rw [binWeight_tri, abs_of_pos (by positivity)]
    rw [hwt, hnorm, List.length_append, add_comm v.length u.length, pow_add]
    have h4u : (0 : ℝ) < (4 : ℝ) ^ u.length := by positivity
    have h4v : (0 : ℝ) < (4 : ℝ) ^ v.length := by positivity
    have h14u : (1 / 4 : ℝ) ^ u.length = ((4 : ℝ) ^ u.length)⁻¹ := by rw [← inv_pow]; norm_num
    have h14v : (1 / 4 : ℝ) ^ v.length = ((4 : ℝ) ^ v.length)⁻¹ := by rw [← inv_pow]; norm_num
    rw [h14u, h14v]
    field_simp [h4u.ne', h4v.ne']
  let φ : List Bool → binComplexWeighted.Simplex := fun v ↦ binTriSimplex (v ++ u)
  have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦
    List.append_cancel_right (binTriSimplex_injective h)
  refine (hφ_inj.summable_iff fun τ hτ ↦ ?_).mp hsum_v
  classical
  have hnot : ¬ ∃ v : List Bool, τ = binTriSimplex (v ++ u) := fun ⟨v, hv⟩ ↦ hτ ⟨v, hv.symm⟩
  have hz : binSubtreeChain u τ = 0 := by
    unfold binSubtreeChain
    exact dite_eq_right_of_eq_false (eq_false hnot)
  simp [hz]

/-- Boundary of `binSubtreeChain u` equals `directedBinEdge u`. -/
theorem boundary_binSubtreeChain (u : List Bool) :
    boundary binComplexWeighted binCoboundary (binSubtreeChain u) = directedBinEdge u := by
  classical
  ext ρ
  rw [boundary_def]
  have hterm_eq (z : List Bool) :
      ((binComplexWeighted.weight ρ.1 : ℂ))⁻¹ *
        ((binComplexWeighted.weight (binTriSimplex z).1 : ℂ) *
          (binCoboundary.sign ρ (binTriSimplex z) : ℂ) *
          binSubtreeChain u (binTriSimplex z)) =
      if ∃ v : List Bool, z = v ++ u then
        boundary binComplexWeighted binCoboundary (orientedBinTri z) ρ
      else 0 := by
    by_cases hex : ∃ v : List Bool, z = v ++ u
    · simp only [hex, ↓reduceIte]
      obtain ⟨v, rfl⟩ := hex
      rw [binSubtreeChain_apply_tri, boundary_def]
      congr 1
      rw [tsum_eq_single (binTriSimplex (v ++ u))]
      · intro τ hτ
        have hs : (Finsupp.single (binTriSimplex (v ++ u)) (1 : ℂ) :
            binComplexWeighted.Simplex → ℂ) τ = 0 := Finsupp.single_eq_of_ne hτ
        simp [orientedBinTri, hs]
    · simp only [hex, ↓reduceIte]
      have hnot : ¬ ∃ v : List Bool, binTriSimplex z = binTriSimplex (v ++ u) := fun ⟨v, hv⟩ ↦
        hex ⟨v, binTriSimplex_injective hv⟩
      have hz : binSubtreeChain u (binTriSimplex z) = 0 := by
        unfold binSubtreeChain
        exact dite_eq_right_of_eq_false (eq_false hnot)
      simp [hz]
  by_cases hdim : simplexDim ρ.1 = 1
  · have hρ_card : ρ.1.card = 2 := by rw [simplexDim_def] at hdim; omega
    have hρ_mem : ρ.1 ∈ binComplex.faces :=
      (Set.ext_iff.mp bin_activeSimplices_eq ρ.1).mp ρ.2
    obtain ⟨w, hw_eq⟩ := (card_two_mem_binComplex_iff hρ_card).mp hρ_mem
    have hρ_eq : ρ = binEdgeSimplex w := Subtype.ext hw_eq
    cases w with
    | nil =>
      have htsum_nil :
          (∑' τ : binComplexWeighted.Simplex,
            (binComplexWeighted.weight τ.1 : ℂ) * (binCoboundary.sign ρ τ : ℂ) *
              binSubtreeChain u τ) =
          (binComplexWeighted.weight (binTriSimplex []).1 : ℂ) *
            (binCoboundary.sign ρ (binTriSimplex []) : ℂ) *
            binSubtreeChain u (binTriSimplex []) := by
        rw [tsum_eq_single (binTriSimplex [])]
        intro τ hτ
        by_cases hf : IsFace ρ.1 τ.1
        · exfalso
          have hτ_card : τ.1.card = 3 := by rw [hf.2, hρ_card]
          have hτ_mem : τ.1 ∈ binComplex.faces :=
            (Set.ext_iff.mp bin_activeSimplices_eq τ.1).mp τ.2
          obtain ⟨z, hz_eq⟩ := (card_three_mem_binComplex_iff hτ_card).mp hτ_mem
          have hsub : binEdgeSet [] ⊆ binTri z := by rw [← hw_eq, ← hz_eq]; exact hf.1
          rcases (binEdgeSet_subset_binTri_iff [] z).mp hsub with rfl | h1 | h2
          · exact hτ (Subtype.ext hz_eq)
          · cases h1
          · cases h2
        · simp [binCoboundary.sign_eq_zero_of_not_isFace hf]
      rw [htsum_nil, hterm_eq []]
      by_cases hu_nil : u = []
      · subst hu_nil
        have hex_nil : ∃ v : List Bool, ([] : List Bool) = v ++ [] := ⟨[], rfl⟩
        simp only [hex_nil, ↓reduceIte]
        rw [boundary_orientedBinTri]
        have hneL : ρ ≠ binEdgeSimplex [false] := fun h ↦ by
          rw [hρ_eq] at h
          have hl := congrArg List.length (binEdgeSet_injective (congrArg Subtype.val h))
          simp at hl
        have hneR : ρ ≠ binEdgeSimplex [true] := fun h ↦ by
          rw [hρ_eq] at h
          have hl := congrArg List.length (binEdgeSet_injective (congrArg Subtype.val h))
          simp at hl
        simp [directedBinEdge, Finsupp.single_eq_of_ne hneL, Finsupp.single_eq_of_ne hneR]
      · have hnot_nil : ¬ ∃ v : List Bool, ([] : List Bool) = v ++ u := by
          rintro ⟨v, hv⟩
          cases v with
          | nil => exact hu_nil (by simpa using hv.symm)
          | cons _ _ => simp at hv
        simp only [hnot_nil, ↓reduceIte]
        have hne_u : ρ ≠ binEdgeSimplex u := fun h ↦ hu_nil (by
          rw [hρ_eq] at h
          exact (binEdgeSet_injective (congrArg Subtype.val h)).symm)
        simp [directedBinEdge, Finsupp.single_eq_of_ne hne_u]
    | cons b w' =>
      have hne_tri : binTriSimplex (b :: w') ≠ binTriSimplex w' := fun h ↦ by
        have hw := binTriSimplex_injective h
        have hl := congrArg List.length hw
        simp at hl
      have htsum_cons :
          (∑' τ : binComplexWeighted.Simplex,
            (binComplexWeighted.weight τ.1 : ℂ) * (binCoboundary.sign ρ τ : ℂ) *
              binSubtreeChain u τ) =
          (binComplexWeighted.weight (binTriSimplex (b :: w')).1 : ℂ) *
            (binCoboundary.sign ρ (binTriSimplex (b :: w')) : ℂ) *
            binSubtreeChain u (binTriSimplex (b :: w')) +
          (binComplexWeighted.weight (binTriSimplex w').1 : ℂ) *
            (binCoboundary.sign ρ (binTriSimplex w') : ℂ) *
            binSubtreeChain u (binTriSimplex w') := by
        rw [tsum_eq_sum (s := ({binTriSimplex (b :: w'), binTriSimplex w'} : Finset _))]
        · exact Finset.sum_pair hne_tri
        · intro τ hτ
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hτ
          by_cases hf : IsFace ρ.1 τ.1
          · exfalso
            have hτ_card : τ.1.card = 3 := by rw [hf.2, hρ_card]
            have hτ_mem : τ.1 ∈ binComplex.faces :=
              (Set.ext_iff.mp bin_activeSimplices_eq τ.1).mp τ.2
            obtain ⟨z, hz_eq⟩ := (card_three_mem_binComplex_iff hτ_card).mp hτ_mem
            have hsub : binEdgeSet (b :: w') ⊆ binTri z := by rw [← hw_eq, ← hz_eq]; exact hf.1
            rcases (binEdgeSet_subset_binTri_iff (b :: w') z).mp hsub with rfl | h1 | h2
            · exact hτ.1 (Subtype.ext hz_eq)
            · cases h1 with | refl => exact hτ.2 (Subtype.ext hz_eq)
            · cases h2 with | refl => exact hτ.2 (Subtype.ext hz_eq)
          · simp [binCoboundary.sign_eq_zero_of_not_isFace hf]
      rw [htsum_cons, mul_add, hterm_eq (b :: w'), hterm_eq w']
      by_cases hw_eq_u : b :: w' = u
      · subst hw_eq_u
        have hex_u : ∃ v : List Bool, b :: w' = v ++ (b :: w') := ⟨[], rfl⟩
        have hnot_tail : ¬ ∃ v : List Bool, w' = v ++ (b :: w') := by
          rintro ⟨v, hv⟩
          have hl := congrArg List.length hv
          simp only [List.length_append, List.length_cons] at hl
          omega
        simp only [hex_u, hnot_tail, ↓reduceIte, add_zero]
        rw [boundary_orientedBinTri]
        have hneL : ρ ≠ binEdgeSimplex (false :: (b :: w')) := fun h ↦ by
          rw [hρ_eq] at h
          have hl := congrArg List.length (binEdgeSet_injective (congrArg Subtype.val h))
          simp at hl
        have hneR : ρ ≠ binEdgeSimplex (true :: (b :: w')) := fun h ↦ by
          rw [hρ_eq] at h
          have hl := congrArg List.length (binEdgeSet_injective (congrArg Subtype.val h))
          simp at hl
        simp [directedBinEdge, Finsupp.single_eq_of_ne hneL, Finsupp.single_eq_of_ne hneR]
      · by_cases hw_ext : ∃ v : List Bool, b :: w' = v ++ u
        · obtain ⟨v, hv⟩ := hw_ext
          have hv_ne : v ≠ [] := fun h ↦ hw_eq_u (by subst h; exact hv)
          obtain ⟨b₀, v', rfl⟩ := List.exists_cons_of_ne_nil hv_ne
          simp only [List.cons_append, List.cons.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩
          have hex1 : ∃ v : List Bool, b :: (v' ++ u) = v ++ u := ⟨b :: v', rfl⟩
          have hex2 : ∃ v : List Bool, v' ++ u = v ++ u := ⟨v', rfl⟩
          simp only [hex1, hex2, ↓reduceIte]
          rw [boundary_orientedBinTri (b :: (v' ++ u)), boundary_orientedBinTri (v' ++ u)]
          have hne_u : ρ ≠ binEdgeSimplex u := fun h ↦ hw_eq_u (by
            rw [hρ_eq] at h
            exact binEdgeSet_injective (congrArg Subtype.val h))
          cases b
          · have hne_vu : binEdgeSimplex (v' ++ u) ≠ binEdgeSimplex (false :: (v' ++ u)) :=
              fun h ↦ by
                have hl := congrArg List.length (binEdgeSet_injective (congrArg Subtype.val h))
                simp at hl
            have hne_t : binEdgeSimplex (false :: (v' ++ u)) ≠ binEdgeSimplex (true :: (v' ++ u)) :=
              fun h ↦ by
                have hw := binEdgeSet_injective (congrArg Subtype.val h)
                cases hw
            have hne_ff : binEdgeSimplex (false :: (v' ++ u)) ≠
                binEdgeSimplex (false :: (false :: (v' ++ u))) := fun h ↦ by
              have hl := congrArg List.length (binEdgeSet_injective (congrArg Subtype.val h))
              simp at hl
            have hne_tf : binEdgeSimplex (false :: (v' ++ u)) ≠
                binEdgeSimplex (true :: (false :: (v' ++ u))) := fun h ↦ by
              have hl := congrArg List.length (binEdgeSet_injective (congrArg Subtype.val h))
              simp at hl
            rw [hρ_eq] at hne_u ⊢
            simp only [directedBinEdge, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              single_simplex_eq_one, single_simplex_eq_zero hne_u,
              single_simplex_eq_zero hne_vu.symm, single_simplex_eq_zero hne_t,
              single_simplex_eq_zero hne_ff, single_simplex_eq_zero hne_tf, mul_one, mul_zero]
            ring
          · have hne_vu : binEdgeSimplex (v' ++ u) ≠ binEdgeSimplex (true :: (v' ++ u)) :=
              fun h ↦ by
                have hl := congrArg List.length (binEdgeSet_injective (congrArg Subtype.val h))
                simp at hl
            have hne_f : binEdgeSimplex (true :: (v' ++ u)) ≠ binEdgeSimplex (false :: (v' ++ u)) :=
              fun h ↦ by
                have hw := binEdgeSet_injective (congrArg Subtype.val h)
                cases hw
            have hne_ft : binEdgeSimplex (true :: (v' ++ u)) ≠
                binEdgeSimplex (false :: (true :: (v' ++ u))) := fun h ↦ by
              have hl := congrArg List.length (binEdgeSet_injective (congrArg Subtype.val h))
              simp at hl
            have hne_tt : binEdgeSimplex (true :: (v' ++ u)) ≠
                binEdgeSimplex (true :: (true :: (v' ++ u))) := fun h ↦ by
              have hl := congrArg List.length (binEdgeSet_injective (congrArg Subtype.val h))
              simp at hl
            rw [hρ_eq] at hne_u ⊢
            simp only [directedBinEdge, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              single_simplex_eq_one, single_simplex_eq_zero hne_u,
              single_simplex_eq_zero hne_vu.symm, single_simplex_eq_zero hne_f,
              single_simplex_eq_zero hne_ft, single_simplex_eq_zero hne_tt, mul_one, mul_zero]
            ring
        · have hnot_tail : ¬ ∃ v : List Bool, w' = v ++ u := by
            rintro ⟨v, rfl⟩
            exact hw_ext ⟨b :: v, rfl⟩
          simp only [hw_ext, hnot_tail, ↓reduceIte, add_zero]
          have hne_u : ρ ≠ binEdgeSimplex u := fun h ↦ hw_eq_u (by
            rw [hρ_eq] at h
            exact binEdgeSet_injective (congrArg Subtype.val h))
          simp [directedBinEdge, Finsupp.single_eq_of_ne hne_u]
  · have hzero_term : ∀ τ : binComplexWeighted.Simplex,
        (binComplexWeighted.weight τ.1 : ℂ) * (binCoboundary.sign ρ τ : ℂ) *
          binSubtreeChain u τ = 0 := by
      intro τ
      by_cases hf : IsFace ρ.1 τ.1
      · by_cases hτ2 : simplexDim τ.1 = 2
        · exfalso
          have hc := hf.2
          rw [simplexDim_def] at hdim hτ2
          omega
        · simp [binSubtreeChain_support hτ2]
      · simp [binCoboundary.sign_eq_zero_of_not_isFace hf]
    have hne_u : ρ ≠ binEdgeSimplex u := fun h ↦ hdim (by
      rw [h, simplexDim_def, binEdgeSimplex_val, binEdgeSet_card]; norm_num)
    simp_rw [hzero_term]
    simp [tsum_zero, directedBinEdge, Finsupp.single_eq_of_ne hne_u]

/-! ### 3. Verification of `(T')` and Theorem 5.5(a) counterexample -/

/-- `(binComplexWeighted, binCoboundary)` satisfies property `(T')` in dimension `d = 2`. -/
theorem binComplex_satisfies_TPrime :
    SatisfiesTransienceTPrime binComplexWeighted binCoboundary 2 := by
  intro σ hσ_dim
  have hσ_card : σ.1.card = 2 := by rw [simplexDim_def] at hσ_dim; omega
  have hσ_mem : σ.1 ∈ binComplex.faces :=
    (Set.ext_iff.mp bin_activeSimplices_eq σ.1).mp σ.2
  obtain ⟨u, hu_eq⟩ := (card_two_mem_binComplex_iff hσ_card).mp hσ_mem
  have hσ_eq : σ = binEdgeSimplex u := Subtype.ext hu_eq
  let s0 : ℝ := binCoboundary.sign
    (mkBinVert (binEdge u).1 u (by simp [binTri_def])) (binEdgeSimplex u)
  let c : ℂ := ((binWeight (binEdgeSet u) * s0 : ℝ) : ℂ)
  have hsum : Summable (fun τ : binComplexWeighted.Simplex ↦
      binComplexWeighted.weight τ.1 * ‖(c • binSubtreeChain u) τ‖ ^ 2) := by
    refine ((binSubtreeChain_l2 u).mul_left (‖c‖ ^ 2)).congr fun τ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring
  refine ⟨toL2Form binComplexWeighted (c • binSubtreeChain u) hsum, ?_, ?_⟩
  · intro τ hτ_dim
    rw [toL2Form_apply]
    simp [binSubtreeChain_support hτ_dim]
  · have hcoe : ((toL2Form binComplexWeighted (c • binSubtreeChain u) hsum :
        L2Form binComplexWeighted) : binComplexWeighted.Simplex → ℂ) =
        c • binSubtreeChain u := funext (toL2Form_apply binComplexWeighted _ hsum)
    rw [hcoe]
    have hdom : binSubtreeChain u ∈ boundaryDom binComplexWeighted :=
      fun ρ ↦ (l2Form_mem_boundaryDom binComplexWeighted
        (toL2Form binComplexWeighted (binSubtreeChain u) (binSubtreeChain_l2 u)) ρ).congr
        fun τ ↦ by simp [toL2Form_apply]
    have hsm : boundary binComplexWeighted binCoboundary (c • binSubtreeChain u) =
        c • boundary binComplexWeighted binCoboundary (binSubtreeChain u) :=
      (boundaryLinearMap binComplexWeighted binCoboundary).map_smul c
        ⟨binSubtreeChain u, hdom⟩
    have hb : boundary binComplexWeighted binCoboundary (c • binSubtreeChain u) =
        c • directedBinEdge u := by
      rw [hsm, boundary_binSubtreeChain u]
    rw [hb, hσ_eq]
    ext ρ
    have hwt_pos : (0 : ℝ) < binWeight (binEdgeSet u) :=
      binWeight_pos (binEdgeSet u)
    have hv_val :
        (mkBinVert (binEdge u).1 u (by simp [binTri_def])).1 = {(binEdge u).1} := rfl
    have hsq : s0 * s0 = 1 := by
      rw [← sq]
      exact binCoboundary.sign_sq_of_isFace
        ⟨by
          intro z hz
          rw [hv_val, Finset.mem_singleton] at hz
          rw [hz, binEdgeSimplex_val, binEdgeSet_def]
          exact Finset.mem_insert_self _ _,
         by
          rw [hv_val, Finset.card_singleton, binEdgeSimplex_val, binEdgeSet_card]⟩
    simp only [c, directedBinEdge, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_inv]
    by_cases hρ : ρ = binEdgeSimplex u
    · subst hρ
      simp only [Finsupp.single_eq_same, mul_one]
      have hwt_ne : (binWeight (binEdgeSet u) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hwt_pos.ne'
      have hsq_c : (s0 : ℂ) * (s0 : ℂ) = 1 := by exact_mod_cast hsq
      have hmul : ((binWeight (binEdgeSet u) : ℂ) * (s0 : ℂ)) *
          (((binWeight (binEdgeSet u) : ℂ))⁻¹ * (s0 : ℂ)) = 1 := by
        calc ((binWeight (binEdgeSet u) : ℂ) * (s0 : ℂ)) *
              (((binWeight (binEdgeSet u) : ℂ))⁻¹ * (s0 : ℂ))
            = ((binWeight (binEdgeSet u) : ℂ) * ((binWeight (binEdgeSet u) : ℂ))⁻¹) *
                ((s0 : ℂ) * (s0 : ℂ)) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ hwt_ne, hsq_c]
          _ = 1 := mul_one 1
      exact hmul
    · simp [Finsupp.single_eq_of_ne hρ]

/-- **Compiling counterexample to unguarded Theorem 5.5(a)** (`README.md#formalization-notes`):
There exists a `2`-dimensional locally summable weighted simplicial complex
`(binComplex, binWeight)` with alternating coboundary operator `binCoboundary` satisfying
property `(T')` (`d = 2`) and a `(d - 2)`-dimensional simplex `ρ = {.iso}`
(`simplexDim ρ.1 + 2 = 2`) whose link graph `b_ρ` has no transient connected component (in fact
`lk(ρ) = ∅`). -/
theorem theorem_5_5_a_counterexample :
    ∃ (V : Type) (_ : DecidableEq V) (K : PreAbstractSimplicialComplex V)
      (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W),
      IsSimplicialComplexDim W 2 ∧
      SatisfiesTransienceTPrime W δ 2 ∧
      ∃ ρ : W.Simplex, simplexDim ρ.1 + 2 = 2 ∧
        ¬ ∃ C : Set (LinkVertex W ρ),
          (linkGraph W ρ).IsConnectedComponent C ∧
          ¬ (linkGraph W ρ).IsRecurrentComponent C := by
  let ρ : binComplexWeighted.Simplex :=
    ⟨{.iso}, mem_binComplex_active (mem_binComplex_iff.mpr (Or.inl rfl))⟩
  refine ⟨BinTreeVert, inferInstance, binComplex, binComplexWeighted, binCoboundary,
    bin_dim_two, binComplex_satisfies_TPrime, ρ, ?_, ?_⟩
  · rw [simplexDim_def]; simp [ρ]
  · rintro ⟨C, hC, _⟩
    rcases hC with ⟨v, _, rfl⟩
    exact bin_iso_link_empty.false v

end Papers.arxiv_2605_21069
